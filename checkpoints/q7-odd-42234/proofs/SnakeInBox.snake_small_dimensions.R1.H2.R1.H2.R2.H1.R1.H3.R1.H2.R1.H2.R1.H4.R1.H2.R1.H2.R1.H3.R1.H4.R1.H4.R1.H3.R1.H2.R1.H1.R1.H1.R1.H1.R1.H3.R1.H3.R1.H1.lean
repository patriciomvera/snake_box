import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13577312604388730732592) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 3482023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 1810525)) (node (node (lf 1695919) (lf 16980582625) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 15301640199) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 12986944728738600452128)) (node (node (lf 7896026202252887867526) (lf 3391779) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691405347) (lf 128654135607336) (lf 3691405347) (lf 3691405347)) (lf 7315628109) (lf 62129454243881)) (node (node (lf 6375612447) (lf 3195211) (lf 6375612447) (lf 6375612447)) (node (lf 101716973658265) (lf 126458199326806) (lf 101716973658265) (lf 101716973658265)) (lf 51132995624981) (lf 68726792478797))) (node (node (node (lf 303109) (lf 2039991) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 3441021) (lf 127004935774371) (lf 127004935774371)) (lf 5570601027) (lf 68725718556701)) (node (node (lf 3422740499) (lf 3326211) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 12080021521) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077023240) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 3260715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 8191210140627843104918) (lf 3408215) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 131956428636256) (lf 105016045559979) (lf 105016045559979)) (lf 120960574849172) (lf 130307900350669))) (node (node (node (lf 79790579942186610048679940) (lf 2040025) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 14362386518) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505183301) (lf 9298167940976811344076)) (node (node (lf 46732801155093) (lf 3260685) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 15435874321) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3473719) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437233557518980268054) (lf 117660227125306) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040845519) (lf 132506789159081)) (node (node (lf 2617548835) (lf 3408225) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860077) (lf 136355146301546) (lf 68723570860077) (lf 68723570860077)) (lf 119311441764505) (lf 62129856929895))) (node (node (node (lf 1679533) (lf 2089199) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 10201653272) (lf 1400875) (lf 1400875)) (lf 8412634141899923931268) (lf 140202833862875)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703085) (lf 119856968712216) (lf 7583703085) (lf 7583703085)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 85837127663781805736280084) (lf 3424579) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825639465) (lf 136352864600136) (lf 3825639465) (lf 3825639465)) (lf 132505178579145) (lf 131407546245323)) (node (node (lf 55528894308389) (lf 3506535) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 9150593986187708924056) (lf 140203773485287)))) (node (node (node (node (lf 1204357) (lf 16175145169) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 3391859) (lf 56627600613411) (lf 56627600613411)) (lf 4228259873) (lf 53332555816989)) (node (node (lf 401425) (lf 139654890193136) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 15704342535) (lf 1417261) (lf 1417261)) (lf 8486466154191170060422) (lf 15101321437)) (node (node (lf 18143619768341) (lf 3309861) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 17047027752) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 66528037642341)) (node (node (lf 6375858207) (lf 3490125) (lf 6375858207) (lf 6375858207)) (node (lf 1116994424628740264) (lf 138552827412566) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1531274456545771540) (lf 62129722662957))) (node (node (node (lf 1351813) (lf 1892567) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 3383707) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 139103322218715)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 13422362641) (lf 12684992677) (lf 12684992677)) (lf 119310502125705) (lf 6913024035)) (node (node (lf 32437673631771) (lf 3211569) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366241058964) (lf 109963377180726) (lf 103366241058964) (lf 103366241058964)) (lf 7449731147) (lf 132506789404841)) (node (node (lf 6509830175) (lf 3539287) (lf 6509830175) (lf 6509830175)) (node (lf 104466222637210) (lf 126459138850916) (lf 104466222637210) (lf 104466222637210)) (lf 47834326425623) (lf 139104396091621))) (node (node (node (lf 6198790635083801870468) (lf 16712016089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 15033475168) (lf 101716168335497) (lf 101716168335497)) (lf 97926681079912863791333380) (lf 9298167940976408625308)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 16643981329) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 129757943210180)) (node (node (lf 120409073901723) (lf 3391803) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552431766) (lf 128655343566906) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750412361) (lf 9150634525732254580904)) (node (node (lf 11208532131) (lf 3514795) (lf 11208532131) (lf 11208532131)) (node (lf 8389107765) (lf 138554572243056) (lf 8389107765) (lf 8389107765)) (lf 136904298930389) (lf 62129856897071))) (node (node (node (lf 647185) (lf 17114587327) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 12080701492) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3375385) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849709) (lf 128653061865496) (lf 132503030849709) (lf 132503030849709)) (lf 981897982156300482) (lf 13208364209916567142438)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119913) (lf 119860995244116) (lf 66524279119913) (lf 66524279119913)) (lf 8855446076609906933904) (lf 130857723322538)) (node (node (lf 95119098552483) (lf 3391851) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429847708) (lf 12765570287955625001034) (lf 140203773485231)))) (node (node (node (node (lf 1335431) (lf 8892402629997261095088) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 3539315) (lf 30239724199971) (lf 30239724199971)) (lf 3825606689) (lf 68725718605901)) (node (node (lf 1450129) (lf 138555110064352) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 16644104312) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 15101305049)) (node (node (lf 10330428900450345598984) (lf 3408169) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661720085) (lf 116560312827956) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 66527500738601)) (node (node (lf 12819112095) (lf 3342673) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 121510599237829) (lf 68726792429613))) (node (node (node (lf 319495) (lf 2039929) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 12080685108) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 111063963566275) (lf 121510733455517)) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 14362001425) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 57731139264549)) (node (node (lf 50031738707987) (lf 3391797) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930775) (lf 123157516910646) (lf 34638441930775) (lf 34638441930775)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 87046200935750735069642768) (lf 3490139) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (lf 1540278906820018198) (lf 139104127590573))) (node (node (node (lf 368657) (lf 208915598770268) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 15436128358) (lf 128104984289417) (lf 128104984289417)) (lf 117111747289283) (lf 53332690034719)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 2080785) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 981886983952629915) (lf 3277117) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772813337) (lf 17047175226) (lf 31339772813337) (lf 31339772813337)) (lf 62127843418185) (lf 59930565173323)) (node (node (lf 1351717) (lf 3424613) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 17047715964) (lf 68723570810909) (lf 68723570810909)) (lf 136903762026649) (lf 140203907735787))) (node (node (node (lf 1302673) (lf 140203773386943) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 13422878792) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 9371950412022486253726)) (node (node (lf 47832447049751) (lf 3522841) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080961229026328720) (lf 17046896664) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (node (lf 8120639513) (lf 128657088397396) (lf 8120639513) (lf 8120639513)) (lf 5704933443) (lf 1941613)) (node (node (lf 125905692565667) (lf 3539307) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 122610379350219) (lf 1974385)))) (node (node (node (node (lf 1597603) (lf 203416228479026) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 3219847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441185969377509408) (lf 53332555767837)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 2080903) (lf 7315365933) (lf 7315365933)) (lf 12101532530700077023300) (lf 15101206689)) (node (node (lf 119309428007061) (lf 3522857) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8707854109071898132676) (lf 66527500509225)) (node (node (lf 14966579355) (lf 3473749) (lf 14966579355) (lf 14966579355)) (node (lf 94902964506261946789871642) (lf 17047437402) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 120960776315076) (lf 139104396091627))) (node (node (node (lf 1368199) (lf 8121024568) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 13422862408) (lf 57727649128485) (lf 57727649128485)) (lf 46734412128323) (lf 139103322218709)) (node (node (lf 46731190509587) (lf 3326217) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 15033171985) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 13134568226422340206660)) (node (node (lf 87421711769747) (lf 3522869) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 131953610063926) (lf 34638307581975) (lf 34638307581975)) (lf 14966972619) (lf 136904835899561)) (node (node (lf 1008894837821505680) (lf 3211615) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8389107771) (lf 136354877866086) (lf 8389107771) (lf 8389107771)) (lf 999917878962077846) (lf 9298240007368015970476))) (node (node (node (lf 1286289) (lf 16980484317) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840344261) (lf 52232909938719)) (node (node (lf 117110136348821) (lf 3195157) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 57731273252903)) (node (node (lf 6241394717) (lf 3440961) (lf 6241394717) (lf 6241394717)) (node (lf 8120639543) (lf 125357748158536) (lf 8120639543) (lf 8120639543)) (lf 101553901283135817486237712) (lf 109411845445267746617638954)) (node (node (lf 55528357404707) (lf 3359079) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021045) (lf 136903761928345) (lf 132507192058063))) (node (node (node (lf 1433735) (lf 17114800369) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 14630469639) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 53332689952801)) (node (node (lf 100615582834835) (lf 3277083) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 117659019165736) (lf 3959857203) (lf 3959857203)) (lf 6241787981) (lf 57731273498697)) (node (node (lf 1302559) (lf 3457353) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 17047388244) (lf 136901614297269) (lf 136901614297269)) (lf 5839151123) (lf 62129722712109)) (node (node (lf 125906229469349) (lf 3375473) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309487) (lf 999920078253801626) (lf 13577312605488510992464))))) (node (node (node (node (node (lf 548883) (lf 16175194345) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 3506545) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019320927797406) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 16980517089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 15301927012) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 1585320401457250336)) (node (node (lf 7896026205551489900678) (lf 3178789) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691405331) (lf 131952670539816) (lf 3691405331) (lf 3691405331)) (lf 100344827939109294114947140) (lf 66527500755017)) (node (node (lf 2080595991) (lf 3244363) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 128657222615126) (lf 136901614280873) (lf 136901614280873)) (lf 46734814781461) (lf 68726792478765))) (node (node (node (lf 565253) (lf 2089191) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 3473789) (lf 100617059377319) (lf 100617059377319)) (lf 6644342851) (lf 105180088500219139439820828)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 12080783412) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077006856) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3309867) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524836) (lf 138550545711156) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 128108608659657)) (node (node (lf 1318945) (lf 3424599) (lf 1318945) (lf 1318945)) (node (lf 103916399583387) (lf 136354475212896) (lf 103916399583387) (lf 103916399583387)) (lf 990910679573102740) (lf 130307900350637))) (node (node (node (lf 79791760533807327459983364) (lf 2039993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678565896) (lf 14630469637) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 46732801187861) (lf 3293453) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 15436226662) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 3506487) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835849238) (lf 123157785346106) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8781650092566125297862) (lf 136904835670185)) (node (node (lf 2885984291) (lf 3440993) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860061) (lf 138554169589866) (lf 68723570860061) (lf 68723570860061)) (lf 119311441666201) (lf 62129856929871))) (node (node (node (lf 918828892453732484) (lf 2089183) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 11274616839) (lf 58827831877675) (lf 58827831877675)) (lf 8412670170696942895236) (lf 123710025195679)) (node (node (lf 7822230220957885309060) (lf 3227927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703081) (lf 123155503644696) (lf 7583703081) (lf 7583703081)) (lf 129206509461699) (lf 13208364209916567371846)) (node (node (lf 10805813403) (lf 3457347) (lf 10805813403) (lf 10805813403)) (node (lf 3825639449) (lf 138551887888456) (lf 3825639449) (lf 3825639449)) (lf 132506252353737) (lf 130307900137643)) (node (node (lf 55528894341157) (lf 3539303) (lf 55528894341157) (lf 55528894341157)) (lf 851282596235411612) (lf 1794139) (lf 131407411994831)))) (node (node (node (node (lf 1335429) (lf 16175145137) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 3424627) (lf 30239724216359) (lf 30239724216359)) (lf 4094107697) (lf 51133398294605)) (node (node (lf 663569) (lf 139654890193120) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 16107044871) (lf 3288703019) (lf 3288703019)) (lf 8486466157489772093574) (lf 15101321433)) (node (node (lf 18143619751945) (lf 3326245) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661834789) (lf 100067638165556) (lf 33538661834789) (lf 33538661834789)) (lf 15906480331) (lf 62129454227529)) (node (node (lf 86441664369572614550798358) (lf 3178833) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1116994424628740248) (lf 17047404630) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1531270608053633044) (lf 68727060930637))) (node (node (node (lf 1613957) (lf 1892535) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 1187973) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 13422960712) (lf 15906218149) (lf 15906218149)) (lf 119311039013061) (lf 7181459523)) (node (node (lf 32437539397651) (lf 3244337) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163456660) (lf 116560447045686) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 136904835915977)) (node (node (lf 2214830105) (lf 3359067) (lf 2214830105) (lf 2214830105)) (node (lf 855787295844155546) (lf 128658162139236) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232641372183) (lf 132507057823949))) (node (node (node (lf 7379382255801213173892) (lf 16712016057) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 15301640197) (lf 128104984289445) (lf 128104984289445)) (lf 97926681115943859833552900) (lf 1826911)) (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 16644186232) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 129757943210148)) (node (node (lf 120409073868947) (lf 3440955) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (lf 62127843434569) (lf 9150666052579047833768)) (node (node (lf 11476967587) (lf 3539297) (lf 11476967587) (lf 11476967587)) (node (lf 8389107757) (lf 17047617648) (lf 8389107757) (lf 8389107757)) (lf 123709622493337) (lf 61030076833871))) (node (node (node (lf 385055) (lf 17114718431) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 12214255623) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3408153) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 10805813397) (lf 3227973) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119897) (lf 123159530176596) (lf 66524279119897) (lf 66524279119897)) (lf 8855446076609772716176) (lf 1071986469458493610)) (node (node (lf 99517145063587) (lf 3441003) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022027194524) (lf 104575551798932480008470554) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 3252619) (lf 56628003266595) (lf 56628003266595)) (lf 1441185969646010416) (lf 68725718605853)) (node (node (lf 1712273) (lf 3162371) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 16912449543) (lf 7315267629) (lf 7315267629)) (lf 57729259987013) (lf 15101305041)) (node (node (lf 10330428900450345582600) (lf 3424553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363464596172608782372) (lf 117659824472116) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738501) (lf 66528037642313)) (node (node (lf 14966595743) (lf 3375445) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399003) (lf 131956025983066) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237781) (lf 110016382146554406048989228))) (node (node (node (lf 581639) (lf 991336) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 12214255621) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3211529) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 14362484822) (lf 3288719403) (lf 3288719403)) (lf 119310502109321) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 3424565) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772698647) (lf 125356540198966) (lf 31339772698647) (lf 31339772698647)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 123705863954585) (lf 3539291) (lf 123705863954585) (lf 123705863954585)) (node (lf 4094124085) (lf 17047519332) (lf 4094124085) (lf 4094124085)) (lf 1540282755446259734) (lf 9298240007368016167116))) (node (node (node (lf 630801) (lf 208915598770236) (lf 630801) (lf 630801)) (node (lf 128105521160329) (lf 16107217008) (lf 128105521160329) (lf 128105521160329)) (lf 125907840311491) (lf 53332690001999)) (node (node (lf 99516339658901) (lf 3424531) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 2080913) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 1892455)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 66524279136309) (lf 117661166649416) (lf 66524279136309) (lf 66524279136309)) (lf 62128917192781) (lf 59930565173291)) (node (node (lf 29139809902627) (lf 3457381) (lf 29139809902627) (lf 29139809902627)) (lf 95509714816837451367415836) (lf 136904298930377) (lf 132507192090831))) (node (node (node (lf 1433745) (lf 17114833145) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 14228185172) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 1843297)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961229026295952) (lf 98967321215016) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 5167996997) (lf 1908841)) (node (node (lf 14832345237) (lf 3375433) (lf 14832345237) (lf 14832345237)) (node (lf 66524279021593) (lf 131955623329876) (lf 66524279021593) (lf 66524279021593)) (lf 5704933395) (lf 62129722712165)) (node (node (lf 125906229436579) (lf 3309933) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 121510733373595) (lf 62129856946257)))) (node (node (node (node (lf 873787397950718084) (lf 2089209) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 3375485) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441184869865881632) (lf 68725987057741)) (node (node (lf 3422724115) (lf 3227907) (lf 3422724115) (lf 3422724115)) (node (lf 90673421238059478307651620) (lf 10201735192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12101424440460528091144) (lf 8302034753247350751392)) (node (node (lf 6789122479188201341064) (lf 3162411) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608667668) (lf 126455917625396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 108807751456828358694338600)) (node (node (lf 12819095703) (lf 3490133) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455804051498) (lf 125359358771296) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 990910679573102740) (lf 132507057873101))) (node (node (node (lf 1630343) (lf 8121024568) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 14227767301) (lf 57727649128457) (lf 57727649128457)) (lf 55530505150531) (lf 123709890928797)) (node (node (lf 46732801122323) (lf 3178765) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 15033573472) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 13134568226422340206628)) (node (node (lf 102815008792731) (lf 3359031) (lf 102815008792731) (lf 102815008792731)) (node (lf 93694038668630720082395158) (lf 136351656640566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16040714443) (lf 128108474212521)) (node (node (lf 1008894837821472912) (lf 3318163) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 33539064504365) (lf 138553901154406) (lf 33539064504365) (lf 33539064504365)) (lf 123709622509781) (lf 9298226494919463764140))) (node (node (node (lf 1679505) (lf 16980484285) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 2080773) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377215173) (lf 12913153249393756454942)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719401) (lf 102264782405656) (lf 3288719401) (lf 3288719401)) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 4093878293) (lf 3506497) (lf 4093878293) (lf 4093878293)) (node (lf 31339772715033) (lf 126457259802696) (lf 31339772715033) (lf 31339772715033)) (lf 123709085573321) (lf 13355938164705535279146)) (node (node (lf 55528894275619) (lf 3408231) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 9150593986187843240136) (lf 132507192058031))) (node (node (node (lf 1695879) (lf 17114800353) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 14630838362) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 53332555735073)) (node (node (lf 118208171548823) (lf 3391773) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 119858042454056) (lf 3557187619) (lf 3557187619)) (lf 7315529805) (lf 57731273498665)) (node (node (lf 2214846491) (lf 3490121) (lf 2214846491) (lf 2214846491)) (node (lf 101717107875993) (lf 119861129461846) (lf 101717107875993) (lf 101717107875993)) (lf 6107586627) (lf 68726792478821)) (node (node (lf 125906229502117) (lf 3408241) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866551) (lf 122060556427418) (lf 13577312605488510992432))))) (node (node (node (node (node (lf 548899) (lf 16175177961) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 3539313) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 53332555817037)) (node (node (lf 139273) (lf 16712081633) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 15435874311) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 1585320401323032608)) (node (node (lf 7896026205551422750854) (lf 3195173) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840803) (lf 136350717116456) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 66527500754985)) (node (node (lf 6375596059) (lf 3260747) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280857) (lf 131955757547606) (lf 136901614280857) (lf 136901614280857)) (lf 51132995510293) (lf 68727060930661))) (node (node (node (lf 1122437) (lf 2089175) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 3506557) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 123709890978005)) (node (node (lf 5570256915) (lf 3416479) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 12214255633) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3457325) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366442524820) (lf 17047126068) (lf 103366442524820) (lf 103366442524820)) (lf 5302214727) (lf 128108608659625)) (node (node (lf 2214846493) (lf 3473751) (lf 2214846493) (lf 2214846493)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (lf 1761367) (lf 139104127639757))) (node (node (node (lf 79791760605864921497911300) (lf 16712016057) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 14630821978) (lf 92919941079177) (lf 92919941079177)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 83417800140907063963435012) (lf 3326221) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 16107044881) (lf 11879702699) (lf 11879702699)) (lf 50033081294923) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3522871) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819308727) (lf 125356808634426) (lf 12819308727) (lf 12819308727)) (lf 1712209) (lf 9150666052579048063176)) (node (node (lf 2886000675) (lf 3473761) (lf 2886000675) (lf 2886000675)) (node (lf 4094074925) (lf 17047568490) (lf 4094074925) (lf 4094074925)) (lf 136903762043033) (lf 62129856929839))) (node (node (node (lf 253969) (lf 2089151) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 11275395112) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 140202833862871)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 125354526933016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 13208364209916567371814)) (node (node (lf 10537361557) (lf 3490115) (lf 10537361557) (lf 10537361557)) (node (lf 8120639541) (lf 17047289928) (lf 8120639541) (lf 8120639541)) (lf 8265082710607389065360) (lf 131407411765419)) (node (node (lf 88253503491431971867082756) (lf 3211625) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022429913260) (lf 52233044189259) (lf 131407411994799)))) (node (node (node (node (lf 1597573) (lf 132506789224625) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 3473779) (lf 56628003282983) (lf 56628003282983)) (lf 4094107681) (lf 68725718605909)) (node (node (lf 1187977) (lf 139654890127584) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 16107233392) (lf 3020251173) (lf 3020251173)) (lf 8486466157489704943750) (lf 15101321425)) (node (node (lf 10330428900450345598996) (lf 3211559) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834773) (lf 102266661453876) (lf 33538661834773) (lf 33538661834773)) (lf 14027432133) (lf 62129454227497)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (node (lf 1116994424628641944) (lf 123159932829786) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 12544200348022960848916) (lf 68727060930605))) (node (node (node (lf 73735) (lf 1761463) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 10201636888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 14227767313) (lf 15906349229) (lf 15906349229)) (lf 128107132035269) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3309873) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 6509830173) (lf 3391835) (lf 6509830173) (lf 6509830173)) (node (lf 103366643761306) (lf 131956697071716) (lf 103366643761306) (lf 103366643761306)) (lf 1540282755446358086) (lf 132507057823917))) (node (node (node (lf 7379454313395251101828) (lf 16711884985) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 15301910628) (lf 128104447385737) (lf 128104447385737)) (lf 117111478853827) (lf 53332690034775)) (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 16912449553) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 127558718357668)) (node (node (lf 837756402579759250) (lf 3506491) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825655861) (lf 136351925076026) (lf 3825655861) (lf 3825655861)) (lf 62128917192783) (lf 9150666052578913616040)) (node (node (lf 11476983971) (lf 3375461) (lf 11476983971) (lf 11476983971)) (node (lf 8389107741) (lf 138555109113976) (lf 8389107741) (lf 8389107741)) (lf 136903762026697) (lf 61030076833839))) (node (node (node (lf 647199) (lf 17114718399) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 12214919222) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56629748359235) (lf 8265145767599913156766)) (node (node (lf 47832447000599) (lf 3424537) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833321) (lf 136349643374616) (lf 132503030833321) (lf 132503030833321)) (lf 1053962173398221003) (lf 16040927463)) (node (node (lf 12684894365) (lf 3342661) (lf 12684894365) (lf 12684894365)) (node (lf 3825541145) (lf 125358553464916) (lf 3825541145) (lf 3825541145)) (lf 5839167571) (lf 129758144315562)) (node (node (lf 125905424130211) (lf 3457387) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 12765570287955625000986) (lf 9372026984762366017710)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 3449251) (lf 56628540137507) (lf 56628540137507)) (lf 1441185969646010400) (lf 53332555767885)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 16912539772) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 15101304993)) (node (node (lf 101715094462613) (lf 3457321) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480325) (lf 66528037642281)) (node (node (lf 10671579287) (lf 3391829) (lf 10671579287) (lf 10671579287)) (node (lf 33539064487979) (lf 136354072559706) (lf 33539064487979) (lf 33539064487979)) (lf 119311307415701) (lf 110016824868412175078228012))) (node (node (node (lf 1122439) (lf 8121024568) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 12214902838) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3227913) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 128106595131529) (lf 59930430971973)) (node (node (lf 10404368998033204142098) (lf 3473717) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307680295) (lf 126456051843126) (lf 34638307680295) (lf 34638307680295)) (lf 16040730831) (lf 132506789388457)) (node (node (lf 123705863938201) (lf 3277149) (lf 123705863938201) (lf 123705863938201)) (node (lf 4094124077) (lf 128658296356966) (lf 4094124077) (lf 4094124077)) (lf 12617996332616565440534) (lf 9298240007368016167084))) (node (node (node (lf 630829) (lf 208915598639164) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 16643981317) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 117108525703317) (lf 3522835) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 92369177608216) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 57731273482311)) (node (node (lf 1946378261) (lf 3375425) (lf 1946378261) (lf 1946378261)) (node (lf 3825655849) (lf 119860189937736) (lf 3825655849) (lf 3825655849)) (lf 62128917192777) (lf 13355938164705535475786)) (node (node (lf 55528088969251) (lf 3506533) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 123709622395033) (lf 132507192090799))) (node (node (node (lf 1695889) (lf 17114833137) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 14362001415) (lf 129204227498147) (lf 129204227498147)) (lf 47834057990211) (lf 53332690051153)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961228892078224) (lf 100066832859176) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7315497035) (lf 62129454243941)) (node (node (lf 14832607389) (lf 3408201) (lf 14832607389) (lf 14832607389)) (node (lf 101717107974313) (lf 136353669906516) (lf 101717107974313) (lf 101717107974313)) (lf 6107619411) (lf 68727060930667)) (node (node (lf 99517413531813) (lf 3342701) (lf 99517413531813) (lf 99517413531813)) (lf 4228309039) (lf 122610245001371) (lf 62129856946225)))) (node (node (node (node (lf 73733) (lf 2040039) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 3391869) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 5570207763) (lf 3260675) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 11274616849) (lf 11879686315) (lf 11879686315)) (lf 99135754491495030974873608) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 3195179) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447589) (lf 128654940913716) (lf 103916265447589) (lf 103916265447589)) (lf 5436465227) (lf 108807751488355205353373736)) (node (node (lf 14966579351) (lf 3539285) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051482) (lf 126458870415456) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960776315028) (lf 132507057873069))) (node (node (node (lf 1122313) (lf 8121024568) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 14228168788) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 15301640209) (lf 4228243499) (lf 4228243499)) (lf 8560262138234951729288) (lf 13134550210374361710628)) (node (node (lf 120407194837147) (lf 3408183) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947558) (lf 138550679928886) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972615) (lf 136905372803273)) (node (node (lf 1008894837687255184) (lf 3342687) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 33539064504349) (lf 17047535718) (lf 33539064504349) (lf 33539064504349)) (lf 119311441764553) (lf 9298240007367613317292))) (node (node (node (lf 1417373) (lf 16980353213) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 2080901) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377247941) (lf 123710025195735)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703087) (lf 109961363914776) (lf 7583703087) (lf 7583703087)) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 6241361941) (lf 3522881) (lf 6241361941) (lf 6241361941)) (node (lf 66524279136297) (lf 128656283091016) (lf 66524279136297) (lf 66524279136297)) (lf 132505178595529) (lf 13355929156955920744490)) (node (node (lf 29140078370853) (lf 3424615) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 9150593986187843240088) (lf 140203907735759))) (node (node (node (lf 1433759) (lf 17114734817) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 15033171975) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 1585320401457348688)) (node (node (lf 118209782161559) (lf 3408159) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 125355600674856) (lf 3557187603) (lf 3557187603)) (lf 6241755205) (lf 66528037642343)) (node (node (lf 2214846487) (lf 3539273) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297257) (lf 123159664394326) (lf 136901614297257) (lf 136901614297257)) (lf 6107586579) (lf 59930565189709)) (node (node (lf 6641602578041397330052) (lf 3441009) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 120960977551514) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16175177937) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 3359091) (lf 30239321546787) (lf 30239321546787)) (lf 4228358177) (lf 68725987057755)) (node (node (lf 270353) (lf 1144052860462170336) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 15436144742) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 123710025212121)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 138549740404776) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 57731273269289)) (node (node (lf 6375596055) (lf 3342667) (lf 6375596055) (lf 6375596055)) (node (lf 136901614182553) (lf 136353804124246) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456545771588) (lf 62129722662989))) (node (node (node (lf 1220741) (lf 2089143) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 3539325) (lf 100617059360931) (lf 100617059360931)) (lf 6644392003) (lf 123709890977997)) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 12215001142) (lf 12685025453) (lf 12685025453)) (lf 110514274869385) (lf 6913024067)) (node (node (lf 1269787) (lf 3178801) (lf 1269787) (lf 1269787)) (node (lf 101167217803412) (lf 102266795671606) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 132506789404873)) (node (node (lf 2214846489) (lf 3490135) (lf 2214846489) (lf 2214846489)) (node (lf 104466222637226) (lf 17047486560) (lf 104466222637226) (lf 104466222637226)) (lf 52232641470487) (lf 139104127639725))) (node (node (node (lf 110512261243017) (lf 16711884985) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 15033171973) (lf 128104447402149) (lf 128104447402149)) (lf 97926090784102505085681668) (lf 9298167940976811278492)) (node (node (lf 83418980732527781374738436) (lf 3162383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 16107315312) (lf 11879702695) (lf 11879702695)) (lf 58829040083011) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639143) (lf 126456320278586) (lf 12416639143) (lf 12416639143)) (lf 53331750412365) (lf 9150666052579048063144)) (node (node (lf 87650737709102135901454371) (lf 3490145) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4094074909) (lf 136355548954736) (lf 4094074909) (lf 4094074909)) (lf 123709622493385) (lf 62129856897103))) (node (node (node (lf 385041) (lf 17114718399) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 12080021511) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172896167501956) (lf 140202699612375)) (node (node (lf 30238247673875) (lf 3326231) (lf 30238247673875) (lf 30238247673875)) (node (lf 97318524526761) (lf 126454038577176) (lf 97318524526761) (lf 97318524526761)) (lf 129207314768067) (lf 13208337187768711561254)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (node (lf 31339638497305) (lf 117661971955796) (lf 31339638497305) (lf 31339638497305)) (lf 8855446076609906966672) (lf 130857723322570)) (node (node (lf 88255274378863047984037892) (lf 3359083) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022429913244) (lf 51133398278219) (lf 140203773485263)))) (node (node (node (node (lf 1204359) (lf 16174948529) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 3506547) (lf 56628540153895) (lf 56628540153895)) (lf 4094042145) (lf 51133398294557)) (node (node (lf 1319057) (lf 139654621692128) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 16643981319) (lf 7315234859) (lf 7315234859)) (lf 1646665) (lf 15101321377)) (node (node (lf 10330428896601853558792) (lf 3375401) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (lf 14832771277) (lf 66527500738633)) (node (node (lf 10805829783) (lf 3244369) (lf 10805829783) (lf 10805829783)) (node (lf 1116994424494424216) (lf 125358956118106) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1531274456545656852) (lf 68726792429645))) (node (node (node (lf 188423) (lf 1144050660230742198) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 11275378728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 84672462880915) (lf 3383707) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 14228267092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455598217) (lf 1876069)) (node (node (lf 50031738740763) (lf 3375413) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772796951) (lf 119858981978166) (lf 31339772796951) (lf 31339772796951)) (lf 14027448523) (lf 128108608430249)) (node (node (lf 6509830169) (lf 3440987) (lf 6509830169) (lf 6509830169)) (node (lf 104466155389082) (lf 136354743648356) (lf 104466155389082) (lf 104466155389082)) (lf 1540282755446358038) (lf 139104127590605))) (node (node (node (lf 237585) (lf 2072701) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 15435874309) (lf 128105521225897) (lf 128105521225897)) (lf 125907571876035) (lf 53332690034767)) (node (node (lf 117108525670547) (lf 3293455) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 16912621692) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 129757741613220)) (node (node (lf 981871590655615122) (lf 3522875) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813353) (lf 138550948364346) (lf 31339772813353) (lf 31339772813353)) (lf 53331750395977) (lf 1925227)) (node (node (lf 93469629776035) (lf 3391845) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570810925) (lf 17047683192) (lf 68723570810925) (lf 68723570810925)) (lf 119311307448473) (lf 132507192090855))) (node (node (node (lf 9961593105864873607174) (lf 17114587327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 12483354682) (lf 102816082665643) (lf 102816082665643)) (lf 47834058006599) (lf 9371954918370892693662)) (node (node (lf 47832446984211) (lf 3490073) (lf 47832446984211) (lf 47832446984211)) (node (lf 797232803100295312) (lf 138548666662936) (lf 797232803100295312) (lf 797232803100295312)) (lf 1679437) (lf 15638257831)) (node (node (lf 14832378013) (lf 3162439) (lf 14832378013) (lf 14832378013)) (node (lf 8120639529) (lf 126458065109076) (lf 8120639529) (lf 8120639529)) (lf 6107603027) (lf 130857655943338)) (node (node (lf 99517413499043) (lf 3506539) (lf 99517413499043) (lf 99517413499043)) (lf 4228341815) (lf 12765561280206010400794) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 3187075) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969645944864) (lf 68725987057749)) (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 2080775) (lf 7315234853) (lf 7315234853)) (lf 44535120437257) (lf 15101272225)) (node (node (lf 88520954912905) (lf 3506473) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363446580124630417428) (lf 123157382692916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906611405) (lf 62129453998121)) (node (node (lf 12819095707) (lf 3424597) (lf 12819095707) (lf 12819095707)) (node (lf 33539064487963) (lf 138553095848026) (lf 33539064487963) (lf 33539064487963)) (lf 121510330671253) (lf 132507057873125))) (node (node (node (lf 1237127) (lf 991288) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 12483338298) (lf 26940786647049) (lf 26940786647049)) (lf 55530236715075) (lf 123709890928845)) (node (node (lf 29139004465171) (lf 3293449) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769540) (lf 59930162274341)) (node (node (lf 10404369013426501156891) (lf 3506485) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 30239992635415) (lf 128655075131446) (lf 30239992635415) (lf 30239992635415)) (lf 13893198023) (lf 136904835899593)) (node (node (lf 725166411895472272) (lf 3162463) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4094124061) (lf 131956831289446) (lf 4094124061) (lf 4094124061)) (lf 14967054551) (lf 8855504637150434525356))) (node (node (node (lf 9887797121271134814212) (lf 1711436585126035516) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 16644087928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 98966247473176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 57731273482279)) (node (node (lf 2214830101) (lf 3408193) (lf 2214830101) (lf 2214830101)) (node (lf 3825655833) (lf 123158724870216) (lf 3825655833) (lf 3825655833)) (lf 101553310987325458780586000) (lf 13355938164705535475754)) (node (node (lf 29140078338083) (lf 3539301) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665309) (lf 136904298930329) (lf 140203907735783))) (node (node (node (lf 1302663) (lf 17114833121) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 14362402902) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 53332690051105)) (node (node (lf 87421443301523) (lf 3244315) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 109962437656616) (lf 3691421747) (lf 3691421747)) (lf 5436448837) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 3424585) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974297) (lf 138552693194836) (lf 101717107974297) (lf 101717107974297)) (lf 5839151171) (lf 62129722712141)) (node (node (lf 125905692598437) (lf 3285391) (lf 125905692598437) (lf 125905692598437)) (lf 4228309023) (lf 122060556427466) (lf 62129722499121)))) (node (node (node (node (lf 172037) (lf 2040023) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 3416479) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 1812127763) (lf 3293443) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 11275477032) (lf 11611234469) (lf 11611234469)) (lf 12101532526851584983048) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 3244331) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 14966841503) (lf 3359063) (lf 14966841503) (lf 14966841503)) (node (lf 11584825526706189451290) (lf 128657893703776) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 118761551593620) (lf 139104127639781))) (node (node (node (lf 40134926082057) (lf 2040041) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 14362001413) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 46731190542357) (lf 3244301) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 15302008932) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769480) (lf 13134568226422339960868)) (node (node (lf 102814874558611) (lf 3424567) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835947542) (lf 17047142454) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714439) (lf 136905372803241)) (node (node (lf 1335331) (lf 3375457) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 131957099724906) (lf 68723570860085) (lf 68723570860085)) (lf 136903762043093) (lf 1957999))) (node (node (node (lf 1679517) (lf 139104060407996) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 1187975) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7822338331541218279556) (lf 123710025195727)) (node (node (lf 7822230218758660702340) (lf 3162391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288703017) (lf 117657945423896) (lf 3288703017) (lf 3288703017)) (lf 129207314784459) (lf 56631493189671)) (node (node (lf 6241624093) (lf 3547567) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136281) (lf 131954818023496) (lf 66524279136281) (lf 66524279136281)) (lf 123709085556937) (lf 13355938164155175485482)) (node (node (lf 55528357437477) (lf 3457383) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 9150593986187843141784) (lf 140203907735727))) (node (node (node (lf 1695903) (lf 16980582641) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 15033491552) (lf 129205167022243) (lf 129205167022243)) (lf 113812943986883) (lf 1585320401457348640)) (node (node (lf 7895918115861830975622) (lf 3244321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 126455112319016) (lf 3959873587) (lf 3959873587)) (lf 7315497029) (lf 62129454243913)) (node (node (lf 4228128799) (lf 3162443) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297241) (lf 125358687682646) (lf 136901614297241) (lf 136901614297241)) (lf 1744981) (lf 59930565189677)) (node (node (lf 8412490009117514285188) (lf 3457393) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 122060489179290) (lf 13577312605488242360368))))))
set_option maxRecDepth 524288 in
private def p2469668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc4194671997226fa02dcd5700b601d4038866f0c4a19c2680c69d1a0135766278a1a9ab721540f08d59944e24e41894d57904a2b4a6aaca2913f1354e3f787669aa3024c04686f30e22130422d8abe9a9f035c0924d4d9232090a6a5c3c91a9319fc42a8d4798ee27026a2c08f011a03f41bf81229a871f046a0c6a50dc534fe17b83128ccb02c433248ab9156271a69ec913138534ee06883289a730e2406b838c8ccb10cc2cf40ff83c2312a02dc05b00b203fc56986650cce190a69bc713106534d60d7867e9a67030418b4d31841e1b92639c5550cf9277610788190dca31cc504493f942a24fa343ca1513b903fe03a807110c619bc34380fe9a5f0d645534d2d87660e72455cd131156280a695c9a71392250a670c9a1143e282260fc56d08e6110c2d68c1f0b0d03fe6708acb01fe023c0468d191536339c0914ce180ea01c402d80590d1219bc4398648997732ec68e4c21841e20e6171824081ff2abc325860100ea01c402d80590d1219bc3248d1b1566039461080b101fe330c55140ff81ca2acc2b68093011e02340388a5f0b5e267c45789930b0e10cc07f8103024a0d2c1c08d2c81ff10cc07f801701f22a6c69788391556110c55f832703f22a7c1b98d2a9073024c046807514be130425c86f3091a338441c4d2f812602341a583751a5b20e454f86f30e32130455540ff811e02340388a5f01fe04141bb8124984315b46104d2b8e3220e2694c0ed0b5d348e69183149a4f0b8c3fd4d258ada161a668c091011a0df46684d23997224ba690c81d1585347e38788329a3b15b42c44d1b90e62b2a68cc371106d257627585fe915b22b44ae4d1785fe0cfa453c8a713a134562aa87f89a2715544004d118dee20ca687c4730dcd343638888329a17035c194444188821ae2684c0ed1a0f0fbc19f4d058c0210cc2d04d038ef6214a680c20f0dcd33fe2b8857318191df634f877d088a1ae267ec111127724ec51488e899f720845534cf9800e243444bca19112d22f645e806e85230a442094cf790462b4a67ac0ed0b6133ce14a8291083533c60d483f7083133be1c1825e99db02f418a4c7d818231f2675c3b3082922ee45d805699d3229450e8cd899cf0d2c41b4ce58ada338e060858899c31cbc1b98a9e99bf110c35c4c6d85fa2252609cc6d0d71225644a8c1299bb11cc2d64cdb944a31bc2c44cd98792215266bc0c10629335622186b913a6161a669c26304ce17b42f4812d026213342648c0c92ff285c4bf43e7885a141c23243e587ce01741f24cd1844a0972667c5110a1a1b22666c51308bd332e289846499931f5c5614cc786ce00fc0894cc5971616fc5bc4c1b8c6a306a661c365106d330610e825a92f328044bc4cbf8ee21b2265ec64d0cfd268e50a89a29977307c2d64cb99452267a65bc2a9064d32d617182429967313c4e64a33946629541b88a33106e2952658c4730dc532be1b58836936f285c4db48d186be20da451c06f11462342656c5550d0532a64ec8a2912e528ce5198ca8995715d432685ec932b265450f89c09953207c51f4ca782960eba652c7ab00c524664568918922728544894ca3993e215262ec02300423172650c45b0d91327e4538932993b229c4cb4a3381da28ca64dc69d0dc5326634e86e6992f0fec1d44c95939e2442649c2d1010532464ab8931943e24c24e7ca1f139d23be4e488ee991f116c3664c8d88ae1662645c93b14522552479ca1711e523d650c88f499131e1437a8c4a990f0f641d44c8586421b3a641c023003e31f2640c1f90e761b2a63fc45d00c531f62b6858a922b0ee442a48a99152245263dc4510b3131e63d8806298ef287c50e4c75981224ba639c8a513b531c631285fa927322b449c4c6f9156266a636c58b13a7274c500899898d70c5c634c99b18cf272449b4c6592ea318e50f899498c3309c49a4c5f8c0e215262ec69d0d7928ce4108a32928f22bc4a34c5b8042007c18b4c5988b613024bdc8ab12f5315e23c85ad0a5a1b8a62ac5750cae314e23c85ac924323e44fb892098a30be41df8312989f28a44ec4c4d88861af2625c69d0d7531261598268988f107c27984cf089225fc50b8966988b1b3436585150f5a018a621c6cd0d96145422f4c4184fe1dba61fc69f0ee61d5a61ec69f0ef61d5261dca1b13cf28a44f34c398a160a8c0314c378a1617f261ac23d13b228a44874c3381e203bc5fc4c31928230be50089de985b02c42c44c2b833e17ea614c14b0bf5309e45489d2984b03b419f4c23841e0cf2610c5af0b12307e4cf88af1325307636786c90e7207f2605c00703c6302a60dc63300c530663b4876f055a142c03148c985a2073a45ec8c91133015c44c88bc982f1f043724c15912a02ec609c893000d3046273876c981f02ec0618c0d800e302e02b8893142e22ea604ca291275301e3d387a500c530162728c038cd217da600c78517ff0f244294bfd88fe2fee270843097f3085410b8bf7800e01bc44b8a1911912fd6464806e97e72144453c8a714412fc6216876697df1bf441a4bed8e1220d25f5c0d70b3d2fa65f18be796722f961ac883697c720dc1ac8b3517c31bf44194bdf88b62f760fc86cc97b72c6c37e8b1e97b30dbc57a4bd786960c8c5eac35906ca2c2a5e9cbd3175e2ee437a8bc697a72f4c5d486fd17592f4e37b8709176d) (ReplayFast.packedGroup 6 0x254c45c406f937601ba44fc9bb113d22de4dd88b6918327dc46048a193ee228244ec9f7113926064fb89849137284c44d49079426241a471ca1311c5236e50988da916b284c45a49659432260248eca191239241650c890491b3286446c491b942e246a46fca1711bd23ee50a88fa919f285446740a7942a029a4b1ca1f1411071e50f81c682c3287c0b04961943e26b24a4ca1f1291235651488d492bf28a44d548c592be23124a7c95f129d23c64af88f08a07272428148cd93922332492c9c9136124064e489a688532804214429b94020a6a40cca11103123f6507881891f7282c40c48d5940e2062469ca0d1031140e4c485028853258c21448cf92c210a2466c96508510a6e492829a838f24040e3418b91fa062a0b0c8fb02c1029e46980a6918b2354053406f919e01ba460c8cd00dd015e4628056917f22fc02b48a19182015a003c8a1000d227e44f8006913b2274003489b9136001a6e9c69d1ba5335637c8cd4986700bc6194bf980622fe266fc6ff19bd224e01088929c170e1c70540ff8df603fa725c353106d03d601780f485cb022417241b1810e06c2063c01f018d079601081e483cf00840f340f3805e03ca10dc03104350866018821888f700cc23d447d806611f2224c0230891311e0118c46888f008c223444b8046112a2abc08b0aad010e00e804280830074020455981161562022c01d0089031600f80c484030a7c1004e45812239126a2c5c51a8933360158ccc99a31cb46684ccb8056332a2b4c0930ad1123601d848c891300ec244448b8076122a231c02b08c5013601a804c8ad7024c2b54565812615922b3c0930acd036e01380da81bf009c06f40dd804e0372070c02701c10bbe04882ee85e7024417942f581220bd20dbc08f036d06ee04781ba809300d402441bd811e06f2025c035009531261458c48820700dc0814101806e0402118c0390461041601b810488bf00ac22f40e3804e038a178c09105e1080e01482028373023c0dc422f807208ba119c039046508b601c822c88cb00ac232446180561182233c02b08cd07fe01481fe83fb00a40fe4e0f804e383a6eac5071ba90f9e01583e69c9307ac0fa828291271a7435386a9000e079c4498a171205391e40a830103ca1aea722c29d05e1390e0d78363082939060ba86491c7f01841f54e3d89ca1d9a3f1c4e50fc61d9a71dc047097d38e6272854293db28044f64e37808e049271ac7630bf924ce50a893293d3287c4f44e3384de0b5a718c4590da138be3d087670a0e1b22716c199075138ae2ba8b669c531e6c3ce80629c4f09dc1d348c7918e01ba712c2a3050535062398d409c471874710c3d110a90b0e16182c10679387e05e83d10629230e02b89bb118538762ba85ac9c37204c35c4e1982e61a6a70bc77510a52da63038b689c2b0b6412f49ff93fe28044e24897912e001a4b5ca1312d5384e15b82b5067938464c68969943225a2707c0ab02ca0382100c1cb04013836023811a839b07341d34e0b808e17640914e098c0e2142703c29f074d381610a86a90dc9380e26f85f69c0309fc1d34dff83461a0a6fdcdfb0dc535563fc89d99aaa27624efca010f7e277c3744dfd8aea2da26fdc8130b6137e63fd885318ee27ea6fbc4590d9137d61d783a702ce3062652c06f118e22c23dac7ad19491ece3d980610f6937ce03788c7124d25be50b896e9be31c346934def80be01743db4ded8e0620ca6f5c63f0c7a018a6f4c6530d06147c2d64de78aaa1f0437f87750ff1379637b883496930ee45a44c43988600ac3664cd58d3a33526f1c3551bc30bfc1f7833c9413282440c4ddf83da1b2a649c0391925377617c82f7164d375e0f08dd701fd376e54880829bb3206c4128b86976b1a7434f8bb4918f285c4634dd798c20c4a6eac42d09d5374e3718cb30d71338640c8ce10b593746013802b0b41373e4198aca9b9b01bc07988cd13ee23926e5c2f9062537262c389d30d79371e6d385ac98cb1bd4221849918ca161a6e2c7890d75370e17b8c249b831dec4284bf385c620024e8c6b917e627426dfc6f50d71367e2e68d9e932f28544cb85869b7b32742c34dbb942a265a6dcc58717e6265a452c7f9114a27ea6dbc9d30d7136d650a89d091db28544764db385ee33641a68db292ef28544bb4db3944224fc19f494592be25126d8c017015a25726d7c6f70e062afc55585bd1b39337e34e878519bd36b62aa81af0d0936ae2398da98b5a1b8c6d3cc2f13493696049808d14be01d425f84c1089a12326d1c87315a5368638488329b3b1bcc3818d9c9b3f1cdc62c4d9d98b22aaa6cdc36f107936660fc8aa298b3024c0468c589b2f28044ff4d9590362b4a6c9c6ff1b2311cc6c7c5550931363640e87ee9b1715d43268d8988e631cc33885ac9b0f07e4633c7250d99266e4cd8c67062936163b98d838d3e1aea6c0c7250d9135fe19f8c330679232e465806e9afb1c7c3644d7b81ca046a41dc6f3107535e668c8aca9aef1a144e3c9c9138d35d63ba88509ae7005c0a5895c98772f945534a1d98761d5a452c8a5143935c64528771143b28744284d6f954e2f945654d6d90362b2a4cfcca3062522be4cf88af143621526b5c1af1a5235a6338867e9acf1dc43654d65877e2152435c86b0ecd358e6af83a880b7218c02d4d61864a357e1d888549aaf)) (q (ReplayFast.packedGroup 6 0x4b42f64f4f833217f27a6c68309f219fa7a5c1650156036a7a4c2f90766390c1ce8f479292255a7a2c70510693d0e4168a6a9e831e7c42f4f3f9d9e2fd2676c79f0d9d0ef617c83bd19d93c3617c8f0c9e7b0104250428f8782214c147839a9e771e4450a4f398a0a15925b4c3b9035e1052551caa3001e004c00889b08213042433f46b58c2e2da2225c899117e25ac225449b82de0492237c183013e04d2225cf3717ea1524237849b0b5a128435a84210895126e2a4846f09353cde0c4865317e926d634e86fb0d79188e31188a113693cd600889889e6700444fb4f31906e2a3a797ca25138e19fa796c5490d051d4e3a9826a9467007c00e8a33021d3cae22d86d09e53116c2cc4f279b960eec0e98c0c9e4b15e404f85ae9e4711542cc4f2185f20eec18a88a1013223e409a4f1f887e2d9278ec8f311753c6e2b980bb0b113c6661788d28873231c5fa88bb0872225a78bc6a30d42225a78acecf19c615c62b88573112d3c4e4638bf51196226c45d8ecf08713c4607788949e1f244411e4f0d87663bda785c7310e422f2c50f8bbc9e1315b45c54f0787de2cfa782c99b1a393c0e46a89cd0d753c0647b88f91136228430a84389dff049c2fd42b985720b0411e4efd918e2fd445d8ecf088a163a21cc5710872161a6a2caa7153635145594efb88861afa490c135124209aa5c1c69f17053be62b886ab11f53bde0608e431deb324418a4ef384ea1da2778c56d0b5d3bbe1d98eed83521052775c56d11f53ba617c83bd1dcf030c18a4ee58026003c01c4ee38eae13d43af4ee1923a2fd276fc7a30d9d3b7601f84a29db71c7c3654ed98f0e154c3fc4ed783c21afa76ac5391ba93b4e35386a917ed3b461b48e609d0f182c7434ecf8c32185444c43bb85f20eea2c1c3171026160c35e4ecd83a6077467f4c6b818231ac6714ecb8a3a1342764c4330e421b32763c5710ae62252762c57d11353b0e5608a8511793b060f086649d7f1c645ac4ebd945628dc578837f167d3aee248867c8ccb273c49886bd0cca0c5a75cc20d04122fda75bc6050a9e19f275ac1d10d953ace1b488369d631b3436482ab03f93abe66785649d5b0b8c20943bb87763aae0ee83129d5325bc4b34bbf8afa15ec0978bf696bb2efc2aa8b5c9d4f26542c34ea5929626bc669839a9d4710cc750c1d10d993a7e3388c729d3b1a946d54e9b8e621b2a74cc7210e6e2d6a74bc2e31a253a563bc88989d27031c44e88dc8537077c1da82df04c60a6a748c13118192ade5cd8b7f0c9a2e3a4a9cab70026003c0088952943f0b8c50f4e8f8892001c4b64425884a147c2c485870176124427b8e8e85371dfc14d4e8d8d3a1a8c7464e8f8892259c4b788950d5211f2745c6a30d421a7401985871a3a110c05d8e8a9d1b00cc2928e8b88fa001c4b84e898c2a3a1e22285869d0b226c4c14e8391ea2fd2740cbf511b2031273fc5750b5d39f61b7836515e539ee73d835d06d22c2a73dcaf306a62bd251cc3b3147139e65d38b8b0c9a2e6273bc2ff067939d65d18607172914ce299853d097d39ce13f8df49ce3154c2a688bc9cdf34445c044ab895612c44084e6d93ee2f945044e6b81da16ca59bcb370ef62cca734cba70c0e2e62733c7b500c611743674e65859e0b4c0e74e639c521d9a730c7111079397e29e8539086139765758ae71bce2b7272dc19d0205396629985689ca3394472bcbc50ef62eca72ac7c10ea9394e0cc814c9ca32f147268bb29c9f2ed43bd86b89c9b1a7c35c4a7f94fe2efc3bd8bac9a032ecc5848bbd1a022cfa723c5410fde391603e866e9baf00a40138326953301ec03b866e952b200c4028766952334ac1a04a8d88ae12e2543c70d0e2a2eba026c08d00992a0e5418af506ae2b52541c36d06aa2b6253fc7750f0a2eaa53dcae101da2cba52cc59f02e6166202dc05b0c5a296253bc0d7023d29ce4a98607140129c6216845114d1291600a8a4494df327c4294a6d80be05322d4c5a9068129a63b38a2d0f7929963678a29839628a2530c7151069297e0f08c5094b317c43188a2d00c529160688a41864e0c9415481fe94730be41b081e1062528de1f78355082528be2738430945b1d9c151876e945706bc1b6841a94530a7c0fe4a1f85fe0fbc1aa820f067a28666458412942f0d5410782411a52010a50ac1df1895284e34089ff93fe2002508c2f71c8d283e37d8dd68037294c00d4a0d9482283a505ca3d1419282651a8a0a940f29645044a019492281a4fbca571401272652e89f6937728e44e449b1946226ea4d6ca2d136126ae52889ac934f29344d54989945e269a4c2ca371311254e5228984806b28ac4a94025804a00d2100c0290401020e1628e44809b00940264049804a0122025c0250095010e0428042808302140204045810a0112021c02d008501060168040808b00b402240138026020a008c0110105003e007808280372a3400d4a0f94ee006a506ca730035282e536801a94132a5400d4a0794fe006a500ca91003527de54c801a939329c400d49bb94d2006a4d8ca61003526b6543801a93572a0c00d49a794ca006a4c4ca6f0035261653d801a92a7297c00d407980f2006a03bc077003500ee01d801a807300e400d4035806a006a03dc07b003500de01b801a80af254c02b400792a6001a485c9531215239e4a988e69173) (q (ReplayFast.packedGroup 6 0x3d8e35388fa9ec31e143fc43bd8ada02ec1de4f4991e611ba797ca1b12be17a2793c94f144d3c8663788fc9e3f0b742094cd786c6335a785c4a508561182780c6250b39361638681e11b093be661388d2847f078411f4ed7811602243ff4c798f5e31e2766c43f09313b2631c859c9d7b00cc01785b09d331a944b14e238aae015c4c84e1f888a1e1c76b4cc58d3e323e3b986b894bf18e4794495b8b8e189479440fd81fa2c923a9c6e3102616b21e1c61d078621522c0c3c10a9f1e34429444b886634921dec0f30b5d0eee1b681af08310b7e1078e7685b71aa410486e4847310b42838460846f17ec7a585a081fb2c2407e836116123acc5e783bf15a2296c5d382f9046e2ecc0f08a5f126a24bc49b89391262309c4a388ef138e289c4ab8d651c46214c7b788f312360b6c11c8af085b72e9c30b8b790c0217442cc8433136a08ee40e8bbc84732e9c30b8b7914b6186c568879111322a5c0d78b6914560fc41f98bf5047233142e686531e5a2d9211ccba70c2e2de43c886070c02074c2cc80b10866044c086823b08de1af41cf86a30ea508de5848eb3179e0efc5d38237126a24bc49b8939126225e465c88ef144e255c6b28e2310a618045d3861716f21dc44278ad314ba08e457885d103a6166406580d508aa11744e4806303e21b2c398888c847318045d3861716f23d7c5b2861b077e2c245688a9714b600fc11c8cc516d228ac1f883f305be112a11cc601174e185c5bc8f5f16ca074c05881af198d08de5848eb3179e2e9c11b8b790c2e359451083bf161231440e88ec91b760be418a80bb1dd22b4454b8a5b0b0e23ec21984230d9a3c9c39b8f1e846f0b6c5848eb3179e31440e883bf05f204c45b2857f15a22a5c52d8ba7046e17446628af10c9a19543298e1f035e08e430d854f1aca351c3424239877a3c845fa83f11e9108de62881d1077e0be418a80b102622d945848ba703a6167c6b284331442289c4bb88ad1f4208e411b84a30cf210541f789fe85b7213c44687f116123acc5e78c5103a20efc17c831502622d942bf83bb0d5e2b4454b8a5b174e0b6c2e88cc515e2387c05981af0b02186c4618f2713e615dc23585ad19c226843558c770f26214a2c0cf2f1ac90b6e05883bf16122b4454b8a5b174e074c6b28f75144a289c2a78549138e22b47c7867f1f4222640d482db17e9074e300859c82631cdc64740fd96122b4454b8a5b174e2f447c9887f17960ecc1b082e3026203f45d981e114721c3449a89311b2e22a44ab8243047a28dc515841b1d7a104c01e82bf167e2bc40d181ad0cf23da44008b8b0f0e1e2444c8f3681fb2c2443f8bcb05c60ecc7d28b0906c20ecc6e581d303a20be418a80b107762e9c098887f17962b4454b8a5b0b022de47748f7f01762bc44ad895912ae25546dd897712923b247668e99178a1e7c365884b1e161cdc59f804d01fa17140904e999b760be418a80bb1dd2372c0e883bb1df23e5c46a8f270b0e1a94219843f1d321b32766cba714b62b4454b8f011cf22e2c2f186550ca604d47668bc50f3e1b2c36786f30e6e1c842198b651b222ef2766cf97073a0fc421c4ec98ada37fe40f8b8a92b72c241718fa08b032c245d38f610c5e3d8a098cb0910fe2f2c17183b302622ecc7d28a3889eb22d445f4131961221fc5e582e307663e9458483610766372c0e882f9062a02c40988b791efe2bc443f8bcb05c613d45e2879f0d96212442587371f4201345b2895b024a15544e38dfe89eb2c241b08ee907660be418a8dcb09ea074c0e880bb07760b8c766858115a22a5c52d8f9911aa270c3528dbb177a3b242c34ecd96120d841d982f9062a02ec77483bb15a22a5c52d8f970b0325547d044f596120b8c1d98ad1152e296c2c08ecd0aa619f427a8fa19f422c22098cb0910fe2f2c17183b302623e9649889571f4328dc4ffc821167d04c62bf8b0910fe2f2c171836107662b4454b8a5b05f20c540588fa11ec218043178b99026206b47c7841b09eb22b44e5413186c20eec17183b31f4a04c44df89550cfa19fc209854d0aa606a41f888bc8263372c0e882f912be17a446a85ed084e04c479386cb0aa613d437989ff0cf93e961b083b31b96074c17c831505c615f42bd8f27113a154c46e867d018e272c4568a2a9f473dcc24c4fa187660be45848361062a02c443f8bcb10b23d8617185a10b3a116c2e88b6515e228ac38b895912ee3d827cfc55309fe1fe27cbc5811f2e1ab446a4f9d8ade161a7cdc261024e0e7a7cccf970cfa154c45d8ec7112a1aac46a4f978c2a160445f88d51f2b1aac44d4f9396123acc5e74f9188d63dda7c7c1ad02ba19fa7c6c0b10b413e2e2de85989f13025c07a4f618866116c7b08b649f0f17042ce4f858c5e16727c1cc7712793e0636586cf0e6e117a64fcc9f1ac93dfe1b38cd69efb20845524f7b993e0c527bcc45b0b3d3dde2bb85ac9eeb35946a3867c9ce3022c7384f73997225ca7b8c81d10422cd27b7c3bf1aca388c429861b0f2222ea786c3631e193db64108af49ed715b42d64f6981fa17140914f678ece21642fb4f6592be26fa1dec367077a0eec44c4f63903e39e27b0c5551db93d7e2e68f289e9f3d3c2fb4f5d8f2e1b227adc6cf1eb328a43b64f578aa619f27a8c6091ea13d565e0869f175d3d4e1d98e428aa315443bb87f89ea3) (ReplayFast.packedGroup 6 0x2461c4c458012311260ec0091839018e00480629833002460c4c078012301a7c9c2f711a93c5606081af1fde3e4c0898f1511660112840c17502d20eaa7e7c34f1f9d41fe28a84609d3b1bfc3e08e9ca0fb173c06d507b8b9e047283cc50709d141de15382f0a0eb059c0a65073853e0a0282dc169029d412e1a98834831314840c44799801200d460383e1209627dc3cf87990036416c5f689a6a0b70d2c1b8832501a626b2829c35917d9412e43989c8a08b0c94194838303fd410e4158a0890af0f2442b4c0b888a10f4605502b8d3a40b450a82b9208514ae2d8852b0b5d28566258a152055410e75c8bf5047a0a4c44c42b9841a0ae4372502d83be40ae0ea8c0ca04315b42c581e11fde10f418b831b102a0bf481586bb11360a6445f4fef83b60bec18b4c9f81da0432628cc9f18a13e9e3f290229f270f140f1831a94a311cc524c5750c9a16b2085c10b083126161d982f9141d009e0d7810c801b068c706400b8c2e411c40b8ce2801329240068009001627dc4c2802710562942526c5750c9a16ba013c0271a2229326e8c6171a491cb63968fa69af717dc52bc5410ecd009e0138a4914ad29763e08a5385c60f246fc4a4990422612015cc7712ad009e006800b0012009c4c4802b106a0d2c1b4902c947b35ec2d840298f821fea013c00b001200340138cc31361009e4c2802700520dd419342bf857e0ad42094985801a002c0048985204128d63428a318fee106a4c2c985209628c40138029109a0c9a4c2ca5d14a60024005800d209628c451a82ff130a3fbc5038dd10c023e4c51e861714913fbe01380291baf0f641944dd19ba229265248dd7106e416a6e8c009001a002c6eb904b1462009c0148dd1144e22b441b8a57064e0ca41c18385076241126e8d04b1462009c0148fef10a9294e8258a31146a009c006800b001200a452983ef130a410c19483b107b2281c6e888552086412c5188009001a002c0138029065229241d8832714ba375c51388ad106e295c1c18385208b26244d68a2b05c64112821c00d00160024821902193ee375c41b4a5394a6375e8258a310696375a529d04b1462009c006800b001200a4810893f12b220dc52b832706520e0c1c283b1131226b420a841305c606bc529888514914086006800b0012408451a833d209628c4013800d0016002401483270706414c4c450718c1a2152837c56f0c1a1622825d04b14b941b6171906b8aaa1ffa825c81b20953aae1e28eaaa0d30ff41d34291878a0a44189506781762312832c6171ac9418e2e0859ea0c3185c66c505f84fa0eba82ec4f50081416e43d8a56a0b333a44ab505785aa100a82ac27d07fa0eba829c20f103a2942828c2f7069a0fdc078833e9dcf0f1c773504b801a002c004904a99d70d341f78ceaa09f063c082504d887a226a825c9f71c9628d2824c64d1a51411e1e480c10c2e4102822c87914a537466e88a489e5b194c796499b8182266c672504390f62972820c3151266288466c503f92760d02015c02b00521bcc366503d813204ca2a7c3cf0a9d40ee31785a092a322844a850398c3e214281bc33f18eb31d418a45298a5240d620f84cea06725141a0503181e216ba817c66b0bed40b66eb8a3093bb1f0435289dc9ddf0fcc77744f989ee13e46924157a05610540ac81571a3940ae0af815b1a3940a616e82c30ff5409e1dc8852a04b1934639429785820a5c45e502384fa1da26e8c00d0016002430086171ba2282a359cc7710a2318c4b186b30b0d408641b89f6a03f067c0cc83aa81f7049409080fb0371407635086a31129406e35086a3181929be5378314a03328844294a3785c628da80bc4731a85348e2b680c11a4634a280ac1250242063c0dc4d898ada3622809c9950cfd40464398a06a01f06bc806c3c90d0a351c42b500b944a271c69a50098f0a006a803c0c3200b111421e8c0ca007235450d5001834619fa7ffc5390bf93ff60c981b89ff70dcc41b4ff98f220f2c42b45bb8b7616726c1c1e31b053fde3d187a100c53fd610786a7068203bc44d4ff3870a3fc606b83249fdf0ec41944fed8b623fae6d386e6995332a42504409841e03b42398707007e33d44d289a9115223c44a28241022210241a14fe98e7a13027f3c47708f22fda7f2c3df07c2018a7f1c3ef067e3f864a288189fb30aa47ec4fdf8ada03044cd858a9fbb10ac2464fdb8aea23ea735c6531cd53f660b383ea9fa711a42398fd29faf05a41d64fd587520ebc15083ea9fa712f45b24fd187520a841d74fcf85ee0f245074fcd8772287a7e5c18d0d353f2615d81c504d138961d483ad059a38927e3c1f90d953f161e4836103c23ef27e1cdf1139e27ea7e0c3cd0356106a7dfc33f1f560fdc4634e2390a621441e683cb09f2388a7decdb512661aec7ddc81506253ee627984469df33be435c4fb783f21e8c3d08323064e05c40314fb5957600440078a009f671a8c17d88fa9817076c6054fb1879e1e444294faf8d460bec4b14fad862a31a42c4418983122fd27d5c33f057e0d027d4c57708d616c27d3c22506fa096a7d2c0b305fa0c5263fc59d0b3e05d463f4fa18e763e6602384bc982f1a9460b4f978d861b1428c4f93804e00ac2d14d7d88ba35f27c6c4331f193e3e2b785ec9eff070c146826a9edf1c2457e4d6783a2359a7b4c8f11351)))) (q (q (ReplayFast.packedGroup 6 0x2afe1b08eaa95771eac6be4aaf8e1a387a213c4271d192aae37d8f3a954f1bfc80b41898116062254fc41f1f7102360e5907280eb00d4008800f002626aa039c0cb015d01c601a8c9280b30044772403580b202345558cf7157e00d439b873b0e661c8c5658e7d158e2fbc561403580ea01cc038805915462a7c01a836521c100d641b803515952a7e01a8d6e81530434478899c806b2a7c03a807300e201645518cf7157e02a455d803507921dc466486cb155e074430b8cd1154e328c0484cd180ea01cc0388059154620846618aca999302345558cf719422afa569c6530b592b3e22d85a080b301646a84a9f9b462b3a049c3c901230d3469f408d9a5e2a7c41880a9111620cc569808d0126024437987031992204254fcad310fe2b2c4198cf7157e2b4c43f8acb011a01cc03880750de61c6454f8fc721ad2b4e5698d6d1537208c4138be8947b318c69242258f0222f2047c5550dfe1f046aa9016811b33dc55f87710f522b3c01acd51006a01661a58cf7157e0244046805915960dbc54f81f91b3d01661128a9f06aa33ea01ac035155e02a455d8617011e0234039807100ea2a8c6a8834b1b2a0d841a6885706c62a7c5538a21153635146688dbb134601642ec856d1a3a2b0c55580b108e628f26cac07500e601c455183651595354641b8d2f9b2a2b2a690c8630bed33be1df8a6e99d303041a88314806b2b4c01a8d6c987733a44d0422599ee2afc39c8091011a30ea01ac03500ea01cc03882251aa100d667b8abf19de34846d281ed006a032c69788369b4b339c6908091011a367e6ab825e9b3b035c6ccc381064d089667b8abf044a2b0c6cc8d9d1065366667b8abf1a4207e46cc859519ce0c9a6ccccf7157e34840fc8d570d9933be1128ac319de36bc4194cef99ee2afc22a82251a4233bc39d86cd1b4a173c54d8caf1b3133be1128ac31bda2aaa62cc3c91ab130ee0fc8cee95670efc4294225815231646908cf7157e1c94048808d00e601c403a8829156620745658c3b0bbe08945538ce704be07e47258aa298b3348467b8abf00e601c403a8d9f18b2116c56585cf1b0e35468888a9a9a432a7c6e78d2115961c645558d510b9e3fec54d4d21953e373c6908cf7157e1c143838acb1b3e2aaa6e7cd951b9d44861ae8834a23f0bdc819d03313c5430634e90c0946f0ee4813802b146d44760e581fe92a30f6442f43d392a20f4a88dcca5008144663f88890a22f173c2ce511581ae1682889c27f0ed140661e48fc52031386e63189cf1c35345e1f78d169a370e042e780d71c6d33de67b8ac315a6346c56388791a222b2a15bc41508360adc1725111995e2a8a68dcd1b01521fc4569910f90362242880c7430981346e5698d1b19ee440270dce1b0b0d443617b8340a21725842f451098d46070435d4cf999f20862883c3b1064944164b189a0a207273c35c51019a222b0a87fc2930532106a87ec8b3008543ee34e86e480170d8c00550f98ef61a7c68186bb0762074419150f78f1222ea87ac23304a943ce1e490f185ee0c52160c2c117e929c622a8a70a1df11cc6fd50ed879a188442a50eb8c3e10fc2c34d7988661632054cd7915a50166047808d00b2049409180a901c13f9616e8fe4a1d31e3417087fa9af321ec565887d158e35e441986f30dfa1c545618a9f17ca089455350e78bd2214426187710ecd43964108402a1c7210c19250e190422b2a6bccd79153532d638b803f06da32d26bccad310f635e265fc433197d437e0fc8322a1bb148429687f8a1b7139c2fb50d9898617da86bccc3154510462088d12946328c434150d58ee21fd442f83b10825434e0a583aca1a31dec35d4d2f811e02341a5811b01f234ba867c98d0ab127463c289d0a19b185c6dcc7751b71432e34386e2a19300ac20a50c78c2e35d2862c14b0bf909661198258a187379c30b89fb18ee35d2860c6170886274285fc6ff1b5542f64e789a0a177258c49e8c24844b0244046822506f6097262cc72318b142e621986c8a16f049409180a9020942d62198cbf10a130ee85a8ac3105630ea85ac5a510661b4c049808d00ea1bcc38190b1155542ce06b859ca16312fc7ee84c0a15f12342178766a15b1e8422987670a7e10c2855c3d9074d16a640b85a8a15309fc3b648c9864e0c8c0b888c8a14f0c8c852c3d507ae018a851c32706461b2c36681710a2a232615680628ec31d8415588c91be9428613e87e90ed1427e13e83a705aa1da284ec3a9075e05d415080628ea7313c65c8752a1370e0c1c28048a133145c0ba80629d8b15ec76250978b421b1c1944fbb9b6a24cc7dd86bc88831e3c2205095954e00440078013141116ee31285baa127008c01086bea123015c4fa8792a11f034406c814e9fff3ffc2fd508d8186421c4ca8d1c930313444c088f8a1172a6c0088013001e26b2844c2f7069a0cf2843c1ad0c3219fa842c17101b5420e5798b1b16162c7c50f8b0c9fef2e0416f8b409fcb0b8445e4f77883a3dda004c0091fc931e60048c789fdf00247fb4fb780123eda63fc00918fd3b960048ee49ccf00247334e73801239ca03cc00900f12a660048a989cc70024731405b8012016a03bc00900ed00de004803680f7002403d4039801200e201dc009007537ae0048dea8f6b00243da4df5801237d2714c0091c51306e0048c1a9873) (ReplayFast.packedGroup 6 0x2f3417187c10eea37e28ffc121024605ac07051fd8d4a1b928fdc833178147968f28b6ca3f32d945848bc517a22ecc5c58bbd167e2bc42398cf7041e03b41ad9157139939ee73d8834a3ef39f441e51f592a2222a8f9c6bd23e320cc5d751ef90662f3a8bfc38322fd47b61c183229a472c245d98bbd164a348c59f4e9d97162d945e58bc51d3a2ef25dacbb517561a945d451eba3d62e2a866d0cd178d47ae5d38dd116f143365e08b75219a2e8a8f4c6ef039d479e32f888ea3cb185c5cd51e386460ca41c080dca3c32c6c59091df9bda2c3a4eec2f713b9477649e883316762bb46688b86a0a7414c59051c9979247245d8505396162c7c8298b18a3b7050c0b883aca3b32fe419e51d788060ea28eac5170ecd398e03184df1cc5474e3b4879b1c5244c68529130832b06540568104a3a31ccc65051cf93d2276a106c20d0f9a1b928d4c0112351368e3528da2a39b3ffc6ea85fca39734942c3856f16f540b60f5902ca3931c248e3c3651069471639a88c8a36f171c8db51c3860e23528e0cd9712f21fe465f8498a37f170485951bd8b82418c06b859d0a2637ac00491bb83ea0caa82ec1ad035e4172748c12d1d21418e06b9062a373318c2c351b78e4644e26c2cd850ee63f0a8dac3bf15663c9e793839ca367180c67151b18b3e296406d422384460d228d7c4e70ecd46ae1e48414a34f469c8d551ad898617a28d5c19f0a820b548d4c00f002627228d3c541033e0b5400851a585c637e28d1c16d036d4686009800f002228328cfc71515fd467646388b100893bfe48a839d0c023bfa178c25d04b60a94178519b80c611742cc519998ee38228cbc8f1144d0dce1b9883ca32b172c8a0859c8d2f0134090811b0d2e176a095c6630255464e17588109d9b13e4766519181a60c928c7c60d0bdd46364058805055d462e2fd85f70286137c0315189927e23ec3538d7e9923104c64883129c4f0f6c713518786e20d6456c4ea78c06110c7538ee4a30b0a84142518399e239c28c0c1ed0d990eee17183baa2ff07ac191427b84f60042115c22b043e1d2a8bec3ad032e053a8bdc85f22f30f748bbc3db00c545d626488bc9a730c8c69c8328a2e72c6c5b78aff15ce346c5ad517184e60e9a8b7c34b064e39ea8b6c7d30faa003a8b5c7670eda0b3c3e98f34a2d3032c88b5167a2ce2bf43828ba8a2cf1bdc3888afe8ec32e8c3018b94806b00d43b05099806a426284dc0352135427601a909ca14f00d485350a3806a428a004c035001131e601a8c789fdf00d47f74fb7806a3eda63fc03518fd399e01a8e669ce700d47394e63806a398a008c0350021003e01a800e802700d40094deb806a37aa3dac0350f6937d601a8df49c5300d47144c1b806a306a61cc0351871311601a8c44809300d4024404b806a012a031c03500c5306601a8c18980f00d4603505b875a0e9c0cb905aa2cb00d402c800f0026004401d86f0a2c700d4318862d00c545860b68ff0a2bf0d945f7515d86ee454e06b9152a1a31a7c868515b85560ca2799c03500263cca6edc0350cd219ac6ed48c9806a07e47e386cd0a2a23228accb3f10562ef28abcc4f181244dc40a8340a2ab0d6441a50a5806a42928a9cff1064e4546154914f82ea0fa28a6c2ad05560caa8a5c6171b81452601a8c070ed1451e01a80631836136c2fb4f35806a004c79a514582d23a2a716c19f1c593e8e7d185b0a28716742d085c708c1450601a86370c76018a89fc62d0bf944f63b68767059e0a0289dc173064944e601a845b1e521b243668a590a2e0aac0315137841e1c1c3734da788e62a9c6d385b2a26b14dc21784e8918b00642718282825700d426f80630c5604f42fd40b99132225c05c812b11893a2e0ca8e8aa267067c0cb85faa263050c1d6512f8dee2c6a6a2c7411a8944b61b88ad686bf0d7c585512b96420d64585512998ae35fa893c15700414496107821503c9448e1e582e10825444644f8908a07b17bc2f48185207943865108dbb1a4943060cd80aea15b0e1c71b4f398a5e3ce2839c0f700ed411e1308756a05b088412d501785520e9a809c8bb123609a27fdc03509ce137c0a1814b00c61d8403c4fe788e61be46e94cd58ada33527e7cb0d05fe2c2a7dcc879163d3cee28484ea9dcb193433e4d07869a341a761c56d1d73400c4284af5869a0d8457a4eab8bfe17dc0b4814c9d1b01743244e8b815a0532727cb0b15ae2c3470fc35707de2da26e7c70b1b1f110c6c74dc38df21bd45af4b8d8d3a36fa35ac6b516d618345c645058a5e14142b34daf87ce17fc2fb81690a2619226d2c43d1afd368e78c8d429b3f06bc8098ce2804f03041b180269b2b06e40dd816b008e04826c1c17107d535f62b68ce1103211e423b89451afd35be2b686f508e6110c2aa8fa319b935b61a682f701da03040d78c251276043263acc751849355601a80110026003c5034d51886612f26a2c04704b934fe1698059806a0162212c813084934be2b68e8a9a471e147e749dd8e02277267dc6f921812b2e17b8aca99ef1d3c7274cd186a2370a3f6c77f1b051fae01a816500c519163f580810fd91906320805f0c890ef606083bc99931e146fc4021804240b2605c021181510261aa8408994700cc7f34c9380623ae226ac4d521592b2e1a88d22958f293c761498586c22612561c363208d)) (q (ReplayFast.packedGroup 6 0xdae1a9836b15b14b2e730866122de17dc2fd84b1095a0f9c34d818d24094b263f492c79c7201e2962c1b920f54b0e3f482710ed1486e0a38076a27f2c04448427b985e486a0ccc72f0fc609ec11c846122de1d9c89f805f0fca06647a2427b8fc6332c23283e700c21db47a7827b22794b064538ab2a57f10cc1f385f70cc245b295ec1f506454aee9179052a55f2acc58b516d90664332729c53b1ba9366e331865f00212c065808d9b1ffa4abc94a874100be141c8b785fd1e9e394c8b68766a55f2c043e784b11b363ff442f8803255e115c7c2800902e20f8c1509148a46b0efc1cf4e3984f61da26cdce391b363984445434783de073c19383470461366e71c8d9b252a1d04283846322de4aa42ce868b24694ade7a784df25664adc2fd52b3827a051c95980628b7316e441752b78cc6222a957c3e70ecd366e71c8b010f9e12c493684570b3a366c40186f3256a198c95780fd23ee2d326cdcb010f9e12c4936859d2552139422b86f3256e1f548b68f351b363cca95bc769255e09ec95c8271256d4ae60318281019e01e2957c0d901a2018c77989891b3627da954c5f7255217f23e7c2390e921f3c3b3526d88ca0f9c02f80610bee17f47298fcf802a44f271ccb011f9e144c9579295104e0d7458085131e1611842568e39255e1f4466591631de64a542cb86010de62a543b485f304e20a7c1508329256e01dc05780f71cf62a0c9368b4d07de2cea95bc00f1da33cd47998aa31da2269a7e7cfcf09622c043e8876709be0f9c2ce8863256b17ec90287eb01564ace7798076a56348241944fcf96021f4411c87669bbb37747e752af8e4e4ab611c8a94a55747347c292a983324822953c4770b5916a62d486e696032c04657523986b248bc585504f824a291482781209ca32ecc5e28bd11ca2229c6e051f18bee4aac1f3516f8472118428985f6960321d45804ffd8c5e332a580d2a7096221f44138741096a2c027a2c00f029939863128cca9603208c3798e610cd619a46ea835d08663ff45808f449ffb0d742198ccb08ca4aa42fe805f069648247fe812515053d1691c91cc9cc30d7421986f31b5e4aac580c6010b2e2c021aecbcd160e2cf41ae8f4496032ed49018a211b6a47c467b86bd17822c040e8916f1cc14aae2fb920500fe37528fdcdb519ee47ea954d2ab255247c2955c83d17814aa63bd8cf7184e486c4198b4ca54f08e423085131a414a1e8c38de4a40749ac42a8dc11691393e7278b169abb480c6ae9286a54b206c44652a38cbe150a950c83f23dd4a7e5da8a21144636d44f686b917562eb472a8ba8a53b47dc5e751ef8de621948f74db996ea2f045e38b871b722f3294dc5ff02d2192293bc42d0eda48445f883a50bfe067c93b4cc5a4be47c44198bc1198a2f1a94cc2770ed94a5e2a18012a52b1cd43a08460a4c7100c0cf926297072e0c5bf4e398cd21f9c71c52938fa21da2948c0ed1b654a3e90882770ed21db427287ee94bb0e942ff45f197822c145dc8bc716421dd452e45418be21d9c2a087eea51b2d346b28b20a5170a841944d9f974e2de45928d9f15e14a2631580629b7315b46dc5287963e35d458e528586520c8c1bb80dca5072dd45a68bc1170e2ee4590856d1a4a1a9417c8f20a50305cc0ba8328880b01fc2025203a4062c7a16fc2df1e8949fe314888ea4fb073c03c527b873a25248ee42df90aa0b7c510527986ee0c9a93bc541002549865d78bb90d3a4982938c19b24e149d631792738c4a2242938c19724df02bc03b526d85be288441a926c9e8b2eec5e68f45160d49b648a8b4ca4d724545a242df927e20d45a68b0517720b7c59d52698c5e1894445440581021012933c5b91d1617fa437d21510dd49964198baf169a2f045e6877b2436309c67b526380fe065c6ea85fea4c32ebc5e689d1178d497e4ea8c6f10662dd46928b86991f20cc5e6486f939e31dc4288c8e90cf21bc433525da14a0ca2691cd231795219e8c5827710ce1da292cd24d24b2117a92dc8331e6548162fb85fb04724824902525980c244f292bc83313ed14e600785392189495686289c8a4a730a491e85f6a4a32f3c91dd23b1069493e17c91b4a49b141c216845ea4970dac5f74ff7965a3fdc57c52499e423492923cb4d16420be41ce5245978a2d945e58b8b177a11cc2b686a50f8236a2921c0cd015d49065e28775179534b617c8d2ca47f2c946618bce871f04741c7523d9baa10b403d523b967e0d4c5925239a412167291bcdd50bed48d6424888aa4670e041925231841e305a917c365069a2cea916cbc5179639445c58bbd16ca27346278aa694db004c0078a6d08c948260559208a19b2dd45e68b870ada4332647cbb11786323c5e4522b94fe214a728ce5117a148a6256850d08cd489e02f806107d14896252842b08c5392e5e78b251c962cfa911d213179d369e5e38bb916c22f0459d8b8715da03b46d35221979a487e5b18ded17754876613921b9446409a90aca7f242a2ec290cc2d1242f09e40e7521597861dcc5e45213a30e20d2657c6f323dd2b6e5a68caf15b5484616a82cd0ed1483e5d98b091a1a2f3a906c835179d482e0cf81970bf1100603f8081080148260b2814ca40f03f45a84d0f97162ef46878b64a40b12c42ce520396362c4c58e8aa7161d48060e78827046137e65dc8b051782) (q (ReplayFast.packedGroup 6 0x10cc3798edb08ca118c914922500be47d439e87430e564b7443789c9104a2802437d0a9140e0ec45da921510de1ae461389cf144627ec9158b0717762f245e187c11be1281e1d381cb04f521be5da921517522ec45d68afd175647943e082e310de4b22500ca0b1356269c00d8a071402283434e87851b6e374296ed0c512a221ec97289c92152191495191a904f246961d383b1234947d676d8463033225448fa872725ba221c41191f4a5bb3b6c23191f50e4e06644a892a125b21bcc96e92e70e4e2222975c011045209e4974c6ed05ad4b9e93e92bea5bb066495092d9241f1bb43b351f58332483c96e91f4a5c733dc4538d02a5bb4a840cc92d91a41483e76d92dd08c61d0443e920ea5bb066495092d925ca3b6c9129229218a1d1c96e89c9215207ac32292a325c54b960a486630bf14b8e90b821d23513b6e0cc92a125b243144a886c51db61cc439087391f02017c13d92a5076243144a8887b25c21bcc8d2cbd1177a2f2c5848bc524821f048d24edb8332254497188230d8a3b6c4445217a42e0042971c19925424b644a88d211116066495092d9218a1b14690927d0bee197c33189c9044f004413c81cf044e20ba970d0a900f64b7e3b382cf0fdd4b7633085f6a2ab385c5108687182e45545dc52dba4da2cea96cc50707ce429436283a7075249740a587eb04ee09cc91e4e458102391296bd2a90b394b567e68bd0a5a72d445de8bcb1612287c59f5245a48a2de2968c62511194b3695491cd1baa01fc9044d53859e35ec6a94199907e06627e6cb51177a2f2c5848fcd167d28de3c28a369b9315b46e452c993f61fea870cbc90c2e2e8216fd2cd177509ee1948323070a03720ccc19904f60b7c3178ccd0e6649fc0cc827b05be18bc666873b0e46180421986f3104a20cc5a68bb9160a2dd45c390e124e7209c59d50e19bc628f449e42df83320b7c38f827b0e4649cc66642df995e09ec0cc90e12592116c41285970c021b1421986f31aae2d345e68b8725a21cd4582882716760ee41aa83ef05bd378e1078de2a5a32ee45b0847317462f34379874b178e155424c897512f231dc4e2928d0d0a06bc6cc8aeca59721541dc8cd916194b2628986010d8a10cc3798649104a20cc5e68b75170e34946dd8a2125024a32870c27b08661bcc41288330c4a2dd45c38bcd169a18045a5d0e112292d2642a885116921dd448a8b4aa41b01dc90652b990c21da295acc930dcd49f632e85f684f709ec657527b86d220d292cc5cb216548de3ba87fa9e0f3c1c5a8508396a22f4492090269e133c245bc502f81aa16726bdc4e51af5295e2728a569a7f0d945924adb86ea0c8a536d19507190e7e272865f0bed0a163b48d3f24fa1fba13dc19904f6217c43a887715b60a144138df9104a218c2fb85070012208c09383b108661bcc1cf8be914d90e7e37984b1096a1cec1cf4df98bf617f43348dd4873f0ec48418ddd024e059c904819503720e7a56dc86304f6217c2fd85f702ce141c03182a110c24522536cb4d16c22e8c5dc8b87178e2cec2aa847307de12644ba8949248d0e7e08e8adb24f629b48fb8b051772287c59d42bd970234a457342938ffe0a4c3fc426b873e0e7415e826a84f709ec3358285205e17ec28385bb90c24aca142c66b00fe48da13dc1990de637e422e845b050a19842fd92090b7609ec602882724b24aae007814124434b0c031427b90fa208c9108833169a2f045b08bb9170e2f1c553877504f549b65948ded16694966964920d9e663ff68aa9094850b22446fc8285180a06643628ffd227f218c2fd4ffd8fa21da471c8ffd227e399a142c891033237e443182849fef0e2408d428588b61cd4026871f239a48242ce81270d8a1bcc2fb8dd5104e209404081950462177c1428e67029a06e400a811b050e0d2c8c683b1107a2d345e08b61160a2ee45c38b3b05fe1a9423983ef226e0e744a789e29f972d0459683ef1fed3b465948cdd166937e6768866103321b1437988230bee17ec9269209096212d4256873b0e661a6c0b181b71d1604844138fcb07120ca41d888331bf22f1a8f8c2ff19c13f2e6028fcb08b217ec4308e390ed23ff4031913fa5863d127fec05d028201e41404fcf969a2c145dc8bc71f9a2cea7e5d24d24b20b3c0084ed19da22242142cdd5010201740a08285039e48f2768c1990e6649346904b0195b62c32536c3ef1671088e17f8b3a833344fc7fe8b0103323d3c11c84b1095a088c44786631f9617ea111d13f1ffa06647a783e7047212c47c2807f1baa137c33588612569066689f8ffd16021bcc1118a6d25963f3c42f92050d16197c78092a902e2137c11c8063096a0a9c15482a103321d1c8a48d3f04aa0d2c9064199a27e3ff47e7885f044629b4902868b1e024aa426f80090cbe066495c800f00223b427e7c223227e3ff423283e700be01842fe8fcf029929b6111913f1ffa2c0453692d1240929b67fe926c844744fc7fe8b01254247c496986610cbe19746ea85fd25524aac2328a6d25aa017c03087471d16217c41783e306ea088a955c68b25554b56232846300be018425884b50e5e0534745801510be20ac34783e3023a0e3452052d3a27e3ff48f88b0125a3218c44752cf95962bb2966c61717390b3e3b382cf0ed94ae63f28e390ed209c495c859ca27f2c0489f92cb1111) (ReplayFast.packedGroup 6 0x381e0d48bf49bf320cc9414db784e60eba690c65f0cc6004a5ecc2a7074d080e41f8202941f0bdc5074203840610b43e785f6935b41d4958486b86de20da114cb5117a20ee4114483b90be11448bb47cf90c632ba3b2c26f074d1cbe419874c8cbb15b466e428584de091c157422786b22f62110cf4f1af60b3c0094203907e089c0cc831f25421bcc14282210406197411382851af61cbc43592de8e5f4a840cc883b050919760cc82270e5e197494a85070bfa0e8c401876a8cbb1cbc9508199044e0a143b2831f0de619723b2d0a90bea21ba32ec7e30a0e45e432e87e30bea0ebc13e8765096a4adc29c472f844e066418f92a10de638043e792950a0e1cba3e7c285044e066418f92a10de626b232ec65d096908863f185070fc617d443783af04ee09f4031817104421f3c29c49ad907643147a7916b13ee49ec4d8483b8bea0ea23f1c5fd07461db23e7c19d015d1976335814b20aa14e2142c2270406066418f92a10bee17ec8c5850709ca09dc3e79295074e09dc0a48c2905520a140a490a1002219723e7c31f044e06648c582770bf605242fb84e525421bcc1d38c29055212d47398e650021197679980751546457c00d44b5a3ee27da1a9c21d05ad089e1138cae84532ecc5e292e317a1089e114822703324a846fc814906a612d43a08239180600443ef8279043a0bac16b44b58452080c431819925421bb413990170cb90d4e0cc8df9028605241148015044e080c18f92a10de61d1c3a284b1096a20941a9864b0cd219840088279074e0ec43e783db00c606e422b80e1104e065482992bb023a20d45ba8b3b259e2e1a3e7cdf902920d4c3348011043a050c95f845700c607a4506474d97822f349718bae86a710cc2fb86ed0986209c13981e9141a0e9c10283b107b64854829835323924a7c915472fa18a08864fb89b1044220d2113c2030d8a08a411387350cba0c7c377c6f325391a2e0a183ea8cbb066443185f70dda375413980812401089e0cc82290d8a080c3458889111e217c1ed86ed0cbe197433182268ddb17dc2fd85070286018a1a9c35316751a2e0cc822904060c7c9508d211bf2050c41386c50de6141c6ea8063010209cc5069201074e081439d83b107b64b6c1a992391069118e1fa88c686a72f045e39155179908a60cc92531daa43144fb92a1063e26c441d8221806e00e41a5835306922822101c1992542080c3f18fa70442118c114827f002205241d744638e4e1ca43e7424b87b6217a114c203044208a43978239241d08a6101822103320c7c95086f30e9a12c4125882b0dda08a43b4850707ce17d413b80630b3a05c41d4424b9852495a110c20303324a8411086ed1ce5088610181991f4e20ac41187250fc60c7c95086f3044208a428385f507520ebc150806302e246a40ce926e845343146db42218332208c61489c88407066418f86f30d1608843938729047211848e690c500c2080c92b822910be0e8c8f442298d160664110872722de08e47a786f3063e1ca4862882324ae118403082030452197c44542218d1606649508463239a05240a5882313921bbc397916f111e088432f8011045209e412592e88ddf47340a1874d08ae018c13983a707b62222231c68b03320c7c232846307ce018439790c51e9e17dc10188231392479c114d21704520042345c199063e1b14392868b239a11740a4814b0286018c37789ad141b09cc0e749ad80f6381a345c7230e4a01340cc882b0e3e1b1418f843308be493402f90c50bfa3d3c2fb80e10c96208c41486ef1cce217c447868b0d1e0ec41d18389024a073c4d68a0b136228345658a089ccf20a43798e070cbe45b2703c82b0de61bbc90b8db79cf627da665cbbd16122d945c58b3f08122bc24eecbcb1612277459f4a1d8eea287470b4bab85ee368a123c24705ad2c1e7ca88ca815303b40544a078792385a437c27f075d0c7e0cc92a110de0c7c289859722c60dce8528e0724b90c7e41f819912a221bc18f84b10b2a0dcc11c916f218a2c1c5d58951140d2eae3798749175607ac92b4bab8e9236642ef866711152c1e437831f096206642ca83730d1645ba1b9c6c508ba497218fc19912a20dcc18f8a079046222a4d5c823110d0c7e437859d01a203640cc92a1140e0c7c4fb89a71a2226aa18fc19910de1bcc95089512166167406c80d106e6281c5d5850708ae012c3a48f4f160e0c7c601888a940f2c1c37986c508ba399c85390a5140d2c1e3798b070e8a115c5d5d257214a45c4031437390de167406890b303324a843798bab199636dc3938729047245bc7a783730cbe202c9754db7a54206644378ccb0b3a2eac0688db704721d348b78f4f0cc2197c4e481eb0442485a6dbcccb0b3a036485986f308ae429403183a704ee09cc929882b0cc2488a665c59d175603448598ccb1b6e08e43a4804b22de3d3c32f831f13ee26ec6f689aa863f07ac0088279043a0bac1d3831f04a936de2ce8ccb01a2036485986f308ae1d048528063074e09cc1b9c9f7135a0dcc4c44ccb9756034406c874508ae429403183a704ee09cc4e4866124a52eae06880d9160f1bcc362845d214e42940318a0786960e9c139883513ed21be0cc92a10de621bc2898ccb199a42943628737074e0ea4194814b0fd609cc92b4a0186520464191486f83324a8496c90c512a2))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c0408079091610c2720c87d0e6a28a478591631c823e5643283a69e171cd415488651b713ace154928f1f4e3d02746c7351006399651487689ca30ebc16b8149002138ce4a881fb183537e62f983ac9b7328a41d34db7a14a0ea26b6c4e708621d9c29f92de991f42a413f81cf09ca1da416987ee97fb458c2d04b4b94021d5254ac5fb0bee050c26d80629403180486c4629829630a47e883a90bfe458c2b581750a1219222f8c5a120fa1662128cbfd00f507f6514825103f917860078f328b731f54811456b8c4e4a2225ac4e50fa61d9a258c6250b3112b62cc85a101ae177a244c2a922c51196270807a87571384009438f80c23a3218fc5ff0a124294179c3a9075a0b3414142879136247a142c2a907d5094615483aa8453038440e80e1104632ba101c013029217fa0cccb65174e41ac5e540e1907e08a407082030a2611940cc860108661bcc142882510ea09446624285845203841f382030a26119473281990bfe18d400b846709623c2c30084330de60a14933814d00fe0a1c96f8cc4850f08a407083e70406144c2328e65033217fc00b8635050a053403e8f0b08ce12c49338c1b0c022a54232801908661bcc5da828724be37e4004918d03a247ca142c22901c20f9c101851308ca39940cc85ff183648a478592a107b64a640a482f30e8e19142a1801305ce0a12179c22901c20f9c101851308ca39940cc85ff0292306c1ed92291e164a844018488833308a40708e6503320bcc43d8dae85e70bcc11482030a2603840cc8f9508ca005c1f38e650c0210cc3798daf0bfe18ac8aa42f38452080c28980e107ce399430084330de636bc3158063253239420ccc22901c2080c732860108661bcc6d78caf10fa20cc930411587922c82070c0e1022a21cc179411581c204540cc842d04523994101851305e621ec94d42f38406144c73282290d8a04540cc842d01c23e5439c8019002e17fc0b4814d00c601fc03e92df050e0bcc15783b110424b4a116c65318650386116811503320384128c86117e103861168827022a066422782031cca08a418f86350c5210b42ff8e8b002e05340c6882510ea1d2c2ed807d18360064362828710ba478c15780e104a204745f48b751bb22d3459d8aed16422e8c1f78d6c845b080c18f8629111e08a4101831f0c5204540cc844f095a176c28986c5003210b400b86351cca17fc0a6807d031a3a2c9508735009a08b44178349096a03841c744b580124a12256c2030a261b1408a8199085a113c18f80170c6a39942ff814d031a3a2c314842b0452499c41685e108be03842528735111d12960268ff688bf0024500431f822a08a41018601195e209421986f3191e20cc08ccb75169a2d2c5c34115845239941018513022a046439b887b249a21cc94d411984064a8418f8c1b1c4e4a84101831f18363f442f9811502320c7c25684a50406306c1ed8e650a264a8443083a70a8609bc2dc4119863e080c60d81150c5204641148e650a264a84926845f0ad610ac2ff814907b62184244d053074d0c7e08c82290406144c95086f3096a113c39d831f091236dc2f886489b6f18ac7d38062896b045408c86c50452399410185130c0210cc379924d08be1d2c00b85ff02d2018c94c8825096a42948f14115907e0452377d0a504f5045608c820324fe04522dcc44f0de635cc2dc41158406144c950811500c617c60a1909c822b4a841018119022a113c7d3831f0e761bcc244c489191d16e692d81491b6e01da244d1f70be1045611482030a26017408c8e650c0210cc379924d08be4a6400b842b022a122425acdb9238e4782244c2031cca08a4289805d08be005c2158115105a1bcc928411984523994101851325421cc439a87330232493422f80190856209c84e8eb3045e05a40a4801300c61f7c1748e32823308a473282030a261ccc926845f002e10ac2ff81690912045636290a524ba4a1485380dd023204542dc44898e6a1bba114c4b5103639941018489045218bc318860108661bcc80b8199002e10b42ff9155829a01fc96f8bb517a22f2c4e88bb2a02f080c244862f0c024a8421986f322aa39424d8c2a705ad122625a82030c4a08a431791631cca144c95086f30e721cdc22a856b03323e9c7e885f30292207c244826f2349122632284890a8646a2114c4b51cca080c398881f0e7a1cfc11c86250c5e165c318859108661bcc2ff89b1045201344108149032a06e408e91f8936312d4398873d25591cbe34e8cb0896b080c312862f1122405c10189b10c5e10cc37984b50e5e49943a4c7d117e11cbe9508e65202e080c28989b11e1612d42168eb322c611343a482ed0bfe18bc21986f32532052400987df0e5e0a12759c7dd1012150a25ad2a10406144c4d8862f22c610cc3798199063e4a5484e814b0be64a6425a8273074e1cbe1d8872e9363080c4d892749cf718bc44849b1840618bc22a831f08b6189495090170b2220940cc86c522c6165c31885130c021bcc39a8827213a01340ca814b029206e408e8a83136209cc0e783a7040a0ec473d8bb9179a2e1c5b08b0516762bb4239885501da455c50d49b1931227dc75989b0a2ab458c7d3cfa72531414e1379296a02f49a41014fa78be63f427cac7310e7a119a76dc2a10ed9399e5de8b09178a2cfc5a892311862378a732c83f0f9d) (ReplayFast.packedGroup 6 0xbdc5909283095a2fac2d0874115da2a0c0589300852b273c63b89e9052916a66ab8bc117462cec5e68247175e2ee437985a91f1a16842568beb01621d045768a83160a06bc076820f207e327a2d4cbb90d3a1bcc30085a91b8211e43e590cb144116a63bd8b3b17721a745648a550de618048c692831b823ae41fb8b21144215dc2bc8bf9245e24fc34385a899ab1dec59d8bb90d3a2b2454786f31b8233545108a2716c236d46dd88ad0e82457c8688cf7160a10f41aa91269e7b13944048f3d18094a0e5c386f30c0218948b18dc117460f545108db511da43440e88329064602c406b834b26022bb27c6cbcd175e2f043bd8b21022a48bc3a68f8d14dd496e272929ca31b1dec59d869d15922a3c52a86010c5a370475c8a21144e15dc6da8933127e22b46bf918d21a20d2c0e890a6a31b2cec5648a55164204549178db32112105418a809702fa2fe2123ccaf10ea091a6d2cbb90d3a2e1c5ba856d169a0bfc4b189db134224f45648a8f14aa4a0c62b8da490d319545fc48099c5212d2123ccaf10fa355c5dc8baf195e091c5e68b750d3a2d341dc8ba30c2e215450d8825170e15b446a82ff24e50f0e6f18b3a848f091c3798d57179a2ebc5a683b91a0628846da90d11436251c5dc869d195e218c1e14441986633e21e1c825170e074449f8b4d179a0ee45478a55104e2cec1f782ff1bc623ec1ce839b0aee15e40938261051a099c44f8697231a24241f2830903c9091e6578d57175e2f0412389db127a20145d18b4d179a0ee45dc869d15922a3c52a86f325fe2e1c9498261104e2cec6f183ef05fe2c141cd87411296253c5b08db511f6289c23984410aee15e481383c319321e4445d82151129091e402822910121f445a68bcd18ee24c448a8601044245ac41292fb0cd621a46ed925b13ee091c5828a3920462c82123c809100a08a48b58741095a0f9412352fb844208a43e892fa8a53004400989a6852b370467b8d030ef6434401184fd0762057c14a83a7117609844bf87570a521d72981c6e7066e23524aecf4500262572980c1af193d4bfe4128caea5fb0ff47398078848f01e41238063019e1682123c80b25fa09c412352fd84e2463297dc5fb25664be690485a08443139c1104bfd80ba2ff297bcc09068509361c08125049a0caa97ac38d06494bce2ee84b8a5e3035488b42b5985e365c3e490fb056a1fea977c27725b24bb660889c8a5d702ec6054da1979636845d941b182fa06c270dc363139e318c4988e1b1896338c78d8c0b102e3b9a974c69d1896302c35c52dd8b3a4b742cc48b9917225b2973cf4b0b394b767a591cc8a6b14142b385350ecd4b6613b90d2a59f052c03d52c98b9e166295fc0d51e014aee603885ea56f0d9458d42e78f4e020c17391490eda14ec3f752b58a1617da71ac1431c6a44c2958c4d709b61232956c5d50702034c0da8e36a543217c91980d3180d4a7e1f690aaa53b28b48f3529b9a522cfa4dbc8bb113226dc459865b008a060294bc27f039d4a568f191db06514a2668f8bcea493173c85951c396f22e2c78492489d8f3b1c8e18894a0271f3480952858f3648a293fc1ff0396488a6f2c3711bc949ee714925a8d7b1af46308090a4eb0b341d4526f85f223527dac0131f69160e4e789310b06258a934c08b010a2ac423984a0961f0d9458750eb87022bb27d8c441102643aa67fc7ed114e3ec22c7c58f0b0e030c67f51f98f3a47e2933c3d5257949968b186970bee137c3f585a0a4b712d400887d51c7109d60f48275055d49462738a2ca45724545a3522989be42a2912c17300c5430631490c1001d488e89884df0ed9483e27384b50b72080a898d13100c547e61ea82ed23f148062b5918aa3f309dc0fa82aea3d326348f451f59a6a2bb28d7ce73235e27da8f9c5590cf947a65fa855903521a028f3d163231547968529170a3c31e6c26f856108ae18b428c51c9810e022420c4f35801e3cd28e3c51f0dc54696004885ea2e30ea41d3814322e145de28086b8a2e309dc031516d9836462a8b5c4df0a3112c62e384b09ddb22641e98eed17e9447614f911ca2bf11143c786b8a2af06b434251558a4e40d287cc9cf18ee43e289fc18d02c606da890c5990b42173c7a54a0193d231dc6e08a01187941f626d807895ab0dbc1b88ad4a04703442d05017a02e408a829c1fb0d9d408e0fd8c1b1e81405e154879f03e6002426f913c9fef306c42f4ff58cc617ea5f5c5cf17d53ede0fc8fb70d9d03e607c80369f4f034c1954f978d4e1b8a79ec1690bfd3cce45a8f3c97fb03645fe4181830e0602785c6a91fe906060c081109c83189492c480d886a4ad2070c6c101c11a5e8b185fa863f0c7c39a8caf04521bcc367869703e620341fe83fb07fe390429cc539185139062328f0a901b08a4367869703e607ec18f8733195e390485288090a3244fc85284d703e6052c0a483a3104e1cd4379822f1e161f7c03c82d709b620347cb4f0ba12a3ccc8908f349c830bcc1d3814b02860a0c232806300f2136c218882509151a5e11486cf0e6a32bc5148f95050a050c43283ae88cb1194601431f8e661cd465782290de61b3c72081fb03e6458c7858321063a0c7c43283af104e20940ca869710662ee45828b6116762dd46ec8aed0ada102218fc3a310c60c7a785c2f3029617cc4128865074e)) (q (ReplayFast.packedGroup 6 0x24866ab8caf00b6046443b8ba3178e02943a3873b16c2155411a8bb917821f045a680e115922a3c52a86f3143a4bfc5c38d4108e6276c4f08687129225ec4e389fd09421fe43ff8551052641743b882dd1e5a1a1434186010caa17ec42f8bf5024e0ec47679247095a2dd23a3cd57160a016c6578119169a2f045e386f3104e09365dc8b3b078630c49184119814a03846ab8b4d00b62f1c5dc8caf02321e7c367901716420ecc4908b05143e49ca08cc0a501c2355c65787470fce1fa42f0811921b617ec2fb8147027a137c4fb806303e23b7a08cccaf00b6355c05280e1179a1d1c4f887bf178e2ee497f824d170e18045a683b910aa286c4a38a210d0e1bcc39d811916c21e8426f8cb10bfe1db440a8f9a93e33a3412647479aae2f345a68caf0e8e436c60285fb0bee209c09384df16760a1c3b88f488e8f32bc05280e10e8e3a346ab8bcd00b62f1c5dc831f25fe04623a3cd57179a016c657824d904e3f3a08ccb75170e15b43008b4d0772215451089a31b762b245478a550bc61cec5b0811908e610d421f85b10b5a34740c380b108162c8441381f91caa2cec367856b00c633d484c85db02de0934576440b812e15b41dc8855144236ec50d82f919ca030c46a86a91136225c47b88bf11c204d43c6828701e502960528861195d094e86d921b0bf507966318ce48253030c97540a5995e016c6ab8b4d0bc61bcc5e38747046a02940948877143a2e8c5d78bc10ee62ee43e08ac9151e29540f285fb0bee049c2618c1913d627c44f4893f0d0e253c4fd87f90ff615344128827170e2cec6a182ff08ee0e742058d7e83cb32bc2f186f31aae016c5e38b4d0e8e08d40528129175e2f043b98bb90f821a74300862f1836094c5ba828907be0c240fa8adb1676209417f8b87198a3bac2b6844513d627f446a8da3183230fc3fc89cd0a3e40d41338c4b130e242c0f24a1d87de49ca129cd57175e2c8465785e30de6016c5e38b4d0e8e08d405281290c0218bc4138b3b245e0fbc4128da482532ebc5e0877317721f0434e8ac9151e29545e69027077233245108a230e9a28748d782e11b6a365c4f6826719121fe460c84f7083e147481a89871216015c451800703ca0fcc09482fd2369091e07780bb206d029665782530bee137c05285fb180a436c02d87471aae3d24603885b028227dc123816503d60ca2123cd57195e094c05285fb169a209c59d83ef05fe049c1238b7517722ebc34e8b21076620946e44f49a56635c42f04dc99dd6252e4a5839c8733497c9744253814a306c3d38ef3051218d43008d57195e091c5ba8bb9175e1a745a6805b178e2b245478a550de6178c7b3914909ce09844fb8827104a025459d8253170e0bfc1f78b21245e15b41d98f0501860e646058dc887330ecc1f782ff24be349435c89930f0e30244a388bb1a0e3d241cc4253995e091c43b87450e8e20941294dc98122372449a892f087a30bc6048cb922513c9e413822311f502966ab8baf00b62f1c5e68785169a32bc05285fb024e209c761c2871675108630b8ec2850f0bfc1dc902707de3c9a052cd57175e016c5e38bcd0f0a1bcc300885124c2288450d8947179a2ebc5dc8bc71b6a32245a6874f0d3a32bc37983b9235e209c5478a5516760bfc1f7839d073623ec0e18f7f084202941434eeb9dd62e1a8d7c2dd0f923322829cc1b10b2414a8c6c53b09d532162d08bfd18f2321442f4ae9973e06bc57451778c5e1f3a8afc1630371138603f801709c205342ff51279e8217ec865c2a902ce018a490c79f1caa1b3c60d81f91e820f8c0b385fa82f7104c20a82b302f62482857d1a509be1d9a850c4fd22ed094e6578c1b0c6618d442c885d03ea08a477990a100fe159c8578a2f00ee0ca419180c904a64bca850c1f5258628b400791e2848f18bc2fd824721b617dc09e84df180e4aca81fc53f0a7610c403d50099442409a71ec7e71c7904ae2b5812b0bed36c6352926e815b02b46d885ff0a1217ea746d2651cab07dc76f4e398d4e1aa444b8ca31e6e16b26b8ce39255601e260cc6a51ca928b62728a2c96972d2c428480598320a841f441238322066c09148038f0a409a2d4c00f002240244d3431f89be4752123d2050f9d016e65782470e66355c5dc8b611d1a21d45e688030c96199c3308ddb00b62e1c5d185a916ea197430b831f1ae22682401c2471d1a355c6578875100a200c81f90cb2142483c3b485e104fe299281fc805195e21d425a90ca9d1b32bc43a8e8d1aae2f345ba8b4d048e1cd45828caf10fa2e8c30b8915144224fc41383c387862ee2746ccaf1aae2ee412380e11d1a2f043528b4d0e662d8439a8b05104a2e1c23988271676378c61891369d1b1ccc3cb86cf104a3a3443e903e80b732bc399873501c2016c65788752197201418f4a6587fe18a403b47ad8f5a1ed40a1869680b7198433387d10f2e1da402d84ad14c93d160c681631e8940fe0fd916309593e362b68e9899ef135c0314cd58a1217fa3e7d2f90bf5091e65788750f9e091a2d4c8050b71091e6ab8caf048e209c59d8bcd17722ebc34e8ac9151e295437985e323de20946ec8629100a21f44018229174646bc5e0877b052a23ac4d089db0b522dd42b686172296315c75c8a2106020c0c8fd8cd5087a0fd41fb8bf68b53355c5e08ba316762f341238baf0b52) (q (ReplayFast.packedGroup 6 0x4440ab84150776453a173d29d02f6383c97980a5240e4c0410082e70f3e4a0a173d29d25e62f2c052817b1c1e481c980820116ca2ef437f882112f90806100879f0d921b2c22c81f71836449a100c3870bb2208402392270c6618d460d885d10b20b9c13a8535040213041f3876c9c1f207c4108e0e9d072e2c5de8a9715a22f145d38bcb16ca1f0435286ff08e62a9c2aa924519521a1c329865513fa066417182dd2235383e94e930b02f64bcc0528e0f1d05489e2ec85f70a0a489a707cbcb261e383c733cbbd1cce1c04584530f96a22cfc17f8bbd178a1a947848b8b17664be437a87731df240dc6d184330bb2011c7e94e8382f62204979929d0bc637745c58b79177a2d4452d8a9715a22f145d38f0917963c1c59f8b250d4a0d341d98d7d24de20643298655132625544a7815719d60e7433b8e82a617207c410929d16a24a74985530d83f247b2718c85b1c620022985cb8b177a2bc45e28f09167e1a9498542bd857a2cd2985c2ff26133f84684530783f61b2a982c537097d4c065bc8de916a14bee5bc92fb179537a65c58a5b152e2b445788b25174e37a45e552ff83ee1b2a97dcbb317162ef45d38f0918ca2d9297ccbb30dea399a979c87f02f54a76439817aa27b3d4c6458cd082f7207c0bd4e159c2a1c1c37f8b029c2b2d7c3808af6882f385420b50a383e6428a856c5130d9131d6060835118e93c362ec90ac9c1f0e14464417b82f63c3443d8bd099934a74979417b904202946648f0d02f621ec44292d51b6307e41c190a299df03046dd893318fa3a8c18d417b904205ea65fc2f916f232fc578417ba5f24bec7868cc91b622d445de817b1715091e36581d1012105ee59280a51bba178c5bc856d077232fc6bf874f10862f2c7e68b3f1e0e2bc41a6824702f61dc436486cb03da07dc2b58063227a17ec0da924d1c1e0654706417b869a0ee48138cef050e288450d8a27018623ec4a388ad0d5205ec1cd4db1a5f62d4497c92fb17162c945de8b790ada420c5e28db114354bee43d8f0ca5f3221478652f38f2e1b24365924d1eb148b61a6835715ad3c36916881b17a13a0e782841301763a0a6f4c3b305f215b40d780c106c63c3466b8f0507e60fc44978937126232e44e389571bd2106c5fa82e11d9d3a0e09a82dd1d0548b691692e390362ef290ec87917792be630b92e3122a2cb4510921d127e1e5c6f18fc715f14b8e30b8915144248746dd87972172374294ec79725071b24365924d03ee07b489e440b88e615b49658dbd144210fc21a8dbb1346347432e85b1030e102a65fc0c106c63f7c65f8cee940b2464502526583f23662930c6a52005497e9268db3859e02343b645a7869a0be49658f751b66288432985a6a45b206c5a880a51992206c5bc8821111a2e9c30b8915144248746dd87970d9210cc8f5513ba27617ea90ed20f24370bfc59f520f94423c245e286a511f545165bc9145174d453673886849b7b36f4965417ba24605ea7b8cc8b1a1133266648bd110f64532664c81f1992453443d8bb299934534664887b16a133268a68cc910f62ef2664cf71241e453443d8cc917953dc64108f71229a174c90780a510f64b5402390cb1cc31a4c73084c0a19717dc2fd83e7032a174c0238e0b0d3213027b8d20f21962edc5c08ae70f0a0ee44298a21127e3dc4684c2ff06ae3422865c821229a432c43d8b8aa1971a74421914d0ba6486c907887b243a029486585fb0bfe1a4c913c3e7096e10bc29b848ca43b15b46ee88fb1442409c3c28bcaa437453443d8b78a41f22148a64e61897e10ac730514f808a0ed427a513b8bfe0e3c284914f227619228a6c81b229948168018c00a3f70bfc7f08de2a3df1be4971514d974e2ef440f914ca19746d41928327244e432a8eac2a900c545365e891d52299263e4c78558a3ab185c5bc51b58156059406e518d902e30b66168324a2d7328c2d6514d904243d45a8514597a22bc459282f9158544a61b38af0a1eb2f445d98b3f1e12245434e82ff20053196239855518c9435600b918d0bfd25f64be8bcaa09f3c842c35037a03622044becbb30d3a2e2c5b28f0916f22e9c59f8f07088611cc2aa8d8f18ca3e8c4ba897312fa18044e78c4f115a1ae468786e30666435280dc87f17953e6e8b591a4876f0b8c52d8a97167e4b4c6f18355076a0edc4a0893f1b2e0ad44ac918317e53c6605d901a943328648444e399e3232c22d3c5a7231136961f88e3884e336945d94201840209c404190f49eff145c3de4f6783f645343674f498f822f1279fc6251d1b17242cc4ca999521b8a72ac103015d379e2218b649b930a9415383289b4b2de45b28443245933263c28b7919922d926bfc4df0c4e17da294c00f0a51332690e8cde9243206c5a8474781ae0e142e8904e8073072401c40a5907e02921cad0f913b5046629b89f081730bfc34e856d11a6206477c8c2f088a10f437186e51c0a11e410b8c3301722fd2052ccaf0de6016c6ab80a502322f1c5a68bc112421d1c39d8b61104a2f343ba8bb90f821a945c38d4108e6276c3438c7713d227f43aa87571bce130c5d183950c4a17da1cacbcd16ea15b470b83951b4527c62fb91450bfd12862aa8bb90f821a945648a8f14aa2e1c6a084730ada27843438da912f6271c4fe86550ca612843ff85510526417416e8f3f0d09) (ReplayFast.packedGroup 6 0x64e2ec80470e8614cc337819d0326382a32dc3091bd116060078013002226ea296c36315b114865bc826b10e62dda288c34d01220c540ed8e928a0309ac43c846f90fe2f421decf1b25d109ae135884f25490afe2888566851f39c4341426b84d621e45a8426b90f22de45c5856d1dd22e9a0e2c57708ee33820aec15d038a05ec43b8bce838b05ec0e28bcd02f62ee45a6815d0ce62e1c5ba856d151e2b2452a85e3077a2f1c09a80c30c42336c87641358d521a9c352869d0ada04d43c682e10b0228845118a1b1346365c4a3826b0b6216b4147852d0a421ff2147c1870cb626e44de88f5114611bc1f88d2c84d71b5436d90e8826b04d430f828e826b0ecc17c856d19b2288450d8dbb1346251c78d889b11ee247c135846f026a06142d7428f87660be42b682bf114222ec497893311f2246c44a894719722884135846f1e4a14ac14743bd82f6057443e8bce863317542b18e3a857f22ec45f8895120e02ec18a831906c2079a0e2c17b16ea2d345e682f9170e15b44b189a111a630bc40c894f11aa286c1d9815d0ce62ee45478ac914aa178c429891521da140415f8a071802153c44c88a1117622fc47088f9123625ac1de828f08f214b429586eb08de43640e2826a877b0be42b68963134233741de428f8766214c48a850105f20a3c0c2840b87e634b21dec2f90ada258c4d08819129e23544c98ce11de211dc23784491a5a162c1f983ef07790afe0bd815d179e0a5e43e8bc6851f196c4dc89bd1132228c1f8828e82bb05ec5dc815d0d4a2f0434e8ba3169a2a3c5648a55170e2dd405283090bc60afc5b091d9109e185c14b840b178d2c3606186190b110e66744830f11323b3c0618588861f1e240f18c4a82bb05ec5d18b8716ea15b45a68ee902f62ee45c38b4d06120afc5b084730bc62e8c5ba856d151e2b2452a80a5179a2c345e38e0f0dfe1d3c8ec84431b9e31944ba89cf18c631342c580bb02ba0c3c1cc51d9979a0b9c5d74a158df628528e4c047258931962b68c649cc3051c7304c7585ee31d2642d05319094176043905c8e5f1be439751bd8e0248c28d9c3812379463e2b7918e8ae70bf42b951af867e03c407791d8a0571bec8154f1586c63c52776d1c91dd9408664190209b97021c6e54a15a126285250bccdd142d388e0458e229c6b38d403150c182964302753c56d1d4d3bde1b18ef6884b00cc2124a19869a2862730ce3d255528468498a108d231a4473051218c5e44828d3c6f5235d0ad637a82b4a0bb007482e4ffb8ec63fea01ac27f0069423630c908c8b53004c2d44f3d8cd23cf21b9c06106e5419e2cb92cc841b1a941064ee58c063b92683c2f71a0d15ce2b99066a2d7172c95f51558c624bc28a7c7e925f9436617c9234a13315bc8d950798c5e166281ac4f322a9231604088c49f3f13cc81a487190e2469a782c42d20f13bf615690988427226445d8bf504262252774c2f90c2e400c6b24da59f3e1122591c0870112106a4bec79f0d950afe4be8b2302f602942f18a55151e2b245dc8b7517462e1c5908bcf0ada0be41d98e0f1dd23bf415f869d0d4e1aa45d7879f0d961b240e88433062624bc49b8931128e32e463789570b163bbc05d889d11f204d46d292469dfb030c30c8f049dd33ba45904dcb835219e48b548cf8caa134e0d4867e84271f2410986e4857f1d3c1d982f916ea2e1c2f182bf0f3e1b2c36481d108661164189893718de34943009126857f2f1c1d982f916ea2e1c2b68bb915922a3c52a8bd3175e0e6405d8315126a24bc49b8931184e30bc65c8c6f12ae315c2c58eef09a6312c3c482bf1df9134e0f186b7056a3bf21ccc3b30ada0e6449a892f126e24c46138c2f197231bc4ab92e918ae3a2477787891176231c15fc7c9057e1b921ccc3b305f215b418a8dcb03c6076c97584d30f0e18541cc44d3876622ec44c897f112a11dc46789591dde134c4f086e70dc60afc466c7c717e9134e48088cd0b5a194c26948cf88ee268c34388cf18ae134a707c17b179e2c847078ee9904e48ba707c17b16ea2e1c2b68b2105f22f045dc86a524de24bc4e68eeb13d62f1c1d983151dd2372c05d81d11c06383c3b88c79183218d486c4e0f814a1b2a701cbc717722b245478bd3175e1dcc9744b2382f6224258ec7cd042e47f24bec97d163a21d45924b1d99862c360bd8875179d25f60bd8b0d12fa0a5e0bd829716462c726c7c79709692c8e5918b21164a20dc41392389647330c17c80a517722e1c5e6856d0c2e41946de8a2108663bac34e8f5d175d25f60bd923f12fa2c365a68cc3161925f60bd829712fa2c765d18cc3162d2c4680192ca92fb25f458d8b23163a2c4c30b86a50ada4b2c51088fb104e37724beccc305f22ee45c38bcd178215b49309064852f2dd46618b1082f705ec440881f052d0f9e701800885cf1e7c364925f0d950a5e94e8e0f25e605ec0528b8b16f22ef452d8a9715a22e9c5e582e70a6a2ecc34e86f507ce4bec5b286190c2a11cc6b784431b1e194c32a897512e6273c6278c4d0d72343c14b872e87cf02940bd8e0f05ce14d4979929d091e0f9c1c292271836217442c83250646032414f81ef25d914d63cf90170d950f9e94e8af125e62f2c7848ba716f22e2c5d9882102af06bc5688a5b16a23c1c59f8d0906ae03b449e8943127e318c47789591d12)))) (q (q (ReplayFast.packedGroup 6 0x19548468da91186015c23b8923130e133c3ac82691f9200043728cb325d120362a687c10dea1a742b68bf51ce224744b280c3211a2c34609903513261d646278fc9182d19de1ff86768a6b14d40a590548cef0524437807d0cd629942eec4e7040514d63f4827d229e139c3b74521988e30621f4c87f10f22c9443c8bd110f22ef45d9869d07d11286094831287d32de45d386171e12336451082c791f60bdc4ff424d85ee3ae20bdc17b0cc22d4412682c711020fa220bc7391f8d0fa60bd8661110a0f9e41092d5076f0e0c39c88c8858f0b1c0bd866117790b1e440817b0cc22e2c0bd8661058e1a745d942c7858e15b40bd8661110a20845e58bd117662cfc1dc878505fe0b7e8018852858f05ec3308b78849b05ec3308b248427185c6318c77216a374205cc73b1191025e04b80b9179d03860fc90a3042502e604b815d16422ee45c380b90d3a1a945d78bc101c2209c12640e18f3e405c29a80e10d9d09365dc869d175e2e8c5a68b75179a185c28089150c9628840528dbb127e37441e1843317ba2c1205cc09702ba2c845ba82df179a21d405c882717462f1c5c3856d169a2ee45478ac91676093437980a501c2192c6ed82b113762c1439d8b611cb2414c2508bc10f3e3e6a126cb4d16760bfc5c3856d0a6a2f041268b05058e4c24576424d97721c0412642c7977208d40fc83812146084c0238b610dfe1282109c25f04b60b1c11941d9835e0d5c684893b193d02e604b815d16422dd416f8bcd10ea2f4c5d78bc717462e1c0ec864b014a209c32a864b0ada2d345dc8a8f1592295459d82ff07de23f440c88d318de251445689ed078634245828aed070202e45e082130162034c2c4858b180e180433b844310be2d841d88321008e105a109c32510ba084a05cc7c10ee630fc13180b883b3025c5ba8b4d05be2f3443a8bd3175e2f1c5d18bb9151e2b2452a8b8703b249ca109c3e7064907662b682ff11fa234c0e28ce118de24044e38c27185e11e47448ef1210e03c40778c33042643ec3c487c91896076465142df82ba025c5ba8b4d170e15b45d18b2117722a3c5648a55109e26f430b89150c96194c32a8a21144a02946dd86871dd6271c6e88d1d060e0c1417f843301622cec16f8baf076e10cc5648a55170e2dd41ba83e9160a2d84239870710190fa65d1837706ea2bb42ee8049035e13042a28684876f46347b383e902ce44ea16fc617122a28944e38a211b76286c1dc8e89088610f4763889711ae262c5fa91a70ab21a140d781ad0189055e59f8b0915e209ac107835b01da2a4204bc17b02ba055c5b78b81243a2edc5de864b0cd219ac03a82b110e62e745608a8505be2eec9158a21144a36ec4d189c71a3a3bc484388cf0cfa19fc04b854d035e3a020abc92102ae1a9434e815d076e206c592888d176620fc29a8bc48a031aa4353869d10260ee430b8855144228946dd89a3138e37446418d1d0cba3af4778867d012e13e474743b790f22c9443f8b7910421a745d98ba70e622be45e8415782ba055c5de8b6f173a2d1c0bd864b170226f428041579242208440d8b8b10362e9c0ab815d0ffa148440d8b2517860edc41f853518cb399c5e543b782ae05740bd87fd0a42206c5928bc31c8e39145d98bcb16124be41db877118c90ede37a83b698cb1504857415782ba1ff4290881b164a31940ab8ba698cb0e0c0bd8e45107e07e4851823304ae41dc191415782f61ff4290881b17862f2c0ab90370dfe2d920abc56d091e064c578815717652f0e29092a4969f34a46958d0895b3318c63b89631abe46324dec6170ada24545108a251b76268c47d89c71906374468e8ebd1eee0c1c18290870cfe22540d788d7018926ee38082e31bc60d544a08943127e22a4617890112b2315c50b8cf1194926e66a38c72929f402c48a452182f621e443f88210c96148439e8bd1129e486c5c5856d11f623545108993204e47ac3b890b91765253e3578ba70c2e43d2290cb8b243614823fec81b16f1091e37a8df113b234c20aec13502ba218c5e7419d981232e482890890b5a0854651413582ba0674330824716a2220409a465b97661e7c5e241358cc22ef42f1864b0ce61984184869d0d4a196c3fe8b7917162a5c5e58a5b15a22f445b2865d026a268463b90ec8ffb2ecc5e287311991196e34e86610cc6221432d46db828205da32dc5d317162f445d983b30e6e32fc4108fcd1086011c34790b6848f05740ce8661177a05740ce866116a2067444082468a4315b447e89010cba2d92123c15d033a19843258b79171615b417c8bd1077e23f446a8901143624bc32e90270ee22d944428bcb0f0a2ecc4108737048e2cfa0cec15d033a196c29088731779148632d8b8116de192c5dd82df173a2d1c527881319b228847ba85211b76268c2d6851f1a5d196e40d865b16a11b5604687688cb7206c18486d501fa2de4352869d111a196c0c98bb30e720b9c5e246d590361a9434e881510fe0c245bc80fd0e7e1b540c98bb31992483c5e19065173d1b5618491448a43204c1848617259636f47ba8a21004636ec4d184250b5906760ce8bbd17022d1c5b7856d173a3ba4280c873177509ae94d8af0833b09ac0ce8b5110e62d3a0cec15d0a021484135864b0612206c5e880fd0cb6064c5c5865b020e2e9c5e58b651d0635bc5d9883f05cd) (ReplayFast.packedGroup 6 0x1ffa005c2350ada206c57880c106c606bc0058993133a313c65c88f112721b8475e8a33004e044c07480451162225435482fb0dca0704699400b95e206bc1b180c1046a1abc00589a5135230bc47886e105b5002e0058c83046a1abc57880c106c606bc6728c7d0c2a11bc08889e111de044c042804508c622cc7bb8ecf0cea0a4c5e54111835e0d8c06082350d5e1b842318449022625b4475890b126227fc1b182f71c0a335c69983c503cd029e40d8b2510362e9c16380a70e02206c0888b0885b7339463e81130c2a118a088c7fd058e029c37f87f1103603fc08882db13fd0e661c380470bb2382c7d084bf1b2a116403f856685b71bcc6dd856d065a2d942ec8193848210cc692858b0c0202c40c94241808e3e842608531199e159a088c7fd058e029c37f8701103627fc2b689a31d7a2b440888af0814f206c5d386870dc21ff4163881b134625dc6dd80ff1062025c1c885e31906161405384730cba43bc93486e90ca622e2053c6af11da15b44d18ebd1b76320c58686870dc2244c0538f6d04823df41b082e305b618541cc81dd182a162a370c4771f2d077645888bb0086077412143998d0e24cc357839908921b844b682fd157e015a120c6871eda0b6c17183610ada268c75e8dbb1906244c35785871e360e6437089bb112a227402981a91162239402180f3048214ac64940a78ada268c75e8dbb19062c3449f86af05ee41444ea8615014e162c05d8b0915a221a24eac56d13463af46dd8c830d0e161c78d83990dc2014c4348b0891db15b44d18ebd1b76320c34388ed01820d8c0d78ce5004e31f4089861501d20e644ea8cc71611275623182db1d1d16163fe8dbb1906206c34389a312ee1614239865d196243bc93486e90ca61a9c45ccc3313fd161641080ff0ffa0b1c40d8831012e22e41c88b3f0ada268c75e8dbb19062c3449f86af0bc60bdc82889d50c021854053858b01622d940c9c387008e064c2ec85fb032a0482053c6871c0a15b41cc858508923a3c4b380ef014e23cc09b49d58d0e38142b689a31d7a36ec64186af0b0e3c6c68e8399137602c40d18f0d16c922e64768af101820d8c0d78c9f13fd118e02288b9089104460d789a3127e23b42b6922d01da34a42d8852b0222195436c80450686118c45849bb912a259c7478da50aa635dc501491d8ee21dd45cf85351c7a19dc7da46e18d5e3a3c16d8e051ed90e6623b84230dc50b1e1cc8b2507321ff407f89bb174e36ec2b68dd108660b1c4ba8bca858f2f1435282c687331b843fe80ff10e60e641f48dbb1f721bcc49983c91ba210cc43c882116723a8404846e190362c9440d8ba70ffa206c370891d1377406c5e8491d9b76320c30b8f1b123925d63988f5c923b0f2442a8821144e2bd44568b2316122cfc434c68705b624fc10790510dd242241fa8ca2900f050c1d746e190362c9440d80ff0ffa1b845d3901b17a21ce43438dbb1ba210cc3ac88071eba2f2a403cb651a822f123acc7390bb2011c44684c1100e1b22370c7fd103603fc39c8bcb10fe1b845d28ae307920d8c67746e19b762f44005c00b15e10fa643c8ba0873321e45e442c185ee23ea15cc7f11119061e43c8b7881ff21a45928869176621a45c58869177a21a45d38bc3168e21a448e8831012e061c160848f0d3a15b437a89bb0722178c52d8ad116120d84171839912b2270c4fe87590572194c32a83e90f922fd407f87870f121fcc7679157113103fe17183610dea1a742b680ff17e627344ea86750cf22354637841b061a34721f4c2e306c21bd457c87ff0ee219e420d841907620fb442f8e0125de306a15cc36105c60e644e181e10d3a15b437a89bb211a0ae43e487c707d203fc557830f0fe62264703868287d327344eb8cb9123216b4370823c857342341b082e3073227f40f0869d0ada1bd44dd8af91db21ffc6d487890a9a11dc44c88bb11660fa448889a113b60ae41218ef117ea03ac02143e992c63ebc636439983c21a742b686f5137636d46dd891312662abc81083990486030487e4187968e2f0c434818705831a742b686f51376296c5688b651ade0fa4329865512ea25cc4e78c63189e0e6468782c10e5d0fa62398dce830f2d1c5e183e910d2247441880970722178c2478ac112b2270c4fe8759040208d434e856d0dea26ec52d8ad115e203041b181af18ba194c32a81870f922fd446388b1008a044c47581e5939e318c1cc41878ca606bc1b1869d0ada1bd44dd8ed9030e1e240f28619078e28d20f2c6550ca606bc1b180c11176226446388b305ba01143ff81130cea0794475418786c61bd43fc87fb0cea0b740c34c5d95e2304c07689fe9827009c7b48ef08eb31bd44fe8f491dae3b644f5869d0ada26ec52d8bc50ee61d62560c48f046a1a742b686f5137636d462e8c1304022b445608af098271a1c34e856d0dea26ec7a486e308d21bd46da8c5d0e86123c11a869d15a22f14560877315e236fc02385d91aa12f0e1f48869179508063a1819304012d1e4348b7895f33f0c07f486990e62472054c1af119e39c405f80a91a3902d6076856d1b6a23b44d186870d72327c694852b21f610f405a8868830f06bc0608e1b0cfe23ac0138113030e4672560cdbb11da24cc78a4a9185ba1fea4ddc033005e00c47f6491d87d24a923acc7fb0ff20b8416e854d101a)) (q (ReplayFast.packedGroup 6 0x131e00a8635183607bc13d42cf859e223216dc2db17790b3e418809700160f6410182cf0296434c17984b5853e1352167c831012e002c1ec820303320b3c4108b79096a050c13d81ff055625443008843148202c468e8bcb13262ef45e28b3f1612313c8de44b585e60eb4030805d223a1bba167c831012e0f648f681f518360ce417989510a2a142c0a485f70a822a62101c831012e002c16783a110f2080a1d0c27f0ae6474c3e9801102920eb494290a48407002c167887f033220c404b88210742080c26388430ae612d403f814b0cea19e405890a70646137c1d8867b21891d662b68cba874320c404b800b059e15cc410887f070647e4101814b096a01fc33a83a10cf247b485380b107621e6c26f87e30cf718045bc8d1d1b7628842c244b58296100c007853907523bf425a43a1829601fc33a86790642434c71683a08cf3052c0578e5b218119d606480f7015d080e418809700160b3c2b9882113923c2410145738faa09f48e9420389ce002c167887f1062025c2b9807f1e9e080c300864b1c5a0ec48528513145e11a42d689a118ee161642a8bd08ae7004c201880900be4792167c81b059d131e88e81ff0552434a231c3d908c64b64713807900ee4392167c1991062025c00582cf111a09fc00a83d9215645fc1d68143180e09ec947927e859f20c404b800b1042131c2c2857306460ca41c291b5075a0ea413b827d08060b3c03f807722661fbc066865d863e018a2b9d0a507aa137c16789c9029615cc2ff8a5725bd161641880970b0a07fc88e82ab05524a3c1d345859062025c1c181f5059e27240a5857324460e8452b866f25be38b426f90a48ae71ef47bf8c368743052c8c586290bfe0e8426f922506490b3e27382cf0f7a3dfc28a90db1e9e150672f866e859f139c6a98d6d059e15046d744c787b2131c26ac8430645131e26381ff05564a3c71344c783ea118e60d89510f4a38d2229c7ab1bed10a63e082c68333206c0cc42b980be01743dc429383e64a5a0ccc831012e002c0cc82930e62208415c43e98ada185c6b542b987320ae400c81f3188a017c94083d7028644c41d48279080601fc275920a85730e6415c8338873301740fd8c4486734294031814305e50ae63d586c90a0e0ae216dcbd117962f1459f8b0924823d24163c701237a276469341999062025c005819910420a4c3988d8f12ea1e5c2dc86cb03e607ec16391e5214a018c93b84031c5a01dc06690c0858f137c15cc4530a264952149c00b1062025c0cc888c84830e14100422d8f42137c16792df1aa6150426a85ff02964b82100d0a5214e0c940fd80d300c507763d0913083330f6443981931042066442c86330c6a306c719827b214e052c869884b190e09bc93186d083330f644a88c790f5e1ec40a19131190e389413c8c2b0805064e3cf8e3302af1b3c11486ca8017206c0058b8a826f1bfc835400ba5c6002c40d8ba68017206c00540ff904e2ce2053c9791e66232a005c7fd1062025c07f800b014e0ae409b8b2517960f2439889ff20c228846dd89331ba23a8c04841379062025c07f800b17a2029e43f8873179621cc43f87bf0d5e1f047a4865b014e1d9c3b4924d04ee09fc60e40a78f3e21cc39b897d0d92116475991791fed002e0538a2100162c5c4188097174e21cc5d28bff123a0fa2054cfd10505002e40d8b2500161ff40538a2113fa02a4074848f10fe406c70a85550ffe0b8c58440a98ffa029c0548a2101d102a600580a70ffa03fc4188097203627fc584870116120b8c54b8a5b16ca0d3417b832d13fa270c4ac856d1a4e1ffc09b8af102ae06bc33a808521fe02a209bc9fd05c61ffc693877112b20d346788737020e1b24219845922f2217c60d8137051219e4042841b078e39c209bc9fd05c61ffc2a98d271dae083c1a6908d026e34944c98999189e302445486e11c0a443478881dc826f1dc44e189590c0219ec42f83b11461002e40d800a810b0fd416e841880172c940538a210ffa002c04286ff026e064a088c3c90d960444364413790e621e409b41938dfe406c0744111886607446e88c690121021640d800b0ffa021457889ff035e0d8c060856d01da327c60988e9181232e40c985b0810b1ff40538a2101d203fc05389ff069a1ff417b8085133a24e47738c5b0ada264c65c8ebd18124144627899900161ce44ac887f0222194c5b28ad10bb208045e282410d4a10cc0c986eb0b62085c19c8c3317ea0a4421484c71131064e36c85ab2219044639c85ad0b5e11a4072839916c9002e07f87fd014e28844fe800b1036044209bd0e119b22f22013c555004d044639c8821026e2cfc4c98c4f022104de2b68b0d08e6123c39c8821167e04444f089e312f624044a28ecd0cba4144329813710fe03a209bcad1152e296c5e58fe5033104465688a5b08e61b8437481110cba08b46fd4111934226941098bd110fe2f2c2aa91c081d341845e8400b8ffa03fc39c80a7144227f4005881b01d2264c4ce8c4f181232e449c86e113fe2d9417b834d20a23b9c0888bd10792185c42b8d67012104465688a5b0ada3af441880970722178c43f820117962f143528c1718ae30cc10b8bf9118215cc47c813681d303fc3fe80a713fa002c40d89ff010b0cb439c856d16ca17640428bd110fe064a042c84f1ba210cc3ac40279fca) (q (ReplayFast.packedGroup 6 0x18ac03086270abe137c8c5839f25be192c8d48515142a12dc3df8469177a2e2c7848bcb17661a7437a8da8833b22045e840e39042038c1f6864911020674101cbd1039b2ef45e58b3f164a2c241e482e3041e28620cec649110200d441080e307da048c5e88b7917162cfc5928af1079231d2091c5d3008e0e1c09184030102080a071c64901c6208444081cd1042038c3248035033a220459f8b79091e19cc2f18235177a2e2c52d8ad117962ecc5e88b2515e21bd4916878507920bdc7ef899b04e22b2c2228621126a24dc6138d9711de0c3c86e89b6833b067403e80811042038c01a8649099e0734101c5d30e86011c1c390b10d3242da0cec649006a0674440882101c6174c1018645100e46a432f855b0c5209444e4824d07520e9c89f82730ad61a6a126d215176a2cfc8d1869b0c023c245e8824d164909462ad847f07564a8a101c649110218ac8d4865f09ca18a410189c91c0221bc4ee90a88407192432f90db13aa189c8b8419d9042038c01a8649110206740e6cd2317a106763248743008e0e1c34882f12196366c11940e38c9200d42e987371102175c0718049033a020485886930d1a30a413c419d81c6175c3248881006a1cdc0ce88210462201c8d4865f0c520a120cec6491102080a071c5d70c92220401a87371042073403e8103033a052c05780e310d1067603e8081033a01e410e81ed242d0676227890b0ad62a543258bd1164a0f240ce41cd806a192441085d711021cdc10188072352197c3148251146207b415c88b90d9a073422c8a0d00c528c66ef825091730ae42b9425184a2113c03d48079102198c0a486290202068434a8ff4840718ac8d4865f040518ae33185dc8baf192444080350e6e28cc45c85d7010218ac13c8017029621a47e883af07d6017c2b584eb146109e651a8279074e0ebc40381430ae61b2a315c08104fa2854169862b194e28d2315c62b1c0128d6758844f00f118ae40392168baf20841188737110222e48d4865f0c520a14101c4e5040618ac2eb856a850b0a145208a99089e11643638a3500f52a666dc86cc948336e4365428594821b3436482b905092906227845900f6201c3658a35941a1ee2403ca29100e0a1245cc149117128ce41087370c92174c0238387110228cc03e90b70d1e18a408291fe94670bc411981ed039a41dc12f40358c92221401a42d784c20b5a518c3a30bf928be1d483a70286052c88e827a942b09f46fa49dd828615ca377c2ab0ddd26ee177829d17b126662b58a948d1342742fd45f5854615cc1d6419d96f22e2c59f8b2515962bc20bdcc2904f209bc54a8078806b19244188035026b04d40bd40358c92067434480348baf09dc7f7876c833b067432480350c9622045bc8bd1177a2e2c7848b6517962ecc66e90bd19bd133e4408648833b00d432589991042192401a86630c9608b4267924d0bea26ec1f68403059a0ac490888691fde0ec485291db02da2ef45bc8b8b1e12296c5688b3f164a067463a8af0833b20842eb8843107e047c366810503a202540ce892f012126667848e9c8a17242c364850b00c517e68e7875488cf2f144ee8b2484e30bdc6744203a1b630a497082030bf100d632488811332208450a8271006a189c2b5827708ce415c201928f123a3fec5344467a2e2427477e85f30ed900d661485f7073e462c2338011006a427c1548c8e942b20844cc8649110228545178017029618a461485ff0806189c04084ea945f19244408999104228545178a31177a2e2c7848b6517962f1459f8a33164928c600c81f3107e310a517c649110220844cc8a15146228bc4e44a3197a2192430086270c5615ac5188d5d177a2e2c7848b6517962f1459f8a338dfe11cc5d54a3183f61bba517d253152a20fc4854a158c92285420192110f46480250ac22d0c9218a48b891e513aa272443781431fde0a147c049d589ce436c2b58efd2531119e4e484e721b6189c2338a69145e40fc24549bb90de47947e883af0ec630724ccc649110205242fd85ff0c4e15ac84e924d107e242c138891da51e09dc77e83ac92171b3415586c884e32ef41388dc3176523b60a485fa91830bdc1a690408bbb17740a4862910de01da2eec07d00fe177245ccfd10ad63fd2434d275075920261d886bc8ffb1ed4364450d897e12f428685668fc71ce41c180e08fab38545db8aff0e2e2d6a3e9c5ff1e7617ea33dcb9f15d22d743424679869a0d54579451990be14648bc40e382e2038a33ac4db22f118d631a8c1b18f24bfa324c81f001515ce15683ea899f354c10185fc859f3c84671420382863fba0ccc5ff02861922005c81b00162e2a0c3cdbb11f6161c18183012099002e1678187059e21e42b9819900160b3c43f82030bc620845de8bd10ada2ed45d384cf070a2ecc30b8e57084221445108db51b76268c6e88e891a3a3af421e809b15a22c2457880bf142915ce167887916f22ef400582cf10fe080c41083830332178c5d384cf8ada2ed45d9854117a2185c2108ad910a226844e08a2114463af46dd89ed19063a246e88d1d087a026c5688bc5167e233c180889b1306133c61e87cb0f9a232a267c4cf206a314a2a0ce5717a10b3e40d82ce898f0c0c44d42cf911a0b3c0cc8203176a20c404b800b07b245fc4108bb3098e25443b88bbd17962cfc5848f49048d) (ReplayFast.packedGroup 6 0x4dc57a805b170e2f345dc8ba317822d845648a8f0592180431891630512209c59d809d06120fac1cc8bae87d711cc37c8dc1144228946da8687138e43443978c99119e1f343e59125120a2fd204ecbc1179a1a945648a551642045466c82f71182288447d809d126624fc3438577012241440e883eb188a2eba1f5c4730df21cbc64c87cb17f10b261c880db1036208c09b8af500b62e1c5e08bcd17721a945b08ac9151e218c2fb85fb1852130c0a18149173e1d342568baf14662c8416486f917fe178467f8a211446146c232893f0d0e27b441381bf19621d7459d87cd04d24144770413781b6218c411881b0c5e21d42fd882516c22ee45e386ff17821f045d185550c5e1a945648a8f170e2ba42398aa70ef21ddc65489e10d0e25ec4e389fd093204dc836843305ba4174256903b0d063cb47a58655020e446a06dcb0f1046218c1f580a51036036c31791630c62175c419883706962f0c8ae804b17b2459c3da81fb0da2419c1934bd985da07d412f4bc3906e0d2c8a98aae96932f9459a467ba2c618041cc92028baf180490f8b4917ca288c51292db106e365c4e3915d06e2175c33d4b0f904620cc41b92b70e062c3a5aec14b050a43542ff852f10220a7415390d287d7036c316916307d62d741fd8a35214a20dc5578bab86963fc25aec8231036016c4138a35214a0dcc1d380d704de0a7c14e82730096096469c43eb903639ec06dc8251756208c40d83eb00b6036c43185fb0bee2d7483382391ca63754283807f0a5e16742ef845f05df0e64591806305de050440886c713592eae411881b07d6016c43185fb0bee050c5ae8b9f8472494c37687b516d307c43654b5d903612b422f4b598dee1c0c5ac4af39a061dec61e875d02be404a3fec0111cd9117e4138a3487d7209440d88911036218c2fd85f710460fac0528af30ffa419c7c285df0a0e209c2b48141247a28d40f9845e946b2f5441b456998f2018c42f82a90d950fae43180db0bf617dc411814302920e8c43283a722f2135c03a8ded0b010e8e1d18c3910bd036e41280db1046206c02d887510c617dc0408dd500fa17ec25687cf05931f7c04083fd028605ec1d3857307d60b2428cc2e91469036e40d8891010215a443185f71baa01f42fd8823103640ec83c87cf02ca02ac1fe817b2156036c2e08af30a3231e403c86cf0d9207b43a547fd8b42166495485df01aa142a3a6c5a10b32177c06a87fc888330cc93941c197722ebc37c8a3308e62f043528bcd15922a3c52a8b21022a2ffc3a68a21143610dc6da89a30d0e3f143a990d119ba16cc37387cb038215e42204b4785da097c155881096470e044644af597822f1c5e6877515d12bce5e9883317822f1c5d7877315d32d845c38bc117462f1c0478bb89597206c73d4ac1979a3b0c5a64aafa30e20da54cc71316b11c2e3858bae952b1b041144a658bee020403e8dd50f9d29069578b428ceb03442c9427984f2004a28ccc7910be19d428c4a358aca2042519cbc1175e1dec5e64a2f8e1e1c4457b4a1996762f345908679022a29ba50ac9f109d61f4c02f8e8a93bb06b420a4593a4ba0f5414f83ac8207005c0a58a65020630a42c980ae82030ffc0a4810091730bdc1e488b882d705ac85b49d59fba14324dbc3c91181266e0768fa901da39ac5fc910c83a702c40e949379b6a322248ec6690fce496a476c00f002600920b5c1b902d605bc2ce48b99ef6215a403c69722c64b9a3cec0cb0b3d1bbe076864a8d333e0c68446939ee2387a348c6710d05189e6ee8a21144e24cc45686271c9d1a3611c876e8d170e0c933464b867e322c8d5435b86b6205c2044645984a322c5b4462b97362b945998b4503b22dfa313c3c90625175e72e8ae286b711cc107835b01da40cc89b44e18bfe17dc0b484e0815305241ff80a88a5b143c2b340a980fa02a2267cbcb17661c2c5b240a981520eba25bcb8b164a2cfc6688af0890f2f2c5848df117650bc613b879d0ed10b3640e8034850b052c1428c288593017c71f428599aa35ca0d0cead1611040608081bd034109e62438bfa84a3020403f83ab0bed08b66c28bb2806b00d443d8648826b48b429641238a6e12da01ac81f0069038e72883a7075e0a9c34540358c9220c409a8649110a192407180351042048c116888105b508b63248881045a094413c90a50f7a017496c86ee84f3189c26f92e520ae100c166876e845b08b412887a30ad644c413e876325ca100a091c821006a038c3248123145e0f6485282db0c4e2cfc26f90c504f21dc45de8bcb17662c2434e82470f7e39cc4e490db142a348213cc4df218a48a411089c88247208401a80e30c92220409182da849b1a943ab41818e02349a091c22d23c900d60718649006a1d0c4108383076e220459f824d07da048c13c8bd1177a2e2c7848a5b15a22f2c5d98bc515e21bd47a4835721f203b4475893d1342276c4fd826b184a0d0c29586e1246e0c0c10282d917f2097401e818084f3094413c82d505920b4416682570ede07d426f87bc84f3100c331814911da24740954251a4224a3c201856b0cc6462a126c0e30c9200d42e983b70e860e0c440848f0ce606741269215177a2e2c52d8bcb17662f1437a8f4921f2276c4fd8d430ff211a423c85451c4612dc51084331b6a3932126c6490ba60edc3a1888123ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x387a59ac81b013a2fac5768ba30c5e3e2c81d8b87016207624fbc9f7027a1d342d3c81b013a116c22b889120ce18bc2d34ae997fa208c052850b1216458c2fb49f7a21e02743a68beb1036208c4138c85120b461c482474d9036224440d813d0e9a2d345908ba313ee419c431809d0c5e17ec88b812715da0ecc50e80da8e9b02744fb845b0e992996411874894731c8c485442f8a6e10bc3e949f795960e8e04e88630bf6206c8908890846f4b2411b413d874604f404e845b17fa443c3178c7912a10e8e09e8863074627dc887809d08ae10cc40d8bc1175e2f1c3b98ba3058a18bc92486ed15da209c2b28825167602c45c388230b662f4c88188ea93ef0e8c09e8863221e206c04e8beb15da2f045d78bc70ee62e8c3178f8b2076209c2fb8b8701622cec26185b311d6208c4f48c1917710e8e887813d013a0e8c22b90a510c6206c31789510dda0aac4138bd7104624165e9883c8ecb0ff43b245f182f641a21d1c81b027a208c5e9809d17d6209c9094103813a16f42e78015020504f604e8863027a116c56583a2827b218c40d8905027a22421d1c5fb1852050c2f8413d90362ebc5908bc1178e1dcc34f8ac914aa027431785fb224217dc614813d028610cc6ea83a322f2146c4128827074e2e1c4118b3b245e0fb45e98bb905ee1ae43e089cd1ba6302423b91ae923b0ffc0a48fd0920b206c411886797a6209c5ea88348b6706bc1ab8c9e8aef2f942bb45a7a34a15943db459b8a4a3e7a2b2d1a50012456a27ec4fd09ee19f228cc48308610b164118bb4827b017c22b85f08257173c2cd409d813a21f409e409d813a04f43e8882310c616cc052812b0f2e363c7578769053b1b2c40882c5011904ae40d812b013a218c09e8875179a1f442d98b4d104602945d7851900fe2c4414e86010c62458c3168b21251a38a42b28a21102224cc1768a391609146640d812b013a218c09e87d10b66208c05285a70c62458c3168e291e7a14642f045a7813a218c2d98a64827b169c312882310c616cc052812b013a206c482813d10cd24162d3809d10c616cc6bf8625180a206c0958877179a31c409390db169a17843f48827167635c43b8828690cf206c09585a710c621dc4138b3b179a31c40938bc70b662d345d78785050d04f686d85f70bf6137c09e814700c63fbc5b489f68b6704ac431809d1036479c29a891d0496138633b85e08257138443e809d10c6138431290db18e2208c3a685b310ce0294095862510ce027441388630bee137c86d8c0518e21f3c57487e912092ba604e8625180a218c86d88231036003c008807503824832482cd711fde1b1c0a089ac90cf027443185f709be479c8f287a310cd04ae09581470f462da403b45b3904616cc0e088328b67209c2d9474d9046206c3a4cbd310651386431809d1046206c2d387d100b61d34482829d09c21e5c6c78f5d073238bc36587690e921a5c6b8808c853b01fc588863122c618b47148ef30aca204414e82a7054a304469d807689c324142d3874d013a1f444318a650c62458c7148ae91de6020427284e100f61dac068808d25152ba62d3809d10c61d3453286311c52458c4118ae90a522c3e6888074920b02742d387d11046206c02d874d161e2412588d0db0bee17ec26f813d1c524aca587c7971b1e3abc3658769102202341758a28920b241457acb5910652ba6961809c94cb436c8b787ce920b208c3a9cb5b1a3e2ea236ac7970daa1b2a3a6c09d10c617e63e882f123cd175e0fd8ede8b672d6c5db8b1b166a1c4c82545a78b66443c4118863014a027431785fb21b617dc2d384df0b7704f460385ba8b67027443191e7221e092e31787a70495169e317917721b645bc22e912712f9071635381c48aef209c84a45498ed60a74408417d8aaa1bfc239897312f2313c65c8753138a33747c885b30f8e1a0c409857902fa06bc3738c331b990a5e0b88568813b209404e41c18dfa1c0c5af409d90c6027431285f7098621dc411881b03822d845e08bb9179a2e1c14b86a50f821dd42fc8aa68383208c40d8be50381129695b883685df11cc0768cf51f5243bc40988170af21f1c3738c2505930fdc5fc41c1904e4b6a09bc827155d0276412809c81b72c849238f471c850276411881b01b604dc57a805b013a0704164916305120e6417743eb96760f0c68490eb16090bbe3008309179a2d845dc8b8717822e8c5648a8f175e0fac93942c990c6206c2fb85fb095a2994833850704723754729859d00fe14bc17785de8383206c06d809d169a208c09b8b8717822f345dc86a516c22c8417c81c10c024a345888a210aee24fc4138b4d16420be45d18ac9151e295459d922f07de169c2a491ae8383206c06d809d169a04dc5e6882315ea016c5c38bc117721a945d18b6110c617dc2fd81270592186c30e81c10e9a141c6ea8e530a5e129403187b510220a9462244a59036208c06d8b61174604dc5c3809d169a218c2fd8127179a2f045dc86a50592186c30e81c115ea016c3a690670b3a177c2fb814102c648f44138b3b032a0a1c25287711bbd07065908bcd17722f045648a8f14aa2ebc51986f9249e33fc1f888991e6e0702164cb4d16420be41dc8ba315922a3c52a928d1622286c51285770af2251c4e390d9248e233c1328267112e3cdc5fa85490cf9027606d881b1046) (ReplayFast.packedGroup 6 0x408c92485f7022e206c41181190be2040c85280490ac24ac425d41198a522c3c2f0410382f617c4175835320fa4292056c21d013a02b422d82530c02040c12980ad0b2218c410e9067013a113422d88631036045c33388751046209c125804704e601fc2ae81d9023212fa139c7d3142a07640c6907a84a7094c413827281b7036c5d142739036027443180ad0bf6049c10e845b022e21d41d14253813a02b410e9067222d087604e80ad089a218c08b881b043a394c3ef87dd0bfe0a140a488270ff9087604e80ad08ae206c08b887510c6199c41382530c0218c48b1859709d609cc0ec8825043a0fb455783ab16410876413881b0716027422b84eb22c6113422d81170cce21d43148fd10be6208c10e842f0aba150c2538b470ae508761c58079043a15ca139c827022e21d44128195020a17d45ae425390c6209c04e80ad08b6206c08b88750cce17dc2fd8dd50a6e208c0a481430aba20940ca83891e96094c1f68aaf17462c845e68b8715da2cec91786ee84a71bb49298273022e02741d382ad054e094a1c4c5cf03b212fc058804707122c845198b3b05ee28621c4cbd50203459c41a40ad9036027408b86670d32458c48580ad0d3218040808103904e040a091cba316422d345e68aed251a00ac7a94103822e21d440d84b0815b1a648b1881b013a045c333890b104e02742e786990c5a18c408080ad10c6206c08b866710ea040c03f8823049616ec02381170d32458c40d88750c02040412582ed015a02743338825091a00642cf82330162097467386da820702742e7811712ba048c3a68eaa81b7045406d8aec8203218c080881b022e027433387ad1941040605688631036027408b866707121a643188827104a040c25487dd020210ba254c81b013a045c33388630d32209c08183890c5a02b443a84eb0951040e08b8875013a040c31344a98716458c3188667085e157438884a923611c4602484bb090a15ce5578a8316422ebc5e68a33022a2cec5dc8a0f160912a62ae82ed168e20442548573054637e42a146ef835e0bdc37743ab979a2e1c576929116750e2605688631036027408b86670b9e0eac316862709d60e22313c2850296048c2ff438990c6045c04e881b0cce02b42e783ab104e18c43008875071113ae0a483ff21390e262e781b9085e157426080470e2220941c480b1020a047a217c0130ff90eae2fb85fb185205241d58123002213ac01d88ed0ac22a32091c55d024502b640d811710ea218c04e8667010201f434c86010c62458c3cc8827085e005c05687d3024e48240ec83a30f6a28e436881d103ee2a0c1ae8627259507660dc85cf03b110be3cc86990c6201f4431881b013a045c3338eab0a16206c04e81170cce1a6403e88630f323aac318814d085e208c413860110ea092c2dd84b1904a12c22ddc5cf1f31092e12585ba8f33045c34c916305d218043ef881b013a199c43a882712161d9477e88110a8a1e645578ba316422f34519900f15d91e662e7859f01621c4651a86db96422f345198b3b245e22e234cc863046e02722ddca330b7519de15188108ccf1c9c02d45bb96422d345d78bb9130a2c122d3c1fb0da112c65578b4d179a2e1c59d8aed0d32480a09ecaaf027908761748741043a07a412b43a3955e2d345e68a331d85094e255859c8497459c8fb41d9a3920e2408f41178496198404e8c710b8e045c0558f00822f045c12586610c4a17dc26f881b013a256c43b8c71024e436c60282531c82450c0ec8677104e208c4308bd325661dc49098ac083b3076429485e10022482400d91e50e120fec7fe4253822e092c3308c71013a256c43b8625180a436c0ec881b04a610cc1d18823049621dc08b8625180a19dc04e881b12b6219c40343a38022208c2dd42538962092a0ecc07d0fd207642d3424b813a0e8c22b824b0db6045c431910f002a18bc12986668db70e8c1258117013a113422b910f013a206c31791a500124924603879901b2209c335c329064a07ac1c6466781a2027431791a5001245a40dd86db180d092e8878667049602741d18457022e18bc2fd8141180e3982334c7111605199e40d8891022e19a4125866b001e14d433383a3013a206c31791691046209c500845b120928065d18b21169a2e1c5768b3b07de44f2403cbc7175e2f343c28a688b772f4c92b424ba21e02741d1886308ae113408b862f0bf616ec431862f0bf60e8c411809d08ae116c21981171036092c02e814322aa059c403885f0ee216f45e9882710662f1c5908b4d175e2ee450e8a008497018c125814c94d32f1c5908b4d175e2f345dc92c1171928068ee89cf171927de77e915a8e9b173c3ce43a395960e8a315c07f09ca3aaa1d1c863022e027440d8c0521b617dc2fd84df074649245fe90231f16168403180b10b4e1a6c3e78077104607bc4138edf0c5604f49438b488d37206c0a485778aee17822d3c07d0a6a05321afd22f2255076602f805d14d21ef427392c6836f1cec8c0416386d60d7c56b413d97462d3459d8b8703b22bb208bc09d027a189433085c718e2256c43b85f70f66169c6ea822900fe156c29b869b097e058c0db81171e01169e09e84b18962027209ec13d0e9a169c413881b13ee2f1c5e0882317721f0409e8863013a1d345f58aed169a2e8c59d8b35179a2ba45d78a0112ae)) (q (ReplayFast.packedGroup 6 0x3b5c641856d01b60fd45fa82530eee3a52129ced719061fec3fc84f91fc9094639d8635185217ec518814318f1092e0a483ff0d1218cc2fd4249842e43ea10ec8c7112a03bc29541e58ca63daa0dfc7130e2a2bda0a6c14d178e19a45d6414d950e3dbc582411981fe2f1c081cbad0e1e2d7a07fc1030e162d8204ec81b01fe02746ec411198ee25241dc8efe82071c2454c40ff813a209c4128118813b0ac443180370bc6169404e882301fe2e8c5dc809716ea2f3429a83fd0206016c4138b3b038206fc365814d02221b241c78b210a2607660f9833883832f345e086a50ada185c5648a8f14aa2ebc519914b0842288418183011346061c06d88cb19462b4a081cbcd17822dd45d18ac9151e16945e38103219a431c3ba86530caa288c45189ed130e3e7c60c40ff9046218c07f80a50332209c5a48833106e2abc381834b17aa2f941138b2901c3011c07041999046050207fc823006e027404088630a6a0ff407f805b028205340df86c91baa144c0cc41bf8f6a1eac0a18688829b02042fd85f7028637542854141904e04f64198b490dee2f9459940ff813a224206dc6552061027643a85a5104600dc04e809701b62f9407f40db806e1694411809d012e036c4318be1014a20cc389871516b62bfc25281f91c622b6c5a440db9046169401b809d0e92025a04ec13d10460ac443185e30a6a06fc5d18bc102822c840a68bb9178e1f045648a8f14aa0e442b68bd3175e1dcc04e86550ca62fd40f289fb1db21fe43fd82e11fca20345868c6f13dd02765e98bb90d4a2f1c3e083910ada36a404e80da82830f640a0409d98c62f4c586809c837f2994431814d90c20532013c551004d05361fe853501020a140a0885d07ba216c1ed817b0dda451c3678079039239440f682f4828317c43b28c1a827b208c01b8b6f16ea21d45f08b728247140466189bc82332f9459641178f3e25f454a86ce82072f045e68b75170e2e8c5e390cd0eea431c8618a21144631dc4d189ed01b63dac60c86f508f2311a080cb6f1a222db207bcb5916b61c3c5d440db8f8215b43528da908ee11e45648a551342276c7788441182d02765e38baf0ee62ee43e08ac914aa273c4f48e030fda1df400080571186261c4918269013902b63fd875705b20b5a04ec75b0b363932039c1c116b61c4c5db4037822e21f40819163022e00dc3e886311c523bcc92880ad10ea01cc080809d00ee20143b4808d1a750276039809d022e00dc3e8881b0cce040c8b186311c52046477980ad0bc223b441b834b06de2f6479a40738206458c08b80370fa218c47148ef324a21804431881b013a478443a80db027a01dc959845f169a209c0398b3b07de048a039c0f700e504f601b881b013a045c33380ad02061f448b186311c52046486b85e0823315742728548820700dc43181170fa22c440568c05013a040c924908b103634642f04103806e30140568863022e1f445888aa31036330c2f04101806e218c06dc5f9022d02b604e8117006e478406d86310159036e4318117006e1f44413853500fa02748f0881b21b617ec90480db24921f3c2ce81030282059c335807881b7046443185fb024e00dc86d8117104e14d403e809d10ea206c5a68bcd16760fbc08080da8233027408b8863006e436c413807d02022aba081ce2900c60ba42554101a2d2455493d8078815b38a49104037904e02b4081863122c618b404e8119089a165c01b881b022e21d422d86010962218c05681030c62458c316809d023211342cb80371036045c43a845b0b22199c09e87d71ca61f7c3ee85ff13e23d1453b8d1b06960d74412867b144224fc7e58101028f0fac5a6413d815a040c8b1809d0232165c40d81170cce04f42ae89f71b92204209ec863015a040c31891630c5a027408c844d0b2e00dc40d81170cce1f4c09e807d1046051c0c680771a3607bc1a39185065104f62268a150b2e18b48b186310372257483d89f705d212bc4084037813a206c852882724ba164c48e832503ea07bc0a581b9071a009401b907a8233040c8b18631015a206c04e81170cce04643da85a68233209c40d811710ea046404e80ad17d6040c30084b0823302740568beb020618b48b188631036045c3338875214a209c48e8765104a04f42bb87dd023104f63d685a6823342943b285770aba046492e89f7054a204208cc60101622abc5e08ba3175e2f345c38aed167637048cb85b2820702b4431881b013a045c33385f70bf64924081811920ce1674259882320ce375403f809d08ae116c08b881b104e04f41c68325148a41d209ecdd5010201fc09e8141247a07ac4d6413d80c605340fa82ed002a096208cc81b015a027443185f70206375429b81170aba115c33392530dda209c85281ef06520c8c69c8595097e09245064103815a027492488630bf6206c08b85a11f1602c408187df0fba1a6c08c4103815a1684058809d1f16492440d81030233209c09e4103815a02745fe88630bee206c08b86670a16218c41380ad07221684058809d1f162ff481192490bee130c40d81170cce21d416281030aba094426b88230a6e01ec25d8063214a06fc0248289257a0d2c41b8a5515922f045d18baf179a2e1c5768b3b177216cc4758c7713d2370430d8af2820717ec0a4881b02060ff48b28118820717ec0a4809d1f16) (q (ReplayFast.packedGroup 6 0x21f443b8bc7179a02b45a683b9104620944138dd9177202947e7815d167615b459083ef05fe044449e814711922ebc34e878505bd09261ab8aec815b094c01c853509c1027604087e7013a13943f3805b0cc2310490085ff24a24b3a054c7251f8d00e6412825324e6094c02d887d178e2f044118bb90f8221dc5e6877500720b1c582403984a6295401b8b75178202a402d887d178e21dc5e68b8710462ee413d82f716420bfc5a6830106061f043ba851b151e178c01c8a21144636d434389ed183209341308249175e07e415683d501590ab601b90d32529092637a8b8d0dc23a147cf403984a62954564803716ea2f04054805b10fa2f1c43b8bcd170e208c5dc827b05ee2c8417f8b4d06020c0c03f8a8f007235d470b825921da18041d883cb0a7222ec232891b112a07ac23b82ad0de609245e942ad8f821dd46a189db0d0e27a44fe824d189248da13dc7c10d4a15b43ba88fb13d6288413d42958a8a2fca054c82504a62f0402d8877179a21f45e38775006e2dd45c3856d01522d348138a2110462ee43528f26815300e412980a8850b07dc622411180b6198408840ad80b6198405642818f021e0c45f427b80b619845a542598f1640e2129c05b10fa2a6a124d1e305723f1a0bdc0f10685038e7118bf2815b15ac2fb82590bf500e64128827104600dc02d887710fa038c5ba8bc1170e2cec5dc8bcd178e15b4352877500722d3417f9003204d00e6071886107fa208c5dc8bc100b621f45e387c110ee2f343ba86a51592178c01c8bd3175e0a5412989db13f6288c8fe89ed040a02b2071c82300b621f45f4403987fa016c33088770c5221f407182cb074e00e40ab8efd055a4ad43dc403980b6198401c827b1331038e1fe805b0cc221dc3148081049209ec4cc856b00f205ec0f980e284f70aa43b2425380b619846ba8e170c020ec42f8424987fa016c330807d0102485c03c89990eca09bc4d8405b9036016a119d28104f5072648085b0812f2524696405b904a00dc0e4805b1046025a112cc63126212842c3409d89ca28b43b7862b002a0a0202dc8270332072402d8863014a0a1202dc05b039207640cc809d0fc2224438f86d4843b1f2412441d9904e0ac20e4c05b013a218c01b81d90392087427041d9904e076210ec7e709ca300c2ff838f028619720ecc05b10c60764436821d09ca29743b7421d83b20ffc10e41d980b607643f38e3d180a3bf418f917083b30764431805b0bba087604e8be521290766431805b039345b44328e268383072411940b5917e22ec44d821d01de3eaa02dc25324e600dc411825316ea02d45d18b8705ae26845dc81e517821a9404b89db138224f45e6861715922a3c52a85e305ba2c840e086af044a28845118dbb13da349421982e9178e016c1cc86c90d9a1eac0ec42e9a1861dd429042258d4a185c42a885121da431c11283cb0f020fd458e82170f9a2264375898d13ca11cc2ac871d0cfa0d542d5834283832f043528bcd0ada185c5478a55175e07048a587cd1442288c6dd818713da34944c18f9f187902a643180a90bc10b7666c82f71dd6288216bcbcd178200dc5ba861718c631dc6928851218e10cc3b88a33178e208c02d86c8858b2e746888b9a854b0dd44644253904e208c1298be700b604f4142cbe519862c2c41b8aaf1646089a12cc14319ed02a6054814900321f4a112c85510a2233c1e5822484a7446405ac827016909460fc8e3115b5092e14f8282816b0ac405a8875178d02d641180370562025c59d809d10c6092c05a834b245e0d5c1aa8b2115da2c141ec923301920c8c0fa81eb1836119205ac863013a208c1588037012e1fc4125851b170e2dd42b68bb916762f045d18ac9151e295405a88eb127a26844ed89fb01b646f4582825116420f6414283d90f82350c58e8e050dc209646518153012a0c0c8f191af1c924a7a128cbc117722a9c5b091bd160a2e8c01b8b750ada036c431809d0fe2092c28d8ac9151e295417b8253133a24e4773825104b31f041538b1d1ce22fd43fc87771131094e28d87f110c6094c128c25117a5094e2b68b0d05ee036c3e0825905ad02d628d87f1006e025c5dc8b871746273c63182c516420f6412989a51352268c61788f1115a270c8de8b05016a0a165e981f91bae0c8c05883810b662bb205ac391006e2dd45d18a8f14aa213c05a8b1d0caa06a41fb90870549094e59083d90fe200dc5ba856d17722e8c06d80b50e022f4c58281f91bae0c8c058838115da46d407685b3190e16c447483ed0db24bda05acb210f8200dc5ba8ba315922a3c52a82531282365c61782a7154e2c7437088cb17ea25ac76780b51b4a3492139c1f907020c8a129cb21072200dc5ba8ba315922a3c52a884f016a2ebc14283ed04a6054c30c8c791a3a25440588c1b03f6375a129c7c105ae0c0c180827313c61a1c45689fd054e094c789877705ba0f4c20942d78f8246bc19e8003000a1b8410b8f130d0e27f41534285806e0a145ba40b587b21f043528ac9151e29543b982470d762c140e88dd7064602c41c08d1d15da18640d780b513fa094a162c03717722e1c5ba82f71f19092e12585e085630ac45f288751671079623c81e48563208c5f142a785c21de43fd42a59e9a10641708eec850b321c0a18c7912a21804225905284e71b845fc8c1684b3) (ReplayFast.packedGroup 6 0x3744a883d900c2210c15540dd829e0f6442c825b20b6037425a8dea81bb08cc0e5829f01ba05cc87140dd81ba018c19290450a26212c364425b8c5e0b320a7c3d9070a0c940698ff1059a032412d832303960a7c4398821029e01f41418c0707d2018c03f887f09ba36343b3414f829e21a48eb43e980f601e403b801a84b70f6412d4295808e440212dd17d215509663c28e0881d7096444c409789fa161a03ac7c1030101663cf8f5a8077158c3a084be804b006c02c85e0803746a4007887b1f69004e09781a707e619640758097031500466e386e8801f096c0088013001e00ec01286730bea160400d80750e5614348d4803712a60044009800f0bea16042e68a0b0c061764845881f234219342ba8d6b0bf1006e8d4803712a617d42c086730022003c009825b003600ec01288731aaa29cc1f4850d0de61cdc3a189a70b523cd434e8e0913a2288c2198d97052a12e21f4d1a9006e004c008800f103e46844a9864d0bea16042ec85cd2116282c1f485f9904228222fad1a90022003c009825b0036207403a8555103e19cc8d0803712a6193452889a3138619f4539901088131cf440e81c086b70d6c40984088a5319346b5425b90f246a202cc0130022003c0128059106e20cc1a586f30bea0dbc1b2807513122a8c37b825b03f214a22fac0130022003c5f290428be7171c52f41c18ba2011c1c3816b00fe01f4858880f1a8a070412f45f18b963c8a2eecb790c2e2f4207dc5bf070a0d1c06b80fa8b77036484b45ab8a260ca494085970c85169e59f8b8b15e22d3c5a8459b8162035c2c48b7888cb132c3e58754885b3bf40ba8513085a3b6c031444b84424952186cab5006e2b420adcc7718c615bc83888510b0e0a640ad84ff1176228402b88dd12da27d42cd85a7018a0c34225846512c5169e001809b0d6611222cdcc630ade161c27f8961088610d43c9844b018a026c04c89630ea2463a225cc630b0e13fc78d844b1129149e0018099231e3e3c29384d08b2b193459f8037165d164e54a8f3e8b23144c323458f8b923c022b9cb3f16a20bfc2b9458b95ca402c9354577947a2682156cb990aea0ab22b9cf07174e2cfc5e88b8b15e22d4454186448aa339a45e8454996fa2e243038b7a8a873c2401b83aa8a730eb41d3819720ad14861f683a71e0d0eae29083ab16cd14d659b8b3c8a5729ec5bd4521875637f209cc1392485142e17b850a8373083c23887c70dd106361e48a6e82db05b40c681b88a372c9459f90f317a1142e1d98ef519d5095e19683091766095c5e7870f2475095e17b8bb317a2123c3438933108620741a683c9177a0c54189869d0df202c40e881e11612207c39f8b8b1a1e139410282570b3a0bb48b144f98c0e26e470444eb8ba21e72272cfdb173109c65d982712511128e3c390f688df13945bc42719b762de4247803904e2128c5d3846f09cb15bc270c2cd173111be2c3861708dd128e4428271891e00e45bc8bb31b7636d45688a9714b62f2c2678271174e22045e88fb10f0a1ae435f88130d461a840f18c0f0b1509c66da8b7912ee36ec5688a9714b6155427084a3177a09c477d8c4d0f0e1e244098b0d1e32162a138c03d1b7636d45688a9714b607440f081db03c62c243968b3f04e21ae44098b0d0b163a2478c4271926636ec5688a9714b61dc43c2878717a2163c3008ecf10be22cc1d88271008113865bc8dbb1b6a2b4454b8a5b0da61a745c6830f006a31343c38b9903b6180c2c744d7909e268c34383c9126602440e8834d05ee0c5405884d715e22b4452d8dff05731a1c4d1893f0571135e39c881f0ba220745c5859d0d962ef42598bcb111a2a9c8a087a3178912ce40e8bbd0e72207c5c58885188a2e9c3188a51173112c65b48062895f07ec03144ab969e2cfa254c1e10e1a1e147de44a792662de413889fe894b0f141b18cf31042024459f446d88da11c45fb44a18d6a2e5c5d2860316ed119680e86ab0f25112e7d782fb0f261ab44b1444190362f2a217cff301ae217400484570b4510860318c791bed0fae5ba8761075616221eec66d006e19ba1edcbc71772305c5e043d3806e32ba1d5c56f0ada2dea1d1ca211b76472a1ccc1eb043e096a1c7c8211ccd0e2e04d815b18190d4e1db835307131cdc1aec5cd22710d4e410831f009a0d1e06c83850ba24584092431f96ca2bc459f8b09103a207c5de8ccb1716204c1ad42f586aa083c61a8d3085df19cc5c58e791b110bae2b78b9885d3207432442dd859a0e0c5928b7906fa2cfc1c38af101820d2c5cc82dd174e22045e883c90c1a230216ecb790ade2c9417b8af116f22a5c52d8673035e2b0c301909917a2367c635899d18c621fc3288939115a27045e58ee7010a33cc8a642d78e8636c2163c81706060c042d880db1945002e5e58673111e06bc3398b3f01da16945de8357001618bc2e68f5f20f23e145d9843308ae02c437a869d22f2043442f88eb0ee2440a15cc6ff05dd0ac659f8b51164a16941d983ef04a50aae19290a701b20aac03142ad8ce616945cc8e790c0e35aa13dc6031ad5094e59284b715e224fc4ac8e4282bb0f2417190590825051e5938ab3161504462ba9048815b3c2406d8b8a814b1c94464409d807a128a02dd111142100e65bc8de7176500de02d887b00b6198401c809d006e094c5ba805b0cc2)))) (q (q (ReplayFast.packedGroup 6 0xc4c49a88a901fa135e4428cb5179505be5a8857f10422cfc26b86c90d96117422a81d103ee07b40318077019e1674300863f17a231440b7852c89af0d745b28b510d5e1d3c3b8865b0f2e2f445e58ab309ae2882296c35115e1135e5e8881d10422ef426b8b3e83431b243658db314523c1429d876882cf0f243b887971fde2f2c5ff8a27115a06841f68e0102ce21ba259c5cd1042207c59f8b8b1c3e04445a88b990d16458c2fa44b19e5e2142252c6f50f8e471c3fc414f8d5e1fc42438b090a461c345f940eb92b2288489190ed01d501fe03f814e8877225c21d889884e3288412bc25704e1123617f8fe11ced110e3b4853b0ed90fe66448c9505dd0eee2d685b10c9a29ea1c9c3f920bd05d606a81750b390bbe171870d04790ba62e8838501ae04820b7cb790ba20d4c5928a5908b62d9459f863b02de05cc427888d079233645108933134602440e884b3009a210c09242b18b323c8c22e8fef09622722147c9fd20d909ae17181af0ce62e6473c867f1382272c4b088ad1f1e28ac1c983ba802f2f2c5d3800b16ca2ef400b8b7902d700d405fc2ef0137180c5cc4017801617445c58b65177a11cc5e586ff174e155400b8433093225cc6278cb9154e29245e28b990c5e3e1441f80d5180e354c28385690471005e5d38b8b20f216645cc8e790c023a7c528400b8e86220400b8b79103e20842e6887f10862074005804702d601fc29689d50b31002e40e809b164a21fc5e58821167e207c5c58881174e2bc405f800b056102fe5d381af171603b41a682f7152e296c5cc8e790aea04446b589a11352268c3048931128a22b44e18fab20a2129414740178afe0b742bf82cd0afe207c2a1809b110239e400b409b903e220443f809b16f2207441085cd177a037442e8c8d0011026e440881f0afe026c1748e788137207c5c58881174e15b42bf887f1796020c5a88743103a00d45de8b990c0602fc57885a7035e094433f8bb313861bd46dd809b0b0d02fe2bf881f177a2e2c2b68743008e176441087e3167e2ecc17f869d238633842198fd2802f15fc40e80351732207c5de8b8b164a22045d38603017e208443f8b3f05ee0d3400b80e50b5e26844d489a31d3225144e18bc5067e19fc2038668802f1764023874323fe382c00b8d9500fe123428640bf97322e9c301857f0ca5026e221887f10e62f2c34e8873110215fc5b282dd1b7615bc2c4843d004602fc54b88fb0136226c7d98305164a020c5a840bf9b7615bc2bf858901622b4422284330046268c6da85e3103e2e2c2d6846904d617645788653064e02fc0e88dc5117d09ae3a18821097a011c1354661903e0b3432088730106180473c83ab1b3e207441082cd0c822174439887f0c022de45d3866b16ca19845de4197875a0e9c0cb84028cd70e1c3a180470bb214b403f8081080642dc8af83a88a5b14b4858466995a22a5c1a68c630b1224c417b822501222ecc0e8873912f9199e467867d026614744c0466185de2f2a32ec93d13424a9c8d743bd939e318c1de4653973215bc6cf43fd87fe0ff401246498c6200d2322c5c90c5216747918635819e01da319c27f075918ae3038f2f1c1106de22d81b68c5345048cd41038d961b240fd845d00c503fe06c863b0b3901e64288bd080ef01dc03c407b906603fc081407980f601e40124627906e2f3a30cc7db0fb200922fdcb93170a2c7c5758ba1179219340d786071a95162e5cd8bb1156e162a2fccb4105fe2cb22fac5990b3a115c06c80628bc3171c794403b8baa011c01d45a381ae11fe2e58ec888c715bc75c43e9a2c649221b9c95f14350b2e39d8b2285471cec65041ef8fea106a06ec1ef0da6037406c82cb00c23fcc2b382a3257a012441f90b085471b4c06e80d9059601842b3909b108a42c20f7c6d301ba036416580d105460fa40f784d4859737ac03185a910bd0a8e7f9844d08fe16646f582a3257a012441f84bc8547113484d884b097903767f98083064a0ca47c2859d0b3e426c6f5863f089a07bc42583e913aa01fc0a88e5481070f64440887310fe020c00a801706e61b4c15182cb01ba034440f8325208a0de484d884b109a01842cf867508c205144ea814f8102100a06ec25b10e622040a7882101b90a8e1b986d304b6020c00b801510fe21cc440814f07b24c342318049103e168c43483a905463d043cf8821107e210420186c900fe275466645a387b2020c05590e285470f641d682f300ba0a8a1b9c81f06e516064ca858885470184151864312a10dce1b9881d1701118e04183d901a234ec19281fb109a37ac2ce4373910221cc12d8e790106053c1ec8ba717322bc42ba81af06e62de43018d6b0cfe2cfc4e183791b7630b21b9c0d1064a0de44268b3f0b3a18046b5425b8106005c00a8873059a096c61490c52046118c76a42cb810600541ec8c8701560dcc822427b90562cba041c8731102053c0418821059a037640f8b8b1cf20eac5d38b3f16f22e6413d8af0810703744a883d9010631e43d780d90556375c42682338d8e168a041c23301ba25442c0808312a221fc16587b70b5314542cc42cb980e03642ce408390fe020c0a783d9109a21242e683230556012c0e5911d0f4a0a0c165825c8b0303744a883d921560eb40cb8843064a0aac8478515096b210483c43f38b32167428a87ea8467) (ReplayFast.packedGroup 6 0x21141d590b11995122e3cf80cf1cf23fbc36386c3086211a4245835d0c8212840bb8b8b16f202c43ac43e780fe1e841a28241214a207c3cb83b70092033c3d18fef075a14e40b487eb0ede16ec92e8325226a0eac36188470a1a332a1c9c27f03e6380490c8196868f135c57843458f3e1e5c1f342e990424b520eec5dd174d033e3cf8037019e1e5c44640df86b22ce2066d0a3019a0c92067c79f0f2e00dc44480158f4615ac06780150c8a0b32067cfef019e207401a80d90b1d033e7f7881d006a45ac2c780cf006e037c2e4859302df05bc59240cf8f463fbc0a181dd05d20b348b1834522d6163c32280cf210a18ca174c2e903ba3fbc0a18037068e198c32f80250726392a1a3c0370f3e1e5c443434585d23fbc0a187a322c617f47ff8763075e0eb48ed819f18fe16dc1ee42e99fde050c01b879f0f2e1e8c34b82cd111107767f781430f4607743b185ff0f463fbc0a187a1214a21a471682e9004907760ee922285d300dc52b87a11fde42948f28e3502e60c941a2807e831f0354318859c820b1efc7f340fb81ae0e140268347020a03ec3a3845d1fe24754193410585d20e142e88d4f031e13ac83181048913035c93c4409847229c483f876687c70bdc34e834f0df63b0211fc20f069e1bec11f42b792560ada179c35505e50f86262903c872b401c18d437d87c20c9219cc2f703c23c0a179c3c905ee356a164c9931b76257c51085e90bda41c4278813307963c7207dc3850b8a42cc07d86951a9d09c662c8cd884a7259c4b6891b118e225402b8c490ca215f47a8418ba2c616642ce91cd08ae1faa037c037177a00d45b2881f171601bc026831f068e1744720813581ae4052037c017006e2f445e283b704522ecc5d3806f0df20e54397406f8da600dc5d9803501561cfc03785bf0ba217345c58b6500961be4578813507062f644ff8383035e00dc5e287cb0f9a005c2a08bd1152e296c2f1830d0da62ecc5da803501da09c46e08d03204e186c30e83b107962d4444c917f05e62fd409390f90caa0fdc0c541358da600d401b801700de17342df8b8b16ca17445788bd114b6178c1868473164a1b4441083630792288459f8253126624fc4d183f71f4a266a037c017006e08d45d98f490bc601bc1a5838707060df45e88b25061a2f1454b85410da22bc459f87cd0f96289c0d782f7079222b409a8e430836078c1fb8df305c901be00b803717a201bc3698035031a00dc5d9881f171620845da85e3061a2f145788b3f04e237046818601076216642ce91cd22fe4af4068868f0fd509c61ab80ed178a1f2c3e68a5b1442289c49f89a3115a12cc1638b6511f630941a08fa90af20b22037c037103e005c3698035015620845e88b2500de10245b286d104e22cfa037c037178a20843448037164a2ecc00b8bd1103e08d47a485e30f9a1f2c3bd830d152e094c3688af1167e0fdc51381af05ee0f2403788ad026a24b420d81e305c908a644280aa831b0e0c2e880d7216648cc24483268157207416680170f6602ac3a18229006e005c79f8ba71bfe485419c40ab802e0b3490a803701560d2c1c1837d164a2cfc17b86b50b1e02c40c68bd086732f141f18bca815700dc00b888d0daa0b342c78f3f0c4a208483391cd015614bc95e917f06721a3e22880768a5f0b3440f8f3f0c4a47340ca8017103a00dc5c584330b1e172490a8f4b0a5e17dc3478e0b178a2f2c5de8bb316ca1f047f3452f84723754297804726091b5601b801717a2005c3d982cd0d6a3cfc114858f0c4a419c8e6814901561b5472083830642499c85286ed08ae114432f804b00ee330401246d5859a1ad400b858f006e48541d880b110422cfc59282f7069a29ba129cb2517a22e9c1e482528b2b2cc42ca8b2c8da32c942a08bfe8d6b005c359c037111904d65ff83c9026a356234dcba716123a5c5b244b580be37bc8d24017859a005c25a43e396ca023c5de425b82e20aa419083e2802f005c83388411f09005e00b80371789005e00b887f006e2f2a00bc25b0c5e00dc59288410b323e148e681431e961a6c5d98017161236147a4823a802f220443f881f103a005a34dc45d18f245ea34cc6830ce234a2168c2d1046112a61b08c01079212a451040e995e203a464e8ce28d1348b409a8b0a8cf71f9c3f480248137026c5bc467598de245a173c79f0d9225f4173924d01063d62265c4cb22e919be2398feb19b919b61f7848c8cd72e2c2ba8b9889572d442558af08cd3268408840af815e01da330cb5105f22c92175c2eb16f1114e3998452822f1e7c67681170a59194e37987010da207e4582449b8c9a36221b3c0d309350a5e39b84af052e0f841b345f583f202a463c885b1f4d169e06985a68b570b8c17a45a786ee0c92296c5ab10bd03360668076895f1ec498344219b5a06bc2f28682877f12bc1914367870a4642189c7971d350ac615882cd22f213a47a0853b0cc23992158c76d1b6628a48bc86611e810a5e39b84208393072447e416f96a20be4357874f02de2c2414b87710cb61e5c7f787a317a20efc5598a2112660ac42ce914111190ac605880d522520c5214bc16f06121b2422e82b117a206843178f85052e3d02158c6cb03a205bc5848b5106262bc41b08c510c02167406a80cb05610c4e5a883bf0d9607440b78b0906ba2d9417c830906ce)) (q (ReplayFast.packedGroup 6 0x2fe1608b3e8157349c5e5403f910202fc01f405b80f2288c4f68a210d0e36d452d8a97178a2f2c220881d1042207c5de8b3f17161a9455391bd16ca2c2400582d717a248545d980ab187a093464486f517321394266828d03860c0c02d407982be01e45bc822d0b920b6c07f82bf06da2f445e28bcb17661dcc84188511c2e1a2c30083b100c63a342ce917f08a201da0afc36d17a22f2c15f8bc51c2e0f2c5d9877310a2057c16d869f045a19cc03c8ad114b62a5c2208b09090e1c344fe89fb1b6a27a487c90d1214230f41bc81d51176188c26685e7167e225418188fa85b70db45e88bc505b62f2a1b6c88104590afe1168881178a2f2c5e882bf05b7281c59242bf903a20841db82da845b01e4446803f96f22f145e58441002e20745de86a5007e08b41b68b08845b2f145de86a5002e2f2c2208701103e2e2c3358e79045a36ac5b2422d978a11045e5822d07122eca116c5d10ee62be42178b24807f2f1440e8bbd0d4a005c5d38b7917961104578836d161200fc5bc881d177a11045e58017178a1a941b68b0900920e3c59282bf04590e3e5e58083071d0db6005881f16ca2e2c3358e79217d00fe5b2871720da00fc5014079978a01e41b68577017f02fc005881d0afe0bac4108bbd18ca020c23340bf903a2ef45d38bcb16ca207c05f4577974e2f2c8638bd086db01e45d38bc51796431c1b64079833a2f145e58775109e15fc329807886db00dc00b8bd0822715dc7b5403f86da00fc38b81af0aaa23bc4bd89c702263b746d680b11a0919562b78e988883207422092e310363d22329c60d09c1192e19381fb18fe0c92320c6570cb2232a15fc45b0e6e173415f43a1a3ca0e8426f879b0c5a112a2ddcdeb07be37ac0fd83291bd607ec31f8c790b2e1b3a296c5bb1bd618bc42c81fb0a5a1b3a2ddc9510b7631e2084c64d0212293231dcaaf167517fe592853d97a22ecc29e8bca8a8315045e5403997a22ecc5de803917321a7430689d08a832f445d98b3f146e2c2229ec4a9161114d63e488cc8857083c3364319909e150453f884f0a7a213c2a08be5104e14d209ac3810269048602383990ac6175418c84c10856032407c81208bf70ddc7f845e5a19221522e2c6131c4114f643c8a328a6f14f429b85f680e3186403886f08b7f15d43038c3b0b59056e306815a8b6f2074971430b8d3a273c63b896319120c2c4294593879241c22bcc469149115ae4cf81d102611566365810303f607cc0c8441987ee069c20c45499a9a275a298cc23102a34c224dc603093514be39b8ca0857f130425e8531057e32821a0c6070c9a35a452842c7858e0d02295c8150dbe0d02294cbf31f82460a293c4491c221562036c56f0bda17a4293813300da13420adcc6302b641ba18bc2fd01760c5a21dcf170d761ae40ed843a8a1b2ccc3848b388a173fbc08144eb8b7a44e226bc75b0eba1f143e18b0689a730642f28850898b15bc4cb44918922161a259c69d0cdd0b2604582c885730d5c15c44a585ee192a245c8151e15119634e84a48717007c1c5444b806e112a123c69d048d10c636991ee88071bf4329407b906201ea0aec36102b90e4e1a6850a868b1a94232430f8dea0c3a10ec6f5043903463f0876680ef034403b413f827e01da0a2c14500ed032e06580768193032403b414b829601da04ac09500ed0af630184d28467033c3cf87710272080c0b7881f04662f4439c8821164a09c40e886cd08662e645bc860d072509c65cc8b3f16f2183417b834d04e108ce3cb879f10f64a920b7c81f0f463fbc3cf879702de035440d9195111905be101873902721e8c7f782330c7617240c8859d07e621ec0b8863302dd08ce410820306ba04e40678fef02a61e7c3cb87710d1217ec20182bd0466290c55a8b15172e2e4453c8b2f16aa14ac57082f70aaa0f240d782b9201a192c4ac89c30c360fdc20d8f2d1fc90af65c48b130a922d4c56f8555201d08ce2ba864d0466268c4e18345057a2d8a1a2c64d0aaa409434186070689100e3448b17174a291c55c8b9d16622d5c5718b7d17fe0ae451043e78c0e0eee2ba852886bb1ce41ae42039042059e3cf80cf103604e43d18fef0f2e1dc41dd87d5074a080c5e58f07164a2f44584836117fe059c5118d9703221a6a1d2cbcb07ce0e921ddc79710361e7c09c80cf0ee20e245e583bb07cf2f4454b8a5b15a22ef45928b9916122cfc1758b790c1a1c0417b89b707ee294c1fa8eb901761f1c76943bb8f2e1e7c09c881b07122f2c06783a597a22c945cc8b09167e2de4306867902b90e8e2c3867504790e4e1d18856868b2e940d78aee857b2d5c5aa8add1652181c2944233857a3b442d78cdd01da2b720c8c63b0c8904e640d8821068a0edc3d082410092429406787a31fde1e7c3b8881f027206441d5823307da14841d4827d0fd604ec012925d0d8e1b0c66585d30ab61302119cbd1177a2cfc5bc8b9916122bc45c580ed041e2a0c30683431f0621420cdc70117e5064606c863b0b9208cc92e41398f420d14120879f214a0e4c40f8bd1019e1e8c7f7877102720ea41d381690fd604fc3b185bb24ba01dc25083ab0d8e21445c5843114422e9c23489a3077504e61a287a1048242941c9881f0f2e0edc02480cf1fde01fc15f83e704fa1d8c1d284030336064409c80770916497485380d9108e) (q (ReplayFast.packedGroup 6 0x1fc06e866b023e020c3368920823f19ac73c8b99070a17641aa8bb30d3a2e9c5e88e69085624840a78b7915b202b65bc8b8b14b626844e080ad1de23b94843867f01ca03bc16481a30b36047a0a7c0d71fe2167c22b90a481bb0e1401a83e901ae32dc7f8407f97162c244108b3f06aa2ef41078bb3017e00445d38ad114b62a5c0248af1035e03b40ce80350b9a03745e88573029e2f2c03f85450ac21574852819707da0d0c4a188ef138e16cc0e98684832f45c41d383a9031609bc0a4802480ff1cf401a85cd1fd242c425f8457010201fc29b853f214a26ec0cb867722c5053e0768355041e1bec1718785029e0fe412389f912aa077c3e4852881bb02fc2e68821177a004443f808301ba0ec4969419d95e22e2c59f8ba71cf219ac15684ab01062f420bec50f0971059e49b8a20829f313c6048cb9043a0b1a05fc0bf029d03ee239823a817f2d940088b0910422cfc0ce85d101f62c940b3887f17a2481c05f86af04ae28841e48d03178a214c3b882f30c021544110859d0b32032c9148460817f00444108b3f033a03ec5928b09069e207c0b3887f240e2f4417b85d116ca2ecc39883c902fa2f140d28b3f05ee0d3c5d38b8b15a2296c54b87710f6a2ffc0a9818f144228945cc8e790cd624cc49f89a3017e271c7c88abf20a21ab475b80b4834b2f4436586c903a2115422e899f0c0215448e6818f029607c4031417d833a059c5d98821167e03ec5928b09103e21fc5e88b8b16ca20743cb8313177a07445148707041e11cc0d2809282cf00444108b3f033a03ec5928b09069e174440f8ba716ca2e2c5688a5b152e2f2c00b87170aaa0b8c40e8bbd041e11cc0ae8bb30482059c5e8822d039a1b3c0ab83f5086639e40be849884832ecc3a78011174e196c116883f12f908b658482e30e2e0744514823d0ed2244c3df828e8407301c41d41a58ed2277c49a419d96f2207c0838011174e2d945c581a51796005c2aa816b111a06745d98ea709c1069640f8b6500222e9c0afc81d02bd05ae5bc816b1779067639082e682bf21fc5e887f116f22e2c5688a5b152e2ef401a8b9914a2056c4d0415d841e0d3c0f083e31e1d04c65d38cad179504966b28b24802300444428bca81573e4c59f401190821fc400b8131176622040558011103a080c0928a2905d242a43b4853b0fde0b5484f8fd910dd04960988241176502ae0088131176605740f98240802304c45d9812502ba02ac166801081570d4c2ac8629109607ec32580798d9e115403b4011973222045e88b7905d6183441f8b7902ba04c45d9888101562d9458488210d921b2c21981d100f2207c40e801080f301e41a3415d8fe2005c098815d176504963f8801702622ecc092815d903a080a092c7f1002e04c45d9888117a2057c0ce8125045a2e64166815d0b1d04960988bb311022c241718b2506c2057c0d280ab103e2f440268125016206564db89fe82bb0b343128221019504961e4836105c6057466c83ed144e22b420d81a3024a0474425837f032a07f436541a597a22c941e48661034a090641f86ca845b18043068b7908aa032c2ce41a583a232444108f06833b04c45d9883f1d61057e055814f90420c7a008cb7917a200d45cc860d16ca2e2c5de8473167e150c584871715a2296c54b814f070a057c008893d18c631dc2cd8d60802320541aa820f0916308c1fb83f5119619043e3801082bf44dc56c89da829f2cfc58483550fe22de45e88035173218345de854317162b4452d8a97164a0e944db8cd90f161e340618a21117e24fc24580be8263067409889210fe2213c35788210a81041621986af002e2d9440e8409020a2ef2098c6af0262207442780ab16ca2c2438b87f1029e3cfc40f866b0bfe02ac41080fb1995053e5bc82cd007104c60558b6516121c5c42786af02622de4166881d007104c621987f1002e02ac5b28785109e1abc2e4881f171604c413b827f2282167440e8bbd1fce1efc53880770bfd04c605580170d5e207c5c5843316ca1a343df8fe70475038e21986af16ca09f434687bf0fca3f9c5de40ab910a2f2c0988bb311022f443c2881d177a2c2437d848f0ce6296c0558c27139e288c4fd814f01c502ae40e8bbd02622214440853d164a2c24339848f17662f445e587850df61a746448aab0d720744055885307621352055cb0917960b8c5e88785177a1bec5688a5b152e288c5138d97115a02ac400814f0f9213dc2ab898b131a231c44c81a5079a106c1aa89fe82631cdc40e8bbd161222044428bd11796005c171870104061b2429786cb086600d45bc81d117320bac3068821167e0d5410783a280f346e4488405b8ed21db429d84e8807f221443c8ad114b62a5c4108ba7007e2c9440e881f076e2ef41c48b8b1612114c5bc803506aa090473c89211e0e14046be403f90f22e9c43f834d079200fc4ba831308b607442ee899e807f0f241a68ba710fe1cdc5e2803f0bba21544cf8a2103a236ec47d86a50d9a2ef4219882923d500fe01f86011ebd00fe1e4834d0ad5005e02d8017007d016e40f81310a86016c5928bc500f2288441080bf0d4a16da098c81f1716223402d8b2517a22f145e5877500f22884499815f16ca0f244108b3f05ee02441a68a6f03a202c42c7813109ca1a7c5d9415f903e2e2c5e58bc500f228843438aa70475) (ReplayFast.packedGroup 6 0x3c79f86250b920044357822904720e7c96b8f4f24fa006c5c580e30ee242a4225400f903a00f40078017179621045d38011177a207c5c5806f17661ce40b7835d0d961b245b281ed03ee10cc22a845d0dfe018c6c8863512f216744e280cf1bd6074a037c81f177a00f400780171796210400882350d5e1a7437a806f00162d9404d808d20f208e42fb85fd25ae391c0a18c410406052a04dcb8b08e62f2c5d38555152e2b445cc866b1cf204c45288da9035206bc4d287c90f8e029a037c00f111900f640f881d00222e9c0078bcb02d62d94005888c801f2e9c43f800f16f20b340ee82eb00de03a401e8b2480df003c4208011059a0bac5cc887f03ba0b745bc8bd10fe22e9c52d8a9715a2041c04d8b251042207c59f8e7900de056c48a80ac8137003c43f81dd17a2336440f806f944a271c5108dbb020e2104008800f059a2e645bc887f17a22e9c5c591eb1dca10cc2a2829502be2d92007c011108221fc5e8873f001e2f14037881d103e2ef45c58821167e07045b2847301362c941e4834d05ee02f404685990b3a10cc83380b1086229bc5d98771034902f65c58ba7173239e42df409b870e035c7f890b3031a167c0ba859080df003c008884110fe2f445d38af1013620741c1881f104200f45c58b3f00de1a4c0c5926716a1026e420800f164a026c04692dc813700445788821167e0bdc43f8bd110820f241b18ba7035e003c5e287f1046a296c54b8ad1173215440a4818f013617944cf80bd144a289c1fa83f7115a106c679859f05ca132c21989271252231c44c85470f02140a007c87f17a22e9c00780fb15e2208459f82ad1bfd03ee007814910fe2e64008884117a21cfc5d3881d103e0e1c5c58e79104216742cf81c10a262d9432380fb02ea16fc1928b24829321fc2a88bd10162063c06b8148831f21fc2a88bd1007a05260ca8b24807b207c0ce400f802221045d3808d0b3a02c40078b5125ae137c273814915e206bc0c78b2501b200f4031418f90420e4c59f403d903a0e0c410803d0341052643f818d031e032c1f28e2900c60bb413a400f908202342ce8ba703c22bc40c78e29044235ec2dc80cb001e09fc0a49133075d07860468821167e21042ce80b1002221fc5e88ba706ae207c5c585b311d624c48798b2501b21a2c1d091e710e2398a098cba7173239e4528867102610676410819c83a72e9c5cc85512049065e5478a5517ed02fe21185e91ed613cc213852508923aa423e408d806e02340cb82cc811b0b3440e8631011a20848b18625108600f601b887f002217345d382ed17a21cfc59f881f1716070457880ed06ae1a4c0d78b510d162c9425283ed1faa3d2c2cf844d029607a4506825f040a00f467e910c811b00dc0678bb3177a1a74410801122c60bb4316887f17a21cfc59f860116ca207c37c8b8b1086068459281d30ba2095c510834d1b8202345e282f104ee1efc29c8cb1017e276c05889310a35074e5c58af100960d44076825d040a447c68741a18e7e06340258bd8832f18bc96840cf819e00dc1e981a10021033e0f0803703a62ef40f88197006a005c8b180cf03ee055a0cbc0371796065c5f78bce83e300dc5e5819700222c245308bce83c300dc0e981970c4e00dc00881cd0069074e01b8197103a189a0e6d1630c620a120d0c73907a5065e01b81a1164a065c06781d3179e005c3da864910560d3459f4197806e068459281cd02ae07dc8b182cd032e2f3a0e9c037034234fa0e6c01116120da45e741a1869600dc0f081d303f607e460d801107a606840e68efd2159074e0e9832a83c300dc0f08bcf076e00420f0c173106207840fd80630a2e144c1e986c883c30d2c19181d39dfa055a0e6c1a1214a3bf48a8815683430d2c1924197806e0c2469f417d8a9a193c33e40498b7a418c7c5859f14b2012403b8063090205f20b3c96b089105762dd9114824b194415e411f8d460c1446a40bf8b3a167c2168460813715442c2408d824a2d42041c2a902e2018a040c81d046501fe2af84590981016e04680811e0900fe4be879f1b661b247828459089e0204046805a80232c240088ba7017e01fc39b803f1796005c08f8b7902ba1b2c0b38197052e020c80b8af11242026c40f826a832f00fc05f807f0e6e005c0b3815d0d961b2422784590022047c15882cd0341059e008803f11190576008807f007e005c3cf888c823f1cdc446879f194100fe05f807f0712208403f811f164a207401a82eb173221fc5e8801103ba2de405f8737174e2cfc0ae85d9070a207c01f8b8b1cf20bfc10980ac82bb004408f8b25103a00d440f819c823f21fc5e8807f017e00441e4838903ba336451084a715e227fc17b846f007d01fe05f807f164a207408f85cd02ba21fc39e8bd110420f245d98bbd0d3a2c2437d81e1167e024c35e8935086622a4617823f1a0200f423484bc82bb02fc08f85cd176620745de8b090df601fc5928bcb05c605744ff411f961201fc592836116122ecc03f8b25103a2de401a82eb0022047c5e8887f179620845de869d0df6078459f80ab05ee083c2c18339121e08f44ed87f51a61053e0b38258823f2a5c52d8ad1177a1bec5bc8ba7006a026c06ec1e106c20f2466c9019133e28843c882fd05f624cc1ca8fba80ff207440f8b0910422cfc1aa8bbd041e2ecc34e80bf0022))))) (q (q (q (ReplayFast.packedGroup 6 0x94a08ec1b320e6047215cc0b106350ac64b089a0855b099413182048553015c4b6426f84de134214bc0ab13e61e52013c1ad0352009a018c73b00610a5606b8deb10ba0a12147c55508410a161c091ba850301dc2ce427f90b240bc603427190be0abc6f5403190b200c2137c965019d09ae06b926484b7096c367425f8e663caa03ec01900fa458c1418f4f0b42407c26d91791b0509763e48a9084b3019c46a425797462e1c5e7864d006e2e52129d3030b61090640d800a808b015c022423f827223e211dcc23011508ce1e389dc845b313c604853080cb038c046402f8172023200bc02f00c9004600b8010832f005c0cb4229802e4242112c02f002e19020adc02f002e056a06ec017005e0372111c02f002e14d2110c02f002e094a109c017005e135a102c017005e132a101c017005e10ea0fbc017094507c60178017077903ae00b80ea83db005c32e41e9805e005c23641e1805e005c1c541dd805e005c80241d3802e0ae205ac02f002e02d20e0c02f002e3c4a0d2c017005e08920d0c0170501009e0178017004d06760178510832b00bc7474187805e061a0c9c02f002e3f92094c017005e04a20c8c02f002e47a20c7c02f002e3a420c6c02f2039062e01780172311062600b802f1af905d60178ec4804300bc00b802082df00bc00b8c0a82d7005c017902a82bf00bc0c44157805e122a0a5c017005e3efa0a4c017194505160178570828700bc00b8438827700bc44f4007805e001a09cc02f113904c60178896820b005c0178ea481f700bc00b8bbe81d300bc44d40e3805e2252067c02f002e2fd205ec02f002e232a05cc017005e231a056c017114102ae00b88c280af005c02b40a7802e22fa04dc0171131023600b88ba811700bc4494089805e005c6694087802e30ca040c01717f101be6da89b480d328bc75f8afc80cf088c5a640338e0a2eda017c033151e20dc0178a8500662a3c1ac882b14d500ce017881d150900be019802f14ea019c54783591e85019e7988033805e207c53a402f952e206c54b802f00ce29e454786fd0e0a1bdc5458a63150201a4549803310fa29f4524864d0c0e16fc4d0883714ce31dc1a588550762437a034c02f0dfa2a2c43a8a9680633cac0fb8dea805f019c53c85750da600c4017803310662a3c0348a9300de16d44d089a512c230bc64c86e70dd22a0435287bf151208cc54b887b14fa1d9c30391ac80df1934005887b14f901a64198a8f10e62a5a033c037152d019618084c680a70ffc1d383a90276013c60388610ecd014637986c917a5013e13f8277028a04ec26e8062808b261c268401d802e007427a8044805b005c00e802d1179005e00b8ac910362b4201fc5bb0b4211740048328807b1cec89c4039827e018a00bc017106d00d61ba80b8802f0d64552806900ce0194029804f00a220ac56388330de60d94550834b002e2a7468888c91579006e06b8d9d03ea465200bc017003600d4566401b80ca019c0288069009e014c00d8ac700722b14380881f156200fc01e8ac5109e2ae403786b3156901be04480870116181c3268a130d021dc43c289c1157a1cdc2978213155900fe40f8ab100ca019c0288069009e014c00d8ac7010e2aa401e8ab906820c3201ec87b15a100e643c8ad0806b21cc568401b903a005e4358ac8802b25f400a84af0f3e1b246d9803f0a0e49346f591a4802b064c80b40118022184c30888c28023215442883cd0f1e230a007c06322823232005c011002a1d0c0058bd1006a0f240078b79059a006c2378b99002e41c450d8821103a09c40558bbd03a21a745d982330d95003e00a801100360d745d9881d177a1a7440f8b8b00162f445e58785001e00d44108b3f069a0bdc1e485d317fe29bc51080b11e02139201ac011002a002c5e8800f0ba62c941c18821103a207c1db8b3f177a2e2c4428bb30d3a2f2c3c286f5006a03fc01c926703ea2d446ce80a715e230246844039a282018c22b8e8c806b003c0088015164a221400b874f103a2ef41db8bb317961bd40058bd10f0a1a7440f8b8b10422cfc52d8a9715a22de4166846f1732029c3068c4f11aa2744428821d06060c04222843d1446226c6cb89830c82119426884b0802b003c0088035110a005c00a8b25082e207409c4015806a003c4428017002a004439c803917a22084166881d04e208cc75a40399102003a01acbb316ca20745de86f9002a00d45bc800f110a220401c8bca802b2d940078011002a006c5e5803d11022f4440f881d107e2e2c3358bbd0dfe02345d980810f0a01bc592408d8d921b2c22e81ed03ee06440314081903a2ef45d9869d00362f2c5b286ff103e2e2c23980150cd6208459f800f0b9200444408bd10f0a023408282ff0b322d443459140807b20745b28015179600f435784cf103e2e2c3358081164a2ef404d89fe814f273450d86bb10a607441d891ec813700f434e84730d5e1dc400785c90022023417f8b5111021a2c7bf85a90f79023646a88fd139a240435d8cf503a236745784081807a2ef43b8806f8d3a11cc0078011046a296c54b888117a20c2c5ff83c913b628848d38c991b6a13947d986b905ee0bf421b8cf8807b2ecc00d8081002d006e442800e802b003c00d8bb3007a0054037403d8022003c312803d02ad01be4428016807b07b40fb86448037) (ReplayFast.packedGroup 6 0x78c0ce8175035a0ada08fc241006e2f345a68e7507260dcc48a400d9046066443a887d007200dc0388825001a0c7406981fd063a034c303858b1a320a72069c241179a2d3473a8aed04ae253a006c241006e01c401c887d10ea1dc40cc882506720cb47148107001a29545d18bcd175e2d345dc8e75170e095c12483b90d3a15d48cc8d491442286c47d811f134206a41838e1d1cfe03cc23b813911c900360fe8249144228944d189c7106620dc0068e6f16fd00361b29167001a1bdc0918b44801b0d2c5ce8ba9256e181c68f8a4d01a632f45ad80e50019048e37b8b59156e2e6c58c8123026a2db219cc13d04822f345d78bb91cea2e1c033869d064315d475c431d84822e8c5cd8b9d1bca2b8a14ecd1115cd09e612091f48493409c7048b428333092401c81988493090401c8baf053a092434e8278853b00dc03885751bb106761208b3b0af615f42b7881714aa0454590835f05e6024c0ce81db03c606bc0ba82b684932094413824110ea2f3401c877110fa00dc73a8eb900e22e8c7048a1b12be095c2f680a307262e1c51289c71442268c6da8baf072238a40a9874f1676044417b8aed1642034c124827990462ee2124c241170e2e8c59d811115da095c66e8b6104921bec5829001067109261b386b8845308dc33e41fd977634445d8413792c217b463b834718be0e5c4b1405b8e82011c2ea90b0809b09048c38249167500e643e88650482016c09b838f0fa21e5c8898767007220941148f5d0d9e1ccc39a804d03fa0ea418e90a507ae0c84284901504f2176a114c05b071e1f443cb91130ece00e411485071b6e117a09bc1370451016e3e887970ece0e3c01b829d0e661b2c02d8f5c853b1f443cb8767071e3ce414e86f3106608a6412824114aa1f443cb876709861abc01b874f0fe221d45e68393072a39d44d7892523a236ec5128b750452472a1cac24116c2130c01b8071170e095c2ba8823177233741588393848200dc0388b870aea095c5e68e750bd10e3e3cb929287170904448438984821a1c41a83da870f1da401c8766870b173c89c4383906e0dfe1b2912c86fb20dc005437987b214b2199c24111110bfe17f8fe284df0714301869d06c2258c47e8189209e03c419989db124a111410e8c1704de17a21b6c4730aea33821b4c03700e10ab63ab82ad0ea9092e34e90031005072e0e5824a86cf107c279866686c315d488285ae85574294155434f85f204bc47d894a8507064c1a6841b010a0f14017428192422d32005c00b179d019626684c900c909f60e88cec84f71f14548402788e2009c342403f8b4200fc22e86c7234909e67398df50f2e043c3b38039075108de04d90ce83e7090444541cd86ee00242d383be836f173c7bc419f904a0eaa0b8c0d72465059627e844682c7217c1d382771bd505262a587c70ff1043e852845d0d9e0c842d0404f86520c940fc8a6c807309f413b804f004a1364462803880e3043c038414798f60a02087c241172a043c1b78afa821f043c0a38b8f04822e541b88ae11aae2c8a0a3c241172a051c37b8b9104f609041ac8b94828f09044198b94826b173c09a9248821f09045ca8365162903f6077814881c30fdc067407d87021cec0704071848220dc5ca401d8e46328400e87970f3e0d9a00ec8230e460da407e845b1b0e1c8c89c85cf0b9a46dc36681d119421ea43da8171104620ac038801d021e0ea403e8bd0821f05a40b28ace80fb2f3c0b18360803b1c8c65087a9104646dc89c85cd105603f43da817102a6116c6c381b7046a173c2758a390ee2123c0e68237159e39140588635050609e403e8b0117a214846ee81f310a62144559814714820f0430d8b2116262b5c00e816301da043a038c72319421ea4411882b0f6a2aec07e81b708b6361c89c85cf0b9a13ac51c86cd0ee20fb41a78acf0c6a120c28c836d00e213b40cf823686db1014462837c869f18041a7885103e7288449f84b682e305c477e8ace81fb1c8c89c85cf0b9a46dc22d86cd19420db455d87b506f207cc0e5882301fa0df61be85a11dfa3f5a1becf4b01060eb207ec0fd16010de6415872319420db43da91390b9e173422d8eb101b2168477e92f486db208c3918369a27217348db888e86cf44e42e691b713550d8641b8e75164231445a6435d86ba173c120863a86bb090459d882324d90d4e2ce859901aa11742b4434f979a2cf44688aee868f204c1a0cc7712c2439a0aec45d02b9041647d810486730e0471b8e0d0b8603945268b86853319545ba422990a22154876829909fe08a2195c21707ea0cf218fc61f013505fe3fa8223082605fc20d431384822ee2186c2f71f550c2e30085e0860b171c8a08f2885a7034c62242d18992182c2f44231835a3522117c22f04620b441698e7285e302c46bc42ed94a2126c0ad89a085d73dac64184251dc90ba62b78a21143628946dd895f138e16242f68d35210e026406242e781320554099410f867e24ec08742e5888a182c69242dd8aae015c4c842db86aa27844f18901123222b450b8cf105790b5e113883685ab1dd44f58a2109a50b3605d80c300c90b265d98bed179504d6023838106ce04d2163c4850aba12fa160c00712d90afe3e08c19049a3b643fd8221153d04863a08120857b22d405e42538d2233720b9c17306f906ce40b8c4f1972)) (q (ReplayFast.packedGroup 6 0xa741b48825023e095c11880a700ca03a4158839284c30b2c162407d86be01f41aa40a18142002a062c26122f20e9a056c2f70147209c10440a1904a205c40a8373008a0adc08f8257015a056c06280dd00160da430180a31b76244c4d185870b5a16bc05084ff1eee209c104806706020cbc19b83d9032a09cc43a8493092a0b1441c81fc81470da43018817045226bc4e185ed0bd2421c09284cd01460fe641380668147028c14e83910266209c47b8017041103160ad8257023e0adc114829d211a03141fc87790eee0232062c257023e0adc84682fd05f6056c114829d01c603143bc83f983fa0fae43a800a818b0bf417d8257023e0adc14e80c506d2002a062c8170c0601942f489af1b76268c7bb8586815b095c08f82b704520a743ba87830f0208c402b80ad014e264446e80c505ee0eb410440c58c2e08c4083829d075a08241818017018a34743ac8c6308d611d44e091f2875b209c00542b185623e420e5c3ad10d2072a1b9c37300150fa6415820887cb0374104835f21e10f8e2e78c8c87a720b408f41a987b217ea017c1ad035200ba1b9c6af07a621d41b943db88ee10f408941bf837e2c0c38c8b5e87a708a40fe877300890f3669e8838879708a43ba81fc8787147c2ba847d12e2239c0798f250bd90f0606e83bf872a20da1dec5c700790d06306856f06810b3636486cf0e7628a2110cd431ba6276c34389cf12c227a44fe86bb0eaa30fc1a28ed90ff6133454f81c30441026635686ab18c6258468e8d25059a3e3c04c8194876f15bc801907086ab089c104835505890ace3fd84fb0ffd08ee326823a84430acc11042318c3a08c20d9c81503650ebe03085648733006c09a42eb8bc6190a0a8c5e302a101c62fb8070851718bc038423b8c060baa110c28b044106960d28fac8407205411d419fa126080a07ec0f101f9003e2e3800e807f16ec01f4037806e067a168c4f70a4d0b362b782d082931bfc0a4401f803e0b32090c37702410d5e1ab841883bb0e042fa41b98e0206e2011c02303b906560118194858f1c9c163434d869a43ca1bac3750731037e06f81fc87571e8c98343a98a1a08221d2cd3f00150e8e416835e874320ac1af439f97b620ca1cbc82706bd0e561af88271a7d0906206867e809f0904027429984820a621afc24106bd0536120814c84af090412b425984820962033c24100cd065e120819680a30904028438f84823d521c6c241080504661208118870f09041ed4373848228ca1b3c24107850d1e1208eea822b090408a4339848212b2196c24119890c761208da6860f09047e742f3848234e2115c24104550ba6120838c858b090458242b784822e8a14ec24114a908de120888e845309045e0420984822cea0fec241178d0666120888682b709045e6413784822d82091c2410bbd047e1208b86820309045ba40dd84822c82069c24115d901de120882e80df09043a5406d84821d12022c241175d00e61208bd280430904445800d84821d3c3f8803700e21f4401c887d10ea00344118825004212842a1806d00ee29545d18bcd175e2ee45c3825716ea011460f8231056e10cc0378d2480ef150c01b84a100e21fc4069807703f9034e5258d11149d01de08082c500ee2adc3268e6e80ef330c68c815b138219fc33e8837081a21545108a1b05d236ec4af88d7239617a44bf84fd083e3b2a022c2410a8600dc25080710fe229545d18bcd175e2ee45c3825716ea0adc1188c1f16c21d0403791cb087a01dc4e189c1134631dc4b08c551ff201141c940778482295433e8d350a8a2bb40ad8047134215e425d406f9326318c6dd8cb91382288462a867d1ff208da036c2410a8600dc25080710e9e067452a8ba3179a2ebc5dc8b8704ae01bc5ba8b05056e1a741188c1f0df6037414e808d014e26f4479897f11b60a04889809500da264c6318c4f1972270462b822880db09045ba825717460fac8e580c5087a34d47b2806c8043208c412800d10ea21f401c87d100420504037c2410ece138c2618019006e2f341c9811f1cea24941c383fd144a358a010c241104621d443e8039006e0664010807700de2f345d78b05164239d4179927280ef090411a8021006e01c401c887d10ea208c3f8807717462f345d781151cea215451388ad104e048a03bc021007221f4411819900df20dc68883651631008601b8071007221f443a8823104a066400687d10fe200840378077026a2bd203bc03700e21f4443e887500720034412882303321fc4010806f1a323444572406f84822e8c5e68b8704ae39d40378aed01a60eec0d791131676352403b8375220d01be1208ba3026a05c45b083b1115e2942010c241006e01c40cc857f033a2e8c5e68baf170e095c5828e75048215d434e8a55004202540509113134204dc5a640218aea0adc14e8231011a23cc0108477149226844d18c7712c2270c48a85ed119e04ca010c0a712d61bec2ba802101d20824259844700de26d485e8c5484630f3411842b78f1e466431589c109e219f2037c021014e08dc4b5867d088e01bc4e1429d9ff2229c55540a19cfe15d40508f2511fa24942f6419da2ce20ca0ccc24117722ea46618d1916362b9c0cc8d0d15fd06661208bb9026a1d4a09ccd1f1651048e120811510aa28844998b2117721a7452a8b3b06be0bdc04888fb03b6) (q (ReplayFast.packedGroup 6 0x9c1f581fd00d200fc0228209046e01c40048deb0c7e217414a82c5029a0b8c685882303a20a7c189869d01060bd2004c0d7056e07f47c3811f00320024095813706d216844118433062629447b98d928033492442f92bb00ba035c0b88d0b03fe006483f85a080e30fac11b8369056e0824069809d0c0201c204ec3eb00d208dc1b48209013a0a0441280d3023e15d412b8b4e813b0f644a8805325761e9c3d282ab03760364174817724ba07ac09f83f30b422094226812280d3002c43b800b10ea07f40018229007e01141048035056e01a43008deb07be027408380d703460b140a682e3015e123c2e78d0b0b3e074421986bf13ae273c48c88ad13f6090c6788bf304f6010c2a682bc815f07f416282e3029a0da409b8d131406271c8128dd8813b01a430082b700160da410480d300e30eec6ec4069801621d401f8003045212d403480d700e204ac1d7806280e346fc08f82b710ea07f409b808f00db208c1894069807e002c43a84b5056e07f41b4820901a606bc1f4811f04ae04442ba86991352155447881370b6602c41d7806308ae168201fc00b0b7621dc01f837901b231e48d2885f08ba096a025c37115c900d604e882d06960274068806915aa049c072804b105600d4247805f037a0c242bf8ad5046a0dc45728d1122e5012e31e804b02460ce40a3845d043e07ac1ba82551056202c036406981ca18f4093805f013a0d2c24480d7035217ec8df806903d61684283845101f202bc0b6811b048a0d244139271080205441ee807080d3039431e80d7025603440ae8069106506ae1b78b088257115c09541278b4603441b880d111062bac072805f00c2003c69b8adc81cb034404e834b001217ec192832301b2018c0fa8ad481a30eb404ec35100160d4404e804d06aa46cc1cc8137023e168c15b80d7034637ac2d08433066e06ac1b488751cfe037c08c89a51346365c4bc89c31b260344189409d809a0d5406b81a31bd6168411c800908a203941a5832703d602bc09383b12366168c19b8329073206ac10482b7023e04dc03382810662002c1b4887501be04641ce809d129908e65d5804c83470f7c14240d1826e15541b490250d06180420885a10ee2000c11c80d0813b15544bd89c7204a1a0c30081a30b42046c219809c86a301341aa8399035604e219bc25706b21652194c3d91fe104e61ac8139166506ae026826b06a9064e0d581928643194406740e187ea0382147c2b703fa08a4001831301a604dc3e08d1513f6280c4f489c7051e3062110cbb5053a0adc022822900060c4c3e082208637082c0b342ed8c1a118a137c47904dd0aee15b86071b1507a670281e90d4e03a20f4ce050dca1b8c10b81e8855305d47b180e883330c8408f416781e203bc0cb40b7853a02e40cb80b7011905560ad813703fa0adc12b84f882a7011c39d855b0baa38dc2998e1881071efc8a440318e021bf41624013803a116c39d803d040205542f980310b322b3c05882a317ba1b343b88c790f5e3d2c0e8808302a6059c0cc8229062607f406e80d3023e095c35287c1056e0a7411b83690aea004c1408c9706ba34a47b485b280270ecc009831b055a279c4974199906e059e39d845b17ba0e54100873b08b62f7406e836301a5055639d913902ce05542e3819882cf1cec5ef415582aa059c41b4155803a00f41e0820102aa0da4114831303fa034c08f86a50aea209c10482f701da3a6447d89a105aa39fa0b3c3c104020aa40698351104e059a154c3c1104e0daa100c73b0709059e39d835d227105560ad8bbb15de492c5e4403d8b7a00f20a1c3770401028635291fa8007000c050887d0015028600183cb02b6009e43b800a800708a43b88373008a002c1e983130d4a059c0fe87c10006009c09b88270412116c0fe831305461b3c02882c503a216aa02bc95f125d009e1e980a1001608a418986a506d2209424781ca800708a41e9831302ce07f4005836901420adc00181370202155437f86030ade1f0414e82991b4627044fd80268007123c005837301420da411483d306261a940b381fd0ef21ddc15485a5056e04043b8829913b61a942b788fb13d623f449288d51326180c3e0829d209e162412f86510c9e015c0018005099a10742f7875f0dd6055415d814280af10cc022829d0892259c4b6896f00ae11ec0618d43071a037212fc56f0bd23e3c266825e85530adc08086030ade0c4c14e811f04ae0d1c82781c5135e23540e58f8f1326123c2c4825f8892055415441cb84ae04dc1b6811e82cf08a41e983130d4a002c1b480a106e6011415b877102ce21d40ad860707d2047c12b857511aa23f450d8901124a245442a8a510bda0a041d88137024e072c12f41a1864a0ca40fc82e882cf002c0b3887502b5059e15b800b06d20404301856f04520f4c18986a501420dcc14e884f0f020fa408f8257209e071419b823105da059c0d043e9904a002a1e9c82300150f2622a86c8851704dc1458a5107a5031627780c51dc50286050800a874f0ec41e4885f02b50ac617b83e8814320941b480a101a60dcc02282b7023e0e9c080860305610e9e15b80d3023e0cdc1fc8379015a037219bc36902b6181c158c3bb014502861d680a102020dcc02282290ee2082403382f706020c0c06e837902b60f2c3c1878123a207cc09b815b056e) (ReplayFast.packedGroup 6 0x244c2c386b705dd03c61898035023e0b8c2b782470f8e0b6c08f860306260f6c34e856f053a0d1c0c4896311aa0d8482789c307ee24444e680ef088a421c0b540b186060c0405880e30f1222c40738043079903960938083058a0d54022801d06d20024080811f02320adc30182090ade0a74114838f01e20a04033866d05fe23f4469904f040e082c07789250536111407240f1803a0da40938229071e000c04182c506aa047c08c804502560adc00481010c0615bc10482571ad60a7408d81fd029a0cb421e80b112c6235447e8361138227ec4e6892501e2421c13d8107040a17a2058c2e306060c0409880e31166010c08281d103be375c07380b10b0104162a486ba8107049c022811f02320adc00e836900120404301856f0412095c6b580d3053a048c189869d020a00340fe803901060a0403383ef04de47c2041c381003a0da400483d9025a014c950923306461dc433d817305d607ac04180c8820b049c02283130d3a046415b801d06d2002408086030ade08246b580d3053a000c114812d0502019c12c83ef020a26fc1208188825b049c1898381008a00741b4800902020adc301856f07b2046c9198323007202c40e8858913a6312a095c127056e00741b480090202047c753855510ea07f2093c1d90039042630185870b1219345248a4d1dca04247bb84910785048e411801c823721d400e411990ee0072088c0f71065007600e800a812f185404b401d803a044441988370de60e5415281aa821b15bc631810c81532b5441b401d803a044441b8be5155e01f4936401d82220efc00e87a901520b5a088c00b17662f946889158820f1a7c3bf8106821b25842c482e71f1d041e0ef86ba81f32f941d440f3990628fa073d087011a18547ab40e5887a008c074818f0c1e08947c740d5a25e2c62065cb710d3e2db2063c35916521c3c59940a3899a065a00ec01d0146031c1be800b1056032c41580d515aa07343d7845900a220ca06ac73b04a1032e1b2839e818f028c00e837d06be01341658354802b0a0400a82cb0e460d9c1624069856601a2057c0cf0172026c0fb84451719028e6d0800a811f15b415888fa80f720ac16b407591be02e41fa80f280db08d4037406985ba1ffa02ec56f1d0d00765b2800b003a34dc0fe805d0de606fc41b80df06ca0a9458f405d906607f2013c82b1469007608c883300150026004802700f602bc43a805d08b600743cf82cd2571007600e831303fa000c1148013058a01d44fe8687237a028a02ec07b0012017401380af10ea01a43cf8823104a0c4c09b81fd06d20adc06e811f04ae15d466e8d8b13422694300893112f20e9c6c984330d9e0744413835f05721682034c07b026e0174057887503fa0da415b800901ba000c114806905020ecc06583130dfe1a943e08d1513f625244f480c5068a306412680c7099a1324132826304ce06b4304812d016e0582034c0af06d201ec1148003026e0174013887503fa0adc00480dd053a0e4406583130dfe023c3e0828f1a2a047c4fe89fb0b82268c4f48069049a37ac145828906be08241c482f7042a3f240368e9881a3360473240b38166039c08640c7853a000c11487c10559009e0138827015d0316097840a804f01ec0658009015e0f04013805d056e01141b4857f06be21d401c81fd1bb20c4c104828105f200d41f7869d07660a742ba90bb04b212344b182ff069e2554497821513b603f40778233062a326c06388d9044501c61f88f1e80db05d448f4027815e20940134035843a30c41954027815e00241cb805d00f6095c0578875023e0adc0228027091e00241e083690afe208c189803900da02b401a80a30aea26842d6847718aa39fc4e0893d0d3a0a74247857f03da0cac08880fd07da038406981db12d2173c13f81651012058a01ac57f00ba002405783c110ea009c247807b023e208c0368045062600e412b80a300120f0443a81fd139e0c3c02e82b7015a1a741b48575053a00d45248da91352268c3e487c7128a270c828802f019e1814304809a806b00241e0887503fa273c187869d056e0a741b4846908f2031406985cf04fe3b040388665058a37ac31f863d10ba07440238277006a09c425f84b9049e165c80a40c58aea35ac69480ed0c0a18244d4808d128a052a036c04506261a7401c83690aea07f415b829d000608a411087c108f211dc0368e9911a623ec77c89db13f6309c4f682b5135e0e1c1539109057d01b611481fd06261f046c280030d3a0a7417b82fb05fa0824071813107f6259c486806d13b627ec1c3827b043101b64e789e91c9a0314223402f8cfe19f40be8553005d009e057887500120f041b4805d0232009c14e8137008a0adc08f81fd04ae01b42ba855514a211cc34e8d8b04a626846d48605139e1f243e3830f005d009e0048395004e02ba065c823015f002404ecb251986002a041c4dd0ecd01ee00483be80bb21dc441800b00ba17cc004808280bb002c03d805d0c7202742e585f108fe0d4c2cc80cb01aa1b04362822b0c52073c150885e813b00241c14083874a0b2202ec87700b901c61f1827f22f501a62cc835308ba1b048bd405d8016002451a403f882610540d38192806b159c28287e70ed5009e43a8119107900260048035106d002601380088033051c03140098012209c1f582368013)))) (q (q (ReplayFast.packedGroup 6 0x1632010c3cf03c63ef200ac001002a0efc0ad80dd02020084001838f013a0da405682ec802b21f400a800a80470f4431080c3208100566618015003b0354419401590fa009c005400990562aba002c56f1c55000600e8875003a209c09381fd003a0da400481010ade0a7400a83c104120d7c17b80a10c0600d4000828107660fbc7d680051dee24f44ab89c11a2e3bbc038841302fa02f405c82e111c6039c3268f88800300d400e801507820da40048127020215bc10482f706be0284301809903fa0a741c880011f5a02ec002893d12ae26844e089fb024a05f4029805505c20a0c20983f501c223d44b28133104a01541b4860302fa1d3c33982090ade0a7408f82571dca3dac41183131b9611dc0eb84d10122015c2f54005803a0da40048127020215bc01180150782318c498858700fa0242000c035014200541af8127041207f4028893d12ae26844e089fb024e00741b480090202180c0be8125002a0f041e2874f0ade0bdc04c829d00461abc42780590002001401785a510520174189855301021a14203908880b3049c00e836900120404301817d024a008c00a83c10f3e0e9c1e283b10ade0bdc04c8673053a1abc0298f1b133a24e418b81d1016a33b44be84ef0aa61bcc175868502d2103c31987ff01060252029c127003a0da400481010c06008c3a78015078215bc17b80990d5e213c412802f8c0605f409286730ade0a7408f82571ad629348128ee501ce00bc03a85531c260b0c195833d01360a5c3fd820b13ca1c6a028c023003a00541e08127006a1e7c1d383c507221d3c1b48009020215bc10482f706be0284301809903fa19cc14e86af109e318c78d85870b1210cc188805300a20c4c02c8137087e10d404d80ab052e029c00f89230d5208540e3826d00d6088c68a89d903d10166011879f0d92005400e836900121cec1668059088614241fe908105d500d600e801507820da40048127020215bc10482f706be0284301809903fa0a74114803505020ecc1f78fad1dee02ec032893d12ae27047778071082605f405e80b905c2238c073864d01ea341a032c3b30c0615bc631894912c203141cd826304ce0994044864f038100d6093801d002a0f041b48009020208241af80a103fa008c1c8803480bb000417b809b0506238407080cf035e03d4108833a806b08a42b782f70c06026414e86af006a3eb406080bb010a1a9435586ad062603a409888f700ca24f44e0812502fa0b9c02e85a5012d019617b856f053a318c49880650b0e024455f843303a2319c16240978c0619cc14e811f04ae32ac05789af134227046dd823a810b0bdc2b78603045200d47d680bb00060a7446988fb1032025c4f68959138624e4092817d01220a4414681d707ea028c10940358ade0bdc3018099053a0f1404b86ab0d5a02cc2d2806511d624f44ab89c1024a05f401a80851e36264c4ce895f12720c5c05a855309921a142f78407013e0cfa05ac09b015603840678909067a082c0f340658ade318c4b08f1b0b1203a403288f7207902ce2b782f70c060264339829d023e095c05981250ce2036a059c60305ee15bc057893d1342270405a85531dc902be631810d1e3608fa04bc56f05ee180c04c829d11f623f440c904f059e26bc4e18c6f128a04940be8f1b0b12025c2d2805d11ea026c264903c812f180c2b785890ce60a7408f8257204a025c12f40a1824e007443b82b6810b04c402e40838f7e2fc202ec8e1019e03d418640538046005400e879f0fc203446764035835e02cc04280e9026202f4029854d0d05008e00e8875004500a600180290451008e00e800906d200541e08127008a046415b812303fa00e441383130202180c2b7829d04120d7c17b80350132008c4e0812502fa02e4041808d015e274c02e4083861e31840414023820215bc17b8099006a1a7414e89cf18c60a640d281f1061e3c6c2c383b303ee008c0b7891b042a09b40e3409981860f1c7d6408383c60f14048407d886609f200ac01d104a0052029c64f0641005600e8827024e047c00e8369001204042b7829d0412046415b82570c0635ac069808300a60a0403383ef013200340fe88230626126c0e28137059601f400a82c5031224f44a18a1f0d52318c4b089c7076a025c0c78f8e813300741b48127023e046404180530502019c15b80090202180c2b7820904ae35ac069822901320c4c35280a104c2072a04cc127045200741b4811f0232020c029828100ce1abc15b80090202180c2b7820904ae35ac069887503fa07741aa82c505c6039435586ad01e21c5c04c893d1382378468b817d063503c611486ad0d56000c30180f1013224f44e089fb1a2e40a40be816681e322ac81240e5a3e20bfc47e904f0cda107407789c71d7613f4103819480a7049c15b801d06d2002408086030ade082408f82571ad6034c1ec811b04e607f41aa82c505c603943cf8053022e208c33d81d106261d9c1078031098608f4885891081cb049c15b801d06d2002408086030ade082408f82571ad6034c1ec8273058a046c0fe80030452048c058c4290625020e093811f02320adc00e836900120404301856f0412095c6b5829d008a04ac0418355058a039400681fd029a048c189869d041e0f6c07880b100cd03c6189820f0c0615bc14e803501e21e2401789c31b76) (q (ReplayFast.packedGroup 6 0x1a943f880470412012c08f825700ae06641dd8a5109921334180830301a604dc098809f03220b1437d820c809720940204047904e0106002800a807b27b48234035800a0a72004c035000b0014004803d000a02a201ec047008220cc379803c808f20dc419800500961bdc0234041800a2aba00fc08300aa00ca002c8330de6007c002809305ad001600f8833000a03e2013c079004e01840298088804f013c8a080ac803f20ac4198005003e00e200ed0ed0039007e03980ab0082007a00ec07d1841005e23b8016800b0014413801d004e0b5a00ac1a1002902b6087801481570b2c00a404f809e0052052cbdd0029028e13580148143175c00a409f826a0052024c04900290276066801481330eac00a40978a16005204ac0ff0029024e591801481230a4c00a408f9f6e0052045cd990029022692e8014810b0bcc00a4083a14a0052040cfc7002901ee06c801480f3035c00a40658646005202ec3d5002901561eb801480a707ec00a405183f20052012c381002900760028823028200160028025004e20cc03d801c804f017400a4005802a0014012802705960b5a013c01508a6050a012c02505ae0094415819c804b0094419802700a100960298015004a048409e4051818e20da013c82b01ed001641b8027000a209c026402380f20052002c837004600540288005059620dc02a80df10661c4c1ac8b2880a300140408836807713145104005906e0014011c027104e089a002c055000a04e441b4005906e015400280651065001600a848f106e0154028802706d2003443e8319026a092401d8a21143628946dd89a312be271c09e86d310520cdc00280230bda020c46a80cb1706161c79280be8107009c1b48005106e014401d83370bda17e473f832f03062cc40848b2a80ab209c013c02700a901961ac83a880831bf48cf4027802a20dc1a5804100ca089c052883700ca01040298227009a04e4012c0150e524ab40128e29004d01964158041906e0d2c0328227008204f200dc01b002901461ac805081030d2c0204065906e06ac41b834b00ca011c41986f70082012a032c01500a620dc1a5812100820442023c37115cd00ee3068064804f00542b185d505960e040238bd9098214540134025802a158c39385d50702011c01d902d058e120c01280c90239009630c9193004901f604d90fc80eb496400a407199020052036c01501ae06da02ec1f90e6a0b4c6cc4041a38a005201ec2a5002900ce22e80610f42003c00a81030d9e07e4037402381e628ea00fc0331605007602e8b5b0e322bfa00cc01503ea07ac8a08018802b0054411809c802b007404e8369078201f41af83bf006a0a7408a81fd0626082417b803d002a040435785930c1a0edc0118a211446289c4db899f0d4e1aa449f89a31b2e22b405d80c10552038c09888ff1206238400f80410e021b5c045833d221a33cc1fb80e101ea07940d840418d5201b40f382030082294a036d12321d201063e380e0803f1e2c3c6801e807b0efc189801d03fa027402080390dfe00c409b83bd007a01c415b4041813a0f0403e83bf04120bdc189801d03fa0a7401a835f06d2020408f85750106011403a8a21144624cc49f89770d0e23ec6cb8093069a0cac82886a70d520744042813708e6074c0208149017a059c4838157221a079c36e90e8808304dc0e88045062607f401a87710f161e34367806d016e10cc48481b90a9622dc020849c810b414417b832b053a00d422d86cd0d9e1cec3b882c514a6055c3e380bc80eb0efc04e83c100fa00d400e81fd0626082417b83690102047c2ba8083008a045414e835f0a9e2ffc66c85c50ee21e2c053808d120e021409b847300ea1a9c35480e901de01b4048892f181232e40a586570b6901b60e881e700da1b2a03ac8fb1c72256403a4085877e02741b480350782007466c8607056e01f40fe831304120bdc08f857501060c2c02240838d3a4812040c825013901fe3e08775049a2c74702826880fb209c04e407583de05fc0ac809a80d738140354071823e0da401a82010546034c413877104124664334406b81fa1ba202dce0910a218345b5401d80d60d7c415806b06be209c005806b06fe01d40388b1b00a601ac1af8e7d003a016c8ef401d803a01d61b2806a80e30e8c035c37d104620dc01a811506fa00340018229078202b41b483130d4a01ac08f857505bd01ae412837c80cb181c5b5405b8e66158c2ea805b0076011c1bd853f00fe2d1c03181b502a5016e2b1805a80bb1c143818af6805f00340174059830a17a2000c00102a9015e000839280ab00041994053800207ca028c001167900d6000815a805f00041c5402780021eea010c0010f65005600a83bf008a0084005803903fa00040ad810106d21834189869d0f0a03744e88851144236d46dd8c89025200040ad836920de0402010c3a100020efc022815b002a07f43c2810101ba02741b4860d10a228844998021105620a4104811f01261ac4047402180020efc0ad804501ba00540fe8785020202741b4860d10a228840108a1b12be288c6cb893f126636ec6da856f0da60a747d98027121a0454254882b04120f9417b9029018602ec176821b031a1a846f09089011a03a407088f707c1009e0a280270c42030c011858d05fa10f40984027863e026c0cf84450176) (ReplayFast.packedGroup 6 0x313c65c8dfb0dc2021c374400b80060014004803b006a001c08080010d5e011c1048313091e00341e5822900161a9416280ab01a6013402083690ade1834176885106060c045108a23144e36ec4f688ad068a306426684c902620654070858d2246078401f400d800a00ec0048035091e001c080804704120c4c00682c500620d54107804106d22094306811f001e21445108a23127e1a1c6cb819b030209742918011017a055c17680170dcd0046002804704120fdc0bd400f8006001401a80090076011c1838041104a047c003803706d20e4416282e306aa0c4c018810104121dc43c6878b002219cc0098019011a003c00a822d1326243c4aa906f02163082007c0050076001c080804704120c4c3df87c70f921d9c26180b9001e0d5c45689b2803300ec0028009058a0b8c0238355000e0404876802b1f81004e0018005001200ec01a82c5062600c40238355060e0e440208825002219cc3c5878d023e001c01b8369020208240098015045a286c487801c802b00ec00280350626011c104820f05c60fd400a893f0d0e34c4374806b0a5500560028009006a00ec023820907ea001c080860d135e27f451087ff21da016a009c005007600d43b880470082209408f8007006e0c4c10482c5041e0d5401887bf0f8e1f243b384c30026005449f868703160d0c40a830101fa1b9a00ac005001200d401d804106d2011c1aa800702020c4c4d780eb001e088a009c005006a002401d83130f921f1c3c5878d008e0d5401882c5000e040410483f701c202e404d88b121da010c5108913184100460028035007600243c5878d023e001c08083690c1a011c1048313056e095c00a8231014e023445a88f3008630844888341021a05e433d400d80120014000800702021cec03880a50ee210cc020800d06d1001e0018005006a00ec0048001008e082418980070452002c1628013014604dc069804106d2012c008811e801700240018005007608a41e5804701620822003c0090006001401d8001008e0824189800700160b14183803106aa0b8c1078019026e01bc04b809900be01ec02a8089009e074415b823d140a344a00cc00300120014023800b060e00041178091041201b422d80d30142012408f807706d2005418282b6802b0f9c004400b800a000c0038001008e014405180d3001604dc00c8041104a047c00d8281003e0054032807b012e00cc7f78063049e09d4011401b806a00ec00280090626011c10481d320110066017804080171cec22d80a4800f001400480030002011c3b88007060e002c02b8027003e01bc174809707920272005c009000a0004023820906260adc02083691bb2181c1dd805301a601b409b4007800a00d401d80090f161e343b88001008e08241898051014601c404086cf01a6013409b86f3086601041b48825023e15d4076847303a633d47d18959134a1fdc3f9854b12f230bc1ab8fc1093e1ba410b802c8003000c01a8005001200ec02382090626011400580390f0a1a741b4806107220004080860d05da27444288303060210f42228a211446286c09d80070d0e365c4f682b512be248c4c38465032e003c26887c1054e01fa007c0090c1a15bc02c918e8003000c0028035007600240058369008a1e1402382090626019c11487c1048e0b14025811f0002006c069800f026e004618e81d305a9003e001803b000a002401a80450f0a011c104831300ce08a43e08247058a012c00085c7091e002c1b4811f0aea1a7401c80950032003c1448021139e31dc4b18a1100222422010c003000a00ec004803500c201740228785008e0824189806704521f0412382c50096000433980210d3a00e44ed89fb08ca00a47b082d91c460abc01e8a2280cf000c01d80050afe018418980450d3a00e402382090096047c03382c506aa0b8c107806900e60744042808300ba015431b800f00ea04dc1ad80d280e7002401d87850d76325411e406980060014004803b006a002c1b4811f0aea0c4c022869d0f0a00e40238209056e014c12b814f0c0e12c40ea819913a22a7c20f83030581019e00180050076002401a800b06d2012c08f85750626011434e87850072011c10482350002006c069804d01da019c09b847303a607247f68959144206cc19a9123002227344848a1080cf0014025800100c2002c2e38095001e09dc02e8f94800300ec0018009000a002c1b4811f0aea01143c2804704120adc0008257013e181c6b580d280c3000c0028009007600d40058369008a1e1401c804704120c4c140806710060ee41f78287049628845118a1b234e36d43438d97128e312c232839b038603ea02dc09b00d2057c28e85e880af0014001800908b6171c1e580a1012a003a029c00500120aec01dc003000a07f2006c60d00762142001c0411046010443e800500120104006800304520da418987f1056e181c02986af0096047c12b8575233226844e08a51026e015c036810100b618ac77281e5144213346dd82d11a49015e002825704f20ada029c009000a00d40208369056e181c189800d04521a9400187f1008a21445108a23144a36ec4f689c7068a014c080856f19f6011c104804b023e0b947728187131d014e0048035000a0104006800306d20c4c11482b70c0e214451189ed068a28944e38a1b12be288434389a3008a))) (q (ReplayFast.packedGroup 3 0x2401d80030626002c09b86ff000e040411480410f820da42b7860d10a222945108dbb0d0e12446a14001800a002400080510006001c080804106d215bc3068851144236ec006802501160bc4047400d801200ec01a800500820da40018007020218344288a21001604dc02382090626034c0e98dd88007000c01d8009000a0c4c00581370dfe001c0808001008e08243b8800d058a0d54020806f05c6083c1b486cb0d9218340e88433047a24446318f9c801b00ec0018009000a00d400083cb0ee20c4c00581370dfe001c0808047041201443678433249a01041b4860d0ece1efc412811f08e63e7408989930cae) (q (ReplayFast.packedGroup 1 0x6004800500760c4c0238209000e040400581370dfe000c006804100020da416283550c1a21445108a231b76244c6cb8c210336125c7ce400d800a) (ReplayFast.packedGroup 0 0x88230081)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469668 : (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) p2469668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h63 h122 h123 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2885 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3830,Z896,Z896⟩,(R Z1584 u96 96),Z2329⟩,⟨⟨(R u71 Z313 71),(R u128 Z3302 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3965,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,(R Z2459 u64 64)⟩,⟨⟨Z524,Z3479,Z524,Z524⟩,⟨(R u57 Z1231 57),Z4043,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1925 6),Z2654⟩,⟨⟨(R u7 Z695 7),Z3663,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1415,Z4126,Z1415,Z1415⟩,Z2124,Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 (R u121 Z3029 121) 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3876,Z928,Z928⟩,(R u1 Z1649 1),Z2348⟩,⟨⟨(R u1 Z382 1),Z3327,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z3983,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1824 u44 44),(R u57 Z2496 57)⟩,⟨⟨Z577,Z3522,Z577,Z577⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨Z735,Z3718,Z735,Z735⟩,⟨Z1456,Z4143,Z1456,Z1456⟩,(R (R Z2168 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨Z162,(R u128 (R u123 Z3084 123) 128),Z162,Z162⟩,⟨Z976,Z3920,Z976,Z976⟩,Z1705,Z2376⟩,⟨⟨Z437,Z3376,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4003,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1851,Z2579⟩,⟨⟨Z613,Z3577,Z613,Z613⟩,⟨(R Z1346 u59 59),Z4080,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2004 71),Z2692⟩,⟨⟨(R u1 Z795 1),Z3759,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1490,Z4159,Z1490,Z1490⟩,Z2253,Z2807⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 (R u123 Z3242 123) 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3944,Z1004,Z1004⟩,Z1742,Z2411⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,⟨(R u32 Z1178 32),Z4023,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1889,Z2613⟩,⟨⟨Z656,Z3625,Z656,Z656⟩,⟨(R u32 Z1386 32),Z4110,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2049,Z2729⟩,⟨⟨Z860,Z3791,Z860,Z860⟩,Z1526,Z2275,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z2902 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3835,Z902,Z902⟩,(R u32 Z1595 32),Z2333⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 (R Z3312 u96 96) 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3969,Z1057,Z1057⟩,Z1796,(R u128 Z2464 128)⟩,⟨⟨Z528,Z3495,Z528,Z528⟩,⟨Z1269,(R Z4047 u63 63),Z1269,Z1269⟩,(R u70 Z1940 70),Z2658⟩,⟨⟨(R u7 Z706 7),Z3677,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1423 u96 96),Z4130,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R (R Z2140 u44 44) u58 58),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 (R u121 Z3039 121) 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3881,Z937,Z937⟩,Z1661,Z2358⟩,⟨⟨(R u65 Z396 65),Z3335,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z3991,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1834,(R u57 Z2503 57)⟩,⟨⟨Z583,Z3546,Z583,Z583⟩,⟨(R (R Z1320 u89 89) u122 122),Z4065,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1974 7),Z2680⟩,⟨⟨(R u32 Z749 32),Z3724,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4147,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2185,Z2790⟩⟩,⟨⟨⟨Z188,(R u128 Z3095 128),Z188,Z188⟩,⟨Z985,Z3924,Z985,Z985⟩,Z1716,Z2381⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4009,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z622,Z3591,Z622,Z622⟩,⟨(R Z1369 u89 89),Z4085,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2016,Z2697⟩,⟨⟨(R u65 Z821 65),Z3763,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u32 Z1494 32),Z4163,(R u32 Z1494 32),(R u32 Z1494 32)⟩,Z2261,Z2813⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3247 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3948,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,Z2422⟩,⟨⟨Z478,Z3432,Z478,Z478⟩,⟨Z1193,Z4027,Z1193,Z1193⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1390,Z4114,Z1390,Z1390⟩,Z2062,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z872,Z3803,Z872,Z872⟩,(R Z1531 u96 96),(R Z2297 u61 61),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2908,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z3841,Z909,Z909⟩,(R u32 Z1604 32),Z2337⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 (R Z3316 u96 96) 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3974,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,(R u128 Z2473 128)⟩,⟨⟨(R Z552 u44 44),Z3509,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1286,Z4052,Z1286,Z1286⟩,(R u70 Z1947 70),Z2662⟩,⟨⟨(R u71 Z720 71),Z3696,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,Z2154,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z3908,Z949,Z949⟩,(R (R Z1687 u105 105) u113 113),Z2362⟩,⟨⟨Z421,Z3351,Z421,Z421⟩,⟨Z1110,Z3995,Z1110,Z1110⟩,Z1839,Z2545⟩,⟨⟨Z599,Z3564,Z599,Z599⟩,⟨Z1328,Z4069,Z1328,Z1328⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨Z761,Z3739,Z761,Z761⟩,⟨Z1481,Z4151,Z1481,Z1481⟩,(R (R Z2194 u44 44) u59 59),Z2797⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,Z3928,Z996,Z996⟩,Z1724,Z2386⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,⟨(R u71 Z1153 71),(R Z4013 u63 63),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3602,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1378,(R Z4089 u63 63),Z1378,Z1378⟩,Z2023,Z2706⟩,⟨⟨Z845,Z3778,Z845,Z845⟩,⟨Z1500,(R Z4167 u63 63),Z1500,Z1500⟩,Z2265,Z2834⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3257,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z3956,Z1034,Z1034⟩,Z1752,Z2434⟩,⟨⟨Z493,Z3439,Z493,Z493⟩,⟨(R Z1213 u96 96),(R Z4031 u63 63),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1909 6),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1394 32),Z4118,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2072 57),Z2753⟩,⟨⟨Z878,Z3809,Z878,Z878⟩,(R u32 Z1536 32),Z2304,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z3868,Z919,Z919⟩,(R (R u32 Z1612 32) u64 64),Z2342⟩,⟨⟨(R u1 Z373 1),Z3320,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),(R Z3978 u63 63),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1820 u44 44),(R u128 Z2481 128)⟩,⟨⟨Z569,Z3515,Z569,Z569⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1952,Z2667⟩,⟨⟨(R u71 Z727 71),Z3712,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1449,(R Z4139 u63 63),Z1449,Z1449⟩,(R (R Z2164 u105 105) u122 122),Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,Z3916,Z964,Z964⟩,Z1698,Z2367⟩,⟨⟨Z428,Z3359,Z428,Z428⟩,⟨(R u7 Z1120 7),Z3999,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,(R Z2562 u58 58)⟩,⟨⟨Z607,Z3570,Z607,Z607⟩,⟨Z1339,Z4073,Z1339,Z1339⟩,(R u71 Z1999 71),Z2688⟩,⟨⟨(R Z789 u96 96),Z3752,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R u32 Z1485 32),Z4155,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R Z2218 u105 105),Z2803⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3198 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1731,Z2395⟩,⟨⟨Z466,Z3413,Z466,Z466⟩,⟨Z1163,Z4017,Z1163,Z1163⟩,Z1881,Z2604⟩,⟨⟨(R u6 Z648 6),Z3616,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1382 32),Z4106,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2034,Z2723⟩,⟨⟨Z852,Z3784,Z852,Z852⟩,Z1514,Z2269,Z2838⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u128 Z3295 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z3961,Z1041,Z1041⟩,Z1763,Z2444⟩,⟨⟨Z503,Z3446,Z503,Z503⟩,⟨(R u57 Z1223 57),Z4038,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1920 6),Z2650⟩,⟨⟨Z686,Z3656,Z686,Z686⟩,⟨Z1405,(R Z4122 u63 63),Z1405,Z1405⟩,(R u57 Z2080 57),Z2757⟩,⟨⟨Z886,Z3826,Z886,Z886⟩,Z1571,(R Z2324 u105 105),(R Z2880 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z2890 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3831,Z897,Z897⟩,(R Z1585 u96 96),Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3304 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z3966,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z525,Z3488,Z525,Z525⟩,⟨(R u57 Z1232 57),Z4044,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1926,Z2655⟩,⟨⟨(R u7 Z697 7),Z3665,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z4127,Z1416,Z1416⟩,Z2126,Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 (R u121 Z3036 121) 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3877,Z929,Z929⟩,(R u1 Z1650 1),Z2351⟩,⟨⟨(R u1 Z385 1),Z3328,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z3984,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1825 u44 44),(R u57 Z2497 57)⟩,⟨⟨Z578,Z3524,Z578,Z578⟩,⟨(R (R Z1317 u89 89) u122 122),Z4061,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2676⟩,⟨⟨Z739,Z3719,Z739,Z739⟩,⟨Z1462,Z4144,Z1462,Z1462⟩,(R Z2169 u122 122),Z2786⟩⟩,⟨⟨⟨Z163,(R u128 (R u123 Z3085 123) 128),Z163,Z163⟩,⟨Z977,Z3921,Z977,Z977⟩,Z1707,Z2377⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4004,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2580⟩,⟨⟨Z616,Z3578,Z616,Z616⟩,⟨(R Z1347 u59 59),Z4082,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2005,Z2693⟩,⟨⟨(R u1 Z798 1),Z3760,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1491,Z4160,Z1491,Z1491⟩,Z2258,Z2809⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 (R u123 Z3243 123) 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3945,Z1013,Z1013⟩,Z1743,Z2412⟩,⟨⟨Z473,Z3425,Z473,Z473⟩,⟨(R u32 Z1181 32),Z4024,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1890,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3627,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1387 32),Z4111,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2054,Z2736⟩,⟨⟨Z863,Z3792,Z863,Z863⟩,(R Z1528 u96 96),Z2276,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z2903 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3837,Z903,Z903⟩,(R u32 Z1598 32),Z2334⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 (R Z3313 u96 96) 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z3971,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1797,(R u128 Z2467 128)⟩,⟨⟨Z538,Z3496,Z538,Z538⟩,⟨Z1274,Z4048,Z1274,Z1274⟩,(R u70 Z1941 70),Z2659⟩,⟨⟨Z709,Z3689,Z709,Z709⟩,⟨(R Z1424 u96 96),(R Z4131 u63 63),(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R (R Z2141 u44 44) u58 58),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 (R u121 Z3040 121) 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,Z3902,Z939,Z939⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨(R u65 Z399 65),Z3337,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z3992,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1836,(R u57 Z2505 57)⟩,⟨⟨Z586,Z3547,Z586,Z586⟩,⟨(R Z1321 u122 122),Z4066,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2681⟩,⟨⟨(R u32 Z751 32),Z3733,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R Z1478 u125 125),Z4148,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2188,Z2791⟩⟩,⟨⟨⟨Z189,(R u128 Z3096 128),Z189,Z189⟩,⟨Z990,Z3925,Z990,Z990⟩,Z1718,Z2382⟩,⟨⟨Z451,Z3385,Z451,Z451⟩,⟨(R u71 Z1148 71),Z4010,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z625,Z3593,Z625,Z625⟩,⟨Z1375,Z4086,Z1375,Z1375⟩,Z2017,Z2698⟩,⟨⟨(R u65 Z824 65),Z3764,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u32 Z1496 32),(R Z4164 u63 63),(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2262,Z2818⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u123 Z3254 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3949,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,Z2424⟩,⟨⟨Z481,Z3433,Z481,Z481⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3635,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1391,Z4115,Z1391,Z1391⟩,Z2063,(R Z2750 u125 125)⟩,⟨⟨Z873,Z3805,Z873,Z873⟩,(R Z1533 u96 96),Z2298,Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3854,Z911,Z911⟩,(R (R u32 Z1609 32) u64 64),Z2339⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3317,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),Z3975,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1802,(R u128 Z2475 128)⟩,⟨⟨(R Z553 u44 44),Z3510,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1291 u58 58),Z4053,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1949 70),Z2664⟩,⟨⟨(R u71 Z721 71),Z3707,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1431,Z4136,Z1431,Z1431⟩,Z2156,Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3909,Z950,Z950⟩,Z1693,Z2363⟩,⟨⟨Z424,Z3352,Z424,Z424⟩,⟨(R u7 Z1113 7),Z3996,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1840,Z2547⟩,⟨⟨(R Z601 u5 5),Z3566,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1330,Z4070,Z1330,Z1330⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨Z772,Z3741,Z772,Z772⟩,⟨(R u32 Z1482 32),(R Z4152 u63 63),(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R Z2195 u44 44) u59 59),Z2800⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z997,Z3932,Z997,Z997⟩,Z1725,Z2387⟩,⟨⟨Z459,Z3405,Z459,Z459⟩,⟨(R u71 Z1155 71),(R Z4014 u63 63),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),Z2594⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨Z1379,Z4103,Z1379,Z1379⟩,Z2025,Z2707⟩,⟨⟨Z847,Z3780,Z847,Z847⟩,Z1506,Z2266,Z2835⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u128 Z3291 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z3958,Z1035,Z1035⟩,Z1754,Z2435⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨(R Z1214 u96 96),Z4032,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨(R u70 Z677 70),Z3652,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1395,Z4119,Z1395,Z1395⟩,(R u57 Z2074 57),Z2754⟩,⟨⟨Z880,Z3816,Z880,Z880⟩,(R u32 Z1537 32),Z2311,Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 (R u121 Z3026 121) 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z3873,Z921,Z921⟩,(R (R u32 Z1613 32) u64 64),Z2343⟩,⟨⟨(R u1 Z376 1),Z3321,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1079,Z3980,Z1079,Z1079⟩,(R Z1821 u44 44),Z2483⟩,⟨⟨Z574,Z3517,Z574,Z574⟩,⟨(R Z1295 u58 58),Z4057,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1958,Z2671⟩,⟨⟨(R u71 Z729 71),Z3713,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1450 u61 61),Z4140,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2165 u105 105),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,Z3917,Z970,Z970⟩,Z1699,Z2368⟩,⟨⟨Z431,Z3372,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4000,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,(R Z2563 u58 58)⟩,⟨⟨Z609,Z3572,Z609,Z609⟩,⟨Z1343,Z4074,Z1343,Z1343⟩,(R u71 Z2000 71),Z2689⟩,⟨⟨(R Z790 u96 96),Z3756,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨Z1486,Z4156,Z1486,Z1486⟩,Z2250,Z2804⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3199 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,(R Z3937 u63 63),Z1001,Z1001⟩,Z1733,(R Z2406 u63 63)⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨(R u32 Z1168 32),Z4018,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1883,Z2606⟩,⟨⟨(R u6 Z650 6),Z3618,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1383,Z4107,Z1383,Z1383⟩,Z2042,(R Z2724 u61 61)⟩,⟨⟨Z854,Z3786,Z854,Z854⟩,Z1516,Z2270,Z2839⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u128 Z3296 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z3962,Z1043,Z1043⟩,Z1768,Z2450⟩,⟨⟨Z507,Z3452,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4039,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1921 6),Z2651⟩,⟨⟨(R u7 Z688 7),Z3658,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1409,Z4123,Z1409,Z1409⟩,(R u57 Z2081 57),Z2758⟩,⟨⟨Z889,Z3827,Z889,Z889⟩,Z1573,(R (R Z2325 u105 105) u125 125),(R Z2881 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z2896 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3832,Z898,Z898⟩,Z1586,Z2331⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z3307 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z3967,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1778,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z526,Z3489,Z526,Z526⟩,⟨(R u57 Z1234 57),Z4045,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),Z2656⟩,⟨⟨(R u7 Z701 7),Z3666,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1417,Z4128,Z1417,Z1417⟩,Z2135,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 (R u121 Z3037 121) 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,Z3878,Z933,Z933⟩,(R u1 Z1656 1),Z2356⟩,⟨⟨(R u1 Z386 1),Z3331,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z3985,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,(R u57 Z2499 57)⟩,⟨⟨Z579,Z3531,Z579,Z579⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4062 u63 63),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2677⟩,⟨⟨(R u32 Z742 32),Z3721,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨Z1468,Z4145,Z1468,Z1468⟩,Z2170,Z2787⟩⟩,⟨⟨⟨Z164,(R u123 Z3087 123),Z164,Z164⟩,⟨Z980,Z3922,Z980,Z980⟩,Z1710,Z2378⟩,⟨⟨Z442,Z3380,Z442,Z442⟩,⟨(R u71 Z1139 71),Z4007,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1854,Z2583⟩,⟨⟨Z618,Z3579,Z618,Z618⟩,⟨(R u123 Z1355 123),Z4083,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z2011,Z2694⟩,⟨⟨(R u1 Z804 1),Z3761,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u32 Z1492 32),(R Z4161 u63 63),(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2259,Z2810⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 (R u123 Z3244 123) 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3946,Z1019,Z1019⟩,Z1744,Z2414⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨Z1186,Z4025,Z1186,Z1186⟩,Z1892,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3629,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1388 32),(R Z4112 u63 63),(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2059,Z2742⟩,⟨⟨Z866,Z3794,Z866,Z866⟩,(R Z1529 u96 96),Z2278,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2904,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3839,Z905,Z905⟩,(R u32 Z1599 32),Z2335⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 (R Z3314 u96 96) 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3972,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1798,(R u128 Z2469 128)⟩,⟨⟨(R Z550 u44 44),Z3500,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1275,Z4049,Z1275,Z1275⟩,(R u70 Z1944 70),Z2660⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1426 u96 96),Z4132,(R Z1426 u96 96),(R Z1426 u96 96)⟩,(R Z2142 u58 58),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 (R u121 Z3041 121) 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3904,Z947,Z947⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3993,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1837,(R u57 Z2506 57)⟩,⟨⟨Z590,Z3550,Z590,Z590⟩,⟨Z1322,Z4067,Z1322,Z1322⟩,(R u7 Z1978 7),Z2682⟩,⟨⟨(R u32 Z755 32),Z3735,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4149,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2191 u44 44) u59 59),Z2792⟩⟩,⟨⟨⟨Z190,(R u128 Z3097 128),Z190,Z190⟩,⟨Z993,Z3926,Z993,Z993⟩,Z1721,Z2383⟩,⟨⟨Z453,Z3386,Z453,Z453⟩,⟨(R u71 Z1150 71),Z4011,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3595,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1376 32),Z4087,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2019,Z2699⟩,⟨⟨(R u65 Z830 65),Z3775,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u32 Z1497 32),Z4165,(R u32 Z1497 32),(R u32 Z1497 32)⟩,Z2263,Z2819⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u123 Z3255 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),Z3950,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1749,Z2430⟩,⟨⟨Z484,Z3434,Z484,Z484⟩,⟨Z1202,Z4029,Z1202,Z1202⟩,(R Z1902 u69 69),(R u123 Z2625 123)⟩,⟨⟨(R u70 Z673 70),Z3641,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1392 32),Z4116,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2067 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z875,Z3806,Z875,Z875⟩,Z1534,(R Z2299 u61 61),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3861,Z913,Z913⟩,(R (R u32 Z1610 32) u64 64),Z2340⟩,⟨⟨Z368,Z3318,Z368,Z368⟩,⟨(R u6 Z1074 6),Z3976,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,(R u128 Z2477 128)⟩,⟨⟨Z556,Z3512,Z556,Z556⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1950 70),Z2665⟩,⟨⟨(R u71 Z723 71),Z3708,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1433,Z4137,Z1433,Z1433⟩,Z2158,Z2778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3910,Z951,Z951⟩,Z1695,Z2365⟩,⟨⟨Z425,Z3353,Z425,Z425⟩,⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1841,Z2553⟩,⟨⟨(R Z602 u5 5),Z3568,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1333,Z4071,Z1333,Z1333⟩,(R u71 Z1994 71),Z2686⟩,⟨⟨Z778,Z3746,Z778,Z778⟩,⟨(R u32 Z1483 32),Z4153,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R Z2196 u59 59),Z2801⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3933,Z998,Z998⟩,Z1727,Z2389⟩,⟨⟨Z460,Z3410,Z460,Z460⟩,⟨(R u71 Z1156 71),Z4015,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,Z2597⟩,⟨⟨(R u6 Z638 6),Z3614,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1380 32),Z4104,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2028,(R Z2721 u61 61)⟩,⟨⟨Z849,Z3782,Z849,Z849⟩,Z1512,Z2267,Z2836⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u128 Z3292 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z3959,Z1037,Z1037⟩,Z1757,Z2437⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨(R Z1215 u96 96),Z4033,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1915 6),Z2648⟩,⟨⟨(R u70 Z679 70),Z3653,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1403,Z4120,Z1403,Z1403⟩,(R u57 Z2076 57),Z2755⟩,⟨⟨Z882,Z3817,Z882,Z882⟩,(R u32 Z1539 32),Z2317,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 (R u121 Z3027 121) 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3874,Z925,Z925⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨(R u1 Z377 1),Z3323,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),Z3981,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1822,(R u57 Z2490 57)⟩,⟨⟨Z575,Z3519,Z575,Z575⟩,⟨Z1306,Z4058,Z1306,Z1306⟩,(R u7 Z1962 7),Z2673⟩,⟨⟨(R u71 Z730 71),Z3715,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1451 u61 61),Z4141,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2783⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z141,Z141⟩,⟨Z973,Z3918,Z973,Z973⟩,Z1701,Z2372⟩,⟨⟨Z433,Z3373,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4001,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1849,(R Z2565 u58 58)⟩,⟨⟨Z610,Z3574,Z610,Z610⟩,⟨(R Z1344 u59 59),Z4075,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2002 71),Z2690⟩,⟨⟨(R Z791 u96 96),Z3757,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨Z1487,(R Z4157 u63 63),Z1487,Z1487⟩,Z2251,Z2805⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3200 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,(R Z3938 u63 63),Z1002,Z1002⟩,Z1736,Z2409⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨(R u32 Z1172 32),Z4020,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1884,Z2607⟩,⟨⟨(R u6 Z651 6),Z3619,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1384,Z4108,Z1384,Z1384⟩,Z2043,(R Z2725 u61 61)⟩,⟨⟨Z856,Z3787,Z856,Z856⟩,Z1517,Z2272,Z2840⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u128 Z3298 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3963,Z1045,Z1045⟩,Z1769,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z510,Z3462,Z510,Z510⟩,⟨(R u57 Z1226 57),Z4041,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1923 6),Z2652⟩,⟨⟨(R u7 Z691 7),Z3660,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1410,Z4124,Z1410,Z1410⟩,(R u57 Z2083 57),Z2759⟩,⟨⟨Z892,Z3828,Z892,Z892⟩,Z1575,(R (R Z2327 u105 105) u125 125),(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z2899 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3833,Z900,Z900⟩,(R u32 Z1590 32),Z2332⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3311 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z3968,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,Z2462⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4046,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),Z2657⟩,⟨⟨(R u7 Z704 7),Z3670,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1421,Z4129,Z1421,Z1421⟩,(R (R Z2138 u44 44) u58 58),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 (R u121 Z3038 121) 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z3879,Z935,Z935⟩,(R u1 Z1659 1),Z2357⟩,⟨⟨Z391,Z3333,Z391,Z391⟩,⟨(R u70 Z1097 70),Z3986,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1829,(R u57 Z2502 57)⟩,⟨⟨Z580,Z3545,Z580,Z580⟩,⟨(R (R Z1319 u89 89) u122 122),Z4063,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2679⟩,⟨⟨(R u32 Z745 32),Z3722,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4146 u63 63),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2183,Z2788⟩⟩,⟨⟨⟨Z187,(R u123 Z3088 123),Z187,Z187⟩,⟨Z981,Z3923,Z981,Z981⟩,Z1715,Z2379⟩,⟨⟨Z443,Z3382,Z443,Z443⟩,⟨(R u71 Z1142 71),Z4008,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1858,Z2586⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,⟨(R u123 Z1357 123),Z4084,(R u123 Z1357 123),(R u123 Z1357 123)⟩,Z2013,Z2695⟩,⟨⟨Z814,Z3762,Z814,Z814⟩,⟨(R u32 Z1493 32),Z4162,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2260,Z2812⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3246 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3947,Z1022,Z1022⟩,Z1745,Z2420⟩,⟨⟨Z477,Z3430,Z477,Z477⟩,⟨Z1190,Z4026,Z1190,Z1190⟩,Z1895,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1389,Z4113,Z1389,Z1389⟩,Z2061,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z868,Z3801,Z868,Z868⟩,(R Z1530 u96 96),Z2281,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z2905 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3840,Z907,Z907⟩,(R u32 Z1601 32),Z2336⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 (R Z3315 u96 96) 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3973,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1799,(R u128 Z2471 128)⟩,⟨⟨(R Z551 u44 44),Z3508,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1283,Z4051,Z1283,Z1283⟩,(R u70 Z1946 70),Z2661⟩,⟨⟨(R u71 Z717 71),Z3691,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1427 u96 96),Z4133,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R (R Z2143 u44 44) u58 58),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 Z3050 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,Z3906,Z948,Z948⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3341,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1105,Z3994,Z1105,Z1105⟩,Z1838,Z2541⟩,⟨⟨Z596,Z3563,Z596,Z596⟩,⟨Z1325,Z4068,Z1325,Z1325⟩,(R u71 Z1988 71),Z2683⟩,⟨⟨(R u32 Z758 32),Z3737,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4150,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2193 u44 44) u59 59),Z2796⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3158,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,Z3927,Z995,Z995⟩,Z1722,Z2384⟩,⟨⟨Z454,Z3388,Z454,Z454⟩,⟨(R u71 Z1152 71),Z4012,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3596,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1377,Z4088,Z1377,Z1377⟩,Z2022,Z2700⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3776,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1499,(R Z4166 u63 63),Z1499,Z1499⟩,Z2264,Z2833⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 Z3256 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z3952,Z1032,Z1032⟩,Z1751,Z2433⟩,⟨⟨Z490,Z3437,Z490,Z490⟩,⟨(R Z1210 u96 96),Z4030,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1905,(R u123 Z2629 123)⟩,⟨⟨(R u70 Z674 70),Z3642,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1393 32),Z4117,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2070 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z876,Z3808,Z876,Z876⟩,(R u32 Z1535 32),(R Z2301 u61 61),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3866,Z916,Z916⟩,(R (R u32 Z1611 32) u64 64),Z2341⟩,⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),(R Z3977 u63 63),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1812,(R u128 Z2480 128)⟩,⟨⟨Z564,Z3514,Z564,Z564⟩,⟨(R Z1293 u58 58),Z4055,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1951 70),Z2666⟩,⟨⟨(R u71 Z726 71),Z3710,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1434,Z4138,Z1434,Z1434⟩,Z2161,Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z963,Z3912,Z963,Z963⟩,Z1696,Z2366⟩,⟨⟨Z427,Z3357,Z427,Z427⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1846,Z2560⟩,⟨⟨(R Z604 u5 5),Z3569,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1336,Z4072,Z1336,Z1336⟩,(R u71 Z1997 71),Z2687⟩,⟨⟨(R Z786 u96 96),Z3750,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R u32 Z1484 32),Z4154,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R u123 Z2202 123),Z2802⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z3934,Z999,Z999⟩,Z1730,Z2393⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨Z1158,Z4016,Z1158,Z1158⟩,Z1880,Z2598⟩,⟨⟨(R u6 Z644 6),Z3615,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1381 32),Z4105,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2033,(R Z2722 u61 61)⟩,⟨⟨Z850,Z3783,Z850,Z850⟩,Z1513,Z2268,Z2837⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u128 Z3293 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z3960,Z1039,Z1039⟩,Z1760,Z2439⟩,⟨⟨Z501,Z3445,Z501,Z501⟩,⟨(R u57 Z1220 57),Z4036,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1918 6),Z2649⟩,⟨⟨Z682,Z3654,Z682,Z682⟩,⟨Z1404,Z4121,Z1404,Z1404⟩,(R u57 Z2078 57),Z2756⟩,⟨⟨Z884,Z3823,Z884,Z884⟩,(R u32 Z1540 32),(R (R Z2323 u105 105) u125 125),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 (R u121 Z3028 121) 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3875,Z926,Z926⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨(R u1 Z379 1),Z3325,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z3982,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1823 u44 44),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3521,Z576,Z576⟩,⟨Z1307,Z4059,Z1307,Z1307⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨(R u71 Z732 71),Z3716,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1453 u61 61),Z4142,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2784⟩⟩,⟨⟨⟨Z161,(R u128 (R u123 Z3083 123) 128),Z161,Z161⟩,⟨Z975,Z3919,Z975,Z975⟩,Z1704,Z2374⟩,⟨⟨Z434,Z3375,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4002,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1850,(R Z2567 u58 58)⟩,⟨⟨Z612,Z3575,Z612,Z612⟩,⟨(R Z1345 u59 59),(R Z4076 u63 63),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2003 71),Z2691⟩,⟨⟨Z792,Z3758,Z792,Z792⟩,⟨Z1488,Z4158,Z1488,Z1488⟩,Z2252,Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3209 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3942,Z1003,Z1003⟩,Z1741,Z2410⟩,⟨⟨Z471,Z3422,Z471,Z471⟩,⟨(R u32 Z1174 32),Z4022,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1886,Z2610⟩,⟨⟨(R u6 Z653 6),Z3620,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1385,Z4109,Z1385,Z1385⟩,Z2048,(R Z2726 u61 61)⟩,⟨⟨Z858,Z3789,Z858,Z858⟩,Z1525,Z2274,Z2841⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 Z3301 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3964,Z1048,Z1048⟩,Z1773,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z522,Z3471,Z522,Z522⟩,⟨(R u57 Z1229 57),Z4042,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1924 6),Z2653⟩,⟨⟨(R u7 Z694 7),Z3661,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1411,Z4125,Z1411,Z1411⟩,Z2117,Z2760⟩,⟨⟨Z894,Z3829,Z894,Z894⟩,Z1576,(R (R Z2328 u105 105) u125 125),(R Z2884 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469668 ok2469668)
