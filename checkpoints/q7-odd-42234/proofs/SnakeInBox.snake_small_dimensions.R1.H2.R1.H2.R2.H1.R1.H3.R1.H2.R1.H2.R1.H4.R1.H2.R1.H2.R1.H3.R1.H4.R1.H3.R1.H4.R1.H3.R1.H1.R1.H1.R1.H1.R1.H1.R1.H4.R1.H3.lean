import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (lf 4228243499) (lf 113263121064130) (lf 130307497435301)) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835947558) (lf 14966972619) (lf 9298240007368016167116)) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 8120885321) (lf 1794235)) (node (node (lf 100066833784994) (lf 1785946) (lf 100066833784994) (lf 100066833784994)) (lf 11806208975238779568176) (lf 69825364451415) (lf 3260685))) (node (node (node (lf 1679517) (lf 3457359) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 50032947060803) (lf 1117024664621449416)) (node (node (lf 50031738740763) (lf 3473789) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 15101075617) (lf 131953878499386) (lf 15101075617) (lf 15101075617)) (lf 106115557138589) (lf 12765561280206010400794) (lf 210015244632158)) (node (node (lf 128104447385737) (lf 136354743648356) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728441) (lf 140202699612375) (lf 3227927))) (node (node (node (lf 5570224147) (lf 3490139) (lf 5570224147) (lf 5570224147)) (lf 132504104607919) (lf 5167996997) (lf 13355929156955920744490)) (node (node (lf 4093911069) (lf 117659019165736) (lf 4093911069) (lf 4093911069)) (lf 12416639145) (lf 6107586627) (lf 132507057660081)) (node (node (lf 55528894275619) (lf 116561655005256) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 68725987057749) (lf 141304224751809)) (node (node (lf 129204227498147) (lf 139654620758136) (lf 129204227498147) (lf 129204227498147)) (lf 6644392003) (lf 53332555735073) (lf 3326247))) (node (node (node (lf 117110136283283) (lf 3359083) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 15906611405) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 119858847760436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 120960574849172) (lf 141303956185273)) (node (node (lf 125906229502117) (lf 128657088397396) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117047) (lf 123709890928797) (lf 3219847)) (node (lf 90673421238059478307651620) (lf 125907840311491) (lf 7181475939) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 1646665) (lf 129757741613220)) (node (node (lf 12416376981) (lf 3408249) (lf 12416376981) (lf 12416376981)) (lf 11437260579116744491030) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 8191210140627843104918) (lf 136351656640566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 8120967241) (lf 208915598770268)) (node (node (lf 26940786663461) (lf 138553095848026) (lf 26940786663461) (lf 26940786663461)) (lf 11806208974138999439392) (lf 69825364418591) (lf 3211535))) (node (node (node (lf 647199) (lf 3227987) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 58829979639883) (lf 1117024664621220008)) (node (node (lf 87421711769747) (lf 3383707) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542185) (lf 132506252353737) (lf 1144045712696787118)) (node (node (lf 6644080675) (lf 109964048269376) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 14967070875) (lf 17249067231)) (node (node (lf 8560118009301034123400) (lf 1966192) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 9371954918371161194702) (lf 3244315))) (node (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 6241787981) (lf 68727060930667)) (node (node (lf 6241624093) (lf 1376296) (lf 6241624093) (lf 6241624093)) (lf 12953526453) (lf 5704933397) (lf 9445818464107210014928)) (node (node (lf 55528894341157) (lf 125357748158536) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956063) (lf 68725718556749) (lf 141303956250849)) (node (lf 1053944579064422562) (lf 1613893) (lf 123710025212065) (lf 3195179))) (node (node (node (lf 117110136348821) (lf 3342701) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 6376005711) (lf 139104396091627)) (node (node (lf 2080595991) (lf 128654940913716) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 16712007864)) (node (node (lf 1026919682631049378) (lf 139652204838996) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 105015911309471) (lf 139103053717661) (lf 3326211)) (node (lf 11879686309) (lf 125908377215173) (lf 7181459491) (lf 3424567)))) (node (node (node (node (lf 17717329929) (lf 3195205) (lf 17717329929) (lf 17717329929)) (lf 16040468655) (lf 128106595147913) (lf 132506789388457)) (node (node (lf 12416458901) (lf 3506553) (lf 12416458901) (lf 12416458901)) (lf 104465954168998) (lf 62128917192783) (lf 69826572574799)) (node (node (lf 1297071879269629980) (lf 109963645616186) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 106115557187765) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 10920724719606218145800) (lf 128657893703776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744829) (lf 140202833862875) (lf 3326223))) (node (node (node (lf 1695903) (lf 3359063) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 113813212455107) (lf 59930565173323)) (node (node (lf 837756402579759250) (lf 3506559) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511308769138242404392) (lf 1080987069898653896) (lf 1657386792662171696)) (node (node (lf 6644129827) (lf 123158187999296) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401697948) (lf 53332555817037) (lf 141304358969585)) (node (node (lf 58827831877675) (lf 131957099724906) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933327044768) (lf 9371954918370892693662) (lf 3211553))) (node (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (lf 1080969475564863656) (lf 14027432139) (lf 59930565189709)) (node (node (lf 12684861595) (lf 138549740404776) (lf 12684861595) (lf 12684861595)) (lf 16711622837) (lf 6241820693) (lf 9445818464106941382832)) (node (node (lf 99517145063587) (lf 136352864600136) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672815) (lf 123709890977997) (lf 9482770506747171700960)) (node (lf 4094009387) (lf 55531042054213) (lf 123709890896033) (lf 3522861))) (node (node (node (lf 1252047977422446610) (lf 3342703) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11363464596172608667668) (lf 7449731143) (lf 130307900350637)) (node (node (lf 6375596055) (lf 139650057355316) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 14430027926) (lf 2072811)) (node (node (lf 30239724216359) (lf 1753174) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 9298167940976408625308) (lf 3482023)) (node (lf 15906218149) (lf 1026937276696404162) (lf 55531981545509) (lf 3391803)))) (node (node (node (node (lf 630813) (lf 3342663) (lf 630813) (lf 630813)) (lf 12819226791) (lf 936859236700815496) (lf 136905372803273)) (node (node (lf 101165808402568) (lf 3375485) (lf 101165808402568) (lf 101165808402568)) (lf 104465886920854) (lf 12396644407632502292552) (lf 13503521126143666798638)) (node (node (lf 123708011454623) (lf 123157785346106) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 52232909905947) (lf 141304224522429)) (node (node (lf 128104984289447) (lf 139653010145376) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 123710025162911) (lf 3227925))) (node (node (node (lf 1812111379) (lf 3277145) (lf 1812111379) (lf 1812111379)) (lf 11216124835161333661736) (lf 1053955576194228418) (lf 58830516477995)) (node (node (lf 1946378261) (lf 102265856147496) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 5704933395) (lf 141303419363561)) (node (node (lf 93469629776035) (lf 131954281152576) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 68725718605909) (lf 141304358904001)) (node (node (lf 10994736874783114616866) (lf 136355548954736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570601027) (lf 53332690051153) (lf 3326245))) (node (node (node (lf 10537312403) (lf 3391845) (lf 10537312403) (lf 10537312403)) (lf 3557187603) (lf 14832771277) (lf 68727060930661)) (node (node (lf 14832378013) (lf 105565196386356) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 121510330671253) (lf 679987)) (node (node (lf 125906229436579) (lf 119860995244116) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 139103053766869) (lf 9482770504547611443392)) (node (lf 7315267629) (lf 112713432342723) (lf 1153045214564941984) (lf 3326257))) (node (node (node (lf 14429708439) (lf 3457393) (lf 14429708439) (lf 14429708439)) (lf 101167217803412) (lf 14027448519) (lf 139104396091597)) (node (node (lf 12819112095) (lf 116560447045686) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 5839167561) (lf 2089179)) (node (node (lf 100616656707747) (lf 138552827412566) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 53332690034719) (lf 3227913)) (node (lf 3288719403) (lf 113812943986883) (lf 1603340847750348836) (lf 3195197))))) (node (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (lf 7449468971) (lf 117661167575234) (lf 129757943210180)) (node (node (lf 963870386419851410) (lf 3473779) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437260579666835947542) (lf 16040714443) (lf 9298240007368016167084)) (node (node (lf 12819095703) (lf 1490998) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 6510256201) (lf 1144052859522465978)) (node (node (lf 100067236446375) (lf 128657491050586) (lf 100067236446375) (lf 100067236446375)) (lf 11806208975238779568160) (lf 69825364451407) (lf 3293453))) (node (node (node (lf 1679533) (lf 3178833) (lf 1679533) (lf 1679533)) (lf 26941189365801) (lf 58829040083011) (lf 1117024664621449384)) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558569) (lf 123709085556937) (lf 1144046262788374734)) (node (node (lf 1008911880453079196) (lf 136351925076026) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472885) (lf 12765570287405265141786) (lf 210015244632126)) (node (node (lf 128104984289417) (lf 138553766936676) (lf 128104984289417) (lf 128104984289417)) (lf 106115557105825) (lf 122610245099679) (lf 3277079))) (node (node (node (lf 5570256915) (lf 3195229) (lf 5570256915) (lf 5570256915)) (lf 106114751766697) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 6241394717) (lf 119858042454056) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 6107586579) (lf 141303419314385)) (node (node (lf 29140078370853) (lf 117661166649416) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 53332555767837) (lf 141304224686305)) (node (node (lf 1053937981860438178) (lf 139654889193596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 6510223393) (lf 3424553))) (node (node (node (lf 12147990677) (lf 3391851) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 8707854109071898132676) (lf 68726792429613)) (node (node (lf 2214846491) (lf 123157382692916) (lf 2214846491) (lf 2214846491)) (lf 34638576115739) (lf 120960574849172) (lf 17181909224)) (node (node (lf 810742502202319010) (lf 131955623329876) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200686117039) (lf 139103322218701) (lf 3227907)) (node (lf 11879686315) (lf 125908377182403) (lf 6778806339) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 44535120437257) (lf 1062977070777794724)) (node (node (lf 10805764233) (lf 3424633) (lf 10805764233) (lf 10805764233)) (lf 105015777091735) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 1549304248285167688) (lf 208915598770236)) (node (node (lf 31339370061861) (lf 139652607492186) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421881) (lf 105784551419033653416149022) (lf 3244303))) (node (node (node (lf 647215) (lf 3277139) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 58829979607107) (lf 1925227)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023605) (lf 1008921229322191048) (lf 1974385)) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 999920078253801626) (lf 141304358756543)) (node (node (lf 8560118009301034107016) (lf 2031736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 8265145767599913156766) (lf 3277083))) (node (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (lf 864788446912544936) (lf 6241755205) (lf 62129722712141)) (node (node (lf 85837127663781805736280084) (lf 128654135607336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184565) (lf 51132995624981) (lf 9445818464107210014896)) (node (node (lf 10773132750418941878306) (lf 1638472) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216705591) (lf 68725718556701) (lf 141303956250817)) (node (lf 1417261) (lf 55530236715075) (lf 123710025113761) (lf 3244331))) (node (node (node (lf 954862087519248530) (lf 3211631) (lf 954862087519248530) (lf 954862087519248530)) (lf 11363464596172608782356) (lf 7449747535) (lf 132507057873069)) (node (node (lf 4228112411) (lf 131953475846196) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 122609976533143) (lf 140754200363192)) (node (node (lf 1026919682631073957) (lf 119861129461846) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200551833775) (lf 8265136760400524181660) (lf 3350935)) (node (lf 12685025453) (lf 125908377247941) (lf 13060772240729089523746) (lf 3211577)))) (node (node (node (node (lf 13490266249) (lf 3227973) (lf 13490266249) (lf 13490266249)) (lf 11745452199) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 87970997764232) (lf 3539321) (lf 87970997764232) (lf 87970997764232)) (lf 104465954168982) (lf 62127843418185) (lf 69826572574767)) (node (node (lf 1297089471455674396) (lf 116560715481146) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 106115557187757) (lf 52233044189211) (lf 17249050845)) (node (node (lf 10920724719606218129416) (lf 131956428636256) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691389105) (lf 123710025195679) (lf 3490067))) (node (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (lf 11215908654132681343016) (lf 120410416455883) (lf 59930565173291)) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 68725987057755) (lf 141304358969569)) (node (node (lf 58827831894059) (lf 136355146301546) (lf 58827831894059) (lf 58827831894059)) (lf 9445602263833815416992) (lf 9371950412022486253726) (lf 3277089))) (node (node (node (lf 46732801187861) (lf 3195235) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 13758980293) (lf 59930565189677)) (node (node (lf 14832345243) (lf 139649252048936) (lf 14832345243) (lf 14832345243)) (lf 12953526441) (lf 5704818709) (lf 9445818463007429755056)) (node (node (lf 125905424130211) (lf 138551887888456) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672799) (lf 139103322218715) (lf 9482770506747171700928)) (node (lf 7315234859) (lf 55531042086981) (lf 141302345474209) (lf 3178801))) (node (node (node (lf 12282159251) (lf 3375473) (lf 12282159251) (lf 12282159251)) (lf 103915996881045) (lf 7449862223) (lf 139104396091621)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 122060220711062) (lf 2072795)) (node (node (lf 1324083581899038754) (lf 128657222615126) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9371810785588751548574) (lf 1826911) (lf 3547567)) (node (lf 15906349229) (lf 1026937276964839618) (lf 1603340847750594628) (lf 3440955)))) (node (node (node (node (lf 630829) (lf 3162443) (lf 630829) (lf 630829)) (lf 16040452263) (lf 1044945627757707400) (lf 136905372803241)) (node (node (lf 101165808386184) (lf 3391869) (lf 101165808386184) (lf 101165808386184)) (lf 1515577) (lf 12396716465226540220488) (lf 132507192090831)) (node (node (lf 12953329821) (lf 125356808634426) (lf 12953329821) (lf 12953329821)) (lf 103916399665309) (lf 12765570287955625001034) (lf 1153060608667254972)) (node (node (lf 128105521160359) (lf 1867876) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744801) (lf 140202833862863) (lf 3277077))) (node (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (lf 106114751783085) (lf 1053962173398221003) (lf 13355938164705535475786)) (node (node (lf 4093878299) (lf 105564391079976) (lf 4093878299) (lf 4093878299)) (lf 106115288719529) (lf 6107619411) (lf 132507192074449)) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 68725718605901) (lf 141304358772929)) (node (node (lf 96218878664867) (lf 138554572243056) (lf 96218878664867) (lf 96218878664867)) (lf 6644342851) (lf 6510338129) (lf 3211559))) (node (node (node (lf 12147925139) (lf 3424613) (lf 12147925139) (lf 12147925139)) (lf 3959873587) (lf 15906513101) (lf 62129722662989)) (node (node (lf 12684861589) (lf 109963242962996) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594024) (lf 14765695172) (lf 203416228479026)) (node (node (lf 99517413531813) (lf 123159530176596) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 121510733455517) (lf 3162371)) (node (lf 4094009381) (lf 117111478853827) (lf 9445746397716005126304) (lf 3375413))) (node (node (node (lf 14429905047) (lf 3482023) (lf 14429905047) (lf 14429905047)) (lf 103366241058964) (lf 14966989007) (lf 139104396091565)) (node (node (lf 14966595743) (lf 117659958689846) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 8120885333) (lf 2089147)) (node (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 69825498701911) (lf 3178765)) (node (lf 3288719399) (lf 118210990497987) (lf 130307766132933) (lf 3277117))))) (node (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (lf 4228243495) (lf 117661570236615) (lf 129757943210148)) (node (node (lf 10805764245) (lf 3252619) (lf 10805764245) (lf 10805764245)) (lf 11437233557518980268054) (lf 14966972615) (lf 8855504637150434525356)) (node (node (lf 14966579351) (lf 128655075131446) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 8120967253) (lf 2072701)) (node (node (lf 100067236438178) (lf 131956025983066) (lf 100067236438178) (lf 100067236438178)) (lf 11806208975238779502624) (lf 69825364451359) (lf 3326221))) (node (node (node (lf 13691617436) (lf 3211601) (lf 13691617436) (lf 13691617436)) (lf 35737416622121) (lf 58829979623499) (lf 1080992018976014504)) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023607) (lf 132505178579145) (lf 1144046262788374702)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 14967087323) (lf 210015244501054)) (node (node (lf 6789194545579406164104) (lf 139653278580836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728417) (lf 140202699579599) (lf 3162395))) (node (node (node (lf 82814444134824463330082835) (lf 3277149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030833321) (lf 7315497035) (lf 1941613)) (node (node (lf 4093878293) (lf 123156577386536) (lf 4093878293) (lf 4093878293)) (lf 16711622839) (lf 102157552558725185994768402) (lf 141303419314353)) (node (node (lf 55528357437477) (lf 119860189937736) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956087) (lf 68725987057741) (lf 141304224686273)) (node (lf 1053944579064430763) (lf 13624713411) (lf 12986944728738600452128) (lf 3457321))) (node (node (node (lf 14295474325) (lf 3457387) (lf 14295474325) (lf 14295474325)) (lf 33538661834789) (lf 5436465227) (lf 110016382146554406048989228)) (node (node (lf 4228128799) (lf 125356405981236) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 1761367) (lf 140754200363192)) (node (node (lf 1026915284316102818) (lf 136353669906516) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200686117023) (lf 139103322218653) (lf 3260675)) (node (lf 11611234469) (lf 117111747322053) (lf 6778806307) (lf 3359031)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 128106595147973) (lf 136905372803301)) (node (node (lf 12416458903) (lf 3449251) (lf 12416458903) (lf 12416458903)) (lf 101717107859607) (lf 1712209) (lf 69826572574827)) (node (node (lf 53330676293663) (lf 139650191573046) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810909) (lf 1549304248956272712) (lf 208915598639164)) (node (node (lf 10920724719606218145828) (lf 125359358771296) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691421873) (lf 123710025195735) (lf 3260687))) (node (node (node (lf 148439304618014) (lf 3391829) (lf 148439304618014) (lf 148439304618014)) (lf 62125695672361) (lf 12175256455500821782594) (lf 61030211084363)) (node (node (lf 120407060603027) (lf 3441023) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 1080978823360118984) (lf 62129856946257)) (node (node (lf 3422871587) (lf 117660629778496) (lf 3422871587) (lf 3422871587)) (lf 7084401006900703232156) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 1400875) (lf 2064508) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 9371954918371161194654) (lf 3490077))) (node (node (node (lf 84672462880915) (lf 3375457) (lf 84672462880915) (lf 84672462880915)) (lf 1080961229026328744) (lf 7315497029) (lf 62129722712109)) (node (node (lf 10805813403) (lf 131952670539816) (lf 10805813403) (lf 10805813403)) (lf 12416622761) (lf 46734814781461) (lf 8892402629997261095088)) (node (node (lf 10773348923201055662114) (lf 128656283091016) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705583) (lf 105180088500219139439820828) (lf 141303956119745)) (node (lf 3288703019) (lf 55530505150531) (lf 141302345490593) (lf 3260715))) (node (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 6375989323) (lf 139104127639781)) (node (node (lf 6375596059) (lf 136351522422836) (lf 6375596059) (lf 6375596059)) (lf 12819341499) (lf 14899929286) (lf 140754200363192)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 9298167940976811278492) (lf 3416479)) (node (lf 15906250925) (lf 954875284611965122) (lf 1876069) (lf 3277113)))) (node (node (node (node (lf 13423149193) (lf 3342661) (lf 13423149193) (lf 13423149193)) (lf 12819226795) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 101165808402580) (lf 3187075) (lf 101165808402580) (lf 101165808402580)) (lf 101167352037526) (lf 62128917192781) (lf 69826438324303)) (node (node (lf 12953329823) (lf 117660227125306) (lf 12953329823) (lf 12953329823)) (lf 106115557187741) (lf 51133398278171) (lf 16980484317)) (node (node (lf 97318121824421) (lf 136354475212896) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389089) (lf 123710025162959) (lf 3178773))) (node (node (node (lf 13825851550) (lf 3178841) (lf 13825851550) (lf 13825851550)) (lf 11216124826914795126824) (lf 120410282221763) (lf 61030076801099)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 6107603027) (lf 1657386792661942320)) (node (node (lf 11476967587) (lf 1572928) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 53332555816989) (lf 141304358969537)) (node (node (lf 58827831861283) (lf 138554169589866) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 1843297) (lf 3227941))) (node (node (node (lf 1243022086335799314) (lf 3342691) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 3959857203) (lf 14832738507) (lf 68726792478797)) (node (node (lf 10805813397) (lf 100067638165556) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 51132995510293) (lf 811091)) (node (node (lf 99517413499043) (lf 139651399532616) (lf 99517413499043) (lf 99517413499043)) (lf 96111964126363120197550110) (lf 123709890977949) (lf 9482770506747171569856)) (node (lf 3288703013) (lf 11953868503918762827842) (lf 1153045214564942032) (lf 3211569))) (node (node (node (lf 14429642899) (lf 3408241) (lf 14429642899) (lf 14429642899)) (lf 103366442524836) (lf 100949364644900102929465414) (lf 132507057823949)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 122060220711062) (lf 2072763)) (node (node (lf 1324087980348203042) (lf 131955757547606) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 9371810785588751483038) (lf 53332690034775) (lf 3383707)) (node (lf 8707709976289488486564) (lf 1026937276964864197) (lf 1603340847750594596) (lf 3506491)))) (node (node (node (node (lf 147339658756124) (lf 3195211) (lf 147339658756124) (lf 147339658756124)) (lf 16040583343) (lf 1044949476249747592) (lf 132506789159081)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 15100813469) (lf 1523770) (lf 15100813469) (lf 15100813469)) (lf 139100906021037) (lf 12765570287955625000986) (lf 2089087)) (node (node (lf 128104447402121) (lf 128658162139236) (lf 128104447402121) (lf 128104447402121)) (lf 106115557171377) (lf 140202833862815) (lf 3293461))) (node (node (node (lf 5570207763) (lf 3391835) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 1679437) (lf 13355938164705535475754)) (node (node (lf 6241361947) (lf 109962437656616) (lf 6241361947) (lf 6241361947)) (lf 12953526455) (lf 5839151171) (lf 141303419347177)) (node (node (lf 29139809902627) (lf 138551351017536) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 68725718605853) (lf 141304224751857)) (node (node (lf 102816082665643) (lf 139654083887216) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 6510338081) (lf 3227943))) (node (node (node (lf 14295408787) (lf 3457381) (lf 14295408787) (lf 14295408787)) (lf 3691405347) (lf 14832738501) (lf 68727060930637)) (node (node (lf 14832345237) (lf 116560312827956) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 14765695124) (lf 2039929)) (node (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372719) (lf 123709890928845) (lf 3187075)) (node (lf 7315234853) (lf 125907571876035) (lf 1153045214564843680) (lf 3391797))) (node (node (node (lf 100615985488019) (lf 3359091) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 16040730831) (lf 139104127590605)) (node (node (lf 10671579287) (lf 119858981978166) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 6510272585) (lf 1925339)) (node (node (lf 100617059360931) (lf 123159932829786) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260913) (lf 69825498701903) (lf 3195149)) (node (lf 4228259887) (lf 118211393167559) (lf 130307766132901) (lf 3211583))))) (node (node (node (node (node (lf 141841429446674) (lf 3440961) (lf 141841429446674) (lf 141841429446674)) (lf 7449468967) (lf 117661570228418) (lf 127558718357668)) (node (node (lf 10134659209) (lf 3375481) (lf 10134659209) (lf 10134659209)) (lf 11437260579666835849238) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 14966841503) (lf 131953610063926) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 8120868937) (lf 68726792364093)) (node (node (lf 1384489) (lf 136354072559706) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 69825364418639) (lf 3162383))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 50033081278531) (lf 1117020815994978472)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 132506252353741) (lf 1080995317913600174)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 14832853195) (lf 1720444884026638398)) (node (node (lf 8560118005452542083208) (lf 1917034) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197630113) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 10134659219) (lf 3342685) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 5436448837) (lf 62129722712165)) (node (node (lf 6241361941) (lf 125355600674856) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 1744981) (lf 132506789224625)) (node (node (lf 55528894308389) (lf 123158724870216) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 68725987057693) (lf 141304224555201)) (node (lf 1053944578930204834) (lf 111063963566275) (lf 141302345490653) (lf 3162411))) (node (node (node (lf 14295670933) (lf 3309933) (lf 14295670933) (lf 14295670933)) (lf 33538930286629) (lf 5436465223) (lf 132507057873125)) (node (node (lf 6375612447) (lf 1474612) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 6376054867) (lf 17181909176)) (node (node (lf 1026919682362613922) (lf 138552693194836) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 105015911309487) (lf 139103053717709) (lf 3293443)) (node (lf 12684992683) (lf 125907840344261) (lf 7181459523) (lf 3408183)))) (node (node (node (node (lf 13020446866) (lf 3178821) (lf 13020446866) (lf 13020446866)) (lf 12819243183) (lf 128107132035271) (lf 132506789388489)) (node (node (lf 10805747849) (lf 3473785) (lf 10805747849) (lf 10805747849)) (lf 105015642742935) (lf 62127843434569) (lf 62129856929839)) (node (node (lf 53330676293661) (lf 105565599039546) (lf 53330676293661) (lf 53330676293661)) (lf 95507501207548606221221916) (lf 1549304248956256328) (lf 1711436585126035516)) (node (node (lf 10920688686960707141640) (lf 1835104) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691421857) (lf 123710025195727) (lf 3293455))) (node (node (node (lf 1433759) (lf 3424597) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 12175328513094859710530) (lf 61030211084331)) (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023593) (lf 1080987069898670284) (lf 1657386792662171728)) (node (node (lf 6644097059) (lf 119859653066816) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401697964) (lf 53332555817045) (lf 141304359002361)) (node (node (lf 32438613270563) (lf 2080894) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595480224) (lf 9371954918371161129118) (lf 3178785))) (node (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (lf 1080969475564880044) (lf 7315628109) (lf 68726792478821)) (node (node (lf 10537361557) (lf 136350717116456) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 6241820741) (lf 9445818464107209818288)) (node (node (lf 95119098552483) (lf 131954818023496) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 123709890978005) (lf 141303419248833)) (node (lf 3020251173) (lf 55531042021443) (lf 141302345474257) (lf 3309867))) (node (node (node (lf 1252030385236402194) (lf 3309935) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11363464594523139899412) (lf 7449731147) (lf 130307900350669)) (node (node (lf 4228112407) (lf 138550545711156) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 14899929238) (lf 2089213)) (node (node (lf 30239321546787) (lf 125358687682646) (lf 30239321546787) (lf 30239321546787)) (lf 7084410014100092207262) (lf 9298154428528259072156) (lf 3449251)) (node (lf 12684992677) (lf 1026932878649893058) (lf 59930162520101) (lf 3359035)))) (node (node (node (node (lf 368669) (lf 3227975) (lf 368669) (lf 368669)) (lf 16040452267) (lf 1044949476249747652) (lf 128108474212521)) (node (node (lf 101165137297544) (lf 3219847) (lf 101165137297544) (lf 101165137297544)) (lf 855785096552431766) (lf 62128917192777) (lf 69826438324271)) (node (node (lf 15100813471) (lf 119859250413626) (lf 15100813471) (lf 15100813471)) (lf 139101174472891) (lf 52232909905995) (lf 16980353213)) (node (node (lf 128104447402149) (lf 138553498501216) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744825) (lf 140202833862871) (lf 3195157))) (node (node (node (lf 1543675923) (lf 3227993) (lf 1543675923) (lf 1543675923)) (lf 11216124835161333678124) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 2214830107) (lf 100066832859176) (lf 2214830107) (lf 2214830107)) (lf 12416639157) (lf 5704933443) (lf 1657386792527724592)) (node (node (lf 11476983971) (lf 128655746220096) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 51133398294605) (lf 141304358904033)) (node (node (lf 10994520702001000833058) (lf 139653681234026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 6510338141) (lf 3309861))) (node (node (node (lf 1243039678521843730) (lf 3375461) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 3557187619) (lf 14027432133) (lf 68726792478765)) (node (node (lf 12684894365) (lf 102266661453876) (lf 12684894365) (lf 12684894365)) (lf 16711688377) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 125905692565667) (lf 117661971955796) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405495) (lf 121510733455565) (lf 9482770506746634698944)) (node (lf 4094042157) (lf 11953940561512800755778) (lf 1013431976714698912) (lf 3309873))) (node (node (node (lf 12282224791) (lf 3441009) (lf 12282224791) (lf 12282224791)) (lf 103366442524820) (lf 14027448523) (lf 132507057823917)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 6510272597) (lf 2089195)) (node (node (lf 96218610196643) (lf 136353804124246) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 69825498701915) (lf 3211529)) (node (lf 1433647) (lf 1468216364308684866) (lf 1603336999258325028) (lf 3522875)))) (node (node (node (node (lf 1417373) (lf 3342667) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 1044949476249731208) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 123709085573321) (lf 140203907735759)) (node (node (lf 123708011454621) (lf 128655343566906) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 12765570287955624935450) (lf 69826438225983)) (node (node (lf 128105521160357) (lf 131956697071716) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171361) (lf 122610245099727) (lf 3211543))) (node (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 5436448843) (lf 13355938164705535279146)) (node (node (lf 2214830101) (lf 116559507521576) (lf 2214830101) (lf 2214830101)) (lf 136902151184567) (lf 5839151123) (lf 132507057856721)) (node (node (lf 55528088969251) (lf 139650862661696) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956091) (lf 53332555767885) (lf 141304224751841)) (node (node (lf 102815948431523) (lf 138555109113976) (lf 102815948431523) (lf 102815948431523)) (lf 6644359235) (lf 6510321697) (lf 3309863))) (node (node (node (lf 117108525670547) (lf 3539301) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 15906480325) (lf 68727060930605)) (node (node (lf 14832607389) (lf 117659824472116) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 14295793812) (lf 25233924152)) (node (node (lf 125906229469349) (lf 1736788) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372703) (lf 139103322218709) (lf 3195139)) (node (lf 7315365933) (lf 117111747289283) (lf 1153045214430625952) (lf 3424565))) (node (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 13893198023) (lf 139104127590573)) (node (node (lf 12819095707) (lf 123157516910646) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 8120967255) (lf 1925307)) (node (node (lf 95668787273890) (lf 125358956118106) (lf 95668787273890) (lf 95668787273890)) (lf 35738356162593) (lf 69825498701855) (lf 3244301)) (node (lf 7449485359) (lf 118211393151171) (lf 128108474179749) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28141344b838ad2159c0124b818ac61594012432d8042008c1964b7d858a01ec5be809916ff10442784b7d81aa048c07d84ee96f7041c1ba4b798c921aba5bbc35f00ee0a4a5bac6f90e02249a5b9c91f05ea24da5b8c50312bd21fe43f86da96df08fc35086d096db2444281891896d7095412988f296d317844d34787912a1e1a21cc3c508712d9e016806f0f1a21b43d14b6584aa09a25b1c7310dc52d8611886b6905f2234417485b911a216a5afc7350dcd2d763a58a7c96b718343744b59913e2d5e3f4828296ab01ec2774b538cb21c225a8c14704d92d3e58f87c4969b0fa44ed487990f621e25a5c60f15252d2619f8722968f191c5814b458c1e1b4a3c5c78b00592d0e34586ce909f21444274b418c921c2259fc2c50dcd2cf639a8b3b85ae1b9a59cc6450c092cde17d870c91370aac36f476d8eda226c56f4b3582762bda599c61b0dc52cc615e83b091171b7c32c888a965f2c7c3864b2d8e1a051c45287e304d12cae35788a7914e22a44394b2980ce026a593caaf0e192c963848b23955e1c82590c88b0dbd2c7e533889e963b01ec16280989637094c1344b19809e2c6216dc06705b52c661e484de962f19142f94a23944600b243ec281115a1fa644687e88eeb1b6c43e87750fb6215c13684d30bed2c5603d8b13857a0262588c07b01312c3e17982e6961b1dd443e86da96170bc43864b0984621ac2583c68d0e412c062f0864716012c1650385f496031a345808720960717842fa480b867e29123b9c77310152c06453877515ff215c2fa4afd8d1a2bee2bd872095f32bac4efc9df10b52bde15c827495eb125c3574af386760a0a578c5410e112bbe3a1871a95db178432883d30be52bae327870a95d317844fec6470be51d7e44b875e8ec31d841e789fc93f327e40164ae784a60a0a1a1c10d06860e1a572c2ab04aa0bcc13449e18c8e1d723bdc77b0039222e4f0888a8ebb0f442f9475b8eba1d6a571c64f0e112b861b083b095bf0c14386486f8be6278442d442b805a1a643c7884910dd06d60d881b50a3a146c04f80a3085610944f84add946617d240dc89510350cc61e2845307e50cbe198801f065d0a36099828d04f12b6e38688990eea229c4f64a8f894e2a3a51dc32714752b6622d84570c052b5e15d829095ab047c2b285d895a7118401285650d1102ae055852a95a311741f64acf88ba0fca566c6ef0de627042bb898695970b4c090809895930c8c13b4ac78b2a1752562c177034d2b0e0bc82949583165455cc3fd09e51f7655c87dc957f173404c4abd87d2138a55dc3450e452ae63b68ab791121b7a55ac2d10dc92ace14d86e695631c24557ca2f11312ab632286b2955715ec554c3450e4920ce4468832906322a44184aa785a21b9a552c2d10dd11ffe01683550f1a21b43ff4aa382be184430247f9912e1fe253fc46914fd2a8618882748f23212c3b5c02d0ed61e4254fc2fb05cd2a7615c86e895370f0c2004a998cea00923e1c88d0f852a5e5178856952b2a2c3864a9387d2180a548c6790cf603540124a8f8cea1b4a53ac67914e92a361b08a429517277c3ef4a8986ae0a4a543c57b0e4921363908a2f10992a1610c803495070ae43734a8194f6201253fc46b0e4129f616586e6947328e436f4a7b913a1f7253cca6b0e4129de2c684ee90b3227442c4a758cf60092539ca6b0e4929c630c86e294df0f9426d476f8ede222a3d2c8950f4929b63918a6b914e1dd444386de94d3222c446880694cf1dbc44586de946b187c51a4a658e4a11cc3914a63805a029c3c487a7912e1e9a52fca5f0fb52986348872094bf1dd4453872494bb09241d84a5b914e1dd443986b094b3185c3024a5787d6009252ac2b905251f1617a870c8ee31dc43e24a538db61f6c454887c94a30f7c26d4a4f8cfe00920e1c135038529364448a4b913a226a524c74d0dc5291e51787da948b15dc3924a4385660a4a520c59709dd28fe2d184f4947b1dd445387228fc71dcc3f14a3b864a009251cc889113a1f741364a37856a0a52416c89d105928d616786e8946721743f04a31910e28be45488a6945b222c4468876945714cc38647bd910a1ef2514c2bf0dc9289e17287ef8eea1fba512c2bf0dcd288e3c58817910a205a510c3e90c11287e39d85970bb9281650287dc943b0ae414a4a1b8e921b8a50cc7ab0f9b21b43e64a1784aa0bec1344a158e661b9a509c06109b9284618f8024941f07e40db4a0d8c0e181422f86770049282e2f086470c7928262f0864f0c7521864548860940f2164502c89d1111280e09d860890bb1dc442e4a0189da27124ffc76100a227f63af800693f71824301861502c527e63c489f7803a27d63b0877c93e71d74028875b8eb6001a4f8c007003a1d6c44a877a8fcb22a43f249ef805a12643c38895104527b61a5872293d719644f4c3050e15279e36f899493cb001c016875f112e1e224f1c7890059278638489df8ede227a4eec07b09e1276e03384de939b27344e549d5855623d24e6c9cd13aa057c4ecc8f513af0abc45b49d5939a0a9c152815f1175274e4e284db07d227464e8896d0a12250a4e8c4ff0a02251a4e7c8f70a0223ea4e6c29b04ea272e4e488f5055623524e4c2a1054a23624e3c96f09fe26324e2c9c5138e255c27f895a938f141427d896c938b25944bb84f71329) (ReplayFast.packedGroup 6 0x31a64cc897b09ee25a261fc97112be13dc4c74be997d2256c27c894697d313dc5f44c39987231a461f4c6f8ee622ca634c98f12e213f46344c6d8c261b8a635c23105520e02634c6e318cf184c4a54c6585ae1bb2631c26b05ce0e0c05b803901c63186053805718bf1e643d44c5d86960a0a62dc8ab0e4131665fa82bf1271315e378894c98ab1bc44d84c4f8de2269a61fcc4f10da30fc625c9c1133213fc4bd4c4787d2255261fc9711896305c6238c3f115a1dbc6288c53988a2652628c4ff135530fe61f87f713562604392834d069e1c8436a84ff0de226442f385e90c6a1a54291878b01461d8a623cc471897312c4624c4784aa30fc40684bb12fa13fc4c34c3f9112311a61cc99b187230fc627c997137e312627f8978987f305c61f897712f6230446f82ad188a051c12a8889110e216453d8a2f0de209a4392872112e60be417b834f069a178434a8c438bea278c32889f6987f21b460b8255187e310c624898b1186261c0a382ad188a222444386f110b229ec51789830bea09a439287210d2a194432982f9189b0d3c1a689f898933124625c4ff119d312612a84bb161a221c623c9ab188b0ab436f4c43987e178427f8c418de226ca61fc255118a25f44ca84bb055a1b7c3788889132217844064c39982e30e261ec0570eca1e6a61cc8e71872232261dcb3f186530e64d78c3794be30d659d8934986722544814c31814627c2511c7990efd11c61a6872108e2288c1fb4c2f84aa2032616c7d110c206d431e4c2b9232244c27b8914984b30940524b67869a2d9a3d0c7a10f1530a659d8930984f20344554c238bc6308a52fc33f14be20da612c7a713c5308e2f289e4984320742174c1f983e0abc15588b4983f22ec15688d8983b22b43b78c1b8dbe306660c82a7055a235260cc8b5054222da41bc2f3106d305e60b8c1912fa16044b64c198aee15ec4b54c17933225ec2ba898a959b2b344ca4c1584b60a02609c4df078613c2608c9950a66261a2d3c5a50b4e00d2607c47b090a1072606c8c509fe2302605c495092227e2604c069064209da603c9050c9e2402602c8c50a1222f2601c8f7112a2442600c683004a0fac3044bff842e086c09c4bfd9212248c44a89c097f712142034b85932214cc4c1489d970a22725fcc33f069623d25c2c725112a2e125f9cbf317ef26dc32789a497eb22544838b0712092fce4db8897134922a65b4864f0be522764878aa911e5225e2f085f2910322044d8864f133d22561a587248b5b2474481825b06960b922d4c5ad006216a2440c6490cb2267243dc87b110219644c6853312fd21fe4b5853312d92006400887f0e112236442856d09b5221626f80dd09b5220e03f8292910321ec43fc70b05f6238c29988e0907b002441e487b966e1c2432c88e490db238c46f84ff11d9215617d865910a7210c545870a90a300840584849858a2352421c147142d21061628900907b018441dc27904ee07bc0b2480190021c2241bc2550552051c134482b86760a8c1c04801923214cc48b424f8416093a00ec8010039001e40080068fb320043ec47b990021ee23e0c8010f8100b6424802c8ecf21243b3479d90921e723c0c86d0f011da643687688ecb21b43b24785910a1e123b1c8850ec520a644288368f6b22143da47a1910a1e823ccc8850f311de644287788bd7225c2f54821912e210a40ec89710391f2644b87c88f2f225c3cb47c7912a1f1a36dc88d0db5203644e887e8fef227441e47f1913a1fc23e8c8a91075078640681e08f5b20343fb40cb90a2032a022c85100891e4e428884088eb21ec23a46db91021b6a3c7c8830db517ae42985ea8f1b21542f544c5905613123c2c829098911d6410847483c31f440f040cb8f5a032a022c793008900b63c7802c8f031e34016401d8f0a00723bfc77f00391da63c0801c800f1da400347678ece001a3b2c765000d1d8e3b1800693a71b744e94bf185b22e625f7c2d917652dde15e8b7695ab1d1c56a4bed8c261ba20b4c1e502d1283e0e68a0e8873114c21c424f83c6093a5f5c74b17352fa627e894097cf04842ef48a7914e1c8a5f2c11b07652f8e365847d0da52f86009841c90cb21ec4324bdf8026026a5eec2690fbf22343ef4bd18b022562431c89d10c51e2606683ac8efb2f5434a802d0f12225c3be8bd10cae195400e4bdb8976255a5ecc12107612f5e09083ac8f0f1e1c0164bd58a8e2f4e186870c97a31c2c384830d0616151400e4bcf8412081c1404bcd86a62f2e2bf87249793031c1354783803a21243c14bc78a02255a5e2c6490e152f0e4a0850912b52f062998958977f0b543734bbd960e2abc5a04bbb8c2a1ba23afc75f000d2ee62998b4093eb08cc00e89f50fa92ede00e83d50efe204e44288129023225c4084bb58c3e27120b4c13502d12ece0098098976314cc3844baf802606a25d6caaf0e152eae37f896097530bc41d54ba78e422e962b984ec97470fec2764ba18236026a5cfc2a111b92e760098aca9737186c3724b998c3e1baa5cbc61f0dd12e562ca84ec972712ec4ac46d18e9e12a43684b918d621c2c5c7ca4b10e92a661f386028d0719dc54c46818d02008c3414b8d8bea17e42f183d497171bc44b04b8984b60d2c1734b8793da1c8c5c2c33f11e90dce081810709dd0dc61b9802f06e12cae59589ec940b)) (q (ReplayFast.packedGroup 6 0x13123c2c34d06960d3c02180a70f521eac3de87850ed200140a188b103b205d43f0877103191f363e689ae99df0ab41548c8713811f360038cef0f9a263a614c2a9185133fe12a889f11321f7c36d87ef05ce0b9409886370372005c0a180a700a209ba67ec25505f633ec53288ad11561f7c52587f1197e22c459b82e70a9233cc3d2877a99f7095417d87810f0e1eac67d8b370e1615242a5877b144f22c40e98a270fb533ee12a889f11321f7c3f78cf305cd3286462825505f6265415689e71112221c52587f1145e1c2c17287230c5e1bf44c847cd84aa0bec2a08b3711321fbc51782e705ca1c8c3928a87040615cc2bf8ca11192227c28882fb0f9a0a7c1548b3b19f323d467bcb5512591f3610187df04aa2d94458826b19e604f426487ab0db61f3467ac63703713356029826e994315f42bf85731942150459b889f0fbe131c28882fb138a14144f187a719e60a7c66a4cf384aa32fc1358051014d33be003863119dd33c659f8bf899df33bc65088c499df0d341a785110ec22654676c2ad0dbe33ae156825505f622244438a4b14f61fc459b870b18762d9465f826b089e04f402884cb0ef61dfc3b18b0d0f4a1f1c2f380a719bb06e41744761867e0d2c19c8505121224ec15e8cdc84c333a458685f704c21d82674c5e50bc61d7a673c7870f5e044a672c7a101e20a0a671c9930d1a264225bc4b709721d7a5b3c34f16cd33863f388ab050632743924cdf927e0cec4864aff961a2bfa66ec4c718fe271266dc17503193366141890899af080c4fc47a185062f3c3d0807099ab2d544844cd38f521eac3b187cd19a333140dc4ccf8b7a0e0a50cc0a7143206e2666c99f0d1a2672665c9370d1a24e2664c5e112e5331e59f88f4844f1ac4357822718151b9630686e4998b12dc661c5e70db53306179810d070532fe12a82f900a609aa65ec0fb075d32ee13580b905cd32e63d387c903720ba401c80a6996f1f244f14cb58ce21822659c65b092a1aba621c5e10d2e310a658c1110b8932be0a387dd16c932b60a385f8995722b43ef8ca984d6329e02784dc800f001c652c6f31359318e459877311561fc445687df04aa0cfc1798c6294c7080c5314ca38f321e2a63ec03918c131e631682e6800f001c4734c598b0a160c63885e90ebe31644f14c77855a29aa62cc34d0d2e1c8a003c007131d30e634689ec8c5b1eb44594007800e26ba2a1c2210d69001e3168c3918f22104003453f8a8614fc4fb4c3b855a22c612a8c7c908314144af44cd84da088e36a84cd0bed001e1118967131226fc2bb80070e4a225419f8c58800f15dc29784b504aa22b445588b111661b6c3fb884f0ee6146c28e809f0146028400389a30dc61b9c61a860d05360cfc1798381046226ea111c22318ee21025fec3bb07ad2106392833f06720b7461d8bfd190224ea318c33f1869088e45587f7115a09544208965130e12d429785770db6147428d809f0146028462083c111561fdc45981b50bd2109421486310ebe1d6c3bd89e305ee050c11181e0800f0f0452f85e10bca1d7c00387b1103e04442e2843f08ca10ba420cc77108130de25b84b90eb5210661b8c3511661dcc45687e90fbe095419f82f305520e045b2823103120a0437186e7108218344d44c79917e31e4650c505119d327e03d809498f3230c45f852f096a31e42bb825509ca0cfc1798725115a22ac3f486db0fe21fdc17382e50a36028c050813107821d7c3cf86e700e20a6c1628283116d18b6316898e993b15cc03684ee8c5b18b44734c9b98e2203464cc4c30ec5325e19f82af14e518b63168c90992b0cfc5394c938de22672648cc4f1359316649e8a251215304e60f86de8c5b18b44644b19983222dc501c6df14622252316c9af140630e44d68c770c59194624b868d0d5d18b6648899b028e2c0458c88ab0c5a26ac53889a88c5b297c39086950e4a0d341a781470bc218ac60987e10fb621743e885f50bee1944329862d0792136c29689810a3e027c4fc4c1399261c84345825504da013c4d584dd09be1b9c2b4856717060fbc1e18c1309da04142d7847b18b229d4367824712692c66648899b1632324e14d86e713552c660a385e104aa2c62648c2ad04aa1b7c444899b0bc2051c58c4c8f8a122522644c6df16322222643cb3b127d2c6642c8a7b0bee2c641364a03931e280c4d78c778aee2602638c5e709822032501cc7718e227044cc89c311e2280c2848c8712a9280e4e088d3055a1b7c4448a7b04aa32241f484df18e6013c5c1826d0cfe280a644c9c10a122552638c98f18ee26b463888e6990f0fa426d8b830cfe180a638cc8918e1321609d860498e3321c12a89ab119231c428482ad115a252c3ef83e909b6137c5c1804f0cfe09b409d860a82c7181c30181f102c531c6390868b126a31c433986c90d96091c5c18ad91909322619f8c890e4932364678c6b1371322e1188380990f321c644c8ad0ede26ac62288c8990f26ac2848c710c1e252a642ca3b0e35320e26d871b07d628ea640c2bd18ff01ec1494c7d85ee050c1344c77935a31dc4d78c7b930215dc4c74c77931e26bc37386e30c1a31c445788790de231da63ccb3b117531de30689a9119231d44d3868d0d6a0b5c118893498eb18346338497135131ce26e84db009e17ec13582f10e3531c66278b071351) (ReplayFast.packedGroup 6 0x1b6a318c57316a9001e4d787cd000e18c414d8d09118a230c6a18339069622dc69588c50536343a684c6310f9a001c14f82ad1a12346c6a18d17130d342631882ad053e342468dc8ff167e2652684c63105361b9c6844d17967e23f2684c63105360a7c15680070f9a34241a6834f067209544c38c1112122cdc44f889910661f44517872118fe25dc25d84fd0db6146c28e846f0782028c3c58b67102e0fde1fb84e8978315045e046318f9a001c31888c51186350c19c834b067e22dc45d8d1b1a2e2312318c631131d353e4be8995163e0bec12a8b370dbe222444387f1145e0b9c28987249a9b26543ee8995163e0bec5b2813d04aa09ac4588995195e25f41a6834f05ba200459b844f0a7a27dc3c189e30f9e219c2c18ab71a921e3463886650d2229e26a4c7f11a75340e29c8c468c631f3400386311a862602318c631067e0d2c681825505f61c146a28533166e227c3ef876f04d6210c02786df1a9226826a5c3e909bd352649d8909057a137426f845d07d215b400a8d4781b2026a601c99b09be0fa44a18c03190224a26a2c987067e24bc1a588fd067213fc640896a9a07095417d8d031a8625642a08b3711321fbc51782e50e461c9453282030afe33ea6a1c5330aee2cdc6a0caaf0e49340e31889e48f5f04443c387ae99df0b145f649e593ca25644b28c878a66311e58f8b3693cb0d341a7825505f6150459b8505113e22644c387df0fa228bc2bb84b516ca09ac390851b0db604f4028846f078227923e6cd0311a633bc3e68d0311a626642888255000e0bec6438cbb188e27046a087db0fc61f943f788a505ce0b9459b870b03a615143b487ab01d20a0c59f890c81d303a401f80a69a8325a462389c11976095417d826b1a7e227c44c87e90fde0b9c01c8057167e1e5448687a5050603a40534d3f85f60954135804f166e14b426e4c878f9a340c4cc800711a6311c4e08b3f121a0cec6434d3d81d61e12623c96904aa0bec65789a51a7a227c3ef826b009e142462384de9a7b0bec65789a512d22cdc29685090f52255269dc039007a0ba440682011a01340e681898e9a73095417d8b370e16113c5138d35017a031c1738d3784d61f7c3f94d358a9a1da44224d05963e0bec12a8b370e163414699c0c71a431f741354d05889e1534423801d0fba22c2681c7cd0a22001c6828d031a420a6c6958d318536307c60c84ff1a622302695c6e7119d348612a82fb1976348439288ad11561f7c52587f116ca09ac59b82e705ca073c09380390a8a1dfc3c187690f6a1f3c3d5814d014e2bac01381b89a4332ec12a82fb0afe15f4690889f11321f7c3f78a2f04d60b9c17287230072298a66bc2551112221c53d87f1145e2d94172872303ba335a681c25505f6340c695829b053e0ab41548d090e4a22b445587df0fe20b9c1728a4b04aa0bec59b8bd50e1614b42a281d30dce242449d877f0f3234c44bb84fd12a21ea44d0814704de00e402b4d3196aa31fc2d18d2f8b3e34b61ae80349a131b9c68489089a57340c288825505f632ec6958cab84aa0bec59b852d1a4232ac3924d259a4a32ee12a82fb1975348e288825505f6348c695c89f11321f7c3f78a2f04d60b9c39280390afe3182691c25505f62cdc3858545144e348439288ad11561f7c3f8826b05ce1da401c879b00ad34862db8b369a073484691829f1a05348e12a82fb1a4623e46948cbb97aa227c44c87df0fde32ea694c51104aa0bec6948725115a22ac3ef87e914961fc41418b3705ce03a42a287849a53144412a857b1a4a255c693ca4b19c1348e2888d27150e348a693cc63144a24aa692c57d0afe095417d8b370e16151451389f70f06278c4338d250e4622b445587df0fe21e141734d2584aa0bec34b82030d260b9433287f30fbe210a513c255144d288e51180569a4709fc2888c510ae62cec3928c63125534862888d1f92ca0ab468ec6df04aa0bec4448887149629ec3f88a2f166e2f5417387250a8a15fc3c24d0586960cfc68288b71176346468dca25119d22a631588a89a330d2c45b833f0672345e45d82bd1a1f13fc63f88c09a0b1f340038d0505361b9c6874d1593be1c2a689c60d1451343e00387cd1a1e3412688cca704dd343e15689aa9a1b14945aa4d0b828609ba684c5730af6341e5aa89769a0b18c40974d03967e23e2211c34d069e095417d857d0e3e1e2c4f1876313ee32e421186550bce18ea680c6330371314647c8b5512ad04be17d8255025e227c3ef826b009e210c3b7833f06961b7c6284cdb87d2182a628c965121224ec4d084df07d200544a884fd057a25dc529c07b012d04be12a82fb166e14b409787df0ede09ac02786df0f8313744b2412f98a204ba3d4c3e909b51e365b288b1027a27c2262c3e309b504be45687f3166e151417d870b17aa0d341a7851104aa13142db87210efa04bc17481d313ee1e0c4f187cf10ce1a440dc86650262294c421412f8e420cfc1a6834b069e095417d87850fc21f6c3b88b0d1a02050c33181d9025e029c00080030f1a1f0466d412f8f521ef40c6812f02e934064fb87830ed21eec3ea89e310ce1eac34880a7046e1994000814719b51e1612a88b104d61da401c87ab014d131645687f3166e151417d870b17aa0d341a782550b6e1c843be878505d2074c3c187690f9e06e4002c001000a))) (q (q (ReplayFast.packedGroup 6 0x241250cc6fd12e521fe2bd85731ad921ee116865f0d6120e65aa89068a6b06d417d812f04aa001c16e8c5519620b5c41c88ad11561fa452587f1166e2f54400887b0a8a14cc32f877b0f4a286417380e90a6a298c47e45358a662fb400a89450a6a21fa50cc53306720d2c47e8c7f17da341241cccb10e421a44392834d069e2c1c44a812f036a315416b837b098e0bec36e825519a6227c44c88a30fbe1fbc3e8884f1a162864285c78118ba20e43e4881d0a1602dc3d7450b8b8a125c24a850b09761b6c28d83c1085d11c6392834f112a11c45b384e894330ce447e8a1918fe251427e896a9a170ce429988fd143231fc682c94510ff13f443f4cd385ba2cdc5ea88010a8a197c6264cb1800e04bc3a589a898ab04bc003874b036a315445688ab115e1f7c52587f110f226a416b82fb0e16196432f8649166e15142968bd504aa32c465582e509ba013c137818b0a5a1374027826f027a1ba46758cd30d6933ae34981b919af1e0c3e74cb185f61c2c32f8b370a5a2f5412a834f069a1374605804f04d609bc0c586b50d2232c262ac725069a0d3c390874b06f61b744d48b070d223154658889f1132228c3ef87ef109e0d341a784c705f631743c387c9106a335c2a38ceb016f005c12a80bf016e09bc679c2e9027a06e266bc787106a131c3d78cd719d7171424b850a99af14b42a284dd009e1f5c4fb4cd398ea266a658c2fb166e2f5438585450cbe27e262ac2d70e9626a42888725160e1c843488a19159b13f44a54a19869a0d3c26382fb04aa102462e878717da20444cd81470cb2286444f889910b61f7c3f78b8d0bea09bc00d80190bca32e250cc2fb166e2f5438585450cc61dea0dac8c9025e001c56681b51359089616286e8836b09543a0873d044a06d449a833f05e60aa41188381100e201440187df0fe228bc1358b6511620b9c392872314ca02e409e80ed0aee1a4c4f3c68d1972278a0dac25512c6261449c89e70aee12d4297833f05e622ac3f887f705ca06d462a42258a22286445688ab11661fc43b98225190e24d2531c29f050514fe4f187810a7e1ecc65842258fbe09544b18939067e0bcc1548cc1070209ac5b282e705ca22c41128039027a334c6794a198a2209545318ca10afe24d419f82f3055208c439183810d261a3440388050fbe1fc4458826b16ca0b9c1728039017204f450c4ca18e4a31de19f893494c7144412a896312720cfc17982a90e4a2a1c3918a650ae625d45aa890719c229ec3f88cbf14c5314e24b86b4959b32944d684c7025e001c3a0873d18a622b445588b30fbe1dcc63b8acd190f0cfc635c2f318d531de3f88255130a24e419f82f305520e0c1c0826b16ca0b9c17288b1021e089401c813d00ae1e543e3875b18e206e2629c007025e1cf43a0825513ce314c19f82f3055208c439283810ae615dc60b880709de1fa45aa806d050623f2629c007025e2b363a0893493cf2614405893893cb0cfc39247d784aa0bdc685453196aa25e211accf7170d04be4d58235025e231415687d70a2214c44ad89e719420d3c1a68cea8faf35346a74531898e0ab42888d04825f04bc1568c19053608d43eb88c30a62350a3ebc2ad1a6114c619c8d0e825f29ac11a812f1a321c94532857f0dbe32ec17d888914962cdc385854519ad04be11a85050a6204bc6a18d1e8ec3293459b412f93ca1d840974531846a14c42bb87d71a8a34723ebc4c7025e32ec263812f1a4514c62638725025e321c6a242358a6222b43b7823518a6231211ac531046a26ac456876f188a346a11ac235159a14c4456876f0fae08d42bb8c771abd08d611a89aa98071f1c0dc4535857a01ec63f839b013111d629a8c02884f27dc3bd89e30eb61a44213847496a326cc2f089a09633013c5a842358a6222b43b782350faf311446842358a6222b43b78d65098e001c63b88c3046a1aac3ac86df16320a6c27f88c116aa01ec63f84f106be12142d7423591661dcc45587f1115a1f7c12a88cd0e8a22ec60f833f05e62b9417382e5070209ac0ea809f014607e411a80570f3a1f5a63bcc770a61359629888ad0ede1bcc4688d63988a26fa621c2a918c514c6298898e8c97124c32586ae9807027c28e44438a3a110c29145319356358c44a80070a621d5448582bd112a242c392833909fe31fc4bc45a98d2a310a298c8c91aa2358c3928721112a001c1568d6f1aca1aac34887590dbe22244488a7b109e30ec37985a909ca142460182f9067e0d341a7833918ba1e043d98531190223f2601c2ad0e4a0cfc19c825505ba32bc135804f180532c66058cb09acb001c6b18d6f0e4a0cfc19c88951aca1bcc2d48c7f057a24d26b7cd63112a13fc6b6c9711ad72d544814531981627dc08885310b8935a60be8290959b2b344df4d678fe220126b2c8f50e8a241a6b1c9ad1ac315dc6ae4d5f8de6230a6aec6f31301356e4968b5517f12f2612a8bc89887051c6214d59920e2d544ba4d519aa2263a531c25504d60b9c172805101da298a6abcc5d1aae11244fb4d519aa2257a5e4c2f91791355e38f8c5d0d5e355622789f69aa71f240dc4d518a0a26aa695c13d04d9346e28288be9a2f0d741af84850069342617e870b03a60b9262ec34f069a278a611c25b18b91f362cf8034800f001c47342e3913e22643e8851d0a36028c171846f1846) (ReplayFast.packedGroup 6 0x261c12a88ab18e21fdc3f888ad085219fc4b284b50db617a461d85370ef6313431c875b01460baa33fc55f19fe313c322867d0cfe1abc012848d01aa177a214c6f3130e1bc44d9848f08521abc3228c4f12ca12d429b85e90db5313e2af8c82960326840a38b010a162c546204c3b84aa0be404f82e90c72148a58ac015162a1bc415686df110e28bc5838973017e2fd258ac2ad0dbe221c5178b070a02315a539c50712c527ce2f185e513e502fe0908b14808b142c0228cbb017e29a64dd893d1ac60cfc5348c7c817f32ec05f8ce6808b29cc4d48045135522462c086f3130d01164d6850b19aa142c2b98255055a1b7c444888f10f2221c5178a7b187633e465f8d5d096a3404406889109de01b40228c59189d011625a825500a2028c0224d01901a160c3fb86f112e61a3462c87230146355c62684250a4133e615686df111229ec42c825519f2051c136804f19fe1bc45a3896099ff157c26e4cf99336318c4af4cd58b0213ec66a4cf38d1a1c8a66ac2ad0dbe222453d825519e633542af86f312fe33de0a38ca704d933ce6318cd58de62562646c4fb12c529ce5fe850b14e626b464689aa8a6f148c28d80a3013e14dc4f841e185ee050c11681b10c9a0782655c25505f233524f9c255116232fc13689f30ef5196e1e9865b1959323615686df110e28bc5838c4e94e726e44dd82ad14e60ce41a5890702420af41d6832514762e0425185de99170ab455b478199ce1e04646893b067e322a646c6df11261dcc6468caa8f0332ec12a89b912720cfc17986df1112221c53d87f1145e22c4572826b05ce0b945328723027a03b401c80b9040600b43c089e30ebe1f3c3d581b918e2029a673ccbb184224d4637c33f18fa31bc3924c219372325c49c4bfd8a1630845fe8753017e32ee15682a9127502fe05f8c8d1976334e36f89aa9977224c3b98cab98fa24d2646c573067e2fe467b833f0b021bcc4974c8b98860bcc097c807100a200c3ef87f1145e22c45b282e7025e0b9263ec2f31915318e2af87a898ab24ac41b895c817f09542da89b912720ab419f82f30dbe2224443889314f61fc4517877304d60b9c1728a650e460e0c05f80ed0406339a628c54f0f5130866108725115a22cc3b787731ac61d1c6228c4392760bcc6464c21867e24d45fec747135916fe2df83829517151432e8708950f151c43fc2ff0e19219617e82078cbe1c2a0c8c1ff040e0642408c1dd0e151f0e1e2845307dd142e28588e68f7b20444fb814517191ec628488da8ef30e6c63f46b38ab2136a31ac50312a914fe2f387628a6b013c270450b800e26ba25cc06509b912de0988d0089370954296851309ba0b9c0278d3688d71f7c13544238a92152c43d8c4c85c715242a58c4d09a21f5a0dac7830f9e0bec12a887e800f001c4c7412f94ca1c8c09e80ed0406005e4f1868d1aa5001e46481b505f604bc12a80070a6a005c6a182e30e96108c2a08b3711321fbc51782e70e4a299439180ed08d5108e6a1892b12b20aa46318cbb0e4a2a1c694857318a10b8e6a182fb05c615fc2be84230a822cdc44c8a2f0e4611ae12a88990fde0b9410182e7113e1f7c016878113c61f3c3d58cff097212dc053813d19a9108e171857b0ae6350c4ac8c51053e32ec69442e385f61c944558a4b166e1c2c2a08bc112c6192437e8960835f1814304861307d9005e382833f002e1d5c4958bf9058a140c494818f8c321ba200bc34b0e96005c2b9857b05ae063c628834b0ae615ec6ac825505f62cdc44f87df11321fbc450886510f21c7c0d782e30846197c11685bb0d65108e12a8b3711321fbc17d834f00a615f462e87a70aee014405382e9113e228443284230262132436d42e384de062c0a385bb0a061ad465541af84aa0bec2bb8a1704d622c465f813d00a2108a0c7c54118a10446545826a802f0bec16b8c55002e14cc44c8a2f0e42095444f88a3109e1f443f7833f069a0d3c36e8111096a140c23a82e30db6146c29f8cd3078218d400d8c2118b9044639087df067e0d341a7825512c62c1c348850a802f3154451884f113228bc39087ef113e1f7c3e1833f069a0d2c1a782fb04aa044400b801b02861f5c621895f00a2140c2358c5d0ed61e2c3d787a7104e1de43de85c5014e004424d82e9045a06bc0ba818e88d71a444d4411198aa228c4278899145e1c8412a82fb113e1f7c63e895f02220064029826f027a051c281846b19a63172235c82f102212dc36d8bfd09ad0446390825505f61f7c19f834d069e140c29f814704de014426486db19d21ec462e811108d6171229fccd30a7e32aa63ec54718f9334e3488cab933e2fb44a74c7d8a8a1504626869112c5315659b8c438a82257a43fca171a7a33ca29ac1b505f61c140978255000e131c29a875710fe15cc2bb857f0af6310c62a8cbb1956227c44c87df0fde09ac63e82e698ab0aa414f8cf898870cfc6ad487f898e0bec12a8c771a861c9445688ab18861f7c5258b370a5a32ac26e829b009e09bc0a386e90c1a24ca29ac12f036a001c29a874b10fe31542be857f0aee0bec12a85b7166e227c44c87df0fde28bc17382e50e461a4c346802d0f021f3c3d58cd3014e005c05c81b9027a09ba669c00100721f5c0dc4cb183161ad262ac57b0aee15cc12a89751ab20a7c6938d2490ff0d2c43f4a638dfa)) (q (ReplayFast.packedGroup 6 0x95417d8a1704d604f43bd87690f8e1e6c0dc80270f0a14e450143bb86720d2c1dd829b055a25dc63f890887770d3417d8255163209ac458804f077622b4455876f14961fc436f8b370e1614b45e4865d0c9206d429c87c087772c6439089ab05c71a4445882fb0dbe22245258b370e162f2432e8c4c80df142c022812f05f6095417182ad053e04841dd8725115a22ac52587f1166e1c2c43282e505ce197432480bd13ee1dec4d9879f0fea20cc25d80a101461b6c037813109d20efc3ad43bb85c60ab41dd87db0fc628bc4528721160e2cdc432869113661d843fa43bb869a0b8c156829f05360bec12a83c112ca12cc1dd88ad115622bc4198a4b0fe221e459b870b10ca109c2a585490c921a443b487830f561f3c268853904de095409e818b03721ad4174846701d213a21ddc4b304aa1c8458386910776013c028809b16ce00542048427113e20cc36d84e9077e11c2213cb3710ca109a1ddcc5d05f609543eb826f027a051c2138b37113e20bc36d84d7077617aa213c54b0a9231321e0c2e3055a0a6c17d82550b6a131c2138987078222ac4578a4b0fe221e459b870b10ca14ec29e86450cb21d843bd876913421a443e3879b0a1e09bc02b80011a75143e09d818b0c121ad41f4848f12a10f0625d834d069e1c8458386910f1620a41e0804f01360054204850e8783317417d82550fae09bc09e81470ec22cdc44f88990db61f442f583c10a351d8629d853d1899109e1568c73009e09bc09d81471342314421388ab14961c2c32286290c09109e58384218dfa26ca171c2fb04aa2c64135876105c61c9445688ab0ede292c36f8b3709a22592171c2e30976108445688ab0ede292c36f8b370a722592210c7210d22285c09e88b104aa0bec135885518ba109c36f8965197e014429c8c4d0ebe2cdc21086ad91321f4428d44278e421a4462e87c9160e0d341a7825505f609ac444888f1496203459b870b0bd60efc5e4853b0d5a352421342e3869a22c417d82e3115a22ac3b78a4b0fe21b7c59b870b12ca152c2a4864903690b8e3908691160e0d341a78a17027a22c412a82fb04d631745ab88890dbe259465f82e319722cdc3d688a496af095417d826b14961fc459b8bc919712c6617d87db0fc628bc45288930e4a1c845838b370e16219436f869113661974626853d0feb1bf44c3476185f60954135804f18e61d843928793915a1dbc669476184aa0bec1358a17027a22c42638761115a22ac3b78a4b0dbe2cdc3858987179214ec3bd87690f8e1e6c6a480568ec30d3450b813d1162095417d826b098e21543908b070d221d8425d8c5d0f2e1f240dc8a0305d21fcc3fa86db0f2617ac1e085229407028c04f80568ec3285c09e88b104aa0bec135898714061b7c5e4876094070d341a789870dbe317444487f1197104be4dc82ad025e25d43ee82ad05f60954135804f02422acc501890695670af464f49e785f609544f3826b009e02e605c84dc825f323409789e7855a1f72097c2ad05f632bc4cf825504d6013c280894f07d2138c05cc52d188d0116464804504aa142c5c58a69017226ec49e833f05e60aa4097465b88ee12b205cc9a90e7e1bcc55980b914f6201449a833f18f902e605c873f04aa26042c1858513ce2c6462a84b50cb60cfc179883718fa09ac403880300a21fa45178b3f0e461e84480465b84aa24cc0a3865b04da1e7c4f18c5d00a201c461d8b3f115a2d5c47a4b1984aa2c64179826b009e33fa58cc933163233fa4f3c5850b0622c412a89e712be12d449a833f05e631f45b28807100a200c09e86db0fe228bc1728c3b0e4618dc65b81b893cf095439f8bfd0dc502e612a85890b0e1604497833f05e60aa463e8807100a200c3ef87f1145e2d9413588b105ce30ec391813d0172279a375c74d02420b5c2ec85dd0dd6116420784790959335620683c307dd31ce2a784dc8f231e442c54b8b971631cc4d44c938bb2177c23d84ac98e724d4637c2a918dd2ff62af8c7297170114534850a968f051c5a34a698e9a2cea448cb07134d011602288c88f1f16643c0c595006919fe5748429952e2c1a0f0c4fb117d01160228cbb14d232ec12a8780825f04bc63e4045808a2ff44d489ad002a142c21485730cfe25444488b8b03c2259232dc14704aa22c465f826d13ee014432d8ce90a6f21743c741e192ee18e412a86f10de626cc4c3868d0b06161425a8537115a22ac45788b30fbe331436d87f110f2078465f85e90c9631344fb877f0ec6278c05181b305d514de346897713da14da5c5c55f149f04842ec49f390f21aba33fc015055a1b7c4438a2f0cfe293c4f9868d0e4627b45c5896f017e240262cc9490a0e25725c5c2ad0dbe22244318caf05be282a4f9c2ad0dbe293c4448a7b18b227cc28382ad0dbe222453d8c591715320e283895e93e7095453d8859129225040a3865b04da088c4f9880c98b30ab412a855f19ee324a527c2ad0dbe221c5178c570d1a27b45278c590a0e255c05f88f898b3250c05f88f6949f15cc5274c578ae6293c3788c4f929a141c4b04c3b869a2b563498722949f313c56a867d8cfa293a58ac3d115d119fe280867e9603048415e83ac8cff160437989448853142c58a895108522c0231cc29f0a6f02fc48444298de226cc58388b303c21bc44d9868d160e22bc43c864b0de6) (q (ReplayFast.packedGroup 6 0x226200bc0170552144a015c0bd1a69005e06582fb04aa00ac00b80cb036a1f6c09e41b5966e14e41e0413d81960eec59b402b805200ac2c18cfc826304ec59c40cb85f609542da80cb0262005e44f88990fbe1fbc5178a1711620b941738c3b0e4604f407680168263119c69c40cb8b0629945578d38816f143c101813105f608d444f87df113228bc3f788a110f2228c0da834d0dba16d4213865d0cbe192421084230b06317462687c900a602dc04f80ca884716d436e81b5046a227c450887911321fbc51784270cbe19743ef871f0ae6111c2c384230c71111e19f8a691ab510862b9852d0a721bac210442785f61f7c38f834d069e1abc53f8c5d0f0e20d42118581084e2e4443d818b195627da213c4930a19108e1a7834d0ed6212c3c5825505f61c7c2118c5d105e162c25986db0c5e111c21384d7198a17a40288762884f006c2f541b58e3e0d3436e82fb04aa16d411a889f114222643ef88790fde28bc65f8a1704d622c409e8051084e1abc32e8649189a160c0da4427869a0d3c53f8c5d0f0e31343af8835092633142868581197108d619f834b05f62cdc38585390c9208d4210c33f126e1bf449742358e9a109c5128a628263080c2878131067e0d2c38f857305f6095424d8421113e228444c87df10f228bc11a8581084e31cc2a7804f04de062c5c886b50c92123427387858e9a1752210c34b067e15cc17d85b5166e1c2c432852d0cba1924210853d084e139c375c74d149d139e19f86fd126d04c6287871f067e0d2c101857305f6095424d8131113e22643ef8a2f04d6013c63984270b0208d65348234884f24bc1df88fc82630d342b982fb04aa16d459b870b10ca197432484210a7a2f2405e87db0fde0ba4213858718ba1f240dc813109ce2c3224dc92b077e23e2213c42709da2d543758bf8884f28644b544219a6a160c62642038a1e109c24d842105f609543c2889f11321f7c3f78a2f142e09ac45882e505ce1c8c532813d00a203b4101878b005a1d8c3e78cd08f0b0bec12a8b370e1615242a58a270f0627dc43387850cca210c3ed87ef145e0b94173872314ca03b410189e28f0b095417187df198a09ac028878c85c71fcc45682e2893710844b182fb04aa16d424d889f11321f7c3f78a2f142e09ac45882e505ce1c8c532813d009e00e407682030f1600b43b18c730f9e26140dc85191985126e4b182fb166e126c69c450f8a1e31bc289cc350e9a24d2287c2fb04aa16d42138725115a22ac52587f1166e1c2c68482e505ce143c210c2a9053e1082287c0bd089e1e0c433877f0fbe0bec12a8843142e09ac332813d007218cc3b18c9b198a34d2213c34b067e10864838939077f1d3451241cb875a083405cc1eb049901be022850b00de02e41df85730396109c14f890908421604683442181720efc4c3850f113228bc391868d0841143e4c382fb0e1619242104427839602e417d8255084e160c2c28467113e22643ef87ef145e285c45882e518761c8c09e801688cf16142c182fb04aa2cdc43285130a7614f417389f70f5a278c4598c3a884f02e41df82fb04aa261c213889f11321f7c1e0826b12ca013c639442781720efc17d82550b6a2cdc3858d390cba152c1e088030fb6310c135804f0242109c076858901e20b9c4bb87f315661fa466c442785f6095467e878518f230ea1e0c2fb04aa1fbc51782e7187629940768cfa839702e41df8573069624241e08427113e2d543ef89770b0202e41df842711321fbc4508879113e0cfc49d81210696242438f857305f609544c38b5512ee161c287846709662c340e586af0cba197c31ccc4d196232aa0e5c4b318ba261c417834d069e09542da848d0bae15542a88025039618bc22385eb09ae33142f489fe8c5f0d341a78787104613e424c45eb8f4e095400c844709ae014465c80a702620ba2233c9650a9e119a287c52d08cf175c246846688e3196435744678dfa2de44d9442785f6109a1e0c0b9077e0bec1e087e3114a109e59b870b10ca192421089870b061d821e0c3bf067e24ec1a5890905f6095450b826b027a013c1e08899084e16040978976884f1fbc12a826b009e22c419f893b069624241a6834f130e31cc4b28cbf00a2048455989770b0e12cc62e8b0d1972179c3af43c191620d2c484857305f62cdc3858bc90cba31342c38d06877f0bec12a82ad0dbe22244438a4b14f61fc45178b370e1621941348c3b17921974324813d077e0b946758722877f2f2412a82fb0ef606d43e3851319b90b8e172862f0e4502e64dc82ad05f609542da82e301721f6c3f187ef145e229417282e70e462cdc10180ed0a2633f469c40b993720b8c15682fb0ae60954135804f0172258c27d897510720ab453582fb09f60ab412a826b00a21c8c53283bf166e227c3f48ce4877f0ab41ddc25505f6134413540b9855a02e2171c2ad0fba0cfc49c834b120e0ab417d825504d6013c171896302422acc27d897485c70ab412a82fb04d6013c1a5857318e626142c08d5880df01140378cbb184231bc58c893b0dbe221c517872505c61c82097c121156501be02282fb04aa142c097806f07761c9445688ab0fbe292c3f88b370e16219417282e70c8a197432c8649077e0ab414f89771342242431c812100f600545598a77009e261c1378539027628844b243bf817a) (ReplayFast.packedGroup 6 0x2e42623c3810e160816525880483f704642eb412d840a07ea092c12d024a09a20fdc1fb0701310e29c870c955722b45554c218462314a5fec30104d207541c04bcf8a822b7a5e5c7b502991db63b6880497170c141a28253053a22b445982818fbe1fa43b98269050206245bcc30507012d9e07b808296b31a543c340f186a60a0c078872496af1984656844b0e112d0e01c80a4840f0c2c1034b398c8a2c8258cc74116752c162a4870896030a6c2734ac784f20e2c13d4ab3876e10b2550c2d714291fee3b487fb061d2a4619e8cc094c70d3c5e540c1870e03041c04a3d8d2215f43904a2d82f60d7414b4a2786a22f3c3914a21868a0a0250cc4d504d927fe0a38b050dbd27ce03c812293e3178c2f2875a93cf0b6437348b1846220aa438c74d14f9212e04d809701ee048a41cc3d3079e27c241acb0d113120ce07d81229053052458148258ce219bc01247f585a21f76033827686570ca419580248faf227c38547d58786101a3dec4bb0db51eb63578a2d0dbd1e3607a85d68ed7057c30246eb860a0aa40a385ea8d830d141298b5913d118e62f0868d0be62c24317c85910e914de2f08537168d182e24c87bd104917ae42d87df0bea16a636b826887ab11041ea458b8a6e17ca298c6710cde09d413c80db0049144e185850f8cc61c2a286c5e504ae203224dc2b90521124e1648aa088cf1d2c689444789ba137c06f8a568847302450843c18bfa17fc23142e18ae617520bac2350a160b740ba870507820cbc3a782fb06960ce4170842308cd0b8622382350a160b740ba870507820cbc3a7834b06720b844804447846a142c16e81750e0a0f04197874f06960ce4223846785c22422223c2350a160b740ba870507820cbc3a7834b0672111c23380150a0e124c47b4467855a0b743828467065d111e15682350a160b740ba870507820cbc3a7834b0672111c00a89e70935139e090809a89370cbc47c8493857a04841d8809b03d6036c19a4447846a142c16e8705065e1d3c17d82550952111c44f87df142e09ac09d804f092623e415e81210762177c0f580df0669124e30783e909c6182c2b08682884b165454d43c187820cfc1a58339046a142c249893b0e9e1092249c2ad02ea0d341a78d0319d9119e58f84478a1608d43a784a9166e14b45f34423855a32ba1e0c33f126a08d4285874f02ea0d2c19c83c10846109436f8889084f292c53d8d3e884b2c04484442385362f5a1e0cb0111f10eee2508ac685f31bf421c852a85ef13c42428a9a8447121c54d4175846a142c111817484c30f2426d42238e9233c43a4834b144a240a0c6c5830e4105d619f834b067208d4285818d02ea26fc49d874304c2108c4844175867e0d2c19c82dd02ea088c485893d0e9e0b8609082bd076207ac19a80df01b6177c04d84a90029088e15682f1195e0cfc1118743126609861928a3b02422e0411bc4a70bbd088e38b82ad067e24d436f87430ce6221c5178a3b094e17542ef857307462d0c3904175855a0cfc1a5833902ea32bc2138743044624cc580890084470954156833f067224d43a186730e36131c223860f0dbe222453d82690276182456884670786141c27d857309da250a0bac33f06960ce421386ab06960d3419f82f7046e0ab412a81470dbe2224447888710b229ec3b8826d00a2088c130880d0f761f542f28174846f0d2c11b857305c22404379897f0b022d544b742e1855a2adc3a186730e3614b437882e105ee0be419f83390fee0f0425a85830a4210941dd8936884b160c3a182f705f20d341a78339088e183c62b842513f1111e3a186730e362e0412383af0ba21b4a1e0c5530e8624bc5c08121048e0eba11bc2ad0dbe1d0c17082f705f20cfc19c8889110e1fdc5178721046e14b42a9844312fe19cc1e04443896a14721e0c467125d08de38d86f30de219cc4bf899d096a1a542218c4c831b0cfc19c82350a1606344df896512761d0c2af84dd046e28ec2538be6846f1d0c38d823714e9063611a850b031a257c15682550782111c36f834b121615cc1568255111229ec135804f18e626242c08530888f0ab422343c1867e0d2c19c82f10ae6109c3a1855f19fe1764548871a831b0ab419f834b067208d4285818d195e0f044b388f9125625743a186730de2119c1928a3b1702129c2ef85d5073e0e8c14886cf0436122435444678e861c6c5c08247075e1744367868b14f10f06156833f06960ce411a82550a160b741e08447121624f43a78121057a0ec40f583350ac201942ef85d918fe31cc04a84a100ee16ca223c55f09ba013c69043c1867e0d2c19c84270abe0f02213c90b127a1d3c5804421848e1b3a0c6c2ad14ce06321e0c7430e3612e453a43bb884a313211bc0d5075e1b042ef418d855a1b7c4568721107e0b8417b82f9055a09544448a7b031a08dc62e8c4d0f2e110c26184c100ae34ac3af418d9112216419c834b067e0bc421388ad0e420bdc17c834f07820eec21085a9031a26b2210c34d069e1082213c96711f224ac211c743160110863b588710e421aac34c43c18e4208de34a8c90831b1d0c38d86f30ce625fa0bac175046e06321ddc55f0a9e262211ac0171191080e27d88c0836b049c0e781b8827b27cc45040b7918201be2c68b54808b04a40a64017808a142c037850f040602dc00b40cb947a))))) (q (q (q (ReplayFast.packedGroup 6 0x366c03d8c7f16ee38ce5608a8489270a6c009849312660a944808b111b3601ec08b817b158200d2249c0131596048403c8bdf00c6124c11e8243006a00941fe8595093e106422e85d68927004c565807502422f7c0318e33017e2404036871d034a05b424983a906220a2448d4e3382b60544012800f09460fec1ec84188927004c5658079017e2a1410c83fd093e0de420e8197092538c629c85209aab1b1435e81f494230c845084b7980ca00920ecc305100e227c4568b79070627a456f81d919da030c6aa4e2f87022a041344e2d8c3e0b0c3744e2b856a2b52714c179001d389e0f381c49c4b045c1b680770211388e0a882749a7b0564304476189422f9a0c6c889110e292c5178c3b1a7a1d84348818c8ec30d3c43287610f0e326269ec887145e30ec4448a4b10ca1c9453285850f0e278c69e8c9882570cec0954e2182f218a270fc5d70d871b0c2ec4e1d862a0c4c01242db84ea0b6c13d4e1b86ae0a4268ec8c1055e24b2215c72314ca10aa510c1df1a390976151825d02de288270cc6df14622d2270bc29b04f2306270ac05d09b9384e0ef87fa96230b045884e118ab6155c0124e0f84f205440074e0d81ae1f72705c2b71c03019c7004d1b8bc2346a3b5c2c118fd181e0af876b0c0e117c56a4e0989f625ea703c2a50dbd38164de8345127104ae152812a9c0717642ee8459095904ae09586de94e31d245384e018fba09e42118dff83de037c1994dfd83e607c413e4dfb80c637e616482769bef15045714df58aba15840124df38f2e1e7a6f8c3e90f52180c303888508c207c40124beb85aa2faa6dfc0fd1b7d37be33f88e89bdb16541fe84ec975f18745d74deb91da237c43685010242236c0098d049bd312a42eb4de7820e374260ac2f51885300e09085dc8257224c3b988870fca22243f88a4b05ea096c3e28d2910ca305417382e5089e02f4324877b025a04ac6014b438a42146c0768b429bcb18743694de386ca0d8c01a4de1848e0eca144c34b04b60a226efc1190bb1377628588d69bb705ec56b4dd996922abc6944dd7901a22ac3934dd596462b8a6e9c485150913a62c4872501de13a26e8c58f0069373e6948dcd955e27926e5ca2f0fa21c94390851b041211bc2154dc991ae096c46a4af3853a2bca6e3c8350e11371648d81471171370e14e82a9116d37064908659123536fe02580b09b7b19644728adf12652f065e0895b0a7225f26ddc07500d6026a6dcc3d110dd36de03c84ee9b6b05ec1484db38246035400980969b63101c6d7c41b083a115c1f94dad802606aa6d5c21b006936a604084ee90532f0438446eb8dd623220bac26302e9005e0c380168c73191c31c42358e3a08d2003c263000d194e32988288d4b033c01246a38d4600cc3524175830e05d200bc71d002d08d61318234800f1c7400346c1853a1b024ffc2ad13fd18ee2f0863a945b0aec51643d5876e0f5225bc1d3096d369e1598361052136961a58c149b4701fc6604da185a22fb258dc29d1635367e29987c48ca321e432847358e6a29f26cec72f0dc5366e03d82b7052936663068b629b2f0bd44584d958c2a35326c9c15f1b23019c6c7c2cd04f1363617d870a9b17057c6c4c2c704e9361e39a86e29b0b1d2c6324d83853e051c6568a3316c936060b2827a9aff019c13d47d7860a1bac3eb4d7d82f20a426bdc00900d535e6166806717bd35de00683f29aeb0f442a0886e860f0c1c385450f85fa143a6b9c74b14e135c659387229adf186c3744d6786921c926b2c64f0bc22bac2fa82f11ac704ec13a4d5f8a662b8a6adc13302c9356615786de914f1a344538b089aaf14cc5588d538aee2aa26a7c61f1a9b0b643744d4981860e0a6a2ca9b09e134fe129826a9a7b14f429d89f69a770c2469cc54b0e192ede1148bb6833f180c304819f0c5134de34983510e4534c60ac827a9a5719646894d2985ea1c2a692c307070111a623484730d5d348e3468b489a3f08c41c44a6d854a29b268ec1d90701066e14c819b0525346e32785f49a331984384486f8cb221ba689c5390e11342e42e88a113d5341e24b83d10d5e18bc2f94c278976309c6374d058136026402380829a07019c26e47d5883a1f5420f41c386ae0acc00f8d01019e035417783a90dfe082c0e182749a030acc13b4cfd84921b2a56ec14715ba20da31dc6470c753306660829490570cec12d882b1ace0b9256ac27904ea036c56a4cfb84ea33e618c831b004933de13c82750c0a181c06d845f15ab07cc01241fd83fa2b5264cc7090e1a197417f877a984b118406f80248983130464c40cd8a561c0407a80cd0161148e291851b01d602f461246018e361384300827a99e312a42ea4ccf999e16dc3864ccf914a1dcc6674ced8e46299462e81ff13c533ae254874f0bbd339e00e88690cc933962f785a899bb1b7c5038ae8976f08bc4fc43b9949620343848bd5077215142a08bb699b316043904cd381a202c2668c0d5075d331637786f506f128161508253140a1b7a536c34514d91c4618287109987050412b826c998331541494b9b85862e6a65fc61b143532e62c08c96996f16045834cb18e7e1b8a657c301029209c264fc5850e49326e08c83b098fb0eb41d486c50ea131e61a489f898df16043924c5d81ca039c3924c57857a01ec5444c55843205fa629c231060a) (ReplayFast.packedGroup 6 0x19c7884ee79dce14aa78bce9d1e2e3c663928ec59d8a22b278bc9550a0225ea5bcc88116f2268a78ac9a3136a19fc4dd4f13910217e4385891b05f62392788c6f316ea270448689c311e20bec502416b8e0205aa787c5731e1b3a744d7899b0e4a22b442d85f311022de64da86471375281e4e18a0716f13c2e4d489a70c7224d277acef30c3a27143a985d49de726ac74e8ef50bee21744478f031de6257a781c8c11ab224b25bcc8d31ab224fa0b5c1c502d617fc5bc86fd08713bde2858c1b12453bae75087248b43005c476416b838a3bac209840d001a0f241f983311d9200845bc8023001202c429586fd0b4205aa6fbce9d06720d744d78725115a22ac42d8a4b0bee246c4ce89a31266267c17a8bc482d715cc01a813b06721bcc74e8ef706e23c0c30f861902d629f43a689a9133617dc42b885d145e228444889c312d226dc6fb89989e133a744d58eff1de93c1e3a786ce9e0b14144c64f039d3a04ec4d58f0193363bfe2b985f710ae3bf651787251cf739ec4b44ef7843a15cc107813b06720d7477b816b0c3e277474e8ef51df217da77bce9d0de615cc09d81511dee186477c85f7123626744d189a51266267c77dc6491b9d3be6379885710ba28bc450872516ea270c5fb8d29127d3bde74e85730c461b3c3aa858d1dea17dc42b885d145e223c39288d3127e35644e04ef592ba25bc779c4fb13552ed642b885d145e223c39286df1381168600480b10a5600d4107821d0e5616442d086cf1de62ed40b54ef382a22a9c3114eeb801a0fc41f685ff08a62de65bc8ec9820e03fc2954b79806a2a1410a8138838b1c040e286f91d92105420683e907ca1bf4018803306f22de41ba4ee79dc2137272ac007124a22e448d8eb5123d2de601984dd1dce39542c78b791dd1395626e8ee709da2de47758ef30c452de60bc82bb1caa053c5bc4ef38c3a3bbc778c74f19e13bbe4d5850b122a13fc48c4ee79db201a40aa80249dc3033c0584ec980621c0401986f906f20dd40e28ec90bfe0fac76c8ee10b3e163c75d8ee38c2a3ba2770c6fd006200cc1bc837500123b847738ee31ddb1854775c3bf1dd3142c48e4ee38c52388477182bb052a021c26e4ee7806600c41ba860d1d7612843a785db019a0e6424186ce9dcb142c4924ee38c52388415d8e55827239540d24ee1806200cc770447f88fe13b2770cb5506f13b26018870100661be41ba800d00120f241f7802108a6115c058852b0dfa1bcc2b9859f0b1e122475d8ead07261d2c3734ec18a16235c4938dc51d81360e12a8a9e88670bec6c141c58e0200cc018800d1d9217fc0e2843308fe11dc24081af0df20dd476fc4ed138a3b762ea839b0bad3b6e15b82749dab26ac766c4fb12e13b1e04b809901aa01aa0e2cec90bfe1c040198031001a1be41bc83751d8e06bc15f80230dfa071409c828f0042184c30a801500123b3413a806b012d3b1e38086f91d8e3a5c76a4ed994223b5e15982749d9f00341f68e211d9d3b56018800d00121bf429586a3016200841f6840d0826122a769c00d001214ac058802107da3b4620684ec9d9f04e401181c49d8f1c04764800d0c1e0fb401880091d8d3b361c780989d931c040198031001a002419c83c907e60cc41f8802101621be41bc83751d921864634c6f90dfa1bcc512852b1d3a1d342b9859f1d3e22046348725115a22ac42d8a4b1d9717cc3848e959d2a2572764c70100620cc4004800d07e63b1e01080b11d2e14aa760cec11d3a3b1642d85f713353b0e75f8ec1915a1c9275fc85b13363af674e85f7115223a40a388ca9d7727444d54eb99366268445489be87270e5c1c986ce9d6f0b243ee4eb58c9e27fa503ca0717e539f673e89689d6717544e24eaf9d5e270a758c24b0eaa1b3a757c9c111a626945fb89ff11e13ab675589ac9c470b3c7114eab9d3a22044d489af11223aa64568ea790b63a962f9899a9d470b3c13a4ea1931e15ec4b84e9f9376270c4bc89b51346265c32385f3152e2bf274ecb6913353a6e4e389a09d3326f44d8899f0bc21c9454b85f29d2f167c2c789c49d2b15044c64e93859a09d2748c9bb138626d433f89a29d1f25744b489610cfe258a746c96f12ea2ba44b94e8b91be23b428088da9d13238c3d888ec83af075c69a4e878e121abc2248d349d0b03f402580829d0726b429c89809d03008401183349cff026c5dd801498071d3c6014e7d8a0a266273dc50509f626642c6897a9cf3057c163827c846f1d3c11b4e7788ae11742ef4e75847a1a761ae83b08d371a6c34e80349ce700945088e36963f0aac58f89ea9ce300bc01886a69cdf11745084e6d89521772735ca9b09d939a630886069ccf276c03384dd08ba2e0c1958e6582b609f2731c9db11f130c604f8c3098a719246294205840a31aa730c07b057a0a5a72fc2fb178939760bd82989cb7169c0bd82969cb308f40d24e57841e1b3a72ac243038934b61af8d2c9ca71ed43bf4b9184622e42728c0251c9f0fac26d4e4d895a175a725ca4b176139260f4824c9c8f37d426e4e4582b209e2526ca4d0f89390e13c827710760f045084e41802a026271fc16115aa182271ec2d302420252426c84d0b8938ee106824c96b31a5c5ac4e39857a2a2271bc06304ed124e36f84fb0a0a0a6c283896f131a252424988c7054e0abc48089331c6b)) (q (ReplayFast.packedGroup 6 0x18841ed8e159c2a003a03fc07f0ae60f247564dc59b8a235a03fc07f05f23be421c84771db901fe1ae82f906720f2403f8881057e3be426e83c50f86003c30f80471981220674e89ab18963bac456885b1dfe22042f989c69ba3247c48d8915123224842bd867e8b9737dc788874f16760be437c8dd106f2087478a8f11041e16346fb874f0d9e104c2e585730c4e083c19c83c9135614a414d83b31b02273c1508dea9e2f243415088f09ba33c446fb82f906ba374407f8df71e221d3c17c8cf10f863c5c2954f2f856620ea788cdf70df203fc17c816b1e5e0de4019821d041e3c5472183930d9e1d2c2b982f906f200cc2d889ab09ba3c4479dc40d07b63ce62788f37808e003a788ce9d041e0864019833907922a6c31384f1010e069409d8f110e4a22b442d85f7129214244c64f2f9bee1be407f82f902d60d7479787cd1e623a7462589ab13a2187479acd031caa21b2797cf2f1e631d2c5124f2f85f20ffc26e89e10a560f143e1800f00c23bba1ffc35d00ff13bc276803500fe0ffc0074df78df203fc17c833907920dd478a85731bee3a746818ef49e570b0c3734f1b89e201fc0074df785f21be41ba8f150ae6083c10e803306e20ce41e48f1b1bee186c3a48a831d8624944d1893d138623bc52f88d09d873b0c5ba4df781fe0be437c8375043a083c78a833906e200cc78d858d0ae608640b58df69e2f27846394df7879226ac294829b09ba0f2414a8047001e0f6c04386271bee3c5a78dce430b621b3c3aa86191536277217cc03105f13c5607f8033005e10e477cc52b13c2137275cc2cd04ed390e2098457095531a619781f481ff1c0407f416782ce07d25dac50312d927564ea8909053a24ea4eac9c913a91e1627d8507128514a65da8bf30e4a22b43b786df1d7103fe37987851e5a3c64198816b0df231a407f852910a200d42458e430c321a8a721c5290df203fc4f08e430d453b0628289189c8713b437c837506f2187401a848b0d72175477782b31c8531a637c878506620ce41e4852b020e0de41ba8ef91d82186463480349d831e1437c83310a56041c1ba837902d63be42b98f2d06720f241fa80350046163c2448ec11a153c264d189b50bc23a7a782c9a512d226dc4aa89c3137a26642f08d749d830afc19c874b0c361b3c0b2838d04ea3b0277cc1071d2e00d2777c6f90c3a3bba770c7450d9d27f67598725115a216c74684fb134226cc4fe89b89d6725ec27d89c09bef04ec0d24ba593823c6c4784a37872e37da4f0c0491dc11e1619c86f90de628dc5d2878513c137de1ca85de8f0b0f2478787849a173a744d78725115a22ac42d8a4b1dfe220476547859e5a3c641e484ed1e1a26bc3c28ea093c31be41b882191d3a1bcc796833106720f245ba89e10c3e3acc2b98ef90e4a22ac5258eff1a163b7c6fb82f116693bfe4d189b513fa26ea76fc8810e153ace2958d630baa175c37080cd00960a526b1c75715063ba24f0c3c90de61be474e802f06620ce4428852b0ae63be44cd85f3110226d44b389bb13c2254a5bac6f30df22dd45fbc9c3127e2fdc5f989df1a512e9651b8219043a1be4107802f00663cb419886190d9e21443a587490dc214ac1b8829500f616c251bcf1904321be41078f2d06720f246b186210c46105451b89ab1d6604ec0d2829b072e0e5436f85df110e3cc45178eeb174a1c92759ce9d067226ac76f85731e123bfc747858d1e0928de10c86230c423a7437986f9041e0ce41b88a371d6615cc77acef91a163c545f94eb38ea613b47594a37856a28dc0d2813b1dea01ec7844ef589da3bd26b1c6f3043a1be4107802f1e5a0ce41e486cf1356358c794835d1e0e3cbc2b98f310e4a22b442d876f1e663bdc795861d189d3cce4b38505132d3cae4548f2a9e631be473e4f2f8df23c64198852b10a218742768eee9e530f2437c86f313560cc43aa8ebd0c3a214429585730b1a3be44cd8c4f11523c064b384fb12f12fce5f989c29d7b26ac60f86df1112216453d899b1d7a2494477893d106e2342428c3f107ea002c4284d638df2358c7948f0106e13cb6209845707e93c066c086f9043a3a741078339079226ac780861d058e0fd413a845702763c1c77f8f2b9e0a2572780ce9d06720f243138413072609d409d8f009e531be46b183711b0200bc198852b1e4a187416383f104ee002c7704f25841e087478c8627082613b478389c49b03083c10e8a110722115c3674d638432087437986f9041e00bc198816b06720f241ae8f290042008c22b8f210d9e1d546c0852b1e4a163415a8d631e1136060588dbf009228dc6c04f298de61be419883c907e60fd400584130c3a1b3c3aa8f251e4f03342eb4f258df21bcc4d58a070ae63be4392858d115a22ac3f4876f14961b7c14d84931e473c0c79184fb12cd124e249895c9e47359478184fb12c13c86010802306653c6620683c307e105ae380816a9a1722046858725115a22ac42d8a4b0be61c2c499830511c9342e4d288f1137a24fc6858bf2838b05540fa416b838a0be401a8215150a05ac2ff81389dcf26bc3928a311ded0be608380ff05f105ae37e86f9042a0864017816b038a00241e484391dce04e409d89af0ae63a7419c8f189e3f08c44994f1d86ba0a2c3ab86e69e3726944db89bd121a0a8466e4f11867226942fb8ef906ba) (q (ReplayFast.packedGroup 6 0x358e03f845d19aa18e4276854f1d75284e03f845d19aa18e42ad86f909da156470884d90a9e14b41e48033005e08747218d6307b63aec5098eed0e961082509c3710246284c3128e9f8eae3caa509c61b1425358e03f86390a9e00cc721845d19aa1be42768e110ab214b41e483ef082a3a7c30c861f1ac60dc459d8371005e0e6c1cb8d049ac70d746b14e9f843a00bc74f83711d3a271c21083930736341274fc20f043a0ce41ae87550d9e220274bc03306f131265bc87091c2a227c402885b0be6246c4808933133e365c46349c796f23a5c4e385f310ba22843848c49132d38565bc8e149d2f26844df886f137118e637986389617091c770463980fe11741fa84151e5a14b41e486f90c72041c58580351d2e163c2cf86191dce3c22585c52d1de62c2a6a0c8c91e16266a585c9ad041e087401981070ae614b419c8b0b0b62171c3678b791d1e1c246a08eb2961715cc19c858d0ae2037406c85290536026a31cc3c900fe11741988f191e5a0fd437c852d09da2c2c79286190c3e3a743518ee70916268c4da89c31d3e26ec46880350c7203e449e874d0bb93c96276852d1d4e26ac72f899b0c9e3c5e4b084fb12e52c2e03f845d07ea0f242968b0b1de71864776c9ad1dcf2de472fce9d1cbd2c2e78c84ed16163a9e4b3897909f626fa585c07f1d3a0f242968b0b16f2397e3848ea7113d2c2e03f845d043a3c64107821507ea13b41e48f2d0df218743678f25135614b477987550276155401281f51616227c42d876f0dbe24d4157899b1152232a70ac85914961c2477f407f8dfa01fa211ccf904f501fe38086f300fd05ae49189b3137e26e472f88ec8163270478b86de80ff01fc05883e302d638521ffc2b3084609d21c8c91d04aa0bec1718d8c81631be4058807f0bfe0ffc306861507223ab617c89ae87230b2c13a839114f93a264d787251156292c697c98f135a2e7e386854112c228de5e2896293a7306c2d043ff8df20ffc058807f067234bc2b989d31d12163451b861713563a6439288ad0ede1b7c4e78785173d3a2677386171d123b7439288ad0ede26ac6c0c6df183b0a844814a37935e26ac60e872493a705ac03f80b10df20ffc69789d306f200cc2ff8d811dda104c1f38ead142216c451b82749ddb17fc31482c704ea28441f0800f00b62b1a756c5ff081a0f7400784f1008e2b1a6c0c6f913a60ffc1bc80b100fe17fc19c8d8104ea0a6c7564edd9382379e4aa8509133134be4e98379006610e42ff83390a5627845638d2f1dba379c30b8e6a9bcf3b443144d2f887214ac04e8611153f26ac60d88890fe2239c5b5891d153e26b21ffc0b106ba1be44e9807f0bfe0ffc3098f3b1a5e3bb46f38ee29ddb0afc13a8391167d34be15f85ff0a56278413c8eec87ff02c41ae89d307fe34bc6f389c48b43248c4e085a1119d0ffe058835d13a601fc1ff8f3d1dbb3b7430b8f3f93562f1e3c28bc712813b7631489c508263b7279ec60f1d761d3c2ea84a100693a6674c896887ff274c058816b07fd3cee22983c507d93c4676c82b308a609e44f0852a9a8b22244438a4b145e1c8c49389b7137a397c4784ba5942209ea058c6f313a61be41ba816b041e085403f85ff01620f8c1f5800f09ba018402f832f03ea0092145c785125502c6058857313a61be41ba837100fe17fc19c828b0c1a18543098ba51e22351478ac925138608d44774d459e2a351278ecf131e3713e44a54f159d321c9445987731e2613e44d489291222236c63588bc9e27245411a88de9e230ae413a82f11df6259c4bc84f912a53bee6a28e990e4a22ac525870b135219244a684f912e53a664aa84f912f535164b08913125625a477d8962974b08641b8858d1e3a28742e5428b816215cc37c807f06723a641458ba513561c94456876f0dbe307c30b8e8b0f0a0aac495428b8df205ac1b8807f051610341ee8f1a8517274c1ba803304320dc4145807b05290a2e1b8828b1a893a6637c80b102d6274c1ba820f04320dc403f85ff1d320adc13c829500b6021c00781a507ba3bf64d58c978ae639ec3c289131256325c45f4ec99c1225a2756c57313561b7c77e88869d33366c1b840b193a61be41ba8033087214ac37989e109ba02c26fbc9b70c9226f24e9c03108723b22058c6f906e201fc2ff816b06720dd40198219087214ac04e80b10016012c14a89d31bee06bc50e8ee30dc2115c2ea4df785360adc6f7cba513561b7c444876f0fe224d44738b0f03b22492587c255161d274e27a840d080102c61ba8033087214ac4f085ff001e033405883c307ba0f84068827b09da274c3068e4d1dc5274e1ba8033135637bc3a984ad0bb6274a6f7c9e106e21844509c01514252e9675989689427024c145809a8b97099c17cc8e7046a2472133c50b124d01fe380807e81ff0f6c75d407f8de603fc17c816b06721be46fb85cb00fe0de478a8ead0b1a099c3a686e705aa28dc209862484cf15cc5bc83c91d3237bc1ed800f1426099c5d24def879215cc5bc8e991dd6340c133ce910e4a22ac52588ad10b614a47898edf04ce37bc4724eeb92f6255428089c09d5b0be403f8379006616c475684dd1e760de401985b109ba15cc107821916f20ce41e4862515360b5427886e7010e0e443fa81a511ce04ec4d78725115a22ac42d8a4b0bf2246c6c689a29d5b) (ReplayFast.packedGroup 6 0x3ddc7ba8c1b05363414090889d135a22b442d87e91ee2124a503c9ab07923d442c9858f140e15cc75783e51efa1d3c675811f004a2ea42104f7d879214a46818c1e9d5f0f247a885930b1e281c2b983f31d5e3dee0908cea9d5f008c79085290536307c1488d5b04e92ea63458dab0e420a44456829b14cd14a629486df1eba3d5c4448859115226b2503ce9d006a2fcc42e88a1138626dc4e089a51d5e281c57582b30e9e09045d44f738df2114c436858d0b263d442b9807f07920fc47b986271bd73bac4e4c9ab1eea0a6c4e782a11a0637ac4e44f779eee3de649189a1136626fc484864f112a2a5c44b4f779eea340c60c4f758a521b7c75e888910b239527b9c58f0b26189c7b4c03502f60b041484f5f8b3e168c77bc8831ad300d46b4800e90db1be4229857300fe0f242928f69082a1034209861d1d3a21b47af89ab1ed63bdc36f8d03138a0a6c1f98f3309e2008470b80851ede31f4178899b1ee2215c42e8a2f11421c9448e8aeb069624127b8cc0711520a9c4654f6f913a3c84456827510b61fa409d85f70925385e36f829b1d3a15cc04d827710660e941d186cf0d161c84456885b0fd2385c2494f5f93823abc6818e7a90db3a7429289dd18963d7c4364f698a4a15cc1e483ef07e23b743138ebb0b3e10047b489ab1ed61b7c14d84dd1a0613c40428e8118fa3db64e489d511a93dae444888710b228bc4d68e550e493da63b58eba9e57244428489189d7b24941a5890a9cab301c1a58e5496cf026c41e8b67012d277e4d289b713862fcc4ef8ae288a7114c37c8ebd08ba2b3c7a88cd51e5613b46258e9d10da3d965088eb69d7b114c37c8ebd0e9e3d9479ac4130ba93af675e8f690c3a3b4474e8c4b1e6a26aa7b4c7c307de14ac0108dbf09de3aea72ace551235301e60389009cab22a448f4c07920a301c44b486d90da142c72a89229ecf01840074ebd87e23a6e76889c488a71be403f84531ea20f2474d8f67081a104c30e85d70baa1ae43628ebd038f0fcc19880230a56033424580f5001200d40c081c7043d3d9e7a88f658f860fbc1f884571e513d6e48d891f1b8a17842fb4f298a56175c07a8ef89d370f2474d84130c3a175c2ea8f291d7b340c75e4f5792360cfc4994f299d3618741e48b7507e60cc4010852b1b7e03d414982b71e52232448e817511cd3a6e3e183ef0a5600847ab445387922dd47ad84531eca187474e89ab135a39544368f5f0a5a3a6c5674f659eb63aea705ce9d0be6301c7a688a90e0e2e2448f445380fe382c795802108a611747b1c52b1b7e066a705cf5b07922dd474e89ab1caa21b47af845d1c162b3a7b0c925067e24f27afcd0313893d7648f833f126d3d6e76887c307de008422e8f598a5636fc2774f579b7e066c3134f55828e23ba7a9c2410d9d3d462a78ace9d37136474e8f4d113e216c3b78e9b1c2f22a42fb89b30276385c36f4f4f8a0a26427a6cd630e1a2b8c5b9407f8e0201fa7a5c9a90d1a269a7a4c58f09153d1e3e684ec9e8b183430c83ee842b085410781f49e8713ec4d04f418be6217442c88a110ea1ac44dd8ae313613cf647b850911fd3cae308861d07dd3326664896e9e4b195434b89f89e3b2414324890680ff1bf403f4f138a16246448884fd12293c2e27d8f129de73b9c2d08eed89f639e6789897a82cf2bec48a407f80fe14940b34b6d8a162db22b8c5550049149e4a98509132d0e2e2c6837187fe15c20b3c1670bfe01fc22e83c907160f0c1ee83e30df21bcc73c85270c2a0dc42768ee71e3a3a621b8c52d0c720dc415c8edb04f20bc45aa804f1dda3bbe38689ac9ddb227c417895f09ae12cc4b84e798716059c1f183dd078618342934ac792ca25dc27c89508c73284416482748a4f13b479f43ff81ba037c13d438b82ce17fc03f845d0a4e153c26c85590df218e473c838b06e22b1c771438b8bfe3b8c1ff838a9cf3153c1f48e791d2e10046344e9780623a5a73ccb551d7518e637c807f0a4e13640b3854f0bfe18443068ee90c722b1c1b846398a9e3ba422e83ff0a9e15641f4863918d313b475d4639880200c423c86389627284473c452782ce17fc03f845d15a206bc20a840d0826185c30786f90a4e154c500452788ba149c1b88b1301ba15c41ca8ead072f284413a4395872a0e5c2ee4b1386e22b1c756452788ba149c06e8571004a31a476c806b008e04845894c698ea6177407c83750432085410781f5065e016c09c800e8a4f13b4351845d138a15540128c6906ba0d7c2934ee7922625a411a88dc8a4f149c245803498d31d4c2ee80f906ea3b8410a820f18d13b8615b827882cf1bf40b3404d809a003a72bc2fb05ea23626b1c91b0f8a24ca0b3c1670a4a01fa50eca1104f918e61ba87550727087472b41678df201fc31c855909b2153c22e852d07920e4c0b386190c3e34041c582cb1427284413b438b86e21d5c54141678726284c03f845d0c721be42ac8e110a9e14b41e483ef001a3bb40e4861b18aa2874123874b0dce29f41c58166943b0dd41b88103143a3406285891f123624943278e5e872701fc22e8cd50c721be427685590a9e0ce41e488810c72358c20984150df201fc22e8cd509da15642a78c4b1426136430e8e9d13563954770886d142234041bc80310d520e4c13b4d0188ba3bbc5088d009dc30dd408180f90125)))) (q (q (ReplayFast.packedGroup 6 0x37ba0d1c39f13c214ac2c78efd056600d41208f071b562ffc79b8296815f01f437e86f908a601fc05782db0346196c1f589c708721d4423f86511356379c51b86df05361374032802504860ec404284f109de34be2428400946f3d2c4438a2f0e46274e481834b123919464e98f150a16223c48f89111232249c328892088ff271c1f585ff146e18a221cc58d1df211fc21c49c79a5e340c74589c713553a2e7a58e8a9a5f34bc4e047cd80ce31ca32dc1a305b617fc79d83ed0042196c3148f130ea23b744d58f271d020b4c1d5823d0f9a3d62793c2c71d6209d42b982f11c4e22ac5258f33189e2e7c5e289929e2716347ac4ed5923a363447346518c921942767cbc5120d3ac679d8f588cb7115c79d85ff1e42196c76e8f4b135627347b686df1d17221c5178e29970e3ddc39149cd84ea0a6c36f8887145e22742b98eaf0a55196e3a9858d0ba9068e16d85ff0cb6068c1f589cd1dd63d2c4d589cf1d7628dc714857314f2390e15088e69c533be421c84771b1304842eb4a37942236220d1c65b05b60fb422b89cd1dd627144d58c4f05a6048468285d7034615cc1d48e2705e222ac52589ad0f0a28da713cbf51f2e247a4e6c2db0c51196e16d89cd07d63aec77589ab1e961d4c26e865b0ae629e40338f6c8cb7175432d8ef8939b3bac4d58f4b0ea60fb44e284571e4217542b989cd14f134be49389bd1f06270a16dc5ff0c2e26bc7a589ab1c4e0b6c6978f7d1da215cc53c829b04ea3062697c58d1da10b6e7138617135626b43a98e2905b6274c5188f8485b7389c3a98e2907d226bc2ff8ed10ae60b6c44e829b115609d45258d2e9c53163479a4a078242281a713c3e91ad33b544af40af8dfa1be4229807f015e35a4314807b033535a61f48ed11ebe0a6c16d44039e9629e216dc57309263d2c53c89aa815f1be403e86fd08a617fc03f80af05b6100c6b48e2909b935a63a98f691d76163c77c84771f192ea614d8a788807100c3518f3b07da115c5d48d691e923aea6b4c2bb1e7235a25d4c0211dd63d2c7908f891d1626ac5d485731ec52ea653c82ab153f24b427d892a8f1b248411a88ea83af19245e28b410d1a1ac435780c90892075a361c91f046a23a216dc0af0c51012e025800e815f1be403e84530bfe01fc20983e90c2e0f9c0578ed91de502be3a989c50baa177c2c78ef31dc2021415b805b17520a5a03ec6fd08a600c421c80f500fa183c2008a3f1d9e00bc229807d0c221be437e8031087203d43078401147e17fc3c686c30d5202bc29585931c863ac43aa86cf03d60b6c78940af805e060c04e80af001e04e471382db153e337e66f8bf91239337e66f89269d9f3aec2c9874f1bbd1b0e0178611006210e407a807f053205fc004860f1d76164c06686c30b263c9a3c6c031087203d42008a3f07da115c3c68ecf1d753c7e49289190a82244a767c74f01551e36017802300621aa475885930f1a14aa63bcc77123901f637e8031087203d437c845300fe01f41f583e9095a100451f8ecf1e3e3aea767c75301563aea07ac10501e93b061a2890e80fb00c421c807d0c2e10041f684571d9e3c7c7604ecf8ea602ac760c9c50b4613d407ac0fd0a5501f603e86288157164c7ca852a80fb01f40188439005e17fc20983e703063dcc78f87511efa02ac2d189c4815714ac05580af01ea009400783af03c604e203ec02f0bfe3b0430b8ecf001e01f40cd4ec19f3218a42ff841307ce3c7c76c8ec09f333dcc3144f97960e24827b9c753081a3dcc4e285a309d92bee1578a6a82cf2bec5a4816712313e1660f850b1232235c49388f3121e3e141828345199d3e5607a85da9f270bec4f688d49f2301947234f8f923215ec48a4f8d89ba177c048805d010a0a5c7c5ce21001d3e2615a82749f0f07ac19a482b846220aa7c2c89d124e26f47c1c93f025624327bec3e90c2e0f9c5088ec19dce142c76085a09e7300d40398a2c9e3f164c0fd4eb385ca03ac0534d1f926a347c4644e9185d20b9c10081b88f130c1448740d181a21e220ccc1990751374620985d699a3036c6684d2f85e234ba229c6f308a530ce78f88c693fb096c406467f9d6627f4619834b1236247c33f892098672404482867f120d114e37e8452974f15044c74a01986624724e3cf6d0dbd220632c8d8c88a7114c03f83c91efa1be4440852d08ba3d444ef8cd51d3a3d2c4e38e1511562e9a440ca01098e1be45bc83c90a2222042da86211d3a37442b98e91135e3d2c39088ad115622bc42d8a4b1c2a21e42f9870b1236267c06482fd1d0d37462098f829897056c13a488194021be41e48621081a0f9426e888109da168c2cf8f39006a05dc0328025029e06ec09c45298a5226aa440c881189637441a5833f126a240c714c19b15ae011c7144f43952e3952500c6f907e23a7478c8b79079228047c285730b1a3a3c7598f4b0e4222b442d8e8d0be63d0a7c2cf2d1f073cd42eb81210ea528065008f818ae63a3c4d58f7f8a0a263a1cfc27904f63c841d0839f0bbd3df631184538dfa114a7bbc90f068a23ca7b9c5931e693dc617d82e895f724fc4968afb12613abe4f0827a9b932dac6e44ba9801e05f401a4a0785920262229c6f308a521b61a588f8892739ec4e044538df201fc1e484530ae621b47a885930b1a3dcc20a84130c3a281c4d589af1ed6) (ReplayFast.packedGroup 6 0x3a7473d8f4b0e4222b4455885b14963b7c77f4e8b9826222442c8e9d1336239c2fb8147119113d63a784f49cf726944db8af91385395e7a587209c0b1a8439c8f529bdf00941f289c49b9b25cc280894c9b7f167c2c78eba9b1f24141a2893694b72c1c3468a5a9ab706fc09c4c979e962c8a624cf5511a1301e702890697ff1d3c2ea4bf5926a0d1448144398872258a5f9c30517890186380806097d30c4475b4bbf94963b7a57ccaf911512ed64d989371ab2232a5d4cecd12bd2e9e4a5850112e12d764b38a4d8a0e254a4e7c50112e920f64e7890880c31bcc03041af89ee25c2030c06100fa06bc37c883d0c3629347744ad18e962cea555c9ad0a163afc48c890f11e62aac48a4a4d9e8a2d7479087f4907b018403e81af02ce1be403f83c9107a1f0c1f7802108ba29347408ad10c4a0b5426e86fd16263d642d1859f006a100411e84f116eb02141d44b13935e26b47508eaa95a31d5c4f38624949b0fbc22e8d02907b018437c807d0c3e3ba456881af07ca01f430f81670596284441e8a4d09b2384413e8155001d2b4603e861f0df2018477486f900c21d5c03e861f02ce0f245418a4d0a5a26b437e8e9d1891293668181ae93a7389c36188ad10b63d6c44b823511c910ce37e8b7480c301f40d78c7302ce3d440308f450e92115c2ef825181221b9a030c07d035e31cc0b38f510df20f2412887c307de189422b8f290ae601840e3874d177d071e37e89af1d3a071a030c06110e2003c7908e2287e3269449389c3137a234c47884331219094637c807d0c3e3ab40d781671ea2340a0d7c1af00fa059c1f8861f0c32274a0e3cc771de906be03e816707e2187c30c83f3159e1be403f81af079226bc21e8023038e094437e8b791d3a26b47a58a4d1dbe1c2478f8e9501920bf42f98857145e2fd4391898f0afa3132526c89f1132216c5178c07143b27b448e425185960cc41e48a55093603d46ad8f1118fe09d42b982f10dfa3c244d48edf113e226442d8a2f11222fca0e3c75715061bf474e89ad12be05b462441af80fa059c1f8861f0c323c6479686f900fe21c41e483f3035e26bc01182510dfa1a8c4d681c70ae63c3c441cf431c4d071e56781c70bad06be01182b9093621c46ad8f2104e9059e379807d0c1a17fc37c81af07d6220c26c81670a9e3b8a0b3c167059628720b3c54f0a5a1d5c54186e705361bf40b3852509de01b451bc9af123a3d2c5c388ad0fd2308c4814167935a26bc7a581671156292c1974883910601f430a860d13a71be475649cd85960e5a4e3c4ad006211ec77c48839a0606be03e85ff0df201fc0d786fd1106250e30a860d1d59220e01086131e762b4430a860d0bfe271c165827511060bc443889af12863d642b989d31d11250e00a894291070b2c63f8882938f3c84045494385962a9c1d28d0501ea0262441c87108fd10ce32c84328c73266c4648935106e239a293c9350676240a23fcbe912862ed44ab445382da257a21cc9bb0a82264a0b6cba71359022e168827480fb1bcc37c807d08ba114c2ff808b0c1e184456884d902da26aa1c5cdcd0f8905b62a78ebb0ab605b45d282898a163caa0b6c52d02da142c23f89251112292c21c416d8a5a09ec13c82f105361b7c4448a4b1ddd022e04589aa81631f145578b4881171be403e845d0a5a114c2ff807f07162b44314855b09b238442a787511d7618e41218b13138e0bc4293862904861c3444f88990fd21dbc51786df05360ec444180b11e56022c2b98a00811713bc036808b034a05b41448902910739844418f8a938f0b4c1d546399b1e11fc4448a4b087226b223fc6df05363db403d8b55106602521c5c45d0a5a17fc20683e90c2e11fc1c584ed0b1a3ba21c5c38b1da111fe780847f015e1e2431c8a9e8f1329340d140af815e244a0d1c6df055e068a23fceed1dcd10e638683ed9cae1e2446b432f8e1a1c245b9864912421f1449c41a383c2230203ec6f300f902be27d891480fb1be422986fd00fa02bc307861103460cbc1f684391a063ba21f6c9ab1dd6340c60d88890ede292c48e89ad134e240c473834b07210cbe0d18453015e184430786f9065e26ac23f8f3b07da00843c985731eb11e4e48188c914020a9c3c9447f87da00844e08e7b1d610cbe22980af0c1e3aec22980af0c221be40d1860f13560fb422b8f3b00fa01fc1978e8108fe26bc4d5891d1832325c5fc852b013a37ba197c6f908a602bc30781a3135e0fb422b807d00fe0cbc3a785d50ae6163c01a824109eb3c1c3458a7905362f62197c3ed1e7617fc79089cc83471be422980af0c22183c03e86fd0bfe01fc0d1832f087213d4363c50b1e56248a27ac6f908a602bc3078611034601fc2ff807d1a060cbe1f6832f0b1a3ba463f82b31e423b6a197c3ed00423cec769852b1b7e13d414c8401006605fa0d1c453015e183c03e807f03463aec681832f0e9e0af409085df0d8e0ec2197c32f0bfe1374032805d1802003c32d817d026e00d46aa84a10b1e175232dc29101120a62328c911067e24a20d1c453015e183c0d18eba85b73dfc4af41a388a602bc30783ed08ae3cec37c861100fa17fc03f81a31d020b6c23fc74f0baa15cc2c78e9913561d3c01a82411e0e0eac3458ba885b73a6479d89ab183e1b7c4438a2f05b615cc1cfcc770e490b6e295809d18ee)) (q (ReplayFast.packedGroup 6 0x136422e852d0792183430d8f45001a1bf43808d0105a220ea03ec0ab019a117403e806104a3335427640ff929a14244c8406187c6018203ec0ab0a9e1c0407f807c83af183430c83f4838f2db4773419b94e6253a0cccc83129503d660282a71e79033629280ab80fe018400583c50786066437e86f3038e14ac38086f90156075c066825101ea3b444d78ea1178503d637c83c910a23c1407a8a3f0c4a066c75085ca84a30f0c1e2800b0bfe0f74128852901ea28fc23f40cd8df21c0429580cd0bae104c22b84ad1e5a00c42ff86150a523ab20ebc0ab078a1be4380800b019a0f0c1e483e307b613b41ef8b13138e175a055c3c50df20034380852b07860f2430686190c36075c42883f51e5a00bc07a802302fe28fc0b28299135e02ac1f88f2101162aaa1f8c61b0e9613d2055c7490155075e30d860d078a1be40068701001603341e183c909da387c56884331df200bc07a817f0532340c55541c78df21c04249857300c21bf40cc83c300fe0f246248033005e071c0eb85b107e213c44d7807b1e1a220c4d645cb9e0a172c4418d0a8b972de45fb89ba87e317fc1f08251139a0fc415c8c7e87e326bc4d6891d17f23a2417a893484a318542e541d7838e15cc1e4858d04a20fc430f857315ae1d34512887103ad0fc65bc83c9173d09460e38c490bfe0f741f08615002a16342b98e99005e26b4128893505f20fc415c827505e2247419f8efa87e32a9c37085cd1a0909464e68942838f312401780330ae60f0c1e483e307b6071c2d884dd09e218944f3875713c20b5411e8b7483af2de44e983f0838f312401983db07be12b41f184c70ae60f2428885b504a21b843a684331cae26b40e388ad115622bc42d8a4b10f23b7c5b98d6503ae267a128c2510bbd31262b98c4918fa2f0c2cf85a3006931f662483c307920f8c58985a31e8d31262c7859300692fde4da895312ce268c6838996978726bc1e48e57115a22ac42d8a4b135a2f0c5bc8e9d1d952f0e1ee847e973f3a7474c8ea91cad248e491889711d12b5e6a089ae93c30bc473d4923912e32b446544938de6124a3c9c241075d124e03086fd0e02124c0cc86190c3618342b9800d07921e4c49183f500463c840b286f9135e022c1cf850b115a216c7ad492383321bf424987010f26186c306857307921be46818bf7135a3afc456839e8f27186c3a587930df21b9c16582668f271c7427ac6e705963ba2249c6f30dfa066438086f90b1a1d2430d86190c1a15cc1e4849304a21b9c09084331e120b1442b82d1135a3954761425184a21372249c7490c1a15cc24987490b6a18341e48511098e2cec219839f115a22ac52587f10c1a266c42d8e9d0c3617cc2fb81dd09ea2a0c4d68e0b1e9a198401544f593363afc62444939e5a177a0ccc06100fe124c27a81990f2606641e18c688333002c1e280cd1ba218841e2870100160f0c1f086f30df214ac06681990cff00c4726419999a6278427681990ea617620ccc62903323a1471e41998576066456b44f580c2124c27a867f0f270f6c74d467f878a1c041e187930a5619fc4f084dd10a11e4e1e286f90e0214ac1e1800b0bfe184436385290cff03d451f8eba8a53334c75744f580c2002c1e28493019a387a145c1a30515124e379870100c201fc1e4849309ea14a431083db0df21bf47c0452989ea1bf437c85730792163c2c685930a520f6c74783c90dfa1be474e86231ed219fa294c62109eb1bf437c85730bfe0f741f183e109ea26bc4d58ebb1e96395c53c88ad11560a6c3b78a4b1e6631fc6c0890311ce0a9413a82f114222e7c49844f587ba3bfa249c6fd0df21c042b9806107921e4c27a892307b618747748493086626ac294839f13360a6c45688ab10b61dbc5258f331aca2ed2249c3c90df21bf43c9861d1dd20f6c1ec8413082a0f0c03f8a11138a168c2788c7d13ba124c77485731ef226b47b580850236385a491c4f500c21c0437c86fd0f2601fc49183c91dba15cc74e89ab0a520e7c14d88ad0ede274463f8f6d1a063dbc1fa49238792248c5e14c1d854e23e25e1c6fd0df23b742b986271d7636fc2d180351bb63de44e4cee31785248e1e486fd0df23b742b983c30c4e3aec2cf85a3006a376c7bc8f7509ba13c468180851dea0bc460e8ed289eb018438086f90dfa1e4c2b983c90b1a13d41ed861d1ef610cc4cd89ab0a520e7c745829b115a22ac42d876f14963c8a27ac6f90b1a018438086fd0f2601fc1e484f508663cfc2c78593006a16342b986270a52272414d8db489eb01842c78593006a1be438086fd0f2615cc03f83c90482248c79686271ed226bc27a8f789247163c2c980350b1a1bf437c85730792189c6ed8dea8f2715cc03f85ff07ba0f8c1f086111dfe3aec2498f0f073e22ac5258793124626fc4b2893b132a15043e24793873e22b43b787930dbe0a6c63f4f0f93561e4c76c8ee89e1328bc1cf8e989dff16345d389aa97ef2fdc4934c7d8ae63bfc63e8ef50c3a0b247744eff8e9e163c1d78efd848200d277ac62704920ebc1d4874f05360aec76e8f751ef1341e2f0868d1a0d3bbe5fa87249d571c947558b07180d3bb6484834512753b8e2828507128d3b6e28388f69da723944778af911d127664ec82a5054e22ea758c47b09121b3a755c9371552241274ac4fb12d12b3656689709cf7) (q (ReplayFast.packedGroup 6 0x2c5c03043539a7631e209fc9a706a602dc31388c9133604fc2fe84cf194917f644488ab1ab21b7c392893505360a9c19c890318fe17f45d444cf90b2292c4548ae30792133c236c9db12bd04fe4cd8e9d0a2211b4444813f194911b62b986df054e240c5aa8ba90f9a3a8209fc64f0ae6216452588631a3622a45718aeb03b604fc296844b01921e0c00e877b0f9e207c2368a090c821a5c5ac81b70afe0bd44c78ef1126911b62368ab2910721645258d648bfb3adc4ed8a1108be01822e7c1211cd9172e53d86390ae31bd448e45298e8633c21a9c6f306a5124e03084da86a726b405b89a71d3a23244738eb513350b8e2548c028517051c68d40b7935e02dc4d54197856638d2066c3fb001d02de37986fd1282033405b81970c2e0a2c163815f0346182413a8687184a116c26d89c91dfe15c2145c1970c2e02dc37987010dfa25041a9828b0926343426d428b939201bc5e3419792821bcc38080b70dfa220c06689d30566068c2e580cd0de61c0405b86fd110625044e98629032e0b8c14585731cae22ac2948a4b16822ea44af858d02d914a678b89610b1a3d3a171c2b31e6638d4780428b8dfa1c044e9828b16aa17f2145cb5513c1065e4b189df0a0a01bc4c940b78dfa1c044a080cd0c22183c05b86f3032e0acc0d1852909b627240b3858d178d068e0118e3e82cf1d3c29485d90baa047c2538024816f1bcc38086fd016e26b2066c6f30e021bf44a08167019a068c30b815f0c120b8c7a5828b12690b8e7158f211f110a2e71488ad0ede381c17f41a392821c0437e89d313b6068c495850509f624c4037892c83471c0437e828b0dbe068c15788bf0a0a01bc462428b9e9602be4438a2f015d03360b386f30e021bf44a086110c1e065c14586090cee1a0c2e780cc851705842e580cd85c624d437987010dfa0a2c48e8c771112221c4498a4b145e1dcc4af8a65135a23244d382f51a5234ec1578657019a0e0a171c19f05c6271e495850712510b8e5a488ad0ede0a2e36f828b055e01bc602419f8e0224720cbc2e31359059e37987010dfa25040b386110c2e3d2c1a989c7032e191449a8b49115a22ac3b78a4b0dbe34a415588ee832f185c30889410c12067c0cb8291067220ec558cab11159059e37987010dfa220c0b3860f016e3d82563c913169224aa558c76f11ce226c49a4aab924227b44834a738a9615243bd4a3f85ea2e42512c073001d27866288ba893bf32344ba45fd93b62712298c5fd0a61274e48e89d30dbe240c15388c893a73d2c4e6c887145e27b448149c79222140448a806f1e550d4e2888353128e3d2c4448887149628bc4d68f9313da3b3c48249478dbe271c2848507128e136c2a788e3054223fa4e3c8db054223da4a3c8dd054223e21a9cf4b124a2444490891f11ae23cc280864905421b7c3d68a791a8a125c247835306a21e42441c6291e2a220c48e850b18a201bc77949438a0e22f22e7c0690b9d07262c6854f03911e2617d825505c90e4646d850111bd0b8e17186df05fe0a9c45e8c050a0e1f3445f42ff91ee141c73142e391121dbc525891d134e240c12d834b05fe0b8c38542ff934e221c517890313da096c46482a70fca03c45ac88890fe2292c1a58d0905fe0e443bd87890a9214b4681895e928317ec0304391934e240c32a825b01e227b45ac877a816f220c05b88d711b6142c280806f11bd02de44183910dbe0ab445e8c050a0202da1c8c8890ede292c1c8891c9107306c444876f1496247447383919192269c0ba839090a31b7c41eca3110773d2c39147899112292c38489ac8d8f3bb44e046bb92a625042a089468d6b1a84120821e8c6b1a7c36745d195621c8a2e7ce1109c117361fd83c68b97384426d45718baa0e942eb452b859239ca294ce11139214962a8857089eb0d643c9449386fa27421efc16108450f164a58509131d0e56030837d8a9e136a0ebc9690c6a26620b3cc1f18261dbc0b341c98242387a0b3c93511ce07644d640cd98ba3c92055c1ef066d01fe250839480c31bcc37c80cd00c202ac22e807f07ea059c768861f03ae0f2438086fd0a5a072474e89df1c2a22ac72b8ea110e20be20e4cb791d3a26bc7a58e1511561c8c7b08f57126a3d747a0837d15f1059e030807f015611741fa80cd0a5a0f2437e8ed102ce26ac5bc8e5f1e01059e03080ab08ba01fc1fa80cd1da2271403f8061015614b422e80cd07ea3b4430e81671e5a300a0b3c70107bd01fe37986f900fe02ac22e806103ae1c042ff86fd02ce273430a8eac82cf14b44d789ad065e3d2c44c8a2f126a02be5a4891c80ff0184055807f0aa627143808167019a13d203fc70102ce0f741e183c500c20334055845d0a5a01fc37c86fd039218a435184ed1dd627144d58ea71e96155405780b1004a2a7c121812105a60ec41d485cf05e2122c56d883d1bb60dc65bb803483931be437e80610e02059c1ee85ff019a02ac03f86110a5a13d41ef8015001a002c22e83710aaa00940e482f11422124c035889f0ede2b1c58086de8393091c3a783af03ea17440e48217084113d61e184ec86e311741b886c689271c34753443394fe1ad21f8c6bb0bb90f7e75389ab015e1e2454f429991d22b7c49b407d89f6257a030c6f90156153c2ac80cd08ba0f2403e806119aa13b437e8b1280fb01f4055854f0ab2) (ReplayFast.packedGroup 6 0x2a0648e89ad135e3a841c58934947f118422c86d2914f103c371464b950218e2247c8e50c8e23a2207c6f3081d11b632388a6881f1be4037848f123a26bc20789410c2a0df4236800711cd11b6207806f091e25041be898f18ea11b44d689af123a26a437e89a71e961924595890309b60ae42ab8e3f1c21103e23689ad135e123c4d4891d00de266c32c8d19131e192c47382351b1a187c450894b10f2125c20786ae8c9711b4685848f8df226b44af891d08da01bc4d7848f11ce1bf44d3864b13520bec5e2889f10b62c5411a861f1295192e4cd86150469123e23689ad135e24744d4806f0dfa269c7a5864915e2123c30a8a3e891f01bc48e846d135226bc4d686fd134e3d2c324895f13363a7457e861f059e252c44183d110ea22ac57c886f0c961abc06482fd091e31343914afd80de247423689a9135e26b437e89a71e962bc43248a3f919228fc438893495e326b4324895f131e2bc444c8a2f13da2bf46b64d398a06252a692c1af131d34661be80610dfa1a02686c78d1379342e37e868100c2276a683c17f093534061688063023a39fa669c1e903d609ea09ec13d0e1111b637e846c96cf13e44b8485380ce0b445b3446d80de186c30686191d3a214c3a586bd00c22474464899b134e252c4d689350c9e0bd456e8af911ce0f44236485380de183430d891d1192266c4d389ad0c9e1b9c14d8aa711ce0bec429486d90da244a65ecf1b12bd323614f88ec9907058430449e1926e0a94482444b88962782241c48709060f1c0074c7d85e6348263cce0718d323e427d88fa98b703e4081809898b3358c384870d1b82196417a893894270b1c5094b539352266c2298b5298a3090c1d44c498d420d8c396416d92be05b458b4c0588be136a519c31914652fe6350803497ef0ab4421436f806200cc34f836f0e592f0e08f85da96270b4c1d846b586c61ad235dc9530d762c4a5d0c075001d01be37c806e96eb30bc62d4b1f91ba13ec46f4a53926a0aac4734a098a0a258a448c063174118861668063023a2f7a037c6f300dd0ee65aa8d9b18fe167c2d18a84827f292c3858265077102de6fe8e1080df26bc05b899b00de26ac09f8413931e13fc4b843078a5a340a09fc0b7027e188c4d5830700de18844d4889111ce104c36f82a112062d5403d859f0b4628b401a48918ae62d544d6898f11ce240c2be857f05421b7c4458889110e15142a38a4b145e144c69b89f88c430b6c0cfc9db1a0639bc75b406f816e266c2da8307027e02dc4d586210a2226a44d6865900de067c4b8889111ce13ec2078721115622bc52588790e121c2c28980c91d0d224605b813f060e18844d589ad13521964037819f0f9b25c43e6807c882726a44438a2f0dfa22420cfc58d135a26a4090840f164a1c8429688af0bae21e424686ae80df15cc0378413175101be4d689a90cb215cc4d689a9024201bc481840f033e22ac4578a4b10f21c24357852d091a175a0cfc9ed033d104e2a781210bae104c1be417782ee39622dcc6fd1dbd103e37e8f4a860f04fc05b89ab0c42188c2078b1f133626a44d68935131e16e418386df1c0e13fc14d82ab120625c452988e6860f19644448887149628bc18387090e4228f439285450a8e1a4c63c45b9931e26b42b98ea10b72381c6b545b98cb222244478a4b10f20c1c38485b90a8a1abc3498a0894a7019c0098a52963f3544207c13f016e26ac20787cd163d103e4d5840f0b1a2ea258fc9a9133626b44738753963e24d2207c13f0ea602dc4d586211352266c4d6895f126a2dd4296840f17512dd644582a509f6240c037897096e7035406b8276881f103c2ea4b5d807a015a519c1bf02aa35524a3c50712a904fe09f89ae8f8717dc5198b1a8ebb041c65e46bf84aa2c32344c67b064a1c6a292ce1d06b20eba266c85914f6133440644cf858e056c0d2413f8de604fa1fac50712910bfe17982ab0701072648a825511bd059e48c825511c504fe4d580b7133626b409f861d02ce1bf45d387011296269c48e864f1b9e24d4283850912be07244c74167935602dc4cd89ad02ce1bf405b813f05fe0fd470884db00c2117c34443f5816e3a742b9813f0c3a008c1fa806119aa133c3e186450d7e217445087090a5a1c047948c6887eb15cc30e89db09b6153c4a38eba85ff2224525870105fe269c3278ed485ff22245258859134e193c6b282c7123a34a449a4167816e04fc30e8c590dfa02dc2b9813f0c3a059c35e86bf16ba27242ea85250aa20fd43808b7282cf02dc37e8573027e18740308b7502ce1d745ae41678dbe2f1c4e4816700de3db417f8e07138d2e7e283892a8ebb3a744af888910b22e7c327875c973f141c4a64b758e022d745b9c9c90ae62e7c5b9888911ce292c5ba8d8d12392e7e12280230ae62e7c5e38b5505fe381c49a874f14222db25cfce9d12be222442c8b910ebb1d744a54b918c9e269a5bac64f189d2dce5e3894796aa251a5b6c2d302420eca58bc91d0f8a24d2589c9110f8a24a2580cbf50e4504fe09f89aa86a70d1c1a94adb85660a420e2c1c10389103e20784ec90ff152c43f43078cc60c1a56bc2b307fa0fec6968ef6941315f42bf89e313ee151c184870c93c3113c2f949d391261dcc4448a4b06123524386413f8dfa04fa115c22b1a49207e1868d388bfb151468c44cf8792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99642c8d1b0282194c52585e115c62bac2258265061a20343bf84c11a693aee23e84890bb93ad61f488849d5f037c26e4eab85963022754cd95002a383603482d11c1a026a753c4b51315209e263802a8edb0c14118876d07010a06182834515be076414088a48f73245c2bb8918829712640a587b9104d3a860f681f3075d3a7e0b086049d37195432b877e960b197458247d984661f644134b13822a2c4a62fcc5f00a9326649a894b18422322539c86514e6326274ccb8702660612747c0a705d119360af8e92845f08bc32686b09d1728340ae802493af0a944eb40d787560ec470e8a1103e6035c19a4e898d7e221a743c2470d9539fe1d78091075539ee3418b4a847f0b04009823e9ceb22246094e6f93aa272c4764bb385a62eca72fce5f12390e964da85e113450e861d083a51a09091636c82e6835709140ad81aa9cdb055c3024e6780ce09f2731c2cd0c0d397e47382fb135939761d68f87076139661b58e5c977f2efc4444e55821e0e0a726c4971c7d044618281109c7f26a4091cb611191035609180d501b2137205bcd0300ce0b4405b82d113b601843744e3d8c722472629cc53134d38d65b981229c631fa45734e2b927a0d144854e259c4a258a666cccd13493896346896099c7338c4cc4a1585a2285255dc4790bb9103e70e83ac82db1a2c6b8402b82da00ac2c68701081d1a1e55d8934866f1a1c19b4e1f975a1c922c8c1eb0da500ae0b686dd0e0200ac2c88e1590e2239a6fec9e70c4a1b8a14cc64905312e2e62e838295773d2c55d411184a60a74088416d8df21c04207857302da1bf45c58d731c2a1bcc4af898f16f237f270ac16d15322e2a6fec9ad0a8226bc64bcc970e112e2e376898e96eb0b545dd48f3830a06a21dcc07b058a373c63f423f847e075e0bd81a882db1c042078573077223cc3798b75154a18640eb889d1156292c0b689ac91e71c04207857307722dd43798b7f1dca099c2858ddd1bfa22e44798b8b11392dfe30d8d4c96eb30fc1dc8b7516fe385270bc2c31775384636986c90422092a5bac2c31add0ee61dc87011dd22dd455343b99a9e0ee235dc28318463b02264c4c904d50ee64d786f30e02103c2b983b912be263c77788ab1496140c35d4b5396a626b2376cd3912bd0ee661f86f30eae384470b807b058a0ee427884110dd9385e7088e15802a0ee461f4e118de63a7a5bfc07b058a1ba45bf83b89c17189437443b9877201ec1628da31d8d37f6285890e9bf7376c4d34deb8a0625326edc9a91192191c5844dd9853a0a8c45a448f891e23aa573c29d15cd374648089050c8e241a593cb271ddd0cde0f98336958701ec5614dcf950a0a5243ec87d0e450446088870c8dcb1d2c3724a9985ae2fb233ac67515311a1e010801f0d0d370600f8161141936fe67c8cfb04ee058403180249a331824030860488ff33bc23f4229868208a41c34cd18ee60e1a650c2c5031d30f61298dc6956b0ecc10783ac8b232474207859111ce30f43798935135a34643a4860d156930f649a8ca51336103c2c889af0ae6373c32786fd134d2fbe0d581a7041a06125ccc64918ea04f2167c2cf17752dd63798756805736fc5f78b75123a16442c785930056257c4b88f1b135e1d341318c3d0a9708d40fbc2d5173100ae37986d70b22163c2c985b50ae614440158035135e24d44d681f718ee0e2c6e787250a92152c4558a4b0fe234243c487830f9e12da5bacdbf17de16442c785930ae6257c4b8891d135e12cc61788ab194232944af89710966098c61e891d05f626bc12a8b0d113230bc45589a91b1a2dd4386881f040e1c942278691189930f63a68a4902420b5c6b9861b002a341404d809900e600d4035824106ba3342615c615149100ae12a892b12d2259c179838b067e373c4f2844f1156292c3f8802a97df36fc61586f904c6142c23f80130c3e303c2d8810501f62fba58dc29d163609ac0a08c3c9b7f103c4d54db5848605745c34dad822e17625f0c4a917c11df634b877c9933219464c4da38012368a6c0c5b5000d35b61908dfa9ad70b347334d65896a38c20e1c31b0385358e38e8eaa82eb1c740ba4d5597da39fa00bc263002d0ee615b83b8899f090c2674b0b8cf62c2a6a4c2551ee135162ce8e249a830aec73a4cf78b2e2d52344c7450d11312639c8c48984b0d746ed49d584c62752564c2b315912ace2208ab297c707cc6124b8785a636b2579c0391d21103e379840e946f0cfc5a4862d161d229e74e880c8d871b4c5f184aa88a709ac35f87da881f103c45384530df2292437186e909de1d2414d806d0d860ae437e8a368d87229c5aa88a708a613bc036840f0dc61d243748a490df21bf46e482d9135e3c5468686c315e6192448788d70d8223ca579cf4b126a2e1c4738dd9115a2bcc78e4c6595e2057c0d581a7047a061257ec15f1f112bc60ac8cf6914f229c5788c3e955f2abc5e248a7935a247449a8c6515fa229c68cc6fd1a1726bc4d389a91e9619246ec4c65881e2a9461586f9081e35342854b2b85b22fb257ec40f15012bc63a6840f18c92a0639986e2914f1d24453402b9a1200ac17344538df22bc457e845315012bf616582d51dd1114e14d89ad135e114c63b8b1714962d541688dc919c2240a579c7e915e511ae23581d89503114c5404af983de0092578c40f0dd1) (ReplayFast.packedGroup 6 0xc4019837497831cfc4d64b258aee2c920e7ce5109ba131402fc05f001d03b661d8a6519e60b9c17280ed039e2f044f14ecb860a24d2683c6ff1cad330615c8cc1005e040c6834ec1802a03e275fc5330d5a2ec25e1c74f178507ee2cc81fa9ca337d47284a578c0a180c0b08a569d3301a42b084dc9d2707c40b24aab955626f272dc1051a0938d61ad803498b7316c5424e318d1a26e2245c2c7181228442454e2392f225ec48a8975031a25aa707ce1d06b60eba700c9690a72262a6f7c9650a72261a068c3ad076203447c34dd183c609326e7c2b718fd371e26d84dd07ca01a40124db38e6e165c3964db18a1224c26c7ca2f0fca327644a8c9d18451de600987789af3183c6f84d698ce62a8a1b7c36f153535460338cfe98cb12d46e34c5189be117406f856c80eb0fec03a4c4b9a06276c22e8e009623004c5aa807b162203ec6d94c078e4208243924bef85920c8c1d64a5d85a629725e0c7c90ebe028c7484a938c2e2a4a5c9c4970a6604f2580c90d19b223ea1b6c36d00690dde019837694b70ae413b4a4397061372509c659176127ce4a48647129919562a486550e1123ce521850a90e70504260880c909b1484222870890670aac0ec47f5965e14b411b47798952187420e46d18492187436841a9868a0a7412981a88e57019408e80928e27279c374861b0ead093e26f845d09b9069622b845d0bb505a60b4824f034901d600982cd00f201d4765800e8d770b4470680670d46025c04d874113e503e61688b1d18fe03e471a41f78e9a07da359c94106f91a8e70680b713b6340c22e856c8ca725b44bc853312d517365178d5287f317341fc89568b9b0fe45c945b1927a14e449545ab8b3213ba267c5970ba912ce1628b5518fe01ec4ee848506e6373a24eccf907ca276a235caa9068a38c4456437f91fe15dc47e4297900628bc40387e9113a327435d419d9a9a279c39f87410e5e11ac30a861f0dc235ac1bf807b16aa277417b8485110a1acc41985af163a0dcc0ce829686ff1cfc3a0872f093a2e0c26d84dd05ee0194036802508be018437889af09660dfc2d844b39e961fa44568b0086ff3d2c2d585cd096621cc5178d630b6e0dfa24ec72f0e7e1d0424e84f109da01b42b986f1135e3d2c6b188ad115e1fa443c85ab0b621734259c4b31266239426789008b9b238c49884cf11fd16c6603893911d62b9c48344b389662bd22d5c8db125223dc267c34515cd12ce24786471ba2363c5738936893b008c66a849c86ff1c84391837f126215dc497437f868a301c6c788fd11ee374447f8577092e296c1bf884c893b1c4c26d448b9896009217bc2f709dd11de01881051cd511ae30d843b8e7a1b8a203c77916390e9e0b08024874319cc5a54397828e19642f54331978226244cb852f12cd0a3e3958e5a83af143412b86650bd220320d4c30508d505de3fa80670e320cac1f284e2819b0b4c0098e990351020e0418bb300260b4c04b805b1596019c0eb828f022a05dc61f80cd09e50a3e0eb8083157200cc0418bb3022a0b4c009828f0c3e38b45f883a1074e388c479428f8106004c169809700ce2b2c4e241d78106004c169809700ce2b2c0eb8c0f0c3e35420ebc0831766045400982d3012e016c565818502ee033400980831766045456581d682ef05440bb803483af13c40c2c5ab0df216c2041c40700ea0a3c0eb800f07f613b4041861f00de101c23b828f00ea075c00783fb0dde0c8c03c807b0026061401a85af047a1d1c5b64185806611ec0c28419099e0f64012428f851e0cc4203807900ea11dc03d82d300260e5c21d823d043206942678151004a003c1ec84370b9910ee37f8378872f0d8c01a83fd09650cc614780830c3e101c30b819f00f201d430e82d300261a0421d800f072e05447968f19066205dc01a84b312be26ac351848b0b2a3dfa21dc477080e01ec0cf80830c3e01bc30b8013001a0fec21d841907b22844012815b099e08540c2447785a6018c08d8bde88773cb41e3845108ee10ea147c40700f201d41698013051e0e5c1fd8419093a11441e3449d85a612745ef811b1d7d12761698063010a31421cbc00f02a205dc01a83fd083212741cb428f880e01e403d807505a6004c14780850236194c01a8ebf07b2003c0a881768ca700cc707800d07b206142678024851f101c0cf80830c2e3c6430f807905a6004c5ef806318a20f6479b815102ee00d44af89ab1efe165414744b38b4a13b2203c4070837019c26f8d0308ba284a203c0830c3e35a21fcc4b5096625aa147c4a308322b3c2eb41d782a20c8c749408385a6004c041803100f201dc08a8c651af2075c0068db083af020c169811517be004c031803100f21f5403b8bef02b600942518d79146a2712041c2d30026020c5ef8ec10242046c51a81d7006a0ff41fc84790ca6107c004807317de056c6f741d79d820b4c009823d170e06a40a8817b080e01d4066408385a6004c033805b00c602147658f37051e106c1fc83fb006a020c11e81d69d9700340a88af1158a00d432983fd1b5d0a3e79b83d914220094121828e98a328446288024851f3b0c0d483a9051e0612761c033005e08f40d48a8507513b06169801317be107420d811b08ae3afe5088e650049101e0c28033005e101a329c00f0106069e0a88179034d101e203800b0105)) (q (ReplayFast.packedGroup 6 0x12b423c8b94852f266c4a589ad12be35d44c7429184fe0a5a133c2a90ed9089e36e817481533904037406b8abe14a2007c0a9001d016602c800e80bb0174007405b80b6003a024c049001d002e005806a8167002c0594009801202ca106c5b1125d071e0328561157903ce6ca866d135a199c37e86f701e61bfc11381c7041a19142598e7904ce16044708235122d099e1f68bad073d089e41280f3044e0afc44285fb0dd1089e0798cef12be199c00a80f30cda1bdc41282271296047458e8b66844f2cfc3ab811b163a11fa0e3c6f7135d03ce63a86f7041a19c4412866f0cce03cc4d7811f0e9a239c11a891d1c3a0b5c76940f38cda26b437b80f30dfa0834322850b135e071c39288ab1496263c5d88980838f1bf437f87b881e7199c113801501e60ce463a86f7041a19c4412866f02360b5c13381c7075a036c2738ee8838f1d340e3426785ae38741d4824d04160bbc3528d54844f2a6463a40f3874631d437b866d0dfa083441280b50cde199c3228d970dfe099c4d688011142226443c8a2f14020dfc079871f05220d2c555887b044e24626cbc74d0ac2324e08f8c9298eb19b437b86450dfa08345c786ff19bd2e3e4d68935135e240c47388b58d820c140368e1f0e2315cc2778b14850326a438889ad050223c44c588d3121a24fc4b4829f11690a064d68935050223f446a88b711f2370c45a4281926a376447382531192083c14048b19c56270a388cbf5135d14c648188c9126a22c448e448391ce24d463a8711171e38fa1d1c6131be1083637b820c859f2b344c7420d8dfe20941068eab041a209433686671d321d5c37185fb11090a4646285771185083633686fd0cce1914167820d0a621ba2106c2cb057226b4106820f9d06257a106c709114a24d43b989a9123a240c6cb88c8834b0ecc10783ac832b0ce41d640ad815a003a023ce4914220c7c1488a8d0746083471d859d1afa065439681a50dee39c46d58483008e09e2724c2910756083413a81951c91296600f867d02ba2962107c20f1c91368e03d82c5002a368c07c8ec687730ee4594c59516a92be6706802490a7019c16880151c1a276c594885307d61f7457c827896532ca45534ee180ce3b82771c6fd13092c962998b249d971be439989850a66264a596c2a316593a9e37f8f4a893b12743ee4a0f8546094c5074bdd8dfe26c2176c2ed04e900a601380290d312bfe25d85e115fd283e0a38a0e95ff094c0a38afe965b0c141298b2c96530b4468186bb0ba62ca254aca9504d1283e0ec830517b91d6e19083a88af3203c40a87c70f0e1d6c00e8a0f0af2130c23a4b998df226bc01586e90d66263c015894109b6269c3068f4b0a5a1bcc30689ad173226a2720c37d0c493536033884a994b32fc1bec02b0de61a046a6861f00c21be4379837d131e2de465284db0a5a1c244508879135e2de47a5894b15ea26a271ccbf51d96387a6f0c6e30dd20b543ab4d159a2a17e26a1c2190305343e1298ae785520a021cbc2a913d60c141cb889e91730d2c6a148b58a721db23d1c805190d1d964c689910c8e264a39ec8eb116a239221dc73d167e1cf459d876512be2b9c3f987650876257c37986190c36005445c8853162a1e8a3f9c6ef135d1d9658c87648ac7158c51d47658dde10ec30c894b0eca1cf455347658e7a2cfc37987a313021d944d787c38b0225c23b2c8b90876186c37989810f46239c4cd8903126a23244d78bf504a60f4437a81470b0a24745578e3d05e61fcc3ed87c305ce1f942f180a30ec933564c084b512bd15ae011801f0ad61a22573c43b11721cf455386e70f4615cc27784ed0112137426f856719a921b6436896894bf1bbc4d247a39172266c21d861b0dde239c49a88c9135e1bd452f891c8ecb0d14272825d15ce1d943d18070806300c401786a8981b0d941d74b779d4e25a258ac9710b022602557c7df1c7922e6306843a916b236c58a88dc8ceb04843a783b2871b183c33a41e384820d8c1d8416d82da307c60c829b071a22e4285836103c50e360b688c5183e306414d83571a1d0d7e52587f70e1a1474178809d05dd078e63f8c0c82db22d460f829b183205b43a388d10e9e233439d88d3046a22e41af8c7f1182048403982f10e021bfc46188cb155e32da039c3a9071a007c0f182ef0e022ddc71c8073016505b609088b502da0d7c1d883ad06be1d860f5838d9c760a421afc36106ae234c11a88b882db048434e876102da37d412383b307622f8c1af803509423ac42ee416d82421d84101816d117d080e6f08b8082db048434e8e41006a12843b0852d116a23440b683ad06720d841ab88d311722cdc44c8a2f0e4a15cc601416d91a2048434e8e41006a12843b0852d05e22f8c101833906c20e34469816d1e0d39061af820398fe080a3b0c1210d3a1d8401a8077024233ac7204de1864a378234ec2410d39084610880349adb04843a282c906460ecc6b6824714ea2e047714ee58b022792328c94f129a1944679467f96f619fc1ba4aef8abe2bba771c3231dbb1d1c38d4ed58e5e31b26a3c0631a8d0f8630183e1004916762cd859c9da70eb41d9820f049916762ce803499873b443ab4caf8dd21b9c30c87568ebf32bc1368cc304e2096418188388d5b1ab4384437780620dda1e6c75f079a27da757c0651d5d3b4616b86e89d9f) (q (ReplayFast.packedGroup 6 0x8144c786f909ee0c1456f8397114222944cd88790ee614c46778e4d129514c637d85308c3f043c37444f7931e14cc4c0410f9e9626bc377810e8907051c11882f31c5d0d0e497853312790a5e1688e0d1a99043e0878f4b135a26a44a582970c2a00544d786f9040a0d0c4c789a713021924299848316e20b447548d4c86873d2c59e89ae852f043c4d48f4b0c4a02a414b82d516be26ba14bcf4b135a252c74e89af1336260449a820505b2263c14b85330dce21bc1e484fd12e2137c4ed804f11ce0444481807b028b0a3c5aa410f9352269c3098b79135a3d2c30f868f135e266c46486f9040a26044c78a13113e2284452885b10f21dcc1458d1b11ce04ec0a284f712061cd44648935054608c45b083431816043c1848d1e89ef081415c827909ee25c439a8b7c89ef13dc770895e8ba7221c5178a1d135d174649a890317ea283a2e4c8ff1332338c4f645ab8d1a18ea2b4c30b102216a226cc501129d111e03d8da916aa28b43c043d186c20af4090887b0ec20eb21dcc323034a09d219bc50112510cce13c8161088e09da13dc05700022bca128c6910b0629e20f3c29b1a06137426289cb15860172079cb8306522e0c0b0827b170605842b4867d09b21822055c3971191024e343809184c222aa045c093154e0b44552808b1a06276c03385d30b8e15746aa82508117024c553873f05a229a44d4820501563654680801500560cdc48e83b9135e26b414c80f30122022c0ac81611742009421b81e70d1624d432188c912060bd40d6882a83cf26b471488ab14962a82045c9a914d2024c553873f01563654680802b002a0cdc10283b919be26bc4d6829901e6022c178833302c232d40f38f3b0c861a2c1078d7087730b4403d8a551b363b3c62d4337954e1cfc16889a9040a0cdc03d8090866f00ac37f89ad053326bc10780ed97ea3d2c14c85d0815702ac0498aa5154e1cfc53482050c4a19ec48189af126a2f044cd8345005626a432c820f1d4e1742055c205135e24740498aa70e7e2a94312867b1206096c4af802b14d226a449a894b067e2f0417a80ab13362604550820f07a219642f285e311322c9c68a8a2f0fde03b2055c99b041e36e2049c08d01261cfc6fe4093935a02341028a6911ce024c4818da90771024e4d489af126a0a7404980aa850324d4055c253068a349c4f440938cb2266a046c9a91b2a02341128cb11492081475687010dfe26bc19b8bf5171d02366ca80151352023439f874d0dc2024403d8205012626bc10286b311ce24d448189ad1d5a0d1448b88b481270814015828081232afc277408d9b2a005410286e716762cfc0468a7709de16ac27885730b2a2a6c2008035001a1ccc049811d0122172426f80ab0c1227ec0f7871b0501245e37f8337935a0a6632489a6815719f41404093967e26a410280930bbe14b406e80b30016157c6fa8ead037a02ac3228c75066e2e3c19c82ee8157182405586ff05de26b44d78d63067222ac5c78a4b05311cce256845b004627ea046c6e7011a1ccc2b98a148e67239c1028b3b167e01b4373829b1206094c4d78eef115a1fa45fa8282840b245c3998b3f143626a455386e705ae2a0430a8b410df624745f088c90a4e239c1028c358dde26b25f0c73318692d0637b89a695bb14f43bf4abb8b2e28562768abb1c05245e50a8916955719646944aa19302257c60a8934922f1bec48e899b15022aac4738aa1126a1bbc4d686f7122e2e4474e861b15ba232256cc6f71d392aae37786f715562a0430c87330dce0a6c56c899b1d3a2de446488e70df6051c2fa885f0fc6397c1344ad98df637243998b3e840b08145f94ac595b212b2470c9ad13521c144d3820f1681212e01588dd1a262382424c23511b1098642c8a4b0be60984384415197220544480884b1ae623d40c782d9116e0b443eb8848909705444808b9115a223d45bf8853116e1f5c46a4151858a3cc4374818f0c36005442588e7126a2e444cd87d71191025e1668d4c80eb0fec1fe801300ea025c04c805b022e05445628034834f004c0d384a917c2107c1e1805b144a025a6d4c5991b512e2e1a48b8a9c570adc3ee4de58e9e09242548de497a714f45e94dc39bea293a31ac4a10e7218d25c8cb91133536ae37d891c8957091c6fa445988b212aa6cbc3e509bd212e0338b3f1c1a1d244254d858e9e28441d683ab023e35d612380249acf167439640fd9ace03f40044d67809603f40594ae18e762b82606c11918192fc66018e050b392f0e150825301e120ce1a28832946328c46374bad8b0a359a59ac1210e9e297250cc305188517c62f88a1894c32cd42fc45878b0e29825cac3391b9d286e3068a1a96b3042c58e4b318eae2cfa130c52d04c12c4617b84de95a718346c24abd8c2632c2555c73317e1245e3998dfc899b0504266850c90f70484598475d88e607fc3c3467b9b362d540bd878e8cd30d8415d83aa843b0924254861d0da21b4c33486730cf629d45698bc3023e12243ae83af043a00d232acd3b0caa1dec1a98b590e450d1e34983470e45200650989208f7f0b0458847b984b2014413644cd8daa1b64266476d8f7e05ca352cce90bea17cc0a083cc8cdb209452b447f80ca19f430183eb07c611fc01245298e762f9a273ccff0abe0194262867d1ca211fe736805c88f31374262805c86ff) (ReplayFast.packedGroup 6 0xb9c2cb8a410672133c2ec8db3094203dc5fc472d94960bec3868d8d089e083c2da86f900c21fc453d82550e5a37bc1558ae504d62f240ee84cb10851cb652582fb0e1a14b41078737098e1cb42cb8a410bb2021426e472d841e16d437c80610e5a292c17d870d1b1a113c3f88a7b05562b945e481dd108734d4260877e8e5b261c25d897687e3257429c897e8733083c37c80610fe229ec52582fb04aa0e6437b8b91130626741f8870f142e14ec29e81490efe13044534399841e018453d82fb073204ec5b286f707e31cdc090826313660ab4150816d120a0d8452e4399841e1cdc1f8836506c600d42ce863509420e642ee43f1841e1cdc4218c490e5a1a7c01a86050e6e04641f84843841e165c2ce8e050952018437b8dcd13650dc61b08c490e5a1a7c1b846538fe231c431988428983145426081271a910d0e3f88bc504f5083e17d8a4b041e28ac4c7420f8e0a1be452582fb0e1a0184608897d041e0a6c15082ab11fa0d0c1b08c7f09fe194a107c6f914960bec3868a7b04aa09ac0278705041d210e61882e8905729ec17d825505562b94672887280c301840988a4b1b1a1d2e37b8b9088cf0774729804480c301844d7413194f6292c23386e9053636340988a1688cf018452582fb0c1a26bc470870d040a119c7658bc50dee2e12233c06111c21c144d7820514960bec306870d0662131c6c6844f0fe229ec12a86e7053626a41358bc9178a081c16ac7830ed21f3c3cd827a841f14b426e833080c30184233874d041e1b9c16a823488cf083c4158a7b149624e46c686590c8a24cc233829b177608d2233c263142e04ec30286151091083e030882b041e119c50d893288cf0184415820f0e9229ec65f88bb10860a7c663420f80c21d2459d4061905629ec17d846700c224c43a5820f131a230c5b28c29108d230e0a3884797d62312107c46710560184569893080c3119c5258d8d0c8a01843068c8514960bec386852d041e29ec12a8d1080c3292c17d870d0a5a3634227864517aa28ac23386ab041e20ac3f88a7b04aa2e443158847126625fc3a58ce703ba3424137834b009e240427080611451211e5258d8d172218ac17d870d089e2f545158467041e20ac2898847125e1e0c3b487cf0f362a040a38beb11852a0626387f114f60bec12a8a1d84f609ba423ca4b1b1a178e37e8b9088cf292c17d84670bda220476f899314563b8a2dcc027014d119e52582fb0e1a14b46c68645041e29ec12a8467131a001c30a860502763442233c4670e0a1c7400386151bc1119e52582fb145616e44bf420f805620ac525820f125e29a43828331166d083e107882b14960bec13182dd0bc624ac4ae88470c1a119c47c88b91492256a423c71d0e0a1c347738c2b0661178e52582fb1885083e52582fb0e0a257c4c0820f19aa1c3c32786610cc61fc453d82fb04aa30bc28685e30bde30c47488cab19ad20ae423837b105617b453d82630c7120ae5bf882a908f292c56f8705108e131c015820e908f292c4f4882b0d5609543f8833f1a122b7c2278d83017a29ec50e878310ce199450b87890c661edc093814d030e00744238a7794962b7c3f8833f1b0602f44f4844f04aa001c40685b50a2a153250ec82b05360aa450e8b5b118d2876415829b1add20ae5258adf0fe20cfc6c180bd13d2113c3c482551a1229ec17d882b00721e0c3bf877b0f9e1e643d28057182a132c0538027096e2032415c26b04de0aa409389a90f0627ac4154a15809e09bc09d8d18808b17bc0224a0f84821d3c090867507622f8c1c949cb8046007c2b749bb93ee11142268b4309ad26266cd8c5518fd245e2968b2091c31be44d748b1876e0f5a300c71b0c0201a433e482b8f6e053221fc82b087e212e3ab8aa6887f20ac14c89af0056257c21f884b11621c844558a4b135a22d645a899a9163257c34689ad19aa3a0c4c0899b0cb222c445a484b92be26bc49a802b130a26ec29c838b123a3a9c4dd89af071624744cf8dd517b910fe4d4829912be26bc4158935005616d420489ad1d0623244c0899b0b0a160c32c88b5113e228444c882f10f21f445848b610d261e1c4f1882309320f4c21f8d6519aa212a415c871105522d632c8e830e1120ae14c89af00562c644af833118f620ac31589ad1352266c015865919aa260438488b18d5a22643e883cf8a3a19643848899145e227c41787210e4a301c34880eb13c620744258441079e10ba425c86f09ae00e4674482b935e0a640158b1918f60cc45bc8c97135920464c1853912c11e0625183e7083d1ace5e88956853336843c086b305311e0637a8da1123a2af4285476180ce0cca044c4db09ba022417b47338e922a9a370cf911ca11ace37f8eac8c770464707461f8e9a142a297c033005e16ca14cc61f098e14bc31d8a991352187c2638cef00560a6231dc02b1311187e4d6861309ee29244d783a30c3d032e1a280cb17e5187e4d4810f19de23e44b0892b0c920d1439188ab149627a46d0884a8a5f26bc30f852f0c7626b230fc9af0c3e14e431dccef13522a64076461f935e131c087851119de184c4cb8a4911621c8c4558a4b11c113de6368613198505de0bb8aa6821f3d2c4d784f7135a043c6ce44f79e9626bc0878d870c7613dc16c861e8c77043c298caa511cd13de46489a9134e192449a8f4b135e)))) (q (q (ReplayFast.packedGroup 6 0x1f3c3bf87b50ed21eac3f88255029a2bac7488043014e009c075842682d700f45258d8d05f61c3422781dd0ef6079c3f8825504c616d43a7812100a2119c0b5880d02da297419c87891b06049c28a8c371a69089e50a8c72840307743f88a4b15d617bc748880d0f9e12fc25e876683cf01144d441d3979205ae12a803d14960bec3868d8d089e119c40681dd0b6a29ec13584cb025e34d2028c03d149636340ee82fb0e1a113c02287f114f609545fb8227055a360c1358bc919ce074c2658050825f00f45258d8d03ba0bec386844f01ee2b72028c5151a6900f653d825505f609bc02287f114963634386844f018e04bc2f6803d00a21da467387ab0f36203431982e505d203ac01c816b014d074e5258d8d00c21fc412a880d02ea18cc3c4405194f6095417d826f14961c342688050813b098c156816d054209ea028ca7b04aa0bec13787f1149636340e982e90072027468480eb067204bc38680c70c8a01440278b650e0a098c0f382ad15ca0a840b680570f2a1e9405385111456080413dc8ff166a23d2100c20112560cc4124820f8e9e21ea100c6110c0a180c0a983e3144a01320f3ca7b04aa0bec13787f1149636340e982e90072342438680c716ca034403089c106960cfc02b87970fd605d4158403d94f6095417d826f14961c340638d8d0fe2132c01e81e703a6342417480eb0a2a31820f3c03d0996031c2278a22825f29ec12a82fb04de292c38680c7025e132c01e805714960bec3868d8d089e03443f882550f2a1e6c3d287690a26074c68489a505d20d3c28a80a6825f09545258d8d172218ac53d82fb04de04bc4cd416b9886015a097ca4b05f61c340638d8d089e1fc412a85130a1a1da43c187ab0f361f3c13d8e910a72079a028c04505f629ec5b2806113720a844838ae5127209541378a4b01a21c14386852d05ba098c686804f0536137421c8121025e25d45ef84d8808b1fc453d8a4b05f609546c6870d178a081c2278051098e05ac29e804505aa09ba022c16b0fe2292c17d80d10d562f14103870d1b1a113c29e87830f9e080428a87b704aa20340228017135d05ae02884c714960bec068870d1b1a113c1038a7b04c605ac1078187055a142c5e4833d8b6a34d2107c33d1496363432c82fb0e1a081c5e287f1073105ae52580611b1a191432c82fb0e1a14b402884c714f609544c389a1142a1f02028ca4b00c20d3406886ab12ca29cc3e387a5103e27040b582fb0e1a36343f88a7b04aa005c1a1826f099601440f3880d041e0b9a1a6c16b149603443558d8d0cb2081c17d8bc50e1a1fc419e834d12d2005c1ccc343017a3524100812717961f2a1a1ca4b1b1a196417d870d089e081c5e287f104aa1da43c184670f561edc3e7880d029a08040218342869b0cf45258d8d0cb20bec386844f040e2f143f88a7b04aa207c53987830f4a1f1c3db820103ce09ac156814d00020d0e0938eb283cf292c40f82fb0e1a36343f882550996014440680a701d6079a19eca4b05f603443868d8d089e081c5e287f114f6095413780c70ed21e0c3d5879b0f9e09ec2658051101a079c4d7820f869a0d3c25b8e8e83cf1e246c185b9096d05ae52582fb01a21aac3868d8d089e081c5e287f114f60954621853d12d21da43c1877f0f361f3c00b8a1d01ef292c17d870d0a7a363422787f104aa13041cc40d18fe229ec52582fb0e0a095437c80f701a23634386844f02d6079c50b826b179207743b487830f561e6c3e7820f041a0d0c5e2820100720cf40538c4314050cf6013833d084f06d43c44343930a310c4b1420f94f6292c37c820f01ee03440b581e705f61c345e48d8d089e285c0ee801d10d21dfc2da84c71a6a0d0c49c81d7105619921a1ca4b05f603dc068870d14f61be40b581e7179209546c6844f142e077426387830f9e1da43cd834304d5080617d825505ce352410081b483cf0bec386852d1b1a191438282630556307c49c820d0cb224cc0f38a93066f0cdc496439988ce20320b5ca4b01ee1c14030826305ba1bdc0b540d180c203444d5423d8b3a1762068ca7b05f60954525820f01a208f4135804f0df21bdc386852d09ba204211ec73b04c60a6c156816d0e1a0e642ce8363047a2f621ccc73b0a5a293a068c20f0e7603dc52582fb0e0a098c16e8bc507320a6c15682a1119a241c1b0812110f603441d68d410486351419a859d006a359c06fc0df08fa176a1ccc6f901ee0bec5258bc5130a29ec50b81d794960bec6c6870d0a7a133c74d40f7841e1be453d8a4b05f609543558d8d0e1a191422780f7073218ac32b8b910ad2179c50b826b17923a6c00e8869084e075c12a84cf12b2132c028853f1019075e32b844f03ae133c2658958884f083c5258d8d0c8a03dc1cc862b172215a421385e78e6e098c14d82ad02da092430886350d961a8401a83651935133e22787f105f6095426784c1101915a652580f705f61c34296820f0df2018453d82551bde32a439b829b0242293c094c1e30b3903de07b8061135503de2f480f714960bec3868d8d089e1aac3f88a7b04aa0aac572880d04d62f242b48ce502521dfc67385e70c660ba401c87628bd303dc52582fb0e1a363422786f904aa24bc40684cf0dee24da267c5e90cae194a07bca4b05f61c34296820f0e6e1be43f882550e5a24bc25d8515125a) (ReplayFast.packedGroup 6 0x6044d78751018a15cc2d7872507fa0ce40f681e907550316062840d0346188a0c0c11501761394481833d0592091c0c083ab037a00d41ac81d0837b0ff406281ed03e23ac20c0c2470c1e0cf405d819f0dbe221c5178889049a045408d890301060b2435e839b0d72060406285730b5e12040f681e50c863a7418f81bd12390c7e12d889516ee20320f6c1ed04f906f617780fd09e1060635c84e507fa074401a8a33037a060410f4215811e02ec16486dd063e0fec1fe841105aa026404d807900c600d4012823b02aa0ea41d9821506c61af43a8431f811e02ec0cf833d0dbe221c51784ed059215cc0ca85a706c61ca41d64195832a0c7c19c87251cf90c7e1d686c50751065636e89af0ea2065439242eb9c6e009216ac05b17420252126c7010df202ec2728903067a074211ec4e503a1082e04384f083a31b7c4448887145e1f944d7891d04b627b444a834b007e03c4239800180021e8201fc7f104b627b444a834b1846289c07884730f4200b4020803f0f9e20345c482eb03a233d20f6c08509e10316279808504ed023e37983230176067c16486ef018a1d142b582770a5619e4252871b08ba023c5f7839306e63312047c115011e021420c84ef07fa16ba062c6ef12060cf437a86f10dbe174c7a589ae817702ec377833d01760b5436e80c51389069602d82768253082c6e840c585aa020c16481210e7604a436f80c511120bc45088a4b094614a4296870d1e01031637c8ed3034a07b41d689cb042a08f205dc0bb0dba0b544e240bb92060cf404181210f9a05d41e88023087a128c1eb874f018a36242b9852f049a0c7c164826306f61b7c44383cf145e0b741888f01075202ec19c87251c0102ee36f8887145e22243fb8a4b017503161eb874f02ea0f4421e87cd12060cf4131852d0aba1b7c06283ce817702ec76440c585ba1b7c4438a2f11121fdc525837b1d9226b405dc3f9165e1c2406286b312b2384c05d851c818b2cbc27d896b12ea384c69b80bb018a110a1ebc17507a2128c5f3855d17510f465088eb70f9a048419e83d119d6272c29543d185921b7c4448a4b079e36fc03e895712d625d44bc8d2b12dd0f3e4438a2f1c463a5427d886d18de2562074c2e505d602ec074439982420b2413a827702c2056402d852b07b20fec25183c708aa175a1a6c539096a19643568709113228bc3e88b07079d0c7e0338eb7063e391a19ec33d054e240a094c73b024204a42e741ed876607b4769434393963b4a13dc1210592176413d8be70b2a128c01a8a1115690cf604188c885d312a46018a0f0f1d05d6090808305921d1c0ba83b885ab019c75b8d971421017e6248034801f017c00780e08577091c5c040fb8e7603ec1e842b1857a0d8463f427b8b3236b2082c2c7020a18440af8321141908ce30b8df082bb336c0ae8b82818b160c2c286df1112292c6898c4303be14e425a87f7105a1e2c4f18813103a08cc00c80c50176135c2908507076e10bc57183d684671e9c25a87f7105a26ea113c61d19f90836113820d13d60fc2113cdbd0e1108764738a351295033610d80cc8427157411b420f8e762aea100c61d09522dbc2ce86d11bca092434f8035023230345f185da83bb09240ee410582be09d2081c01305a604845ce8d05020a040c6e182431625079e6f2821d0cf228ea0eec2d3175d03761698bd680ef048415d8617173a004c5ef8db500ee1e0401280db01ba3b0c01a849f181e36220ebc07b0ed613c468b8b5483a7057c0b5415b80ce36440ad8e4682eb080c675416b86463b5a097cb55084a277207dc2b306e21674090869c81ef005414b88530e822a0a06acb55163a03ec06a40eb8dee043a068caf714b6126c52a813302fe330479b821305de1c0406780b2817b07f411940b5804e322a053cf6709b902760128df514dd01be37f892680a3215c44c85f50e1604ec1788ea2807b0b6403387dd1a0602dc628402781a226bc5258027030e00f440f809c804f009c52582fb00de1c3453d82631b02307c003805103a500f60138a4b05f60184037870d1b1a191401e87f114f6095416e8187013a151c05e8bc90a7a0b9c6a4829b13aa0aac4978339024e24ac4988c7f125a08041138f56813b292c6c682fb0e1a113c01e81dd0fe209543b484670f56029a013ca4b00c201bc6c682fb0e1a113c01e81dd008a1fc412a893b067e1e246c18127017a1e0c3b4877b10ce211404e880d0a2a30dc013818714ed02760ee85ef0c661992037c04500de00f43f88a4b05f6363438681dd089e027405a8789024e03ac0c3814719ce18cc01e8a4b1b1a0bec386844f03ba1dec068825504c6075c406850b186e0cf2075ca4b1b1a0bec386844f007a07743bf825508ce03dc013880c816b00f45258d8d05f61c3422781dd00de02743b487ed0f3601841bd8a7b04aa0d2c0ba8467056209ac40684cb16b90276030804513721fc453d82fb0e0a095413182dd016a151c05e8bc9132a0b9c14d874f02420ce472e406f86f600f409d80610fe229ec52582fb04aa098c38681e701d6151c29e80bd17920144173829b02da0ce4124809d041e25f40378c7f170e2742075ca4b1b1a0bec386844f007a07743f882550ed21eac0b58007030e119c053c80d025e009c000812705ca0ba41a780a6804f00f45258d8d03ba0bec386844f0f06)) (q (ReplayFast.packedGroup 6 0x20bc3e8851b0a3a11d405187690efe1e6c40980551162135a050c1a30df2260448e84b5131e1504263882911321f4428e80a1014611d4451884f114221e444f882f1d7e140c029826305fa04f40a181e508e2171435b8bb703fe1eba09ec54105fa110424a84d7027a1adc02a81ff19450bf6232846f0279050e02982d10286252a0f2c98f0b86068c37c8981096a3afc2328495123a1504263882911321f4428e80a1014611d4029873503ca1dec605881b13e221bc1db842f0d1e30b20f2c1a30df2263c2638829114a1dcc0a282fd126a2edc293838482872fb44cd410d83460e9c029c8e703ca05140d1898f0a82240c2038253126a2b7c182829d022222844528a9500a621e43b9813b1b3236544d488c91a3e099c1188143021a0d046058d390c261bdc302810f1559101e59e81a283cb239c0a281a315b2079437d8b6a83cb068c37c8981096a263c2a086db113e1bec48e82fb0e961c3a0a2cd2503462cf403d82c5098e2cfc0f281451b4507960d18b3f0e6226a459e84071a9e1bdc0d18731131e150408781e51722228443c893516122322203c1a3167a0d8a0d1c1a3131e101c6508d38880f263c0d781a3131e131c24082b908ee0ae4382843f002a2a0c2038756890312040d18705167e1d5c62b8ee88903068c4c782c308ef2e5c69c41a3834634e44c743f9821e2c8c0f241a3931e353c0d18619135e131c01589810aee11dc1fc8aa51dde22ac5258c4308fb24d418288e688ef263c6a781a30c3226bc3828d73154a02ea14cc6ff03c9068e4d784c7005626042bb8299034626a2233c467135911ce37a89ac88cf1cfc102843b13ce2a9c4d786f505f111464308b0d0a2e16aa21ccbad180e278a0b8c69302e221f2213c9f10bed109624282950833041c542441796560a621fccd7316ea0a62099c13302fd02e605c83ac87e7105427143f185ea36aa1f2c98f07ca25c21f3c7670ed90f962bd857507bb26bc1ecc6f913010d961b28b12864b0b24733431d88261bbc027855f07b20bc406d8c6309b639441948325063a139c4a086df110e28bc1ee8501128a24a44aa8ee512210f760e48d2111bd0f6637784130abe1bc463184db07d6139c2fd86df15de0d0c44386f5145e0f64280897b12e625d448a8d2312590f66328895482d30ab40b443d78c3a129420f43d1897200921e7c33f184d025e00982cd0106025c681417980260b3404bcd47012d05a60a38a38829f05e40a7816902710ea61608bde834f18740d343a78e622a9a1cdcf070942129c31d8034873319641188c4686db1a444f1436b96c218bc656436399de385c00a80d51b450d363ae877a868728ec76e433d8572058467d4333820e374a17bc47705ed0c7e4fd830b85a21d82181c2d10dd20f9420a8af885d3191c499427d8b5e39aa0aec6170f523ad433e815c84f7019c5c18719049b0b34732423d80ce0adc199423b8c220ad43034215874e3b62105c36b06d907ee0348c83004907c603280e082cb00340b241e3821e078a0f6c50509f6264433d897283d3050c1858a0483cb2e4438441e39c6226ca0e8c07b1cb2169a0decc19119e323448441a5860639520d1c34d1335065665e8970817702ec4cd41758d06295a0aac8df118224b44bc8d0f11f5031646d8953117a24a468788f68177239c46485d11359023e4eb8b4e80c737d46e3405f849a0b2405d805f023605d419e808f062203140aa852d0b8e0e6437f806283032e44590415580be05d405d82c90236023c18880c50e7604840cf833d0106060425181fb0bae1b7c2b985951112221c01a8a2f06b205541d4898b13862ddc700812906bd060602f817501760b2408d808f033e0cf46df895f0dbe222452589ad116a26a20aac5731a0d046e09082e919d5023e05d805f09ca240c19e808f1422031439d81d0818b05d4090819f01060b241a1827a812b28044d7408f867a240c05d805f0242128c50f823c80bf067c19e808f049a017c1788331165e3cca043c73903c5017e164827500be008c05d80830592021c0b283e7034a0fec1e384510832082c13b40878176067c047824d06621394481833d059200340ac8135026602546fc808707fa03142d386b50dee018a062c1d10b5e0d6c08082ee810f15cc06286df110e28bc2788085010e06546d740c58b4e1ad436f888914962d4a04ac13502b202ec0cf808f049a0cc419e809509da36dc1fe86f7006a3124031409580be008412680bb09ca240c19e84ef1b6e13b407e83fd03a200d41ac82ee80c726b45bc8b2080bf018c05d84f1012a02ec126805f018a01e42d78c0f010e37e204ac06309da02ea031c0bb049a017c062808f12060cf416486dd07f60ff403180950236009427780851742055413e40958dba139416481d109de01e401a8359075a0ea4120875080c70b242d784eb022a041c04a83ad0752018c6ba8750818b0b2406285a706c6060408d80250476068a0c0c5a706c616940cf808305920eb41d48739047612bc0128063012a09f4275841703022bc41ee82d4830335dc0b240c5833e0b242768db7174613bc1fe8ba1006a2bc462483f3095e107c043827680bf02ec04182c90dba085408d8115004a06040de84ed018a0ff402f41bd8236009416485a704760d8c0d1c7290755060608a824d011e02ec19e808305921b7436f8887145e) (q (ReplayFast.packedGroup 6 0x54437286ff02fe04dc19e40cf819e034c26e433d86ae26bc62b83e51cae25c445584bb06be0ae6299898e82ff073c15f849502a22fb40688a891c362eec382817f0066315c512840507c613141e384551119054624a827f02a203444c089af18f6263c29989af0dfe0fe20e7c0d10e0a2cc40e7849504fe054637f8150839f03440e787051661073e306822482872ec438588e3060a24c2068c3bf0156034447384950572050c6fa81cf1c8a01a4728414380460cf2068c99b077e17b437f8b9101563a740688cbf126a239c214814281a317b437f8495130209fc0a88495077e1bfc05585ed135e239c24b8a9d12e218946d480631bda0c6401a836701a1125e08785ed1722160466c83f9115a22ac296885b1496136c38583c905e229844914429945e0142145c4290515125637a848b814226b202acc77148900fe3e3881b036e2acc31f403b80760152000ca6504b6000401f4187867e061c2db89e489030bd46678725030e0e2a105cdcf041601ec2d28ab887fb0ff401a447f80ce3ae2224c4490afa278a23bc57f00521c82224c889110e292c517877d0e41110662b8412887f185c731442f84a6289a20bc4a90c1e1b221acc3591c6901160228ab6880f19844fb40c3818634d21f8c4a317cd029e245855d03521d3c11b85d507e20e3c6be8a51014d0fc62458249075634b46028eb087a304841098f6482f305e468143cb8f1e2d521d3c2490ce9065e0cb805e872f1efc2094389804e2ada138c53b04e10dae1e585f2860311fc26e4271907e227c42640e5870203941c4426982260e2212cc121056e0c441ab83ad0e9e01ca12bc98f1b420c2c3764209854a0d140c385b71551061e45987730b7d031e4c784130a121efc4a54061818e01844d540c7830e098c1bd80c714f639d2063c1870602266c131837b1c7a11cc15486df111229ec42c81470a5a0c1433182690b5209c412b82590bee013c06388390792138c4af406184120dec030843b131e26b4299898106d61f7c44f85e313d10dae104843b135a0dec030898f0a6626040c382630e0238f2180c2091336051c154818704c60dec18085eb113e0e5c53d88890e16304c1b54397828e0aa42d489ff0fae0dae4d5843b13590c0618282f30ae226b2104c99b0552061c131837b13520dac10489ab0dbe0e5c44485cb135908264d4837b00c2263c1d389af041219643238c908413125c2e084490462051c154818706f60f440648301003a20541f8880710ee0e1c58482090692302a1f8c1470552216c3ef8b8d195a13543af43d19a3e17ac40343a786f601844c786f9130214cc61a436b9352266c1d389a90462266c0c381470552098c296837b1c7a0f4435b836b10ee0f2442d85f50dae17c4136853512bd0f4632c8472874f1f8442e8879168e2d844d38659070b1bc44d643418dfe269a030c06108cd03ae102898f01d6257c02989ad1daa34e2075c6ef126a0c2c4738d95119226a4102898f0df226044d6853315be228443c83a3129603ac61042fd9336014c4af86e713ce054416888c9165a239a141c2471c1d0836442867c83ff14cc59041e585a62f920d4c2b3094e12846968d848347141c4a54195895233ac0b7cb0b170105561248b6c828b04842af82130d120f42098c8870fca28bc4448da502de00fa065c509129502ae49a8061814208144d782630e0a04c44cd80610176240c65f81a91352013c32c8c730d8238e4036871080c304c44cd80611c5a02ac53889a880c304c40658205135e098c37e8981028a247463b8061115631bc4b8808b0e922e6c3738e3d05361f7c0ec41458dfe032a0a1cca5040a26bc41d8e57068a050c58a40cb82622e444f4889f13361bac0988cbf194a26044d38205135e2e444f48899145e3d2c4d48cd9019625c40a1c9031c5a022a098cd95143608144d789a9119204c448e86ff028504c609887a282873d2c629413d994e06a2050c05312bd015601b828280a7015426380a100a6022c0ca41239156341a050c0530e660282086c03509421654601400b80162e82050c0a100aa014c59f874901162d9c4a540a180a629a4029810d0e9202843828205135e2ccc05d410d91ce028402a8705098e014c10289af1352022c015820d113228bc58a8eee818b1cf447440a180aa02840298a1b0115028608680a1104e260429c80550e0a014c10289af0dc61ba43a682d902aa13e4062410d8142209c4c0853900aa014c10289af0e0a185408684f914d20312086c9810a721c140298205135e29a40aa40a1844a02845b38c668143089430680550116014a02ac053040a015450d841680ab014c5388053040a015448e89af0142353c11a40a180a6131c382820511ce28d421f405580a629c46a78705098e014c02a802b130214e425a86ff1722239c74e80a1077e30f448140a191ce2e4449a899b01421f5c46640a18156266a02ac205146a29c421f4053821a26a40d186f700a6263c6f5810d021e014c4c781a30df226043248b931295014e02981a30e6a24d40298da1131e068c05080530e6a015451a81450a821c344528773114221e42de85bb0246240461988c705460e22091c659024502861f881a280ab015437d81a280ab263c086805304c6068c37c89810a82247428187350142196432f865d00aa305462c8da11251015625a889f1132) (ReplayFast.packedGroup 6 0xac0288088807b2dfc028803d005602260248ee8807b10ec4d680930df22604299802b00920fb46cc8b630c361bdc5c8870f155e227a015c03d005605dc048402b807a353c1688bed154e0224049802b1302257c02989ad0e5e26bc2bb8136807b252c01e8b71012500f60288297002a028401e40bb93e6253a044c6f70111024603382d10dd2014414b8049082a1f7413c8dff09c5022604980891a9e024437680a193ce09ec681409185a201443894089935e014404480a10dfa305c3788051009224744d680910662014c1c5892a81430224024891d135e014416880a1135a014c1f2889d1156292c05d818f10a600ac49583310f8902ee028884a814302240288093014206bc4af408980a20b4455380890de21d5a044c051087632bc04440ab80a2067438940a182ee03da049c051131d0246112805100920a5c0338ee1002a296c6ff83f2811b022400a805113520234048809301f2239a049c8c9126a012448e82f305522d6468f409180a202244d4898f00922474402880910f23264087809111ce009c1c24091811a0144760408d811226a4464893500922474293808d135e03ac3128091100e1f7c55286388123012448e8c6b0a610236464893512060a8c024891d011226a4028808d190e239c12b862515490236024891d04b60a42044c01500a2012448e843b135a014c046860d126a257c46486e91b3226bc04889030112096c2968ae70d46239a048c05106c5023621d89ad00a6257c21d801500a21a8c47380510092247404686e70e62142a046c049123a10ec4d6802711561f9c49a829b058a240c0448c9d0a5a26bc39886f705f9014602880a108cd014604687490dce0b44028408d811a056c028408d840a26bc024891d046a239c185893513520234024891d08ce081404889ae811b023414d8e0a811b119c382804900a2023449a88c90546240c7708e2b00ce37fc0f7830309c502362338205135e023449a8049123a26a4048c2f5067e23241cc899a80a30144233408d88ce3684028c0ab11cd01260498ad1009201444d48971131e1bd44d680930dfe024429685331302023405bc2d71731023637a89ad0dfe012402880930df626bc1f28e571156292c04686810799024602886f5135a1bfc02486fb135e0f941fc84fd177a13dc4a6405180a2119c53480aa80a3014449a8e1501222b44049c0511269024602889350dea239c4d686ff00920f9437d89af1cae22ac5258be9011b014c37f802b12c202344ac4051877e01444af408b8dfe1bd45bc405181161bfc4d38091021e26a43238051131e024c1ee80b71bb621d47258472816f01446a7898f00922b32049c051131e01241f2808b0dfe269c04889a90c8e043c0688903068a395c23688af119221e46a78af51295014604586ff134e02444d4864716d20dec0688903040a119c05589af0d0e239c1a28a2f08da0144464409186f610ec4d6809101561d2455388e681231bfc4d3808b087626b4327804901a2240c1f2898f012226bc1a28d571c3e260418280b711cd024621d89ad011617b437f86f913021cc429982fc8117012c23980d112060d141bd808b1156292c050809111ce2b7c296813c8123024405086ff06162e42048c05312be266c1bd80d112060d1404588ab149627a418588e68117034402486ff10763bbc4cd8a1b07c90126024899b01161bfc04986fb135e024446480d1120603f449a82a3134e1a5434b8bf50876012405d89ad019e2e4474e82610fce20144558ce104ba08ac777825f0ae613bc03682870182217445083070e1103062fa85f303120e1c0608c5d06790246049843b135a03f406786ff00922e4406886fb135e3a745fa80910e4503f65688092819f024c21d848a812711cc37d86ff00922e4424a80cf1d3a034448189af0126266a067c6f5135a014c4af80490dfe1a044d6808b1d3a034448180cf040a29244388395135e239c4c08253135223244d3899b168e0d7c14540cf80921bec06780ec8117012424a819d01162dfc37f837d13021bec067c6ff021e26b45c880ce81db1c044c040cf82fe26ba045c19d135a32fc045840903ee02ac10e408d92c62ee44ad404b8df626ba024c6f5135a014c4af8049001a0f8c262888509be013c1858d9502c6184c306808d019e1bd402540cf8046073c18f404b861614b437f89ad0ada2e6416b80ec809303441d180491b2a214a024c04b019e055c6ad81bf0e020e8c37d804901a236540c18d43006600bc177840103e613b430285af0c1a0232067c0cf00961c044c086f5135a034437d89af0dfe240c0128e5107d6093c0e78609009e180c09d81530c1a043c4d488e704a605fc32488cb13220a7c2bb826d148e395a076c0d11206054447340cf80961c0437a89ad01a21bec4d783a300921bfc00f888505ee36547578065002a1374723852d01b209f404d829b05ae0ddc1778135019e1914302860d01da26a2067c0d1135e240c14088e680972e8427784f1090a0e8c2004049819e01240258d4b1621033e067870101fa002408084ee879b124c76843c791d626c44ba899f15fe23321dfc05308e50d7e2288856867b0f344f142bf9be601c20e7c461180905fe592898e82a3044449a40d18e021bec0688472826f26b421d89af021e395c49a899b115e21e46fd40d1930203440e782bf1c36))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc521424d865209320dec1bd021d0a8e15189d9021d0fce090821287db3dec255887a87cb15dc53c43dd8dde26da01dc03b00ad0f5649982e90be50f365228d5c80130c44177800901d90ede320863d0d2a10b21dac53918c90e3e5b9868286f31d141c78e9706f21c6c22c839287373aec1cd436d822a0f32113c74703e6158c5f384a3147507e6349836c83e71d1c5b6871b04862e02066c0cd044d079626d8e77068507563a3828f0e3507361248a750e8a079206dc1210d021d1c0f9868508b60ed201fc8ad115622bc42d87f710c621e457485f50a0a16ac50586b10d5e32cc1db81d507aa07e40938491101e073401f400b80262ecc1e6809b006a002c06d8ec2879b01e45d941f3848607cc5b643279206390c04841e5864e079218ac65d13ed0c4e18983151ca10efe2b98e268133026472d85d8801735ec00540cd83ba187412480cc876b1d1c5c085de87470a1c3d4416d84c60ab40b640459362011448f4399896a35721cbc1c7098a0d72125caa30952183c6e08e1083d712a436786c903d6187412543958e861c6c67f84db01b6277454d809d095210342c8438b856e36fa1c3c0ed12390e1620e84870fa908de101823706850aee3a784a90c1e0e3436982bb0685086e120821b0d9d085e12082170d9d0dfe14f8dde86fb128414e85da86ef12a45a243718c221d3c1248119151e383a1b1c55f1c9e0d0a0e8c1d116a90d7e1c68dc11ce50cf6060833d022101364ed83e313b6340c22e82d907fe034c0ac804c86bb27746978b5484c30adc578826086a309546d542a196aa30fa140c2a1050200d219ec50301a1091605c80f9005634fa04fc7f70fe211d404f824485d324e4174893686630cc44ba433b847a2f1a198c9730c9225e20e3c1c71cf50c7e29c8b4e833b238c05c85050a120672107c121041d0c2e25a883518850a8e4eb80f9054604d2181c07b13ba10945aa423984aa114a10ccd9b0432373a0e6c1f9039902f605e823885fb003413040478566011a039c35700e50bde28885b285b314442b642d78a221c0a168c5110b5d0b2e288856e8013144400440b38a2202ca056c0ad13010b1e2ab8980858b156c4c042c38ab22602154c43513010a862d18980853f164c4c0429d8b1e260214bc58d13010a462aa8980851f154c4c0428b8aa22602143c54f13010a062cf8980839b07342bc4075859a01d213ec2a1085d05c61a8817080e70af403940a7858e029a13dc021192509b61bf84b08127024c61f42678c223a2a130c2b71311069e15b81a684071d1c101425f9e06033a06acf3301a9097639c837084031ce410041e78e8e079a11fc61d047d095e2b38a6e849f31a407c422b8ce23a7a112c5991b6d087654f810e840b294c04841f79e0203520e7c9e101f903fe07f80fc837f313c07e41af974e02420b6c16d0269067e0cf82ab035e06f66d8892883071dac20c8182835f307c1cb802a82f72d543c7817b0305067e4718c1f0056067c3df87b0833f238c27f88de833b23745a588da831f1ec4471418991de0354155893c830701ec1608294809b2e84026402b805639ba0bfc02b037905de0158b5082af00ac363415380562ed20a8c02b0b41050e0158e20827b00ac65d41378056310209ac02b119d04460158994821f00ac49d410180561d6207ec02b136503e6015890881ef00ac4dc40f380561d42075c02b0ea9035601589be81a300ac4a840cf805625da060c02b12c902e601588ec816f00ac31440ab80562682054c02b0c4d0296516835d11e502864c789ad0a662c5a049c7bf1391024601589aa811b029428f405380a6340a02ccb910285013602c804c80a7276c22e847f1b2235ac67c8dfe807b03cc300402b805600f404688710596014c204809114fa1ba44b880670d76093c00a81a114220c92048c02b007a21c402984fd131d012605c83b0807b00ac568803d0dfa00f402984090056012405b80a880933b44015403d807a012402984fd12e10126259804880a301ec4ee8b55090a34b41494049807a01444d789810056012448e8903163226b445c88e680a7014c046c02b1632122a029c02b129601440cf805281131bf44c040539a9e00ac6b988e7135e014c01580490c3e2472029c02b0092152c48e4051967a00aa01ec02b05ae00ac373874d131d00ae0288971012600ac27e82d9172e252a015c089007a00ac024891d00a626a447389350a4e232463580eb0c95014604680510dda024a046c93500a202446ca808c812300ac4738051011a024c0298903053a012448e82f30676131c028802b1b9206744d68027100a33840d289af0df226042998a2b0222227c44c804f0fbe1fbc12784df1b060fbc05183b51636266a028c02b0092014c6e48903007a24746a78935067637640288c6d1352239c4cd8483119101460158d4f00a6240c02889350092247419d86f9130200f4049872f135a239c29989a904ce2322028c04900a200ac48e8d4f0a15014e0158051009224740508e2d0a1602440298c348143024469c80928123257c055803d01d6024401e82250142030431240ab812200f4028822506c60b1405080ab0c490306161807b16aa0a3c37340a18122014411280d508222772048c0911c5a2b340494091807a00ac024891d167e26a449a80890e5e26b447388c901d60aa442a899a8113) (ReplayFast.packedGroup 6 0x22b43b78c788133187425487430d161b243108a74807b2e0404c403781221bc401b86f5135e24d463b88c915f620ea01bc03d01f2049c01b412f852e2d52093c07b16aa2b040c1403d8de21bd466f8127007a0cac4d7412799be26bc1518850807b00dc21f803c824b1dac1b383ca823b347410e82af03c1045e0ab8b1e821f04f40bd813480d705ec60f4065852e13b201ec6f1000e00dc37a80f9012226bc032899b126a00f47a5806b11d2043c48f406b822e1024323806a822f23ac4908f4b021f055c70c406580ca24cc666891b169222b43b78a6d0dbe2404157867b118d019620485b500ca24ac665893712720ba44878117115a22ac457885b0ede218c43c8aed16061b7c2d58a0b0d5e1ac423281b3036212640c587d880cb10242da803d021e04747ae883d00c90476131868d0c8e047445688ab115e216c3b7886310f22bb45818d590b56282c357822f08ca049c0a5411d8d1a045e7148b9519e5043e4908f4b169229b445689070ede356433d88cc807b389456388ad0ede00f207cc0911d9a028e003895e80d716d45588f4b0e46395c1a383490ae601ac5aa832680d71eb466e8a7f07a627ba032c9610dbe054c0f681ce806f1bc401b40579db623e202ac2a5120500ee0af80b6806f001c0df89af00ae1bd401b80910d1a00ec494865114da22b447b876f0dbe0abc15580548077001c5cf868d14da141c56388f9115a1dbc36f82af055600ec45f40578066024202ac8bd0cf6236a01ec6df1256356453682ab117e23e401dc67b11b900de003819b01ed00ce0038bc6802f25844b18cb712ad001e04886ef007a00cc01b801711b224fc37a890f000e00ec0ae89288077005c0198db0802f00dc00b867316961bd40198d5d1bce00f4019819f0dbe221c51783cc802f00f4019819f006e26bc00b86f10dea08cc7a588e7046a00ec48c4017807a00cc0cf80370bda131c4d786f10dea015419f806504aa0bcc00b806b04f222b445588b30fbe1fc43b98ae504d62ff458782e5034a049c0a680390f6e1e7402b406b94d60ffa032c03d0066063a02ac919123e2484346803b87ca357201bc6ef135e1bd401d8033007a131c02a810f017202ac48e8111067e01942728d5d0aee1c9445687df106e04d43df8327006d019601e80550172043c37a891d067e0dd202ac6f5007600f4019819f00ca35740358055121e142c53587bf1139015601e8033033e29ac01e80330dea35740358055033e045a04fc003077a148a032c033082500ee4d780a3012100de2bb810f123a0cfc05c82f3113a03e403288ad115622cc23587e9013e1dcc01b803b15220afa051c033037a00f401986f51aba067c035811d01462444535880a814700f401986f51aba067c0358509023901ae0cf857702ce24c44c6891911c601ac17986df1112221c44987f1145e1dcc17382ff0706028c28c8ced19d230ba08ec931022f325448c406b849a24c2032c10f048a03e42e687da80bb0b046be40338dde049402e803300d633fc2af8ded072a019453a406b8abe04bc26d403380ba1bd401e8033027219cc577832d1d5e33fc1338091183e0c72019cd5d0e86157c03584a90bbe047408b8a7505ee2bbc019848903d504e601e86f10dea357409c805d19fe019453a8aef05e2013c37a803d0722055c0a181c91a41050e02e8d5d097600f437a86f1072233fc0328a7515de0bc40278501129a252448885e1047104e608789af0172033c48e817704aa0f3a02ec125027201ec2af84db13ba0f0c6d48b29006a33fc02e817d052a0a6c32d836716aa060c01e8151135e13bc2b986df110e28bc1cf41398abe049409c803d18c633fc26d83db0dea050c0a8806500ba004c160814f0139050e37881390abe136c631803d0dea0f244d78d5d07f222b442d876f02863a7436f82ab07a9050e47288e9091e225a09cc03d065202e44d7810f024a157c37a891d04aa0bcc19f83e7098a33fc18084db00ba01940a185ff1ca204e40d681c105ca357431683f887cf043c48e833f007a02e41bac255019e357461386f102ed08362fd820c86530ca4092855f0dea131467f830109b6017403285ff07d6050c72881390376196c1ba81170cfd0ca62af803d09b60f2437a8d5d0de20ca445683f9135d0ca642d876f06523a32161cc6f12e1055e1558934825b237c47888e9196e23aa092c6ef012204942af84dd00ca29d457786f5007a0bc40278dc9064e34844734125807a0c9c161810f01f2055c4d780b90de2094c07b80fd03c633cc43e88ad115622cc3ef87730dea357448e8c7105e628dc00b8125025a028c1f342c38de2157c26e804f007a0c9c37a8dc905861bd466f803d06570c9c42843298a0224a444d88da858723c449f8c7d124d00f601e8329065509364cc833f123100f637886ef049a019c7158cff1afe00f409d8d030586137c1e48403131e26bc74e8ec51489100e37a8cde88033364390857712d90f3602a898e820315dc201403d807a0e840804279879a26ba126c6ef1a062e0c161855f012209e40338e2b049a0b3c27286f508021b7c66f8887145e29144d74401933224c447f88c5123204c46ac43ff9232338c5a4426d88ae09b21fcc3f9126e24b465b893887f30fe44b989751a4624521fcc58118de27947ae8cb712410ca62b38d0284f3019c14d827904ee)) (q (ReplayFast.packedGroup 6 0xfc003812101fe241415e82031ef606fa07fc03f000e048404280bb05360c9c0b682031ef6005405f8390817700fc00381210e8e02ec07f88f9057a1a741018f7b0bb21e3c5e340ff81b6141c27d8dc904aa24440e480cd857a046a05dc0070242235446e82bd0a0e080c7bd88da807f02ec01f80cc8177024400380cd0176028a066c091010a002c07f86f5019a1bbc1d08288819b002c07f86730dea02140ce86ef019a263a07fc0bb010a0b6c37786f5131e377407f89a51b02246a07fc6f51b921bc43778327010a26bc6c0891f1b8a178464440db896a051c2f08774819b033473e40bb817600dc00340cd9b022472062c2a113ba01ec15e8425190102ee2098090810b024400380ad010a031405d81e7178d031600380ad028a02ee0488413010b02b405d80cd000e09243a281cd05a603140428303000e02141b98d5d0dea1bbc3a28e9705a20de427683b315361c5c26d4085800e1d141d583b114761c5c26d84dd08ae0214367822309e1033600380ad0e8a073406280bb1392001c0568745039a031405d833c818b00f406640bb815a001c09081cd05a608da056c09100171bbc005402f8592224200bc3e30159002e4d7800b000e005c01780bb03a62b240b5815900b60bf420940bb805e00fc00580070147017c4e4403f82ce001a019cd93139100be6ae802f1082028a017c00b007e00bc3788033000e142c080816d0882235a019cce311c600cc0b68a6a807f005c0058233078900ce3908631080100be378800b064e1bd4535802e802f002c00380170066264c01f83231c56282201fc0070066005c005803f08821e3201fc007002e002c01f4033800e00cc19180171c5605ac00589c90106104c057c2190266366a019c0170016001c0198441015e246a019c0170016001c01980af8a1600fe0eb84128067028c378801700163d2c74e8033123e191c284803f0e4215cc5aa8f8e8147002c4c74033801600cc00b403d80f627741b68a2d07f900ce2208006802f005c005898d000e00cc02f8c8e802f002c003803300be272437880070066017c19186f500160c9409d8017007a22b442d850901fe02ec581401793221d9400b8a971605012600089ec807b35847134033864e1bc436f8887145e357400586f5005f389c2bb80178b922462005c9af000e005c017800b0066012401bc2bd00a100ce0058017005e001c612807707962f1a005c0070e8e1bd4005812105f200cc003400b802e00bc0038747029e048416980370146177c2ec803d08f6185c00540a3800e158c38a81f2807b001c1698121029e00bc3a385df0bb209ec23d867d095a2b1473b8609034236ec5654037800e0b4c0908747178e2964009803c805f001c3a3855f18c6136c13d83eb0145005e3788017000e1d1c01780370092048415e80bf00f600545608d2d10f6072c7304049800e1d1c09082bd07721bd47858ee6806f052c5aa8007184a1e3a017c017000e1d1c2af8d5d006e048415e8051149e177c23d8d2d05ee00bc02440378abe001c3a3812101b6079200bc6f1000e1d1c7a58017064e26a436f888f110e21e45178121134e29e409385730ac6176200bc017000e1d1c01b403385920ee200bc0171d3a001c057832702061b7c444885901b6057411382f1062e03146e480330299040e00389630a0e036c113894e815f001c191815c802f1bd400b8d5105f1005e00b855f000e1d1c05782571476057200bc6f1000e1d1c00b814b1aba1bd46a8815312ea040c26c41278d1a2c1c6798573067217741d7848d0a8500de16481210771005e0038747006e2f1c127812100be306c4448887145e005c147815f077e176200bc127002e04b427d8253199220320afc007062e04843a3828f03aa0fc45f38685093e0d647504037800e157c6ae86f502be00dc456876f1836059e1918eb682bf001c3a3890712ea048428085df129e128c02f83430c8a0f1a0a6ca6b0299057600380db03e5052e003814b178d054e1938a6b006d053e00383231b1500de713858112e600dc48a414d92c221b4679414b81b6089a093c4b517b500de3468036815f136c1368be6814719f41a14099800e0d8c10684e6806f30e458040078dde001a018c95b1256354c47c4007812200c400388408063263c04886f1006226ba019ca7b09922032018c033006e1d0c003814b0ce60264495821d0a0e24a4254860f082e01ec36980311582084204cc0370e86052c33980330dea028c0a684fb0a0e02644b880af024d053601b8033029619cc3a1824b029a0cea0a5c6f51aba001c0a5814f12bd05464b8823f0795053e25a8e9d029d049e60986df02ae049c46d414f91ce081448e8e890dbd052e37a8d5d006600dc003895f029605366e782b70605052e0a588ad0ede13ec12f81a70f09052e3e1839e82870a74354403381221bc401940f9945e1f945d68a27085500ce4d78903006624d204cc68b082e252a019c03701f202640198d5d0dea139436f8cdf1112221c51787e5175a38a4000891c81f3240c07c8139854a24d207cce9d0dea001c6ae86df1112257c25a89fd123902661938d69054500ce0038ec9006e00cc254874301320c9c36f888701f228bc14786f505c20e7a07cc887145e1f0c77740999aba1bd466f809905461b7c5188970813300dc01986f519be24d400380990e46) (q (ReplayFast.packedGroup 6 0xc4c0b78df5048e1d3c090867509ea0ebc01a878f00fd05be189874f0776137401a8359048239fa0b4c0cb009a057c0e38ba90c1e1d3c0b4811b02de38741ce8a3e82df1d3c171812109ea1e3a0b5c50701f905a6254874f19d6175408f878f0d0609041bb416781da057e04880ab01b3036447340e98cce03a2065c09105b602444c7804d1af2032a0aec52d1671054e6fa812107e63874012872b1d0a07c20a8c35702420fcc15e840e829f28bc418858707ed01360028090800f001c026414d800e0b5a0a5c00705b1051e00382ca828b001c198413f800e0622050c007014104ee0038dfe826f001c6254133800e16c2096c0071cbd035e00380d681ab001c06a4127800e3af2081c0071d0103ce00380f281d7001c0754101800e242a07fc007127903f6003896681cb001c4cb40cd800e270a063c00712a502ee0038334811b001c49240718cc6101a030c0e504d100164cd800701fa00141ec89ad0176263a002c00701fa00144c788e70dbe222452589ad1352009c5098386800b03f400288e7135e001c4d68935060a263c597806104122324063890280831984014c5451641001605589af156e03fc00584c701fa239c209898f004e2474272837b0d561b7c4438a2f0fca001413e8c571205001652585130bfa2f543b487f7004e27dc435877b0f4a00a400286df110e28bc40d87c710c6216436a81b7008211dc32788a91a360edc1b5813e8083292c28985fd17aa1da43fb802713ee21ac3bd87a5005200143dd877f0f3203340b986df110e1f9451787fd0f3e1b64224842b06aa0a14020807080531b7c4438a2f0aee0f946af84c30a66301c34c846f00520232066c6d9019903fe07e88e7131e1aac36f8889110e292c01385fd17aa144c48e89f710d603b451785771abe14cc23b8dca81fb002c05588e7098e16d436f888904ca009c1a0891c81ef1d3c0aa83f31c3903a63a7869b0d921b2c2508efc81bf3a1c01240db85c63dec1f68df51a5a19ac1238eb0819b2d740b440c98cba14ec590403f8b0222244438a4b145e2f4c103870b0b0e0c5421c403d926223fc1a281d88037032432c803f0dae17842f280f1007a1e9c3e487f91042153400d81b9061e0d2c0748c22815b222c32c86df1112292c38580c9110e28bc128818d142614ec05687fb0ef60d1c5d68786815b1b7c447877110f2222442c81db045a17e435b81930816182a01fc0c90bea112c0ed8d348017002c048403d93c607e453f84708017257c7bf895f1336002c01e88e701561d4c4d4403d800e002c01e83d9007e268c37b80ad1d3a2de41da403f800e00f439d88e7001600fc14d832702da1bdc37d8361024221ec6a083ad048616746b383350183037c353403f801600f4473803f07b214e444589a8807f1bdc00383a5018100f601e83f5007a239c0058bc7019a00fa01ec00b11ce00f401f899a807b239c193816d007a3b3201fc37b0dbe2224055802709f624744b88c57120626bc12986df1112292c40f8513110e1f94517888f10f200fc5e18a271352196458289f713ea07e4358400b8122002c4af40bb8dee14cc0c0400b80163dfa04cc74f02421a741e5400b8122002c4ae8099017503661c4891c817723745e380bb02ae0336193844702d9026600588dd0132257405dc00712ce16d436f8889004e09945d589128133026446e4085861a34cc597400b800e002c1ec86f71d3a02144d18b91076a02b647382550df6246a042c00b0dee3a741ec84b511ce021405d8b91178e33dc37d83271b9224742c582fb09a608e2042c00b010a0f6429c86f71722239c04c8b20810b001c254800b07b21cdc37b88e7136a02b404285970df633c42ee892501b2095416580db08ba234400983d68183001c1ec84b50dbe2224406825303ee33dc48540ad800e239c0c4820102d9002e05683f5015a26944738007134613ec4b780990dbe22243b78a4b004e246c0058901106624cc3a782e302420a5c3c78c4305e213d2005c0071346033403d89331432002a056c0ad034502ee0038a4c815b239c76680ab135e026436f876f007e139425488c90c3a004c3bc8151083e0fec4818acf10663dec49a40ab800e26b204cc15702da0b8c3bc81dd06662cd2042c00703ed00fe0a38c45111221645258a7b099a144c40f8b570f721dec41c842680170a5c2774007807e002c04c80ad0122002c003803f0ce60aec0cc400b8122001c01f80851ada002a042c03f010a02ec2af86f10dea03f409a80b9015604dc48e814704aa030407b8d5d168e14dc42b885f145e21843f187f309ba078c2d5804f1416145c13782df0e4d03f605d800b0183001c0a2803e81771bc405d800b0156030405c8177001603dc07e8399010a04d45a388570d7e15c205dc6f10122357404280ff020202ec37788d2820303fc52f40bb81fe239c05d83dd04a602140b680db020102ee04288e702da02ec1ee41018dde25a205dc6f5017503fe003803f0e8e021438e80ff117e141c45e84a902423dec2b18565170205bc53a82471d761aa41c983ae81ff266c37a803f000e03fc090827f1b9204044b0891f096a0d2c0df82e3032a15cc3458e9d1bad040613f8dc9064e239c06d895e81ff00fc0428007024203fc45b88bf057a080c7bd894281ff00fc003812101fe24044ae82bd04063dec1fa40ff8dea) (ReplayFast.packedGroup 6 0x63402081988087000c15980988083000c6d48ad700c900fe16d8001800226ba015c2871a05000601580010dbe139448e88c90262240a015c02d000302ac4d786df110e000448e8d8f12050006000891d00561b7c4d788930ee6221c51788891496063401f82f50f8a34a419f8381070614f429d8a2113ee33b201fc003126a029c4d4402b80021b7c4448859050e136c1e4808917223a74752400189ca00ac000891d135e1b7c44488870fca28bc4cd8a4b0a1e263c481809500822a1c531825b144e15f44fc4001811a03340728101024e1b7c4448887145e1f943918a63000100f61838b4e805702ac015802d800602bc770402b80061b7c444802d00560bc4715402d80060ad4044899b0006220c4d3402b85722cba013c263000500661a3800a800b273c4a74003812202ac013800511ce006400181570df6013444d888914962fcc37b8044804f001400188e702ae1bec026838912410066002800311ce03fc0ab86df1112009c37d890e800b02444d78005000600ac05588e7007a240c5338832800b01340018005127e23c4066889b1112292c4f48df7004e01ba002c0ab000a0064001802d00d6045a016c00511ce2ea40028003005a00fc36f8889111e221c449876f149621e45178773040e24d44af88c903b20c145c58b05016a08c41a981f9086500fe36f80191112009c092891c805b1b7c0268003127200144b180191112292c50c812e800b02ac47384c7003216d40018157005a001401e8305014a1b7c444889314961dcc1038adf13d2113c4b88d1f007e030a01ec00312690016016800302ae001411986df11121dbc525803d15be14b40ec833900ba11e201ec003066d00b60018157008600b200cc091015601344d78003033e013c47389a90dbe2224443876f149628bc1038eef007a2f542bf80191a6e0d1c47a404f88260144001819f005a037c4738003033e263c36f88891496000c0278934805b0014016806d015500b65aa89dd090a0d7454d800d005901b600280030f5214b423e8b2e80a3010c209404f979e257a021cb5513ba12140c1400380060242016c04d016e058a014c34f193d00765d887090a72256a00cca3d13c62a2c4fb400b84a203244fc4003815600a4026801d05360c9c473816d0242000c4d7873b0dee0d8457086fb01ba3504121859d1ace030405d40038052007419388e702da111c03b8029003a0c9c473816d014a0134005899b00060064263844712e2239c2da804d010e09941a04019888e09fc1bd808905ba196426389710b6a269c7a5826510ea22ac35885871a0e20ec0fe85890ffd000e052899b0cb200a400e88e7064e05b4223897102420ab42da837b123a04b412a8027110221d4455889f113214042c38c3b00a2216c3ef87ef035e1e1c016878b13c62e741d487d310461f3c40b806d009e09bc0a48141017a1adc35884990d1a006474881b50d4a010c3c480030e3e053a025c17b017e01ec00a8ac11a5a320200ec8e701b2012c065808512e2160453c80cb010a25c42c084bb01b20b7405286930d221b7c444888714961fdc51788310192081c5e982c3003a27e4077881909d2140404f814e810b036405280cf01961bec48189af04a61b7c0648251010a22244438a4b145e1f941038d37178627e2067cc5701b1032e07680d8816b081c582881f13ed01de03b81ae810f160409140518b120d3c392402981560144043802911ce232405a8daa805326bc4c788e702fe029448188c904a61b7c0b88085110e07a45178bcd147a27e432e8028814b01344d44087819611047748051931e014419380050a0a14244af82331295016648d88011231014601b8412809b0134102805900a20134043832680b30134193805111ce016406b819f027a044409a80a501a213f40e880ce814b1efc052405980a2239c37b83d9009a0c9c74e80d7033e04fc09e805906a204d444f81d10f7a033a06bc09100a2013419383610e721bec473829b02da0924334810301ae092439c82b104ba0d94758818480a3024402888e681731d3c06d405180a201340b681570e9e09240268327166a05540908d2d09423aec2ef8be31e0d01460288090814b08cc61f4051882601341938051014a02e4087804d064e0a6c04c40a580a20134193829b013201ae035832680a3014405c804d064e0a6c5aa89dd090a0294168810718fd02965aa89dd090a0a04052813d030604d2052c07b18ae029448e4051809a067c193829b00a1013604880ab009a1bec06c41098a66256a07bcbc702421ce42548f7b05c62fc45f1859b0b3a378c3c940df81fa141407240d38b2e3124112810c810f097415e8121010e1672065c2b10825031e34180de80ff2c0466c89ed12290136048807f035e01fc065804d038e2ea2040c08106d20a4a03fc9af11ce01fc0b380cb009a02ac49a83050dbe2cbc3b7852d0a7207644af839717e901fe0af80cb02d201fc0638bc7009a0dc400a81190e9e05441f9828302a5031e0b4807f178e05a403f815f019601343a7815101ee04841f980151c3a054c27a8677048e0e6c01a407f82be059c065807f06b6031c2cc81190e9e01e460185d90212129c0698146818f166408c874f042617642558e0e80ff05a40af80cb009a05bc063807f02d505be0af80cb0e9e0484086824109ea149417887f480ff)))) (q (q (ReplayFast.packedGroup 6 0x28a011c00300ce34c423c400b975a002a00ec19b0c9206fa00bc5390211000600080aa801f000c33d80b704c10006014800f002e00041ec86df1112292c4af85390dee0cba007c001001e005c014801d041e2f1a00ec00300be020c07d4017800600ac6c98029003a1b7c4448a4b001e340c00b852d065d00760078033001e0074001803f0046018a00ec00f003a00ce00180670592048404d815b0029007600180290002003c02f80030e760acc1b086f7008e0eac1788bbf0dbd003e0558001001e00744e4800300960f6200ec00f00a20b6a007c033005200041ec86df1112292c024801d1392000401486df1112292c1ec800f0091007600183d900be369c54680410e960072020c00300ce0a347974033800600a400083d900821b7c4448a4b008600cc024cc5900b214cc4c9893115562632021c041001e2722020c003005200041ec8083012e10fc48e86df1112292c62c8539009100a601480aa8077082c0014029805206bc02180290076000402081988097001c16740499256367c4ad40459cd2000a014c003007600a400083d9087e010c39b81c7008a247449a895f0a72023a022c0030952183c15b824b071a37041c78ad505d604ec2ef4043807600041ec86df1112292c050403b8006000402183d10075010e00182c900520004021805f0ec22722021c0030562010c19d4029956e00ac00086f700522e441ec8a4b123a2c8469481328083000c01e87370b2e276c1b784ec807b000c0338ee11c5607bc723402b80021bdc5c88003122e340a014c029000200ac01dc0d301ed00ae00180290002104c4e482b100bd00a600180010dee2e441ec83d103fe263a007c003059204da000c0ab001e000401580290076249c49f89bd02562d3c4868539006a25a201dc029005624744d4818d0dbd00a64d786ab0056003c000803b19be247449a890300520bd412d803d12be14e4621830b016222643f780f90c6e16b201ec003038e252c2808d93119204c436f403b8056003c000891d126a00a401d831f12bd00ee00189350476232465c8b4f12e214b41cb4035847a000a015c02b001e247449a80891a1500ae4d7802b12be3b340078935123a0bd4015895f0076337c01a85b509ca0a5c026889910062c5c1c185070a5a042c6f4894a807700d4015895f025e3b3201ac2db0057000c015800f006a000c493803d127d00d60078029923a24d463b8481131d003e00780aa802f000c74c866d002e00fc05b400f801e01044b48e7d1c1225a44a38197000500865038002801f2474014800f004200d436f8887009e28bc1a582c2806b0084024800f0052247400080350dbe06344ef403580060acc60482150046027419d401787d6008c337809d002d0086007891d004202247a589cd0dbd00860018049001e0004010811f06422bf436f8887145e0224001801f056620ec19c875b1c762b6a010c00300022474014800f0092008410a843d0dbe22244478887149621e40448a2f1352257c72b883b10ca21fc62684fb028a11a2010c00307460cea00bc00314ae00ec304400f8052005c209800f178e000c0008029002e104c007805f00862f1a007c00300021b7c4438a2f004201fc3458035023e0c8403485611a6213841f18045001e03a40a6403580061d3c341803507d628440638025008a091c0e2814c806b000c3418d3d0c1205846fa802509c2129c7b38463086e0532010c0030e9e0acc0d48c090d0608541f5855d1a7a13842318f67086218246968273075a0eac08c8efc802f0004014804900422f1c001874f050e022400b8683009634f40ac83eb1802284412381f503760174250837f006901763a7842102861752025c01700961a0c02e804580060fac1f185ff0089017600182870c1213840fd8f67094e0aa41e0401780060a1c08f832100d203842708d31002d012e0ba80028043000c02f80030dbe221c517800100921d3c0d480210d0608541458bff0ae60a7414f87211a5a00d434582410436085c10f402180061d3c1598021023e0a446c2837d1a59012601484128087000c159860f06bd00a6272891d0dbe221c517805d0052010c0258049009f0634483404b923a1b7c4438a2f00ba012c027833919020d2c500857711fd013e522898e8087017402086df123a0004027804300061b7c4438a2f00521394164811b0092015a027c0031112292c0518003020a0acc4af8c4305e2013a02ec6df110e139402e85b5025e0132024c8870fca28bc444834b009101760018041018a028a01fc00307d21ea401f8d4a80a32d34001404180820002027c0af04e901167b38ba48083000c1648760807f05740fd4001815626bc4cd803f0002247449a8c7712e20bd436f8b4f008222244438045030e292c517850f1a5231bc3308d34808b0cfc4e9403f8156000c01f800100be06ba01fc99b000224744d7897100fa00fc001897105661b7c444818d110614044d489a7129602e4209403f80060acc36f8889110602244d34001933626bc01f80ab009e337c000891d008a24d2027c03f0002000c02f8198809b2474481834b04b628bc3f28095144e29940788790807f02ac4cd89af007e000448e893518ee01164af804185ea1b7c5a78889110e224c4e98549149628bc3b9850f13ca2d245c5834d070100fe000803f123a26bc36f80431352) (ReplayFast.packedGroup 5 0x460098029002a00844d784090d5600244ec86df0036223c4438b210ee228bc5c8862b133600244ec8b2f126a2eb418480710eee2fd4464842b0022064439140218006004c0048015002f019c4ec80010dbe22245258016802b003400080151752007e00182b71b3631fc03d80811c65006e29c895e802b000c7708e2b03de0c6c04e400d802a27240098015001a000c033800109ba276c22e814b08460fbc00f8164801b00544e480030026005400480eb00ce000c00084dd09be0b1416383ef084600940068e9319a602a43614015935e004c0148015003600244ec86df110e28bc7bf80308037005400489d900021b7c4448a4b0006019c00bc4dd0a5a0a6200ac015002e002400086ff172200fc590401580060adc24e800080270054009800302b60662009c003002a056c009896909f6010c4bd40138006056c30e84a90026107c3bc83c3159e000c30e82cd002606ac31080250952107c22f87790786069c0ad80090086011c10e8bfb049e0e1436f85d7068a1b34449810b0442334200ac0151392002401540159efe000c004817912bd002600086fb0156000c000831100361934010800904b2017c0148be9178e005400e895f0a72141c0278b20802b000c188864d002a0b2405b802e805303b4000401b800600045f486fb003603f4014800300021bec00d8be901a9006e0018021009200045f4800904b2017c00d819b006614e4283804f11162522019c027117e25a44ae804d0159006e00180490002002412c85b500422fa41bd801b0053000c000804904b2017c0d1401b92d22574026896311f21b7c44586591112223c443885914961fc443c8a2f0fca1c2c0138d37003500260018021009200045f480f30146000c164831106ae070c03983ab022a04a4177800901da09dc059805a804300a40198015000600045f4831113922f1c090874f004213d403c810c8067000c000802900be315c12c84128053000c0008be905920c4404183a71391000601480330002014c4ec804b006e141c08e803b138e0abc45e4033800200a4029804b023a000401480530066276201bc0371255014e000802900a6015449a40538006014c4af80590cf63b3202cc0530052024a029c0290055013e45e82a711ed013660e88be805f000c090822b15e200bc16a882507c100a600180290096257c03e8971032e068a025c00300020a6c09b4049800601244af808303450126020800301060f12023c24f054a0872021c0030ef2187403a404182b6000a01fc8c9055e24d201bc2af117d00ce00182191b9e2dec5aa402b80a6000a014c4130006000401b802900be03d2014c0030836)) (q (ReplayFast.packedGroup 4 0x1c1c4b188f9117e381c32f823111261da43b987b300c1005600080070006004401780370dfe0072007c01f001d0046014800d002a009c004895f120614e40084027800e022c0004015801a000c000801f0331004609c8b20801b000c00380010042010426e8e470a5a0054018808b00122764590400388260b6c0068009000e00cc0108051000600b426e89d9016e0b142968b210c8a009a006c2db0012001c000802b005a022c008400780021bec0064003800e000a01cc64d000500de21f80028067364c00140319c56000a013ca570005009667c80028043019c00140158632000a008c00300ce002401584dd13b2245a006c0ab00020034008801512aa0094283802f12d100560148001001a00842f686ab004a009c017800913b20052017c00300ce276c37083eb07bd009e00180110002003401082b7047a2f1c05782ed18fd00960148011001a104c00180071391008600182cd0089004600889ae802f044c07380e3088500460018009001a10fc000801113b200a402885ed0d5600564af8013804e1b7c4438a2f11121fdc525882d0ede002400082dd096a14e46898c4303be24d45d68d3b17ea299432a8ce704e2113422284d7168600e462f401180060e341c5400d815600340088198801b000c0048013002e0044006803d0331) (q (ReplayFast.packedGroup 3 0x2764590852d0046138c1f580248007000c0208006800b0014003c00b17510016013800b0002014400286490dfe3732002c00b000e0012005c001000e000c008800f001600bc004801313b22c8400d80ec8027002c0008003002200bc0048039006e0bc438589c7113e1dbc70380568017000437d80010012001c0018011001e03b4017801513b2007459786df12be222444987730fee077c2da80130cba006400f83090ed21ecc00b8229135e1b7c4438a2f0015007e00489348033002436f8887145e23d44868309175a0062009c001000e000c008800f0bda004c4de401d8012276400185b5000e14e429d853d0266) (ReplayFast.packedGroup 0 0x910156001c001800500120004010800d006a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h51 h52 h58 h59 h61 h64 h76 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1124 7),(R (R Z1795 u67 67) u115 115),Z2586⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,(R Z1344 u59 59),(R u71 Z1999 71),Z2800⟩,⟨⟨(R u71 Z727 71),Z4070,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,(R u44 Z2231 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R (R Z948 u67 67) u115 115),(R (R Z4134 u51 51) u115 115),(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R Z1609 u64 64),Z2394,Z3376⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3684,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z1857,(R Z2694 u115 115)⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,Z1379,Z2045,Z2841⟩,⟨⟨(R u76 Z784 76),Z4086,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1519,(R Z2301 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z993,Z4150,Z993,Z993⟩,Z1626,Z2420,Z3425⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3739,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1198,(R u6 Z1912 6),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z647 6),Z4038,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1409 76),(R u57 Z2081 57),Z2901⟩,⟨⟨Z854,Z4102,Z854,Z854⟩,Z1539,Z2341,Z3303⟩,⟨⟨Z1037,Z4166,Z1037,Z1037⟩,(R u1 Z1659 1),Z2450,Z3506⟩⟩,⟨⟨⟨Z457,Z3801,Z457,Z457⟩,(R u57 Z1234 57),(R u70 Z1951 70),Z2770⟩,⟨⟨Z682,Z4054,Z682,Z682⟩,Z1431,(R (R Z2168 u105 105) u122 122),Z3096⟩,⟨⟨Z889,Z4118,Z889,Z889⟩,Z1567,Z2368,Z3320⟩,⟨Z1079,Z1725,(R u57 Z2493 57),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),Z1799,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u76 Z556 76),Z3859,(R u76 Z556 76),(R u76 Z556 76)⟩,(R Z1348 u59 59),(R u71 Z2004 71),Z2804⟩,⟨⟨Z735,Z4074,Z735,Z735⟩,Z1497,(R u44 Z2240 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z952,Z4138,Z952,Z952⟩,(R Z1613 u64 64),Z2401,Z3384⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3701,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1172,Z1866,(R Z2698 u115 115)⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,Z1386,Z2054,(R Z2858 u115 115)⟩,⟨⟨(R u1 Z802 1),Z4090,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,(R u125 Z2318 125),(R u125 Z3240 125)⟩,⟨⟨Z1002,(R (R Z4154 u51 51) u115 115),Z1002,Z1002⟩,Z1634,Z2429,Z3445⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1207,(R u6 Z1920 6),Z2755⟩,⟨⟨(R u6 Z653 6),(R (R Z4042 u51 51) u115 115),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u76 Z1413 76),(R u44 Z2121 44),Z2906⟩,⟨⟨Z863,Z4106,Z863,Z863⟩,Z1544,Z2346,Z3307⟩,⟨(R Z1056 u69 69),Z1693,Z2465,Z3519⟩⟩,⟨⟨⟨Z466,Z3817,Z466,Z466⟩,(R Z1291 u58 58),(R u7 Z1967 7),Z2781⟩,⟨⟨(R u7 Z697 7),Z4058,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R Z2196 u59 59),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z896 u66 66),Z4122,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1572,Z2374,Z3327⟩,⟨(R u70 Z1095 70),Z1733,(R u57 Z2506 57),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3633,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R u71 Z1146 71),Z1835,Z2686⟩,⟨⟨(R u76 Z565 76),Z3863,(R u76 Z565 76),(R u76 Z565 76)⟩,(R (R Z1370 u89 89) u123 123),Z2019,Z2814⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z4078,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1508,Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z976 u52 52),Z4142,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1617,Z2411,Z3390⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3716,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,Z1879,Z2706⟩,⟨⟨(R Z627 u69 69),Z3885,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1400 u12 12),(R Z2063 u72 72),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4094,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1530,Z2331,Z3295⟩,⟨⟨Z1013,Z4158,Z1013,Z1013⟩,Z1638,Z2433,Z3470⟩⟩,⟨⟨⟨Z431,Z3763,Z431,Z431⟩,(R Z1215 u72 72),(R u70 Z1935 70),Z2759⟩,⟨⟨(R u70 Z667 70),Z4046,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u76 Z1417 76),(R u44 Z2130 44),Z2910⟩,⟨⟨Z873,Z4110,Z873,Z873⟩,Z1552,Z2357,Z3311⟩,⟨(R u6 Z1065 6),Z1707,Z2476,Z3534⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z3825,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,(R Z1295 u58 58),(R u7 Z1977 7),Z2786⟩,⟨⟨(R u7 Z704 7),Z4062,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z903,(R (R Z4126 u51 51) u115 115),Z903,Z903⟩,Z1582,Z2381,Z3335⟩,⟨(R u70 Z1102 70),(R Z1743 u66 66),Z2551,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3651,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),(R Z1847 u108 108),Z2690⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3873,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,(R (R Z1374 u89 89) u123 123),(R Z2033 u8 8),(R Z2829 u51 51)⟩,⟨⟨Z775,Z4082,Z775,Z775⟩,Z1512,Z2289,Z3200⟩,⟨⟨Z984,Z4146,Z984,Z984⟩,Z1621,Z2415,Z3415⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3729,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1189 u8 8),(R Z1901 u69 69),Z2719⟩,⟨⟨(R u6 Z638 6),Z4034,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R u57 Z2074 57),Z2890⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4098,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,Z2335,Z3299⟩,⟨⟨(R Z1027 u5 5),Z4162,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1649 1),Z2437,Z3496⟩⟩,⟨⟨⟨(R u76 Z448 76),Z3776,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u57 Z1226 57),(R u70 Z1946 70),Z2764⟩,⟨⟨(R u70 Z674 70),Z4050,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u76 Z1421 76),Z2161,(R u57 Z2928 57)⟩,⟨⟨Z880,Z4114,Z880,Z880⟩,Z1562,Z2361,Z3315⟩,⟨(R u6 Z1073 6),Z1720,(R Z2484 u108 108),Z3551⟩⟩,⟨⟨⟨(R u76 Z507 76),Z3829,(R u76 Z507 76),(R u76 Z507 76)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1991 71),Z2793⟩,⟨⟨(R u71 Z720 71),Z4066,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R u44 Z2225 44),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z926,Z4130,Z926,Z926⟩,Z1586,Z2386,Z3353⟩,⟨(R u7 Z1113 7),Z1773,(R (R Z2567 u52 52) u58 58),Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1126 7),(R (R Z1796 u67 67) u115 115),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z526 u67 67),Z3839,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1345 u59 59),(R u71 Z2000 71),Z2801⟩,⟨⟨(R u71 Z729 71),(R (R Z4071 u51 51) u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,(R u44 Z2234 44),(R u125 Z3155 125)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4135,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R Z1610 u64 64),Z2396,Z3378⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3689,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1164,Z1858,(R Z2695 u115 115)⟩,⟨⟨Z599,Z3878,Z599,Z599⟩,Z1380,Z2048,(R Z2853 u115 115)⟩,⟨⟨(R Z789 u72 72),Z4087,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1520,(R Z2302 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z996,Z4151,Z996,Z996⟩,Z1627,Z2421,Z3427⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3743,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1200,(R u6 Z1914 6),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z648 6),Z4039,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,(R u57 Z2083 57),Z2902⟩,⟨⟨Z856,Z4103,Z856,Z856⟩,Z1540,Z2342,Z3304⟩,⟨⟨(R Z1053 u69 69),Z4167,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R u44 Z2453 44),Z3510⟩⟩,⟨⟨⟨(R u76 Z459 76),Z3803,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1269,Z1952,Z2771⟩,⟨⟨(R u7 Z688 7),Z4055,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1440,(R (R Z2169 u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z892 u66 66),Z4119,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1569,Z2369,Z3321⟩,⟨(R u70 Z1086 70),Z1727,(R u57 Z2496 57),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),Z1812,(R Z2593 u122 122)⟩,⟨⟨(R u76 Z558 76),Z3860,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1354,Z2005,Z2806⟩,⟨⟨Z739,Z4075,Z739,Z739⟩,Z1499,(R u44 (R Z2247 u12 12) 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z962,Z4139,Z962,Z962⟩,Z1614,Z2404,Z3385⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3703,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1174,Z1869,Z2700⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,Z1388,(R Z2059 u72 72),Z2859⟩,⟨⟨(R u1 Z804 1),Z4091,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,(R Z2324 u105 105),Z3247⟩,⟨⟨Z1003,(R (R Z4155 u51 51) u115 115),Z1003,Z1003⟩,Z1635,Z2430,Z3446⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3757,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u72 72),(R u6 Z1923 6),Z2756⟩,⟨⟨Z656,Z4043,Z656,Z656⟩,Z1414,Z2124,Z2907⟩,⟨⟨(R Z866 u2 2),(R (R Z4107 u51 51) u115 115),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1547,Z2348,Z3308⟩,⟨Z1057,Z1696,Z2470,Z3521⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3820,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1292 u58 58),(R u7 Z1968 7),Z2783⟩,⟨⟨(R u7 Z700 7),Z4059,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),Z2214,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z897 u66 66),Z4123,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1578,Z2377,Z3328⟩,⟨(R u70 Z1097 70),Z1736,(R Z2511 u51 51),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z3635,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1148 71),Z1837,Z2687⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3864,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,(R (R Z1371 u89 89) u123 123),Z2023,Z2815⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z4079,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,Z1509,Z2280,(R u125 Z3187 125)⟩,⟨⟨(R Z977 u52 52),Z4143,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1618,Z2412,Z3408⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3719,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1184 u8 8),Z1880,Z2707⟩,⟨⟨(R Z628 u69 69),Z3886,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,(R u57 Z2067 57),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4095,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,Z2332,Z3296⟩,⟨⟨Z1019,Z4159,Z1019,Z1019⟩,Z1639,Z2434,Z3472⟩⟩,⟨⟨⟨Z440,Z3767,Z440,Z440⟩,(R u57 Z1220 57),(R u70 Z1938 70),Z2760⟩,⟨⟨(R u70 Z668 70),Z4047,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u76 Z1418 76),(R u44 Z2132 44),Z2911⟩,⟨⟨Z875,Z4111,Z875,Z875⟩,Z1553,Z2358,Z3312⟩,⟨(R u6 Z1067 6),Z1710,Z2477,Z3545⟩⟩,⟨⟨⟨(R u76 Z503 76),Z3826,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1312,(R u7 Z1978 7),Z2790⟩,⟨⟨(R u7 Z706 7),Z4063,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,(R (R Z2221 u108 108) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4127,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1583,Z2382,Z3339⟩,⟨(R u70 Z1103 70),(R Z1744 u66 66),(R (R Z2562 u52 52) u58 58),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3661,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1155 71),(R Z1849 u108 108),Z2691⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3874,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,Z1375,(R Z2034 u8 8),Z2835⟩,⟨⟨(R u76 Z777 76),Z4083,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1513,(R Z2297 u61 61),(R Z3210 u122 122)⟩,⟨⟨Z986,(R (R Z4147 u51 51) u115 115),Z986,Z986⟩,Z1623,Z2416,Z3417⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3733,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1191,(R Z1902 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z641 6),Z4035,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1406,(R u57 Z2076 57),Z2891⟩,⟨⟨Z845,Z4099,Z845,Z845⟩,Z1535,Z2337,Z3300⟩,⟨⟨Z1031,Z4163,Z1031,Z1031⟩,(R u1 Z1650 1),(R u44 Z2440 44),Z3500⟩⟩,⟨⟨⟨(R u76 Z450 76),Z3778,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u57 Z1229 57),(R u70 Z1947 70),Z2765⟩,⟨⟨(R u70 Z676 70),Z4051,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1423,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z882,Z4115,Z882,Z882⟩,Z1563,Z2362,Z3317⟩,⟨(R u6 Z1074 6),Z1721,Z2485,Z3563⟩⟩,⟨⟨⟨(R u76 Z510 76),Z3830,(R u76 Z510 76),(R u76 Z510 76)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1993 71),Z2794⟩,⟨⟨(R u71 Z721 71),Z4067,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,(R u44 Z2226 44),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z929,Z4131,Z929,Z929⟩,Z1587,Z2388,Z3372⟩,⟨(R u7 Z1116 7),Z1774,Z2579,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1127 7),(R (R Z1797 u67 67) u115 115),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z554 76),Z3854,(R u76 Z554 76),(R u76 Z554 76)⟩,(R Z1346 u59 59),(R u71 Z2002 71),Z2802⟩,⟨⟨(R u71 Z730 71),Z4072,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,(R u44 Z2235 44),Z3158⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4136,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R Z1611 u64 64),Z2398,Z3380⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3690,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1168,Z1860,(R Z2696 u115 115)⟩,⟨⟨(R Z601 u5 5),Z3879,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1382,Z2049,(R Z2854 u115 115)⟩,⟨⟨(R u1 Z795 1),Z4088,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,(R u125 Z2305 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z998,Z4152,Z998,Z998⟩,Z1629,Z2425,Z3441⟩⟩,⟨⟨⟨Z391,Z3746,Z391,Z391⟩,Z1202,(R u6 Z1915 6),Z2753⟩,⟨⟨(R u6 Z650 6),Z4040,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u76 Z1411 76),Z2086,Z2903⟩,⟨⟨Z858,Z4104,Z858,Z858⟩,Z1541,Z2343,Z3305⟩,⟨(R Z1054 u69 69),(R u65 Z1673 65),(R Z2459 u64 64),Z3512⟩⟩,⟨⟨⟨(R u76 Z460 76),Z3806,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1274,(R u7 Z1962 7),Z2776⟩,⟨⟨(R u7 Z694 7),Z4056,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z894 u66 66),Z4120,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1570,Z2371,Z3323⟩,⟨(R u70 Z1089 70),Z1730,(R u57 Z2497 57),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),Z1828,Z2684⟩,⟨⟨(R u76 Z559 76),Z3861,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1356,Z2011,Z2808⟩,⟨⟨Z749,Z4076,Z749,Z749⟩,Z1500,(R u44 (R Z2248 u12 12) 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z973 u52 52),Z4140,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1615,Z2409,Z3386⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3708,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1176,(R Z1874 u5 5),Z2703⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,Z1390,(R Z2060 u72 72),Z2862⟩,⟨⟨(R u1 Z806 1),Z4092,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1528,Z2329,(R Z3262 u123 123)⟩,⟨⟨Z1004,(R (R Z4156 u51 51) u115 115),Z1004,Z1004⟩,Z1636,Z2431,Z3456⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3758,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1212 u72 72),(R u6 Z1924 6),Z2757⟩,⟨⟨(R u70 Z661 70),Z4044,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u76 Z1415 76),Z2126,Z2908⟩,⟨⟨(R Z868 u2 2),Z4108,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1549,Z2351,Z3309⟩,⟨(R u6 Z1060 6),Z1699,Z2471,Z3522⟩⟩,⟨⟨⟨Z474,Z3823,Z474,Z474⟩,(R Z1293 u58 58),(R u7 Z1973 7),Z2784⟩,⟨⟨(R u7 Z701 7),Z4060,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u125 Z1458 125),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z898,Z4124,Z898,Z898⟩,Z1579,Z2379,Z3331⟩,⟨(R u70 Z1099 70),(R Z1741 u66 66),Z2541,Z3585⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3641,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),Z1841,Z2688⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3866,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,(R (R Z1372 u89 89) u123 123),Z2025,Z2820⟩,⟨⟨(R u76 Z771 76),Z4080,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1510,Z2283,(R u125 Z3192 125)⟩,⟨⟨Z978,Z4144,Z978,Z978⟩,Z1619,Z2413,Z3412⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3725,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1186 u8 8),Z1883,Z2712⟩,⟨⟨Z633,Z4032,Z633,Z633⟩,Z1403,(R u57 Z2070 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),(R (R Z4096 u51 51) u115 115),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,Z2333,Z3297⟩,⟨⟨Z1022,Z4160,Z1022,Z1022⟩,Z1640,Z2435,Z3491⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3774,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,(R u57 Z1223 57),(R u70 Z1940 70),Z2761⟩,⟨⟨(R u70 Z670 70),Z4048,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,Z2135,(R u57 Z2926 57)⟩,⟨⟨Z876,Z4112,Z876,Z876⟩,Z1555,Z2359,Z3313⟩,⟨(R u6 Z1069 6),(R Z1715 u2 2),(R Z2482 u108 108),Z3546⟩⟩,⟨⟨⟨(R u76 Z504 76),Z3827,(R u76 Z504 76),(R u76 Z504 76)⟩,(R (R Z1317 u89 89) u122 122),Z1979,Z2791⟩,⟨⟨(R u71 Z714 71),Z4064,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4128,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1584,Z2383,Z3341⟩,⟨Z1105,(R Z1745 u66 66),(R (R Z2563 u52 52) u58 58),Z3595⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3663,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1156 71),(R Z1850 u108 108),Z2692⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,Z1376,Z2038,Z2836⟩,⟨⟨(R u76 Z778 76),(R (R Z4084 u51 51) u115 115),(R u76 Z778 76),(R u76 Z778 76)⟩,Z1516,(R Z2299 u61 61),Z3211⟩,⟨⟨Z987,Z4148,Z987,Z987⟩,Z1624,Z2418,Z3418⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3735,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1194,Z1905,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z642 6),Z4036,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u76 Z1407 76),(R u57 Z2078 57),Z2896⟩,⟨⟨Z847,Z4100,Z847,Z847⟩,Z1537,Z2339,Z3301⟩,⟨⟨Z1032,Z4164,Z1032,Z1032⟩,(R u1 Z1653 1),(R u44 Z2442 44),Z3501⟩⟩,⟨⟨⟨(R u76 Z451 76),Z3780,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u57 Z1231 57),(R u70 Z1949 70),Z2767⟩,⟨⟨(R u70 Z677 70),Z4052,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3052⟩,⟨⟨Z884,Z4116,Z884,Z884⟩,Z1565,Z2366,Z3318⟩,⟨(R u6 Z1076 6),Z1722,(R Z2486 u108 108),Z3564⟩⟩,⟨⟨⟨Z512,Z3833,Z512,Z512⟩,(R Z1321 u122 122),(R u71 Z1994 71),Z2796⟩,⟨⟨(R u71 Z723 71),Z4068,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R u44 Z2228 44),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z935,Z4132,Z935,Z935⟩,Z1589,Z2390,Z3373⟩,⟨(R u7 Z1118 7),Z1777,Z2580,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3616,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1129 7),(R (R Z1798 u67 67) u115 115),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u76 Z555 76),Z3858,(R u76 Z555 76),(R u76 Z555 76)⟩,(R Z1347 u59 59),(R u71 Z2003 71),Z2803⟩,⟨⟨(R u71 Z732 71),Z4073,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,(R u44 Z2237 44),Z3178⟩,⟨⟨Z951,Z4137,Z951,Z951⟩,(R Z1612 u64 64),Z2399,Z3382⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3696,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1170,Z1863,(R Z2697 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3880,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,Z2051,(R Z2855 u115 115)⟩,⟨⟨(R u1 Z798 1),Z4089,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,(R u125 Z2310 125),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1001,(R (R Z4153 u51 51) u115 115),Z1001,Z1001⟩,Z1633,Z2427,Z3443⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3749,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1204,(R u6 Z1918 6),Z2754⟩,⟨⟨(R u6 Z651 6),Z4041,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,Z2117,Z2904⟩,⟨⟨Z860,Z4105,Z860,Z860⟩,Z1543,Z2345,Z3306⟩,⟨(R Z1055 u69 69),(R (R Z1687 u105 105) u113 113),Z2464,Z3517⟩⟩,⟨⟨⟨(R u76 Z463 76),Z3816,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1280,(R u7 Z1965 7),Z2780⟩,⟨⟨(R u7 Z695 7),(R (R Z4057 u51 51) u115 115),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),(R u44 Z2171 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z895 u66 66),Z4121,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1571,Z2372,Z3325⟩,⟨(R u70 Z1091 70),Z1731,(R u57 Z2505 57),Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3632,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1144 71),Z1831,Z2685⟩,⟨⟨(R u76 Z564 76),Z3862,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1365,Z2017,Z2810⟩,⟨⟨Z755,Z4077,Z755,Z755⟩,Z1502,(R u44 (R Z2249 u12 12) 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z974 u52 52),(R (R Z4141 u51 51) u115 115),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1616,Z2410,Z3388⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3710,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,(R Z1875 u5 5),Z2704⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,Z1393,(R Z2061 u72 72),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4093,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1529,Z2330,Z3291⟩,⟨⟨Z1009,(R (R Z4157 u51 51) u115 115),Z1009,Z1009⟩,Z1637,Z2432,Z3469⟩⟩,⟨⟨⟨Z421,Z3762,Z421,Z421⟩,(R Z1213 u72 72),(R u6 Z1925 6),Z2758⟩,⟨⟨(R u70 Z664 70),Z4045,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,(R u44 Z2128 44),Z2909⟩,⟨⟨Z872,Z4109,Z872,Z872⟩,Z1550,Z2356,Z3310⟩,⟨(R u6 Z1063 6),Z1701,Z2475,Z3524⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z3824,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,(R Z1294 u58 58),(R u7 Z1974 7),Z2785⟩,⟨⟨(R u7 Z703 7),Z4061,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1475 u89 89),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z900,Z4125,Z900,Z900⟩,Z1581,Z2380,Z3333⟩,⟨(R u70 Z1100 70),(R Z1742 u66 66),Z2548,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3645,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1152 71),(R Z1846 u108 108),Z2689⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3868,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,(R Z1373 u123 123),Z2028,Z2821⟩,⟨⟨(R u76 Z772 76),Z4081,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1511,Z2287,(R u125 Z3194 125)⟩,⟨⟨Z981,Z4145,Z981,Z981⟩,Z1620,Z2414,Z3413⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3727,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1187 u8 8),Z1884,Z2713⟩,⟨⟨(R u6 Z635 6),Z4033,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u76 Z1404 76),(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4097,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,Z2334,Z3298⟩,⟨⟨(R Z1025 u5 5),Z4161,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),(R u44 Z2436 44),Z3495⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3775,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2762⟩,⟨⟨(R u70 Z673 70),Z4049,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u76 Z1420 76),(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z878,Z4113,Z878,Z878⟩,Z1561,Z2360,Z3314⟩,⟨(R u6 Z1071 6),(R Z1716 u2 2),(R Z2483 u108 108),Z3550⟩⟩,⟨⟨⟨(R u76 Z506 76),Z3828,(R u76 Z506 76),(R u76 Z506 76)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1988 71),Z2792⟩,⟨⟨(R u71 Z717 71),Z4065,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,(R u44 Z2224 44),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z925,Z4129,Z925,Z925⟩,Z1585,Z2385,Z3352⟩,⟨Z1110,(R (R Z1769 u3 3) u51 51),(R (R Z2565 u52 52) u58 58),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3670,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,(R Z1851 u108 108),Z2693⟩,⟨⟨Z590,Z3876,Z590,Z590⟩,Z1377,Z2042,Z2840⟩,⟨⟨Z781,Z4085,Z781,Z781⟩,Z1518,(R Z2300 u61 61),Z3231⟩,⟨⟨Z992,Z4149,Z992,Z992⟩,Z1625,Z2419,Z3424⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3737,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R u6 Z1909 6),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z644 6),Z4037,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1408,(R u57 Z2080 57),Z2897⟩,⟨⟨Z849,Z4101,Z849,Z849⟩,Z1538,Z2340,Z3302⟩,⟨⟨Z1035,Z4165,Z1035,Z1035⟩,(R u1 Z1656 1),(R u44 Z2448 44),Z3505⟩⟩,⟨⟨⟨Z454,Z3783,Z454,Z454⟩,(R u57 Z1232 57),(R u70 Z1950 70),Z2768⟩,⟨⟨(R u70 Z679 70),Z4053,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z886,(R (R Z4117 u51 51) u115 115),Z886,Z886⟩,Z1566,Z2367,Z3319⟩,⟨(R u6 Z1077 6),Z1724,(R Z2487 u108 108),Z3566⟩⟩,⟨⟨⟨Z516,Z3835,Z516,Z516⟩,Z1322,(R u71 Z1997 71),Z2797⟩,⟨⟨(R u71 Z726 71),Z4069,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R u44 Z2229 44),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4133,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1595,Z2392,Z3375⟩,⟨(R u7 Z1120 7),Z1783,Z2583,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
