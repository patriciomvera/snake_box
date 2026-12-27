import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2453387 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 103366442524820) (lf 53332690034775) (lf 3285391)) (node (lf 99516339658901) (lf 105016045559979) (lf 136904835916005) (lf 11274616849)) (node (lf 106113677893785) (lf 105015911309487) (lf 9372022478413690945710) (lf 12080332852)) (node (lf 58827831894059) (lf 14027432133) (lf 2072701) (lf 17046683738))) (node (node (lf 1237127) (lf 104465886920854) (lf 436900847076180048) (lf 12483338298)) (node (lf 100066162565254) (lf 68723839311925) (lf 130857655943338) (lf 786449)) (node (lf 55528894341157) (lf 292768064398032928) (lf 958515) (lf 128655075131446)) (node (lf 11879686309) (lf 16040714443) (lf 572022031244836926) (lf 136355146301546))) (node (node (lf 1417373) (lf 66524279119913) (lf 4280131071041755185188) (lf 16912523388)) (node (lf 10604478619) (lf 139101174472877) (lf 16980484325) (lf 100065759117336)) (node (lf 56628540203047) (lf 9445602264933327044768) (lf 8121147447) (lf 12885606464)) (node (lf 11745452199) (lf 14832836757) (lf 141304224751809) (lf 11745452199))) (node (node (lf 1695919) (lf 106115288703145) (lf 130857454854310) (lf 737287)) (node (lf 12819112095) (lf 69823350956079) (lf 13503516619794991923246) (lf 105564391079976)) (node (lf 57727649128485) (lf 48933166964805) (lf 136904835801273) (lf 16912449608)) (node (lf 3959857203) (lf 66526426882073) (lf 3211535) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 1499191) (lf 53332690001999) (lf 3219847)) (node (lf 810733705035423876) (lf 104466222637210) (lf 136904835915945) (lf 12214255633)) (node (lf 6644080675) (lf 140200551866527) (lf 16040927409) (lf 128654940913716)) (node (lf 129205167055019) (lf 15906480325) (lf 4612235521360850026556) (lf 16643981408))) (node (node (lf 684626317392527492) (lf 31339772813337) (lf 6913040483) (lf 1089622)) (node (lf 3246879176145877778452) (lf 106115557187765) (lf 59930565189677) (lf 15435874321)) (node (lf 125905692565667) (lf 106115691421857) (lf 1007667) (lf 105565599039546)) (node (lf 15906218149) (lf 1712209) (lf 140754603065566) (lf 139654620758136))) (node (node (lf 253969) (lf 66524816023577) (lf 129757943210148) (lf 10201653272)) (node (lf 10537361557) (lf 7084401006900703232156) (lf 16980484269) (lf 10201251864)) (node (lf 127005875314855) (lf 55530505183301) (lf 7986798679) (lf 126456722931776)) (node (lf 16040452263) (lf 52232641372183) (lf 3162371) (lf 16040452263))) (node (node (lf 401425) (lf 136901614280873) (lf 1908841) (lf 15301640199)) (node (lf 14966579355) (lf 69823216705567) (lf 17114718439) (lf 11275075624)) (node (lf 3837174995301750325256) (lf 3837319124235667931144) (lf 136904768684216) (lf 15301640278)) (node (lf 3959840803) (lf 66526426767385) (lf 3326223) (lf 3959840803)))) (node (node (node (lf 1122437) (lf 4353683833214512447510) (lf 69825498701855) (lf 1187973)) (node (lf 47830836387863) (lf 1548349) (lf 16712016041) (lf 12885426193)) (node (lf 11476983971) (lf 9371810785588751548590) (lf 1153052362330144944) (lf 102266795671606)) (node (lf 1053944579064430763) (lf 6376005711) (lf 140754468831420) (lf 128658162139236))) (node (node (lf 630801) (lf 66524816023607) (lf 7181459523) (lf 15301640197)) (node (lf 119309428007063) (lf 103916399665325) (lf 68726792429613) (lf 16643981329)) (node (lf 125906229502117) (lf 141300197744825) (lf 8121131109) (lf 12483035194)) (node (lf 7449468971) (lf 14027448525) (lf 140203706269886) (lf 7449468971))) (node (node (lf 1302673) (lf 101717107974297) (lf 1892455) (lf 12214919222)) (node (lf 12684894365) (lf 1564735) (lf 1957999) (lf 126454038577176)) (node (lf 127005875364007) (lf 47833655337027) (lf 545000433883349080) (lf 139650862661696)) (node (lf 35737416605737) (lf 531473140380385302) (lf 3227907) (lf 35737416605737))) (node (node (lf 1450129) (lf 136902151184537) (lf 66527500755017) (lf 15704342535)) (node (lf 8191210140627843104918) (lf 106115691405487) (lf 17114718383) (lf 136350717116456)) (node (lf 128105521160359) (lf 13826097355) (lf 8389615707) (lf 16912449622)) (node (lf 4279914871868140961828) (lf 68725987057755) (lf 3178785) (lf 4279914871868140961828)))) (node (node (node (lf 73735) (lf 104465954168998) (lf 69825364418591) (lf 12080021509)) (node (lf 84023517546408279781031942) (lf 68723570860085) (lf 130857723322570) (lf 704529)) (node (lf 55528088969251) (lf 35738356228129) (lf 1153051262549885104) (lf 12214550582)) (node (lf 11879686315) (lf 14966989007) (lf 2089087) (lf 128658296356966))) (node (node (lf 1679505) (lf 35737953542185) (lf 4280131071041755430980) (lf 15704342533)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 15906726061) (lf 17046683665)) (node (lf 8412526040113757855876) (lf 7121298999747529801888) (lf 7852564533) (lf 136351925076026)) (node (lf 11879702699) (lf 1777813) (lf 17249067257) (lf 11879702699))) (node (node (lf 1433735) (lf 136902151184567) (lf 4353927054535982366758) (lf 589831)) (node (lf 1302559) (lf 69823350956091) (lf 69826438324303) (lf 139648178307096)) (node (lf 1384489) (lf 56630687899719) (lf 545000433077911608) (lf 15301640264)) (node (lf 12953460909) (lf 66526963769431) (lf 3244301) (lf 12953460909))) (node (node (lf 1220629) (lf 9150449853405299277976) (lf 66527500738601) (lf 17046683655)) (node (lf 53330676293661) (lf 106115691372703) (lf 140203773485263) (lf 102266661453876)) (node (lf 8560081976655523119240) (lf 14027432139) (lf 8523833403) (lf 15435874394)) (node (lf 103916265447589) (lf 16980353229) (lf 3309873) (lf 103916265447589))))) (node (node (node (node (lf 1335429) (lf 101167217803412) (lf 53332690034767) (lf 3309935)) (node (lf 10537345173) (lf 103916399583387) (lf 128108608659625) (lf 11275477032)) (node (lf 725166411895472272) (lf 105015911309471) (lf 16040960233) (lf 12080382004)) (node (lf 10994736874783114616866) (lf 14832771277) (lf 563017031416119388) (lf 15301640288))) (node (node (lf 1368199) (lf 1515577) (lf 436900847076180000) (lf 12885991488)) (node (lf 1253401) (lf 68723839311917) (lf 1941613) (lf 1187936)) (node (lf 99517145063587) (lf 292766964886405152) (lf 1007735) (lf 136351656640566)) (node (lf 12685025453) (lf 14966972615) (lf 4686022498755334094910) (lf 138554169589866))) (node (node (lf 1679517) (lf 66524279119897) (lf 128108474179749) (lf 17046683653)) (node (lf 12483526811) (lf 139101174472861) (lf 15906676941) (lf 102264782405656)) (node (lf 100616656707747) (lf 9445602263833815416992) (lf 8523800679) (lf 12885639232)) (node (lf 12819226795) (lf 14564237461) (lf 17249050817) (lf 12819226795))) (node (node (lf 927837191354318982) (lf 106115288703129) (lf 127558852591782) (lf 1106010)) (node (lf 14966595743) (lf 69823350956063) (lf 16040943847) (lf 11274879016)) (node (lf 3837174995301750325284) (lf 57729796874311) (lf 140754200363224) (lf 17046683720)) (node (lf 3557187619) (lf 66526963769417) (lf 3244303) (lf 3557187619)))) (node (node (node (lf 73733) (lf 34638441930775) (lf 69825498701911) (lf 1089543)) (node (lf 1237015) (lf 855787295844155546) (lf 16712016101) (lf 12215001142)) (node (lf 3422871587) (lf 140200551833775) (lf 17248919785) (lf 136351522422836)) (node (lf 129205167022243) (lf 15906611405) (lf 563013732344234044) (lf 16912449632))) (node (node (lf 756683911430455428) (lf 66524279136309) (lf 7181475939) (lf 737285)) (node (lf 3246879172297385738248) (lf 106115557187757) (lf 68726792478797) (lf 15436226662)) (node (lf 125906229436579) (lf 141300197744829) (lf 811059) (lf 12482838586)) (node (lf 15906349229) (lf 53331750412361) (lf 140754603065534) (lf 139654889193596))) (node (node (lf 385041) (lf 66524279021593) (lf 127558718357668) (lf 11275395112)) (node (lf 12684861595) (lf 9298023808194401632412) (lf 139104127590605) (lf 10201284632)) (node (lf 100617059360931) (lf 15369609413) (lf 7986798647) (lf 128655746220096)) (node (lf 16040583343) (lf 531476438982516806) (lf 3187075) (lf 16040583343))) (node (node (lf 663569) (lf 136901614280857) (lf 66527500755045) (lf 15301927012)) (node (lf 12819095703) (lf 69823216672799) (lf 16040911055) (lf 125355600674856)) (node (lf 3837174995301750308872) (lf 3837319128084159971336) (lf 1153058409375531192) (lf 15435874390)) (node (lf 3959840787) (lf 16711884953) (lf 3227925) (lf 3959840787)))) (node (node (node (lf 1220741) (lf 4353710855362368028694) (lf 52232909938767) (lf 10200743941)) (node (lf 47832447000599) (lf 35738222026805) (lf 1925227) (lf 12886089792)) (node (lf 93469629776035) (lf 9371810785588751548574) (lf 1071986469257216176) (lf 105565330604086)) (node (lf 3288703013) (lf 7449747535) (lf 140754468700348) (lf 136354743648356))) (node (node (lf 9887797121271134814212) (lf 31339772715033) (lf 7181459491) (lf 15301910628)) (node (lf 88520954912905) (lf 103916399665309) (lf 15906726117) (lf 16644186232)) (node (lf 6641602578041397330052) (lf 106115691323553) (lf 8121131061) (lf 125356808634426)) (node (lf 7449468967) (lf 114912791199888) (lf 141304359002361) (lf 7449468967))) (node (node (lf 1433745) (lf 136901614297269) (lf 4353927054535982596166) (lf 12483354682)) (node (lf 14832378013) (lf 35738356244535) (lf 69826438324327) (lf 128653061865496)) (node (lf 6715398561535624495238) (lf 56629748359235) (lf 545000433883349048) (lf 704584)) (node (lf 11215908654132681342992) (lf 4353854988144777674774) (lf 3350935) (lf 11215908654132681342992))) (node (node (lf 1712273) (lf 136901614182553) (lf 66527500754985) (lf 15704580202)) (node (lf 1318945) (lf 106115691405471) (lf 140203773485287) (lf 138549740404776)) (node (lf 101716705222821) (lf 5436448837) (lf 8389615675) (lf 17046683734)) (node (lf 4279914871868140961812) (lf 53332555816989) (lf 3277089) (lf 4279914871868140961812)))) (node (node (node (lf 188423) (lf 104465954168982) (lf 17047478478) (lf 12080685108)) (node (lf 100615985504407) (lf 68723570860077) (lf 130857723322538) (lf 1187926)) (node (lf 29140078370853) (lf 2398355985748246003744) (lf 974965) (lf 12214599734)) (node (lf 11611234469) (lf 16040730831) (lf 572024230805094494) (lf 136354877866086))) (node (node (lf 1286277) (lf 35737953542169) (lf 4280131071041755430948) (lf 15704563818)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 139104127639781) (lf 17046839422)) (node (lf 1368103) (lf 9445602264933595545776) (lf 8523817079) (lf 138550948364346)) (node (lf 11879702695) (lf 1810629) (lf 141304358969537) (lf 11879702695))) (node (node (lf 1695879) (lf 101717107875993) (lf 4353927053985891008550) (lf 1105992)) (node (lf 4228112407) (lf 35738356211759) (lf 69826438324271) (lf 98967321215016)) (node (lf 57727649128487) (lf 56630687948871) (lf 544999333566283832) (lf 15435874376)) (node (lf 12953460905) (lf 53332287348761) (lf 3260685) (lf 12953460905))) (node (node (lf 29138736029715) (lf 1531963) (lf 57731139051561) (lf 17046757502)) (node (lf 53330676293657) (lf 140200686117047) (lf 140203773485231) (lf 105565196386356)) (node (lf 8560118005452542083208) (lf 13758980293) (lf 8255266907) (lf 15704342618)) (node (lf 103916265447573) (lf 16980353181) (lf 3277119) (lf 103916265447573))))) (node (node (node (node (lf 1335431) (lf 103366241058964) (lf 69825498701915) (lf 3252619)) (node (lf 12147957909) (lf 105015911211163) (lf 16712016103) (lf 12080021521)) (node (lf 864779649745649808) (lf 140200551866551) (lf 17248936173) (lf 125356405981236)) (node (lf 102815948431523) (lf 15906513101) (lf 563017031416119356) (lf 15435874400))) (node (node (lf 1630343) (lf 35737953558581) (lf 436900846807679008) (lf 1089608)) (node (lf 31338296188951) (lf 68723570810925) (lf 68726792478821) (lf 15301640209)) (node (lf 125905424130211) (lf 106115691421881) (lf 974899) (lf 138550679928886)) (node (lf 15906250925) (lf 16040714439) (lf 141304358887615) (lf 139653681234026))) (node (node (lf 1679533) (lf 35737953443865) (lf 130307497435301) (lf 17046741118)) (node (lf 6241394717) (lf 139100905971885) (lf 15906676909) (lf 105563317338136)) (node (lf 127004935774371) (lf 1613893) (lf 8523800663) (lf 12885688384)) (node (lf 16040452267) (lf 14832672917) (lf 17249018049) (lf 16040452267))) (node (node (lf 139273) (lf 136902151184565) (lf 1071984270166769830) (lf 786439)) (node (lf 10671579287) (lf 69823216705591) (lf 17114718443) (lf 11274993704)) (node (lf 3837138962656239321096) (lf 3837319128084159971396) (lf 140754200363192) (lf 737366)) (node (lf 3557187603) (lf 53332287234073) (lf 3260687) (lf 3557187603)))) (node (node (node (lf 172037) (lf 4353710855362368127014) (lf 53332690001951) (lf 1106053)) (node (lf 47830433718291) (lf 103366643761306) (lf 15638241449) (lf 12482723857)) (node (lf 11208532131) (lf 140200551833759) (lf 17248919729) (lf 138550545711156)) (node (lf 837765199746654370) (lf 8707854109071898132676) (lf 141304224653533) (lf 17046683744))) (node (node (lf 237585) (lf 35737953558569) (lf 6778806339) (lf 1089626)) (node (lf 3246879176145877778440) (lf 106115557187741) (lf 68726792478765) (lf 15704342545)) (node (lf 125905692598437) (lf 106115691389105) (lf 549504033510670386) (lf 12482953274)) (node (lf 3288719399) (lf 53331750395977) (lf 140754602934462) (lf 3288719399))) (node (node (lf 647185) (lf 106115288719541) (lf 129757741613220) (lf 12080021511)) (node (lf 14832345243) (lf 9298010295745849426076) (lf 139104127590573) (lf 10201333784)) (node (lf 127005338427555) (lf 125358017388676) (lf 7986667575) (lf 136352327729216)) (node (lf 1450033) (lf 423386749323493398) (lf 3195139) (lf 1450033))) (node (node (lf 1187977) (lf 106115288604825) (lf 57731273498697) (lf 15435874311)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 16040911023) (lf 126455112319016)) (node (lf 97318121824421) (lf 3837319128084159954952) (lf 8523849851) (lf 15704342614)) (node (lf 1482805) (lf 16644776088) (lf 3227927) (lf 1482805)))) (node (node (node (lf 1351813) (lf 105015777091751) (lf 69825364451415) (lf 10201636888)) (node (lf 47832446984211) (lf 68723839311931) (lf 4501501009324950700106) (lf 589841)) (node (lf 1351717) (lf 9371810785588483047582) (lf 1153052362329948336) (lf 12214403126)) (node (lf 4094009381) (lf 14027448523) (lf 139104060407996) (lf 138553766936676))) (node (node (lf 1286289) (lf 66524279136297) (lf 1876069) (lf 15435874309)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 16980484331) (lf 16912449553)) (node (lf 8412490009117514285188) (lf 106115557171377) (lf 8389566565) (lf 126456320278586)) (node (lf 7449600047) (lf 1810649) (lf 17249067261) (lf 7449600047))) (node (node (lf 1695889) (lf 106115288719529) (lf 4353927054535982596134) (lf 12885426183)) (node (lf 12684861589) (lf 35738356244527) (lf 61030076833871) (lf 136349643374616)) (node (lf 8486285992611741450374) (lf 47834058006599) (lf 545000433883217976) (lf 737352)) (node (lf 11879702697) (lf 1777753) (lf 3178765) (lf 11879702697))) (node (node (lf 1543675923) (lf 7084382990303170461848) (lf 57731273269289) (lf 16644104312)) (node (lf 53330676293663) (lf 140200686117051) (lf 131407411994831) (lf 139649252048936)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 8523833451) (lf 786522)) (node (lf 4279896855820162596884) (lf 68725987057741) (lf 3162411) (lf 4279896855820162596884)))) (node (node (node (lf 581639) (lf 101167352037526) (lf 14966964382) (lf 12214255621)) (node (lf 86871620378758) (lf 68723570860061) (lf 1071986469458493610) (lf 737297)) (node (lf 55528357437477) (lf 292768064666533936) (lf 1007733) (lf 125356540198966)) (node (lf 12684992683) (lf 13893198023) (lf 572024230805094462) (lf 138553901154406))) (node (node (lf 1417349) (lf 66524816023605) (lf 3984965149814424109092) (lf 16643981317)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 139104127639757) (lf 92369177608216)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 8121147495) (lf 139650460008506)) (node (lf 12819243183) (lf 1810581) (lf 17249067201) (lf 12819243183))) (node (node (lf 1433759) (lf 136901614297257) (lf 131407277777095) (lf 704519)) (node (lf 10805829787) (lf 35738356211743) (lf 69826438291535) (lf 100066832859176)) (node (lf 57728185999399) (lf 13826056326) (lf 141303956185305) (lf 15704342600)) (node (lf 7084346957107568115856) (lf 66526426882121) (lf 3293453) (lf 7084346957107568115856))) (node (node (lf 29139004497941) (lf 4501284810151336230954) (lf 66527500509225) (lf 10200743953)) (node (lf 87045020344130017658339344) (lf 140200686117039) (lf 140203773452495) (lf 12080185396)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 8255266875) (lf 16643981402)) (node (lf 103915996881045) (lf 138553297830044) (lf 3342673) (lf 103915996881045))))) (node (node (node (node (lf 10872733828) (lf 846777897163456660) (lf 53332690034719) (lf 3187075)) (node (lf 12147990677) (lf 104466222637226) (lf 15638257833) (lf 12080783412)) (node (lf 2617548835) (lf 140200551866543) (lf 17248936169) (lf 126455917625396)) (node (lf 102816082649251) (lf 14832738501) (lf 563017031415988284) (lf 15704342624))) (node (node (lf 40134926082057) (lf 31339772813353) (lf 436899747296051232) (lf 704517)) (node (lf 48930482233367) (lf 68723570810909) (lf 59930565189709) (lf 15302008932)) (node (lf 99517413499043) (lf 106115691421873) (lf 1007715) (lf 139650191573046)) (node (lf 12684992677) (lf 16040845519) (lf 141304358756543) (lf 138555109113976))) (node (node (lf 918828892453732484) (lf 66524816023593) (lf 129757943210180) (lf 1187975)) (node (lf 10805813403) (lf 139100905971869) (lf 16980484301) (lf 10201137176)) (node (lf 127005338443943) (lf 55530236715075) (lf 8523800631) (lf 125357211287616)) (node (lf 12819226791) (lf 120960776175764) (lf 1157564759124410560) (lf 12819226791))) (node (node (lf 270353) (lf 101716973658265) (lf 130857387475110) (lf 1106016)) (node (lf 12819095707) (lf 69823216705583) (lf 16040943791) (lf 11275026472)) (node (lf 3837174991453258285064) (lf 3246987285079943315464) (lf 140754200232120) (lf 786518)) (node (lf 3959873587) (lf 66526963769369) (lf 3293455) (lf 3959873587)))) (node (node (node (lf 303109) (lf 4353710855362368126998) (lf 69825498701903) (lf 1089553)) (node (lf 30238650343447) (lf 104466155389082) (lf 136904835899561) (lf 12483436602)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 1153052362330144976) (lf 139650057355316)) (node (lf 1053937981860438178) (lf 5436465223) (lf 140754468831452) (lf 126459138850916))) (node (node (lf 368657) (lf 35737953558553) (lf 7181492323) (lf 1089632)) (node (lf 3246879176145877762056) (lf 139101174472891) (lf 68726792429645) (lf 15704662122)) (node (lf 125906229469349) (lf 106115691389089) (lf 8389599349) (lf 12482986042)) (node (lf 4228259887) (lf 12396644407632502292496) (lf 1153061708313116862) (lf 4228259887))) (node (node (lf 9961593105864873607174) (lf 101717107974313) (lf 1062977070777794724) (lf 12080701492)) (node (lf 10805813397) (lf 9298023808193998979228) (lf 9298226494919463764140) (lf 125354526933016)) (node (lf 127005875298467) (lf 1630279) (lf 2039929) (lf 138551351017536)) (node (lf 35737416622121) (lf 531476438982516758) (lf 3219847) (lf 35737416622121))) (node (node (lf 1319057) (lf 136902151184553) (lf 57731273498665) (lf 15436144742)) (node (lf 14966841503) (lf 106115691405495) (lf 17114718415) (lf 128654135607336)) (node (lf 101716705222823) (lf 58829979639883) (lf 8389615723) (lf 16643981398)) (node (lf 2213861519564692815892) (lf 1810525) (lf 3277083) (lf 2213861519564692815892)))) (node (node (node (lf 1613957) (lf 101717107859607) (lf 69825364418639) (lf 11275378728)) (node (lf 47832447049751) (lf 33539064504365) (lf 131407546245323) (lf 1187912)) (node (lf 29139809902627) (lf 1581121) (lf 1153052362061512880) (lf 12214517814)) (node (lf 7315365933) (lf 14027448519) (lf 1153060608667254972) (lf 139653278580836))) (node (node (lf 1417361) (lf 66524279136281) (lf 57731139264549) (lf 15436128358)) (node (lf 7969714099905612644488) (lf 139100906021037) (lf 15906726093) (lf 16912621692)) (node (lf 8412526040113556504708) (lf 141300197728441) (lf 8389566517) (lf 128655343566906)) (node (lf 4058562945784431853606) (lf 1777861) (lf 141304359002305) (lf 4058562945784431853606))) (node (node (lf 1302663) (lf 106115288719513) (lf 4353900032388126785574) (lf 12886007872)) (node (lf 14832607389) (lf 35738356244511) (lf 61030076833839) (lf 138548666662936)) (node (lf 8486322024707295297670) (lf 56630151028807) (lf 4464643554372395663416) (lf 786504)) (node (lf 12953460911) (lf 53332287348809) (lf 3195149) (lf 12953460911))) (node (node (lf 1812111379) (lf 9150449853405433594024) (lf 66527500738633) (lf 16912539772)) (node (lf 53328528777241) (lf 106115691372719) (lf 131407411994799) (lf 100067638165556)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 8523833435) (lf 15301640282)) (node (lf 4279914871868140847124) (lf 68725987057693) (lf 3178801) (lf 4279914871868140847124)))) (node (node (node (lf 1122439) (lf 855785096552431766) (lf 17047478430) (lf 12214902838)) (node (lf 100065759912070) (lf 35738221977645) (lf 129758144315562) (lf 1187930)) (node (lf 55528894308389) (lf 292768064666533920) (lf 958563) (lf 126456051843126)) (node (lf 15906218155) (lf 14966972619) (lf 572024230804963390) (lf 139653412798566))) (node (node (lf 1679493) (lf 31339638497305) (lf 4280113054993776934948) (lf 16644087928)) (node (lf 10404368998033204142098) (lf 139101174472885) (lf 139104127639725) (lf 98966247473176)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 8121147479) (lf 12885491776)) (node (lf 16040468655) (lf 14832836805) (lf 17249050873) (lf 16040468655))) (node (node (lf 1695903) (lf 136901614297241) (lf 130857454854342) (lf 1106006)) (node (lf 10805829783) (lf 69823350956087) (lf 69826438291503) (lf 102265856147496)) (node (lf 26940786647049) (lf 44535120453701) (lf 141303956054201) (lf 16643981384)) (node (lf 3691421747) (lf 48934106505241) (lf 3162383) (lf 3691421747))) (node (node (lf 10182728842672787832836) (lf 4501275802401721630746) (lf 15638257893) (lf 10201735192)) (node (lf 106113677910169) (lf 140200686117023) (lf 140203773452463) (lf 12080300084)) (node (lf 8560118009301034107016) (lf 15906480331) (lf 8255135803) (lf 16912449626)) (node (lf 103366442524836) (lf 1826911) (lf 3318163) (lf 103366442524836))))))
set_option maxRecDepth 524288 in
private def p2453387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a46dc29111fe16fc0af86af0856236c234843a91b71a5c0af86af0856236c21d490589a6114a46dc43500e601c423686ab11c2145c46d84d111d61aea47fc6af119a1ada475c40b0b35233629a88ea82bf2334359890711fe04544828683023e1a1c0af831b87d619fa0afc6930d06242403c869b022a0f5412289110116024c0ff868b0522086c168890f048a02bc0af831a9217009c12280ae9213045410148ff920e1a4c47f88cd0d66088c485868704a609ac345867f121a1a3c16981e71212083a488c3d50152243e07d86a2921b233435988ff120e1a4c485868704d619fc13486830ac2157c1118115086a0f5403886a30d2e03ec01380af00f2081415a88b492171584111811500e201b408f868304ba09cc0bc868b0cfe04ec0ef82111213024c34d4907919a1acc483826f04ca1a0c08f8686920f2334359890708d2104a483c8cd0d66104c08a88cd0d662414341811f0d0e10d4038806f007200dc2ae834306820afc2678485119a1acc2ae868311fe1abc215807300e2015402986ab0a2a1344280845505f604fc345490580e201b4248817e92070a44480c25303fd23fe46686b3086a238434d48fd80e201b412e817e91f714c447cc53d11f123361ea88cc91f311ac2a848f7886a14ec29e86bb0d5623dc2ac846911b523de2a0868b0a7a1aac11182470d0601c4036814902e923d6269845491e709341a148cd822a233434d48f184961562466c53100e201b429f88f10d06154423488cd02fd23c629888ef88f21542475c56f11d510e61a4843891db0d1c1a8836891d712942c248e9827e115a473c4850b7e1592472c07300e2128c28c48e391b61aaa470c5450a921aec355848511b5237e2df858e8b9b18242e640f981f21f463e8804e91bb0ffc21148db80e601c401c803709d220242678512832b06540c9832291b3077c10748d780e201b429885390d661a1c248826902fd231e038806f047a08ac463869291ab0a4c18f47cb847a078414987ca901301cc03885b5101117562ea803291a710ac039807109461464274846908a61aaa468c2910b0d233e14c8586919b088c41d48cb82fa052434545cb849215522e4c5cb0b9123261ac83ca918f1a2c401c2fb0681180e15085868bcf090440144e1809e13842f385ff0c05231621588c3894a10e210bc10d042e080a416c5c31182207c263882c9183164c2c883fb10b922fe12a88bd829205f240fc2c3103d0e061c28381088d0536276814d08c122ee12a8218917313b428b48b789d21aaa45ac037007201cc267851891671d8c23d8796916311a400a80170c4a11ec2258632915f0b0c2c948ad847e009c05748ab91561d6c23d86ec915711b423786e291530bec2d648a7848e1562452c13b02cd217e1ee885e897f15dc2cf40d381a60e2c25f48a383b60cea450c533047a20ea44fc3d90aa922762bb887a913714f444cc4710aa1225e2bc859e912b13442cd489388fa1562448c4e908c1223e1728840911b0f542aa488b88f2154a444c26b0ac9221e09d821c910b0b7c106488389ca1fc243dc54710f52206245856490ff0b7c420487d84d6159a43dc2df0b3d17ee2f286010bf521e6097848d089121de16c859e90eb0b142c848738486210a1c9c53b0aa90e461c8839290e30aa40ff45e984c2076c19c45d3809e174c2f448018a6e2002437c2d10b3d13762a184dc90db094c2b4486b856a1652434c4c3008d219e15f859290cb14ec2cf44dd89ba166a431c4b30a252186150831e90bf14fc2a8485d898e12fa42dc2fb104d21661ac84418852115a21ec43d0a3e110242bc2ef043521560a4846090a70c14144485189fa16a2427c1c700c521361f88422909712142b1484984a6159a1c9c3930b35211e1328566908b150441e48438a661552420c40b107f15142cf483d8a5e155241dc53f0aa920e620a859e906f094c10d4835852a161a419c4cd008d20c6244826f0ac920be27485aa905b0fe42c7482b84ca15923e6c2f50f9920a6202859e904f093410d482584de208e0ed817c904313a42d4481f8582011a40ec24f0439206e007800d03e920661348568902f14c42ab481587e2161a0fbc2590ac907be0f7852103ed204e2db858e902309642b3480f8902158a406c4bb0b21202e13284138b8a15921adc54908260d6c1e5480989d2145a403c2bf06852016129821c900714cc2ab480183c20a640f847ff885210ea3fec44b08920e2426280468fe70e943f947fb89fe0e9403147f9831612823fbc1450912118a3fac4e309411fce0e580628fe316e42d447c78a6e1f1a3f7c13f08a91fb62da85ac8fd716d427785a88f871f0c00047e98b6a16aa3f3c093041d1f9609f820c8fc7024c1e747e189ca16aa3efc5710ee91f7615c84bc8fb7126c25081ab06fe011a3ecc5b50b211f5e25a85948fab139424d47d38b6a163a3e8c5e10b9f00cc2e785d68b93172400047cf800200cc2e486070ba912fe2648046897b12fc25e80468f9b0aa414447cb8a6607c23e4c54705ca16723e3c2a10b091f162a484528f87013c2e686090bc11f062f0804e8f7f08c42a9455b83ce14b22acc55b0a3615623dec14908c51eee09182028f7308f438947b78e26091c36e47b58f661d9c1f187528f670f641ee87568f631ebc389823d0ded1ebe11582310df51eb63b483d90f05) (q (ReplayFast.packedGroup 6 0x18242eb89b3095a12ac01949bd87ce15524ddc0e90511034e2c880d30b2526e625b84b9008d177e2ef804e936f067c0c7492586b224924dac3f7054e161a4d9c5850b060a9c15283f5006526c6208859e8bff01f415381f28bbb00cc2ff85dc935f10541e549a983be153404989a8933f09bc4cf49ad8ada16122fdc5fb009d17362e680009357044414349a9845208424d3c571134b0fc42c149a383160a1a4d0c0dd018e040a44cc3dd1131267e2e2899d892215924cdc48f0ac926662488568932f04bc4384995851e0a1c06587da87930f241084869898a21a24c9c14904311f263e4859d13230b64389498f931e151c2a68772931f1c5c2a28726931b1c442a6872c931714fc2a0871688331e7c2a2876a8627053c11043118626017418842eb85d610642cf40ab81260f7c1e840a9815602a407d86e9004e1d5a4c4c35d072e0e94289498787f60fe4023498580860114164498385f2026c10d4981885e14b21c2c385076525fe217845492fb079c4bdc2d304190d86248890c86bf0d841af842092f304540b3497783ce25d62a587e4909f008c427497389e20c1c2d549718916113a4b7c1e103be1c424b6c42908561e622efc6070bbd25ae1ac8969880225924b3c5310aa1243e0f081f0900716dc111890f10061a2a4b2c5490795116609f8458900f1704403868692c7077c3f349618b72158a4acc56f12b123ae2b688ea92bf15b42c1495d89c6117a431c07300e2138c431495b81f60c7a4acc4a50b05255e2e2884a92ab171442349538ada249a4a8c47d0d2d0e4e2978392929701cc03884a30a2a1464271847f0d5e1294353492b8aea1672472c4f30b51234e1f185588b1b163435388d30d6614c44a586a31256239441086bb0a761a5c47b83e30aa120862da882091cb234c35986a30d3e1aac29e869b08020f64472491780e601c426884d30a2a12d435748d39296163435383b5125600dc01a8951122e1aec2d685670ac616a411184910a061a0c2c88291064a234c1648687060a14e408f89230d15245e4a586a30d3e10142bb8951076a245c42586ab0a86166a48bc07300e2134428a8917096a1aac26986ae92a316fc4a544bf880a12fa4a5c03500720ff24a0c9290d0d163601a80390b1a0ff248ec4d10b39179e1f485588b1b179c4a786b31282163424685c308d21a8c34b891d0d0525062f3807300e225022f3c4d10d3e179c27284e30d761aac4a586a2929f130403980710b7e25362458518929710142a1891b8aee166a2f3c4c109a21a7c03980710d5e15ec2f3847f09d2146435d85bf0d661a8c29d84050b35179e260807300e2014c02a86ab0a0216d428c86a308d2122c24686b30d2e1a0c29e83e31236179c343491b898201cc03885b50a32122c359869707c6123434184690fb20afc48d480780e201bc1328806921f088c463890f0d0d178e2f1804e928f11a44a3494988fe111a4a3c51708e222da4a2c4c10fb12386039807108d223824a1c4d30b3525062608514927f0b942cf493d8a6210ea404c46908e22024355493b8b6e22a249cc54d126f10041e7458b854214dc2c5492980de01b413583eb125124d62b88582926719fc04282630179233e2b988ce908b08c442248358ae620d2498c57305321622497c3e1107524b627484e50d5610bc357492b80aa014420e4929810a02f2493c2a10a6e161a401c07100de16dc4014925885e114a491c1df03e1248616885aa923f0f8c34b491d87c6246e4538692923314e408f87fe8b1b01cc03885170b1a144a48bc07300e216fc48ac4850a2d244e08f81f0887b047c21e4911885214b2487c07100de088c11888070d2523fe2a488c891cb232434b48e381f6108a470c5170a3213a426086ab08d61a9a3f1c54d0fc5234e2b3832500a6014415a8849061d22f6039807109ca12d428a45cb894a10ea0afc15f0d2d1586038806d04ba22f20afc15f0d5e10ac2b0843b0d5e01cc038805500a6128c2e5855d090a140428a45618ac210d4470815f0d5e01cc03885b90aca121435583590ffe128c28a84d111a5235e26885a88ac3057c357842b0abe1584472843a8b97129447285bf0d6d07f60fe867f07aa0fac359869b0d2e14c429f84770aa107f60af843507aa01cc0388039006e235c0fe86b7099e172c35988e308d223fc28c490d84d2159247fc69b08d21a8c03980710a2616e426886bb0d5e15bc21a88e111d5238e357842b02be1adc465c5350875172e35b85350d5e10ac2e586bb087614ec29a846908f211ac34186ab0aaa01c40368223046e232a2e5c6af085610d421d846908d6238a0fec5cb0b6a07f447f490b829e119a483c14f08c5172e0fe85cb11ff0f042c945cb8d760f542e548f788ee1a5a46bc1fd07aa1abc25184a50d6e1f6435d88d70b9716fc2e186b30d2614c429d85ca91bf0b6441448d783fa128c35784a50b221ada0fec6af07aa235c35988f7094a1adc47f81fd03f6236c46f48ff91ae1acc148807902be23fa47bc8d70d660a4403c815f11ee23fe343824303dd23de29886af085607f40fd88db0875237e29882bf0d26092447b855691b701c4036846908f205fc34148d78d360a4447f88d709460f0446f48d78d460a4447f890700f2236c29c868703fa0afc46b869292130b6442048d781f61a5c1ea88d712161a0a483c6af0af6) (ReplayFast.packedGroup 6 0x1d1c12c8a290aca1e4426984850f1d1eb64fb86ea871f0e3c3d6870d0f4e27dc37947ad8f5a1b6c385898311dd1eb651587ad1481290e17482e70fa129060f0852c8f5b10ac52086830c2e1bc43778a29143a1eb2520c67b148227dc3a64a41885627dc51cc63f0d6628a43d049f784821eb21c7c9ed14560e3c31487730ee21b9434d86ff0cf61d04514876d13d6166c38b84d304b213843b5438f94560e3c1ea89f70f161c3437987ab07b619ec51f8a3193d61c924fbc3d514621c0c1ed86bf147627dc3874a3187aa28ac51883db14721bd42cf89f705b228fa51cca411472289c36c4a418cf6285e51f89f7945609ec50b8a2713ed28fe2b3825904be1b12518c78d0c5e1a8c374867b0e8a28a43c3859b09a6212c3c2438f94560e3c5184a3d87d628ee12f8566871f28ac1c7870f0e1a2104343861b05ca0b6437b86fb04b228a42b287090b36134c24287069467242437d438f945607841c786f50de614b430b868308561bbc51489090dc10e3e515838f03c214b451988410f5528ce21588411475289e1f58a26871f0784515852d08520e3c3d5879d0cf60b943a7872504b213862428564871f10ac2148a2b07960f3c06d8a37146610841c784e11477191435d87a5145228e633d875089c3007417384e10b3528ce1e58a2b146528de0358067084928ce1f7834f085628cc3d28a35896a163a519c4290cf6166c2688a330c6e1aac4b68a290e9128ce242845e94631e2c31786a30dd21c0c33d81e10e8a28a43c3842b0a5928a651483fb07f212f440f8590945f1e0c3b484010eed1a7e34f80050bd928b612f8564945715e42bf87809453163c2c982c30979289e1388566944b27ac38d4a2380fe17442f94a218e02100437f4a1f8522243a50eca1d048e08f436d4a1d8dc2090437d4a1b943608d412086f694371b6c11586dc943309042aa4a17942e264233dc2930cf5285e2bc85770e5d28562bc899093db27b450a8775082a1d9a50ac40508161d924f6c78d0ee610043c04991932227b2509c78907e21df24cac18b13291eb62aa85530f5a11e45044a11810e0af41004a0f81260f4a4fbc9f70db1283650686dd04961b02506c237046a1af2505c721094a1c72504c6e907c61b8a503c0e9018128163c683f10f01280e071810294030d2c22649ff838a072408949fd8f2623343d049fb937212624fcc061073e128433b818c93ef1b0c4f586c093eb0f7c3f149f38ae215bc3bd48f5885e150c47a49f185b20b9438949918b3e27ac4c849ef8f4a12943cb48c392da230a4f6c72910f61c424f5c547127d23a63cb86f50f3e1c9c214854b11d1107e00a80130405106e20f805f083527a62b9856d0e792776076809c93ab27744ea49e781da0282015c06d005527963c183f10eed278e36580930e3127764ee876707c21b32333c9e10cce160c2c282990e060fc438049e18ae215cc39749df8332126a4eec3d907ce1b224edc64b13b30f6400349d78bda0fc432549d58f121dbc1ed86d493071c0c37f83d90e1519be087866e926b1afc12f86f69133047c40047ff8e3a097c36747e5840608040d381348ccf199c49a872e8cf7078411c89128cef12640cf84a08ceb152c335467381f60914191466f833604ca335c1e705a608b43f246678e62198e1f8872e8cbf0f6c3f1465b823a1ffa069c5c301a5195e29e88988ca714bc4c140078c52001a328c6230cad193e30f86508c831904333464b8c5e198a324c63f0cb5191e32286528c7718ec327462d8c4a192a308c61b0c91183630a86468c0f18dc30346058c661812300c6170c0117d631085f48bdb18b42f640638c22018a2f5c6110bd5007e008801e805700440154029802200a2031c60d00c500160028062800f197c00346578cae001a328c651000d199e33b80068cc7199c003465b8cea001a329c67b000d193e33980068c97196c00346498c9e001a323c649000d181e33780068c0b19ac00346018c96001a2fac653000d17b633180068bd7191c003405980b2001a02bc057000d009601280068047008c003401f803e001a02dc05b000d00860108006809f180402745d18c021742000c6050001179630285ec8bb718142f545d98c0e17d2027c5e5009d00ce2ec80328ba3176c01940018ba200024c4c025131117fe29b85fe85d7151c17549d38a6e26d2055c54d015523ae2a288ea916b01c445a488f8af2223a4c1c53b0aa5246612b8982919f14dc46748e188de2462463c5b511c1228611188c68ff70f6445041d3804a1fea07ec06903a501fe03380fc801b003403f4099803602621d7c06b075d27462b687c6939f0994438499784c2265a1c2c0730709218e23f8862917b16d445e4561891215821aec02506b900ae00f802a876701cc1d94089802602220eec07103b900a600f8028820701bc08147f3804a1fca04ec0210139027e010809e82a7008c0a940a18042028209cc01502710416037810482af008c0ab4155804605521a6c017069904de00a8136826b005409a4133802a04ca4d0c06f1341273607d823b063d272e02282ce93930d6420a8964868712d42c840d3855e034c1a149c782020d0a4e2c3a70732145a1cdc511073614624e1c56d0b39270620a859a937f04ec4d449b384de266a439c3e710e5182609684488bc3031c19e45d78ada26d426c804f0bc2))) (q (ReplayFast.packedGroup 6 0x78c21d843f095e12c41a387ce8b9b17142e64a65800a0082527c4e308c128de0098017078d28ae1a5894893d311f43294833873a0d72265c4cb1065241621789049037090411c874c80ef01dc0db870f0e06206c4f484050e0127a62e28666930712142b448ef848a29b214ec3f7053a161a40dc1b70e161c0c36d8a2b0df9064e0b48167032603f230cc1b700ee1c342df86188ccf0a5c37d464d848a03ec1904619836e1c340db870b00ee18642e18a1c8c3306dc3858a690e0517ce16c895a836f01fc0db807f00ee1eac2df85f28bff0d641e945f380fe23ba1a8c351079501fe03b807f02361ba42df878b0b8a1d142bc823905321614251867b10021e0c08a8a1685cf2104372411b85ce046c4f685790b3e0b645118742871f12042b442e780fe01dc2df85c50e9e0a5c202877e852f0b6444b411b80fe171403b407f823628dc03f41978966111a08dc07f02362994374411b832e090408d807e832f01fc2ff8a6700fd060623f84c1089102fe3d0842b0f2501fe03f878b13da15e414b807680ff15e403b82e70b3e0b640c0807f0de61dc412080be80ff15e4173859f05b201dc0cb807705ce0e3a027c07f009e17ca1c7c5790b3e0b6450c83e3071d0dd6212837508450b9e173827e8723170c389438f8b861cfa173c2e707c610143aa42e79432206a14bc59f05b2170c3a241978b861b820c0c7a70b861d3203bc27b030227a403b870f032e1c0c380840507e209ec4f5859f071e1bdc17482e705b21bec2e687050cce161c1c8829d14d5065e36d87030e0210142cf82d905ce0ba438583f104f6199c2c38197053a293c14b824b0ca50a5e342864d0c321c0c4c1829694df0eac1aa836a94d71a143268619096229aa32dc4b10cb529b616c8a3294d7173c3e0848509ba1c1a534ca4b0aa928ce14a895a8be31a1c0028610872312bc2e68704852f0a5c2ef83910be20ddc5194077830201dc0dbca05119d01de0c081b700ee08fc120822714d21c6c3c48a3d0d9929a603b823f044e06045348a230e3228f43654a6980ee09040c08a379426233a03bc18100ee06de374811b94461b9a03bc18100ee09ec4f4811b13da06dc531411b8532243c08a878914a21e0c13d8667094628da03bc27b030227a403b8a230d3a1984315811a80ef299c51182e50cc21a7438c8a3d00ee1b2a533ca230efa0a64528877704f6199c2518299121e045451bc65308d21122511c3f1119d0d9e1d5835506cd2826214846f087d274e002860083630014324411b93a6167c2078411119e0fd408d85cf03621f021d6c3f50759206e20586e48bff282441e43918b9e0e443e045d989a61e6a2e8c3ab084909fe205876e83071a6408bc40b146d01de14c81e10bfe046c487881b05ce0ba446783f500ee09fc40d85ff07ea17542ef840f0bb2045c2e8818290770fac3644391881e0a5c1c883f5144610922f7c379076517462eb859a84fb0f8c34a40bf87b220ea03bc1e1023607cc2e880770bde02fa0d8c59d03c20a640d8827c94cb09043c486e90ca611f43ab4a6391321e0a14bc40f052d298642086fe94bf134c3c34a5d8222063252dc08b079d29663a882d30e4d295e032806902d50a5e1c8842082370a5c08d890e85270a4c07a831e94ab12cc529c47f0891294608f890e949f11f437e4a4d8e8a19d438d41b7891606da525c3e30df919b6354866d0fa1292623e8758948b009c51cc0fb015928ce03f8426946304543e54a2b87c611f42a843ad875a1082512c44b088e06a409949098982143a3d9c38107651eb609f88f48b9b122c0fb44338a1e10c61d48420871f167c4f582d90dee07dc37d41b78b3e27ac16c871b03ee1d120c0c38f13da28ac3d981810f161dc43d5848b146207dc484874e830327b451587ad0f1a1bd43b9870f03020f5c3b1418183c21aec3228a2503021e7c0db89810f4906de25d84490b1e16440d38986830307845128a330ea208e435c86790c86158c1f586d90ec603ec0138a390f4a14b405683cb086210cc048808d069e0d542e6889f08c61f04268813b05aa073c0c081b6947312ec51c8446946707dc3938a270fc61b62512c4810f3e23243b147ad93da28ac3d687030dfe28941eb86fc944b28cc51281f713d61bda512c4810e0e27de47f86fc8f5b27b451587ad13ee21dc3a24a17891611224fbc6a30c5e28a43c389430f0a12040fb8a248f5b27b451589f70f5a0f541ed8a2b1212285a520c2710ad527de4f68a2b0f5a28ac48489f7148a2902523c3a506b929161e5834f112a227a520ca41085e18dc35587490982122c223834b0ac6207c1df859693ef1304245844713ee212c51cc3bf0b1d27de4fb88c90e7e1d743128697145127de31b86ab0e9228a43cc489f8902117a3d9c38f0f661e2c38687a70ee2227c37947b38f661c2c4c189f7143a15524fbc61b0d0e20b23d9c7b311df1ea43c686f50ee6227e120889e8f6727b451587b30f5b1a6c314859f0b360b64268874114521db426987ad0ed51ece4f68a2b11de1ecc30b86830b3e166c16c84d10dc228a4377842f0f5a1bb23d9c9ed0f6523be0f08a2b0a591ece515859f05b223bc12087b30aa923be2cd84d10e9a28e4269879b0f5b130423f84470a1e117c1a5839707650e3e4f68a2b071e1e5438287970f5a1e4c31986a70b3e27ac2cd82d90e3a) (q (ReplayFast.packedGroup 6 0x18ba294c5bb0ac914861ff85ac802b018c00880150912299a20bc06300060b4417d86451082001a18fc2990b09083e2d885070b59046e0e38154820f000c1ea8107004e18b2083c0ad01f618ba00bc1070c7e005c00a848b0895041e3128003020e1804446811b157615620adc13b0441042e2de810a8237088c1208ab482170bec2d54107802e0054246844a81bb093c10140a78216041c0f840638006037431980630c92029c1ea811b111a156206ec00300c61924298861f0a82029c1ea811b0aa9018e107864500c6188c30f82df0006037430d8013002a080c135860d040a0a4408d815a841f029c009801501ba186c101855f00c6188c30f803d0006083c16882d30bea16ac4b985ad153613940c780e9051d083e00180dd0c36004c00a820304d6183410282910236018c311815b92b618ba053c61f014e15042a585470c7e18dc32285b91095029e00180dd0c36187c05381e70bea056c32085210a52004c00a8205065223420adc013002a0ad410240a781ba186c03186230c3e004c0018015014e0b4c2fa8205056a00fa053c0a70237037430d8223083d03ce2df884a814f037430d80630c46004c0018015014e18fc10182050c5e09ac148895b0c19029e30f820f041a037430d80630c46004c00a820505220c7c18e80a702b6156206ec0f30c3e018c31189d70c8a0b7c06e40f387aa18a403186230c3e15341128003082e046c4de40e187d602da06ec61f0c52153408d861503be018c31182250076004c008820f011602dc079810501c2037446a49d78c3e18a42a6811b0c2a018c31182250006275c1ea83eb082d275e00186290c5e279c324853307b2275a4f3c11b0c2a018c01d8013002200fc2d98a8b016e02844f380eb0b59275e03186230c3e18a42a682250aa9235603186230c3e0894001831f11aa0a444eb49d98aee101443d418983120a3a20bc8430c9105e60e5831482b7073409d8011002a11a40ad81790c2d0d5620b83550795235611282d311a9275e14485f4886f10dc2a945d181be0282204c4890ad10cbe20485d08237000c003862f0c3e000c2a683db012624dc2f640638006046c31f80630c8a187c31789d7065e183431483fd87b60ff24ebc62f0006001c1ea83fd137b0fac30a43fd8816024c2a383ce807f00ec01f83fd146d169e09f89a885e31244546411b8236004c00a82f10c360aa410242f18c3e018c32282f10b4d228e26c85de911b005c00a88a28b4f000c300888d0c66005c00a85a7114711a4225488d88f2169e11585330a8e154a194c00313ad0bc617880630c8a187c317800313b208ac2a3883c85e3187c03186450a8e000c32082f10c1a21cc31742f184da046c1578011000600540ed8a8d065205d424382f102ad0ca62e188a28237187c03186210652169c4de8615000619243208003157a184411585330c8a0b940f3854700260044317811b04da083c045888d017126f600186490c8218bc322854700062af443986108b4f000c194864100c6191430f8abd0c2226f411485a7000d26f630a83eb065d169e31083b585ca079c547432f8026004413880bd017203fc05043298c42000c31783290c22288c2f6432980c6191430f85470026000c00a8ab30406192411182630a5e26f430640638c3e004c001801515822b1c1948641065e0b442d382f505fa0bfc03183b50c360c96101832504090ed600186290a9a0e8c31085730a6e2b141da89f90c750ed60f3852d041a10bc09d84670c6d0cbe2de8ac10b550ca656085b70b562b1c4f3861f06522ae431f8003157a18441148615157e16dc55b86171062088c008801505fa055c19981748653187c5608ac70c52279c2db83ff00062b2432485ab13b62a4c00980110652164c1da80b9065e02da194c01300220ca419280b49593000c55e861103be18a42db85ab05a22a3c5138614958f2b045614ac5844608ac113863f133a185a561c5bd0b51025e04b83ce9583187c54d8ac30c36000c560864913b615040018ab9157a20f43204ac38006187c54d8ac10c9201740088015158611a4274860702ae11cc30b81db02f12b0e0018ac10c92276c299822b0a82155a560c2ff000616ec2d683ff01da038c3178629157e197c3064abf8026004413880b49567004c00a8ab2957b004c00a82bf04092aee1f1862e9573088c1158ab4956f088c1138ab5883e186a559c26504052ac617a85ac955f0aa414342d78afe14b2149c2d705250ba62bc82e913612ab60c4849a814f03cc045801300220f5405380b70c292a9e23b862c951b004400a8aa695172a2c5468104955700ec0098011153d2aa611e8842954f076c0bf4a9b89e22a6a552c45f08c613b40a94aa384e6159a489c2a112252a8620a87e2953f02f405c80df02092a7644a845e953713bc0314a9988da10a43e2c3590f892a5e26888ea952b09642094a938fc61832548c22f151f15343f34a8d81c216b2545c0e302092a262058a14950f021410044cf808601042674a858a920f4253fc54914fd2a0e1ac80aa95030b14163804694ff0d6453ec47508ad29ee15081f094f30a240ce828e94ef04bc2244a758a6a0a8411c811f14e710ec538c52b03e129ae18282868c971a8c002864a854b14d415284b10b0929a6129821894cf052412e817a83c70a8411d853503de07c403e807b0a56) (ReplayFast.packedGroup 6 0x14ec29885610d2600e435b8089117e1a5a044c6a300de01b41ea83e7126500e62b086930b1a219a01ac5610d2600d429a8539100e1ada01ac58d0ac21a4c21a80350072221c1a685c501110d361a683c6910f158434985c50d36221c34b85610d2620c4341847b02be01cc038848509c6145a443c6ab0a861a6c351869707ae0d6430545ff941e1a2a044ca27108e02222b0c69b0bfe1a5c443899509a226f403980710ac21aac214891708da1adc248853511fa144c08a89c08bff221c35185ff0cfe26542688683048a28a435584d3122e1abc35b8a6d12ee1a3a514c055090a0d7422f45ff937a221c12f85ff0d5626e61f589828bff26f4443825f0a8a1a8c20589b900de01b41f580bb0d2e022c2ff49b98d461a6c1eb8696910f1acc298853b110e1aac23589fa910f1acc29d8531132a13444de888713f5247e48f86a2910f11a423c8886826f26e409b4995932a151434d4a09885211524cac69b0d46014c0288055081626542cd4a078d6614c44fdc6a313cf247c2a849db821a04d24ebc24711151fbe2a3842908de1fba4a0c5391281245e2df89169383128c21d488b8a62222a4dec68b0d46014c028805513b21a7a4dcc07100da05fc086817c91ef08c429888f70aa526562bb869e930f01e40f980850d0d25ee297855092ef015401c83710ff217aa4a3c07300e2251a4adc53b117f01c4036805300a201542a8883d08d211c423b847d04461aac3538683117e05fc345812f045617c2496c56d0b3d24ae268892d08a52456148858891ab01cc03884e91229230e24085649183044414747e7845e077c3f348b182560812446c573052a16123f3c2df0fcd1ef624187bc910f215434148678b86219a0b8c22102e2086a434c5351185217616f85a0907301c4036814904b605f2416c2950e21207e0ed85108ffb124412e85648fbb0ad4143411b843a046c10d47db8a8624aa3e7c18b093d191610181ff01aa191233dc1ff0cb70ac415980468c93080c0ff8449089603541c486458356011a31fc28f0c77032c503463787be23fa319c38b01ae011a317c5930b1e0ae420f462985da0b1c2c944398a6a12bc21c46258a6a196a311c5bb1061188634580050c9d187e2e181db0a31186e3a7873b12f61c92306c67f000a183230ac1df0a9a14e4488420d83be0894106461184320874075809c8a3f147c538460f8ed625dc396460b80a6014402a83cb08021a7a001c003150117ee0018a648997000c26545ed800628a22b5c0031329016600180588a4f000c4fd40578006015a010c0030041016e001805a8047000c011402580060092069c00301a514960018986897b000c434443f800626e221ec0031181107e001885c8827000c41643658006207a1a4c0030ff9011e001804685e3000c3ed42ed800612f214fc0030fb906361c4834c82c715dc4e0412186f60dc208ec19b0319018e15f85c300c613242c840638b860afc2c980030bd6261a01dc0cd0181005e27984668027102c2104011823a04643e74009892215aa001c0090006276c3148013002218fa009c3d50006276c009863e80230f54031862f07b6185412f8aaa8013005c3198063000600ec00880090c2a097c12d8364820f13dc556400980c6004401d80170c66000c004861b04a6093c1b2403d89e616aa00ac5850a4e10ea004c0110076005c31980630006104c00b863300120484001853905da18dc01d829f03e214942aa863f002a180431781d10ce5002600180170c66028c17686370076107c01e864105e218bc07d80170c66000c00a8601023e18a429c860f0c16002424280f3020e18944588091004e22b40b18a6f02ce05ac03e8349035a1f4201ec01105da18dc0f68317007a005c319803b000610f4178c2f10c9110f600b86330006005430088b114e900f600b863300c6000c25184a50c76138c01e842d890e215201ec4e300c600f413c848512ba11840a881dd1311107e00180170c66018c008803b0827194412c825506cb192430084790ab10bc6553855885db18bc3148549000618941ac85ed03df10041e541b78bf60bb206fc5390cf500fe153807d03dd004601d8003007e11a400885590c91004601f80df002e18cc0318003083e184429c80110c520bc41b2841310ae086c31082fb036e151432244138006027402e848502a90d960318219043a0be404e403f81be00fc209863e82c7005c319811f000610f421f8a09094610ac31b863b09c62574230834f02760d940b183a9039a144a1a3c347085a10fa30bc08b110d17d609d817a865310541e740df8c46000c06f80110c5218342fa86450c2e18bc07d840b0b7e190419484228c2f159431286290006121430383590c5e102c4b245f58006037c314841f0c22188c31785f50c8216cc2b285ed0802189447f84850c6d17d603180170c66000c1508329119e23342fa863b0b72139420bc3050b5504162bb883881bf000c324803f8076005c319862508ee156201dc003044600ec324841f0c2200fc11e8622807f000c01d8649002e18cc01f88fb0c0d00fe11180030076192420f86110482185c031899305f6105a01dc2230006107c30880110c3d004e03188110b8200fa008c0630076004c0088a3d07d602f405c80df007e1704082461f8c1a08fc11d861705e2194220bc64500c60bbc3108579082e)))) (q (q (ReplayFast.packedGroup 6 0x191245bc71b027e1e1232dc0350cb522d6040826304010bb601a82ed0935229e01a89d28d6700d410e84630d661182450c0ef137522661eb88fe910b22143d585710f0122162b685770efd05d601481748c5300d4314858e90ff04fc53e400984de17140044879873a0dc2439c4ff0b6121a623f84608f7f134c38445ef846e1bda2a0c5410f7d10c62188516872b0e542f7486383320772427c14502f5205e17285a2901b069c14348098ada166a403c6f903ce1bda401c22f0fef0b4c51945fb806a17ea3edc25d051e04440aa47c98afe185235dc4fb0b551ade01a80050c811ace07587f28d5f072407cc03501f11aae25284e50ed91a9e18b86a680ff07b403f46a38a861a8a249c49310d11a2e114868a8023150c482400f801e0042353c545151101fe2cc807e8d4715d44a1466d8a7229ca027c067009d18d631a866c8d3709ec50a46978af21f22349c53b0b351a3e2a388848d1715344b1432f87ae0cba1aac54506a90a762b9829c8d0f130c515468387ae29ba1b3c3d706cd19fe1d389f88ca31534507462588de189230cc53512b1185e26987da820b151408243298a8a0ca2305c57913d5181e0e08a5c823b043c08e45ff806a0014303458d84722262281c035000a194226ec6f102921e6a18dc035109d03e6002802280e7093417d8218806b00d434b4071815a185c0b340518a6e0a8401bc225124500d602886b7006e1acc18d84dd0b721aec0388073006a1a9c245851309a21a8c475869a806f1a6c02886b70a9e1a8c01b831b00e601c407c86bb0b8e2a5c28a40f98a7e014435b852f13f60c6c039807108d211c445b851280a30c6c02886bb0b1a1f4a028c0350d4e253c359853b00a203e202ac2df00a704fc1064051806a1a9c4a786b30a761a8c01b869307c60c6c029805100aa11a423e868314ee2aa42f840f98d4600dc34983e3063600d435389fb0ab214cc123868710f21a0a07ac0f501f100de01b831b0b8a00dc26ec0350d4e01cc038894c806f140c35b80370d461acc29784dd07c616f44a586ab0a7a22fa281c4dd0a061aca26ec31b0d66137434385ff0a5e1adc15f858d0b86165a2ffc4dd0d0e17fc15f85c30b2117fe35d86b30a761a8c1f188bf0d6d17ae20283f10841137635981ed0a66137435b85030d7614ec18d86b7006a1a9c039807100a601542e185150a32123423f86190a021a3c157880c8a071a8c1f188091006156226ec6b30d460f8c26e85bd128e22842ac44dd8d461acc29983e312b61aea22cc5330be10d362998a18863f0c1410c431b806a1a9c25184c1006e1ada0afc48b101502262b6887e80df15cc0af403781121acc01b869b00de1aac2a4869706b21a8c34b831b0cfe0f94305431b806a1a9c05bc48f016d07f620784dc832b0214133820280df01bc01b80350d4e120c02a835d09d2117a037c03700aa1aec403806f0bd60d743fb86b282bf14dc18f40b787d609cc2b4406f8ada14bc2c140378d0601bc01b89510d6500de341806f016e1aac23480350d4e218c01b86af0d7615bc35180550d361514205835d153902de23a869680df01bc3598089811214bc40385828113014c02880550ae21a7a037c6830d360224355806f069e00d4353848108be1344351803711d61aea037c68301121aac34d86a30d2e01bc33f83e5004e00dc35d840b0a8a0da41a285ff006a1a9c01b86bb0d3601bc33f86a30b9a1a4c54b8245006a1a9c240844b022a1a5c01388a508c1022601a86a70d2e1a6c1ac854900e601c424580890d2617142e685170d16134422c4089806a1a9c245869706b21524037867f00e601c404486bb0b7224ac28b40898d4603ec1f2840b100e108a037c0350d4e014c028805512520fac2f8848b12c21aec03689d10d2501b62e28a40807316ec5134035811200d435d85b900aa014c02888730be201b435b8089102e00e433f806f147a289c2b3868b032a1a4c11181df0542261a037c08900720c6a036c089006a1aec34d80370d5622f440b80390cfe01bc036805103fa229c341846f02be28ec05b41fd811200d435d88bd0b1a163c028805503fa158c281834c914f022401c867f110f09cc4ce4873807219fc4948088826b043c09a419580de01b402880b7814202da044c8170d66065404489fa9073062c24d4089907200d435d80890b7a1a4c0ca86b30a7a1aac48f848710e520e601a86bb011216f434981950d6600e433f88870a8214f434586ab1072247c4394887940e065604486b3007219fc01a86bb08d211ac23c86ab0d0620e42de868b0d26150447b40898d6600d435d808908d2231c0ca408981121aca439c8a70d05022648f881701121542433c1430431205e01c867f0a62250435948078d46014c028805507e21a7a2b0c4e50b7a0f9e17a85aa807300e435586970d46014c02880550d361a7c151c4010c6d065601a86bb086a01cc038851709ca22d201cc0390d2d04de0ef8210807300e401a86bb006e1acc09b85bd0d2609242f340158546065400a4137806a1aec01b86b309d201cc0388517090e04dc341434d883a16a209bc24b0d460f9401c8817011314fc34d4039806a1aec23b86b3006f16e446a403580aa014c02880390be200d4359853b0d4614c4439867f13ce00e401a86b30ac21a4c21a803708d211e4341826d026e236a01cc0350d66) (q (ReplayFast.packedGroup 6 0x8943a647af8f5e1ee22bec57d0af215d439b457d8e7a15f43d24a8d8a7e1ea42a2876e9517010c02282ca95032a0429785370e152a261d9851495031e9c299870c94fb14fc2a38722830f061c0894a73860e0c240024a378f1e185c3c8456f8ade28dc3d54a718a86151c38f4a6f87421452536c7b50ebe1dbc1eb878894cf14fc2a84a478a7e291c3b748b7916e1ba2532c53d14bb09340ff4a478a7e15243cd40118f221da43c7875906b2004250aca1508321dca520c551147714bc2988794946f15b42ba87a286630cc419685149463098c54341f38a6a07ca515c53f12f517662ec87a094531e44269878e92cf14fc4b34a1f8f561dc4205878a941f283c3b44a198f0a102c3b544198a8610624b6c96d0f2210bc3c7456f8ada15bc3d24a158a921062507c40b0f05281e503854d0a961daa503c7170a921c7a500c53f0e4615343b740eb81d6039414749ff8086011416649fb8a6e01da4fcc53f08d62822103c12f04c2081a4f5c13d09ae11524f3c0050c8d05f60ed848702f9066628a850f0372066424681dc909f048c42749d3828a256a4e0c45f08ce120c0a949bd886e15624ddc48308c126760e38152932b16d4094498b89461f1a291c0e9051e22840ce818e8a37146c29182a11029261e12d8977861a258e04d821e91a711f4469495b8906118a4acc46709d613b4002495185de0a220dec1bd0a290fa623e83e891e311f43b143e987d223c24a5c2f90636093417b85fb043913de27b84f50bf5069628b850f034a07724a3c29111ed24ae23e85e68fd313a43f4492389d216f42d74099849e264a003c005000d01d603a809891bf093c1c448a3872e0d7229fc53f00fd2246095820290ef053c0114871829e0082273c3050b61075627381d50a2520a626d88a28d57095c42b4677890e187a329c2ff0b5518fe4b985ab09de17ea29ec2bd0576011a29dc6770c0d142612e8568886f10dc36282310d8110de12482370e250eee2be857b0e5d04a621e81290b22163c1fc8002867f17042f641c38b26163c094c4c70005038e095844c80ff038c3b9807f0ee204a44958652832311a4494412980fe1dc431f872d0eca04a437f8a230ecd04a60948717044601fc3b8852f0eca18fc0e18611150e0a440c841c382521c5c1118007021a050c10186e5010a092c36441298446001c1158237046a1bfc36486e5010a1eea071c1290446070c03f87710a5e18fc39680070eca1d9c1f888f7134e233c14886ff01c62a1c0ff82fb02462832094c1c300fe1dc429787650c7e1cb400381290ece0fc447b89a7119e0a4437f80e305f6262c2a940e3894616f42d685ab074e13c435580050ed2038c095833f0a1211220e1c74100fe1dc431f872d052a14bc3b2819191ee1d9a094c46910e2248c448876a80ff1d9431f872d0afe104c3a08437098e107c1fd807f0dfe000c2c985b513da1dcc29d887680ff01fc3b48437096a1324209874112961d9431f872d0afe001c0e1892308f2064409486e483871cb411e853d146206463968113032227fc0e187e90ee614ec1dd443788261d044a587650c7e1cb400384370a4a0ef43b381270dfe08f441487730fb206740d38113124614f62a9853d1316053c3b548298afe14ec46f4127824e0b14102443788261d043b2863f0e5a15fc3e987730a760b6441487668777078411e87cb086e14b2094c11502461f2c37f407f8c7e1cb4003807f02561bfc09286e5048204544a581290a4a130450f859480ff01fc260859507761132160c4ff0b5501fe31f872d12960b1c37f82c101ae130452987d308921dac3b9848d0a8601fa160c2c70dfe132c4a3844905821d0411e8469129f1ed42ac494b800e14c429987690dfe04ac163c94b058a0b1c4a3494b840a25341de84cb0b2918fe003863f0a5e14c429987710ed21bfc15a812b129a132c4a5494d810e0812155c2ad0556011a4a5c44d06960eec2ca82b985720adc0234947808e132c5004943926610f44a0c2b70a4924ce2da862e8c7f18fc495c46910e21dac491892988c2291c231492390e21dac00381450dca11f43a9487188e21d4a31fc8710a9e001c2a985590a7614f44c587730ed60c14189814f0c7e247c2fd809b13a9247e27e85b10746119a31fc305030e21cc31f8a6a90e321c438b822b123e1bfa438c223000e21c437f8241047a1b943a08143118f0bbc10c48718446001c438821d0432184417780850e82231c12386e490e3088c086814310e21b941238740923f088c11882370e821b241548a86922f0b6408249058182011c07382b7030a0a1a47ec5350a6e1c1247bc9e11029236e46d86eb08e61e3a46dc46b08f21bb2319c79508f21bca01ac0350c65191601a86448cf700d433d462f806a18ba324c0350c91000e01a8002899700d426545ed806a17b22b5c0350ad5149e01a8526800b00d400240d3806a034a292c0350a4912f601a84bc887f00d421f443d806a10f220fc035083d104e01a841286cb00d41b241d3806a074a1a4c035069100a601a80288fe700d43f94047806a011a178c03505e10a7e01a829e80770a3414380e70075235601a80f9000a009423248c78406048c01048bf81a22a1a2e5c24907c215620f9c42b0b9505d601a8174836300d40d8407b8a6e01ec0f948bd8b561abc1104389806a04bc53b844b0712) (ReplayFast.packedGroup 6 0x2ce43984b898a6a1da2548c6d10ed61cd4548871e8d771aec3ce4b8785f6096410d4b7f890a2dfa5c2c35d0d5d2e0e0a4825d17031acc4c94b7f89d22352439c30710e52df64c7885c96f71d3c16f872496f30e8c1d3845e94f329e41474b77837e06ec23049cb8086272a1cec3a1073a242a5bac18505192dce357831b0fe61182011c023004a118a2e0c5c110611abe23186af08bd2dc61d0839d08bd0e9623083a508c52d96167828680ab01543d54b3591561d6459a878e8d5b024c362467183ae0bdc5b246398c7219c435687d096df18c433486a50fa101563ce870d0e9e1bcc02a87248a33146428781bf03b92db6252870895fb16fc3fe4af795fa2bdc2cf4afd8d462bf24cdc25d13352dae01380ac96d3089411686da91b3089446c42cf83560b3a5b3c021004608725b2c341067603440814b638f6614625b0c46f0c2d2d7e2dc836090bb166c2b6874f10ba1c925aec04102620d2259ec48f16792d6e32d867b040204c4040804694f329e40c7485d8f56287c42e452b845a04fc295868e96b3122c0cb40f781ee108a3edc21b0fb608825abc59f0b360b44268856a95c72b8c378455b8ab61ce25aac2970e892d4e38987e30d89241636787e30e39199e333870e8d7724143b84385870a144217ec2fd0d752d4636c87e30e4d22f618585b911792d3e47f87568c5b00143164b4d84e6266a5a5c5bf110d2bbe28883850a2d0a6e29a829a8baf136c2eb40158a6a0052291c0ef0a4522d615e88b4827b150c09e44bf8a7e12fa00ac4b1002924162a48aee818724140614acd849a2b322a8c53f0aa1148e02e85228fcf15343f342e18a860b8209ec46f0279290629f8a4093d710bc4f541e58a9621fa03dc1e500f51a9e13d86a692d70f5c4b5488b8a7e222a4ebc53f13ad0d3629f834c8aaf14fc2ab45558a7e15524f8c27b13e12cee18b8b3a8f5f07b43d745a187460d7220cc599083100d60d5803489bf019c034832289af12ec22442e185c2137c2d0414189ae05044bf4ae595ca1c7a5a4c1a3168f14641cd83b2968b04bc5734b43825619225a0c40b0d452cfe1388564967b04bc134864896772cdc11786be95b32b6408e849e96732a4436645f584a615920f1c1e3088204542fa4a9185a62a4259bc22504521b12548c1e715210e2e1c583830a312cd623a86ea9667287c4b741c7844e08fc3604157838e055a598c75711d61d4a597c5bb11512cb65788734965723bc36440b9810a09ac1f580b8916f22dc2204acd92962b3230bc8f50c2e04ec1688a6896531efc3874a2994521e5a577c73b0de62bbc3a74b27844e1c2a592c78701f61b4a06ec12f01b90c3e02f830e96470c2c2d84b17962e16b2178c2f1033a0b2a590c2fd05fe1ada56ac53f15a92b8e3cd8b0715c52c7e3da8a2a92f714fc234897a963b047422648bd89e216aa2adc55b0e451aa6354829d853a1a5231fc3050c7e22f258dc0050c092c6618585aa962f13c418686b6962b09b41a04a438e9208f438341138316044a067c0cf01a20802333c6670df10a7603580650d320d641b5429b85360a724d6c3f5095e257a14dc4b1053626b2190c06700d20c82504c0030b290a7614e8a42827b04f426f8a08826b066c09a4b13848e092435e45fd875e0f8c2e9c70304561c6a1d7c6fd04561c521b4c5d30bfa0da21b9c24104961afa1b4c36906d60dcc1d74b0396061ea2588c76106b21dc2587c3b10a292c3618183010009203640681328aa315442ac852f0de6092c36b4b0b8e9a249c3854b098e9a0a8438549f193e22962583c53f0f36152c391466b8e561b8c3ad87150cd61cfa582c731106a1d124fec9fd0f4d2b1e563859a96071c8c16f874c83e7047c0f947b78f6e08c411a86e09603054c57c4aff87320e9c28a4afd8e9621ec390401180221e5a57dc5b912e52b1627885bd15892be61d183a708cd2bde3a482df0e3d2bd60c5828e946f1c743a382df146d28c61548a3095e71d1c252874a830f061c0024a4d949a1cc20a8c151043127ee3d5873d13f61c3a578c78f0dda1d2406f870695df19ac3924aed8dd61d1c33a871c949b29343744ae38cd61c8a492c7570ece1e144928786957b2af457186f895d7026c2fd4ac78b3e2b1c2698aea94b3296439e4aeb8e6a0b643a44ae98e1e08f43a84ae7849e07fa572c76b0fc61b42571c2a10e512b8627285ae8bc3032c2f048438a7e210a56fc72d0e2e1d04169860e95bb1c5447f871e95b7079c3914ad98932071424f4ad78456090c3604ad588d22902569c7970a621ea2568c7930a721c2a567c72905be1c424b7c7710f3a23fc3b0480792de201a566c21b043200840a585fa8ba31cac1f18730817302f42e880b895971ccc16c874695931cec16c874e958f1cdc16c874a958b075c28a4ac18e3a08ac382468b8d161c92361c72d01261b0a0e5c1cb0b512afe1288202957b0a6414a86fa837b072c0de4abb8f160f643b84ab994761e4c29a87a689271e4c3d084930f4d2ade32d8204956b14cc29887048c1f1c5c30786e4956714f410245538a7e154a556c7ab0a861e72187c061061d2aae09f8a7e955301dc549c8fd15252a9e54080768f7f1efc383468b8d161b5a54ec72704561c3a54dc24d0fc92a5e26985a295271e5429c870c907b14fc41e48118b8a20423dcc7a309a61e723d7c7af0e46))) (q (ReplayFast.packedGroup 6 0x1c4c2a68093126e1d0a054c3db00f2238a011c4851016003c12980a9004605342cc89ed131e24a4159805f06ba117c1afc4d110110ace088831513560a3c15980c08153003c1298485101601e458280a9080a1d0c41a872e815315b42c085870d2e20b2007c48511ce2e4c405800f01521d1438d878d0f161f7c4f6887a81532e4c4f6800f130626e424283d511ce2e4c03c880b123a02a41af885d0ea102a605486d686bf1214405807913060f544dc800f123a15b421188410ade2d4c4ec86b2801f215400740a58a8a0f4a007c983137212144738b9300f2202c4f6884f001e1e343b3854507aa0f2c1a7890716cd003e242880b00f2260c5c989b913da0f5448e8485101608bc03c89831726239c4dc884f13da0f541af86910caa1d3c36287470dc21d4439f8743004e11ec1d6842301ee23b4194808b011a029410e800f11490d7e242822f00f2260c5c988e7137227b41ea885d0a8a108c07d86cf0dae1b1c35e847b0a6a108c1e5834f06be25744628b2490bb238c36c484f87aa213c3938bb90ee5213e4f683d5123a263c4f683cb069e263c42e84d108bd1ace07d86c081e72e2c3a240a993c61c9203cc0f304a608bc42784851372239c405807910ee1aca03cc86d07aa094c5348837029e022c3f28079154a2ce41f886d70de602a43a74b398e8a1ba405486cc954b1b2c3a186e7015309140544a05940a1eaa451cb390ecd213e42a80f381e6121440c83eb01e62d7c13488e7090a228c427872507e21c62427c485101603cc5af826911ce228c1348029109e2ce45e18aa50e9e0fc43a14bc38dae0fc43654b398ee20fc43b24aa593c6022432349e387fa1eaa451c81907aa1c6c366876701261e34194877481e70fbc242880b167203cc5c98961044609ac1ea88a313c61c6c36687670fc60ffc5c848a38dae1e2c392877f11561dc2079c3ef1672228c4c1826b01e62a945e0c6d70e4a1eac1fe8770954b228c07983f101e6121440587810e321d94044874281e7121407948a391462a941dc8204954b1214117892913b604340d081a913122a92451c22f090a228c0d389db1251228e451855f0772080a522c2df1259228e14884850aca088c40583ef167208bc4f688a312ba29143c18787119a1e2a522c3eb148a278e1f889e2948b1b5c392865f0ee1278e1ea87550eca1b2c3a186e713c6291259cc5bf03852b3e58285830c32128c3c384e3020e11844c3849a94b32ce4398482d8e2620b439248a386ba228c0308bc093e329644f88ace9417282c39249ef93de1eaa5dfc7770efe12943bd459d93c61d922b7c71905be1d0a117cbbf15c213a424280231686094c0958a530a0a263c2b184c1096615bc26884c30692112c40583c3045e2adc2ce4bbf977e12140118b3d029a202c451835d178313ac0d24bbf804604ac52984c3096613042428b4304a60d2440585b90ade263c043822f156e27b44c8491d8d921d9c471874091732ddc45c4023890a008a357c06103b9084e57084eb0d5d03ce079878b10da1c6c2b489610f1a09943a282df131e24742b482650e8a21b44b0826b04461c6c366876701261e3416f898f08c204ec109491d8fbe2472474c49110311a5e2a389908b3b1a5c567859c9157024c2a683db126d00de10481ed0f2e1eac29a80370f5211dc54e8552806f077c3cb87ab0a6a00dc4558225054207c408f89990de922ae104803707d61e5c3a889b900121e7c45588e906b21dca01bc7970a7209cc138825f0dea1d44393811f006e0a4415087ab087a1e5c13986f504e21d4408f853904be1c9c01b82a10b7e1eaa5dec131008d2eee0868928970722b40e8807d0b9d03de1f980f6951f12242b2485589122e0a3f9c0ed08391ef642a87bd05f21fca0bdc123028605ea326c1cf05aa1932221c7c70ea108be043822f040a04ac323422f97761b640af8751177a110c393822f0086196c39e8a5903ce2a3c3b94443810e094c43682030402110c06b83c6977b057c3a88bbb0db2021c02183d50f1a03ec5de872704a60804001878113da21343d54bbd8ee60f545dd8bb997721b625ddc0b7005622fe043826b07d622fc05e41bf96c601840df87b30a1d2d8e1cd8b628cf7080433d80870352011a5dcc9ed0fc52ede11786d493bf12e44ef8510976b04c422442cd8bf603e41664b2389f62c8a53bc48314ed2ece18285ac97631b8412586c4962b088c41e44ff89fe16a207fc0ff16292c662788b18921b12244864b398ece1c6c59c8744898b13142894ae188fe117a526ca4d0f092b0e17f89bb8b7a2b824c3c11102a522a62de88a8903b13a456145418336063a0e9c7bd029211ac4c381d288d705244dd43a5828a0e92206c46b0a8104b61a4812d008d025e20680968d5f120435742cd8be2207445341ab86760d04155853d035603441664baf8f0a11c43ab4bad973e1d6c5d5c4770f1d2b5e0f3854d0a590c8e46d855282970c2c0a58220839b07341914a9195221d223d8c7af0f621c2a2f7cad70bde1afa4b3c9670f292ea62248513037204725d3c47714cd2e963d98512974711c42ac4ba194822e7e23584710eb12e763ce88fb0f292e6e21b855497330ebc23b8ac0972f1e843c984a50f4d2e5623b84790dc5051e0a389ba972716e42704b9189d21fc2160c30b05812e3e11c86bc971b10a40f24b8b8e36) (q (ReplayFast.packedGroup 6 0x243c078866c82fb0b9c37440f18dbe11ec395409f866a107c2df882d0b260b0c31787fd0c960c4425a857d0ac60f545a581c3100e034406581730d6e27b420d817d00b2027c29c80f1074a25b441143a5874a2e12411c98f0a59192e2df856307aa2d2c41681c30c5e1ff44038335083e164c16184b502e6049c1c58809104613a44b68a070c96281c37b871d0a7214b2325c38b100e14b442c85390c95216637f87031442213e3f186be905b0cd4412c4c90a49208e2d580ef0b512026002841d09e21fc23efc9c50fd50eee07785aa87170eec39b857f0ef50e1e1728a96866b16fc2c7859101ae0fe45a4804682e716fc24584c1071615942c7859101ae068c19a8047070e0e0c4b881730a311ade38786bf0e021bfc55086f68717130424585bf0b1e0e2c5a341bb839206ec28841bf96c606fc22446b38b760f9a338c05d0ce1193e36d8533143a286c111853f0dce193c36f807705f61ba451186f30d2e24ea327c6e91436287436d82430d7a1b941ec86e70a7e193c355469f8dde12943754697821613bc3f9821a8c9f022c49b464b945e05f2323c0ef083906fe0df81a103b919060ee8512899b13345da438187021462316c13b1251188604583288c370e9c20e4619891617d22d1c9ed0b4518362598a168c0b05242438b8083c7096c4b141cd8922028c35c86790c862bf43fe825d0f5617143b180290ea21dcc15081cd0f2e18143cf8a1506b211b40f146058a0223343d241cd8ffa1e342e2875101f62bf43d582a10922097405180290c0a07340928646839b07340bf4605848608a411d87a90e4e1d442e287fc8c0304ec09b40ab80be02aa2ffc49b0742127a1bfc49b09420dfc1b845fb8b5216ac4b980ef000917c612a885683130c040c445a7857216fc1fc862e80db0fac036431591561e02146c28d050e039c18a410387ba2902067c0cf020514ee0c5828c8a57112422381310696011a293cb0100090e262418388892f0dfc43c849685e70bcc143405b84c201640a28123090e076c0bb405980ae016c02c8004892f125c22f43ed87da0f1a281c50f072a1262021c4e3008612dc28983790a4d14060a48487149d13b627684eb0009135627585bd11ca15841cf8af90a761fd2247c9a70e8911662978552877b0f8c2aa434d821a054a166c47709a906d62cd81b50b3d0a8e1ec84228427123c29441b1861a00120cfc7430dce037c3bb417d920a1da2093c30f0b560e9c2d640f98a4a0ef409340ab80c20c52031c2d1020900ee2df82b50b22164c01d819f0a4900962028296803f11e40f94005800e06c434b801f004a229c00381b10d2e0014055850300c60d342f840ab804a229c00381b1048e0094453800703621a5c449862c804b03e4002802502fa2c6c4ad85ff0156001c0d88697174618b2055c0ab0a06056400381b1000a08c4166417d800e06c434b801f02fa279c2da81290be202ac2818007036208f4298821282fb001c0d880ab0a06166434b80050c3219040be82310aaa156415185310a6611a458d85f1025e135c0c085008547001400381b10d2e009407c855908d2119430d85fe82fb17ec00280f90c9e087400381b10d2e088c12784590aa902ae00381b101561a5c0be8007036202ac109c6970aa902ae00381b1000a14bc299864100c617c200fc6190d6d001e31680050b4e2c6c302860d000e02dc3004007800a001c01285a71636084c2ff83590546188400f85030156279c29581e48c0b181400345a7800e169c30686058156279c15186210d2e024c194869e8b4f02ac4f3801f0a060a8c31080070b4e16fc35b80890c95169e1f580070546188442585ff06b22a8c5c688a681571a7c00382a30c421a5c0558b1b091625841f5864b0c1a10043f140ab96fe17fc002800706b20a8c2dc86210852169c3008887015618322d3cb7f0bfe001c1ac82a303ca188200fc0070c5a169c00f82a30c422dfc2ff85c515062cfc306401f81f2001400f86b3114e0a8c31085a716fe17fc09f854b08d2122c316860510b2001a2d3c0f9000a007c35988a7054618842d385f104ca003c3ef848b0c5a181400385ff08d204fc4f3854710b11f7e07c8005003e1acc2d3880b0be11ace24888248b4f279c32585c5144e18340028007114e0a8c310802501f2169c2ff848508ca134420988eb0d6d0a8e00386b30c1a192c3ef8b7f0d3e17fc151862c8fbf192c00385fb01f2279c110869f05a215dc42046b384be00145b346978c5a001c1eb864a8cab105444e461b88e218b230cc52f107a05f430c850282fb299c2348223000a007c07c817d0bfe11cc411860082fb088c002801f01f2186c0be86008c3700141a682350be22b343274619800a20f44228247059b08f4166864e8b4313043e945878b860d0a26ac3e314cd1256134800e886709cc4cc43d397821e2a1d6c4e912410e1630d873b03ce1c92054caef015206921b7c8b916ee13b41c242b386de135424a414d8ae21c6203cc4010e31008e007826904a601e411784851016008c3c187df159d008e01183ff172227b2054c3b3008a0772011c02300f21214405814d01521d4407d842307ca1d8a054c0a90eca121403c896107aa13a42dc89a7094610ca054c0a9029b003c13580230db2121411786cf00f2186436988830b422572054c00f04a6121440583db0152) (ReplayFast.packedGroup 6 0xc9c543496592c6283a193c53d064e2c3a195c3b1117e033c111832b150d248636188f3172e236c48589211481258e25287869243088c06783b10d8622fc4798b970d3e08d4505853f07b21ffc54382bb13b6086416882fb13de1ee44e1490b8eda12943b448f3917e0ec406783c1017122fe36180cf07621a7c17b8241172e171411187de900f1d7425287588e67171427046c38762033c11186f30d861c341208b970b8a1f7a361c6f3019e1b0c505823501722e5a388c08b0ee21e2c55d89368d871d8406783b10f2a0f045cb82cd0f150f062e28a3c8763033c11183b10de61d3c1238239172e0e3438643b1819e088c34f83c107621d1a1e0c69f019e088c252874b0763091c11c8b9705ee0e360158325810a0fac45f8a9e819f0c9434f8663048a2bcc3618a0b064a198c34f823f05ee092c5cb82230946171440884e107aa033c41b808b071a12943cc876d0e221d721c6c3250d3e198c1258b97047e1b0c50585c50eb2088c270878f05ee128c0678837011620441ea87110ed10bde5b68704819f0bdc17c80050b8a033c40843258d86282c11184a30de61b5c11f824504961c343a78b970b8a2124399894b05f2033e067880712020c94532832707620f041e18a6f0719201e4ed873b813a2012067c5c50576076406788f28e671b0c50586f30dae092c5cb823f0e1a20dc04582450e9e17143b0884907aa088c007879d0ee21c461ac8a848d871b0c37982330dad1b0e34f82330cc71b4c25286ce87cf16f427483e6837713a423f8a530b7a21a40dd834c86ef039406040f58842108c1bb80f48c0314cc53343d1872a144a0f8c11503e10da61cf864681e3198c04f836901e21204490890b0df217142e684e10e22263449482230d861802078c90b0df21cec49083690e6612142e2899f0aca2a5407886df04461c44403898d0d86084409d8a4f07a124ee12f89b89243198c489c5c5144d198e48586f90cc61ca404f873b11ea249a485c369013e08bc39d8733120f14d4011473784a6003a331c731013e198c39d4133821a04ca397c9eb06b51cb62dc87fc86d30da439843d183e61cda1b4c7350e561cb44b5872e86b70f7c1ac854907a20d6c04883688a131244284490584e60fac4cc48f593c21cea473c47914cd0cee17d825506750b1e16388cf82560162462c53714f5175e29b85d68c0714e430141f18a6e07c245cc3db0849029620580a4870f29c457b43158aea0e1a044c08906290ace21782b2812f153404b42cd8a620b320b1c54502c505062a5814089e713cc24c43e98dae1bcc1f4876082eb04940ba48a780c2017420e8b22914b1dfc3c584010ee10bf63a985490eb503865bd87aa800f16ec17e85a90b5a13e417f80068107020c070489d8e4a1dc436b8a830ec1217645188ce90b3281c5728add079e23fc04986c6907f1c6c36687e30ecd20b65a180589047274c4e040b9805602e23ffc085157d163e1f5856886870fc44af422d845a077c48942b786860adc14f85250b1d1fb61f5880e8fbf0fac2b347c9848a28e23ddc0ef16e51ee63c28a5f0f191cf63dc853514511b865c487708d6f1e5c29a87aa833f067c36086f704761c4a33fc72514161bdc3e3871280f31c6c03c87168cdb0fac139840888c311840b785168cd70974204464b84d21eea317c74b0aea1d422dfc09f0621169e1398a8e89ff16b442884ff09f70c24002431193e60c443d1438b8916258219ac3350d8a2e3c35f4335866a08fc11d86e0866b1bec12286da862315ec3bf41c389f213ec002419f96762cdc37d417d8ea215143a04173807a13cc47280ef083a049c33f83a31215027e2098311013e12140be81730e5e1cd4396896b0e6105ce04f849102e6169c0e1819f0e01070e2d3809f090a12440b98af102e6027c248817d0b4e0cd42df838b147a070c31788090fd60ffc47f83d507be192a317c359061a1fb41ff89650c6e0f5c36641c382e6027c248817d0b4e0cd42df838b147a18bc0e1464b8d9e1af451f80df0d7d18be4e483d707be1b320bec09f092205cc2df812902f90e2e1c585a78b7e04a22becaab0dfd1326597810b170e13bc3f9441b8ed623d43b643a581be1d0a1c5c413013e12142488a07062219ac188809f090a12440b983a50622027c248838b0622027c242849102e62cb4188809f0922106c38986f70dba037c388441b813e124418883590852079437386df0f921b6a1d2c73315da1e3a19ac38b0ed105f60be8758862316fc2d3843c85cf134c3e241c38e1e1e5c39e875101be1bd20bec6fd0e561b8c06f873e813f16fc2b28223013e0cd420f882d0b260b0c14881c30c5e12d42518173062205f41738aca87171bfc2be86e485cf0b9c37d86e10e5214e452842e785b21be417386de8623027c2df882d0386159419a841f0b260b0c2b183eb04ea082411184c9096a128c0b98311145e1da43cb87ff0eb22c640ee87df015213a431b878e86230c441c586bd0dce1ba437a86e30dca100458c81dd0fbe02a427486370dd90e2e0e1838b0e1e1bfc3818a210d7e1bf458c81dd0fbe02a427486370e0d0e2e2c982910c5e14e408f890f01e210ea188c96d08561e9458c84e910422de4054417d871616644f6817d06220e9420d857d8e5a037c3a0441b871620fa1d2c78310821da2188c701020a1bfa173c539023e))))) (q (q (q (ReplayFast.packedGroup 6 0x482048c7730f1a27b44134037806e1c3c3c687630ee603f4117809081fb027c3d580370e1e1adc01180a78f1a1d8c3b980918f3e25ac3c040378dea029c3d2809f0f5600dc3cb88b303e500de053809f0b7e122c01b84a3012217340d6409188861eaa01bc48b013e1eac29b86f5006e1b6411f81ed0ec6009c3c6877307ae1ae433c81ad0b9a1d4407d82a110c219cc0d780fd0f3e285423a80770d06024207ec23f01f621841508673035e009c1eb86db01fa0d140b08367100202420d6c6f5006e1b6411f87730ec61c9c4c78a830126077c3cf862d042103f624086171251029e05381ed096618345ac866f06960e82053c6f5006e1b6411f8763004e1ae432186790f2e22cc29c811f013e1eac1a3816b02ce00fc09d803311c21e7c03dc485149d00ce0d68539095e12c401985dd0bf203f4150807b014e0002048c2a10f9227340488093036d00de3b183930e4e0fac05c870f013e07c421a803683e30e4c39380b90e1e1bd4113809f0f56077c3cb848b00da1d4415083c10b7e262c3d581f108910f063cb848b00da1d441c9872701721c3c04f87ab0c1a0454028439384be00ac51e874b07820c9404f848b1372142c3d58393142a21cc4fd48bf871e08bc4ab827490e701640c583a10bfe21ca1d0c49b093e0e841b8487393960c061438303060200123e1c8410ec90236048808d0f85212e030805d083a21ca413c6d907b62d42403c40108491d2e12f858e8e77112c0868a248a530994294432584d60c92397ca3b0aa51b6e24084468d3f138c24d467f88021d0a1efc35907be194230bc13b12f21122098c525058a149409882050a4a04c41fd84cb078a11322bec57d0df61afc38586f716d21b6c49586fc8afb09d42be86170dfd19a62a380768c2f2e4c35f86f70e1e0ff4381457d8dee1c1c35f86fd15061bfa22dc9270e1d116637b86fd0afa1b6a22bc32700dd10ee274835d113d071e0e386bf04661bda1e4c549027e0f2422d42f9820e01643e7818b073a2c3400280eb06250b9e2298a95133e11a4242896d0992004417c86ed0dde1b8c37282e70de90be62298a95099212144b684690b7e0c9c29a82f90f3210ec4708585022a240c38442f988a62a54242881107aa11a422b82f903e61c3a17cc453152a1214215881107aa115c3cf87630ee60d644b6845905f229fc09d873a88b31dcc3cf883701162a1222bca1508d216fc22b87850ed6286422c859f05a220dc04589370ef111660f9870688af115c22c861703e61bfa22cc4d31531115e2698b3088a71c7439084570b8a114c242883110561b7438a86f708f607ca22bc71d0a6a10ac22c845704ea008c229466392d61c5a27dc4ef09f616b22f5c0270e5d115e22c87130b7e0c9c134845688b3114c2df8581001e19fa229c7170e361c5438f896b0e3110ae1c9871d01460c9c38a842b04e209cc13587130dba24d423d8a7488570e4c38a871d0e4210ac4dc871f08da1f7c2dc845288af1f1c37b44538e4e0b9c38b439387d616fc193825f147a20444dc85690b7225b4234849100560c94195845307261d243a5875109a61f143a0445387d6097c2b4846916521c1c3e286fe872716fc19387c686571cfc3e386fc864f040c403431985c626c20d9c4570366114a160c251150d040e485810306b21604160832b12d22efa160c3d706550a662e28a3d00da124405c4103872616041608a0b053213a44f7854709a2040c5cb85bf0b360c9c48542998b02040c5cb82c114160a644f784590b8a2bcc18c832a88b3160414c8103172e1214251850f07521164270c3eb109511662c089ef0cc60cac2c0880707ca17ac5df42f784ea138214cc58102062e5c24284a30b72143c195855701e20a6417b8b931112116433145578b7213fc1cc85fa88b3088c2c08103172e12141608a0b05320bdc40587f715e5040e195810315e616041608a0b0aae2112081c32b0aae201c195858108b213a44f7852f059a299c081890a88b30cac22c84a30b02155c33489ef0b7a207c067883c8cd316045df855708b21604251883d019e076c28983a90bd5155e1f1880688b3160424380cf08d21162252c3dd0aad0bae2428a948583160416089ef100e129434f80cf05d619a23c8c545135d0bae24282eb08be242c2c082c113de1514403834f06560c9c318c3d707951296175842c8583242c40384a30b0218c4186830b000a0b045cb83dd094a20f2318c4a3058216045df831112160bac4038b9707ba042c579832b07e2249c17b80990c611b0e243814908c919a64f48b9685d7242c2c084e913de134417546318d3e033c44944a589d6160421680ce863713b418d8464820720f4111810287632e7c5d543938f1e12943cc4299853209ec2c08bbf070714dc47b42c1890a16e416084e9172220bc287830d07322dfa18cc9d9177d0bae475832a85470e0c1d94103973e1e3c23e86eb0f2212ac25686a50c6219a429f832b0ada1604193810307ee167c2cd85d505a220a417589931415040e2c08393019e0f741938545065615b4251859f0b36134421082a307520c6408182cd08d21d1c0ed851287270f741c9432b92c61e0a193c40b12c9033e11183b10d861a7c45f88f3172e08d45058921019e209c4388218819f248406786c30d3e23cc5cb823514160ec445f891909da088c251894b0656) (q (ReplayFast.packedGroup 6 0x1de43ba875505320f5c1ac86510d950c861c9876a861b10a456b408d840e076200fc359003e2a0c43f842f0da5007e4c086ee8037006c00f808c81eb006c00f80f4857f006c00f85ea8067006c00f8032857b007c00d835a853b007c5c1429b803e006c14d428d8036007c414404f8036013a000c01b000109f600d85c884c3006c00f87c0844b006c00f85e2840f007c00d85de83ff007c2e741d9803e17520d7c01f0036175a0d4c3fd0d7d06563a2867f0e81060e30580f082ff1d3c37989d70f2905de5ca8a490dd505a63e7837d07410596074861a82bb2014534830d0139055e56d8738827312841cf837e80d301a447a41238652082c082406b8b861a1c23f8365168e165c0ec8524803b121c0a4842d0f7a078c276401b8cb2197400d801d0cca0f5c330806b079902ce23883e3145501be097826103b612345a1817f02ee01bc1038ae702ae00a405985e880df123409782bd069101ae200866480d327842bf877e80cf2884381406583160162026c05d00be0c04146404b8b8617b2024c09f0ef900c657783970a2d00be03780f0805b12543804019933e1d12005c01f001600643e8401f8d320124025802f009a00b4018801f0c6a1a74350896b0d29007e0348599003e1a0403286b10912019c34281831031019e03286b1003e1a0403386890cd601a42cc818280cf01a42cc801f0d02019435880670d2209bc0c1840880cf01a403586b500ce0b7c112886080d7019404f86b080d3007c34080650d62019c03586b90d42048c35a85b30b4e19f434c80691171048e09186910d7201943588b9300ca1ac400f8681044609a409c868482471ae403286b1003e188c340411784aa1812034c4010d390196350827d0d321a74350806700d6201a01bc1950246016200fc0650d621a6400f83d90d41007e34c803700ca1ac403486850a66007a034c6b900d2265435a406980ca1ac4297801f8092012c017804d005a00c400f863508e61112032c379022e1a44024804b005e01340168031003e18d40ae80650d2a11d435440658092012c017804d005a00c400f863507aa2044344813f0d0a089c03480650d2a11d40b4415d822e1a440ae83d512a9057608b869102be0124025802f009a00b4018801f0c6a2dbc237829c822f056418b81ff0d0a045c1118245071a19f208bc1ff0d0a007c0ac84df06420a4414a82d10d1a024434482df0d7216e42d685ab1142186a048c90114d204340aa806103820c0200fc091003e1ac401780310092012c026802d16de11e42988444803f00bc018804900960134016809116de007c08a81170352295a08bc485044600bc018804900960134016809116de045c0ae81af001e1a1208bc01f022a01a403281650276088c2b483d500ca01ac231834f06d61a52048c0910d62045c1178685044608e446185c50d21045e08b8183045e1a1404f86b512ae1a4409cc2a109bd045e04f86b50902019c03589610d3a1a841ea83f1084d024634a847d003e045452b801f0482233c3424037822e1a8200fc02f009a00c4025802d009200dc31c81390d0a0afc358837b0d6a007c35282bf0d6211fc22583c1068a0afc358869500ca01ac048836c86f704e434282bf0d620904017804d0062012c016804903022dbc08f847914ad0afe15f8379813e1ad215fc139090a1a6434281ff0d2201b433e82bf125204ec54a86890126153409b42bf844608fc4dc867c83ff0a8411c84de827304e4358809f06f104e601780310092012c026802d057e2dbc0ff86b50a5e04e447342bf83fe1ad409c897b162a19220ffc1ff02720dea0ffc223048e07fc15f869086f7224c34a413984fa1a82053c3270b0500de05386b5006e04e4219837b08861ac429784458d4209f4533444384ca14a42b4818387aa1a840c186b886f70f041bd86b08867029c35a869106f61ac429782470aa60f0623e869486f30de435a437b814e1ad409c8379809a012c0248031005a00bc011822f0a6a2dba0e6c5e106ed04e609c8685009a012c0248031005a00bc52a8b6f006e06bc09d8a4e835f047c034806502ca06a623d86948273056433781af027206a434f41b989661a7a0d7c1590cde00dc0cb84450936127c27a8120814f029c3528037097606bc0dc813110d506e626b84cd0976111c56c837b0a4a28220d7c159006e029c35284bb09ae19bc34f40a7806e056404f86b10a6211e405385c30d22091c2a940a789c612d424d84990a22143c4ef81b906f207741b28586806f07341e081af044600dc0ac8247049608d412086910cfa1a2434282bf116a07fc48c813510ee029c22e82ec878300dc0e686a104fa2b520d7c1af039b121435841af805e00c4024804b009a00b401b888b16dd00de24086b10d2a00dc04881ae806f1204358824b006e19f20d7c8930d6100de01b84810d62088c12382350d221a2448c8877014f119c27b821c806f1a542408469069e1ac401b809187c61a8201bc06500d60daa004c009006e029c2194009813e28144428037014e00243a887ab08b600dc24880a710da0242053c78d006e0fac3b986d9035e1d44053870f013e07343d580890e4d029e01b8495014d0e4e214876886cf2de43dd41c783da071c36e82290d7907c63a185cd0e3106de243881e835f267c01b41ad859a1d8a0a8c15115d6086a07ec11d00c2) (ReplayFast.packedGroup 6 0xa402488848053002c37380530eee00a407880330e0200541d240338012014c3bb854f00921dfc29a80230ef2150c01480f100161b9c31580330e860a5c312813d106a103c20883f507ee0232019c00900a61ddc2a780490efe14d401187790a86171442387550eca27b41ea88c88053153c024877f00a61ddc29a800b0052171451386cb002a1c0401182a90eca022438c82ef012100563aa800b0dce171451386cb004e014c3bb847b0a9e01243bf85350c56047c11f8015068e059c0b5803f027600cc470807b0ef102b629a89ac802b002c37380530eee1d5423d854f009200543bf40298a9e01243bf80530eee1d0c0148701054205ec05688cd0ef505ee3a180530eee14d400586e7045a1c62056c54f009200a43a187010efe1f1c251887280fb102c44c40298012153c024877f00a61ddc29a80230ef201f4014877a80fb002c37380530eee134c5b087ef0e3100a602987770a9e01243bf85350012008c3bc854313da2d5c02c401583e61dea005c00b120a1b2a005c02906c200a43fe870102f61de438c854b0452014c3bb875508da1dd41f280a300fa027c4cf877f0e860fd41fb87650b3a03ec46c82db05ba0054197800b015905ee01487750146243441888550e021d0c38c87650b3a0ff42a68009075a2362016c64b00b100a60df8701014600a4134802d092205ec02c402d8eca06fc380802d0e3207dc3bf8b5f011327b41ad8088805b00b40dfc765037e1de442a8719013e17142dc80890efd06fe3b2854900a61ddc3ba809f0b8a16e43a18009110a1f9c38c884104ba0b443aa821908da0d6409d844080fb01f444386cb013e12444cf87fd0efe158c3a187190eca0f54044877501f6200c46e84fa80fb01f4380809f0b8a16e43bf874312a6002203ec36104d212442e285b911d2163c3ba874313da0f5447186ca80a701f402985c50e8502961a780a480a701f402985b90011014e18b859903ee2214029848b0eea1f0c3a5856e80a7014c1178701037e046e245826680a7014c36540b78cde2032029c77903ee046c38080b70dce0c5c2cc8543089e01dc078805303a21dec21784d30eaa11d43e2876483a312cc43940538a860c5c38c856f00a5046e18b81f70b32122c3ba80fb016e1b9c122877f023607d438c411b8dce094c4368b4302360f543aa808b16d502de0fb8599110a02dc12e87650eea2104168886700b102de05b81bf167a1c020dfc6cb0e321f9c3b2407d8a9e01240e886cb037e01f40f8877f03eb02243b241d183a21fb43bc41d1969a1b9c0f8874300fa00240df82df0a8e04fc1068701091622220dfc1bf013e1dfa0dfc7191336122c2fa8701091601f400481f10e86274425181be80fb1d940f88743013e1dfc14e84fb052a1dd41b386cb01f6122c2b2822312c20f541b4877b0c56200c38c899b0a721b9c3808755115a19cc149864d065e01f40e8820703b207d41fa858a89f703c457d84fb0b510d9e24583eb12c10a7614e848106ce20ba1d5c6750dcd0a763bc829d0916258438c8755074f1d9454183eb0d950a761ff829d01e20dd618285ab074e22f431f80ed01d21f6a14ec99b0dce1dd40f887430c56027c24589610a721dfc51683d50e020cd414a86cb01f60a4c326867306ea10943aa829d075609821b4c4b306d2220a01ec03d11c90da627285ab06d21262213c80f1366109c1dbc3b70e7500f61b3803c897700e436541f78a9e01220f8c48b0aca09c4365831703e207dc3bc875515061d920fbc481105607dc46182710d961c643808765137e24a2213c48112510df6030805d083907561be8498826312ec0ea81310d0e28220eac4bb08fe060427181b9093219bc0cd83950a4a0754213811c8b0f2eec22444278b2a1a1c15c40af846625d2035c4c100d501d607d82450f9201d4057426f8916109a109c26f042514e62dc86188a5314d44b587768a3f1b2c20086cc8a331c54363875710061cfa27bc2970e9112be257885909eb0f5c36344df8e4a14dc37b44cd8ec214d43ac44cb8f1614d43c144ad8a6e1afc25686fe815316e43f880a907320692262c78f0a6a1e72258c02b064912be1ed8858895b288432f44ab8eaa10043ab43798b6e0de426583fb115d12864b5875e81f303e402c446f80c213bc320446780562a7a22ec08508b91186042825108bb224402c445b8f1614dc381444f8efe14dc380444b89ea1282222c06100ba2e12221c70303531bdc0d486fe8397107400281cb0b5910ee29a871d0a6a09ac36787690f0622ac3bb426780b2053c494412f810a099c0978202886714645a386af076505160a2805886d70d2c1b5442790162a5438186ff0d7e1bdc51087e2881b1b443bc88ab0e3d0f661ec875688131d4c23a876a87b311d43c243cd972616e4274843b15c20e5c2304145828a24a21e0c041098a06841a44393891a237a1c6cbbd14c906c618581b086f7021c55940e381c601621bcc5b7102616441fc836486db021c20f436b8986113a1aac9c500090d4636783e10ed10a9e206879c84171e84384822b0e4107d625684ab03b104263c4876f08021df204bca1b0de22c9c39140958caa1d12044c77501121d0a006c87b0e8100061f586c70d9a184c0ef853707ae14b41a88355126e025c04a853703be21040da820b044a176c00081090a3e07d4153800c86b7))) (q (ReplayFast.packedGroup 6 0x1c04005877d048e092437380370d950b564d1863b15e90b4e06580c0857b087403f89ed14b5038e32d834b01c5056e0ad89f8803b00743bf429d80161df429885330eee0b1c38040b3860201c6038828e803b20f4059801d0dce002c3be877708f22c7a14ac7b514cd0076005877d01661b9c12586cb003a08de111845c8167002c3ba801d0efa1d5414a8719046e1b2c09780b2852b00743ba800b0efa1d541c980b3859a1dda00ec00b0efa1c0411e82410456090c37386cb00161dd438c87430efa1d540598779059a0072059c77500161df4059875485270f8c44d401d803a1dda13dc7b5107909d6038828684db0c14277861b0fe603a4136426b8f6a15520dec4a3134e1c620a6c05b025e10da018c4e9006101f638a871b0e3201f4331871e80fb01e404f8725004601f4393898f029a0d7c0de414d813e1c940a6826a80fb09ec0a6807d0b722e4c274865304e909ee0a6809f09da1c940de826b88a608be2428a4f02ce25740e687f4837b12140a6807d045e22fc1db8868829b1c6c04f814d0e4a0fc4005414d933e027c392808d00fa1b040a683e50e29053603e86c111c61c4a03ec14d037a16e424287270e361c7c03e8714829b0fac0a68568837b1c540de83eb0ac6122c270871f0e360fac43e86f7144e1c4c215826b0e4e220c38c83ff0a361c5c138c3590c6109ae270871f0e3601f603e8716837b027c392414d84d61bdc1388713013e1c940a687190542137c40a871a825304a413d8985104a14940d181bd105e1e6c3f087a1085e0a04417879b151213443af8b4708d21f143b741bd8a4a06740d1882507f604a413d8985052606f427282ec852706c4140caff0fd506f63d088250e721d3418781bd000a03bc410828100922d1c2468ae285031e6c2178b070e161ce40f082d70ef906f61d981bc84f72504499427386120c1c00284ef096a1fac1cf849d05021642136c52311820882134c4e908fe2422116c82109d220bc36183a3036108965898bb084331e3c3ef826b0c061c1a10ac26d138d084e19c850d067900a62b6859b0f72254c1f88028841b00242b6853703da09ec03b8509132107de3a0873f0e9225ac3a241f58e7e1d243a2800b12d61d020f9c74103e325ac39f41d18316268c4e583a0839f2a0c3c741cd96e20d720c4c49b10c61452019c25905de00cc10d8219055a0ddc57a818902a9072e2dc8127077620220e3c6750d8906fe2dc8375176506ce2cf859b05a213443df80e18ad60162057c5c5110101563c580550dae02bc1f28760815f1dc4070879d015e2ab43d5840b16220f2a0bdc62106250386070872502d7121413340e18412015405783d280ab24140b5893b1226038405c8725015e1eac2a3805481c312143b880af0f5601b407081050efd05ae05787710f161d841eb8b3282cf07044c34165821a05520b0c9010406035454582f10596191427c819d06e2127a09ec3050ad502be3c587610ee20f5c452896f015e2d7c38687710b7220bc168872d0b4e1a2a057c0af0b7204f40b08b91105e2e4c590832d138905862dc879d0aca2a54138889c827b02bc3c587610ee20f5c452896f015313a45c8837d015102be3c587610ee20f5c452848512dd02462dc882e811b0464046808907fe04f413285c506c21ccc0af8a2701222cd406182e70a9604fc3d68009002a03c40f3897f09a216bc16880af0a3e1b2209ec06701120ffc4f685bb156203c408c845700ce02241ff89ed0b762ac407881e100720464046821301222e442e680c3140e01e40e3842f027e25d416885af09a20f242048454823302241ff800713d9022600d85b913d901c606583768047008c007401b87fe27b404480f1003601e40ca813d01222e4433a80c2804708bc21d8022803701c42fa806700e217d41ff89ed17662af4078800b0ac604f451e8335041202440ca85370036243c3ab8091147a1b340138767001627b42fa83350aca065408f8a2f0a420b440d88215063a13bc0e7816110d20af4061401b87aa01d42038403023220ec3a982d5004e006a09ec3ff13da13ec3fe807900e2065413d82d30aca088c1398a59023301d451986c881ff1604256845a81871e1403a876a81231ba403a86e4811b1e1c3b680758802002a038c9ed00e216041ff800b0ae210041f8848b11061b84053401b803601d2044c5ad0b520c2427781ca80f713fc4f6407193da12143c280710f0a0ffc21788830f0d01c6234876707fe16a426887c50955014e526827301e500c60ed84870062117a028c2ff01fd012655a8ad0807f0fe429282b901862dd200dc5e5044900562dd87cd15620594359400b80a6027c3bf801b0e0200543a1800b0b7e2efc3e3400b80161b9c00d8701002a1d0c0298777023e027c3bf803f0b7213942d5858d01e20c140288718802b006c00a8700803700fc00d84bb007e006c3aa807b0ef21d942648a830e31006e03d877900a61ddc01f85b900921dd400586e70c561d0c3aa80890e32212412983d5011a1b2c3b2854906b2009c07d8245085201c43e4868311da06cc08c801a811b002c2584089811203c403d877900160eaa044c75500f61de401f85b904f613ec1ba87650e322a0c1d3887d0d9501ee0298777013e241c3bf404980a6002c373877708f61d5201fc0290ee900ce12c885705de07344a840298a9e) (q (ReplayFast.packedGroup 6 0x114400080f1005212c43818767011a15242dc820c8053000451e8a4c804f006c3b387850dd21d5c366854907b218dc1ff808d00aa16cc44188d71249006e005800101e2006c383809f1446015200dc01b0dfe0004078809f10ba015200dc00b0802152413884010d8e027c1ed80fb109a0152008c1f70015001e003800101e21d9c372809f133e2d7c48280550e821bfc59b87f70d91001e104800700220056000888309ca072a008c00702b2000410485bb00721b2411984e50b560b44307400780661d9c005813f02b20004078857f0a9608243b687530812001c37f80b90d9208cc40180270e82057c19382b3002a27ac008401583ce023c1084011840e17dc09f8192800f10bc09f81590a96000407881e70412089c09b897512fa2b7c0f2814101b600e41ab82070d9217dc01381928003153c014807d000e0004503801500da00443b5876d0dca04fc204841b05b61acc268897e802301b42e2809f00aa023400a802900fa000400886ed144e1b8c1ef86bc8023006c03685c5000200a403e8011144e1b4400fc8ab0015004603685c50022027c02a8537002a00a403e81df0002281c00385bf144e01ec00f86c680f700a403e813f1352004200dc015005201f400080070ece1e143c386e9085e2aac3ab4015803600044cf81f480230004014800700da267c00887090e0e10bc22c4011813e01540008007002a273c0af880b022a25b4193846911960042036c01b0e8a00043a4874103e2002a01ac10f0a81006e00d8435062e001c2df8029013e0154193808d00da1d9c01a87c70dfe228c3a980b90d920f9448e406d80da00d604f8055000e006c21a83270a6a0c5c2df854f006a0b6c0058b5f054101b600d831700da027c02a808d000e10d419380010b7e00a43ab832b017212ba036c01b00da00040148a0708da0d64005896b116d01b6000809f00aa00a4503807d01861e140368a45001101b604f805500021dac00d8435000e16fc014800b0b7210341f8821880370004014854f006a0b6c00d878f0ed61e141c583eb0819006e005801b0ed21e0c4b587588037027c02a83170a9e00d416d85b900360004014838b07aa0fac42c809f00aa0c5c2dc801b023500d60198317006900ee206876a806b000401480070b7e02341c3400d934e002a000c00d0002128c01a84810052161c494844502a500d60008007064e00ca000c0010902003401d802900da01c4005809f00aa00d40158929088a059c0a9834d0b0e0d24282889f06ba017c05580a100f6020c06380d1051501ee00385bf005201f407f82a080db002c04f805500021204036895707aa09bc014807d0a6e269c366807b0ead0006000800a80e3138417b403587ce00d2000c0070b7e00ec04f8a9300aa160c04f8055090a00ec006802900fa27941f887030dd2077c08f8227000201b446287448003027c02a803b07e21c0c014807d000e16fc3e3874507ce17144ab800900e20f542a38001114500ee01d80550052008a060c6bd11561b9203dc08d13ea1d9a006c495133e0304336802900fa027c02a848900f6158c04483d5033e001c2df8035001200342218029006a263c004866d00fa077c0b4813b12b60d3c3c8800a818300a403e866d013e015400385bf01fe002c04ac327054101ee005866d005201f424485b9001224a409d898f00f602543b3407b833e06a40ef816880e30ffc03d4035890a13a45c885b915f617ec2ab81a51726145c1d1816f08c9001e01480e109a2002c0bc80e700b20b5400580e10052015401a8071000e263c00481190ae2225201ac0550232039c02c82d5031603842688029155e00d42d68b7d001100d6073805913462bd4065843f01ce01644d182b103162abc02a811915ea032c060805f0052038c01a83d507d60ee42af855d06ba192c10189db08c6216408dc8a3123900d6073805915ea1f3c4d180cb0182017c090803501c20f1c0fd811a80e32bd44d180cb00e105e60bc8009131e27b448d41698d1e0844356874080030004194411b8a0e15a2070c0e701c100062b8809300021afa073c0590052039c17a898f067e221400489ed16ad039e0b4828501ce00a408d837f0272220c055416985a200a40058059031605a441c85ff09a229cc004898f0aee168a0b4c0590a760a7c0c5800b02d229cc27c8139110505a602a81190ae200a4004898f16ad00d60c5803502d105e62d982b68237070c0bc409189961b842628529099901c616781d0805302440144065822201c44d54029805200ce04f8054805300a412c80af0052046c104899f00660b9a014c029023601940448a15064e1604004800b0aee166c3dc873d068501962c0806510e600a403288fd0012002c2bb84a3054101961298065096e196c33d406580b201942ff8b0d016620da014c581005212cc439805902561832014c009023600a43c3878501121a8a014c48b0052094c416402982362854004800b080a06cc01481f48367002c2bb81b28237046c175800b001215dc0df873711fa0a864d385850e060a843a241bf89460be419340338b8a00ca048c305012206fa16ec0f10e710b6e00487a885af16d44a1427389ca16d413985aa853b14cc1de40a58116029200ec3d10931002e005877d0f6a0074005877d0f6a01fc3ba829d08260b5c3a1403f87f600fa16bc5550ff6) (ReplayFast.packedGroup 6 0x27f2019c30510ce096c4ee84e700ca00b408780e509de061a014ca79006609d2011c029060a009c10d824f0be208840a1803b02de05c4011852304da00d420e403b899e26dc5b24023800217c4182821b049e08840a480271572002c01084e7012a1e54011879c80530004182821b04460884013802902aa26ac14889fd00022ae41914029860a0c4c02c4027804e0c141108029135629ac0e0818f008a01041828221007a05c409640358732144a014c305004e0884014811103820a0c53c4029860a0a3c0658027097a00ec1828221005200f40e4803480530c141478221021a00a4074820f089100f60aa84e915c211fc27383a30a46235201dc3050442050c02c4027860a00b40138305006600e60e2803586fa139a019ca79031e01041bb402d81d600a2013c001004e00b427384e9005e291c1828065063e088c045883d00021dbc08483ce805f0004536402d80020c14032831f04460084076809d04ae094413d8a131615009e000830500161e9c29f802700b200a40888711044100a614382d3051d009e182805f00ba009c07680b309ce2c5c01a85050a0e1122013c3050442009c273852301d22302013c001060a088409d87a70a7e1e8c268805702860c4c379879d08e625fa010c311110a13940104023800213440ad87a680430164005857100d2221409e87250ad61fe40c58139107212cc000888500d20bd400585710f4e1d3c28e87950042142c24b82a68043000400585710f4e221447287b511f61e7200cc0010f4e003c36b874f049224bc3b8401589d21b0a008c4f10009003e0008a81072628ea004c1250041001e23886fc8003004400c8265001e002c4aa83d5013e0154046829902be000400386d10f0a1dac26287e300fa0164308810d128e2402003c011003209940078007142a0024005895507aa202c234809f00aa023401482990b8a0d840af8015000203c401186270ed21d9c41d86e506421b8430580f700fa14b4312843903d207ac30881d9027609f41a984408047001c004800b002200644aa83d5139200a2003c0110032099400780290532057c264807d0046001c0e786ce8047004400c84c900fa09940078026800f027c02a801100320a642648265001e25541ea808d15ca027c02a853500220064264807d04ca003c00a800101e20c34003401980320044016862310aa1704004807d00460152016c019013e01540468011090a2a5403e895707aa1714270802d109e1bfa016c09f00aa00b400c8011090a2a541178327000200ba016c0110b8a00b2011c08d004500b600880190902109a00cc09f0a9e00b416d80190992004200cc54f005a0b6c03e80270032015404680110a9e00b416d8039095d00b600c800b002a0004078802d00fa0b9404f805514462982016c09f0022096420c8599000203c42e287fd015e2aa200cc00b006600b400887850ece1e1c51386cd007615240148011062e006415f86e88077004418b83d900321ba2019c5c5002100b601480110f0a1d9c19f8a2700aa1b34046863680531d4c3ab809f005205ac0088913005a0bf402a80110052096400a800101e200cc26684c915520164308810d001624041f888d0806700442e68028805b267c008402980ea004400a800101e201f42a6802d007200a2016c07d00a61b1c0498939001500a649f8008804f001c3b540238002060a00ac00101e215fc005401180220054011872d0051008e04f80550022121400a85b909c200f4013800b07e2008c0008abd01e215cc03e80710a3203fc1e681030b11006e4ec800a802b008c04f8055000203c400d80150022006c004854700fa00040788027013e0154242874b0a8a05f459586e480370024008801b0a8e215403e401b80222154004809f005a0152008c09f0022006a016c00101e2023434d401b8036002402a808d00d9006e20c8008802b01dc29b808d00460004333401180220fac0118027003607d2008c09f00aa009c00583f10b72008c0008abd01e215cc1c588fd0022005419385888023008c0138011147a006a011c02d010616fc01180010076002450a8ac7011200ca01dcb5f0046009c048803b0046024403e807b0016023c00340918106027c02a807b0a720c9c011802700160fc42df809100b205740868915120101ee04f807a811f01f4013800101e22a4406088ab038d020e04f802d000201ec00a825300b20574086816080f701540468023142a0024036c00101e2009c27b800b004a07ca016c325010a00b4015405387b613d2011c00f013e015412980228053121405440278ece027c00080f10e8a01ec01480530dd2028c07982530e06037c3c1848b04ce0154014874500a60004078807b01461d9c0798253011a1e14013854900d901ee3a2800101e201ec00487670a8a027c02a808d052d01ee5c987670f0a027c02a808d00f616e42b3407b87aa2d3a029c05300f501b65aa800880a701b43b3800104ba014a03dc09f00aa023400080f10e8a12443b3806d0f0a15242b285b900120b64496406d813e01b4244802901460154046872d12c20f5441f406d8ece000407880090a8a027c02a808d16a900a604f86cd0e8a0004078805507d601b437480290f0a12c4381845b047201ec03e825f071e298a03dc3eb000203c424289610cd20022036c9050d9900a6366805507d6)))) (q (q (ReplayFast.packedGroup 6 0xc400a801905f606c418581030b6a03cc43a81dc80331fa400ac003003220bc0d884fd10a20e8c57080b1064e027c00a87710ec2033442f4019800600c404c85a5003211840588327013e10b43b88761019a033c25240198b4a06c417d84a300322b841cb810f94ee11fc5ae846e80330c9c36b874f01621dc400c80cd0b950266018800309d216c404c810f0232117c5bc835c823311fc19380ee821f09440a88b79005e11a423f80b1064e259a018c703002f1bf400b803101221304024403180a60f8c01880e98012155200bc05307c600c4004810f002e0ffc4108118802f005c02983e30062002421083a901d20466048855481d3043c274803100a600242da80e90a1e012423484a50dfd005e00583ef0fa6005a087c7070062014c004811102132e8c37e40318b7a0424381810f00a61bf41f182930aaa1c1c018809682231c0c52580528213043c02987b514ce155423481091151043e048837900910426029800906fa088c2de81090bde025c0ed805106a9042617d869681e3120c07841038b6a08b2076c14701d903fe29b8581004226d207ec5810042249a030c06106dd03de056829a81e716d414040f191be0532077c3e900b9028e0518990809b0bcc02640ed88d6208a075c54b062903a62da826881cf13a443440e5975e01da071c3af00ad0386560802681b72a7416d40d78ba20b72066c63300b9026e327807a801302fc50e8009047a026c3a4814904861b1429f8501085a13a4276819515d218bc43781e28137002411e873f08e21d141f1860080131bf437f80cd00ce1ed437d82490d7e1c0c50e80bf0136147455a809100121c3c0e988ff1485002650e80bf04461a4c268846b0f7e210424682d109ae002410f409b8e061bec50e80bf00ce026c1498707059a1c14276846a819b019c3da8a1d017e05244fb8a42813702fc11e82490d7e026c1118977043e08f429f80bf0606199a065c2930df90326386805d047a1d3a063c5130a1e075c02f400180021762061c00102510306000820a817f00043d840978002025a024c001009102ee0008108817300041f640b58002055a059c001017d02c60008b96815f000458140a980022c22051c00114f9028600087ae813f000455c409d80022a3204ac001154d024e0008ad281230004540408f80022802046c001148d022600084dc8107000440d407f800209fa03ec00113a901ee00086f080ef00043c44075800218f2038c0010e9901b600087a080d3000413b406580021c8a02fc0010b8d017600087a680af00043af405580021dba029c0010e15011600086d4807700043cd402780021e4a00bc70d07e21c0a001c00b004e000c00b803b005e2e8401ec0010ede00042508788807700043cd879d0f6a00043cd875b076228aa01ac71b059a1c5200bc03b09ca00a4000803b09e6139424d8003006a009c55c80170c0e011443c895d08d229b452080010079005e01d84f31066005a01ec7a70e72284c41a403b806a0c5c25c803d007605cc2858497149e181c3fa403b8016009c0018035094600f40008ab900761ed4029403b800200ea029cb9d008322344d38730807b00f43da8003006a009c0208053173a211438e88fb0e3d014e272813d00b10106272884b0082125c3fc805880831394243850b082e16a42fd85ab01de0e7c3fc8526807b00042518003004e00ee55c800b0f12269c3d340358076000400180350ac21d3201dc001004e000c01a87930e9a00f43cd842909ca042c5008ab90042156a001c4e50b6a12d451a87d9000607541b240038b6a28d4001827309ca035c164819d05d9000e25a85b509ca164431481d5000500d602080350ac21d1201ac001004e2ae4010853f09ca00ec085803d00821e1438d8783006a1cc2020c03b000200f43da80271572002c5ce8041145e100447c876a808300f43da84e50b7a009c00583f1148211a446d81db086100f62de84e5103a1354329841c8077009c01cc7470e8a0b3439f403583ce2442019c001086e1c8c5db874c805b00043b7870b0c2a1e4a013c02709ca12cc014c83900b1009e27284b30932009c01c811d089a048401a848d08d200a4019802d0f6a1fac2a8403989ca12cc24c8027006a0e540148469005a1ed44538ac5137900d6259844901fa065a014c4e5096612640138395175213942598499072a00cc013848d005600a44dd85bd02162b1456183310a2a0474199844d014202ec1e180b480530004246846909ca12cc24c8029072a00b401381990b6a0a542978a810d761ffc453811c806713942598499004e0e7c1be8121163900b627284b3093200043af87890ede042401488990f3500a6570847f0399009e25987d48047008c013814b00b1009e0118061060a00e405940238046009c20b8bb301da186a013c305007a0a241488027006a0c14011802900ca0c7c01e8289066e0a441118033004e00b4128807f007605fa016c001060a008c0148065063e00f41448337044600b4019810f004e2ae413c809b030e247c191403d80020c14011802900ca0c7c111802d0066043c0c28027157203941bb80cd030e133c064891f09de139c4ee839904ae02c41e3846f068a11a41918001092500ce01e803310a500f6182886704b6088c03288bb004e0a4401a807f003200ee41e835107c2233436940358002) (q (ReplayFast.packedGroup 6 0xb40008181022a00e401f87cb0012035c421403f800211fc26081810d0e00b408c82b90b2a149401f81290342066c05b804d131202ac18d4039800213044a48687005a1c3c38180390df20b6425f800a8073000401681190572165429283fb077e0f14094857d00d2119a000c02d009200040058031007201e401382dd0afe0784049803b08520232057c02f0795024e000802d006201e4038803905ba009c0498103018d024e2da882f1042049c323404b80aa012c02b403985ae0006016800101260274005803900e2030c16e4001805a024c03c807700aa02744f6800b015e01540058577005e016405c810516ae0b440bd8000815f15dc0578840804b285401240c781be01ea061c02500ed02863c184770ead024e38782db0ea21e343fd8772807300bc01c4079805e00b401cc04901d100b64ca8039058e00b401780a100f20ad44f88039005e0b1c00580bf0f2e024c5d38762814301640508559029e0642060c39d089502e60b1859b080a1d9a03cc0f90fae26542ca82c701720b041b68078817f12fc082876681730b1c01c80b9058e16542c9841f010e01e428584a3007201644a68037022a04340bb892912da24f451b40b98f1a06b43cb40a18aaa15642988b9f0f1d018e16d82d90af2033201cc03900c60fbc0058525058a0b0403b8071008a03ec4ca82db080a01dc03e842280c700e403180a100aa0b74038899505b6245c0054063808a01dc038802d132a0b6c05c82c7132a0b6c03880390b2a107c04382050402093c09a8055013a02ec14b82dd0fba018c00540b985220ad42f982dc80f3063405c404b92d600ea01cc99505b601dc032801b00e100d636382490e7d00b61118035007200b403c8224805b00d41118079007200d416380a1132a025c01682470dd21b9436f840b05b2012a04bc751048e1bd2045c53f057900e601a82c7044600e404580970ffe0b040d380bf13b6087205fc035044601e204bc223006a01c4022824500f201ea01cc995007101e602c80370286184201cc05505b601c401a854500161054194807d0142043a01ac039006a265416d4035858e00b41638034807300cc1118039058e01e41118033007201c403b80550d4e0b7203cc59913e2010c01a8729009715e4432404381760654118807880730ad45434035846200d438e402d807201c2008c14f0c21001e1728896800b002c00380bf012e004402e804b018215ec0ed80050446010c01d802d06f2034c0634043800e02ec05f80970086004402e804b018215ec047800501e603d426884e905ba205c06d4011811e025c05f8005000e014c0ef8043018614dc2b8801101b6015401781228023076c00185bd00a20044246813c818f001c16e800700ee030401d80db000a002c20280ea80d70e0c03b406781fe07fa003c00701c2001411580e30e05001e04b848d0086025c003806709a202fc0ed85110b860502003c097000a08ac018870f0086030c05f822308d22e6400387070252111c381834b008e076c035810100420362033c0c70042001411580310e1e14fc033859a828302442fe8a66818f104c05f4043800a031c1158703018e010c07080e3859a038a09fc0bb1259031e0218097018602fc063805d004201242518077134a002a09ec0b30a59031e0ed841f0b86031a061c0050bde030c0294137911e0152076c4bd02020ab410940c785860852021c005098212f42618043018e174c03b40c7931e036c0108097017e076c00280c70bde08ac05f810101b6001411180d98dfe210444782d10df20aac19c40c78042088c0298229008a040409b82d105ca0ce415582dc80870244251800b006208ac02e89a700ed001605f809700ca1bdc2f7813f03b612340028727001616f402880110946130438d872500ca14cc4d340118b7a076c40f839b0021001604b813f091a02fc0ed861d0dee166409e87250e36050406384d10a26052438f80ed000a0ecc06c8043035e0302076c141012e04fc24680bf03b6031c2688513072e03b2063c13d028d0016002848d09da031c34383b28293038c032871b0dee14cc1494147804201e4349806482831c6c09e80650e4a1bdc29981bc827b025c09f848d017e076c03285ef062e0e44260813d07361eca09fc0e10e36038c1668064827b170c0ed861f098e107c1b28214827307b4120809a826709445ad412d82ca1132061c22900890236046852c802b005401ec03b007a002a04cc04500fa238a00cc5b50b42030c4a240158132009c09682db0946005423f8a5301ce13a45708019072e1eca00cc3c10a2605b409940158132009c09682db094607b400a8a7708fe294c07384e9025626740a9801916ee2e9209bc0bb0b3d04b604c80270946048423f858700b1048603b812100d904a62418608824b15d4066c0cd00ed048601d807f0d4503f607e8070823f123408ec4490237049402c411988fe099a087c29705b903d62e182af01e619dc2cb84eb054503ce2e181b6813310d405884130132002a066c84100a9028615a82c08133028403b809905b610140368575013a166a050c09905b601b425484a70142041402a40a185b6136c26c8077080a01c403a82e3051a07641f9802f01e9020e02980a1010610b403d4099886a02c425185b5082610f406187d2803313f457083a3072e248c08740158946) (ReplayFast.packedGroup 6 0x3e0078007003200340668249018d003e0068019000e011c007803508ee28aa007c07d000f003400c801d0f6e001c007401d800204bc007c00d006e003c00180cf0032012404f80310015006600e800f00ce003400c8a0d044616f4338800100e628441c684bd0d0e0d2c096401d801a019c00c801d001e00ac00583f10a5e009a00cc001003208dc006401980ce003c00b8177001a010c00c804a802f005c00040678002003403380f100dd019e01d8061975a014e3da80e880871b8c11a871480330f8c074400f80a600640338053001a018400787b5008214bc0214067807e003a01bc03700010186040823501a5016e0618093059a02e2029c001001e003402982230c0a089423080010f6a00340298223001e181411280850fca053c04540538002003c00682231422014c343838c80a7003c3da805280af004402c4053813e045c021c17714cd0076040824b018d003e00e800f0033003400c80430145006600c8750808f1b3c1248746801f0074006800f008e012606682470101011e00e800f001a08940038046801f0004007839301b1007600e80b901860f8c07980ea803b01243da801c808f1ed40234049800201bc3da804880971ba411a871a809314bc025401d8a5e0072023c52f11b6299a015c6e904961b3200ec00514cd003613d802b001a01e429f80e70276011c06f8001007600740dd812b097a130c1bd4047800202dc05c83dd005a224c040402b84f602f40068079001600ac13d80a6805702e401d8081005611f423f80390d0e011c024855880a3017c1c08432809b23c437a401d807611fc2de80e7003a01840a9404980020f54024807c80830004343853d08fe00e402380871162016201fc487028900ee02d800080732d7400040318082123a00ec4e90215005e039885b0002021410b8a9a801b09ec00680138102030c46980b8801b09ec062800d018e02e423885e6801b00040978068801301f441e400788c20002002c03b0eb611f43764001802611440068005000e002400080710106014c11c823b09d213b403d8089008a0b6c0f182d1013a04fa003c00d000a024400b805d00a601dc003800b0006008c01f4007802e0b6c0068013000a045c04d8053047e011403b822300fe0274003801d05b9005e009800d000a045c09c8703002e00340098005022e04e401c853f0446025437c801d918e21c43554013801a00140098003004600c4005801d00120004054806a803b003400280130006008c018800b0122007409c80c8803b003400282230b7a0bec001802303b60cec1a080e101a203e400e8a030b5900fe00a80ac803b076c2de88a900a22bfc20e4013807a024400e800d0122090c00986c90da2195c363401381b6003409c824300120014048831700ce01b40268a1501ae1ed453380e500ae0ba4071876b0eb628643cc88eb01f613641e58363002600fc21240e388e21d4c5a0875c81b7024406cc7b50095035e05b80c50cae02e2065c14302e9007638180cb0e0d0036048801d0016000c018800d0a7e0054047802301ad032602e80150191035e02e80c980ee02b616e83f11261029e0718105016d015e39a84710e5500ee23984710dc5007604e800d814e01dc005805d07e2014c006803b01fa01dc02e8091003a015c056401d80ee017404881db003a02b600a89a680af06e43378a54803b11fc271801c8077029c01d805500ee015c017835903de002a053c09104d501d603e8b9a803b12cc00e406d891a12cc08e406785de095424680ed023900a61778286801b01e403b805d001a002c1f8809f004f000c010400d801a01e402e807105b601dc029802700ea02ec04e80290076027405d805f00e20b6c02e829705ba019c038805d004a128c06c402589c6041c24c8503072a0092033c01501b100a607f810105c2098406d80ad00cd003603c806d013a02ec04f805d00ee001c16e8029001901b602a82db00ee009c01d806d01920b7404e80bb014e0b6a064c09d01760b6c03b805d00ea040407b80d6805300a402e400785b6001c04a811700c901b65a0806c814f03d402c400180020322011c0010045003e000800e8043008405340cf8002033a080c02103f903fe010831881df000407740fb804206d207cc001035502c600080b081eb00845ab40f38002287a04fc001013d03ae000896e812b000404a40e980022902071c00115910246000809081c300044ff40df80020e1206dc0210549036601087c68147008405140d78042167a02fc00100bd034e000872480bb000402e40cd80021d3a063c0010dad0316000879c818700043c540bd80021eaa05cc0010ec102de000877081570004165409380021e52046c0210b05020600086f280d32eb40344029894600a419340798002027c135406980021cba014c4e30051013e296802180020082025cbad14cd01261318101010202f201fc0c5009d0006209800080730dcc04d402d849e0e22012c487031100661188726800300b40008019005a0b6c03b8071000200e401f82dd001604c4012403f805a01dc005803f009500e601682db00e200e416e82d9024a01b201cc02d05b600fc090802d807200b40248030807300e439f8039005a1bec3a28009053901363c6876305261e7a01cc039005a012600487b5108500e6016811100721c1c00481088073))) (q (q (ReplayFast.packedGroup 4 0x2600082dd00c601c2003c069006a0bbc4a8800f0025001602e8001800a000402d40058002008c003801d010211f405c4001801a001c002800100461a1c0268469004e00dc11180088003006429780070022012c002800d000201d2008c52f0052004401040298016008c1f880a08023003403e8029000a00445cd4029807600160308023000e00740024027808612f40354023801a2c7c0638023019a09244a74023963e014c003804b001a03ba00ec11b091a047c1b584bd00860142008c007001a01640c5814f0022030408980310601004e01a8029026a01ca007c9a1009100360098007001e000c011800d003a009c3db827a800300b4000407394ba0002037c2c1000101b63ff800080d714ac000406994620002033ca9b0001014655b8000809b196c000404b932e0002024c5e90001011e12680008087021c0004039810a000201bc201000100d6154800080670aec000403183f20002015c2630001003e0078013803a009c00680490025003e00e8027001a14bc007804d012e154a007c001003a001c0138b1f08d200e4297800d00a2128c261800b0266003c0464027825e000200ec037003305dc029400f801a0fc43a2871b05be02fa006c0011462001e000800d0446006400382250066003c06e8b4501aa02ac0d180cb00b1) (ReplayFast.packedGroup 3 0x1c400583f100290026000800505ba0b6c001804500ee002403d800f11de01c2007c001001201ec16e82db00060114007806504660ed402a400f800600340238056801300fc00640038002001404f800f000a000416d8003013e003403b805f0012002c1f8895f0946009405840098012000e000809f00d2005c00c80030166023c0094019802e000403b82db00d2019409b82dc802f000403b802b00720034037806d022e019c48c803313b6005c4ac821d05b6015401780a4802b000405d809900ed0046005807707e2000c00a80108027000405a804e8023027c046400f801601dc1f88003002a0232006c0010079)) (q (ReplayFast.packedGroup 1 0x1dc03882db000e006c0324007800604640064005801a0104001c00500020044000800700ca01dc0018045003e0152003c001000a01dc0048003000e) (ReplayFast.packedGroup 0 0x34001847f000a13a4570834f04ce000402a808f017602ba002c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453387 : (runProg 6 (evenMask 217) (s2453387,get4 s2453387 0) p2453387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h100 h105 h106 h112 h120 h122 h123 h125 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3538 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2453387 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1318 u89 89) u122 122),Z2383,Z3823⟩,⟨Z459,Z1456,Z2675,Z3981⟩,⟨Z777,Z1571,Z2858,(R Z4054 u109 109)⟩,⟨Z1019,(R u70 Z1944 70),Z3158,(R Z4139 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1374 u89 89) u123 123),(R (R Z2456 u64 64) u176 176),Z3912⟩,⟨(R (R Z526 u73 73) u107 107),Z1494,(R (R Z2752 u113 113) u125 125),(R Z3999 u112 112)⟩,⟨Z863,(R (R Z1612 u64 64) u160 160),(R u57 Z2918 57),Z4072⟩,⟨(R u70 Z1095 70),(R u71 Z2000 71),(R (R Z3236 u64 64) u191 191),Z4159⟩⟩,⟨⟨(R u70 Z277 70),Z1390,(R Z2567 u178 178),Z3936⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1522,(R u120 Z2790 120),Z4017⟩,⟨Z916,Z1638,(R u57 Z3003 57),(R Z4092 u107 107)⟩,⟨(R u71 Z1148 71),(R u106 Z2156 106),Z3303,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1412,(R (R Z2642 u113 113) u123 123),(R Z3961 u109 109)⟩,⟨(R u71 Z720 71),Z1543,(R Z2829 u56 56),Z4035⟩,⟨Z964,Z1801,Z3098,(R Z4111 u100 100)⟩,⟨(R u57 Z1223 57),Z2233,Z3384,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨Z35,Z1322,Z2387,Z3868⟩,⟨(R Z468 u73 73),(R (R Z1477 u89 89) u125 125),Z2682,Z3985⟩,⟨(R u1 Z802 1),Z1576,(R u120 Z2892 120),Z4058⟩,⟨Z1045,(R u70 Z1950 70),(R Z3183 u190 190),(R Z4144 u112 112)⟩⟩,⟨⟨(R Z189 u100 100),Z1378,(R u57 Z2490 57),(R Z3920 u107 107)⟩,⟨(R Z550 u140 140),Z1508,Z2760,Z4003⟩,⟨Z878,Z1616,(R u57 Z2925 57),Z4077⟩,⟨(R u70 Z1102 70),Z2011,(R (R Z3258 u123 123) u125 125),Z4166⟩⟩,⟨⟨(R u7 Z285 7),Z1394,(R (R Z2589 u113 113) u122 122),Z3944⟩,⟨(R u70 Z664 70),Z1528,(R u120 Z2794 120),(R Z4022 u107 107)⟩,⟨Z933,Z1705,(R u57 Z3013 57),Z4096⟩,⟨(R u71 Z1155 71),Z2188,Z3317,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1416,Z2647,Z3965⟩,⟨(R u71 Z727 71),Z1550,(R u120 Z2837 120),(R Z4040 u112 112)⟩,⟨(R Z976 u148 148),(R Z1823 u164 164),(R (R Z3102 u122 122) u123 123),(R Z4125 u107 107)⟩,⟨(R u57 Z1234 57),Z2243,Z3390,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1346 u155 155),Z2392,Z3902⟩,⟨Z481,Z1481,(R u120 Z2691 120),Z3989⟩,⟨(R u65 Z830 65),Z1582,(R u120 Z2907 120),Z4063⟩,⟨(R Z1054 u69 69),(R u7 Z1967 7),(R (R Z3206 u122 122) u125 125),Z4148⟩⟩,⟨⟨(R u6 Z257 6),Z1382,(R u57 Z2505 57),Z3925⟩,⟨Z563,Z1512,Z2771,Z4009⟩,⟨Z889,Z1620,(R u57 Z2948 57),(R Z4082 u112 112)⟩,⟨(R u7 Z1126 7),(R u120 Z2040 120),(R (R Z3263 u123 123) u125 125),(R u7 Z1126 7)⟩⟩,⟨⟨(R u71 Z301 71),Z1404,Z2594,Z3950⟩,⟨(R u70 Z673 70),Z1534,Z2806,Z4026⟩,⟨Z942,Z1748,(R (R Z3073 u64 64) u188 188),Z4101⟩,⟨Z1174,(R (R Z2194 u41 41) u171 171),Z3321,Z1174⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1420,Z2655,Z3969⟩,⟨Z735,Z1562,(R u120 Z2841 120),Z4045⟩,⟨Z986,(R (R (R Z1900 u69 69) u97 97) u109 109),(R u57 Z3111 57),(R Z4130 u107 107)⟩,⟨(R Z1291 u154 154),Z2332,Z3469,(R Z1291 u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1370 u89 89) u123 123),Z2401,Z3907⟩,⟨Z500,Z1488,(R (R Z2747 u113 113) u125 125),(R Z3995 u107 107)⟩,⟨Z849,Z1593,(R u120 Z2911 120),(R Z4068 u109 109)⟩,⟨(R u70 Z1086 70),(R u71 Z1993 71),Z3211,Z4153⟩⟩,⟨⟨(R u70 Z273 70),Z1386,(R Z2562 u178 178),Z3929⟩,⟨Z577,Z1517,(R u120 Z2783 120),Z4013⟩,⟨Z897,Z1634,(R u57 Z2955 57),Z4087⟩,⟨(R u71 Z1139 71),(R u106 (R u105 Z2147 105) 106),(R u120 Z3295 120),(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1408,(R Z2619 u179 179),(R Z3955 u100 100)⟩,⟨Z686,Z1538,Z2820,Z4031⟩,⟨Z951,Z1754,(R (R Z3077 u64 64) u188 188),(R Z4106 u100 100)⟩,⟨(R u120 Z1204 120),Z2229,Z3375,(R u120 Z1204 120)⟩⟩,⟨⟨Z421,Z1427,Z2662,Z3977⟩,⟨Z755,Z1566,Z2846,Z4049⟩,⟨Z1000,(R u70 Z1935 70),(R u57 Z3118 57),(R Z4134 u109 109)⟩,⟨Z1306,(R u106 Z2372 106),Z3550,Z1306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1319 u89 89) u122 122),Z2384,Z3824⟩,⟨(R u106 Z460 106),Z1462,Z2677,Z3982⟩,⟨(R Z787 u112 112),Z1572,(R u120 Z2886 120),(R Z4055 u112 112)⟩,⟨(R Z1027 u5 5),(R u70 Z1946 70),(R (R Z3179 u64 64) u190 190),(R Z4140 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1375,(R (R Z2458 u64 64) u176 176),Z3914⟩,⟨Z527,Z1496,Z2753,(R Z4000 u112 112)⟩,⟨Z873,(R (R Z1613 u64 64) u160 160),(R u57 Z2919 57),Z4074⟩,⟨(R u70 Z1097 70),(R u71 Z2002 71),(R Z3237 u191 191),Z4160⟩⟩,⟨⟨(R u70 Z278 70),Z1391,Z2583,Z3937⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1523,(R u120 Z2791 120),Z4018⟩,⟨Z926,Z1639,(R u57 Z3010 57),(R Z4093 u109 109)⟩,⟨(R u71 Z1150 71),(R u106 Z2158 106),(R u120 Z3305 120),(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1413,(R (R Z2644 u113 113) u123 123),(R Z3962 u109 109)⟩,⟨(R u71 Z721 71),Z1544,(R u120 Z2833 120),(R Z4036 u100 100)⟩,⟨(R Z973 u148 148),Z1805,(R (R Z3099 u122 122) u123 123),(R Z4112 u100 100)⟩,⟨(R u57 Z1225 57),Z2240,Z3385,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1328,Z2388,Z3897⟩,⟨Z474,(R Z1478 u125 125),(R u120 Z2684 120),Z3986⟩,⟨(R u1 Z806 1),Z1578,(R u120 Z2896 120),Z4060⟩,⟨Z1048,(R u70 Z1951 70),(R (R Z3184 u64 64) u190 190),(R Z4145 u112 112)⟩⟩,⟨⟨(R Z190 u100 100),Z1379,(R u57 Z2493 57),(R Z3921 u109 109)⟩,⟨(R Z551 u140 140),Z1509,Z2761,Z4004⟩,⟨Z880,Z1617,(R u57 Z2927 57),(R Z4078 u100 100)⟩,⟨(R u70 Z1103 70),Z2016,(R (R Z3259 u123 123) u125 125),Z4167⟩⟩,⟨⟨(R u7 Z286 7),Z1395,(R (R Z2591 u113 113) u122 122),Z3946⟩,⟨(R u70 Z667 70),Z1531,Z2796,(R Z4023 u109 109)⟩,⟨Z935,(R u106 Z1736 106),(R u57 Z3014 57),Z4097⟩,⟨(R u71 Z1156 71),(R (R Z2191 u41 41) u171 171),Z3318,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1417,Z2649,Z3966⟩,⟨(R u71 Z729 71),Z1553,(R u120 Z2838 120),Z4041⟩,⟨(R Z977 u148 148),(R Z1824 u164 164),(R Z3104 u122 122),(R Z4126 u107 107)⟩,⟨(R u57 Z1235 57),(R u106 Z2265 106),Z3415,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1347 u155 155),Z2393,Z3903⟩,⟨Z484,Z1482,Z2700,Z3990⟩,⟨(R (R Z840 u89 89) u113 113),Z1583,(R u120 Z2908 120),Z4064⟩,⟨(R u6 Z1069 6),(R u7 Z1968 7),(R (R Z3207 u122 122) u125 125),Z4150⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1383,(R u57 Z2506 57),Z3926⟩,⟨Z564,Z1513,(R u120 Z2780 120),Z4010⟩,⟨Z892,Z1621,(R u57 Z2950 57),Z4083⟩,⟨(R u7 Z1129 7),(R (R Z2059 u100 100) u112 112),Z3291,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z302 71),Z1405,(R Z2615 u179 179),Z3952⟩,⟨(R u70 Z674 70),Z1535,Z2817,Z4027⟩,⟨Z945,Z1749,(R (R Z3074 u64 64) u188 188),(R (R Z4103 u100 100) u107 107)⟩,⟨(R Z1187 u56 56),(R Z2195 u171 171),Z3328,(R Z1187 u56 56)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1421,Z2656,Z3970⟩,⟨Z739,Z1563,Z2843,Z4046⟩,⟨Z988,(R u6 Z1918 6),(R u57 Z3112 57),(R Z4131 u107 107)⟩,⟨(R Z1292 u154 154),Z2333,Z3472,(R Z1292 u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1371 u89 89) u123 123),(R (R (R Z2429 u107 107) u109 109) u112 112),Z3908⟩,⟨Z506,Z1490,(R (R Z2748 u113 113) u125 125),(R Z3996 u107 107)⟩,⟨Z856,(R Z1608 u160 160),(R u57 Z2914 57),(R Z4069 u112 112)⟩,⟨(R u70 Z1089 70),(R u71 Z1994 71),(R (R Z3232 u64 64) u191 191),Z4155⟩⟩,⟨⟨(R u70 Z274 70),Z1387,(R Z2563 u178 178),Z3930⟩,⟨Z578,Z1518,Z2784,Z4014⟩,⟨Z898,Z1635,(R u57 Z3000 57),Z4088⟩,⟨(R u71 Z1142 71),(R u106 (R u105 Z2148 105) 106),Z3297,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1409,(R Z2620 u179 179),(R Z3956 u100 100)⟩,⟨(R u7 Z703 7),Z1539,Z2821,Z4032⟩,⟨Z958,Z1763,(R (R Z3078 u64 64) u188 188),(R Z4107 u100 100)⟩,⟨(R u120 Z1207 120),Z2230,Z3376,(R u120 Z1207 120)⟩⟩,⟨⟨Z424,Z1428,Z2663,Z3978⟩,⟨Z758,Z1567,Z2847,Z4050⟩,⟨Z1001,(R u70 Z1938 70),(R u57 Z3122 57),(R Z4135 u109 109)⟩,⟨Z1307,(R u106 Z2374 106),Z3610,Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1320 u89 89) u122 122),Z2385,Z3854⟩,⟨(R u106 Z463 106),Z1468,(R u120 Z2678 120),Z3983⟩,⟨(R Z789 u112 112),Z1573,(R u120 Z2887 120),Z4056⟩,⟨Z1035,(R u70 Z1947 70),(R (R Z3180 u64 64) u190 190),(R Z4141 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1376,(R (R Z2460 u64 64) u176 176),(R Z3916 u100 100)⟩,⟨Z533,Z1499,Z2758,Z4001⟩,⟨Z875,Z1614,(R u57 Z2922 57),Z4075⟩,⟨(R u70 Z1099 70),(R u71 Z2003 71),Z3246,Z4161⟩⟩,⟨⟨(R u70 Z279 70),Z1392,Z2586,Z3938⟩,⟨(R u6 Z648 6),Z1525,(R u120 Z2792 120),Z4019⟩,⟨Z928,Z1693,(R u57 Z3011 57),(R Z4094 u112 112)⟩,⟨(R u71 Z1152 71),(R u106 Z2161 106),(R u120 Z3308 120),(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1414,(R Z2645 u123 123),(R Z3963 u112 112)⟩,⟨(R u71 Z723 71),Z1547,(R u120 Z2834 120),(R Z4038 u107 107)⟩,⟨(R Z974 u148 148),(R Z1820 u164 164),(R (R Z3100 u122 122) u123 123),(R (R Z4123 u107 107) u109 109)⟩,⟨(R u57 Z1226 57),Z2241,Z3386,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1344 u155 155),Z2389,Z3898⟩,⟨Z478,(R (R Z1479 u89 89) u125 125),(R u120 Z2686 120),Z3987⟩,⟨(R u65 Z821 65),Z1579,(R u120 Z2900 120),Z4061⟩,⟨(R Z1051 u69 69),Z1952,Z3198,(R Z4146 u112 112)⟩⟩,⟨⟨(R u6 Z255 6),Z1380,(R u57 Z2496 57),(R Z3922 u109 109)⟩,⟨(R Z552 u140 140),Z1510,Z2762,Z4005⟩,⟨Z884,Z1618,(R (R u57 (R Z2929 u41 41) 57) u185 185),(R Z4080 u107 107)⟩,⟨(R u7 Z1116 7),Z2022,(R (R Z3260 u123 123) u125 125),(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 Z287 7),Z1402,(R (R Z2592 u113 113) u122 122),Z3947⟩,⟨(R u70 Z668 70),Z1532,Z2797,(R Z4024 u112 112)⟩,⟨Z937,(R (R Z1742 u97 97) u100 100),(R u57 Z3015 57),Z4099⟩,⟨Z1163,(R (R Z2192 u41 41) u171 171),Z3319,Z1163⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1418,Z2650,Z3967⟩,⟨(R u71 Z730 71),Z1560,(R u120 Z2839 120),Z4042⟩,⟨Z978,(R Z1825 u164 164),(R u57 Z3106 57),(R Z4127 u107 107)⟩,⟨Z1269,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3425,Z1269⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1353,Z2394,Z3904⟩,⟨Z490,Z1485,(R Z2721 u181 181),(R Z3991 u100 100)⟩,⟨Z845,Z1585,(R u120 Z2909 120),(R Z4065 u100 100)⟩,⟨(R u6 Z1074 6),(R u71 Z1988 71),(R (R Z3209 u122 122) u125 125),Z4151⟩⟩,⟨⟨(R u70 Z271 70),Z1384,Z2541,Z3927⟩,⟨Z574,Z1514,(R u120 Z2781 120),Z4011⟩,⟨Z894,Z1624,(R u57 Z2951 57),Z4084⟩,⟨(R u7 Z1130 7),(R u106 (R u105 Z2144 105) 106),(R u120 Z3292 120),(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z303 71),Z1406,(R Z2616 u179 179),Z3953⟩,⟨(R u70 Z676 70),Z1536,Z2818,Z4029⟩,⟨Z947,Z1751,(R (R Z3075 u64 64) u188 188),(R (R Z4104 u100 100) u109 109)⟩,⟨(R u120 Z1196 120),Z2223,Z3372,(R u120 Z1196 120)⟩⟩,⟨⟨(R u1 Z370 1),Z1422,Z2657,Z3974⟩,⟨Z749,Z1564,Z2844,Z4047⟩,⟨Z998,(R u6 Z1920 6),(R u57 Z3116 57),(R (R Z4132 u109 109) u112 112)⟩,⟨(R Z1293 u154 154),Z2343,Z3517,(R Z1293 u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1372 u89 89) u123 123),(R (R (R Z2430 u107 107) u109 109) u112 112),Z3909⟩,⟨(R (R Z522 u73 73) u107 107),Z1491,(R Z2750 u125 125),(R Z3997 u109 109)⟩,⟨Z858,(R (R Z1609 u64 64) u160 160),(R u57 Z2915 57),Z4070⟩,⟨(R u70 Z1091 70),(R u71 Z1997 71),(R (R Z3233 u64 64) u191 191),Z4156⟩⟩,⟨⟨(R u70 Z275 70),Z1388,(R Z2564 u178 178),Z3933⟩,⟨Z579,Z1519,Z2787,Z4015⟩,⟨Z905,Z1636,(R u57 Z3001 57),Z4089⟩,⟨(R u71 Z1144 71),(R u106 (R u105 Z2150 105) 106),(R u120 Z3299 120),(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1410,Z2626,(R Z3959 u107 107)⟩,⟨(R u71 Z714 71),Z1540,Z2823,Z4033⟩,⟨Z960,(R (R (R Z1794 u97 97) u100 100) u107 107),Z3095,(R Z4108 u100 100)⟩,⟨Z1210,Z2231,Z3378,Z1210⟩⟩,⟨⟨Z433,(R Z1450 u157 157),Z2667,Z3979⟩,⟨Z760,Z1569,Z2849,(R Z4051 u100 100)⟩,⟨Z1002,(R u70 Z1940 70),(R u57 Z3123 57),(R Z4137 u109 109)⟩,⟨Z1312,(R (R Z2379 u109 109) u112 112),Z3696,Z1312⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z1321 u122 122),Z2386,Z3866⟩,⟨(R u106 Z466 106),(R (R Z1476 u89 89) u125 125),(R u120 Z2680 120),Z3984⟩,⟨(R u1 Z795 1),Z1575,(R u120 Z2890 120),Z4057⟩,⟨Z1041,(R u70 Z1949 70),(R (R Z3181 u64 64) u190 190),(R Z4142 u112 112)⟩⟩,⟨⟨Z161,Z1377,(R (R Z2461 u64 64) u176 176),(R Z3919 u107 107)⟩,⟨Z534,Z1500,Z2759,Z4002⟩,⟨Z876,Z1615,(R u57 Z2923 57),Z4076⟩,⟨(R u70 Z1100 70),(R u71 Z2004 71),Z3247,Z4165⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1393,(R (R Z2588 u113 113) u122 122),Z3942⟩,⟨(R u70 Z661 70),Z1526,(R u120 Z2793 120),(R Z4020 u100 100)⟩,⟨Z931,Z1696,(R u57 Z3012 57),Z4095⟩,⟨(R u71 Z1153 71),(R (R u106 Z2169 106) u122 122),(R Z3313 u112 112),(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1415,(R (R Z2646 u113 113) u123 123),(R Z3964 u112 112)⟩,⟨(R u71 Z726 71),Z1549,(R u120 Z2836 120),(R Z4039 u109 109)⟩,⟨(R Z975 u148 148),(R Z1821 u164 164),(R (R Z3101 u122 122) u123 123),(R (R Z4124 u107 107) u112 112)⟩,⟨(R u57 Z1229 57),Z2242,Z3388,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1345 u155 155),Z2390,Z3901⟩,⟨Z480,(R (R Z1480 u89 89) u125 125),Z2688,Z3988⟩,⟨(R u65 Z824 65),Z1581,(R u120 Z2906 120),Z4062⟩,⟨(R Z1053 u69 69),(R u7 Z1965 7),(R (R Z3205 u122 122) u125 125),Z4147⟩⟩,⟨⟨(R u6 Z256 6),Z1381,(R u57 Z2499 57),(R Z3924 u112 112)⟩,⟨(R Z553 u140 140),Z1511,Z2770,Z4006⟩,⟨Z886,Z1619,(R u57 Z2947 57),(R Z4081 u109 109)⟩,⟨(R u7 Z1118 7),(R Z2035 u56 56),(R Z3262 u123 123),(R u7 Z1118 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1403,(R Z2593 u122 122),Z3948⟩,⟨(R u70 Z670 70),Z1533,Z2804,Z4025⟩,⟨Z939,Z1746,Z3052,Z4100⟩,⟨Z1168,(R (R Z2193 u41 41) u171 171),Z3320,Z1168⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1419,Z2651,Z3968⟩,⟨(R u71 Z732 71),Z1561,(R u120 Z2840 120),Z4043⟩,⟨Z982,Z1866,(R u57 Z3110 57),(R Z4129 u107 107)⟩,⟨(R Z1290 u154 154),Z2329,Z3446,(R Z1290 u154 154)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1356,Z2399,Z3906⟩,⟨Z493,Z1486,Z2729,(R Z3992 u100 100)⟩,⟨Z847,Z1587,(R u120 Z2910 120),(R Z4067 u107 107)⟩,⟨(R u6 Z1077 6),(R u71 Z1991 71),(R Z3210 u122 122),Z4152⟩⟩,⟨⟨(R u70 Z272 70),Z1385,Z2545,Z3928⟩,⟨Z575,Z1516,(R u120 Z2782 120),Z4012⟩,⟨Z896,Z1626,(R u57 Z2953 57),Z4085⟩,⟨(R Z1132 u151 151),(R u106 (R u105 Z2145 105) 106),Z3294,(R Z1132 u151 151)⟩⟩,⟨⟨(R u71 Z308 71),Z1407,(R Z2618 u179 179),Z3954⟩,⟨(R u70 Z679 70),Z1537,Z2819,Z4030⟩,⟨Z950,Z1752,(R Z3076 u188 188),(R (R Z4105 u100 100) u112 112)⟩,⟨(R u120 Z1198 120),Z2228,Z3373,(R u120 Z1198 120)⟩⟩,⟨⟨(R u1 Z373 1),Z1423,Z2661,Z3976⟩,⟨Z752,Z1565,Z2845,Z4048⟩,⟨Z999,(R u6 Z1921 6),(R u57 Z3117 57),(R Z4133 u109 109)⟩,⟨(R Z1295 u154 154),Z2345,Z3545,(R Z1295 u154 154)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1373 u123 123),(R (R (R Z2431 u107 107) u109 109) u112 112),Z3910⟩,⟨(R (R Z524 u73 73) u107 107),Z1492,(R (R Z2751 u113 113) u125 125),(R Z3998 u109 109)⟩,⟨Z860,(R (R Z1610 u64 64) u160 160),(R u57 Z2916 57),Z4071⟩,⟨(R u70 Z1093 70),(R u71 Z1999 71),(R (R Z3234 u64 64) u191 191),Z4157⟩⟩,⟨⟨(R u70 Z276 70),Z1389,(R Z2565 u178 178),Z3934⟩,⟨(R Z602 u5 5),Z1520,Z2788,Z4016⟩,⟨Z907,Z1637,(R u57 Z3002 57),(R Z4090 u100 100)⟩,⟨(R u71 Z1146 71),(R u106 Z2154 106),(R u120 Z3301 120),(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1411,(R (R Z2641 u113 113) u123 123),(R Z3960 u107 107)⟩,⟨(R u71 Z717 71),Z1541,Z2824,Z4034⟩,⟨Z963,Z1800,Z3097,(R Z4110 u100 100)⟩,⟨(R u57 Z1220 57),Z2232,Z3382,(R u57 Z1220 57)⟩⟩,⟨⟨(R Z443 u42 42),(R Z1453 u157 157),(R u120 Z2674 120),Z3980⟩,⟨Z771,Z1570,Z2850,(R Z4053 u107 107)⟩,⟨Z1003,(R u70 Z1941 70),(R u57 Z3124 57),(R Z4138 u109 109)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2382,Z3756,(R (R Z1317 u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453387 ok2453387)
