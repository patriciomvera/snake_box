import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2463485 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 12080283700) (lf 548883) (lf 548883)) (lf 16040452263) (lf 114912858317001) (lf 3219847)) (node (node (lf 10109040946669330530323) (lf 16643981408) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 16711622809) (lf 6510223393) (lf 3350935)) (node (lf 10805829787) (lf 9298023808194401632412) (lf 59930565189709) (lf 3506547)) (node (lf 1384489) (lf 1646665) (lf 141303419347177) (lf 1106016))) (node (node (node (lf 581639) (lf 12483084346) (lf 581639) (lf 581639)) (lf 3557187619) (lf 8120967241) (lf 3293453)) (node (node (lf 1253527) (lf 138554169589866) (lf 1253527) (lf 1253527)) (lf 11584834534455804051498) (lf 1603340847750348836) (lf 3244363)) (node (lf 87046200935750735069642768) (lf 140200686117039) (lf 132507057873069) (lf 3539325)) (node (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 140754200363192) (lf 12885426193))) (node (node (node (lf 368669) (lf 139650862661696) (lf 368669) (lf 368669)) (lf 103366442524820) (lf 68725718605909) (lf 3490077)) (node (lf 50031738707987) (lf 33539064504365) (lf 132506789388457) (lf 3440993)) (node (lf 11476983971) (lf 106115691421873) (lf 62129856929895) (lf 12885991488)) (node (lf 7315234859) (lf 14027432133) (lf 69826438225983) (lf 92369177608216))) (node (node (node (lf 1433759) (lf 16107044948) (lf 1433759) (lf 1433759)) (lf 66524279119913) (lf 69825498701915) (lf 3244331)) (node (lf 12684861595) (lf 139101174472891) (lf 61030076801067) (lf 3441003)) (node (lf 125906229469349) (lf 6644392003) (lf 132507192090799) (lf 139271)) (node (lf 3288719403) (lf 14027448519) (lf 141304359002305) (lf 102265856147496)))) (node (node (node (node (lf 10872733828) (lf 12080431156) (lf 10872733828) (lf 10872733828)) (lf 62125695688745) (lf 6241820741) (lf 3416479)) (node (node (lf 46732801122323) (lf 128658162139236) (lf 46732801122323) (lf 46732801122323)) (lf 101716973658265) (lf 6778806339) (lf 3473729)) (node (lf 12819095707) (lf 35738356244511) (lf 68727060930661) (lf 3424633)) (node (lf 31339370061861) (lf 128106595147913) (lf 9445818464107209818288) (lf 16107044871))) (node (node (node (lf 1630343) (lf 138550948364346) (lf 1630343) (lf 1630343)) (lf 11289668610479358230546) (lf 1549304248150851608) (lf 3244303)) (node (node (lf 84626873552489231146975240) (lf 139654083887216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11584834533905444192282) (lf 127558718357668) (lf 3342673)) (node (lf 864779649745649808) (lf 17114325179) (lf 139104127639757) (lf 3441023)) (node (lf 58827831894059) (lf 5167996997) (lf 208915598639164) (lf 737297))) (node (node (node (lf 1417373) (lf 125357748158536) (lf 1417373) (lf 1417373)) (lf 12819308695) (lf 53332555767885) (lf 3277089)) (node (lf 12483543195) (lf 68723570860061) (lf 136905372803273) (lf 3228003)) (node (lf 55528088969251) (lf 106115557105825) (lf 62129856897103) (lf 1089626)) (node (lf 7315365933) (lf 15906611405) (lf 1720444884026638398) (lf 109961363914776))) (node (node (node (lf 139273) (lf 786522) (lf 139273) (lf 139273)) (lf 66524816023577) (lf 69825364451407) (lf 3277107)) (node (lf 14832378013) (lf 139100906021037) (lf 13355938164155175485482) (lf 3342701)) (node (lf 8412526040113757855876) (lf 55530505183301) (lf 140203773485231) (lf 11274616839)) (node (lf 3154468903) (lf 14966972619) (lf 141304224751857) (lf 11275026472)))) (node (node (node (node (lf 565253) (lf 138550545711156) (lf 565253) (lf 565253)) (lf 62126769446953) (lf 14966907031) (lf 3383707)) (node (node (lf 83418980732527781374738436) (lf 139653278580836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136902151184553) (lf 6913024035) (lf 3195205)) (node (lf 14966841503) (lf 69823216705583) (lf 68727060930605) (lf 3187075)) (node (lf 10920724715757726105608) (lf 1044949476249731208) (lf 2039929) (lf 16912449543))) (node (node (node (lf 110512261243017) (lf 12885639232) (lf 110512261243017) (lf 110512261243017)) (lf 33538661834773) (lf 1558297154291458074) (lf 3522835)) (node (lf 828750302635262088) (lf 855787295844155546) (lf 1612349146651181126) (lf 3277145)) (node (lf 2885984291) (lf 17114325151) (lf 132507057823917) (lf 1187973)) (node (lf 102816082649251) (lf 7315529805) (lf 141304224653501) (lf 15301640209))) (node (node (node (lf 253969) (lf 136352864600136) (lf 253969) (lf 253969)) (lf 12349390998) (lf 68725987057693) (lf 3326247)) (node (lf 4093878299) (lf 68723839311917) (lf 1117024664621449384) (lf 3457381)) (node (lf 55528894308389) (lf 9445602264933595545760) (lf 69826438324327) (lf 835589)) (node (lf 12684992683) (lf 6376005711) (lf 141304358887615) (lf 125354526933016))) (node (node (node (lf 1187977) (lf 16107044954) (lf 1187977) (lf 1187977)) (lf 12416622761) (lf 17114587295) (lf 3473717)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 129758144315562) (lf 3441009)) (node (lf 56628003266595) (lf 97926681079912863791333380) (lf 1974385) (lf 12482723847)) (node (lf 7449600047) (lf 16040845519) (lf 1157564759124410608) (lf 128654135607336)))) (node (node (node (node (lf 1613957) (lf 12482936890) (lf 1613957) (lf 1613957)) (lf 132504104607913) (lf 6510256153) (lf 3178765)) (node (node (lf 98966516703364) (lf 16912449638) (lf 98966516703364) (lf 98966516703364)) (lf 1531963) (lf 1876069) (lf 3211591)) (node (lf 53330676293663) (lf 140200686117051) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 128104447402121) (lf 58829174300739) (lf 140754200363192) (lf 11274616849))) (node (node (node (lf 237585) (lf 128655746220096) (lf 237585) (lf 237585)) (lf 11363446580124630417428) (lf 53332555817037) (lf 3162395)) (node (lf 50029725442067) (lf 35738222026805) (lf 1612349146650951718) (lf 3490139)) (node (lf 3422904355) (lf 11806208975238779568160) (lf 139104127590573) (lf 12080021509)) (node (lf 837765199746654370) (lf 14027432139) (lf 140754468831420) (lf 16643981329))) (node (node (node (lf 9961593105864873607174) (lf 786516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737953542185) (lf 14832730268) (lf 3457321)) (node (lf 6241624093) (lf 95507501207548606221221916) (lf 1925227) (lf 3457383)) (node (lf 125905424130211) (lf 4765294659) (lf 69826438291535) (lf 16643981317)) (node (lf 12684992677) (lf 6375989319) (lf 140754602934462) (lf 136349643374616))) (node (node (node (lf 1812111379) (lf 15301640288) (lf 1812111379) (lf 1812111379)) (lf 12953526425) (lf 6510338129) (lf 3391803)) (node (lf 4228112411) (lf 139100905971869) (lf 68727060930667) (lf 3359091)) (node (lf 11342766243) (lf 56629748359235) (lf 13577312605488510795824) (lf 688135)) (node (lf 11745452199) (lf 62128917192781) (lf 1157563659344281792) (lf 139649252048936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080332852) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 132505178595533) (lf 3227907)) (node (node (lf 1220629) (lf 16912449632) (lf 1220629) (lf 1220629)) (lf 106115288703145) (lf 12986944728738600452128) (lf 3375425)) (node (lf 10805829783) (lf 9298023808193998979228) (lf 59930565189677) (lf 3252619)) (node (lf 26940786663461) (lf 44535120453701) (lf 141303419347153) (lf 15301640199))) (node (node (node (lf 1122439) (lf 128655343566906) (lf 1122439) (lf 1122439)) (lf 3557187603) (lf 6510157849) (lf 3326221)) (node (node (lf 1302679) (lf 139653681234026) (lf 1302679) (lf 1302679)) (lf 11584834534455804051482) (lf 130307766132901) (lf 3342667)) (node (lf 106113677910169) (lf 140200686117023) (lf 139104127639781) (lf 3359103)) (node (lf 1400875) (lf 13826097355) (lf 2072701) (lf 13422362641))) (node (node (node (lf 630813) (lf 13422461000) (lf 630813) (lf 630813)) (lf 101167217803412) (lf 51133398294557) (lf 3490079)) (node (lf 10404224882845128286226) (lf 33539064504349) (lf 136904835899593) (lf 3473761)) (node (lf 93469629776035) (lf 141300197744829) (lf 69826572574827) (lf 688133)) (node (lf 3288703013) (lf 15906513101) (lf 210015244632158) (lf 98966247473176))) (node (node (node (lf 1695903) (lf 16643981396) (lf 1695903) (lf 1695903)) (lf 66524279119897) (lf 53332690034719) (lf 3309867)) (node (lf 14832345243) (lf 103916399665325) (lf 13355938164705535475786) (lf 3457387)) (node (lf 125906229502117) (lf 1613893) (lf 140203907735759) (lf 1187975)) (node (lf 3288719399) (lf 14966989007) (lf 141304358969585) (lf 105564391079976)))) (node (node (node (node (lf 73733) (lf 128654940913716) (lf 73733) (lf 73733)) (lf 62126769446959) (lf 5704818709) (lf 3449251)) (node (node (lf 29139004497941) (lf 131956697071716) (lf 29139004497941) (lf 29139004497941)) (lf 136901614280873) (lf 6778806307) (lf 3522881)) (node (lf 14966579355) (lf 69823350956091) (lf 62129722662989) (lf 3449251)) (node (lf 26940786647049) (lf 936859236700815496) (lf 9445818463007429755056) (lf 16107233392))) (node (node (node (lf 1122313) (lf 139650460008506) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 52233044189211) (lf 3260687)) (node (node (lf 828750302635278484) (lf 138555109113976) (lf 828750302635278484) (lf 828750302635278484)) (lf 103916399583387) (lf 129757741613220) (lf 3375445)) (node (lf 864779649745617040) (lf 140200551866543) (lf 139104127639725) (lf 3473791)) (node (lf 58827831861283) (lf 7315497035) (lf 1711436585126035516) (lf 1187930))) (node (node (node (lf 1679517) (lf 13422608456) (lf 1679517) (lf 1679517)) (lf 12819161239) (lf 68725987057749) (lf 3227941)) (node (lf 1286173) (lf 35738221977645) (lf 136905372803241) (lf 3375461)) (node (lf 55528894275619) (lf 141300197728433) (lf 62129856897071) (lf 786437)) (node (lf 90673421238059478307651620) (lf 1695823) (lf 1720444884026638398) (lf 10201235480))) (node (node (node (lf 270353) (lf 15301640282) (lf 270353) (lf 270353)) (lf 66524279021593) (lf 69825364451359) (lf 3375413)) (node (lf 12684861589) (lf 139100906021021) (lf 130857723322570) (lf 3285391)) (node (lf 1368103) (lf 55531042054213) (lf 1080995317913600174) (lf 11275395112)) (node (lf 4228243499) (lf 16040714443) (lf 141304224751809) (lf 11275075624)))) (node (node (node (node (lf 1122437) (lf 139650057355316) (lf 1122437) (lf 1122437)) (lf 91880723694654925561987088) (lf 14899789974) (lf 3178761)) (node (node (lf 99516339658901) (lf 15704342630) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184537) (lf 7181459523) (lf 3227973)) (node (lf 1318945) (lf 69823216705567) (lf 68726792429645) (lf 3219847)) (node (lf 10920724719606218145800) (lf 1663051) (lf 25233924152) (lf 17046683655))) (node (node (node (lf 6198790635083801870468) (lf 12885688384) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 29140480991253) (lf 1558296054712582170) (lf 3277077)) (node (lf 1269787) (lf 103366643761306) (lf 1612349146651181094) (lf 3359067)) (node (lf 3422855203) (lf 9371810785588751483038) (lf 139104396091597) (lf 10201636888)) (node (lf 129204361715875) (lf 6241755205) (lf 141304224522429) (lf 835601))) (node (node (node (lf 385041) (lf 138551887888456) (lf 385041) (lf 385041)) (lf 104465954029718) (lf 68725718556749) (lf 3375401)) (node (lf 2214830101) (lf 68723839311901) (lf 1080992018976014504) (lf 3359079)) (node (lf 55528894341157) (lf 9445602264933595480224) (lf 61030076833871) (lf 15704342533)) (node (lf 15906218155) (lf 7449747535) (lf 141304358756543) (lf 10201382936))) (node (node (node (lf 1319057) (lf 16643981402) (lf 1319057) (lf 1319057)) (lf 12416622745) (lf 139652943691934) (lf 3522869)) (node (lf 2214846491) (lf 139101174472877) (lf 130857655943338) (lf 3457393)) (node (lf 10846892702916925472774) (lf 125907840344261) (lf 62129856716849) (lf 12885426183)) (node (lf 11879702699) (lf 8781650092566125297862) (lf 1157564759124410560) (lf 131952670539816)))) (node (node (node (node (lf 73735) (lf 12482986042) (lf 73735) (lf 73735)) (lf 7084346957107568115856) (lf 8120868937) (lf 3195149)) (node (node (lf 1237015) (lf 17046683750) (lf 1237015) (lf 1237015)) (lf 34638710399003) (lf 1603340847750594628) (lf 3342663)) (node (lf 53330676293661) (lf 12953575599) (lf 132507057873125) (lf 3441021)) (node (lf 128104984289445) (lf 58829979639883) (lf 17181909176) (lf 12080021521))) (node (node (node (lf 368657) (lf 131954281152576) (lf 368657) (lf 368657)) (lf 11363464594523139899412) (lf 68725987057755) (lf 3195163)) (node (lf 50031738724379) (lf 35738222026797) (lf 13208364209366475784230) (lf 3318163)) (node (lf 6644129827) (lf 11806208975238779502624) (lf 8855504637150434525356) (lf 12080685108)) (node (lf 1053937981860438178) (lf 13758980293) (lf 140754468700348) (lf 16644186232))) (node (node (node (lf 1302663) (lf 15301640276) (lf 1302663) (lf 1302663)) (lf 35737953542169) (lf 16913244316) (lf 3522857)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 59930565173323) (lf 3539303)) (node (lf 99517413499043) (lf 5033730115) (lf 69826438291503) (lf 16644087928)) (node (lf 15906218149) (lf 7449731143) (lf 140203706269886) (lf 138548666662936))) (node (node (node (lf 3422724115) (lf 835680) (lf 3422724115) (lf 3422724115)) (lf 16711688377) (lf 6510338081) (lf 3522875)) (node (lf 6375596059) (lf 7084401006900703232156) (lf 62129722712141) (lf 3391859)) (node (lf 11745435815) (lf 56630151028807) (lf 1657386792661942320) (lf 1106004)) (node (lf 12819226795) (lf 62128917192777) (lf 3162371) (lf 102266661453876))))) (node (node (node (node (node (lf 1335429) (lf 12080382004) (lf 1335429) (lf 1335429)) (lf 26941189365801) (lf 132505178579145) (lf 3326211)) (node (node (lf 46730922074131) (lf 17046683744) (lf 46730922074131) (lf 46730922074131)) (lf 106115288703129) (lf 6913040483) (lf 3408193)) (node (lf 12819112095) (lf 1564735) (lf 68726792478797) (lf 3375481)) (node (lf 31338833174565) (lf 5436416071) (lf 9445818464107210014896) (lf 835591))) (node (node (node (lf 1237127) (lf 131953878499386) (lf 1237127) (lf 1237127)) (lf 3959840803) (lf 8120967193) (lf 3162383)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 129757943210180) (lf 3178833)) (node (lf 106113677893785) (lf 12819325103) (lf 130307900350669) (lf 3383707)) (node (lf 32438613270563) (lf 1679437) (lf 208915598770268) (lf 688145))) (node (node (node (lf 630829) (lf 13422510152) (lf 630829) (lf 630829)) (lf 103366241058964) (lf 68725718605901) (lf 3178785)) (node (lf 10404368998033204142098) (lf 68723570860085) (lf 136904835899561) (lf 3490145)) (node (lf 1351717) (lf 141300197744801) (lf 62129856929839) (lf 1089620)) (node (lf 7315267629) (lf 14832738501) (lf 210015244632126) (lf 102264782405656))) (node (node (node (lf 1695919) (lf 16912449620) (lf 1695919) (lf 1695919)) (lf 35737953443865) (lf 69825498701903) (lf 3522861)) (node (lf 10805813397) (lf 103916399665309) (lf 13355938164705535475754) (lf 3178861)) (node (lf 6641602578041397330052) (lf 55530236715075) (lf 140203907735727) (lf 10200743943)) (node (lf 4228259887) (lf 16040730831) (lf 141304358969537) (lf 109962437656616)))) (node (node (node (node (lf 172037) (lf 131953475846196) (lf 172037) (lf 172037)) (lf 62125695672361) (lf 1531274456545656852) (lf 3482023)) (node (node (lf 46732801155093) (lf 136354743648356) (lf 46732801155093) (lf 46732801155093)) (lf 136901614280857) (lf 7181492323) (lf 3547567)) (node (lf 12819095703) (lf 69823350956079) (lf 62129722662957) (lf 3473785)) (node (lf 10920724719606218145828) (lf 1044945627757707400) (lf 811059) (lf 16643981319))) (node (node (node (lf 40134926082057) (lf 109964048269376) (lf 40134926082057) (lf 40134926082057)) (lf 31339638579221) (lf 52232909840411) (lf 3293455)) (node (node (lf 828746454143238280) (lf 139654620758136) (lf 828746454143238280) (lf 828746454143238280)) (lf 104466222637226) (lf 1062977070777794724) (lf 3391829)) (node (lf 1335331) (lf 140200551866527) (lf 139104396091621) (lf 3506559)) (node (lf 10994520702001000833058) (lf 5436448837) (lf 1711436585126035516) (lf 786449))) (node (node (node (lf 1679533) (lf 128656283091016) (lf 1679533) (lf 1679533)) (lf 12752191654) (lf 53332555767837) (lf 3309861)) (node (lf 2214830107) (lf 35738221977629) (lf 132506789159081) (lf 3391845)) (node (lf 29140078370853) (lf 7121298999747529801888) (lf 69826572574799) (lf 1089632)) (node (lf 11879686315) (lf 5436465227) (lf 1720444884026638398) (lf 10201284632))) (node (node (node (lf 401425) (lf 835674) (lf 401425) (lf 401425)) (lf 11511308769138242289688) (lf 12913153249393756454942) (lf 3391797)) (node (lf 14832345237) (lf 106115557138605) (lf 130857723322538) (lf 3375473)) (node (lf 56627600613411) (lf 55531042086981) (lf 9372026984762365821102) (lf 12080021511)) (node (lf 7449468971) (lf 14966972615) (lf 141304224686273) (lf 125355600674856)))) (node (node (node (node (lf 1220741) (lf 105565599039546) (lf 1220741) (lf 1220741)) (lf 106114751783081) (lf 6510256201) (lf 3211529)) (node (node (lf 85772108734596) (lf 16107044966) (lf 85772108734596) (lf 85772108734596)) (lf 136901614182553) (lf 7181459491) (lf 3342661)) (node (lf 35736342749209) (lf 11732696719620923932718) (lf 68726792429613) (lf 3375485)) (node (lf 10920724719606218129416) (lf 58829040083011) (lf 141303956185273) (lf 10200743953))) (node (node (node (lf 7379382255801213173892) (lf 125357211287616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11363464596172608782372) (lf 1810525) (lf 3227927)) (node (lf 50029859676187) (lf 104466155389082) (lf 13208364209366475784230) (lf 3391835)) (node (lf 2886000675) (lf 1581121) (lf 139104396091565) (lf 11274616837)) (node (lf 129205167055019) (lf 7315497029) (lf 139104127525053) (lf 15704342545))) (node (node (node (lf 647185) (lf 139651399532616) (lf 647185) (lf 647185)) (lf 12752044182) (lf 68725718556701) (lf 3408169)) (node (lf 4093911069) (lf 68723570810925) (lf 1117020815994978472) (lf 3408231)) (node (lf 88253503491431971867082756) (lf 9445602264933327044768) (lf 69826438324303) (lf 16107044869)) (node (lf 11879686309) (lf 5302214727) (lf 140754603065566) (lf 128653061865496))) (node (node (node (lf 1450129) (lf 16912449626) (lf 1450129) (lf 1450129)) (lf 16711622837) (lf 6510338141) (lf 3178809)) (node (lf 4228128799) (lf 139101174472861) (lf 1941613) (lf 3482023)) (node (lf 10847144907794593103878) (lf 112163609419908) (lf 1657386792662171728) (lf 12886007872)) (node (lf 11879702695) (lf 1712209) (lf 1157564759124345024) (lf 136350717116456)))) (node (node (node (node (lf 188423) (lf 12483035194) (lf 188423) (lf 188423)) (lf 8855234388183685070992) (lf 5704851481) (lf 3244301)) (node (node (lf 1252017190694215686) (lf 131957099724906) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 33539064487963) (lf 1603340847750594596) (lf 3162443)) (node (lf 53330676293657) (lf 12953575583) (lf 139104396091627) (lf 3473789)) (node (lf 6789194545579406164104) (lf 58829979607107) (lf 16712007864) (lf 12080783412))) (node (node (node (lf 630801) (lf 136352327729216) (lf 630801) (lf 630801)) (lf 11363464596172608667668) (lf 53332555816989) (lf 3244315)) (node (lf 50029859659795) (lf 35738222026781) (lf 136905372803301) (lf 3342687)) (node (lf 11208532131) (lf 11806208975238511067168) (lf 9298240007367613317292) (lf 12482723845)) (node (lf 3288703019) (lf 14832738507) (lf 139104060407996) (lf 16912449553))) (node (node (node (lf 1433735) (lf 835668) (lf 1433735) (lf 1433735)) (lf 66524816023605) (lf 1826911) (lf 3162411)) (node (lf 10805813403) (lf 106115557187757) (lf 59930565173291) (lf 3359083)) (node (lf 125905692565667) (lf 6644342851) (lf 140203907735787) (lf 16912449541)) (node (lf 15906349229) (lf 7449862223) (lf 141304359002361) (lf 139648178307096))) (node (node (node (lf 3422740499) (lf 15704342624) (lf 3422740499) (lf 3422740499)) (lf 12416524441) (lf 53332689952801) (lf 3277117)) (node (lf 6375858207) (lf 9298023808194401697964) (lf 62129722712109) (lf 3424627)) (node (lf 11745419427) (lf 12027628456416746422278) (lf 1657386792527724592) (lf 737287)) (node (lf 16040452267) (lf 101553310987325458780586000) (lf 3187075) (lf 105565196386356))))) (node (node (node (node (node (lf 1335431) (lf 125356405981236) (lf 1335431) (lf 1335431)) (lf 35737416622121) (lf 1080978823360118928) (lf 3350935)) (node (node (lf 46731190509587) (lf 15301656676) (lf 46731190509587) (lf 46731190509587)) (lf 136902151184565) (lf 7181475939) (lf 3440961)) (node (lf 10671579287) (lf 35738356244527) (lf 68726792478765) (lf 3408249)) (node (lf 31339370061863) (lf 5436416069) (lf 8892402629997261095088) (lf 15704342535))) (node (node (node (lf 1368199) (lf 136351925076026) (lf 1368199) (lf 1368199)) (lf 3959840787) (lf 8120770585) (lf 3211535)) (node (node (lf 2214797333) (lf 138554572243056) (lf 2214797333) (lf 2214797333)) (lf 11584825526706189451290) (lf 129757943210148) (lf 3211601)) (node (lf 725166411895472272) (lf 12819325087) (lf 130307900350637) (lf 3408255)) (node (lf 58827831877675) (lf 5436448843) (lf 208915598770236) (lf 1187924))) (node (node (node (lf 9887797121271134814212) (lf 13422559304) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 846777897163456660) (lf 68725718605853) (lf 3211553)) (node (lf 10604478619) (lf 68723570860077) (lf 128108474212521) (lf 3514795)) (node (lf 29139809902627) (lf 141300197728441) (lf 69826572574823) (lf 737285)) (node (lf 4094009381) (lf 15906480325) (lf 210015244501054) (lf 105563317338136))) (node (node (node (lf 927837191354318982) (lf 17046683732) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524816023593) (lf 69825498701855) (lf 3211569)) (node (lf 12684894365) (lf 139100906021045) (lf 13355929156955920744490) (lf 3309933)) (node (lf 8412490009117514285188) (lf 55531042021443) (lf 140203773485263) (lf 10201653272)) (node (lf 7449485359) (lf 13893198023) (lf 141304358904001) (lf 11274977320)))) (node (node (node (node (lf 303109) (lf 136351522422836) (lf 303109) (lf 303109)) (lf 62126769446957) (lf 1826967) (lf 3547567)) (node (node (lf 46732801187861) (lf 138553766936676) (lf 46732801187861) (lf 46732801187861)) (lf 106115288604825) (lf 6913024067) (lf 3178821)) (node (lf 14966579351) (lf 69823350956063) (lf 68727060930637) (lf 3539321)) (node (lf 10920688686960707141640) (lf 1044949476249747592) (lf 24831082546) (lf 16644104312))) (node (node (node (lf 79791760533807327459983364) (lf 12885590080) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538661834789) (lf 1558297154291458122) (lf 3326223)) (node (node (lf 828750302635278472) (lf 139654889193596) (lf 828750302635278472) (lf 828750302635278472)) (lf 104466222637210) (lf 56631493189671) (lf 3424597)) (node (lf 2617548835) (lf 17114325167) (lf 132507057823949) (lf 3539327)) (node (lf 10994736874783114616866) (lf 6241787981) (lf 1711436585126035516) (lf 1187936))) (node (node (node (lf 918828892453732484) (lf 131954818023496) (lf 918828892453732484) (lf 918828892453732484)) (lf 12752191638) (lf 68725987057741) (lf 3227943)) (node (lf 1946378261) (lf 68723839311925) (lf 136904835670185) (lf 3424613)) (node (lf 55528357437477) (lf 9445602264933595545776) (lf 69826572574767) (lf 15301640197)) (node (lf 11611234469) (lf 5436465223) (lf 141304358887647) (lf 10201333784))) (node (node (node (lf 663569) (lf 15704342618) (lf 663569) (lf 663569)) (lf 12953526453) (lf 17114587343) (lf 3424565)) (node (lf 14832607389) (lf 106115557138589) (lf 1071986469458493610) (lf 3408241)) (node (lf 56628003282983) (lf 97926090784102505085681668) (lf 1144046262788145326) (lf 12080701492)) (node (lf 4228243495) (lf 16040714439) (lf 141303956250817) (lf 11275124776)))) (node (node (node (node (lf 1351813) (lf 109963645616186) (lf 1351813) (lf 1351813)) (lf 132504104607919) (lf 8120967253) (lf 3227913)) (node (node (lf 98966248267908) (lf 16643981414) (lf 98966248267908) (lf 98966248267908)) (lf 9150449853405299277976) (lf 106993846205060452603936802) (lf 3162439)) (node (lf 53328528793625) (lf 12953575611) (lf 110016382146554406048989228) (lf 3391869)) (node (lf 128105521160359) (lf 58829979623499) (lf 17181909224) (lf 10201735192))) (node (node (node (lf 7379454313395251101828) (lf 12885737536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11363464596172608782356) (lf 53332555817045) (lf 3424537)) (node (lf 32437539397651) (lf 1548349) (lf 1612345298024710182) (lf 3440987)) (node (lf 3422871587) (lf 11806208975238779568176) (lf 139104127590605) (lf 11275378728)) (node (lf 129205167022243) (lf 7315628109) (lf 140754468831452) (lf 16107044881))) (node (node (node (lf 385055) (lf 737364) (lf 385055) (lf 385055)) (lf 1515577) (lf 16913244364) (lf 3424553)) (node (lf 6241394717) (lf 68723570810909) (lf 1117024664621220008) (lf 3424615)) (node (lf 99517145063587) (lf 9445602263833815416992) (lf 69826438324271) (lf 16107217008)) (node (lf 15906250925) (lf 7449731147) (lf 140754603065534) (lf 131951596797976))) (node (node (node (lf 1712273) (lf 17046683738) (lf 1712273) (lf 1712273)) (lf 12953526441) (lf 53332690051153) (lf 3359035)) (node (lf 6375612447) (lf 139100905971885) (lf 62129722712165) (lf 3539313)) (node (lf 96218610196643) (lf 1630279) (lf 1657386792662171696) (lf 13422362631)) (node (lf 12819243183) (lf 62128917192783) (lf 1157564758855909568) (lf 138549740404776)))) (node (node (node (node (lf 319495) (lf 125356808634426) (lf 319495) (lf 319495)) (lf 3959857203) (lf 8120868889) (lf 3260685)) (node (node (lf 10671562903) (lf 136355146301546) (lf 10671562903) (lf 10671562903)) (lf 34638576115739) (lf 1603336999258325028) (lf 3195211)) (node (lf 87045020344130017658339344) (lf 17114341567) (lf 132507057873101) (lf 3506557)) (node (lf 8560118009301034123428) (lf 12175256455500821782594) (lf 140754200363192) (lf 12482723857))) (node (node (node (lf 368645) (lf 138551351017536) (lf 368645) (lf 368645)) (lf 103366442524836) (lf 51133398294605) (lf 3277083)) (node (lf 50031738740763) (lf 68723839311931) (lf 132506789388489) (lf 3408225)) (node (lf 11476967587) (lf 11806208974138999439392) (lf 1957999) (lf 12885426181)) (node (lf 3020251173) (lf 15906480331) (lf 2089087) (lf 17046683665))) (node (node (node (lf 1695879) (lf 15704342612) (lf 1695879) (lf 1695879)) (lf 31339638497305) (lf 53332690034767) (lf 3195179)) (node (lf 10537361557) (lf 106115557187741) (lf 61030076801099) (lf 3391851)) (node (lf 125906229436579) (lf 5033746499) (lf 132507192090831) (lf 17046683653)) (node (lf 1433647) (lf 14027448523) (lf 141304359002353) (lf 98967321215016))) (node (node (node (lf 3422773267) (lf 16107044960) (lf 3422773267) (lf 3422773267)) (lf 16711622825) (lf 6510321697) (lf 3326271)) (node (lf 86441664369572614550798358) (lf 9298023808194401697948) (lf 68726792478821) (lf 3473779)) (node (lf 783718705347707014) (lf 13893181639) (lf 141303419363561) (lf 786439)) (node (lf 12819226791) (lf 101553901283135817486237712) (lf 3195139) (lf 109963242962996))))))
set_option maxRecDepth 524288 in
private def p2463485 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c44304a5b890a216a2ffc5ff0005296621d89f28d271c0c34946918e261a4252bc2e10b71295627b885e94a705041564a51806202ba527c43b0b4929364bf85a694971184524c5510b85291e0db82ac948313e442f438b86c60ddc1c5410182020374093438b87ea0e2a51ec27712ae28f45208862948b132c2cc4a43898a16624f5c50914711b4e4f586d28b3f133c2cf4a4184ee02843e588590846210c51fc4cf0b3928f613b8957014228ee3e5842510b128e62bb8a378b4e1c5c3774a3586e612924b9c2b5055a038446745318a6225ca34bc7110d2d28ce4f684b29463151c42e49418096012429d46d98b1a1b642e246d792821b5a517c7eb10fe221440e821106160cda516c34706860932515c04b009a0bea514c281014228ac05783891452166a515c0e5025204141274a298826093c12885d312d5289e1fd854109f215d2512c243047e03ac04a48e991d200642544a23882a2172510c7190df6163a50fc159094d25460138950943b0ca412a4a1b8aca0cac2eb4a19902e105440e4a178652175a50ac331142711c42ec4a11890a121c449495392a60642312c7110c4925ee258897b0935283e10f8234941b17742ea4a0b8bc6165a504c2110af91abe38586ae8d9f1c2c36746378e1618da36cc6d90e55281e2f2859a940b17bc4a346118a1218444af45fd890a14242fe4a03860a1712344c9f90d11280624285471203163c2e189010df927fe4af89d30b8d27f64f0865893f70d0c11f49f98dea1bca4fbc30b0b89271627b89c48c5318a402c46d98dea1b6425849c18a5a27024fac5e113251b1636386c493e713e42d248e391c613924f8c2c50b51231612e85928c231b4c30887150b49191600188c50c891c262c985090e1127be4f085a893db23d438a47238e4627ae39286ec93d325fc2d449e78b4a27964bf85c293c71c242c949e1926e1c6a4efc07300e227760508281015d276e2a0848d096127662ee894c93af13d42dc49d582a223ba305c6d70c161ca42e149d38e52274638586d6939f028405749cd8422064a4e5c2110aed27262a185c2938f235c24e49c5890e12724e1c30b123d27062ef85b88d17177c2db460f8c1e1a2a4dfc551096126f638d860b0d9e12724ddc1830aed22ce45986ce937309d411f49b787f615d24dac3fb0af926ce2a884b2936314fc25949af86d2126a4d6c4870a020db424d49ab89fe169a4d4c48709ee126a2ffc7130bfd23364668058934f13a427283ab073d22d612e821f057208d230cc619008d1c2645a87088bfb0dac24d45fb8bfa17ea4d2c4ff0b49268e16785a89343023411b499f86d61a7624d88b50d9d06ae0d381ab086210bc05d80c1073a0e5c46345c98616172217fc7110d390bf617f804905f92676242889685e70bd4179499b84ee09324ccc3c506e9265e2308872932b1c5437cc6110df2163a4c9c31f0bb126463868592931f04f411f498d82f20942336c37f08251826304866c9317076402746098c1226263838592930f0a342cd498584ae166a4c1c97f0b49260612b859c92ff244c38a497d898625da4bdc8f50d9525e60b084c1094d25260b084c10a36129a317c3d112910b6e16d823e8c0f0164303862e92ef1d444b3874e92eb09d42ce49738a5e013a4b8c2f10b75196e307865a92df15642e146578e16195a4b6c9130d9525ae08881ff066525a64b185a892cf0044007890e8a6b05ac0c845338a6614d24b2c31f1239258e459866e92c322cc357495f8a8e257624284b092b7121425b4959890a151c2594957862e093a4aac329055d254e366865492a307fc033494f897a165a4a6c2750b35252e4a2868492930f4c2e14947850e166a4a2c7190cd9250e49c85c28d9b1c6436645358a6a013a48ac5930a8e24524a0c9010b8924fe2648596927b154425d493b8c161c2231cc7110c7124e639186110e0a164a49bc60b0e12164a48bc4cf122d24d62e383dd0b8918ee389863a9267142447749318cd6184439185c6925f0bc41378350925b0b9c157492b8e4618443768576925309d41274659857e16a2306c60d0cb1249e2c7866b0e4a1be2492c539009d248e14885988e2f1c6438b48dd832223743914921850e166248fc4610b8d2476137824e8ce7183c33942f385e6013a48dc27104a124662f5859a8d5b1c6435649178516167248ac5c50e0a244e3928722922310ec2d4490f890a127a327c7030c9d24362f5890b84f61662484c2a10cef184433b4907801e003411c490584f6166a481c5230b712406385872891ff0a1c2f7859891fb12342c748fb84ea094247cc2f10b7123de10f82c5046923d639286d291e70f1402748f186d6127a477c4850939236e1de88da91db07840d648eb8952129c1e38531009d23a625484a7078e0dd2473c48709ee1392472c48709fe138a471c7150dbb1c9436e48e1890e13a246fc6d311bb1c9432948db877e16da46cc5630bbe175246bc6cd0e321c1a46ac7cf011a2012469c6f50db11b4630686d091a30bac46048cf89da13cc0ee83bf009d23363138601808e180430d48cb8a8221ea464c541096517ee2fd8002918f000c02385fb0e221862462c7110bf5230e2ee85d6918314ac294804e917f142445ec2cf0b4d22ee1b588469173000c02c85ff0e26189a45bc62700b122d62d288b38c161c6a458c27d015d) (ReplayFast.packedGroup 6 0x136c2ff85fb0c3222dc160814d040a072a28cc3610f02121c24585ff0006191c351811f09060e9c1e683a0840f1cac4fc821f040e1184233846510ae1df43d487490f561bf44358597097a130c4eb886d10e22114437854707f615d42bd8523038a084410485b91062189417986e5074a14624ebc7270dc621b237ec7290cde1bac37e4207840e215c4eb886b0b2e130c20a884493af1e0437ec831083223f43e6420793ae1bf41038aaf087310644cc42078e5e183c39386410c621ca4337821f06160ae412c82a3141e0ce41508337120e02ec0608147029a01ac1088207035e198c3308621087210bc30f836107fe1e0c3c38789097a2a2a37ec6fd14fd1916322811e94ff087c2cd8ab11202106453f8836956309ec41746fd8e5e183c39489d10cde0c2c15c82590df60cdc507821103061d042cb859b0dfa12f444a49d78f0226140a887290cde283c15b89d7090a1ca4337821f0472166c42e808d14fe121441b49d78e521b3c4eb849c955f24144174aa58fce2a9420b87f4955b02840554aa58fd21f9c55287e30b360a4c555c4190f812a96230830b0572171c397860f0df62a92554c905107d2a9e3b78592954b25cc3e04a7582a2121c13085930e0e1c1436689451226127453a8a0e95471ecc3c288cc95271b1c5494a9f90fa164c3838a9f10f52a862498a20953f087c3714a9d82de05b445c4a9b84220cda54cc0a1049d2a5e160814d04692a5610886c695270a043ee4a91842215ea17fc61f085e10c4480848f074e0f3405d83a105fe1862547c523151b13ac2db85b911b62a22545c5230b6e16e425283c5151303bc22c4a878c1e1cba542c4bd094d2a0e43e890110f52a061088259066d29fe14987d294fb0a4c2d04901891a15444804a7b8e4e170a53cc9b3110129de444848d110d29d62e385c30aaa140428182c314cf0c4c18888cc948b154444b49b384c2164a4ccc59b04f60a043e3497b8b86154443d49738502166a49ec0c1118d24c61b880030d29248e10f8a2091fb0a4c2cd48ed8c5a1b740d584e485eb16dc2dd82f51181232e24287ee8f1f121443d478b8e0e21ec2428a208ef712243bd4781861624c4375477b891622e23bac65f07411dbe3b7826704ba1f7a3b7c7e304c21ff2375c2b90dd51dae440843b10e50fb61f183ed071d1d9e0db89728ec70fe41fb88cc8eb7221421d88768eaf06dc53784ec8e8312344d9473b90fa10ec43747378a82138a398c731113a13fc445447387e211cc030856e884f1cdc21084270f9d1cde42384250f9101c6465887c804701c4011473189f21424444472590f210943e847198e221c942848879087621aa35cc6b90e321692392c7110e33169c16288050e2710ec401471193e2169428488068e170b1428486ff12c6169a381c025004e094a35dc13f0d751c0614087c28dff054447b46fd85021f42379c243048207640b346b98d721692375c21f04b2054411a46c989d6074c27946c7823a099419f46bb839e059235cc81d0876206a35ac14f11dd1ace24186f30af900263ab80088d3f1d14359468d8e821a7a340c74d0d1919fe3ad86808cf71cec33f46798e6619ea334c7370cf1019e39886688047004c0114033802600ca01ac0130069002e034801b0015001e003806680131e2c00446b38ef6002234fc77500111a363c080088d031e3c004467f8ede002233dc767001119e63b580088cd31d8c004405d80ba002202dc05b001100a60148008804f009c004405f80be0022012c0250011011e340804680071a0400146658d0219fa328c6810ca1016635d80588c0b1bac30244078dd6101a24bc703092d0ffe38183fe8c971c0c32546358e0618d230bc7030c2d197e389869e8cbb1c4c32f46438e22197230fc70b0c3d190638c86b48c631c6433c462d8e4a1aca0e5c68d0395020634680808c571a3433d40ff8d8e03fa06dc6c701b5188e36386b88b1f1c042c7461f8dfa163a30ec6ff0b1d125e3648496845319a411441cb8cca072a07fc64301fd036e32080da810318c404040598c5a0162302c62b00b1011e31180468c07187402344078c3e011a001c60500050ffe301800287fb12144bd437d891a24f2109c4c51245047e035811e824301ac0904091801a02420aac06d042502760078154803b007404e4173803e05ca0bac01f02e90dd6010837c86e300441b8436f80220dba017c06f07f9002e005802e85b701bc1ff421d8986167210dc5eb14ad00de14382da803300644cc4023804600da03bc077080d025e00a8096812b005404a4099802a026203ac075043904ae03a821a80e701cc0954033804600ca01ac023006906f60de88ec824f01cc093416980320dd200bc01702d104a6039812882ff009c0bf4167802e059a0b2c01702c9040603981008df7047412d83388607013418146f58bde2912371c7190df623f22c2c58507ca162a1c1c3830ae91b7e37a86e2816300c4058466f8e1619ba313c7190dbd186e534855500b2189c389861b14ce141c282804694e7217c2a8885c94e30dcc2564a6f8a3e14840274a6d918216e2312c62500b129ae0e981ba94d3114416b85a894cf169c2d282d705aa113c023408b81160b5c11b4621808e1aec3104a659086108442c4a638876215a379c6f30dea1b0a51bca370ae929864e4897f13e5297e262859c94bb)) (q (ReplayFast.packedGroup 6 0x2fc14e8047080e187c351864906c2136c1d083cd0906106408f421790062014230844b0f361db439c85c70b860c14189831106161ff433a8807053e085c566429f8e361c543168431085e030414f83d70ef6187a10bc27b0f361db439c82990d7216a438c81c9092e0adc164880d06a20d3c3008217024622dc1e586088ceb242c25e8aca8c131e74003867a892f144c2878807092e2032136c20504da1fe44338ab3110909b610286090dca1fac3cc87690fd210ec52289f106260c4418587150c5a244c3f384610b86106421783d7082e189433a826c8dcb1824102826104be1dac4cc8a450dca21ca3b5c60904be09843b58999958222023b5c60904ae0964130825f040a166c1d3461b8896298a1d3c3110626087c439876b0f1a1ee423089f10e361c5438f861f0c5a244c362842f0862170c1eb84df06c202ec30386050d4619241d0811f074e120a304c2050c121fac3f48a4506161f8c30d878b8fd61b9e20b87e68c1308144cc860908562164434821f058a11044f88ac30e3510ae434888113c20b1410f89f10b261c1c382863112260a8c21585c68c130c2c419890509bb2204304888113c20b145078147043e08dc37e88810f1621a418883130f5a1d2c3bf82990d7227c41db84470c02188445b86630dce11a44c484dd15a22a8428b854d1285137631884dc9333081410f82c5133229143a3877d0f52215c22589f10e2a19dc48982a10b8a171c49a81ed08ce0702522c43b08c227c44bf85c6932f112c4f887151226105c4cb85c693330c2c321899910ae20bc21d846113e21c6c38a866f12261bfc2e1885b121612f452e476187421a8c02387610005241e140821c8c87190c42b8863087627844f8464386220c4c10f82c5089627c420b871b0e2a21cc3ac878d0f7219bc316891308c2283c11b85c3085e187c0a3808907ae0d8445c463381f22ad226ec079054e28840f584dc8c57001c33f408b94d2258c045461b920a1fd224bc4bd1215124e522889e8123053411d4001858a19bc50781470dfe087c11b86fd120e0c4418989f114d2169c2278ab5080e180c30c86330c86189404880010c3e1374153862b0e5e170c4b7861b092d0e561888313043e0b1423285c10c5222dc1ff860112720e54282849309c52b5e13d821c89bb13740d74ad58ee623f43b24ad3814202b2568ca0f0dfa2b3e0a388c6956b087c37e8237080e01e431f80c495672acc130825904be2ad44564ab3889627c438d866f043e0b1420b8237115a02345594ac38cde2b0a484c55b10f5138610f871b0e2a19bc30f867705460a8409d84e1035e01040a680c5011208ea0e0c21f058a1814312863f159e27c42d3845308aa186437e81c1121219aa567c21f0e361c5433786770546087c1618237011203124ccc44b13e21c6c337830b043e0b144cc4acd88321f0a565c80d1593151c4044ac7882e2012562c48b091217fa561c237011a2b064b987ce957f154443e46bd85720c2c10f866b0cee244c15182a10b8a171c07d81ed07ba11b630386bd08d92af643f854310f92aee20c87da957305040dc4ab78c2e05b40058190956b210447e87dc8df70ae437d4ab392e61f72558c06900da0652557c8970a8e22924efc9df0f2d11ee23d8338955320ec552c547106d2a7e20c87c6952f130c2cb4999846e02344cc42098aee15d410487628df7023437d894b046d0b0e10f82c314ff023c11b4a7589ca0eac27449398c7619740d782a700f2031249bc50b07f215d23d5c11f09051e2e0a88609141d12860a884a0892b151c44c4205840a20044028495082e203a24ac80510021064380859a840b081444187eb14ea220413086090fd61e2c43c8261110a087c3d58495046e0adc4818a9e892b21a4235846910b21fac3c5887904c21eb43a5877f043e022449b87290b261c1c510849510fa2a3c29f85c510f60c442478491117112562358469154212542ff8a7f116d1eae3f5878b10f20984442821f0f5621643f58885011a1f3c49c85c715070c141858439106524e6130893894ff0c442ab85c48f17098410f878b0b2529d6102885914fe21e44b98a750f9d29fe3f5821f14fe19ac3c786f894ff05444c2821f04721bac046883311fa1f3a53ac41d0b2e130c4234a73897a275e43d854710fd1eae11b82b712062a0a102c20510ce1eac20b88ac8f57219c4b9820788321f72102caa5040a081c2308745882e215a224c44d0892180237ec21f152d081e20b8aa504c2215c43285930e0e1c144a286411226171c2e186fd040e216a37ec53f151e29ca103c30b105e1de43d287430e8a1e9c1308151141e29d414d885f05ea10d42184205840a219443a88ab08c2081c2e3830b1551081e23084370eba1e4410f87290e4e1cb4397861f0c821b143078419085e10c405d80c1017e146444785970b36266425e825706160ae419b8211114d0816102820708c2215c37e88728e9310643e6435d86ba0dc237ec4190dcb25cc3e642078b8e0c2c182820710c620f420c87d90873028413c824e840f171c18584390b8e0c2c55742058e5a1b1439386410e52087c14c820710c61d643c687b910e610dc230861f083210c421780bb018202fc1c98519111a072c44f8a8f0a4616e42db84f101de07440fe845903720f1409f84aa83970d8439386410e5e06ac24a83970736) (q (ReplayFast.packedGroup 6 0x150c33a4001800608140e580010fce112c4f887151226007452287e8803b0c2c3f185ef0fe6125424b40018396000c1028001148a0b140ba846708ca007422589f10e2a244c2e2877d0f52087c38a8677054207b402c86050cc618fc27041758b8e1c9c38b861b13e104ee25384ab098605a208fc96313e1000616285a3043e0c2c00085f5105e112c4f8871b0cde02443e380cd8502105441680c589921672048c25f134100062f7800108c209ec30d88570f521df42308871043e0b144f8871b0cde1c5433b871d0dbe27e42e08091019a0314288820d08f215e2062c21f13e21c5433b82c50626023c23283cd0c76118404480c5054e1c6c33786b10e3a1b7c1ca813b0c3d033611d818902a211e420a857b0a31024610f82c50d62118447b82370dfa0b0c0a380890729022e4b18236808710643d24001858a022c13d80010e2a1c7c48986c50b8617cc021843b0d6a1c5448985c3043e1c6c33786b10e3e1b14316867706160c4418985910122105421e829f0c3e10bc224863306c2137c0228775079902462e1866f06160c44189886113921534066404380021c5448985c30d6a000438f86c50be61c5448985c30cee1c6c337865706160c4418982c5043e010c0208045029a024408f8a5d011210541ae83cd0c0e18a431a863b0d52185c3278483018a002c16d82a70a8e08340d28175031d0d762a685591129047e2258a5c8087000438f86c50be61c5448985c3043e0b1438d866f0d620dec372811f0086023c11d8151082a0d7431983cc86bb1abc348861f06ba103208fc5c3043e0b1433786b106160c4418984150892054411d80890c3e2b1432383cd023e0f4c24144498c66112428c437b88a20dea2f9c7a5089617ca319c54d0a33222c10e884e86f7113c2258a670a9a2182000c31106260b144f88a690b4e113c225843b0e861e943bc88610a2214240698a6710b615342e187290e56274400089f9043a15ec421818710ba0dec25c408b858a087c12f808b0e361c543378913046e170c0468a5c8117087c12f808b06220b144f885a7089e112c21d87430f4a1de443084f90a22299c310854d0cc6170c39487270cde18c447b86330a311ae610685110aed1ac6006800f04751a8e2878574885301b42bd40cd8c0a0f34358865d0852033431a45f380de01ac24140d380de1d8a066c041043e034c066823b0a330a9c0a381ae8853120c1fd842885831d4455141cb800608140e587f70fce0b0424ac4610fd10b062f587e305720c2c3b487350f32087c2e387290e4e18c432082a103461fa421b861f085e06ac1c987f109e2148c46587ec8397000c10281cb10ca0b0441f85f5092a136e2308874892b096418584db0fb61e0444784bd074f0a042ce42c18eba1e4410f887508c210dc24a87290e4e1cb420c861f0c821b143ed843d085e10c420a8293018202fc42985190581072e10f85eb0bd217cc0e5830b0572096410883370d0e1a14341866f0c62244c11b8a0f0dfa0a8c2e385c5126a033c0a380fb08c2153c2a1877d0f5224e445b41cb843e20bc418873f0f421dcc2308437074e1ca4393872d0c3e19043628419087a10bc21884150726030405f882d0396146441c88350a46130c3ce84f08be7087c43088710f121d543db883b0be6118421b830b05721c9c3c086310c82222c15081ab085e068c44e83930a4613c2324c69906e9112645b86050892192438c464587f615ea24ac5ef114e118424a85c28c870c2c15c8a808be721c44e1883a88570c2c2e343a788c22a942e141138226273a17fc90f111d0b0610e888e8123087c16080908007081400185a30be60cd417f87f5110210ac12f8873074e291226ec51b094910ae44087f50c86265c43142ff80060bfc3f5826109ba10aa17fc2ff04c21b9a17fc6e70006105c321801d948a215a001c01d0e5224ec0018a790fd5000e00e82050c8a1fd4455876b04b2097c41e85ed0d72229443187b90f1a1d643fa872b13f21c9c320821f112e151c439843714422404217843105fe124424780c1008a0834001857b0d460fdc1d0490b89561eae35d84f08f3b1aec253476b840a007432288630f721e343ac88ab0fea1cb436287270c821ca4337821f0dfa0b0c35c8873086e1064510842f08620e4c06080bf0396146444f888d0a4613c427586bb094e15fc2fb833505fe225a322c729127626cc37342ff8e5a1b1439386410e52288421e843105fe124424780c1017e1914241443d887a1daa3bdc89f090e22323b5c0bb08611c663b187aa8c6b047c10bc6050c9102060be824c803b081410b8883110200742e385c306161c6200ec859083e2164434846908d61fac3e782610f5a1d2c3bf821f0b261c1c3878a211506171443d855b0922123c45b86290bfe18d40608089003a020238cc8330bda275a37dc54710f5085e10286b9042d1b964308a310b851ae62308857082e21ca24bc4970b8509b629185bc842f171c18585c304da170c2e3830b082e085a35ac7890a8e1e1233dc3b70c0119d632e81ae8c13148c25544db843e1bea24bc5470fdd09b6432882f0bda297210bc8ab107a17b45574205840a09b4409821710010f361898311116d0f2e28a86b4842f1e6c39c88050532112c4018461082e203c10b87290e4e1cb438b86410d8a1ae42d48659086210bc0e483ab0592) (ReplayFast.packedGroup 6 0x16662ef85d881ef17ac2cc40f581ea03dc2e349258bb615fc2ec490984f202844ab48f383fe05fa465c27b1231232610882cf14711e762d387818e2e1a123bac4170e991dae2a0857683c707bc0f183368ec70b9c1224739888216a2322c2110c891c8e2ae85f88e33112c4d14713836a0ad2388c3d909611bfe0fc84ec8dfb0b3c19b46fb829a2b3a373c2cd14fd1b962f784c90b411b4e2aa86248943144c25083b38766169216ac0790185069616a81a48d7b11842e38431060a02cc15746b5800a1a7a229c4530b4919f633f8285084a19e2203c35b073d0b66203867d05b11ac646989908d530b8415640d5867a035419b46a58a9a11942e1469182a219d64e385928913122424585fa8ce70a542cd46678422063200ac5471471004e00a801315a51936047864786da0d9c463463f8bba166a31ac5270a4a013a319c4c907210bde17b82f9009d18c62dc85b705ee0be4479462f8b7216dc25380ef1315185638d85a68c230abc0e882b483d307a409a81ac8b9305842534477859e09640a883ae8813272c1fec6cd0ddd0ebe367866f093a0e1e2c68234870b172439189ca86df0ca4156436982c2149c292823f048603ac02741c78f5e001c34041c185aa055628a85a681b3122c1108a20805f1424242854702aa170c0e084b107fa184436a89d100220ecc36687170de223bc2d382bb0aea03640e380470c5e11dc3548387005d07062a381550b861214284836907b2070437886ef0d9e1c5c24d85a506b219241d9869108120dba1c1c2750499079601086308383151c0aa85c307b20da401085c503ca03f42428509057615d431286070d4a1a6c0e0849b0da21c742d283af08ee00ba0e0c3d906b20dd20aac547090a142439487270e561b3c4e8871713f223bc24d896712b207042d285a7057615dc0e3812f0766078c06c86010c42199c3268155117a02721b4c547090a14241b485c30e521cac36789f90706126a1b4c5470c2a151c2848369070a15d21b4c0210a8e121428486f10dde1bb43678717122623bc24d89670b4a169c2e281c706d203640f286318c02170230ac2bb0de21b3c2fe87a483cb151c28481ef03ca256436985768be7179447e45c187b203f445b4579891a232228cc00700491386234896e89bf11a42e14497826206fc0d742c385861c7224ac48f0c3d11262848574885311142238a6687a71c54316842e879b09e4556439583ba0bea1bdc15113890d86352802e86bb26a44b689c8858727e42ba42bd8036007c3c1815103210aee037842885430c442a785c4853f14dc492423786d626a210bcab102a21ec2104c4870df108162a185c4831f184c005418586da142c250416d84c2096441e40b785722a6a02cc20500b2204c40280b702da063c0c285ef0ffa0c2c40285c70e4e1c5c389865883db11fc19c418f80b2204c4028185040a02dc2d185f500b220340b68813100a1f7c0c784151001072e16381a58a22169a0c7c7ff031e171c3948ac90e5627e44e886cf04f620240d281c192b214244dd88ee831f1e6c3b68739062609ec56485c30e4e1cac38b89f90d72063c22882090a12069610e8806831f087438841138226201205bc05910262014102881102da17ac2f4880d016e06162308802816f1f7c3fe8211061620142e3872b13f2063c0d287fd04ae201418582110b8e1cbc307872b13f21c9c318872913a21b3c3cd876d0e721ffc10e8809100e151c07989ff090a24dc4ac89cb0af60614286890f06b202dc08c833b057a18642fd82270c3d02de1fb816f0ec62a7415e80b7044e0a8a0c7c30b0b8e1cac4fc87df0422063c0d2c3fb159215ea0c7c30b0b8e1cbc30787df04220cf408c833705760af40c4872b13f21ca432b879b0eda1ce4564857b07f21d8c30086150016064c0b788088313099408e833c82db0164402880f0227105c40040f3892205b42594059840a00043fc8059058a000c456811304b221042f788a901e6224428485a70e361b3c4ea889a8243215443384151109044e3fc80f31122044c37f40f381e6044e33987210eb627c2079c7f9000622b416280f31109000e001888480b3000410288af00b2044c44240f3843e03cc43341138ff217ac42085e91152084412c82b9024222440a886eb0ce225143068685032a1b1c19f8a930056044c3ee41218ff217ac42085e91152084415c8867024225143428a93043a05d620a88548243219c3fc85eb10820ae410f80f381221f7420a890710a90166000801d910a22b4001c41710cd000610f8205000600043bf874b0f5a1fac00e8883058a01642f788330616096442c80f30b8e24d42e28909031205d438d87150e4219bc33b860f05860a8c19c80fb042e04820bac7ad04b20b143bf89f10b4e110427a86bd0dd623dc43c8145150903ce12c82c5043e1ca4393872f0cde1c5c318860f058627c415183390882114c0798ab480b300041028003003a220c43f805902ea1bec2e24189858a087c12f80910cd619cc33b8721054627c407d8441038105d642c87270e2e27c40a3c44110d101661028003000200742fa887f11061fac13d885900b2097c3858879043a1074423405995061f3a00ec7eb0f5a1dfc10f82990bd617a4419887f06160ae412c8a2f0d0e1a14341866f0c62244c37e8a0f05460a842e389350b8a051c07d81ed116e)))) (q (q (ReplayFast.packedGroup 6 0x19ee049824085db105c43c41c585de0bb402740f582d62b7206bc2cf0d0e1c6c39486fd067222f44d181c501ea035c33d46c989e61b244d74927850209fc01948d1899e09fc2ce42a98992282a152c2a9054a089411382c9058e231a305c159095110a62a8860b0e810626108818885431bac242892683971c1c382871712260a8449a81cb0a9a137a0e5c313039610a431288d0926b1c1448982a10e0e1c5c0e585c7126a11ac31288b714c623420d9c1b3000d0b7e0bc84d685bb0b7c16e804e85d30bac174804e961b0e5c46649c5877e14f2471c487135613fc47147a7862e09320e4c1c9138907763d381dc91d71e9c47548d78f4e235a002c7a700090bde3d382f6853f1e9c14f46358f4e18d23b3c7a70ecd0da63d383688c5f1e9c31742f58f4e0bd23abc7a70ead1cce3d38732800f1e9c0034a298f4e28a2298c7a70a611a063d3868085e71e9c17946698f4e19a2019c7a7006500d63d38034809f1e9c027453b8f4e14ea299c7a70a650a0e3d382829617072416c468d85660ab4084868c9377121c4dd4b0984fa2a62315c7a70c550f1e3d381610b9212a41e381dc85c71e9c17149d381260a14120495392a6243a2e5c5cb13a62a0a0dcc4f109d607f40dc48c18f4e23042db4b078f4e14b451a862e8deb0a4437a4b0587ce0e8a16ac96d101103ee219842f01f60b524d6c5630ba92696067876088fb046406943f7834613921cfc9f712fe273a0f0c91313ed06fe51087270b99036e4f289a4810f112c4d2871d0dbe239c47287150c5a27e438d86cf0e3e13fc243869d135a12742ba857706ce04c40df83f703c2034c45b865d0cbe17fc0de839f0182021c21e82c908fa036a581c97f08552c064ca85a495ff207c0a887e095fb2094284881e8a331e9c28c4afb95ee217257cc48509352bde43d894b88321f4a3bac80d0eea20220a3c61b028e21620bdc17b0499043e0878aee816f1bac4a580b695eb0cbc5784af388de159c2ea4af18ad2175a577c2010f5f1e9c3d74aed8c36169255cc22b15d9116e0c08ab8800308ac000445788ae012c22d4aed8302016255cc5bf00b100062df80008d230984348491b890e246a4dfc48d137d170601085c0935f07e455c4067827e019a4a8c38d07c20e423ddc7a712a11ebe003802682cb059425547a78f5e26bc3d387ba95d70b842dd4ae984de0c7c1264ae7851a0872572c15f0cf92b8e2f2894695c317742cb402d805a09940ca4adf8652093256ec0a104e6094247fc4bd11fd2b6e25e8a0a95b30a342ce4ad3898a2b22568c46512dd2b3e144824295930a542ce4ac38bca165a4ccc48513312ad609f816695670b9c2de4aaf81422592556c1b709d9185616784770c292a960bc824c86330c642eb448b827a19f2097c48b025e12720f7c55b0b8a07bc5414155858e0552551c5ef127d2a864f485c493bf132c2ce47a78f4e277a54ec1c503920cfa54dc46715270c3c2e34a83890a12ca3d3c4190f4d2a0609e816694ff099c2c94a798a1a1862537c51d0b6d29b606b833894c7111c2228600948b0b4c518c4550b5128be1b1840c8c63082c3184a25813624a2507c08d047927fe0af824493c30c342ad85c4939f0afc2d343dd87a20f742ba49c784220cfa4b8c5ed12e127160e28336832f09540cb824e937713fc24e49af8f4e105c3d7469d8a121a724d4c4410b49268622589f2933f0fec1b5857507fa126a4ccc44b133d265e17382ac923713dc27140138026094247bc1b709e10776121823f01d60772475c23f05c70b8c172804e91af090c11f84a7095203ac1e381dd83ba013a468c5a50b52143c1648618919f188c39648c18a660be42dd43878d9e19bc1c3849e8dd306a4274458b8a2626ba23dc5ed0432162a0f3c1e708ea16a20f3c7210c1e11ea07ac5c5126a03d40f388b68a2f011c37485168f2f164c46b89a88cf31e5c00386788eeb15044054631841e2332002c0050c610bde00282f68a33001428c429f800a0a7a31ac0050c691d9e0028a6c86d300141b4462f800a18ba17ac00505e91d5e00287568e6700143b3405d800a017202dc00500b5009600280248e070014381405f800a017a013c005004d00a600280288a6300142984681800a29ba33ec00514490bce00282f28cd30014475404f800a013a29dc005119d14ce00288c085070014468424787760e8a004c005004e0094004825080cf073c0dc400980121a042f5867c8013001429982f100ba19a4004828300ea075c2dc4009800a19a429982f100ba019c4b885b90012075c1e48075009e14ec0768161048d19a617885bb000a0bc413780670cd229b429985b9053e0f2429d81db047d19a6178867f0cd20d5a33fc2f101d216ea299c5330cd30a1c33f82850cd219e2346c0e3018d19a621286808a67019c2f682f10b720014299824101da16ea004c0050eea19fc03388c105f21ccc34688f70b261c3c307851d00121ccc3468681000a009c012891b04aa0944334830504e608440c4867891ef095c1348241012619e23bac005004e009447d474d8482091414581668e670014013802504de094235ac14b044208e2009c8f3049d001600280130cfe1dd435a40138d6a1d3420c87330502004a08fc11f11ed0b2e16581530479264623585c69317028c12a46ff82fe080437f496d8aa2171249cc30f1199) (ReplayFast.packedGroup 6 0x306630881ba982f0b3c54a4c15865a1762609c5770d120cfa204c40913a9082e10585769823133c5644c0f8b8e170c182853f0e65303614080c496d32da443345c9898a1722578c28b14bd167e145859e8b43132c2d0432186422bc2605c2930dc9302619085e30aca175a1a5c5410695301e2a0885e980b146c59743c3878601da5f6c50d02a623ba158c0a3056103a6074821a960f12fc58349d385de274a2dac57117d9068613781a081d316d4074467f868a19fa203c3a9080d300e10f844b132a27c2600c06b00da0cfa5ffc523094d2ff62a488b697f714b42db4b838a4612945c184a694e316c453882f6933f2a7c419434b89ee267a0d0c161138e0d2c0d04bf982c2271a46bc15f11ad168614a85a097070eec5c1806709e12fde13a821c97eb0a5410e470b90b62004430870b0fcd05de441887910f605dc4424b6996d2216a5f9c0df01292fc640f87e10ff62054577882294831054425435394820d4a040c32f01012fbe4538547115d2fb65ba854111450b0e16185a486a71f9c1a9882e972b20ac5ca882497d704f40134be990be154443346dd8dba1bb25f3c20b0a9627aa5f2c8250fc2272c40a4be3853e16f425581d905f52d860b08b608e6f123439b4be1814614625efc53b03a20c025adcb5b0b4a16a457e8509057e20ea5eec55d0a362cbc276806709552f6e19785d697b30a0c2dd4a3b9476107c20b87ce97af109453dc41f10b1248e4918a7a978b2f144174bd58a6616f25e9c83704ba20225e8c87f082e218210ac81d082e20620bbc02f10fd050e0bb821481cf06dc0a140e581ca039c1204b6990c200bc43241fb83f60aba552c21f0df124e65b488628e0709dc55287028d4f207410f880485b71a9c16d40d78e36035c1868938979f09bc1264bcd82d6093216dc8b705b604642414bcb92121fea5e4c81d084a1f125e3c06b00da0cf25e2c41710652f0e3d284170f592f060b7855b150529b6387860f0e0e1c5c1698a6d0b510ece38b86cd0a260ecc57c4ab58042007c25b4a3185ae28c2522c1cf156924e6522893881eb03d42144bbf82a226ea5dec0a1052d20b6417841b10592eee3f889cb10710d4e15f835286d305841b484aa8947128c29281dc97730f741ec86f113a226fa55cc7ef10122ae4410493585ba24d22c4cb750b89100e2018588966b0c9c59a4983930617125dbc8a113b6229a142c2850cf52ed60ba888497670abc15981fb03752ec641e82cf101d2e464568827172220f25d7c85907f6210a5d6c85916da210a5d5c7e710be216c4178aef10012ea64e587f68adb0fc42b64abb90ca2aec4414ba5882a21fa532cba514c92dee5bd85c2974f20040a887e6974b105c20d884687c70f8c1f88588974717944824ba18bc6286a5cfcb750b8524ae4e48543125527965ba89e496f32de43fb4b9d836e0ad25cdc83509fe20e25ccc541139507be0f788cc972f15041a94b37966e001a5cac02f103d2e4e122823f051a02525a6cb4d16bd2c0e5818658972319644bf89f6970f151c4fb4b5d96ba2e1c3fd4a87950e27da5c7c42b1552170a5bec87b103a2df44194b8d90ba105c43d4b7b8b8e2dec2a88b8897172094000880c971320841858836969b01645a649c784e208fa153c7eb10fe271c41942a38f961f9c54a882e835f0a9c15181eb035d2e1e16788148e0709dc3814b85964a2282325c87d0af221ea04ec64b01392ce659c87ec970713ac0fe84f0970322043ec841910c52dfe40f830b10692df62a889f696f7208c185883896f305444084b7790be105c43e4b7596ea151c2a1889296eb22542a8889c96e70a1c1204b7189f215044644b6f904e27c44074b6d88461f2a5b5c885040e219a5b4c41511012d9e210888296cb217c433896d10b92d8e07680ef04892d86138824296bf2064433800110012d7616282bf0ff92d6e40f865910692d662fa894c96af17ac47e4b5585c60912014c0250052104a5a1c88d115a22ac5a1889688b7209c456845b0fe90eee1dd816896a720842a3882496a301644154b4f8bde24123cbc823103e209c3cb8824969b105c40e4b4b8bda16225a4c819168f20745a2c4190f892d0e01788a49683219420b8882967f0bb442d4b3d809601341804b3b906a0b3c4034b39842220d2599c7311666223a59bc1b102852cd619280069667228427b88a69663107c3e24b2f840607ec2764b2d86620cbc0034b2b96520164415881f104200bc4124b2980b220a2593c5ef0b3502be05680af01ca0262592c48d09652c8e214885c9643071458fc26f047d29de145823e9423284453b4b1d915e228421488989637121c3484b1990f200bc43d4289847e09141448094962f105c43f4b15917a1694417844b10652c4e0868107056906460a8825903211ac63588a828cf7013c0e2867a96230184031856a88fb11f419e493d817624f2587c47108de1eba577c37b09ee1022129c0a104f2094a10ac2150339262e198898a94c70b3c19c4935862e0aba088c3f10222080c00346fd863a1eec137831b0a320942325c64b0c050fde1fb82ac8da70afc27c8353842228e2158c519065e2bbc2ed41678cfa0254024816683eb1c5c52741d583aa01d20ebc3290bb504060fa807481d30f242f581d706a60d3c0748293009e074c08082b083af0f240eb804f01c60aba2abc5570da5)) (q (ReplayFast.packedGroup 6 0x1ad411e8223059a191a4b3c603156e191a014c25902a21214366894513aa127c16583b506ce00a249fc16b05020284128492b85022a6456e896b03310f4e1e985a491e313b41f584f08e2713b427983bf07451a8649f8c228c8b0b3c507450b864a1c4a24dc2930b390de6322884086d7018c0328332851f10dc43b4233890a0d9c1b6801113a225642a3895f0c3e2ad42e181370e4e1cac320862713f210c421782bb00fe0f541ff86610d420e8427b892b11ce06ac0de413397da1434147409d8302121430f86cf12ce274455a836b11e2126c286850b013a2b3c119841510090276099843708861eb4442809d0c06257c111837907fd2b3e36786af093e10340a28083159d305e20a884f10a62124017884a980f1ca42e28bbb860a2a62119c6cf0d5e187c478823308192ece607805a928325042dc4b938ad218ba4f3c46113cd0d566298898820304041aa4b9181ca049a016c3810302008c0168287128e0d161a2828717030f2433e402d8cae20cc1088833070206040118c1904ea1f3c01681450cf92d8e2ad83110b892bee2478a2094772e44455453d94762e020edc1db0a7929de230885894ab211c23088549427224443c846110d525864b0840c924317ac490490b8a8622923c0c81514fe1f823b1c8ab13d222b23a6c9a30f02305a36ec273153118be238846f000d07c62e181f10b8d0fee1fd843b058516d61e2862e81e30cc400340c9980e2182039c0c900e603c20e9c2871231025613a824080bb01742f487bb05ce074c55985b504ea090404a8bf312821a3615981b700b516d634681d31566148c1738a7709ea01742f485dd0bd61eec5f982b3055e068c1828afb0e9a210445488a30ff216d461686dd17311d365ba85c50e4e1cac31389f9185a2eec617468d8ec60f260af805a83a70b9c3468b9300bf04fc02d405d85ce16e42dd83c90a721a340e9804f172603b409f874c80b7017c02e805b000d1eee173828d05122b721f6c3ed00ed14e617385b90b76240c14f853901c62d8c0af8bb2864317941908af30647001c1918a128d3f1424527419995b2306456e80a1033202c4209467994aa216a315c52312150a8621983ab0b49071e10f82a0800f001c34f862b038e10643dd86788c5718ac00381c7082e1a7a345c52d0d15319614089730ba6093a630cc610b35318e1bb841298c3167426585f498bf25046274c19851a277454c81051831154e1cd855309c5317608d80d1067d136e26d88ae8eb71d6c4574c5b8832219262ccc2310b1315e435887509fe21ba62ac83f088220ba629c8af17de170a585c5a50b520eac0688b0a98a317a42cb4c4b8bde23f253cc50b14f1294605080ae868b27741a28a9882c7058c02748ef98221f721d7c1510a120eba1c4ca2711350a3e4778577025e070c0c1809c85132fac11f4143828e21d4441843710c902c61c480228053251451080d9047a088c2fd82cd0c310026050828f006229440918009028602c40144143801202843364009801200c40a183ed098e1334267846f1686312c475414380620a3c0508a510246009c058c1570286001a013c02715b9002605882890011313e1e4845881630a3c04981250161313645288970af2227a625c41702ed0a260ab82f1051106e631a84ab02c6057c0dc83bd009d31262da889a86a70d4c4304c4781d62f7a622c163094d176619485d888a7143c22945658aca2f6a385c70b10310d4e1a9886497272d8c5c947238bb61c8c2ec447d81aa11f20e7c1cf0375310e10784fd0aed083627e820d0aed3106428836b111922ee42c88bb10f130fe43e8879100a0dec3f54baf975e21821cac5bb072a16da0bec32f02fa095210bc79b042e1e6261ec509101930ee44588790fa21fb459c86c7106930e6447895d113127b64f6895a8c17131c3054109962204242ed4a51851e294261bc15f095530d63138c2c82bb0574253439592820e522bac6dd0ae930ce44f888d09fe22aa58dc8a5111622744068b1b0fe502de41f87f7111e20a405b8810983f09643e04a0987f6225450487ee8de71b3c499416782ce1bca60cc0e502512da642c82a310c127a64f485c295d7306415a4abd983e223a4dec8a913961fe2181c04b060516be2f58aea8a332af4442432d966628442d789bd16d10cae196832b0a3105ee13f817a986330a43ed4c2f912a2274616c48d09c930ae44c888f114e20fc40884090fed293652685c697d32fa425283bf009d30a63e987d7005e1f425f4c4a903b612925b4cb3316d2222a4f2c9e50b4923365f4885c8ea71d4c3c387b51199297e3a787830f622332148c29114bd1eee05082810f762a62613c4cb1591309642f887d08321f520fdc1fb0565308e61183c1083a1f3a611c3c1108d308627f880a87830f0442184190f910f0620a8b6c80ef0e3c1c683c100ed290e13f8a42983f2284408883f114e2bbc3fb434b8696219a2d8cbab10c10fde27a85b107ed05ee192817a983b22543f784f713950d2e508889b1122221445488550696228a5d4c27f14bd2636050898c8f771eec128408b811616a22e5c3050b9529de0b08a76972f1e043634b69910e20d43f6888f172e222251ac83f1752229a4efc28b13bd23ae5b4885c8a5f14bc51a47af8092058c33442e385c623ac12081630126013a28cc7af0a32287260dc2cd0c01) (q (ReplayFast.packedGroup 6 0x206c1a6882b06621ca40c28907103d0d362ee89728663118403a4185903202941c08821104a121424c873d0f3e1dc436786570cde2fb460887e115fe09640c28133093e259c04782ca865b20944148b830fc223444108829104a22fc38d86cf102e17f440c42fd8a82208c29f881b066a207c2ee881d10521a7c38d8b830d9e1fec4998275028a26e4623824283df0ecc0f742898a9e0c342e241338446022411c4045808a04ca101c5a306590426085810882d3096c32240e9891a154a064c0e90b5d02ae42e881901920d4a04cc05b069a0944127817d02f22fac18f8329165a2c3c04c867d0512235c3368023183205a416f88d9167902661a6824f05fa0cc418f8203013204a4055853c85fb0d34127825100b605f45878b2d17d6012c17e823f040619b40b4c8e902d20b7c255858113590bf61a6825100b605f4587824f165a0ca418f8beb01d6090c17e88d9040619b416f88e8869b016c0508ae50a7a080e10e8a50833f0dac1998203036506760ac819d033e131c01a42dd882611c423781b2824b00c445840dd89b60d52039cba900e502364018001103501d62e18b8f16a501ce1e1852300e60d4429386350a4a146c27a808d11322fbc5948075146a1bb448985c5060a1ad402d407584f60c5c49a82dd01ba01d41a6408d87860d4428d84f5011a200c565880113521c5448985c308c22012046c3c30a3613d409289070986128c57b83ad0fe61f5c438808d04be11044d4871b0d5e19bc10e840d04f60d8c41d84a9028a19121d6c635019613d42a38907006616ac45e82cf11921c6c38a8a39146e1e6439a87690fd21f0435789130882023420684e10b8a0eb418786308b57151c2618907043a09ec3e38831011a11044d482c30e360fd43578a2f0721128e09283c30a3613d4430885d0fce151c4648ad7105d04961e1851b09ea0494430885d10ae210c2a383fb10b1049628d80230a4601cc092863488af00ac3eb4125824a02943154125824a0d261a487c8824b25cc2fa812513b90f0e03982a78242029e4838b6a812f18bc60a800680e72e8c1a886350a4a148c28d8a5100b6241c261807306521ad2039c0970066050c22b84f505fa01cc031898b07860e8c36483910a7e0d8c15385ab16ba128c38d87210d5e183c5b4840d014e1f0c3eb87c111921f1a2d5c883107e04743ed42a79512050c15388a710221fdc41f882904220ae460942a795122d74251871d0e4227e43078b69054e10643eb87c113961f1a289c71b0cae2732251cb5d0b550d4613a84a30b3907561ab81d506a111de5f7889883ef11845cf41d583ee0752057c0a10502008c60c80ae805721840158ba5109d0f2e21d89e6805700ac14985f3079620344b98c1101422b7454c80130686263a1e5c90711a208ac0158293123202844ab8b2a8057304401541c78c9a08f2015cbe3101a00ac483888b0502071c3f9883b112a21fc438815104b20b3c3db87890eaa10ec4d182350e361c5411082230d9e19bc23b83870c5a0f2c11e8513118e11845d688a8918f10c421780cf06b6231a5f1c1c70056168c4b4c2810dba0ca42b041c792d222a40e3880d014231940cc41c78fe62094483888b1076071c44a496980562094000880d051a16fc2d185608057229c015880d0f77261c3dd88dd8bba24aa015c8a712e621fc2ee88a918221fcc41d8259045621c423080a10502241c1278251015e222c182816b0056054446e85c6846b25a411a4bad86522a6255fc87b157e2212588c3290bb2175c1f88b110ad607f41b782b505d6031a528c62b00b60a04528898d004529461408a509707096445f82cf075e1c6a5a5c2cf10012c3661887dc802b1444168801495131f7c3e38c1f0f851f7e3ef825f04b61f8a3efc7fd04ca1f7a4d6c46f1359267e4cf882e925f13e41fd41b380b606cc38945698ace15a400347ab90f221f427b887e872b0e5462f892e851f0a3c433462b8782316209dcba90bd2148c3d5813b0bba17ac02d862b0776182435d88f109da0e8c2b7804b077a018410180c7173a2f8a315c05b0a4618ac47b8169003228ac13647ab8f5606e42ca8b808f572ea429184a517fe2e0c1dd805d0f5529de5a288188adb2c3c2b6470187362c322f4c5e912e61c0462884c91759027e003809f063a093a497c5b914562a22380c5e90d4217a44b94349882a1f3a166ca7710ad048e1a48123059a2d2a2dac5b50b6d0c662f2831885ab13dc4e586ef0c4e239c0d186f1127629fc37b860f0d9e2bbc24c880f0ff60b5418284d9042206041568c3f056e1b1c3e1870115310b5627b89cb15de1bb448982d48a5f12fc2974103849e24bc0818b9098cf1fc427f87ec942b095c3b787df04c61f043ef8a1515312b3e0fc817e80eb01d40f982ac942b0c7c18b87f900021f824a0c53f0a7516ee2dd8c4f0b711d9e17c894085eb17ac17882f5159e1d9a294caf315ea2854003413b8a5204ea467c8cf08612a262db8a890b71314e09585869183024c1398240837314e429188c11206001407781b8842717ac1094c2f82c608fa542c51b1509308e1a8835703ee01d2567c0ed16e504ee29189030b6e03bc02781d9027514a629485b7156f236c1e2862a941f09d41218a290cf925ae12383eb09d91ad652380e1173915862ce859b099217d2166c55f0ac2001a165c2cb0472) (ReplayFast.packedGroup 6 0x22a445181270e361b3c0c588130516075442a88d10ff20dec44884c3014d075609388a903aa1fe438e89f9023a0a541bc8884852b232c14541d59752049c38d86cf114622a40ea88908517228c45488af024e1c744fc888505160e2442a428b85161fe44428867083223ba145c18b1026228c45481270e361b3c1bd889115ae08de2fa8a968317049c38a871d13f21c6c36788a31152047411b87f90316224427b8295115e0a2c4dd8145006e027444288af090e13dc3df875f0f26219c3ad808710ee118c476429580ba027408e88a30316224411b81d30529062e11b87f9024e1c744fc88a3115204745fb885510ce0d2c442818b12420de21a5c8a9115e13e445489b711090a2e45489cb108108de578828b024e1c6c36788a31152224451f885503ab08dc43340a7814e219a093c1d510cd04162f5828705e20d3c1ab81050cfe049a0eac8a303aa0d2c053cbb511a2029c448890d114622a427b889b0ff2047442084091026017414a809c814f029c5da434b910a22a44d088ae83ab228c0c58891115213dc442811d15da22bc0ea818b099e0d2a0eac891115213dc44d81d51026017413a809d052a17ac5ab8102852b09d43fc8885051e21dc24388a909ee1efc3af87931082272c37886ed0d9e23b424e845d028a066433e41d58ff2224444289d50d9a1bbc20c87dd16ae26f4420418b910a130c0ba411d96ea16bc624811d0b0a062c570411d8b5e2dd4624818b03aa2b0c08e41d583160e9c0c581d512ea1dd20eac5af0a821f540ea857300e216ac211884d0e9a23443f841d596ea16bc624818b15850476449811d0aa6075414a86448aa7062c56c877483ab1fbc2d7889309f216ac038857313462e0c38e81d513f2241c5048552823b16ac2d7854100e215cc3e9811d0c9a1fba08ec5af0a821f4c08e85af051628fc31a8552823b062c56487d316ea16bc624886d023a01c2326c64504ea1d343ba4645831616722b9c0710e7610ec2a0886c823b1dd42d7843b0ae615044f9871f0e421b14307883704b604722b9c80b1072268c12d871f0e421b14307811d8a7e0b3c08e8a63067e0c142b985db08ba120a2d7c45710fe1064430418b96ea062a2d5c83b1072150441b45538b5e213a0c5c553031614fc50685dd063b2f6c31741d5910e22242a0888a8207040c0ea831d1721062e0c585ab0b5e01c45118541082a217a31ac42300e116be4258541109916ae0c58457109e108c43f418b8b562dd4454887f0b0a21c421d84cf0fe6130c44e845711162ccc5d1883b0b4a185408e82650e361c8440686cf0c6e183c13a89bb028a090c11f8083056e1b1c19c818b060a289405445ab89862ccc2c28a1116ea133c2d588a31112224c3f8886f00e21a7c38d87210d9e183c24e89d5028a202c5d18275048626e415b84cf0fe220e410886c70b3e1f522d5c4c30b0a2dd426785411136221c3f7886d00e21a7c38d86cf177e26ec3ba814510da130c443869f0e42183c26787ef04ea26e412182b715c620dc10886c70fa6167e4b48a288b0b226445385411141154e62488a88223028454c8013036e2cd4336811107d213ca2a7c367093d141e2a1891a83ab0bc40ea823e89bf0d44312855709bd0596026853702c9108620c84568807037c1aa43e38a962ff21d6c5a30e62100c2a784a318660f8c60683ac87c7154c20c83e28807168c2018c3308420f8a27fc5e3174226b404b4403870229441c084ff0e62277c01183e31832100a27fc5a3094630cc5a78730864717bc19144a984ee263402d44a387c6105c2a944718a0e29244b681e5137d0c8e60489ad0645100e21183ac87c7167c43c43418a0e13fc52f41c5838a0d0420143c388e212a425183c304ae2ccc27a86dd15ba23cc09e89fb15ba1b74479813d0a4a02841f18341047d0f8e2c283e30cda13522cfc4ff10f912a625183c318962cca238c4a909462ccc633847104c230cc2f789848aa7217c27f885a8a9f213427f88488953128c12b8b330fee12a44088261164e30ca254c3c3094612a4292431b86360c7400345258dfa1b72254c52509520f0c2a78add0cda05ac22e8b1c8a9f02841e1452587862abc25144a990a62ccc1e184a318962d9c61944a38786095c59984a90fee20fc13382591866128c40844a98786095c5998c670a4a12a441a452598ce0f0c12b8b3309fe20e4254c26704b230cc23884a3818a008c60c43c38786319c1d6826517360f0c1d68c6704d630cc5a78b3288e3308440343c396661fdc3ed825f04ca09ac408883f140a30ca1d6c7d509fe1f421aac107018d0d4e4b785590e210d462358a9286630b3c39c409d90322d1c1a8890701390bf613f8c60813b2d2417e882106620a0404e8829172a0cb60628185984e02ba04ec8150bd20274057881d125606143fd42fd9746206c40c8353105211041a88821103e20541aa832d0b36178c4128afd16b61c744fc89170fc20bf45f24355903a0d4c1a88819103e0d54196c8150ff60aa41964355851a2d121a9c351104217a42ee882506a60d542cd83ad0b3e0e521d6c8230a8209d45f84355903a2d5c53b435386a20d4c19087fb103a17a440a818514ed0d4e40c881d0bba261c5a2435194322062198c293123220a45938b94813b2ea4410882b103620742f483310e52209440f8c11102e027440c4185866a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4253403d8e66016a01dc2f1163d00e63d68039062a1ee201cc17500861ef401c87bf0bba1ea43d685e90f6e01b4035806f007614fc08e8a0d08ba1e9421b86b309ea2a3201dc0430f7a00e43df85dd0bd21edc0c082bb0de2195c54b89730f2a25345d187df042d00e602187bd0bd206042df8039040e1ec201cc05100a600ec02a8039007a0b0402187bd0bd21edc2a382bb0dda244c37889d10cae1b3c0c0849912b205ac034879b042e00044ea82590f3e13d410d87a080d3280c1c14043814e01a43db805100a600ec02a8039007a0b0402187bf005e1ec410e8174808705d43d687a90876029c04d879b00d21edc02880530076015401c803d00de08745718a5f0f42142402182c2814f026c13a879a80871ea43d6809b0f3601a43db853f00861afc361871713f21a7c3d88175014e195c034821d0986095c19280a880871eb43d4843b00da01ac037848308ba176c1828175008615f437786f70e2e183c34f833d0f62095c10e40438a121ec457380430f2905d60ba87a2814f026c3cd80690f6e0144029803b00aa00e401e82c100da01ac03786870d821bc42bd853f023a151c3df87a906421eb43d0843b090611742ed8305031206643ca409b813608ac528409b80d21edc04d87b10986029c0a280a90dee183c10e825704f61e841678c0081531edc036806f0afa13d425340a780d21edc04d87b1098608ac0c0806d00de02a432b86f10afa15ec27a80a7023902a64c08ab081370144029803b00aa00e401e82c100da01bc0a8850912660ff42be406980d22d3c3d0406980da01ac153879b00d209943ca87a50f52026c39c87210c1e0cec18286dc813709943ca825703020adc4dc828b027a2b72034c2a70f3606040348c01178e0adc15f83050f3e26e41c1813d02fe01940fc800680d30a9c34386570c6e1e6c036806900d62ac40c9814502d609d447d82430136020c0548add0f290a9e0c0822b04b20b3c60086870cae085c15387b5059e096460086870cae2a14192c14515610a9e167825918021a1c32b805100a6015401c803d064a13d41a084bd054e2ac2192c2cf04b21e746004315882e1e920bac7ad082a1e9201bc885006e219c468817485ff1e343ac88b885eb157427642a7828a129a14ac717028e27c2147c44713dd03ee07d840c85172b744798a988033148c54586090b6e131c00c4249890e1884301866307fe0d6c48d84e70a8a06b211bcbd90b6d08d6282847080f701ec10385f5130e23ac0bb819f88322c320a7cbc10ab60c3436b40f98916067c1c1407b840e00dc11a88eb02ee050c0e3823709b201ec2108335045603e43d8886b110e1fb43c1874f0a8e27a42e182b70e521c9c3958b730d5e274438b864113f2020c0798453086210bc35c840d16160d6c49e40f9805e142443687510f661e142d283d30e2a18b421885090b4a1c54489871b0d5e170c2e381f10a9a03e445b865f029e0ea41b383a0829f1a742068079158901ee3ae87f7111e229c43a889908ee037424287290e4e1cac36786af13a2187c119864113f20bfc61c80f3081a10c42178937029e0d7c1ea807b134908de01b8207046a071c0a1817711d62ccc4f2888f114e228443a889901ba0d741198728838f05dc50981c708c2136c017886c846b0bc42f582f50ece16ea103cad700ed071e438846110fd01de03b8236829325fc4d44117898601cc053c4a7094a1aec1b9812680ef00dc5fb80a7022e241c54b821d098604845ba80330292081c430885f0fce21740e389d100ed081e261812116ea087454b81491556130c0908b75043a2a5c0198149040e2744612842115ee01de24684b106ee0fb4209838f00ee09241fa840105d20ab435d84a709ea15d41fb42078e52252c2e1846110e221bc0e3c7290de21a1c5688a4b14920aec106877d10621d1c40187cd08ce08445cc8289152a22dc2bd83b118350526019838110fe1eb43bf887d10d21fac419885911aa21ec10881490de21ca45cc857b09c20a2426f83b106c1052624686af13a212c41bb83ed08260e3c1c6807704920fd420083630af60ba420686ef086a189c1fb85bc82432ffc29186bb094a25ac27841178bd62a5a053cbf700fb016404e4037854e1fe444880371026219c090807d115e17a40538885040e0a044428867040e04445a8407d910a0a3c43b8867113605443df875f0f2601f442080ff1152302c5b540ff81fe1a7a03ec15104b20b3c4d18615046a1c6c28a8223044219bc0e38386806f09d401b81210ac217a402e80a71256016c24588fb0706028c0cf4037806e048444881d3154622a444d88af0a1212143ad8b00806f1fe444281211122074c55180370fba22a44578509066a226c1c0811700fa1b5438b828a822f04840e988af154622a44a3889b112222140b58a2d10ee26e434f814501ff1bcc38d407d912212143fc84b715060f6c2a588af090a22143df875f0f2621dc3ad869f0d3a1c6c38f83590d9e0dd449986990d3605242ff86650c0e089c03f807d062a045c23180fe806f2a8c45481d3115e142444d848507021d7c3c9893f052a219c1478aed11ea1be434e871b096e2a0c1b386cf07b624cc1ba814502921a6401b85ff044e027214ac5090e2a0a2e527887683ab122c0b3418b858a022a093c4ed09e20fac1d14007855a0c9c1928006814f) (ReplayFast.packedGroup 6 0x220c20a8864856319740cc41a181c20d5204ac2b7057e025404e832912aa100c49441038112023c1ab4051820621d4191886f00a221c40d0886b05621fa417c8831005e047457789d910050c8e017810310ea177429442f9805e040c43a85dd1209040e081802f064221a442b84190f9a21a40288871034221ac2848aed0e361b3c15887e910622e0c401886d126605144dc886900a221c40d0886b0a122bb438d86cf05621fa44188b8310060a342d1886d1266051438e89f9139614fc0818243012601b402d42d5972e169a081c05110e20684435850910d20ac43f4811d020620c44e586ef0e2e2bb2081c10310062b8c017410380a221bc43881a110d6142443482b10fd20dec368871d15d9014615887e9034221ac2f488750206200c16a883100a20ac43f4810310060b5441881a110d617a443a802f0bc621a42ae85d705f20ca404e42f984b2054430d811e85ab0c8c0174103805e178c4a6402f805e21a207bc0e10a15023615b82e5128228e2028cc570c2900be42b805110ea1d2401b82b1034221ac14089730b3a21b40178871099217bc0574051806e023402e805116ae24aa028c05d013a09d42c8805105aa20c408180f685ab1f3415887e9061606243418913170e21b2046c2f9108a1d2446588310b22014401b82b10fd20684435828110da151c02c808d05aa044443742f985620e0420c87cd16ae02ba158c8690562234442241a187b620c4148834b07b620c443485ef0bca081c17c4035850e08742628ac9006a06821edc869066a0f8c1ed87cc87c7241c5d480ae80ef2ea42f4807687b7106442b434b90d22a5c4b9884508461f3217cc8450563105442b40c9862e0322076c0ed05f209020d4c1930c9e05ca0cdc1a9034e0d2a082c2b10705040e2f48275007617ac082819b02050f4e07885d10ba60fca197c0650ac6314a0b1c163164103c619780f0879b046417043b1891a151c5dc85c30e521c9c4e8862709620f5439b4389823a0e221d3c3ad0b490e26485889e870f22ac4d5888c86f30944127816b0b95082e2a5820a804b09cc012801286c310f41a5435d842e064a1acca5b10b90d5e0d580a685ff05d4053403980720bfa124c0390a2d006e01c801b049108d601c8234869f006c01c83e2869700e400d870083df00e400d81ee808b00e40224341807229e219dc03900361bea014c01b007200a2165c03900360b2a193c01b0072191a192c01b08f90c5600d893085c3006c01c863085b300e416c40d7803600e406b42db803600e416d42c18072006c23642a58072006c15242bd803600e449e42bb80361222153c01b0072155a0e5c0390036072a043c0390036021a145c0390b81079601c81e484fb006c562423b8072006c53340d38036034a10dc01b0bfd085e00d83fe8357006c2fd4199803600e445b4193803600e431441758072006c3124127803600e4302412380721882023c039008d02a601c8600814f00e430c4073803600e40d5406b8fde1fb401787f280d323dc1de812680c713cc1f487128043128c4f1401f8946293a00dc78500d601a400f80210036123424287870f0601cc05384b90a7e018c3c98547129e1e22031c5d70baa2cbc317401b80d601a400f801b156a1b5436d86cd0cb6029c3c180a902461da403182bd0322097c3b98a7d0ec9048e035827f00d601a42cd40a980d61db4034894c814f1b6c32d806b00d2007c00d85970b3612f426282570f121da44e6827b0ee5026e4c985650c5d024613e898c80df05844e384c102c20bbc334406b8f1a1dfc20b877880d31dfc3bc8069082e1e32034c01f003601ac3c1806f0f26024404d8789005e25643c886db0bd6196c3b9877f03221da413f8779147e01a204dc09100de01ac3c185e90bde1dcc00f801b0042256c36d865b03220bf43b4409180de1e4c0358783003e00843b680a70f1217bc3b9877f013615443c3895b0f26234c39580910ee2270c3be409180b60244607409b890a007c010809b0975029e037879300d61e0c00f802f0a8e25643c888d30bd60174395877313ee1dc2037c06b0f06007c01085dd0bc61df43c8877f0f1227b434f406d8a7606dc5ef406b803e006c5d4876900d61db403687930bba178c2f2877d0f221dfc3c487730876096428989a280db01ac5d4801f004201bc03685ef0f121dfc2a384b90137234c39585c3012311843be406d8eda1da400f80210ee609640368789097a02441be878700e6137454286bb09da13c42af824681231dfc3b687730f221b5438b89a308961de2036c01f003600842a3806c80df01ac3b68ba90ed2007c00d80210bd217ac3c487730a8e0964036c4b911be2732035c77f00d61d942118bf70eed01ae3bf8ae70eee10543bc4069882a1dda002c161000a12b2031c0630f121e0c00f801b0ed2064415e89d504be1dcc284876516ae1e42031c783003e006c265876903220af412f87730bde2b5202ac063000d014e28e85e90bda23e4407805500a616e202ac5e910a217a449c405385e617b428e85e9080a2c1c44680530fea133423d405382a2014c2f482e1104e087c37c866b05e610142f482e1104e087c15b88630a3a024411d87d90106048c1e640538bd22672028c8710bd221ca01ccbc30f7200e43cc827f0f5a1e9402884150f4501465e187b9007228fc3cc404380b6)) (q (ReplayFast.packedGroup 6 0x79e08c830f0671076e2f485dd1621075604e882683a300dc45641c7873a0e5c1ab41c384a2122c009418183020a5c5e6874080a30144439874510d106d613982f7118230ba058c2bf03ce171c0588b0283431b7407880a108de19b204bc5df012d067e1118216832b0fe4351409b8bce026a0c2c05b036e23c20c1c36f03ae06d431740c781c2031a003c00702d3068415a414783fa080428582ad03420952098c1a1055904162ef85650c5e166446c80f0819b124410b40c3888a030a040c9a312c60b3c08f823d086210bc4f480cf07ae020204bc9ad1436025a061c6b70e360a8205ec6dd100102c6397860f03d902b642e801b069a2262049c0930cd102461cb843f085d02362f688f88103268c38a862d0b8e0c3c16782430c7610c4036808b0446030a038c35109c205d200ac20f002900f6008800d0819006e046801b007a178c350403d811a2e8c00d80cd00a200f422585a300e223440488275129a19f40a280ad012a080c082808100b502b641d883501fe20da048c051007a024441d8835106e1ff43f1815101fd02465448051007a112c048871b0e42183c2108acd059e106461d83af0f81024652785a9134630f459d407180e2006e04685f3003602bc043c09100b5006e04689730bc600ac140859d0be602840668c110036044451480ad01620b742e78412803702342f18051007a112c08e8a11074e0eb438d871d0e2a0b0c36789d113f21b7c31683f507f225f42bb8b39093a1a740e1814713961fbc3f88c2d010e04c4231843100e602f405a801a828f178c08e88370fc620e44ea818311ca1ff425a839312520ddc1e940cd811a03342f983e2819b023401e80cd00e2130c5618a9e80e301c401e40cd819a00f40a384190c562ea43e184570fa61f0408b8b710fa9051e04682750131033656d808d811a2d3c2d1803d019a09d420a841905fa158405787c8819b00f404680cd082a10643ff8c0d0f85033601e844b006e033402884611606051c04e40cd807a0234066899e828f118422585a313460b3c38d871513d21abc489862d0b8e07c41a8842f08621af418283d701660c0c0ba81990c221a3c31d865f009e01b4065840d018610541ad83a904460dc410483a081bb0a4402c408d807a00dc2d1808d04ea01ec51f8af1182d01ee13a85a300f6008c4ba894d09a60d142fa408d811a168c06e8973032a17d206ec03d0b4618ac103819e811b00f42d1827f147e00dc0388ad3182d01c620c834880db01e406780c2807b01b406e816900e2081c5fa85a3007a290a038c0dd11a201c440280dd00da130c0b4887f0fd621ec08b887d16e22b0c419403d807a17d2038c0dd17ee01b60b4887f01ba168c43c8509038e133c3f5887b02ee051c0c2827503a220cc04a82110b4a27ac38d853f00e21b3c4998145137202dc172808d00da2b3c56f41d184ea1794574897303a9061643c887b028e05a42d1818502ed071e0b488790b4621ec0bb814712ea06160b4887f0a12037440281c70e3622fc2d68833058a06120e3c8050d9e275446887ea830b043c04e416981ba132450585a315460bf43f5859d04ea201414088d50f9e249c419859700a2051c198871b0d5e19bc206816906c605140a8863310f2160c25640dd8c560614625862b030a0a4c06e8a071109037602880dd10fd043e18c85e504f617643d3895707e2043a0c2c62b030a074443f81c70bc6168405741c78b460bf4057418580a2071c43f81850c550746419880503b621e445f871b0d9e07420edc3e30c55074642388790bfa21ea0e3c441038e21e445d878f0d39071e3158441108e2bc43f5828d005a1c6c2d482b7079208fa06ec62b0b4616fc2b880dd07c605da06ec62b038e037438d88471632126c262802d0fd5071e2df85710b4605dc31585bf093613140cac0591212027206ec4410b4a142443c803d08821694284887909ea17243f58287108e1674539802d180d00f601e88850c56179454b403d8b7e076c315402f85f200bc2648194805f0be443281d1111e00f445788a71106226406e81c7057600bc0a1872900f62de43678233121d0aee46882f88573243c205802884870d440f8819883bb0aec24f41db95460a4410341d185f2220c4838c5b0fb500f601e81958b3a0a0455d418f8436192201ecba30079041608289b9048602dc075832915be24a40bf83551739041652280d30706174427984ed077e076a069c13d02fd02de4dc824301d62cf45ef830103ba159c0e883a309e100f601e834b0b2a0be4264883f1132130c4478485114e133c3fb888311422ccc1918b990de21bdc367860f093a05144dc8243056e2a542cf87da807b0d2c2ca82f9007a016c05b85cf0ba2159c082824e816f133c26184c9016e283c522815b09e6271427640b786521cca01ec2f90992229c44c84cf09860e0444180d30a7e15242a580b710520ca401e40b7907e1fdc4088259111e2de4108829905721bac05b8671128a0c24306868502ea065454a818e81a720fc17c84cf0fee204412c84c3111e2de41a585950992229c108889911061d74615850d06f6027405b82b90dd60c241838671128a27e4342857b067e046c069437b842212140888adf006605ac33386550ca6195c36688f50de2127c25a838b0af50d2e17c84c9099e130c4a685290647047455e42f990a6) (q (ReplayFast.packedGroup 6 0x5c04e82950dde0b14016802310be0eb451385ad10c21c6c37a86cf13aa1f9a01bc0230b2200dc5d181d0806f008c00b809d0b7e232c5a780dd02ed006e016801b005e008c2f5838111fa18aa016c023002e02740568843003600bc2f4884f00a200b401b8a55015e1ffc425854700b2248c10980e6815f008c05688430036074c01740ad805a008c00b809d015a2ea410388ff00b102b6011827b11961b9403ec02f003623aa016cba30047008c00b809d015a234402c80ad00fa006c017802d0046005c2ee8a970a520e52056c02314a102ae18e85d480fb008c03e838114a101f60168023002e218442188d116be01f457085dd098614a408e8baa80fb008c400882f0fce09640168017005e02ac08b870a805b17a401682fd005a008c03ac01700f900b61548a0b099602ba015c4611605008e03a828d065a01d44c380170046006c46e802e8047014403a828d0046304410e8987015a0474015802d002e027441780ab0cf21f9c2ee803708c20e12011c07515b2008c262802d015a01d401580510f7604740178b3300360fec4214075817a2fdc03a87d3122e09d44438837015a00b400b809d0fde02dc01783ad057e0b5410885610552225205bc7ef015a224c41b802d0bd2047444a80bb183901d60568a11005a005c04e8051016e006c21b802f0bd2047413a88d10386059c096848b07060c1408689d90b3a0ccc01b81df08c201d40df87290e4e089c36c86cf0c8225f4218842f017e0d7c1ea835c816f245c13a80ad005a217c41787cb10b61f9c05b85e9023a218427b89cb01771a2406440ad815a00b41e080ad04ea02dc00b8a3f043a27640e180a301f2059a05bc017013a00bc0a1801b105e0afc32c87210c1e28fc2ce84c916d102b606a8051051a00b400b80bb018a087401589870bba02b4017801b10b603fc0a280b68177035426c8121002e0274028802d005e050c00d885d105e1d0c42182bf0cb21c6c38e87150e3e1b3c4fc86770d8a2b6410184cb15e200ac5d7885b06b224cc5f384490a121a742c5853f0a9226d41b2810f0906117423185db03320b84182865d0176125c152410f82360f32073c4851091035600b892a817b0f04016409589ca066c271402d906600b4402813b0fd602f443f8203012a00bc5c18147022e21e204ac13b005a02f443f88330fd6164400b809d100a21ec04a81d1040617742948a97023a07f2016c275005902f6016813b002e027405e82a9015d00b609d87eb01aa0874423810f006e20cc00b809d10f605a443f89d7012a27dc402802d0e51035600b809d1066043c01b830b01ce04ec3f582650e9621e443d814f02d221fc4eb821113ee1ca4395872f13a227e4307895f139615ec19e80d506820f3c08a817482d317a42b080ae821f216400d810e828f21fc00b809d10fa0474369413b81ce0294468862a821f18fc01740e7821e039c2f487cf1066005c04e8673175221ec2ee8879006e12144eb89f70e52187c49586a6821f039c08785dd1581043e08788050fd6039c2f484571066005c04e8037012a21ea090c5dd130d043e00b80e70f9e23744c34095812a190a073c02f00362162011c023183218aa064c211002e02742c881890d8e0c1418582b7057e0e0c0e889b9005e034c10088c2815f02bc25e8017013a2b6c2ce80bd84ea0162057c5e9005e006c0118017013a20bc42c87e71086216c30d86590e3619bc375880118322db204ac547150d020609f81ce80ef07d436a4069856206b202ec641038e10ba01ec14102d2294a00bc069002e00bc00d805d105e242401e862a80bb0cd400b802f00d200dc02e817b00361f9c0288143059a0254400825913461c5439089130c5a183c0408077028a2e9c4308a8510b5025600b806902f62d6413a805d0ac225d44a680af097a16042bf8aad02cd01a600b802f003605ec0878329028620bc27f886100d21c843078077100202f404a8b6880ef006c41788590fce2e0c167885b07c60a8a034c01b134616a404a880080bb05ec00b802f00361f9c02e810f105e01a427f886080d3006c42c885f00a213e452c871d13f22e6442e405d82f6005c02e8037005e006c0a182cd006e006c42f8a6110c201a426488cd12ea2d2c4f44069866a080a02ec017005e00dc00d885f105e09ec3d382cd02d62c8a01ec27b005e006c10e8aa311d5005e064805d02f6005c1f1803d0242130c09d403d83b6032400b83e300ee18aa00bc0c900ba17a40bd805104860e0400b811d1422076c01b81fd08c2016c09685b1086e07b42e187290e4e1cac39786af13a2187c32089f90c1e00f42108431085e01fc034895d07aa0d7c0c74069900e20d444487ed167209641068c5d038d005e121805d0bd205ec00b85e9030a016c0db8aad166a01a40a382370add005e2958283002e016c0db80e7148e2cd41b7824b06fe104c2398062840702bc315417b840605ea121c05d14a108de2ee823703b505ee017801b147a05ec13f84ff18c108f6270824282f700bc00d8ba910b6218428481430b4a1c6c4e888eb005e006c5d4885b10ba121413f885d15be05ac0bd84b3041f14fc104c62f03ad080e02e88d114a107f643f883310f2201443e8aef0fd507b600d802f0bd2047443d88371012224c20c87d307c6006c43d84190fa600bc2f48895110e29045778c110fdd) (ReplayFast.packedGroup 6 0xa9c33181bd09d20e641af81190096078c1be405f817602f40118087009600a4063405580ce0154139802280ab06c40ea849901fe13d455982e701661404281819b00ea073400881d1047e090407680550252020402f8bf281030acc0fd808080bf03b4173805f00a101864b6804a80bf0904041823f086a031423084590b8e013439486af081a0284084812515022b7202ac06101020152008c1d503a202cc18280230022019c1738273132e017c11f401181760c3c1868305018a02f41108223082a02845848a9904aa031c12b816b02a202942aa84650b861ca439386af0cde189c0d5844d011e004420640a582a202940ba80390c260d9c0058953009506ae09180a70cc606ac0d6839911c1074e1738997125a2fcc120824504e229120e6c19b03a2012c24c80ff036202cc0c78503090e13d430f872912da074406280b303aa012c08b890108ca119c2438a210daa187c37081cd039e02ec18681990cba074c0d681350e81074e0cc865f090e23844d3835f137d073e2f68a56839b031423089008363066c0d881c5818a07440dbc46100a106c624c80ff017a02cc06284870a06066c0e8807509ea14040c781b1022e06dc02841c3882a01ea0ddc41900c906de21b861f037e1adc188831306c210ba0d8c21f00ce02340e880b3090e031405e80bb036201420d9c0a106f106c623081b0823702ec06280bd0b6e10d402884610236270a0d8c42b086e046e0cb87268233046c08c82fe8337126407f8105031d065e3208197073a10ba0cbc641144210c411282bc831f02cc05784f7006d062605984f9015d060e02d817d0c5d0606089806682ff265439c404195ba07fc36e403f808200fa022c541125e014201fc03f0089004600882ca82070d0c0e2409f84f2027a006c00d0205003e007833a82f70044193417780220c520b6cb41013905a6100856c82cf09c41e341478a4e31120a1c21503a904fe5e9804a82771c9401b4131942a031a095c13104ba098c09587c682631ff413487c30257021c3b741219022027412e883e823b0934137827700b1005e00b8180822f005c249401d802e007201cc0170071045600b877a821f005c51d410d802e1d8a085c0171899042600b8c40820f005c39140ff802e30ca07cc017176103de00b8b4281cf005c3cb40e1802e2dba06fc01708b5037600b82de81ab005c0b640c9802e2672063c0170fe9031600b8880817b005c3ac40bb802e20f205bc0170bed02ce00b889e815f005c45240ad802e17c204ec017115501f600b85f880f7005c4284075802e218a033c017101d019600b87d880c7005c26b404b802e225a01bc017111900d600b84d08057005c01688811156218c0e8844b006a209c0158050806b005c4318881005a22ac02881d108c22ecc0e8846108961c9c38b86410b5210c415b80b30d1900c601b8988805b00b4017c017010e14f2016c55d0062157431785db009603c400b802d006a0cd4017855d06fe0f9c1f084d509de161c0e6832e8097005c2ae82dd014214f201bc71700a22d74488881d052a2012016c0370a42147c2ae8023005a028416e8b0509e626bc532803d86fe03c412a40378d0215740eb818301ee18ba01ac017006a026c41e403581362f12017c55d006a00bc018c06500c206ca017c62f0aba176c28d802f09d600dc01883bb17b900de556805a806b157401a85db0652157401a85db180a146c275802f00ce129c25584bf077500d628d855d09d611bc123862b097e1372018c4bf013600c41dc83df074500c62c381f3039a04ac018838f07220dfc123402f8a360bd2016c017110200b4428841510c500b62ae80a105ba0dfc07885db04aa18bc0fc8062803f1b3c4ea401b802e274449d85931899001e00d80750036019419480070362016a00dc01b0c5e176200dc329003e0abc15b801b005e068c0168035041e01ea01ac329003600d401e8adf006e00b40258273081e075c5f080170066158c1f783e509a20e3c213404b802e0ca400d8035007a2b7c00f82af068e00dc5de401f8652006c01a803d15be095c0178037034604fc0838355166e012c06f8b550412005c01680510a7e158c5998b1b003e28442c987070c4e13943f888890d22202a01bc329081e17640eb803d133600bc09f80a3006d01ee00b88ab113e238c4464037802e2cdc2b185f8806b2bac01a813080370ca412a80370035007e00b88ab113e22343fa8881101e29644598bbe8037005c194824f04ae09540b5802d00a205fc508814114a6006c15a82b70216075c29f801f113e225c5198386803f28442c987070e1a1c5c46984b31132007c43d402d865200b412a807b14a60dbc0fc817f005a0ca412a807b14a60dbc0fc8a6b0102065c253407b865200b412a807b028207e41558aea80f701ec19482b50212006a03dc329056a038401682550a6201ec3178925008501ee016807582fa016a01bc17900b500d657581bb00920d52017cb13003500b60508023802e14f200dc2ad018e0ad200bc023002e2814011801703a6006c01680230be601f2016c017004600b401780370bca00d403d403792e6006a016c8cb0045006e01683810c55005e01b802d0702008c1e08017052217cc03a4017806e008c016838107820a4c48c8143005e006c400885d002e0274056832111d61bd402c40ad90b6)))) (q (q (ReplayFast.packedGroup 6 0x1605b80050052031403a803f0a4606e448185b700320ba420c88db078a019447b808702c9006600280b7007e148c2db890301de06e401480df00320bea01fc0290096010c03a80af018a02f400284d9003a00dc0278051086e170c50087290e4e1cac008807f0d9e1abc4e882330c8227e44ac895f081a10bc49b803f026e059c067835f0ec1013e01481c4808700a40578109003900a600280b7003a00a40dc812b151e14fc02180a9106500660ec8018808702dc0028029151e14fc0dc812b0b261c1448985231206007405489d713ee207417488db11ee016a014cbc5003a010c0958029009e04ac054c09500a1013e00e8043025600a420b8a5c8053164c38386cd12ee1c14489870d11a6216443f887b13ae21e4402828901b21214358891506a6170c5f6830f058202a40b4808f0051010e00e805100861184212841714ba216c42e87cb012a095c0d94043803a275c0948705122627dc2e281531039001600e800501760314057800d01660e2402580430e521c9c39589d10c4e27e46168737139626dc1d885790416276c09a835f02b1010e0918050800b010c027859300462994095800501d504a64198a7f01cd010e00e87051226010c094883280871c14489801d008604a60fb8050808700745ba8705122627dc38688d313f21c1c3138945009e02dc3a5887d10b221fc43d864b0252310c2e289c90512276c2468539060a0c3c1ec828b025620140c9865d008607a40f284e90dce0d7c098404f809e2f142c9814b84ce039c20b812f805e1f9a073c02f0fd5013e5e2870512261c1c313801d16ea27dc5e8804f025e039c411412f803a2dd45e8804f0e0a244c4fb8417003a2d940a9814a809f2dd4382891313ee1c3446989f90e0e189c366887d10f21eac3258c43025e013a073c6a50a86081407389f7060a04ac13486dd0f89039e54d82890332197c2a189c9040a27dc2308b7f01ce101c283414b8296218200bc0a1002d03ae0da80250a6e0dcc61b4005898e2d840b08bf901d629c414f800482d30d4427082890351059e23483d5085d057e0a882b8815306640ba80a906820db457c4039817a1b344a280d9026609f42a7803882bb1c1429f81e082b30dd40b986510d35054e18280fc8297217c33c885b1002121c09585930cea1c1c386870502a6052c31389f91226013a07ec6dd03a5013e4e482050a860f7407e804e826308840cf404f809e239a096c12d16fa21f2096c46116f504a640e851913ed049642082670ff10256230894280e701d426c800d017a187430f81bf0dbe1adc18984e5012a110c0394081861617340408727034e30d2091c0c51496074208dc4411601046624a82168213151c02540b98456098409840b5800e20a2055c4c7143e016a040c30b0b9a1c9c3208091032d01e613982e280bb0eec5f4400d818a01d400681c2808f17844fa831f015605a4129401b8142060c050805b0cda05f42b580f10bb50036006801b00a202cc025848d00ba02bc27e84fb018a01d421b8189013a00dc05e84f50dc61be42c7861f0daa1bbc35586230dc2011c206808300f2118c22f805b016a02040478067186e27fc1b982f6816b0e042a0848d0c721a5c0ba80b508660e7408440b5885a1ba4036407980a210dc05e842f086201e406781c7025a016a023c0b3009602bc1c0848d0b1e188c37c866b086e150401b80bd06c6102c08c842f08620e741cd83710d1e1a5434b804706ea02d405c84bb02ea05c40bb41198166012c057854108f2016c61b860b0956019c063810b0af605140c3823882130dd44ed40e38a5e1ebc33d405d80ba074404d80cb80ba074406581050139032e006801b019600dc0718067001a00dc0848023021f09cc46b80248213019c0b3803681c7031425f807b082a01d2065c05100ea02ec059804b091a0b3c0bf4069894e129435d85b5078a16cc22c80e30565018604e844b021d0176059801b00961234062861f0e52292c028404f83d601a2021c3a5023229d200dc02300ea0184006803700860314050808700360294033401b818e012c05d80b3043e042406a81d5013a0ca40828255015e05ac10885410216006c36d86870de2196c2bd818d090208bc19f404380b60744062804b0166010c0b581b70851010e006803703a213d4062841500f6045c021804b00c202ec2c680b3017a013c26384bf018e062405780b7013a13ec108811b03aa14e403380d500a2118452580a108521cac397825502de27e43078305064a15ea027c12d03a2031405e815d094a129c1b9815902be013c03380590196088c0ea80a104aa0c1459a896d0cda0144393845d086e0172021c1d1018a105403d8061001a00dc05984f509fa02bc09184fd015e12fc05d84f5009625b4397860f0392095c050804304a1048e25f83050142010c12a411983460ba415641098b46163460180ff800e0752052c2730131020627e84fb014d0186006803709ea008c02a81d5043e019c030809d031225e413c8075018a105403d86dd15ba12fc46b88f280c3075410f806700bf00ec0af802680ab2424011401188c2233c2e1400d89ea126407f818f036207540e781cd036201d4059819b03a2126407f85030a02121c06280bd0176004402a822100c21ca4393872f13a2189c307805f046208b4047800d03ce0cdc19c8123014e) (ReplayFast.packedGroup 6 0x1c5c489860f08a2113c23a847f162a292454e8248807700bc02c80b5007600bc02c8417016b015440c403b883e00ea046c4f5149901865798a1706562e4c0464005800a0182056c005024100ae002802a800f001400340a7800a0f0a04fc00508ed02760028584812f00140864095800a3152048c005176d023e0028b84811b0014083408b800a2c72040c00501ed01fe00288a080fb00140564073800a0272038c005107d01b6002807c80d300143ed405f800a219202ec0051131015e002888280a700143fb404f8b261c14489870d11a61c1c02782c9051d013e38b8155090a0d4c1d981ef04762642023c5930e0a244c03880a705a60a3a020c0050e0a2a9405a401b8a1e11144f140098012006c03380af000a027403a8051088200dc02585090b4a1c6c36789d5005e031a00dc0050012006c400885b10ca21841ac85090d2204ba00dc2ed00122b1c02180410172105c043801a808301040284043800a05b2020c4410e122c5a004c041000a002405d80c5013a019c03a844b13461c6c20c80650d9e00ac00680370096275400b40418136002403381d10046000601089090002075201dc7cf12122072004c0090256010401d8800808300240958ac7007702e4010c4a900450026002800910b2200442d88650076219c028802d0876008201dc0050046219442c874310ba164c383870d0e0a1c5c14a88d312260704534814315a207bc54d8909105d00261768ac7000a105c3a588830012039a01cc005043e03fa008c2d708aa023c045400982a226cc38386cd0e2e251406c81c11462128409980a702f60772002c00500120044137800512e202340768c4e802300ec06280090022014408281d108c2019c00285ed0a5a00e40ea821f008202cc0258117091a01ca020c0050bda00bc4818a6f156e0bca01dc009002200142f68b0714c900e652b80048023001402a8009020a00440178b4c80230014004805300ce00dc08a8009000a031401c81d51212004201cc00500a6003401780c7043e012c4ea86f90d95002600480c5000a00e401d8047002100ee00289f50bc20c7c2eb83f1018a2bd404f8010807300e40178005007600fe01e8022807300e400480c500ea002400280df121206ea01cc009018a021c0048011837601d2004c011000a002402380228023001400485e10a51002600180050012008c02f8010804f02e45e5401b94f61f3a004c0050022006c01d8a65001200f200dc13b000a004401d8145004e00e40198a450036284401a803f1792016c09e811c807f0c1418d85890e521b3c24f836312a218aa01cc011000a00ec0ab805a804f0044011800500760bc4460853317aa00e4522802702b613c41de8284807b01040698adc8073001400fc00914c9006e00283170d5100460118011010e0162008c02302862424002c01f000a006c4e0868b01de004422c80971455006e00f8005007201d40628023082a028403d80870036148c01e401b8072008c03a80c5082a01ec00d80048073007c00280390a46008c532802f014200f601f803d06fe1bfc0a0813d09e2091c3044039800a008c00d8a64803f0014008801f020a031403a841500f6008c01b80bb030202bc02580390caa1bbc04380a1018e03540a88211031a00a40b5803d007f0b745c984128073012c03a8023017602f40c086cd010e057c0634029801a1dac059401f800a00440c0812b00462f1401781050142164c383870d0d9a251430689770052105c42d8ba70fce218445a8667028605ac50e401395f603345104011802201d40028023018a028436e8041082a03c4317866d00f50046002802303422992005c2710131001600280110a3a0144009803f017603140e8807500ce118420c8065082a028403d80870096016406381d501aa002c00f8036801702f40a8800b0e521c9c36782b8801705440a783510b8e138411e8071060a00e430982550caa002c29a403f8026014400280110a3a2994001802f00b2050c01f801f897e01a400f403f804602845328381005e2f145eb812b154e1c1c38687050d9a1834489897706a200a4230891f082e02540f883051002216c3f3885d0ab2064c12a861702d6002c0c840298d9a216440288790fd6057c43d401f84da2fec28e82eb05d2016c297875711ee15fc02e401380a20014008851d002603140e8807508c2008c20a8add0dba01ec0b58305010e012c01280eb0b8e050401b8729019213b44e889b08027000c5e2814b0022008c532802f04e6028436e8add0222004c1b581430282164c0ae8712802f021c0634011800a15c400b8499003e02f405d80c503a201d406580b300461054025811700f612340288461086e292c04089010e521c9c396808700221abc32086270d8a03ac03f842f012203a42728067073a04e40988177043618f420682db00ae01b200fc01700a2008c532800316ee00bc05080eb0256006420b88330fd62afc43d8a7f0e1a250c469845d18c626fa00cc859119a025200bc005002e032c059803700a2008c06281d108c2021c063804b01ea292c033801f0e51005e0018bc5002e006401487051226005c00c841712f621f2014c41702510066466894304ce04ba00bc05108c211a4235883310fa21ec55f81290e0e1c3438286e311a6244c592896d025a27840b58137060a06a412a80fd002d)) (q (ReplayFast.packedGroup 6 0x744230801b0042008c01c804700aa0004012855f004e0504020853a8037000c02181d10166045c06d4019800602f2007c51b000f016c0c2805f048e23da001c02300860144018802f0006006c007801f01322a640098001003a0c14031802702220adc5ba8aa08007006400d806d001e000c0308006800300f4000400b8016000202fcc37000101765fc800080b32ba40004025804a000202bc14700010156292800080a71b74000404f96c20002004c00905b101361b4800080930a14000404795ba0002020c9d3000100fe004822880772594000403984de0002013c23f0001007e13980008037006c0168007001d006e5328003001e000429780788007015c5328003005e0144018800104e600640078a9902220c141d68b771306278c2a8803e80332424007c023003e0064007802f0036106c00b882d04ce1f9200fc02300022abc00cc00f003200bc013803a803700e441740198002003c12b80191702015c0008019003e006c0078257003a01f4020816300022a6456e80a10a4a009401e810f060a037411f83730cda0adc255845d0119006600d801f001e00740238a650002007c56e80a10a4a05ac336845d07d20fc436480190115011e0238c2904d601aa00fc023003e0002023c05304d601a201fc7ef04ce20da01cc2670fcd006e00d800f005e00e401dc07104ce014a01cc01b005e009e007812500a200c40078143178a2c0c13384610fd5006e0218a650042006c01d80228037008c00cc00114ca003c12b8add0dba0284292803d0cda000c18283e907e208fc22e86c9056e029c526400f8046003c53280178342000200ac0a50001004e0878000801f015c00e801300a2003c3a88821002e2252007c01300a200640078499004e005418589150eaa00e200ac73d104a245400d8015061a011a013c8150e7e20ec00bc1cb0b25004e0288019002620ac42089fd08762212009c019007e014400c8013004e005c000800f003201440098027103201240b08b610982024c5984027902a1cfc41c80950169005e2c9830b0e0e1c1438780170e2e244c30789cf0cb213844b6805916c607241db8752802700042b880510032003c24c84d91292004c024859306160afc383870f002e1c5c3078739139e19643a180268093014400c873d10321e0422080c88027205439f809513de278c2c982c705921c1c382893b0492244c06184e100b22d8c060829d0026064a01cc30b007100fe4108837171202c443d401980860064001403b800209bc25f80e28033003c2c987051226014400c807d00760c14000826f0082058c0268bcf08722474051867d17220584080403b8b8a247c4eb401980a2164c00787070e2e0004037826f0076006439c82b7007e08fa01dc001007613d40378023000209bc36e8525007a157c081823e80830004137804905de03945fc8c22807324542c989fd0e0e1c1438780170e2e244c30789cf12da009e0e483b70491005e1858a6c801f015c0018b3f0286164c38386cd12ee2e340278050801308ac000c0010012009c039800f030202ec028807506621c744fc804b015e01b406285290832062405980651732005a013c00f007200040138181118a0104004801080831c34469805d001e0604000809d0122023c25780408073060401382cf001204ac02889ef006310ec01c4027801e0004004818100e204ac2c98707052a2054003801180da14a2007c001003a003c057804b0a8e0314039800901f201d422581b7012d003e0118011003a015c004812b0002003c4028acb0151003e3c58009025600042c987070e1a24ec38b89f9162a009c0d2850f001e1d2c41989d710b22a444a183d101ad003e2c987070e2e02a40048001001e2aa2013c009000221fc41d871910c10046004812b000200742c987070e0a1c5c4898b09060a171404f89d715522b2c007c71914b90026004800f00fe095c04c400f80aa01fc028802700ea01cc062843b0002012c0578067017a0754070821f052a0b1408f805f18061c6c38a80110dde0224247848d092219dc08c821b0cc200c4063814d001e06bc0ca80bf069d01fe0118027005e242406f405f843e062a02cc313132100ee52785a50073110442c40278046009c00482790131009e0438059004e2424000801d010e2e2c55c8915060a10e2018c31f0e0500060188001005a0604028803b025602b409f80f9007202cc246805e8077026c000c03104ae00ec03380090002019412f825b018e02ec10c807f00b5000601d8067006203140e8807304ae01d42258001017600ac00681171776260a000c00103a101fe0bc819c8077008c0898031025612a405c4031807600b401880b30096123403980cd01f2060401c805100bf05fc03a4031807603340c0802d005e00c4038807f00ba014c246804114fd00c601d802d000e00c202bc05f082e015a066c09b0075032e0a485c2819327bc4f187070e0a0b4416986ad0c82244c4f084e106a2011c0cc83b5075618ec07d40b58b26278c4f7870d0e0a0b24469891316c608d201dc02f00b200ec03981d1018a02d405d802b001a045c05bc3cb00a102d602a81d48077000c01d802f001212642b880b5016e201402b8833059e27bc2208050816f15c40048499005e00ec20b80b59002017c3a1885910ba20bc3f382cf14fe1c1c382870f13de) (q (ReplayFast.packedGroup 4 0x2ca007c0010006003c040400980060004021800900b205ac009818900a2031403b810a8027002401c8099001a0004001804300120144062843b063e00ec0258037090a1a741b18021006a000c05080a300ca00cc2b485db0822108c1c6807a8013010c00680030002012c028800903a2151c0c4801e8013000400180510012020400a800100c6004c31540158006010c01c804f00ba013403a8083056e0d8c22089610e710026000800d0086000c02581d10a8e020419a80c500a2118421d83cb0b8613d4288850f0e521c9c4e886410156031c4f480f3001a00642a3843101a2002414d82bd053a123c0df400d8002000c05740018002003400a8022801b000c0218001005a00340258037018a01d44cc807b001f005c01140018006010c00d80bb00a201d4220801d0532000424c81d10096003c059800d022e123406589a91306046c23584690e361c74182830d0d5e1b7c0298193024e139427180650d2604e41cb839d007e0214206841d06e1003e00e800f0001007600181d50036007405d401b8006010c02881d10036003408b801f8796031200dc003000201d406281c3097e14bc02b8049004500060218003000202ec01b81d1018a014421d84610056006a00ec02b0006010c0e8800d022e0e7a000c003008600dc02880c50876) (ReplayFast.packedGroup 2 0x21800100060034002805100ea110400480070b4a1c744fc800f0176012c036800b0a52031c1088028800f00040018043031200140048010800b00340218003009607442a380c5001201d400280b70002000c021800f09ea001c0c4400f8002010c0068003001e01ec04080090096031403680450a52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463485 : (runProg 6 (evenMask 217) (s2463485,get4 s2463485 0) p2463485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h91 h105 h107 h112 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2463485 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4052 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1155 71),Z2038,Z3320⟩,⟨⟨(R Z391 u41 41),(R Z4144 u112 112),(R Z391 u41 41),(R Z391 u41 41)⟩,(R u91 Z1411 91),(R u44 Z2453 44),Z3613⟩,⟨(R u71 Z714 71),Z1531,Z2759,Z3840⟩,⟨Z951,Z1799,Z2896,(R Z3964 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4084 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1225 57),(R u44 Z2240 44),Z3378⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4160,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R Z1450 u61 61),(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨Z761,Z1569,Z2783,Z3879⟩,⟨Z1003,(R Z1875 u5 5),(R (R Z3104 u108 108) u122 122),Z3989⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4101,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1318 u89 89) u122 122),Z2335,Z3456⟩,⟨Z599,Z1486,Z2686,Z3760⟩,⟨(R u65 Z830 65),Z1615,Z2807,Z3914⟩,⟨(R u6 Z1067 6),(R u70 Z1944 70),Z3231,Z4015⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4119 u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1390,Z2385,Z3521⟩,⟨(R u70 Z667 70),Z1511,Z2713,Z3805⟩,⟨Z886,(R u1 Z1659 1),Z2836,Z3939⟩,⟨(R u7 Z1113 7),(R u71 Z1991 71),Z3294,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z4057 u115 115),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1170,(R u44 Z2128 44),Z3331⟩,⟨⟨Z431,Z4148,Z431,Z431⟩,Z1415,(R u57 Z2496 57),Z3617⟩,⟨(R u71 Z726 71),Z1537,Z2764,Z3860⟩,⟨Z962,Z1835,Z2909,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4088,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1237 u27 27),(R u44 (R Z2247 u43 43) 44),Z3385⟩,⟨⟨Z548,Z4164,Z548,Z548⟩,(R Z1454 u61 61),(R (R Z2591 u113 113) u122 122),Z3696⟩,⟨(R Z789 u112 112),(R u91 Z1573 91),Z2787,Z3883⟩,⟨Z1019,(R u6 Z1912 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4106,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u91 Z1354 91),Z2340,Z3472⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z1491,Z2690,Z3769⟩,⟨Z849,Z1627,Z2812,(R Z3922 u109 109)⟩,⟨(R u6 Z1077 6),(R u70 Z1951 70),(R (R Z3235 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z4132 u109 109) u112 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1394,Z2396,Z3559⟩,⟨(R u70 Z674 70),Z1516,(R Z2726 u61 61),Z3817⟩,⟨Z897,Z1705,Z2847,Z3945⟩,⟨(R u7 Z1122 7),(R u71 Z1999 71),Z3301,(R Z4039 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4061,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1181,(R u107 Z2214 107),Z3341⟩,⟨⟨Z443,Z4152,Z443,Z443⟩,Z1419,(R u57 Z2503 57),Z3633⟩,⟨(R u71 Z732 71),Z1549,Z2768,Z3866⟩,⟨(R Z975 u52 52),(R Z1851 u108 108),Z3052,Z3975⟩⟩,⟨⟨⟨Z187,(R Z4093 u109 109),Z187,Z187⟩,Z1275,(R (R Z2299 u41 41) u61 61),Z3410⟩,⟨(R Z579 u108 108),(R Z1478 u125 125),(R (R Z2615 u52 52) u59 59),Z3729⟩,⟨(R u1 Z798 1),(R u91 Z1579 91),Z2792,Z3902⟩,⟨Z1041,(R u6 Z1921 6),Z3199,Z4001⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4110,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2345,Z3506⟩,⟨(R u6 Z641 6),Z1496,(R Z2695 u115 115),Z3780⟩,⟨Z860,Z1636,Z2817,(R Z3927 u115 115)⟩,⟨(R u70 Z1091 70),(R u7 Z1967 7),Z3246,Z4025⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4136 u109 109),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 Z1403 91),(R u107 Z2427 107),Z3568⟩,⟨Z682,Z1520,(R (R Z2751 u113 113) u125 125),Z3828⟩,⟨Z911,Z1716,Z2859,Z3951⟩,⟨(R u7 Z1130 7),(R u71 Z2004 71),(R Z3311 u112 112),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4079 u106 106),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1207,(R u44 Z2236 44),Z3372⟩,⟨⟨(R (R Z472 u73 73) u106 106),(R Z4156 u115 115),(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1428,Z2541,Z3644⟩,⟨Z749,Z1564,Z2778,Z3875⟩,⟨Z987,Z1864,(R (R Z3100 u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4097,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1293 u58 58),Z2331,Z3441⟩,⟨Z587,Z1482,(R (R Z2619 u52 52) u59 59),Z3739⟩,⟨(R u1 Z809 1),(R Z1610 u64 64),Z2797,Z3907⟩,⟨(R Z1051 u69 69),(R u70 Z1935 70),(R (R Z3206 u122 122) u125 125),Z4009⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z4115 u106 106) u112 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1386,(R (R (R Z2377 u106 106) u109 109) u112 112),Z3512⟩,⟨(R u6 Z653 6),Z1502,Z2700,Z3789⟩,⟨Z875,(R u1 Z1644 1),Z2823,Z3933⟩,⟨(R u70 Z1100 70),(R u7 Z1976 7),(R (R Z3260 u123 123) u125 125),Z4029⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4140 u112 112),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u91 Z1407 91),(R u44 Z2440 44),Z3591⟩,⟨(R u7 Z700 7),Z1526,Z2755,Z3833⟩,⟨(R u91 Z926 91),Z1749,(R Z2883 u64 64),(R Z3957 u106 106)⟩,⟨(R u71 Z1148 71),Z2025,(R Z3316 u112 112),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4054 u109 109),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1156 71),Z2040,Z3321⟩,⟨⟨Z421,(R Z4145 u112 112),Z421,Z421⟩,Z1412,(R Z2459 u64 64),Z3614⟩,⟨(R u71 Z717 71),Z1533,Z2760,Z3854⟩,⟨Z952,Z1800,Z2899,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4085,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1226 57),(R u44 Z2241 44),Z3380⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4161,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R Z1451 u61 61),Z2580,Z3670⟩,⟨Z771,Z1570,Z2784,Z3880⟩,⟨Z1004,(R (R (R Z1900 u69 69) u97 97) u109 109),Z3158,Z3991⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4102 u106 106),(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1319 u89 89) u122 122),Z2336,Z3465⟩,⟨(R Z601 u5 5),Z1487,Z2687,Z3761⟩,⟨(R (R Z840 u89 89) u113 113),Z1617,Z2808,(R Z3917 u106 106)⟩,⟨(R u6 Z1069 6),(R u70 Z1947 70),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4016⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4120 u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1391,Z2386,Z3524⟩,⟨(R u70 Z668 70),Z1512,(R Z2721 u61 61),Z3806⟩,⟨Z889,Z1693,Z2840,Z3942⟩,⟨(R u7 Z1116 7),(R u71 Z1993 71),Z3295,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4058,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1172,(R u44 Z2132 44),Z3333⟩,⟨⟨Z433,Z4149,Z433,Z433⟩,Z1416,(R u57 Z2497 57),Z3619⟩,⟨(R u71 Z727 71),Z1538,Z2765,Z3861⟩,⟨Z963,(R Z1847 u108 108),Z2911,Z3972⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,Z1269,Z2280,Z3386⟩,⟨⟨(R Z576 u108 108),Z4165,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1462,(R (R Z2592 u113 113) u122 122),Z3707⟩,⟨(R Z790 u112 112),Z1575,Z2788,Z3884⟩,⟨Z1022,(R u6 Z1915 6),(R (R Z3182 u61 61) u64 64),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4107 u115 115),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u91 Z1365 91),Z2341,Z3491⟩,⟨Z633,Z1492,Z2691,Z3775⟩,⟨Z854,Z1628,Z2813,(R Z3923 u112 112)⟩,⟨Z1079,Z1958,(R (R Z3236 u59 59) u64 64),(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4133 u109 109),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1395,Z2398,Z3563⟩,⟨(R u70 Z676 70),Z1517,(R (R Z2747 u113 113) u125 125),Z3823⟩,⟨Z898,Z1707,(R Z2855 u115 115),Z3946⟩,⟨(R u7 Z1124 7),(R u71 Z2000 71),Z3303,(R Z4040 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4062,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1184,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3351⟩,⟨⟨Z459,(R Z4153 u115 115),Z459,Z459⟩,Z1420,(R u57 Z2505 57),Z3635⟩,⟨Z739,Z1550,Z2770,Z3868⟩,⟨(R Z976 u52 52),Z1852,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3977⟩⟩,⟨⟨⟨Z188,(R Z4094 u112 112),Z188,Z188⟩,Z1277,(R (R Z2301 u41 41) u61 61),Z3417⟩,⟨Z580,(R (R Z1479 u89 89) u125 125),(R (R Z2616 u52 52) u59 59),Z3733⟩,⟨(R u1 Z800 1),Z1584,Z2793,Z3904⟩,⟨Z1043,(R u6 Z1923 6),Z3200,(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4111,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R u91 Z1373 91) u123 123),Z2346,Z3508⟩,⟨(R u6 Z644 6),Z1497,(R Z2696 u115 115),Z3784⟩,⟨Z863,Z1637,Z2818,Z3929⟩,⟨(R u70 Z1093 70),(R u7 Z1968 7),Z3247,(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4137 u109 109),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1404 91),(R (R Z2432 u109 109) u112 112),Z3570⟩,⟨(R u7 Z688 7),Z1522,(R (R Z2752 u113 113) u125 125),Z3829⟩,⟨(R Z919 u27 27),Z1731,Z2869,Z3953⟩,⟨(R u71 Z1139 71),Z2005,(R Z3313 u112 112),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4081 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1210,(R u44 Z2237 44),Z3373⟩,⟨⟨Z474,(R Z4157 u115 115),Z474,Z474⟩,Z1431,(R (R Z2562 u52 52) u58 58),Z3651⟩,⟨Z755,(R u91 Z1565 91),Z2780,Z3876⟩,⟨Z990,Z1866,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4098,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1294 u58 58),Z2332,Z3443⟩,⟨Z590,Z1483,(R Z2620 u59 59),Z3756⟩,⟨(R u1 Z811 1),(R Z1611 u64 64),Z2802,Z3908⟩,⟨(R Z1053 u69 69),(R u70 Z1938 70),(R (R Z3207 u122 122) u125 125),Z4010⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4116 u106 106),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1387,(R (R (R Z2378 u106 106) u109 109) u112 112),Z3515⟩,⟨Z656,Z1508,Z2706,Z3792⟩,⟨Z876,(R u1 Z1647 1),Z2824,Z3934⟩,⟨(R u70 Z1102 70),(R u7 Z1977 7),(R (R Z3263 u123 123) u125 125),Z4030⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4141 u112 112) u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u91 Z1408 91),(R u44 Z2442 44),Z3596⟩,⟨(R u7 Z701 7),Z1528,Z2756,Z3835⟩,⟨(R u91 Z929 91),Z1752,(R (R Z2884 u52 52) u64 64),(R Z3958 u106 106)⟩,⟨(R u71 Z1150 71),Z2028,Z3317,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4055 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1164,Z2049,Z3327⟩,⟨⟨Z425,(R Z4146 u112 112),Z425,Z425⟩,Z1413,(R u57 Z2490 57),Z3615⟩,⟨(R u71 Z720 71),Z1534,Z2761,Z3858⟩,⟨Z953,(R u44 Z1804 44),Z2907,(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1234 57),(R u44 Z2242 44),Z3382⟩,⟨⟨Z527,Z4162,Z527,Z527⟩,(R Z1452 u61 61),(R (R Z2588 u113 113) u122 122),Z3689⟩,⟨Z777,(R u91 Z1571 91),Z2785,Z3881⟩,⟨Z1009,Z1905,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4104 u109 109),(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1320 u89 89) u122 122),Z2337,Z3469⟩,⟨(R Z602 u5 5),Z1488,Z2688,Z3762⟩,⟨Z845,Z1623,Z2810,(R Z3918 u106 106)⟩,⟨(R u6 Z1073 6),(R u70 Z1949 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4018⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4121 u106 106),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1392,Z2390,Z3534⟩,⟨(R u70 Z670 70),Z1513,(R Z2722 u61 61),Z3810⟩,⟨Z892,Z1696,Z2841,Z3943⟩,⟨(R u7 Z1118 7),(R u71 Z1994 71),Z3297,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4059,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1176,(R (R Z2142 u41 41) u58 58),Z3335⟩,⟨⟨Z437,Z4150,Z437,Z437⟩,Z1417,(R u57 Z2499 57),Z3620⟩,⟨(R u71 Z729 71),Z1543,Z2766,Z3862⟩,⟨(R Z973 u52 52),(R Z1849 u108 108),(R u57 Z2927 57),Z3973⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,Z1272,Z2291,Z3388⟩,⟨⟨(R Z577 u108 108),Z4166,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1476 u89 89) u125 125),(R Z2593 u122 122),Z3708⟩,⟨Z792,Z1576,Z2790,Z3885⟩,⟨(R Z1025 u5 5),(R u6 Z1918 6),(R (R Z3183 u58 58) u61 61),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4108,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2342,Z3495⟩,⟨(R u6 Z635 6),Z1493,Z2692,Z3776⟩,⟨Z856,Z1634,Z2814,(R Z3924 u112 112)⟩,⟨(R u70 Z1086 70),(R u7 Z1962 7),(R (R Z3237 u59 59) u61 61),(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z4134 u109 109) u115 115),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1400 u27 27),(R Z2404 u43 43),Z3564⟩,⟨(R u70 Z677 70),Z1518,(R (R Z2748 u113 113) u125 125),Z3826⟩,⟨Z902,Z1710,Z2856,Z3947⟩,⟨(R u7 Z1126 7),(R u71 Z2002 71),Z3305,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4077,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1194,(R u44 Z2234 44),Z3352⟩,⟨⟨(R (R Z469 u73 73) u106 106),(R Z4154 u115 115),(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,Z1421,(R u57 Z2506 57),Z3641⟩,⟨Z745,(R Z1556 u27 27),Z2771,Z3873⟩,⟨(R Z977 u52 52),Z1858,Z3096,Z3979⟩⟩,⟨⟨⟨Z189,Z4095,Z189,Z189⟩,(R Z1291 u58 58),Z2329,Z3425⟩,⟨Z584,(R (R Z1480 u89 89) u125 125),(R Z2617 u52 52),Z3735⟩,⟨(R u1 Z804 1),Z1587,Z2794,Z3905⟩,⟨Z1045,(R u6 Z1924 6),Z3204,Z4005⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4112,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2348,Z3509⟩,⟨(R u6 Z647 6),Z1499,(R Z2697 u115 115),Z3786⟩,⟨Z866,Z1638,Z2820,Z3931⟩,⟨(R u70 Z1095 70),(R u7 Z1971 7),(R (R Z3258 u123 123) u125 125),Z4027⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4138 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 Z1405 91),(R u44 Z2436 44),Z3581⟩,⟨(R u7 Z694 7),Z1523,Z2753,Z3830⟩,⟨(R Z924 u27 27),(R (R Z1741 u97 97) u106 106),(R (R Z2880 u52 52) u64 64),Z3954⟩,⟨(R u71 Z1142 71),Z2011,(R Z3314 u112 112),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4082 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1212,(R u44 Z2238 44),Z3375⟩,⟨⟨(R (R Z499 u27 27) u43 43),Z4158,(R (R Z499 u27 27) u43 43),(R (R Z499 u27 27) u43 43)⟩,Z1434,(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨Z758,(R u91 Z1566 91),Z2781,Z3877⟩,⟨Z998,Z1869,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4099,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1295 u58 58),Z2333,Z3445⟩,⟨Z593,Z1484,Z2684,Z3757⟩,⟨(R u65 Z821 65),(R Z1612 u64 64),Z2805,Z3911⟩,⟨(R u6 Z1060 6),(R u70 Z1940 70),(R (R Z3209 u122 122) u125 125),Z4011⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z4117 u106 106) u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1388,Z2382,Z3517⟩,⟨(R u70 Z661 70),Z1509,Z2707,Z3801⟩,⟨Z878,(R u1 Z1650 1),Z2834,Z3935⟩,⟨(R u70 Z1103 70),(R u7 Z1978 7),Z3291,Z4031⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z4142 u112 112),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u91 Z1409 91),Z2444,Z3602⟩,⟨(R u7 Z706 7),Z1529,Z2757,Z3837⟩,⟨(R u91 Z935 91),(R Z1768 u43 43),(R (R Z2885 u52 52) u64 64),(R Z3961 u109 109)⟩,⟨(R u71 Z1152 71),Z2033,Z3318,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1168,(R Z2061 u112 112),Z3328⟩,⟨⟨Z428,(R Z4147 u115 115),Z428,Z428⟩,Z1414,(R u57 Z2493 57),Z3616⟩,⟨(R u71 Z723 71),Z1536,Z2762,Z3859⟩,⟨Z956,(R u44 Z1810 44),Z2908,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1235 57),(R u44 Z2243 44),Z3384⟩,⟨⟨(R u44 Z540 44),Z4163,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1453 u61 61),(R (R Z2589 u113 113) u122 122),Z3690⟩,⟨(R Z787 u112 112),(R u91 Z1572 91),Z2786,Z3882⟩,⟨Z1013,(R u6 Z1909 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4105 u112 112),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1321 u122 122),Z2339,Z3470⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1490,Z2689,Z3763⟩,⟨Z847,Z1626,Z2811,(R Z3921 u109 109)⟩,⟨(R u6 Z1074 6),(R u70 Z1950 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4019⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4122 u106 106),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1393,Z2392,Z3546⟩,⟨(R u70 Z673 70),Z1514,(R Z2725 u61 61),Z3816⟩,⟨Z894,Z1701,Z2846,Z3944⟩,⟨(R u7 Z1120 7),(R u71 Z1997 71),Z3299,(R Z4037 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4060,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1178,(R u107 (R u105 Z2209 105) 107),Z3339⟩,⟨⟨Z440,Z4151,Z440,Z440⟩,Z1418,(R u57 Z2502 57),Z3632⟩,⟨(R u71 Z730 71),Z1544,Z2767,Z3864⟩,⟨(R Z974 u52 52),(R Z1850 u108 108),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨Z163,(R Z4091 u106 106),Z163,Z163⟩,Z1274,(R (R Z2297 u41 41) u61 61),Z3390⟩,⟨⟨(R Z578 u108 108),Z4167,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1477 u89 89) u125 125),Z2610,Z3710⟩,⟨(R u1 Z795 1),(R u91 Z1578 91),Z2791,Z3886⟩,⟨(R Z1027 u5 5),(R u6 Z1920 6),(R (R Z3184 u58 58) u64 64),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4109,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2343,Z3501⟩,⟨(R u6 Z638 6),Z1494,Z2693,Z3778⟩,⟨Z858,Z1635,Z2815,Z3925⟩,⟨(R u70 Z1089 70),(R u7 Z1965 7),Z3245,(R Z4024 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4135 u109 109),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u91 Z1402 91),(R u107 Z2425 107),Z3566⟩,⟨(R u70 Z679 70),Z1519,(R Z2750 u125 125),Z3827⟩,⟨Z905,Z1715,(R Z2857 u115 115),Z3948⟩,⟨(R u7 Z1127 7),(R u71 Z2003 71),Z3308,(R Z4042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4078,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1198,(R u44 Z2235 44),Z3353⟩,⟨⟨(R (R Z471 u73 73) u106 106),(R Z4155 u115 115),(R (R Z471 u73 73) u106 106),(R (R Z471 u73 73) u106 106)⟩,Z1427,Z2511,Z3642⟩,⟨Z746,(R u91 Z1561 91),Z2776,Z3874⟩,⟨Z986,Z1860,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨Z190,(R Z4096 u115 115),Z190,Z190⟩,(R Z1292 u58 58),Z2330,Z3434⟩,⟨Z586,Z1481,(R (R Z2618 u52 52) u59 59),Z3737⟩,⟨(R u1 Z806 1),(R Z1609 u64 64),Z2796,Z3906⟩,⟨Z1048,(R u6 Z1925 6),(R (R Z3205 u122 122) u125 125),Z4007⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4114 u106 106) u109 109),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1375,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3510⟩,⟨(R u6 Z648 6),Z1500,(R Z2698 u115 115),Z3787⟩,⟨Z873,Z1639,Z2821,Z3932⟩,⟨(R u70 Z1099 70),(R u7 Z1974 7),(R (R Z3259 u123 123) u125 125),Z4028⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4139 u109 109),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u91 Z1406 91),Z2437,Z3589⟩,⟨(R u7 Z695 7),Z1525,Z2754,Z3832⟩,⟨Z925,Z1746,(R (R Z2881 u52 52) u64 64),Z3955⟩,⟨(R u71 Z1144 71),Z2019,(R Z3315 u112 112),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1223 57),(R u44 Z2239 44),Z3376⟩,⟨⟨(R u91 Z506 91),Z4159,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1440,(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨Z760,(R u91 Z1567 91),Z2782,Z3878⟩,⟨Z999,(R Z1874 u5 5),(R (R Z3103 u108 108) u123 123),Z3987⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4100,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R Z1317 u89 89) u122 122),Z2334,Z3446⟩,⟨Z596,Z1485,Z2685,Z3759⟩,⟨(R u65 Z824 65),(R Z1613 u64 64),Z2806,Z3913⟩,⟨(R u6 Z1063 6),(R u70 Z1941 70),Z3211,Z4013⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4118 u106 106),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1389,Z2384,Z3519⟩,⟨(R u70 Z664 70),Z1510,Z2712,Z3803⟩,⟨Z880,(R u1 Z1653 1),Z2835,Z3937⟩,⟨Z1110,(R u71 Z1988 71),Z3292,Z4032⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z4143 u112 112),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u91 Z1410 91),(R u44 Z2448 44),Z3612⟩,⟨Z709,Z1530,Z2758,Z3839⟩,⟨(R Z947 u115 115),(R u107 Z1777 107),Z2890,(R Z3963 u112 112)⟩,⟨(R u71 Z1153 71),Z2034,Z3319,Z4051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463485 ok2463485)
