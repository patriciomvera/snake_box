import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (lf 128105521160357) (lf 12027736546106405347394) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3506533) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 5436448837) (lf 15638241449)) (node (node (lf 2214830107) (lf 116559507521576) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 12544200348022960848916) (lf 17248936113)) (node (node (lf 12013854883) (lf 139652607492186) (lf 12013854883) (lf 12013854883)) (lf 8523341855) (lf 122610245066955) (lf 3227907))) (node (node (node (lf 1417373) (lf 3490115) (lf 1417373) (lf 1417373)) (lf 129204361732267) (lf 1035945575865442498) (lf 128108474179749)) (node (node (lf 118207768879251) (lf 3309935) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 7449731147) (lf 131407411962027)) (node (node (lf 14832378013) (lf 125356405981236) (lf 14832378013) (lf 14832378013)) (lf 855787295844221098) (lf 47834326425623) (lf 1728691)) (node (node (lf 99517145063587) (lf 136355146301546) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 68725718556701) (lf 3260685))) (node (node (node (lf 1812127763) (lf 3227987) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 119311039013061) (lf 13208364209366475784230)) (node (node (lf 101715094462613) (lf 3187075) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136125460) (lf 184723389923404) (lf 1639378441197944876)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 8389107765) (lf 999917878962077846) (lf 1153058409375531192)) (node (lf 56627600613411) (lf 46734143692867) (lf 69825364451415) (lf 3522841))) (node (node (node (lf 29138736029715) (lf 3490139) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 12175328513094859710530) (lf 66527500738633)) (node (node (lf 10404224882845128286226) (lf 98966247473176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 14430150867) (lf 16040911055)) (node (node (lf 10805821592) (lf 128657088397396) (lf 10805821592) (lf 10805821592)) (lf 1135011022027194524) (lf 1117012018828214424) (lf 141304358756543)) (node (lf 26940786663461) (lf 125908377215173) (lf 1004422578034032798) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 127007083520195) (lf 15504007363)) (node (node (lf 954848893111279762) (lf 3424615) (lf 954848893111279762) (lf 954848893111279762)) (lf 1450033) (lf 761933) (lf 16712016073)) (node (node (lf 2214830101) (lf 125355600674856) (lf 2214830101) (lf 2214830101)) (lf 11584834534455803985946) (lf 121510599237829) (lf 140753462165712)) (node (node (lf 8338730055520019054755) (lf 2031736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139650796044462) (lf 999920078253867210) (lf 3350935))) (node (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 12101532526851584983048) (lf 1044961022799544484)) (node (node (lf 117657945956498) (lf 3424627) (lf 117657945956498) (lf 117657945956498)) (lf 417811) (lf 14027448523) (lf 130857656139946)) (node (node (lf 8117414157133615939732) (lf 138550545711156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 125906229436579) (lf 139654620758136) (lf 125906229436579) (lf 125906229436579)) (lf 97322144410151951708749891) (lf 121510733455517) (lf 3211535))) (node (node (node (lf 5570256915) (lf 3473749) (lf 5570256915) (lf 5570256915)) (lf 4094009381) (lf 119310502109321) (lf 1071984270166999238)) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (lf 101716973740197) (lf 114912791199944) (lf 61030076833839)) (node (node (lf 10671579287) (lf 1638472) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 119311441764505) (lf 141304224522429)) (node (lf 6912532515) (lf 46734412161093) (lf 69825364418639) (lf 3277083))) (node (node (node (lf 46731190542357) (lf 3162463) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 120410282221763) (lf 15638257893)) (node (node (lf 102814874558611) (lf 117657945423896) (lf 102814874558611) (lf 102814874558611)) (lf 170428463464470) (lf 14698602707) (lf 140203773485287)) (node (node (lf 2885984291) (lf 119861129461846) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 52232909905947) (lf 140754602934462)) (node (lf 10920940892388331929636) (lf 1026937276696404162) (lf 1859683) (lf 3522857)))) (node (node (node (node (lf 40134926082057) (lf 3440955) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 118211393151171) (lf 8634112179769926238370)) (node (node (lf 1677910035) (lf 3391851) (lf 1677910035) (lf 1677910035)) (lf 97318524526761) (lf 14027432133) (lf 9150634525732254580904)) (node (node (lf 6241361941) (lf 138549740404776) (lf 6241361941) (lf 6241361941)) (lf 105016045559979) (lf 990910679573217476) (lf 1153052362061512880)) (node (node (lf 55528894275619) (lf 128658162139236) (lf 55528894275619) (lf 55528894275619)) (lf 4228358193) (lf 999919527894007962) (lf 3514795))) (node (node (node (lf 1695903) (lf 3457353) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 119310502125765) (lf 61029942616103)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 13893198023) (lf 8389484645)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 8389107771) (lf 122610110881991) (lf 141303956185305)) (node (lf 125906229502117) (lf 13624729795) (lf 139103053717661) (lf 3326223))) (node (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (lf 11611234469) (lf 7969930299079227113608) (lf 1071983720075411622)) (node (node (lf 7969822190145161576596) (lf 3359103) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 5704933443) (lf 69826438291503)) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 136903762026697) (lf 140754468700348)) (node (lf 127004935774371) (lf 112713432342723) (lf 122610245099727) (lf 3277089))) (node (node (node (lf 10182981046451145187346) (lf 3514795) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449600047) (lf 129206509461699) (lf 16712016103)) (node (node (lf 120407194820755) (lf 126454038577176) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 14698569875) (lf 140203773485231)) (node (node (lf 3422871587) (lf 128657222615126) (lf 3422871587) (lf 3422871587)) (lf 8523341871) (lf 12765561280206010400794) (lf 17249067261)) (node (lf 97318121824421) (lf 47833655337027) (lf 6778806307) (lf 3178801)))) (node (node (node (node (lf 13423018121) (lf 3408193) (lf 13423018121) (lf 13423018121)) (lf 58827831861283) (lf 963883583378350274) (lf 13134550210374361710628)) (node (node (lf 5838659603) (lf 3342701) (lf 5838659603) (lf 5838659603)) (lf 97318457409704) (lf 1695823) (lf 7181459499)) (node (node (lf 12684861595) (lf 116560312827956) (lf 12684861595) (lf 12684861595)) (lf 105015911276715) (lf 990909030104334484) (lf 679987)) (node (node (lf 55528894341157) (lf 128658296356966) (lf 55528894341157) (lf 55528894341157)) (lf 175926021586976) (lf 51133398294557) (lf 3227913))) (node (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 114912455614601) (lf 13208364209916567371846)) (node (node (lf 1261025489527685140) (lf 3449251) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 837768498751226002) (lf 16040714439) (lf 8389484589)) (node (node (lf 4228112407) (lf 126456320278586) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 122609976533143) (lf 140754200363224)) (node (lf 1026919682631049378) (lf 15235375299) (lf 1135028616763637916) (lf 3227927))) (node (node (node (lf 12013756563) (lf 3539287) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 5839151123) (lf 17114718443)) (node (node (lf 2214846489) (lf 119860995244116) (lf 2214846489) (lf 2214846489)) (lf 851282596235411612) (lf 1117012018962530504) (lf 210015244632126)) (node (lf 126455112851618) (lf 125907840311491) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 99516339626131) (lf 3375461) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 139648178307096) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458792) (lf 46734814781461) (lf 17248936169)) (node (node (lf 11476967587) (lf 1785946) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 122610379350171) (lf 3162371)) (node (lf 101716705222821) (lf 56630687899719) (lf 7181459523) (lf 3424565))))) (node (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (lf 128104447385737) (lf 12027736550504854519879) (lf 15369789635)) (node (node (lf 117110136316053) (lf 3539301) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 6241787981) (lf 136904835899593)) (node (node (lf 1946378261) (lf 117659019165736) (lf 1946378261) (lf 1946378261)) (lf 94902964506261946789871642) (lf 1531274456545656852) (lf 17248886993)) (node (node (lf 15235080355) (lf 1867876) (lf 15235080355) (lf 15235080355)) (lf 140200551866543) (lf 122610245066907) (lf 3260675))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 1646665) (lf 127558718603460)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 6375989319) (lf 131407411765419)) (node (node (lf 12684861589) (lf 126455917625396) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 52232641372183) (lf 15168323762)) (node (node (lf 125905424130211) (lf 138554169589866) (lf 125905424130211) (lf 125905424130211)) (lf 5033746499) (lf 12839352759550854397980) (lf 3293453))) (node (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (lf 368683) (lf 128107132035269) (lf 128108608643271)) (node (node (lf 101715094462601) (lf 3219847) (lf 101715094462601) (lf 101715094462601)) (lf 1387137825643986964) (lf 14027448525) (lf 1957999)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 999917328870719638) (lf 2072701)) (node (lf 3154452519) (lf 55530236715075) (lf 52232909938719) (lf 3162395))) (node (node (node (lf 46730922074131) (lf 3178845) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 12175328519692063703115) (lf 66527500738601)) (node (node (lf 10404368998033204142098) (lf 102264782405656) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3422871575) (lf 14698586323) (lf 16040911023)) (node (node (lf 10805805208) (lf 136353669906516) (lf 10805805208) (lf 10805805208)) (lf 1564735) (lf 1794139) (lf 140203773386943)) (node (lf 22542605918217) (lf 125908377247941) (lf 1144036915530088606) (lf 3408169)))) (node (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 118211393167559) (lf 15504007331)) (node (node (lf 954862087519248530) (lf 3457383) (lf 954862087519248530) (lf 954862087519248530)) (lf 3288719401) (lf 14027432139) (lf 16712016041)) (node (node (lf 4093911069) (lf 126455112319016) (lf 4093911069) (lf 4093911069)) (lf 11584825526706189451290) (lf 121510599237781) (lf 140753462165680)) (node (node (lf 1351717) (lf 2064508) (lf 1351717) (lf 1351717)) (lf 139650796044446) (lf 999920078253867162) (lf 3416479))) (node (node (node (lf 647199) (lf 3375433) (lf 647199) (lf 647199)) (lf 129204361715875) (lf 12101532530700077023240) (lf 125909249589412)) (node (node (lf 117658348617879) (lf 3473779) (lf 117658348617879) (lf 117658348617879)) (lf 3959840803) (lf 14027448519) (lf 130857655943338)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 1540282755446259734) (lf 3080313)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 139103053766861) (lf 3244303))) (node (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (lf 368677) (lf 128106595131529) (lf 1071984270166999206)) (node (node (lf 119309428007061) (lf 3441021) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740181) (lf 1728595) (lf 69826438324303)) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 136903762043081) (lf 17181941980)) (node (lf 6912598055) (lf 55531042054213) (lf 69825364418591) (lf 3408159))) (node (node (node (lf 46732801155093) (lf 3211615) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 129206375243971) (lf 136904835916005)) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (lf 170427658059798) (lf 14430134467) (lf 131407411994831)) (node (node (lf 3422855203) (lf 1753174) (lf 3422855203) (lf 3422855203)) (lf 516143) (lf 12765570287955625001034) (lf 1153061708313116862)) (node (lf 10920940888539839889416) (lf 1026937276964839618) (lf 6913040483) (lf 3195179)))) (node (node (node (node (lf 145140366901257) (lf 3522875) (lf 145140366901257) (lf 145140366901257)) (lf 8560118009301034107016) (lf 127007486173379) (lf 1876069)) (node (node (lf 2080579607) (lf 3178861) (lf 2080579607) (lf 2080579607)) (lf 11879702701) (lf 14832771277) (lf 1925227)) (node (node (lf 6241624093) (lf 139649252048936) (lf 6241624093) (lf 6241624093)) (lf 105016045559963) (lf 8117540287063797563540) (lf 140753059315888)) (node (node (lf 29140078370853) (lf 136354743648356) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 1810525) (lf 3547567))) (node (node (node (lf 1695919) (lf 3490121) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 128106595147973) (lf 61029808365639)) (node (node (lf 13745439023113) (lf 3375481) (lf 13745439023113) (lf 13745439023113)) (lf 12148170899) (lf 14966972619) (lf 7181475917)) (node (node (lf 2080595991) (lf 119859250413626) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 122610110881943) (lf 141303956185273)) (node (lf 810742502202319010) (lf 14161600707) (lf 1135028616763703500) (lf 3178773))) (node (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 5704933395) (lf 13503516619794991923246)) (node (node (lf 14966841503) (lf 138551887888456) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 119311307448473) (lf 2089087)) (node (lf 127005338443943) (lf 117111478853827) (lf 140202699612375) (lf 3359011))) (node (node (node (lf 86321931657363) (lf 3260771) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 129207314800843) (lf 15638257865)) (node (node (lf 120409073901723) (lf 128653061865496) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 1744981) (lf 140203773452495)) (node (node (lf 6644097059) (lf 136353804124246) (lf 6644097059) (lf 6644097059)) (lf 8523341855) (lf 12765570287405265141786) (lf 17249067257)) (node (lf 128104447402149) (lf 56629748359235) (lf 7181492323) (lf 3309873)))) (node (node (node (node (lf 13423149193) (lf 3440961) (lf 13423149193) (lf 13423149193)) (lf 10994520702001000833058) (lf 1035941177416278210) (lf 128108474425541)) (node (node (lf 5838725143) (lf 3162479) (lf 5838725143) (lf 5838725143)) (lf 1466419) (lf 5436465223) (lf 61030076801067)) (node (node (lf 14832345243) (lf 117659824472116) (lf 14832345243) (lf 14832345243)) (lf 105015911276699) (lf 990910679573102740) (lf 203416228479026)) (node (node (lf 10773132750418941878306) (lf 136354877866086) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 175925887369248) (lf 68725718605901) (lf 3178765))) (node (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 128107668906183) (lf 13208364209916567371814)) (node (node (lf 1261021641035644936) (lf 3473785) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1482805) (lf 16040845519) (lf 8389435469)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 999917878962176198) (lf 140754200363192)) (node (lf 1026919682631073957) (lf 8338874188302428700867) (lf 1135028616360984732) (lf 3375385))) (node (node (node (lf 14161240211) (lf 3359067) (lf 14161240211) (lf 14161240211)) (lf 846773498580123812) (lf 1663051) (lf 66527500755017)) (node (node (lf 50031738724379) (lf 3506559) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571348) (lf 6107586627) (lf 16040943823)) (node (node (lf 2214830105) (lf 1736788) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913260) (lf 977398781112287384) (lf 210015244501054)) (node (lf 126455515512999) (lf 125908377182403) (lf 140202699579599) (lf 3309861))) (node (node (node (lf 117108525670547) (lf 3391845) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 1053962173398221003) (lf 128108608430249)) (node (node (lf 981886983952629915) (lf 98967321215016) (lf 981886983952629915) (lf 981886983952629915)) (lf 136351858458776) (lf 1531274456545771588) (lf 16040927441)) (node (node (lf 12013838499) (lf 125358956118106) (lf 12013838499) (lf 12013838499)) (lf 69823216705583) (lf 121510733439179) (lf 3187075)) (node (lf 97318121808009) (lf 56630151012419) (lf 7181459491) (lf 3473717))))) (node (node (node (node (node (lf 141841429446674) (lf 3424567) (lf 141841429446674) (lf 141841429446674)) (lf 128105521225897) (lf 113812943986883) (lf 15369789603)) (node (node (lf 117110136348821) (lf 3359079) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 6241755205) (lf 136904835899561)) (node (node (lf 4093878299) (lf 119858042454056) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 119311307530389) (lf 17248886961)) (node (node (lf 12013887651) (lf 1884262) (lf 12013887651) (lf 12013887651)) (lf 140200551866527) (lf 122610245001371) (lf 3293443))) (node (node (node (lf 1679533) (lf 3211591) (lf 1679533) (lf 1679533)) (lf 129204227498147) (lf 40136939708425) (lf 127558718603428)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 483379) (lf 7449731143) (lf 129207851638955)) (node (node (lf 14832345237) (lf 128654940913716) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 1540282755446358086) (lf 2039929)) (node (node (lf 99517413499043) (lf 139653681234026) (lf 99517413499043) (lf 99517413499043)) (lf 6644359235) (lf 121510733455565) (lf 3326221))) (node (node (node (lf 5570224147) (lf 3391829) (lf 5570224147) (lf 5570224147)) (lf 3288703013) (lf 114912455598217) (lf 128108608643239)) (node (node (lf 119309428007063) (lf 3375485) (lf 119309428007063) (lf 119309428007063)) (lf 1387141674136010772) (lf 14027448521) (lf 69826438324327)) (node (node (lf 12819112095) (lf 117661166649416) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 119311441764553) (lf 8389369917)) (node (lf 56628003282983) (lf 46734412128323) (lf 69825364451407) (lf 3195163))) (node (node (node (lf 46732801122323) (lf 3277149) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 120410416455883) (lf 57731139051561)) (node (node (lf 102815008792731) (lf 109961363914776) (lf 102815008792731) (lf 102815008792731)) (lf 4228177943) (lf 14295916739) (lf 17114718415)) (node (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 516155) (lf 52233044189211) (lf 140754603065566)) (node (lf 26940786647049) (lf 954875284611965122) (lf 1144036915530023070) (lf 3424553)))) (node (node (node (node (lf 13020446866) (lf 3359035) (lf 13020446866) (lf 13020446866)) (lf 8560081976655523119240) (lf 127007486189767) (lf 15772442819)) (node (node (lf 954862087519273109) (lf 3506535) (lf 954862087519273109) (lf 954862087519273109)) (lf 3288703017) (lf 13758980293) (lf 15638012073)) (node (node (lf 6241394717) (lf 128654135607336) (lf 6241394717) (lf 6241394717)) (lf 11584834533905444192282) (lf 119311307415701) (lf 130857454665904)) (node (node (lf 29139809902627) (lf 2080894) (lf 29139809902627) (lf 29139809902627)) (lf 139650795946142) (lf 999920078253801626) (lf 3449251))) (node (node (node (lf 148439304618014) (lf 3408201) (lf 148439304618014) (lf 148439304618014)) (lf 129205167055019) (lf 12101532530700077006856) (lf 127558718357668)) (node (node (lf 117658348609682) (lf 3506547) (lf 117658348609682) (lf 117658348609682)) (lf 3959840787) (lf 14966989007) (lf 129207784521898)) (node (node (lf 2214846491) (lf 109963645616186) (lf 2214846491) (lf 2214846491)) (lf 4094124085) (lf 12617996332616565440534) (lf 25233924200)) (node (lf 125905692598437) (lf 13624713411) (lf 139103053766813) (lf 3260687))) (node (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (lf 499757) (lf 119311039013001) (lf 1044962122311188646)) (node (node (lf 6789122479188201341064) (lf 3506557) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995749) (lf 5839167571) (lf 69826438324271)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 119311441666201) (lf 17181941948)) (node (lf 10847144907794660253730) (lf 55531042086981) (lf 12913148743045081579550) (lf 3178785))) (node (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 120409073885339) (lf 1245208) (lf 120409073885339) (lf 120409073885339)) (lf 170428463366166) (lf 14430134419) (lf 131407411994799)) (node (node (lf 6644080675) (lf 125358687682646) (lf 6644080675) (lf 6644080675)) (lf 516127) (lf 12765570287955625000986) (lf 140203706269886)) (node (lf 10920940892388331929608) (lf 1026937276964864197) (lf 7181475939) (lf 3260715)))) (node (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 127008023044291) (lf 6778806341)) (node (node (lf 47830836387863) (lf 3195245) (lf 47830836387863) (lf 47830836387863)) (lf 11879702697) (lf 14832738501) (lf 7449960491)) (node (node (lf 10805813403) (lf 102266661453876) (lf 10805813403) (lf 10805813403)) (lf 103916399648923) (lf 990910679573217428) (lf 811091)) (node (node (lf 55528357437477) (lf 138553766936676) (lf 55528357437477) (lf 55528357437477)) (lf 175926021685296) (lf 51133398294605) (lf 3383707))) (node (node (node (lf 13825851550) (lf 3162443) (lf 13825851550) (lf 13825851550)) (lf 1053944579064430763) (lf 110514274869385) (lf 61029808365607)) (node (node (lf 18143619768329) (lf 3408249) (lf 18143619768329) (lf 18143619768329)) (lf 12550824099) (lf 16040714443) (lf 7181475885)) (node (node (lf 4228112411) (lf 1523770) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 119311441649815) (lf 141303956054201)) (node (lf 1026915284316102818) (lf 15235342531) (lf 995415378645057692) (lf 3227925))) (node (node (node (lf 12013723795) (lf 3473751) (lf 12013723795) (lf 12013723795)) (lf 11879686309) (lf 8560262138234951729288) (lf 66527500755045)) (node (node (lf 7969822190145161576584) (lf 3408255) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 6107619411) (lf 13503584176538449985582)) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 136903762026649) (lf 69826438225983)) (node (lf 127005338427555) (lf 125907571876035) (lf 122610245099679) (lf 3457315))) (node (node (node (lf 99516071190675) (lf 3309923) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 129207314768067) (lf 15638257833)) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 87650737709102135901454371) (lf 138552827412566) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 122610379350227) (lf 17249050873)) (node (lf 101716705222823) (lf 47834058006599) (lf 6913024067) (lf 3375413)))) (node (node (node (node (lf 368669) (lf 3522881) (lf 368669) (lf 368669)) (lf 10994736874783114616866) (lf 1035945575462789314) (lf 128108474425509)) (node (node (lf 10256777031044749778962) (lf 3211631) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 434227) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 10805813397) (lf 119858847760436) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 1761367) (lf 1859795)) (node (node (lf 10773348923201055662114) (lf 138553901154406) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1597507) (lf 68725718605853) (lf 3195149))) (node (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (lf 3288703019) (lf 119310502125705) (lf 13208337187768711561254)) (node (node (lf 1261025489527685128) (lf 3506553) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661834773) (lf 8781650092566125297862) (lf 8389435437)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (lf 4094074925) (lf 999917878962176150) (lf 140754200232120)) (node (lf 1368103) (lf 1613893) (lf 1826911) (lf 3408153))) (node (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 58829979607107) (lf 66527500754985)) (node (node (lf 50031738740763) (lf 3539327) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 6107586579) (lf 16040943791)) (node (node (lf 1297054836638056472) (lf 125358553464916) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1135011022429913244) (lf 1117012018962530456) (lf 1720444884026638398)) (node (lf 126455515504802) (lf 117111747322053) (lf 140202699579551) (lf 3162407))) (node (node (node (lf 117110136283283) (lf 3424613) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 1679437) (lf 16712016101)) (node (node (lf 981886983818403986) (lf 102265856147496) (lf 981886983818403986) (lf 981886983818403986)) (lf 136351858360472) (lf 1531274456545771540) (lf 16040927409)) (node (node (lf 15235063971) (lf 126458467762266) (lf 15235063971) (lf 15235063971)) (lf 69823216705567) (lf 121510733439131) (lf 3195139)) (node (lf 128104984289445) (lf 56630687883331) (lf 106993846205060452603936802) (lf 3506485))))) (node (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (lf 128105521160329) (lf 118210990497987) (lf 15772475619)) (node (node (lf 810733705035423890) (lf 3408231) (lf 810733705035423890) (lf 810733705035423890)) (lf 8781505959783715651750) (lf 630853) (lf 128108474212521)) (node (node (lf 6241361947) (lf 1376296) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051482) (lf 121510330785941) (lf 15638077617)) (node (node (lf 15235113123) (lf 1917034) (lf 15235113123) (lf 15235113123)) (lf 105015844126878) (lf 120410684874907) (lf 3326211))) (node (node (node (lf 13691617436) (lf 3227975) (lf 13691617436) (lf 13691617436)) (lf 129205167038635) (lf 12101532530700077023300) (lf 1044961022799544484)) (node (node (lf 86871620378770) (lf 3391859) (lf 86871620378770) (lf 86871620378770)) (lf 417827) (lf 7449862223) (lf 130857656139978)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 1540282755446358038) (lf 25233924200)) (node (node (lf 125905692565667) (lf 138555109113976) (lf 125905692565667) (lf 125905692565667)) (lf 6644392003) (lf 139103053766869) (lf 3162383))) (node (node (node (lf 3422773267) (lf 3424597) (lf 3422773267) (lf 3422773267)) (lf 401453) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 119307817394325) (lf 3391869) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447603) (lf 14027432137) (lf 61030076833871)) (node (node (lf 14966595743) (lf 119860189937736) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 136903762043093) (lf 208915598639164)) (node (lf 6912548903) (lf 55531042021443) (lf 69825364451359) (lf 3244315))) (node (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 129206509478091) (lf 66527500509225)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (lf 170428463464486) (lf 14295916691) (lf 17114718383)) (node (node (lf 2617548835) (lf 139652204838996) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 51133398278171) (lf 140754603065534)) (node (lf 57727649128485) (lf 1026932878649893058) (lf 1144036915261587614) (lf 3457321)))) (node (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 127008023060679) (lf 15772442787)) (node (node (lf 1237015) (lf 3539303) (lf 1237015) (lf 1237015)) (lf 1369121227842879528) (lf 14832738507) (lf 136904835670185)) (node (node (lf 4093878293) (lf 136350717116456) (lf 4093878293) (lf 4093878293)) (lf 105016045559987) (lf 121510330671253) (lf 140753461969072)) (node (node (lf 55528088969251) (lf 126459138850916) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196232862) (lf 990912328639266970) (lf 3482023))) (node (node (node (lf 1433759) (lf 3424585) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 114912455614661) (lf 1892455)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 16040730831) (lf 1071985919098699946)) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 119311441748167) (lf 25233924200)) (node (lf 125906229469349) (lf 15235326147) (lf 139103053717709) (lf 3293455))) (node (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (lf 11879686315) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 6107603027) (lf 69826438291535)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 136903762043033) (lf 16980345020)) (node (lf 96218610196643) (lf 11953940561512800755778) (lf 12913288357382577569822) (lf 3211553))) (node (node (node (lf 10182836931263069331474) (lf 3342687) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468967) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 102815008776339) (lf 125354526933016) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 14698569923) (lf 140203773485263)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (lf 1040447) (lf 12765570287955624935450) (lf 141304359002361)) (node (lf 10920940892388331913224) (lf 1630279) (lf 6778806339) (lf 3309867)))) (node (node (node (node (lf 11275534473) (lf 3375425) (lf 11275534473) (lf 11275534473)) (lf 58827831894059) (lf 127008023109831) (lf 6778806309)) (node (node (lf 5838675991) (lf 3309933) (lf 5838675991) (lf 5838675991)) (lf 11879686313) (lf 990906280989769924) (lf 7181459531)) (node (node (lf 10537361557) (lf 109963242962996) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 972894631594852500) (lf 811059)) (node (node (lf 55528894308389) (lf 139653278580836) (lf 55528894308389) (lf 55528894308389)) (lf 175926021685280) (lf 68725718605909) (lf 3178761))) (node (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 119311039013063) (lf 61029808136231)) (node (node (lf 18143619751945) (lf 3424633) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 14966972615) (lf 8389484621)) (node (node (lf 6375596059) (lf 125356808634426) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 122609976631495) (lf 136904835801273)) (node (lf 1026919682362613922) (lf 14161633475) (lf 1135028616763703452) (lf 3277077))) (node (node (node (lf 14161207443) (lf 3490135) (lf 14161207443) (lf 14161207443)) (lf 12685025453) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 7969822190145161560200) (lf 3441023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 5839151171) (lf 16040943847)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 136903761928345) (lf 210015244632158)) (node (lf 95668787273890) (lf 117111747289283) (lf 140202699612367) (lf 3178789))) (node (node (node (lf 117108257235091) (lf 3342691) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 981897982156300482) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 138548666662936) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716906541208) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 11208532131) (lf 139652339056726) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 122610379350219) (lf 141304291885304)) (node (lf 97318121824393) (lf 56630151028807) (lf 6913024035) (lf 3391797)))) (node (node (node (node (lf 147339658756124) (lf 3547567) (lf 147339658756124) (lf 147339658756124)) (lf 102816082665643) (lf 1035945575865450695) (lf 125909316706469)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 6375989323) (lf 131407411962059)) (node (node (lf 12684894365) (lf 1474612) (lf 12684894365) (lf 12684894365)) (lf 102816351084699) (lf 52232641470535) (lf 1859763)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 68725718556749) (lf 3244301))) (node (node (node (lf 5570207763) (lf 3342673) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 128106595147913) (lf 13208364209916567142438)) (node (node (lf 1261025489527668744) (lf 3539321) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 1712209) (lf 1639368545190641708)) (node (node (lf 86441664369572614550798358) (lf 138550948364346) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094074909) (lf 972895731106496662) (lf 136904768684216)) (node (lf 2751782947) (lf 42336097181763) (lf 52232909938767) (lf 3490073))) (node (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 12175256455500821782594) (lf 57731273269289)) (node (node (lf 50031738707987) (lf 92369177608216) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 102157552558725185994768402) (lf 17114718439)) (node (node (lf 10805821596) (lf 126458065109076) (lf 10805821596) (lf 10805821596)) (lf 1135011022429847708) (lf 1117012018962432152) (lf 141304358887647)) (node (lf 1384489) (lf 125907840344261) (lf 1144036915530088654) (lf 3309863))) (node (node (node (lf 99516339658901) (lf 3457381) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 630859) (lf 15638241481)) (node (node (lf 1286173) (lf 109962437656616) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 1531270608053633044) (lf 17248936145)) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 121510733373595) (lf 3219847)) (node (lf 101716168319113) (lf 56630687948871) (lf 15504023779) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20725dcc3f9176f1b1431c4bb58f2a22945c74bb3854a0ba25d8c6550e4d2ebe1fc863c975b194c3934bab8d8a18ea5d4c6630e4d2e9e2c98518974b0b9c0f083949747135c3bc4ba1812e2e7e1b282e8973b071c31e4b9b89a2134c4ed4b998e5a2e5e4ea82e8972b19c43ba873a9727200446987ba97231dd43a54b8f854a1c6a5c6c5a70e951df6461877c8f3b1e740164b8b87de14a25c4c0970a512e1e04b82ea8d3b0a74174445f8d3a11fc22f4a498d8a2ca2442ca4911092e1603382c0958f01ac5634b83865a0e5a5c0c29f065a0afa3cdc79b003d2dfe1a08ac096fb2ae43954b7b899a2de603584fc8ef70a8c3bcc77b0ef12dde1fc852496eb0d043a34b7380d60b025b8c02d0da61ebc43688a0906b230441a435d875a12341f5435b86ba00841ad4b6f89c6162a5b6c8c516d71e5446889ca96d301540534b678922188a5b2c6e303aa192a51aca3508ed2cee20b8b3a96c712541f24b61801610545afc64916bb193437181d696b725242a5896a96b312541f54b578dc61c425aac5ff0c512d4e5a9894d0cca242a5a9c6570cb223fa5a8c53d086e150a4f1c5ad13c52d3e2068648956315245584b4d8dbe1c225a5c6730c952d262de8b1a968f068c5a2c6050c492d0e45a87289683235c59fc78d0e4d2cf6451883096771b843244b398bfe188a59bc1a90c492cd63258b3386ca2cc60de82e6965f2a1c45a4b2d90961e46394879111792cae12c802696530dbc3ac4b278bd206f43254b2585e61cf2591c2f30e752c86303864894b3296431c4b1f94f6231258ec32b0e991fde36c8a248f171e2c3fb8a4296370dbc3ad4b1994aa1492429c8b910a52c5e4f88524962b234c4274a9f835e2a7a589c3550e992c461fc8638961f18043914b0d835e1a04585c6010c4921a646088688f6321bc3c4c02d0f121ec2584c337060d2c1e38f86a8960b0eac20d4b038d9e1d5a580c34f0e9d2bfe07a83288fd31e4c3f447e591721f9257ec8d10f2a21e430c4afb951e28ea57cc02707c618aa4dfc9bf0ff1296652c888c95ef26fc4234af58bd618e2579c5eb0c792bc62ed8aef8de61d92576c40f0c912a763b38a9d0ed12bae140803495d3212c3a38791119927a64f488d095cf23243fb4ae58cb61cb243dc8c910f51efe43887be95c71a2439c4ae187ba144256fc80111a6205a3c6c78d116d1f0e46087c295bb1a3c5424adb82a60e3256cc75b094e1d6256bc2af06451ea601680e30f521f1646187c495ab2b443fa4ad38a4a12943ab4ad18f2a23443ad4acf869e0c8a566c2d70c552b2e0d786870c492b261f18026958f133427f47fb86621d1a3f3c7fb03d61e3e3c787e6958b1c6c3fa88d311492b0e36f876695832aec3954abf8b5e1d2a55ec72d15771d1c55cc8b5156f23244634ab58a8e1cfa559c6710e712ac6270853e955f274c3fa4aad8d162a12555c78b110d2aa62de853c9497292c0f54aa78baa150a552c34f0e992a8e0d7862495430cb418247ff8f261ffa54fc6810c492a762ee8a998dce00d2422ca9910892a6e3fb8a998f162a5e45a872a952b1cb445a88c90fee0b0a549c79110952a461f7853e951f13fc43fc87f11462122546c84b151721c43fe4a89905a2a1e4648844950b0bc439f4a8393f61fea540c3e10c5929fe3ac8a7d916629ee46988d094f31cbc53bc63914eb28fc4594a738c3229c6509872c94df1c7c16c4a6d8ba6150a535c3f70c7129a62f5861894cf1d64532c8d114c71e54530c8b30e55297e182880d8f2a203252ec40f1499292e52587e694b719ac39c4a59885220ce3c8883294af0ffc29284a70c71295642988b911ad209e458882694a717cc38d4a5189aa16fc1ff8524949f17fc4d74a4d89c2151429f4a4b8f1e22ec3964a498f2a22cc3964a478e5a284650887f6948b103c33b854b0c9a1c7429f47ed8f92227c3f64a43853e0cdc15f4a41853a071c161863d0fea28fe4698884947b12540134a3b8796186251cc1270b72123c3564a37899e1c6a51ac48f0e9528ce27085470a7928c614e88d111ae1e543c687f5102e2014160839701620ba2517c4b9144d28b611786ae9457074433c864c94531b5c3574a27850a00d2512c7730ec9288e11483288fc3234c3f04a218a4e287e04b88ec943b1c8418a858a9437087c1924a19870a0e0c01a4a178c0a1c8a50ac6e50ee21d92509c87b1423232445a4a0f813602644e24a0d91da01ac48f4a0b85ce18ec504c8071117228c4454a0780be13f2502c0550e45280e1c285dd0ed92806093832293ff0c8c0a9858a93fb03d42c549fb8f1e21fa4fcc09705d127de1e584fa93eb071c17349f391da155c4a449f193d2213a4f7c78b0fee0b024f6c78b108a13f24f5c06509f927a63ca884293cf18ac3118685036527963ca884f0a492766002819913b1278e2d580268f3b1ea43bfc01f0efe1e724f0c1d3050d1de63bc800493bf183423a86ac93bb01b44edc00513b3007c3bc88c10f35275e17389d59166274e469880093a31e9c460883c939f0d443a749cd88e6175c2c449cb86f21d624e4c40f0a75271e23783ba938b07240e589c3800a00b43be88c30f5127063d4802c937f1e3446549bd914a234c45949bb875e0eb435349b989d613b400649b783a219324dac18b0c5526ce1ed862a9363068416e49af87c2188a4d6c0830a2d) (q (ReplayFast.packedGroup 6 0x25c4734cef94aa2f1a676c60319a933ae2ab873e99d309441904ce78d622582672c1c90bee18ea671c3df0c59189e0d1862699c31b143ab49d193a200b266fc22706493376117832099b7101c29f4cd9855e0c8266bc32b03160afa66ac3d50c45334e203853a99a3174c3b64cc7998e18e2667c6850e75333623883ba999713143864cc989aa2562663c7150a513316263870c9987235c3ab4cc187be188a65fc6070d5132f613d86a8980b016c6024cbb854a0de4183438b829e054c5194389871600bc1c44cb98cb60fe43938bd30a5531b61c085cb0eb531a638b8c690eb122266368888996f106425584b90e1932d613f82329967284415f4cab8b6216bc01341ff840207fc22c4ca9804600941ac4c9f8caa1ca453a863c992f0b7416c81230111314e198893a971f0a94555c36505cd2a763458bc2941732a43b98a9d141609dc373877319522b8c64b870e946f229c38d4a0b995228641b18c9f19661dcc57180350bba053c3b287f70d86325c51b84eb083615042a78b8f18a62aac329867d131e264449b8909054a071c2f98a0a95571dcc64f8aab18a71c74345873b05e224844dc8bfb834618925c7c773193e2e3c345873b05e2247a5c7cca9006a17743fb8cb31922053c3b98ae3146e1d943618a3314320d8c5a98b8f125e257c48082a5038e282a5c7c77315c632cc6558ca9006a17743b287f717762a245a981db19221c84265871d0d862ef409385b5004a26e411a8189031621fc1e5894d125a23fc0e38bfb171d2aae39d82f7177a1c4c1aa82989513164c5dd4a378ee617743b286c3029e28cc3fb8ca914320d8c6558cb315c6314c29e85430a9e0fbc582841b076a1c8c14d8bbd059a0b1c653873b0ca61a2c65b874b0b2632445448cb5120a240431c8aab146d29660088a589513257c4be894d11e2242c26783cb002213ec5448428996f263c4a58991121217cc32f8cb5838e322431c4cab99521dcc2e984e90ed21d943fb86e7006a052c0a7858b0b22150c2d58caa996732a43b986df18b62acc33887670bba14c4658caeb0c9d327e6548773177a327c64a8caf8dce32b61c187669953176c50a49f7899e27da571c54b15c5327e64f86e70dca1b643b98bbb1952174c27485ab0ed200d40a5814f0b22150c655c3b108f132a65dd81270ee6327c37286e71952009401a85dd0ed2053c51985b499532eec09382bb06b1329e33e862c994b095c1ac4c9f8ee61d943b385dd193e328e1c38ca184ee1c2a64fc7730ece1d942ed85dd0d12325c64ec387193709dc3874c9989c2151c28a4c978992124c3a54c95806a28642ee87689927053c2a14c5398a6150a1dbc58b0b1a0edc23c4c918bd617b44cc4bdf971e2f7c5e347a791821e9a647c3ad08f125fe4bf8551128d323638d8bdf0a49226e460889a99170a7c15f487f89f621fc30c4c8994120b9a643c76f0ec932163b98738990715ec3914c81845e1ab263fc6d70c91211e45c884698fb11d4353487d917221f2634cc6911b131ee352859098e70a746398b74980717ac32c8c02905f22e441749c98a8a272263cc6f90d4d31de3618b2898eb17cc3628bfc98e7232c40282e89017207c4054a7794ee2ec2638c6c318df0dbc5334c6d9172235c3ac4c6b8c02188a53bc5eb14ed31a6445863898cf023c2a14bbf8012014c5df4c658d4a0ca2631c05901ed31860048415014e150a62fc4e90e4531761a082c0916f1c9c45b88b911ae2ca262dc77118b31b7c3b24c5787f2149431c888b10a931565a0875a98a7106c004800b076a314615c8722989f235c58d4c4d97ea1d5a625c1d10c95231e39488b51192231c5ba4c4986562aea623c36f0d3920c645d8011114620c42144c45855e2c3a621cab90ff531065f3872e987f116c3534c3d855e1c8a61dc2b30e4530e633f89ae986f22e445b872a9517138429d484b90962a2c1604c358cc20f2c596cb2d09f50b96172863e98671c5c1734c3185d2283c17347ab8f5600b2617c3f914f12ae655c8726985b17fc615c6690c4530a61a78bbc939313844e44c27801203d45df4c258db21db2611c72108ea164418f89de98431c7c3534c1f89961c8a60ec3370e8d306e27187228fc31c6c0f587e111493066361870e973b17ac5ce4c178106035a60acb1f0e8d304e5a08756982317cc31c4a2d8c1e28b2548c08f1521303e14e82be980f017c6034c0d963a0afa605c07d05bd302617c808305f9301e1de8516980b2f843914c03832e1862350c6a106512c962a78b249803152c39f4bff80d60b0a5fec1c70c7527a64f48b1a8f2b1e54452829d0e352fee31d8aab9556229a5fcc2e717ef235c402c8b910092fd646b8bf3917222225f8c197057e2a0c51d4bef908a13f25f6c6070d4d2fae2de8be98e562f9e45988d18f2a234458d4be5865a0c1a5f1c85710e220225f0c007001218425efc8511192229a4f8c4cd07f20f2c29289f109f52f761958746962f2c5c5e04bdb963a0b025ecc4cd17952f5e266852714c7298c4274bd585e6035a5e9cb1511652f46333872c979f13345e34bcd853a0b023c8c79110ad2f2e0358bc11086025c3ca884f0a4d2f2626684fa978f025c2934a718cc229c451d4bc586561d3a5e1c2f10e752f0626684fc937b1c6c4de872c977f11e42c84bbd8ee21d325ddc7710e9520761cb87938f26) (ReplayFast.packedGroup 6 0x26120bac9891292199c39488b511762b9c0ba8dbd13092dae5b588b29b9b1b144e54dcb8cba1ca445a8175117537262fc8dc789b621720bac88b053e17cc42e84dd09b6370c31d86c90f561e0410c818d02e9370e0e281c1138535b66b6898c9b7b19a46d64daf83162e026bdc6c5182535b66db87ad1ada24444d38daf0bfe35ec6a088d70f1a1ca43338dc312a535ee3298d7b0e5135b66b68dbd1a82235c46e87f917e61e343c9872b121e0da41968dc7065a0da44878ba513420e5464581e1175536f66de83690eb6235c46e87f90f1a1e4c6e48dad8bfe0cb46d64dc9865a242c6dd8dc7970237160f383949b87272452e8aed097605442f24dc1877a188a6dfcb67099136f632983690eb6235c3c686691b771ca44cd43338666064e0c982be9b6f1eb42a38da18cfa1ce26c5c88b11b2272a5d2cba51b0732ac3a54ba58c021d3412c82530c561aa435683db096a28d23d6cd8b0f5a262c5d2898c9adb35b44934ba59ad62e946c149e593ca22ca5d2c98d12d619f448f829f1b6e35ac5d284d5130e36844c285ff1a82235c40288530a4a0fbc32681bd1b730de46b44ba5974a24126dbc6010e961d3431184951b6b049c2da4db383ae36c60bb86249b4f29543ab47ad9b16369c3d64daf933a36ae6a08379038e36aa6d3cda7131936b6645818b0c49369e6d3891e9b572fdc6b44da9838e35a26d3cd6b053e25e44b584d506d20cb43ad88d70ff21f5464585e90316369633e86249b470de41744da18be61b1442e88d50ead367e25c84189b3b12fc36187089b3717fc33586488f5b362c48f86131ad60a7c6cd89a9122625dc4c084d50e5622d44598ae710ba2c542f485250a4e0e941968b810582062c0c680390f0a18946ce87ad07f218ac1f089549b3b17cc334899e9b3735ac6c1cd831a81366633686229b2f13941ed83ba9af735ec4594d95895613226c5cd6b1b1624244908997174b0a7c6a088d711ba1fe4402879306d20cb45d28c8a9b272a6c44f4d8b9ad6362a6c8c6710e75363e06f89da9b1b19dc39c4d8b931a241c56a891e981b2b9c6064d89853a21726c3c7d314c13616152885c9b07235c3c68d369b030a7c42e4d7f8eb626326b8cd7101c135f61e384009af729ec6a047b98f721eaa6bcc85d11a935de2c9874a9aeb0a7c38d87ff113d35ce1e684fa95ab0da456a889e9ae31f144e04d6f89aa149a6b6ca651a81227e196889e9ad726344bc85c112d535a615282e69acf08843554d658a2e0eac29f4d638bb6177401a4d61895a12dc22b4d5f86ca357619883949ab724ec1b283069ab31104223870c9aaf09fc14181889aab07543284d539326354635889a09a9f08bc3544d4d89661a9a6a5c6730c9135260a880aa9a8f12dc2104bab8be62eaa6a2c14d01ed350e4d286b1132d35061bc875a973b265c4898b9d133d34fe01785e69a7b183c2f1c2b10e45177e2f180310bbd34ee272860d0e4534e60a880ac98c318243244b6185621c8c0be82d895bf0b6c17082b1036928de46985b90a21234e28b81250a21232615984e70e45230e12786a89183020c06848ab800e0acc45545218bd6071c42e863d0a420baa45cc6a9116318ac439c17910e522be0cb8a42915b15dc35348ab80fa22a616e82db04b206d2452c551114719dc39f489f853e065c15f489588ea0eea43bc55110eb1a0c39f487384a206ca438c2a506ca071c1738adf072921b63048b60902b13ac630401f902a007a002c815000900b6436802c8f0b21b43c247af913e1eba3d0c89f0f411e1e44f87868f07227c3c144df9162137a3c0c8b10f011f6645887d88f7322c43dc47b591621ed23ccc8b10f3121864618894906f230c41b47eb91861faa3eec8c10fb91f5645c87d490bb232451b485b91922172407c8c9101d1f4e46987d28f4b234c3d2481f91a6216a409c81f10251f0640f87c0875321c41d4485790e22182420c87110ad05d645181748e3722bc38d4821915a1c6a3eac8a90e351f4e452871a8f9722ac38d45fd90ee17f23d7c8730bf91eb643a85fc89bf210426f43a990420ea20bac7d502e91e963e98174827f1f2c09f402d8f5e00b23d0c7ad0059007e3d2801e8f3f1e7c00f47878f42007a002c78700091e163c280048f071e0c00247818f0200125f8c66517e134de3958988980b01646024bbf89e22efa613c4f1184d327e2f58c9e9a2b180468a474185ea1d02679c2f519e52b3e1578ace96cb182c5b24a298c0e28a2515c60b145533ee3418c00991f094467d484f891a323a400c0970e5622cc4698801109e34d617682e9037a1c64699cb8b0c9d34c609385bb1a5f00941b04d2d88e61622529c4730d59229e46488a714a534ae23986a69a531c2c25787129a4f1b0c3854d2588e6181c37586a69a4711cc25e4d2189d214ea68fc37f0eb1347600a80d69a370afc3fcc8b90ff134662e089589a2f06b431248919192224268ac6a71a2712343114d11829a0c8a687c22706411e9e3d3802c998f0fe46634d0d892a18aa608c3f91821342e1a487469a1309c413782e680cf019c1a482c09a0f044416047a3803e21b43d14d058b82340e26a85248efb1df40024b07960e0c82680c22d064133fe38c8bc699fb1a3c39d47418d1e155c3a04cfb82f206e267cc015019933de0c0817f064133d6218862299e700542ab80d499e3))) (q (ReplayFast.packedGroup 6 0x1d6456c8bc5053e0b04183830500ca04dc6bb43c5920e256c39588b5101e2b9c5438ded1c0638a414f8369065a2e043ac8ad9060a0c1c0c6826b026e0f12683c6c31c550cd619a8d069c6730dc4084e3189121dfa717c18d05852e1614f8335170938b61828e2b842a1aa2714c72b142237820bac175123d0ce619c82430609389e1be837b1381368e1528da29c4b01ec0944e238cba071c4ebc9d70e51388624584c89c3b0a945544e0b8e5622d455b87fa82eb05d44c647a9956e30720bac9070f520a7c0ba833712f20de470587f50ffe203453d88cf060e1d6c2b28c1c9c170de470e8e0b12b60a7c19b8c8b06660b04457818b031a017c4c18e1f118a29ec3ad867d1ada35aa70fc979053e0cdc60e84890b2616743cf8c991ad625ac3ad84d511ae23543ea880f0bd20c1c31280df0cd61e042fa89849c1725e414f83370b2e307446588c50ff229ec16088af0eb601ac4c18e0b1ad538764bc83371312291c4c18e1f119623143c68a7b0e521d643ad86530cba199c36188191c3a35aa70fc337053e307439588b51166203c53d83070aca1d6a70ec94915da261270dc4e10a2d386609080d689432c7c3ad43a789420e9c4e147a98f522632099c7870f920ba4099804101c536862f586590c311ea66d0856302ea241c1bc8049853e0cdc024898914be232c46287f9101a29ec16083070eb21d6c56c81030076383409b87a894bf0a7c19b8c1d0912297c431810702220c1c70bc2c10ff22042024c29f066e012470b88c5101a29ec18381370eb5385e14f8337183a122452f8c3710c62044083830690c7168c3c3886480932df419b8a47053e307461b8811009204443d7ca9b05810126244829f066e168c431886710ca1f0c00f833304861ae43fa87ff061622fc07187290002000c024865d0f5e1f4a70ac80f060d297e14f8a5e9c27151c2aa88e89c230f842884e0f89b201042934e07853e0ccc160878700761f240714e0395360cca6d0c98d02ea0de44838e071c060a7c19b8e0f0eb6235c46a87f910a62adc40782c1115e3074183806b09ee260c09988ed0a4e36844b54e0f853e0cdc09b85cb060e25ac40887f9058222bc03589831c1736844764e039c0e241c2b18e0b053e0cdc7068e030eb1383614f83370d9a1b441358987130a0c14303867110221fe464588af031618944c14e0b920e158c14f83371c122b64701c8d711aa1fe455b880f1bc20ccc60e83070b3e380c3e1879a9c130a7c19b87a10f4e1f247048c1d0b3e16843cd8a5f8666090c52f87f49c130a7c46588c50ff2203470183069c0f241c14f83371312291c4c18d37116a22cc4078a7b060a1d6434a82150d86206435489869c0b1a6c10e4e03853e3784160806501c527ae26989ea9c03222c3e54dff8bd62fc2569c5c915a537be2528524878b1e9c1e289c082eb05d448f40bf80d202fa6dec67315d936960478bb2878b1e6c1e2877c903b17c42f7877c82eb05d44c5881d171a256a40ec98d120e0a7c2b18369065a2074242889f0582322c4c1806b031623b46d0896b099a21bc3ac88d71b4a1f52437c67d0c4a20662ff86010ffb26143e6c6c5130d12161968369053e1fd43fe8ae7101a29ec5498819060e0c143ac875b072e0e5409b826b094e040414687a713821e243e6879b0f8a21bc0ae80e30b9a01ac26c8bc1090a13fa40ec907131a0cb41b489891bfe2e0440e88d711ba1e343c98dbc903b26341b4875b0eb22624253832d0e5637bc45f8131103937fe3ff88bf1a6d37f626884d30ef937ee0bf82309553200c46a82e90eb6023c55447998f32070400981ea9b4b17a46d24de78aae379a6fcc4cd12ed37de2a6840f0a7d37d606c858a9be7099413781e89bdf158c6f74df184d60c326f7c72b116a2b9c6f0880f053e1d343a5832b0b260c1c1828d771bdb134c0328bee878b13441e284fa8f731e34408409d85d234243dc809c9bd713ec2f483bd0c551fb607187ed043937a633e870a9bcf1a0c39c4d8d8aae36326f2c60f044a1aa26f1c4cd0a4d378614f83351bbf01b41604b6b96d61caa6eec8730d51376e300862a9bb300442164dd78bfe19a43124a47832e198c5238c8a9aef09ac3d44cd78966213a0bac175123d1eb633e862282eb05d44c587ad13122a6c6bb897912b6241c5ed8983099e335a6eac5c70b8a37246ea4cd7853e1cac45a8a8710ba13ec2f483bd0e9a335c3154dd58bf61df44e0837b1ae71b343ac4bdb899e0a7c0cb86630e5222d45438ae710ba0ccc16185ef0be201b403287790f362de62ca8d728f5b05d44ad8979099e262c3d68b7913063684476806b17b61ff45498d7709f9374e335862297b70a7c5ed4dd1902623725bcc907053e227c3fa87fd0fa62a4c2f589850e96164c5bc88ed0a9e2aca199c29f066513e6161871509f218626d0c54f1b41373e26884d30ef105d63d68175120e25e44c1891f1b9e364c4c44dcf853e241c4c68d6d1b9e261c1b4889f065a2b543fa880d14f60c1c18287590ad2085436187d30bd21aa26e7c6530a8e0a7c4838197131a13842f68ba5100623546a0837905d2372e2de808f1465371626e87809b7b37143944db78d82007c44c4d6d8a8e1ce2603c66712952e9643d8ae70c32301c16141758f5a36dc6b685bd131a262c48389791312247c5d285c50b8e261c0ba89c91b96) (q (ReplayFast.packedGroup 6 0x3bf61a782de9df7025c1764ef9878e13ea77bc5970e8d3bd63ba8ab2867b133c2cb84fc83270cf40c94ef3867a0afc122c24507293bc60e9864e9ddf1b7c3b64e1b8a92386a776c6750c953bae25186389dd30a643874ee7845a1aba772c28507193b8e116838306513b861a0836f053a235c46e8edf8ff220143c982bf05ce078476e44a18b2e17042508b749dbb0d041ca4edb853a0db404d82e89bbf0cfc6ef43f58b920fd42924b8386ca2e0a76cc14301593b5e3ad8ad90f613b563b8876896f71cf439c868b05ed212e035884b16f53b4e16087f911962dd25c9c0bb17260baa546c1970cca2a32768cdfd13813b3e0eb86509d9b1b2c3d3438187020ba409d875a9d9700ec0704ec98702024c1744ec797a614a2762c6810c593b0e2718518874f02441d34ec18bd6323275fc80b05d53af62ec85889d771f4c459410b8732042c1ca4eb98902120c5e4410982260e5c08681091781044e089810f178106660cc833d057d3ade1bf8d090eb13ad611686a89d670dbc1734eb18dae36f2757ca8710ba185427d4ead82a605341924eab872e3aa661b881a9d4f373c3eb819a983317ac0e38d69100e1e3c59e888b03da10b431d8289097e3062752c0d701a6028c0af4ea38bde17c43bc4a8d879628ec161871515193a862a78e9f85ea1cf274ec1c703d13a6e0cb865914813a662f785f113b53a5e1fc882110822e2274ac5c116353a4e06b80d30286057a748c6e90ecd3a3e01983869d1b18f404a8dc29d170f341e389da9d131f4c4624e878966163a742c14b070d1f060a3815e890b071c2fa848505d50e4e04182da817b071c04b83f90cbe00445c4885510b21e3c3e0880b03da02f41c982ec9d070ff41ff89c29d030d541ab8026947b1d343a5835506ae28f273fc74d0e9618940938b2a9b070d446c14e7d85d239ee42e88029a4f0a2469349ef93de200a73cc365128139de14e8c5c84cf0c8c12983288437099c0b7821a9ceb1c5c15f49d98322276263fc60718fd39ce2f882a110b939c63bf8e689cdf05240534e6d8c1239ae305800c9cd3128c09e89c087e3135c1f8852880c3018415182c09ccf145428b81271591399600a84549cc70f741bb4e618cfe2a0272fc5c51605397636b864a9cb714fc25b8b0498570f8c6154e598b8a1d5a72bc4cf0ad9395602580869ca701ac3d74e5194220b0211fc169047e0872727c16d0339393640888d7060a1a543ac49e5899a2792409c813119d392e54988209c9310cc1d583e68f631ec42e64e47876212c420c4e4597e6214c7204a8d951a13fa3cbc3f9128507ae0cb81ea8bfb0f2421340138f2e004a002c0050bf936662ff8d989c87227c4bd4d0d9a1a247a720c3f91c7f18e438a85249c7b19c439f4e1f8c0226ba70bc5f7038218ea706c5111c130eb4703c48d07cd380e2c58ded0a3137862c98bc4949f19b45274d0d809226322fcc5f90d7d2b561fc842694bf180468686010c56189437c867f13760f92437c4cf09f51f461f88e028acb0f841bb448581321e021bbc4e10a8a1442180c5490a29079e13181ec83cb138c2d3851482eb0ddc4e04049853e05d418089070eea262c19b83690092256c0f2875b15b21d647068e0903ce232c46288cf0ff220343c98de1060e0e5c09b83338fa205720f3c36903ca1d6460e8597090a227c5218983031621ba0f2c337053e235c46a88dd0ff22adc40787931bc2307418383970b2e167c0968e0680930da419b829f09e60ccc2de8e350092158c6b58547151615941f78c1d1196233c3fc882f0f26227c1608a43072a260c02f81e703ca145c1de83e108522522199c4f306d20cdc14f875b15aa235c46a89830ff22adc1608a430666297c02f818b031a158c70f4e09866e0a7c5b987f50ffe20344678307183a04dc2cb8e088acb0a7c2c9856519320c1c02f8e169c771fe416048758aae21d271ccab7100538de312862b0d060f924dfc9bf183938d627084e31ad5389e1f085169c07135c2924dad81a6035408e815e98cf153c39f4b99899a1492451c55711452e160de8d68878b389c2c4430182ea0c043a1877686030c0446b87f90f1a241c4c487290ca6198c32e89831b5a26121dfc8730d590c0614f83011316241c4c48b1b0b7a0efc47683c51ad615241bc8b8509c2272429e8949011e199c5cc43c589c616f44c585a70b16036414f872b116a203c1e243bf8b7a262463389791ad617142e3837913960efc5c2cbdb13090efe2708989053e27244a4866700221cac70188b5117622cc5738b3d13a62e1468482e905ce27040478091037e1dfc2a1877d07de0efc2144df18c1e1c8a633c0af13120a7c27185a70b1637b428a8519077a1cac45d88b3167a274c6f8898307c225242af8667002210a41f7837918ce0ba2715c011085138a60a6805c9c4f05342c747d18f421f426f8c74f0656291a6f6c117009a021a6eac1170a3135de0e3899a878b0da41e24d4186f22f6e32e81c70e5227564ea8d68866b0a7c19a43c5978a0c1a180c98b131235044ad8907053e0f144bc85c50b8e2f6c4c18e291c061cac18088b50b2a1594407877f1c4e27046f887588603133c14f872b1bda22d45438ae710b6217427d85e91baa0ef44c3862b031621cc64586ad0d52116c361857106021d621e2c95b0ac638a439583c5116a164c573880f06f2) (ReplayFast.packedGroup 6 0x424e1118320a1230c74827508f8db6423636e8034a1171b6c01a508980ee3f12843d087121219744c750878caa198c4855085932a198c4885083899a361a840c4d109a6271283fc2bf0586186408784870f3d41f62d485a5004d41ee39084e509ce0b7483cc1a1001941de041811f02420e4c3908514a0cb020c832507584b206e2839c605001941c62eb906f8bb200d2836c5391a9141ae51f89d3208e1c5c1755069838e2612833c36f05d141961c982dd20c70964093835e942f1c7c38e8a1720c3180c006505f896a4176274859114da1624688c11b1fed220e02580a68fd3054c68841e9838e19642f581970c3221e444189d30fd21ffc17381e907220afa82dcbf51f6941662d2858ea0af1ab4353827f0461414635390510d5541561b28c30a0a71b6435386ab0ece4146307904f84fa08c2826c5ab1d021d32825c12505b541266608e7ea08f071c32f863c9c531c7c38e81511c51411625883b108ed410e00584710465410615b903f856a003281ec6f50ed93fde0a48ff6a07719a432550398cda192a81bc0ed064d40d611386a8a06709dc3865031881614ea817c6c512491f763ee87d69d9715c42b581371d9540b63728764a057085412d502985261c3a813c1bd1f6940962f689bc9d770a9475d5023814a0032810c8cb203f211c5e4501d829e017280dc709203312a47105017812e238280ac09f0019404e6868914a023093c14c4047808e0382807c2590641403658f8b1aa0171b147d8500988ea1062803c6b1124140163588924a0070a9448a5001891e11e27ffc937032e23f27fec14f070d3fee2c88589023603da7fcc0210b753fde02980f69feb256c2cb897893bb13440c889dc9fe70d742c88589023612542dd4ff182460d827f7c4cd191a1c6c1ff83fd101630c27f6c27d0d513fae2ed86ef0ec93fa648889530e8223da4f7c9ef13f13f9e22a845709220faa7f2c28300693f8e4b689750d621b644b845218cb21482024c2bb00913e2e2708f8a8b6f045c01345b38b66008c2db4a8d8cca2a32024c753009135962728d649a9b12ec6a64bb78be62eda7a7c6e31e9d35563058d549903183c6404d978c06365a6fdc27b1bf53ebe2588fae9e5b05e47964e6f80a639ba5a7cb4f00693f8603b805c9fbf0a944534fdd8682303a7edc1d70c99218643089c09fb30ad43914fd789c21c8a7eacb230ab50b4628c82d10e453f4e00380868fcf00443f38bfe9fa3020c7e7c2ef05b93f362aa8fcb85ea1cfa7e4c36f1e813afe75f888e9f8f05e40da4fc58aa614527e1c05f05c1347604182de94db13a4536439b85de154c0418d1c84c70e5c1cd8263051d3f0614e82ea96971b7c5a54fbf8da21d641368fb4989331243934fbd8d761e727ddc29d13f13ee600480869f6f155471e4fb58bd618ea7d9c17703693ec61b785eb0cb2071c444863a9f5f0ec420d4fad8a9214f27d5c10d072d3ea626a85c116ed3e9e07a8b6e9f4b1d6c09c85269f4713345964fa1868a3e7e2d087469f3b167c1e484fa9f373b8458d4f9981b22b5a7cbc84517913e564e2863c9d1b19ac39d43cf9d5e0f3a415c3f91d1a20aa7c9c4ef0e4537be2538dee95a72c5453d8ad293fb13c44fe4f9183520b7a7c7c3710da21d626e0cb1b11ae211c6e084fa95ef2bdc19e4f8d8b2e21ba7c5c72109da022416f4f8986860e527c3c36f13f13e1623a85889f070ed420d4f81876a10827bfc24707293df607a83269ef70cdc1604f798b7a31027bbc0770abd315e2668c56811b155c2a8808c9eeb0ebc1f54f7381ea163a7b8c3af07cd3dbe42e880313f1015e02b8a049edb0fbc63f4e2f854238ba7b5c2a7037e3aca7b4c4190c913d9e06a80d7009602b27b2c0830a2933661a78cd89c0f26ec7034f63928231d449d4f61855e0b647afc34b069a009a7aec3830de21db2746ca3f162a38fc292852b0d9e1c5426b84d91d1938fe51f8b151c7d3d6e17882f3002d3d662ad801708a5236e42b88da9b8b13846e24f578c0a18aa6e2c5470a21136e26d8dc49eab02847354f5386a21d326b8c5730ad604d40838d709ea321f43fc8e750c313d3e33a8f4d83a6192a7a5c9c914ba05440534f498eb22b64097826513813d1e555893e9e8b007c44c86be9e87185c73a4e8789c63a1c5b74ec1853a3b027a0c29d05cd3cfe79e82e705d2071c04b88f09e7b25bc6d489309e77111c5b14f3985ba014464b4f37824e046c1924f358b821d5a799c553019d3cc624684769e5f046407b4f2d84a208c2795c29d196732cc3944f298c0e1ba43284f2585b60b7c17881b493b30f341e389d888c7295c1fe8463075106562f581951be63c92793c5290946149a792cdc3138207a4123877e9be707146f9863a832b06540c789da9e47064415082c2965f2cbc27f4f21899a01ac54749bf937e290a78fc6070dda3ad2780c7710ecd37660088f011bb12a3e33283cb151e2a3278ec5c70eb53c6e2e48b029e33165c5964f1589aa3c52546c197151a1c5c51d4f178d8a1d621e1c3c30bde186278ac5c10a4d07be12381ee9e270dcc3ce4f118b821d6a787c5891e1b12ec3534f0b8dde175c3b6412f825e04c43ad4f098eda1be43b44f0785462172130c26d04c105c60b88167057d098613083949e0b0aa4269885c9e0710b4780c4290936130277fc03913b534d640288531a69)))) (q (q (ReplayFast.packedGroup 6 0x1c3a8cfc15302962dba8cec6b11331466e8ad89a0a32f465c8ccc60f1fd9465e017913309c6002c003911701ee45f40119183a2f20f9a899cbb90016460c89986050c42464c01a80f302a61634427846d232b19fc1f25193856a0a048c8c2290311454e1c28034a267460c5dc800b077a0fac1ae83e9004a10cc899868902a600d41c1822915d60ad48a98b012322062434681baa3231c743a783130b1d454e32983631902317a899cc81056a0d8c899858d0b1203cc18e871d006a2bac1428383031235540c5868922a5463e484898f13223c5c5fa8c74a3132ea448951839772460c33f9188a31b388c46f4fed850a3fb28c5c913133e388c4d451899772460c221800b07d60d748c2802323120e228a9c65322a5462600380f70b1a00d48c3c277050a1d84387518380160fa41f286050c42008c2469183230b054c0a5858ca307001c01a8aeb01ee09f42c787210311460649f917f926e1ac449d517d822e03da8bdcd0d127d2ebe4bb899f175e25528bcc4470a292c2614f8b08a2ef19448bac1810e452ee65dc9173806600c41c34b2f965e1c9a8b8c5f30c7545be4b085f312bd45b68348906a27324c4266892ea25f175c2c64c5f8b7a458a5dcc033056a317c743831d1772181431086810cd244e25dccc5f1d0e0c4c3a784e300160d8c1de8653225e1a2433883e7004a12342488c81225616242de85d11772062c8a7916d192221f45f9861922cd2ee627185890ba212ec2de8c811d0e0c4c3a782b5177145b646b875aa2d721f45f9916922cd2ee63388c910d161a2401983630ca60a64387873305b2453c3ad88d710fa2fcc8b3916912a625d44d18bb9133945a66489164a2cf26444b6898f12960fe45db51658c321ac44929161832e2432897cc5f1d0e0c4c3a783630ca644bc8b085bd096632048b1d14f18aa457a8b0cc5f1d0e0c4c89784e30016194c2c4846508e60f9c3399160a2a7453c8a9915ea2c31d3c1b1914f22be45668ac872ea2bf26848aec99322b71ac44d351599166455e53d9155930e3c5c4c2515399221ca445a88b310f629ec30c875922a32644362898ea25f3a1c07684e30062002c2eb912b08ca12c41f3844708961a3429d802702be14546048f671bda06947b04c5f806600c48a8838d0cfe175c3728c5f225d4546005835d225644f28a4d1491255453e6a189aaa257175c372912aa29b29cc4ca514b94e6265a8a3c99b1216451c4c751499352244c4cb9147832e29ca8a2c29922871ddc3874c4d838e31328a0c2f105b144fe4ca899d122224a40f4c29d03d1324664889910be6263a89ec033227700c41c6513983b6062262fc605056a317a89bc60b0e4544d62f68a72a2671634189874ea2630a74711512f8c42181415a800b07ca1234248858d097a0c7420e8647031144b640188b50e4e23d47dd8972a257162427183eb07d2124421984bca2531104893c49107c944960768123064d448e013846d0d4d40de7af9036a243053c0a48328a23f0a041c6511d8292014c0564f85933a165c4be483387f2133421388331041221632a88851f690dd62778f8482eb0dd40ba511b8e3a17fc29f853d096e3e0a88cc1c513bb1b2431d4503879621ec54386b3147627ac28189dd09f53bf61578efca22f138c743884f0b1d1ebe28c805f0f5d4456387870904e6093c3408298a2272f2427d84cf12d1444611286aca21f0ab43e9510d8dd21db2885d0d10e454426159800ca20f1c7c16e50ef8bfe074487751058bfe1924328866f03ad440e0d7866f0c49440684d85491ec943fe2a490fb0106145424a8cab1d0243f60d582e0a1f7020c70d50f98bfe19bc3254d8f81b6363a87bc771217d3c063738f00a1eb0f6c3018622a063151481850f38a2e234c0434ce792ca339c4ae4eed8dbe3bb2878c415001943be337864ca1db182c8748650a1d710543284a2788b615aa122c4bb02a6289a0f7c24503dd02fe0ad80bea1d31b8437180348fb31f643cf50e78d62263a872c47520ad438e20b80349beb1fec18385931be94386377876ca1bf182400650dd9296254c358894e9497004452550db8956106286cc1a905b9435e6b184eb0a85435600d855901a5434e14a870ca1a30acc867c2b1001943362668c8c9d9b1aac353818704613ae63668ecc8bfb3ae42fe4ec7899a3b1c39350cb8b2e15c2864c70504b53b7676e858a9dff138c5b78edd8b1203b43eec46d004d07861a08261072a0afc77981e1039a1f740ce4e3186de18d42fa8efe848f0d0440d88cb11ae3b741cb8b75048e3d240868e30a18f13bc862c4f10019430e2a38a8a9a1f0d4468750c18aa21a2464250bf8e9a1d2c2d78e809dff0d0414e875911ae235446e87f9100a2adc3c982e705d22dd477982c102e204442448efe989b1b146268baa9b3f192c6cf864ca17b06a431550bb86ca0c12115c22b00692e161b28b84a1731c840d2835505bd42de328864b0cda106285ac8b313a63d02853d0b506aa0d5c85350b58e420b7c283874ea1670c9c0a580f8a16316f425b87570ca21b144b750af8656303a856c74f21570d4c854c351004d429e38e8af8a14b1c7435450a38ee22eec850c74d06a232aa84fc6b112e9427616c8c0905bd426e270896aa1331ac44b84f7f8eb22b645b84249849a3dfa122c2490489425e4078cbaa12b03e4013814b06a2) (q (ReplayFast.packedGroup 6 0x24d2409c337183a204c182512d931624d4198874723ea2adc8968926a31b0174006438f83c22d848e284430896111c1c784950b260ef436c89bb07d6138c28785a720fa379436c8a250ce61a341b1865323fe0e1c7fe81450296033c006805d05362f6c6d488cb130a47f4394918d1166274c4fc8f3ca3ff1a3433986d906c6194c13e82771fda1c3c2f4871f0c1e46fc6d488cb23fe2f6e49f899d134e2f6c48851ff8e8e0cac16f818b23f618644fd88bb0e5247f63fd893ca3f71fec49b4da9900a1e34394893d121e36a44cd51c5892a47141f6438f83c2125472484e9071e174c8fd438f96c207848fe81530aee2bf41c751fd89d2078424a8e4923f747ec223853aa3f713a424a83ed1c1216a42848d4c99370a1464d51c589c638248e283e696c32d841c44d4d8a823fdc2c84b6196c2175c8e08d4ca3f3033c17b4c5f8bd219446484b6196c2138c0f08c5f001247de1d691b098bf2d8427191f103c212541f38c5f070d47d639388b5156e47ce3a3898aa3e300c40a591ef909e164262fc1e116c216a42718033005e213c2c880f70ce630125b0c1e1092a0d745ac8f75001213bc5b08c5f0b220e24277800b00121d843a691e59d023142549c95d1f46264a440c88113f62a4c45d8e078e4e258c5e4897298bf078424a83ed16b2465c1ae83630ca6381c8f2868918bd47b61529082a3cb07845ac84ef06ba471600491b196c216428cfc96512ea3e8c4d34e0780122d8427785911a9b054c3b087630bae47125b0c11b029603da0f0cb6103c235348d8861b1fda381c1ed919f23ca476400651e589c62dbc18d8b0e9c0f07848d8861b1fda35345b08e0702a647648f283d50019479670381531a9a07848d8861b1fda474c8f24e0783c246c46a68e0723d719fc8e951df9ebe0b7a8d8d1b1233e35348f591df23b207845b091ed07a600328f6ce09048a47828efd1eb0b7a46c42718d4d03c22d841b183bd050a0e0c13e8fed1e3e477c8f085e90e3e03d42368e09064e111c7af851500f6009c1a886890ca61a3489f91ed1352249c7cd890ea3db1ca44598a7b0eb645228f5cb6103c235348f4c9fd06ea00328f3c6d90d5147968f091e3897600d28f0c6a70d561c7418e858ea3bf0a144dd800c9c0f16242c6871d063a1ab26a6ce0723be467c0f0861b1fda0e3c8ef919f03c2381c30d8fed16c247846a687610ec61aa48e08231049e1c3a8f0cfed16de34b407b8021209e1aa436c838ea3bf0784703861b1fda477c6a681530069477e0f08e070c362d841ba867f193934b62788d2d006946160a5800d09e2162a64ed1d3193a0f92703ce0716c207848c2919f071e2d840f09185233e381c27191dd939a00d28c3c4e30b12162c70491b322f1381e5b081e1230a467c271828515fa381c22384430a2a46cc5b791870711476e4c989270c3221ec896518586ba461457e8035218e16246a684bb1eea00948284c9d804a415a57ec2851ace41420f0cb6115fa188464e91db03c1460e4fe91cf0b1107860f091830719476e019827d04ee431c4278f730b1e003418980ed07b247428ecc03509663dce2788f7283c3460c1c181e1236f175c01a41e18706460c4fe91cf236d05c60b881e095cb0acc6054a59934225444cd890f12e623d42f986c507f22962418c9a912aa244c4cf897711f20fe44188ae49c57253c486899912e238ac47951d79346267463a8910a3ab150c29d854f1cdd3d8e49c8f6311f9474e24683ad07c93cf679e8902993b32741c451d184b6009a715c3f91c553a3e4d489a112a225cc4cd8f1707f22fd45db4c9d9d1e1d8c8c185d723821d8464e51a3a27224c45e388e2a30700c442791849c2b385445a4be5853e2f926bcc5f31af23c5a88fcd0d1281394e1968e529d1f2d84863858b0b12052c747884e95fb46c4271918316c2445c07a91cf0b1216f4189874f01da0c748cf8363077a47441c68ee5223e09dc00683ab07ae0ebc013825b234619440c586530d16453c648875b15fa463a8e8c383236d473e1d6800c9fff3ffc48a502fa05e248a8e6d0e71331472e1d58418a307460c1c451c993461b144ce51c7a3821c3c3988776a30746c488b814b2306175c3b187612382471664d8034a3870bbc16d51c1888612442645183a362445c0a591b309c6162424683ad230546fe382868d036e0d6c12d51bd932e26942f69148a3730c6c39151b1a3620d745b090c70b1e03d418d91b9001946ee402869ca3730ebc39151b196c246c41ae9185071e0d748dbc035236b175c8638588a19b0fe48664f2f9e5e1d3a8d8c35d16c2431c8d88588a36701348be51b184ee0a148cb870f0ec20e228d5c53f0bcd466649f8929113e24428cbc44309220fb28c9ca73231d44ce011802506bd2ee621983ab07d12d865dc9133233e00d48cb919323322d828c9c6050c42464a5b0d197177244cc8cf80350706445c189874f09c6213c2c485bd056a09dc1428363077a46ac89b8b610ca61a2c8d651af868224828d6d13f1a861d6c8c788d710fa45a25b0c00b16c21a24387849107cd2d863998b60a357465c899911706261d3c2718bb9109e16248cf8035070646a61b191a2a34f067c12d51a38ca6317a8cbcbb92266467c01a827d050a138c8cb860507c20f8c354884f0b1200d48d18388a34b14c420c51a384ee0a143b091a18992) (ReplayFast.packedGroup 6 0x76c8c481890316452c6bb890ea29732448a58a73248946264c487271176222c4c38bab13092e760128023173a16f492a4b9d8b1a03dc37bc031005e1bdc8a241e5a46e19149269189088e07941f5835d0b1e008c6a2867317c20164391418f932e25044d4899f1226259c15281c70e5a22d445d88b310f6217444589d30c3213445ce8fb505ce063c3be84a502e9079688b81e524af05348d95189a46e191492685bd071e194c70483e70b1e008c3a780d91a8a0cac8c486751809462670a8b1b11ae23543c6880f0e5e32ec49e4e15932e25044d49189054a0d9470a5255a2fe453a91bc38f247e48da929cb2f099a49464b69099a13225d2927c6c50d6226728bfd15f0e4e22cc53d924b22fe1d6a91fc653229e16f48b1923f22ff0de48bf4ed981ae22ac76c80d2a49b16248c3835ca49724fc4ce8dcd1345492649b893b1ffe17b430c5247901e0cc465d524586d224da91bc38f1fe6490c339868d2472194c8c38593061e232c4628bf30f1a29ec8a78f63246e45444e552439c120f9c24a8588a2ab1ca445d88b3111629ec7b1837922a9490678b8986a47f0da449f523b86d224ea1c7c38f09c62d641f48bbb0ce61a3491d523d832e24a21c7c38f177619162d38b58871f191434681e1071e48ee9039239927e0d945ed52378d6248d64d08ba91219461e2c491870062213a916c611030e00d40c186e70ece1c14143522b926e264c490829f06621c9c3dcc7b90615481e4c38c538d62260a322c1e1071e38241f383e90046125482c8ebd180a03da257c99512a626744d3897507f2327a1c7c6730dbe38241f383e90ece1db4011802520b21c142ec85d701ee318c0038035046e0a1c3228722861f47ec3a386b118a5081e402878d0e5e35a449e41e1871e19f4103838f240e13bc1d781e1245641f48a691f107560eb4257838d0d1609dc3918b3f061d12be1c1922d211628942578034a4570e3c0f08495244b1a241f65207871e078424a8706a3c748948614b3f855e48aa383c67d0d120f9a1c7c38f040e13bc8a691f10e0e18840f08b3f13c60d448ed8bbd0719476e13e827704b52cfe38381e1092a081c1c783ad075613bc8a691f107b62cfc2778383245a00d425691b78b22046c2dd514d875e0eb427786ad1fda26ec18e859102a6478a845c383236d1c1e1c783af075a081c0f0908b20fa48cc0f0908b0b4e0ef42c98207071e0eb41d585a90a1e142483e83d309de47c43838b3f8eee481c1c6470789de00241b1865307063484916803502be02b43838703095a2bbc2c8869119220c74189825b0316080c0d580cf23b6453459f8a73119648c65ba8920a1170e3c1d783ad040e078484589e3246248ce11386aca463422c10381e113c612541f6868d0ce6465c1c783ab075a13bc1de91f106a248b4329838d06c609f413b825b0316452c8c9c99313522684487900b1335452e64891932295422e103838f075a0ebc277908b237346e42c8522f92ce3e8c4bb51a9897a00d2845c207071e0eb41d59197245a0ebc0a991a91fda422c4dd522d87060e1401a85d70dca12f21c7c1e1092a0e3c913c6810d1a0f9a912c5d10069484e1c691f182a647c28f7c999226224328c5c92b053a462a1c7c1e12426169c10392250c42186c1c7907d09c61ddc903838d006203cc0a9922723dd481e0199206a44b078424a83e708860e3c909907d0b4e143c27182070eee326c912838d029e03cc0a991f124521c8c913922b856a06da914c71f0c1e4632913c2270e461aa437e830ea44b41f4911c2af1ebe477c12881a524430c9c90ec0f500190e3e909838f09c6487290fc97512523eec47b521d840e486e30d9215a0821c8a1c7c1e12426081c2d4838502be0e0c83e85a70a1e0e3c24a859306c60ef472483e70896348490d825904a21a3490a82af05b60c9c17e911d1e65486e690838507060d8c8ef92149a47175c3778d22a42b194c339868d227e0be406b9215044e1b6490cc6ab08e600d290ad21512e6249c90bc8f5012e31ca90ac727116a21ec8b4898f121244c44904d218ba634828efc2af23bd484e0f09203a4022d628fbc31d0b213d4e0a780349e773d4c4f1430f86320c3c12d438f8a123cea103c38923ee0e3c30d81e1225a19f4103512d8aee1d8c3534a53927a3074493420783c247dc8d88a53071e186c7f6859324060f8428785090b4e484c90a83630ca60e1c7fe912d028a033c10380d0a42b47dc1c7861b1fda07842c983630ca6006c89682f91ffa034a909c1e123ee46c4901838f09c6186c88451b189de46c2908c2530e9944263918d3d2211294e8fb838f0c363fb40f084e90e4646c4908850920fa14f40a7805514a600328d8c00908ea46c2908cb631e7610cc6905207a382326a8fbc38923ee175c8e0876102a6326c1c351f783c2481c00484ef23ed48364b0920d12cd381e423878d1c0d483e4b1893d134225cc4cd8927099a2f242f9829f1c95483678b895ea417049409382dea41324c404b88e2a40f07841c7861b240618849034ad592922b544c25207a0fa169c2d484e323e20e1c019827d04ee213c12d859106b6232407b520598c61642901c38f03c2480633f8b62a3fb34345b0c92f22722cb21c7cb6103c20e3c2bb8afd23f947fe7ff8a72a3fb054c1c3438f871e0e22529c225006a183c52951c59a1a))) (q (ReplayFast.packedGroup 6 0x1ff43ab529b8d8a261294cc75b24761b148e85297896e106a94ac727117622cc4458a7b13963d8a949c05300194a3e4cf8913038e4a3a948ca751ec54a3e4d489a5133e1c9c2f988bb11162eba553c4e9154d47461b48938a11b24f41bc8e8e9bf337e44b34e4189be1eaa64ece41010e186c64e84e31e1e013c8e0908c9c83021c30d8c9d09c63c3c1f1804f0c4247043408669005e076c27183c50cfe194c3bb92830d861bf435191d116de16f42ea8e40a3a303c48e8800d06b60ac40c4508da11a1ddc941d1150d513906941924711ae214c5f9878d0e4e25444cd8e4112e54a0e4d48727250622ca923c9cb1269327604386810cd219fc02786210c360ef432991d307ca327435386ad0d861b6c1158185078a132c4c69247238947468c480e70d4647428ddd1bb11ad4a362a4928b9cde150a787c4731e1d3c362398f0ca507304c4cf897712aa0fe471f404f9776013a09ac58b0b1e175c42740e3826a038a93ac985162225228dfc01905f60822510c96f178e23c2134d2751269013e103804e843b0c2c18382690439081e2ec91be82af00d40758059a4c2009a027c059010e186c36c86a9042a288427189cd046a0f84340801b0cd20784329872319a20a6c006804f0566015428a82f90abe48e40668157250624f4487899b124e071c1b28b83040e206a941c72f116a203c49a8331217501660438a2107c2138c88b91b30a2a186c0f092830ba601642af528991764a1e4459046a50b0be406640598d02006c8d9872318c6016408a911d019a433e86782f8a507138c92c528187f2411a93dc93106ca3cf2510c08703c249ec5108f0b006a1bc411a90c6944313a427884cb1e120ef4329867f0cd21a041f28023003615642de815f015a288449e89a112a2266c4b983f90be60a946464a218e4e22cc58a927f165e017c4b580cf144149fe4af895716ee250a93ec0eb001949ee043861b0cfe474c1f2858f0046318c39152798fb2066a93bcb2f02222cb2728ce510e51405e80b891aa4eb0a941b28302a4e70bf445452718d4e09fc356526f939624da936c8d5163549ae3788d66a4d30b044905267833e0622932c93f139626aa931c15f1e65498637882210d51496e078800ca4b31db42198588a30f06ac16c4dd185b6080416f47b9856244da322d187222e495c28a4433896a213a184c25305bd07968c391170a2a17648d940878ca6079404386451776284c21992270d1a1234921858f078a1d3c2de80d90656423c35582150f7224d41bc8b1b1ba20c223dcc94113521c9c15287b894271c74271874b06ba31e2219c1e523fe10cc22380870c8a2eec3a5874f0df2284c1ee91ab9d024712509c64507d60d7401180250b12163c1e28ecd1a8a014c01991aa810f07941de8653010e1c74265872109c60fac1f4835d004a19cc34686a70d5a415c36c81790d86284c4c69247a2660b7c02f9247127a2cbc4975247939648661bc8da911ad471e19b830a9c2b14fc34fc04b001908d6307822b0d51021e11a81e5077a194c043849516b2143c83e83e7244e110c33991c71c2a1b0c90c869f2212284a90cd111001a03c42c885bd02a2498c159805ca223183c8884e15a38e1ddc8c4870f049e095412b86a90e3e48a416f808f1a1a385449e51c78eee423c387824f05264862043c23503ca021c913868d0046009424683e92486163c91583c51a8a001c84786ab046214540198295238d48de1e2846d005e46245b7815100ba2e748a2518981ce03c492c4087846a07948ff844b088e194c8c492370d860f141ae869f0a2a302404385bd2212498a043c58b022e01347fb814101aa44240435237a31207948ff86730886111c11a923707ba496c28a5237805e0fac0129144a313079484781e523fe19cc11a8433088e0784329923707ba1454915847324c2183c3529189006a07640138293050d48de91c83bd07d60d7401185890b1e1a9c6a285bd01b2318c7fb85e90c1e00dc29f9237031e0e3c58d88d711aa1f549239138a4c7343449e8c131281496e1de865324b6284e686893d126e23f47ff89390e52284c6d052618d5208ac92e925f844200d292ed14b004d496e042807d24b32e74013522b8b12495c2c751ff9c121a44691c6d717d908d60f28235092a39241f384431a461b645ac907d237e17642bb8d67006946fe0f08f089c2b0e3c39788b5116621ec4e98b9f126e23f47ff8da112712e766f2800c846b385422381e103ca1b643b382350e3e31e4354835d030a1454027800c846b07840f28f090bb21b643b38e150d1a08d422392390ca61c8c2f4860f231249645ce83dd0a2a009c8d991bf0d4a163a5cec3bd06ba1aac2c7821501b2262439588b5101e0e3c9158b9d23fd496691b92558a2a493603e800ca46f0fac1ae80252266163c0da91b305bd462601183eb0a2a452e03d800c9d7b0d947114e1583c2079411a86d90ca638241f383e924861a4435386ab0b1e3af42e9871f042a03648d985150abe44cc8e189890e4e22d44078e14a00725d44ce8b7712a538561c78935173b0d94186438f853a400a11ac6730c0e3a447048c7883cb0ef4329838f03ca1c7439084e309e22d641f583e9232e0d7401180250ce61a345ce874f065608d42c685bd131a35de8c48b1b11ae1e346dd8727038e243a11ac0d901ee00bc00682351c2a) (q (ReplayFast.packedGroup 6 0x45828c7c5890b1612340768026a2c306ec027918319ae31328a3c0f3065144d6339867523fd330e15b8722989b3dcc0064c2f8376013c33486731c123dcc2c1800c977344d43588ce8958f26844c88925185e2432509c4b7097619422c1c60b1fb106ee2c184e3255206ea415c997122607a449545838cfa06ee27884e3009e08140f083bd0ca620ac1f583e9232e0d745dc8023004a111c2258c4d231e1d2c3a7832b1776284c34686f9192206ec8a4800d13121c9c2c180f30b1a16f45f3458389c62624278808b02be160a37bc1970d8a3d4466145839922452448f84e309d21c9c45d888b116a2a1c4598c910e42132c38e914722c212f42c1832902fe1bdc04780cf228a4b5479592d7158e065c46f51618e421c748c881bd228a3cac5d59160a3af07cc143518f89c620ac1ae84f1009e4b444158c4d09c608141f4868d077a194c858cc91130648d46748e2b8d62261a674d23d12213136271882b0ce60fa2617c1971e5520ae33484f1001a13a4271867f23a6013c3298c81105626344c2898914eb261c3628c2e90571c8495a46f78b7a29ec58a852712e242c44bb4207845e0ca2102c04f03c20abc1038205092a143c83e8f5f19d2477a102c20709c6013c15782050dee20ac223850d0e6e0f9c16e8723004a05f434581b490570814338820709c6145403e8f65009e081437b86891c120f9c921905914ea20ac0064a758ba2106c737853e905708141de804f040e2c0427186f71eca078434492430b7a382453a8c810d16194c8a7914525ae20ac3588911189a2672415c94f133223cc486882b1c5545161b7918e94eb138c1e2851500fa0abc2eb8723001a320491646f7855e4aea102c04f1602081c27186f7088e14348a28e0907ce490c7b98491040a00342718a74a0f306847e74205855e1a4496890790d2216f432982dd1f9e08142af85d32286453c8b1c6c31826457a8a2c62122570f8c8ef46f7840e138c28a804f0dee01f40068a75855e44da511d14f06de458a37bc20709c6145403e800d009e081c27181e116023d9428a808500fa29d4511848d0b1216f41ee80190d220f1437b8c81225617448a7865318824b3a511c2af1ebe288c0134a75855e186c31083e315f23d7c511c3210446003237bc2af034200d411481cf052a0c8416a8208840f480c1034231934e26ac4ce89751346254c39385f314e9081e96983e90d124b4c1f4867325a6013c580919707d207841188f730ca61a340068c81040e1bdc27485890b7a453c4fd89870d62269c6bd899c93f7264c8a88c128def2c041de8f7307d611f40068c81004a27ec6408b010dee288c38e85890bce12ec019914494472c0464086f70eee0ef44c1914f055e288c01991450976475c7f94a23806a46446ab82750e1d081e96981e1009e08c47b9800d19020abc8958207144648b461e5235930629cc4c449fb99223dcc0c59253229e186443c89fb14f622ec8eb85890b7a1d5c9279234a3af132c8af92d525ae1c9c45d88b324ee222c53d8ad323ae1ac44cc86bd18da3efc3ce52d792de240c8058970a5ab257c480900b12c1494e6488993131e25744848997001a25b44c8925322a2059439388bb1826420c44585cb007a44647418bb6a4a7264c929895ca5a719f43108dd725a546468c88034a5a7013c0f08231055e194c95a92d3131a26244c28727116629ec5248986a5a73dcc968cc8100194b3e1b78e8ea56b081c30d804f03c21c8c511d0c71e12175c2c18a2300694aae36c912284630abc246835d1ebe18841908ad723be03d42db8223239d013e0278671009e4aac2719201256a1a243838e090046009424a92c90a8e16242c783c51a8a179c0038c0500661b6c11852cd91ae2fcc7b14d3f806634fa965d14f258e492a118c2310d554b26271922b0a294b1e5fa88d717e63d8c4c386b106f2463a5cfc805173d4b167708b28a5872fd44d552c189c648ac88b884f257f00c48d952bd92464a8c47d52bb8c361c8a95cc197137d4ad60f092b5009d4ade4c7890b113e248a95ac7731e124ace3b385d90bae2a62958ce390ff54abe3fa92ad93a64a8a955c04f24024aa634483e8a40319f40274b6385be0b641798088810f1c842c783c518c5013e043804f16c6169c90052a792be4a56951890096c7021c334804f0b26021c31086530cfe1a045b1850f252a24f44cd890f134e1fec46588052545403680687faa52b164c39388b5156e4a544c552a5927a2db65b687fa96c3310c5b04c2f929225ac4c289870be630ba951c1c7171d4a565ee902105be0b84867c2b3219d40863a38331068224525d0c2a51741327681087fa809f021c334804f193a021c94a89a91b1726844cd86c5127a194c3408d8b121d4a560278c9d0ca6263439388b314f6492e94e8986a3571b0c4e54c9d810e013c64e86810e961d3c30d8c79091a46aa64ec04f010e194c64e86690d02263494a92a097eb475c5fa924aa52b4a544c252919a1a4a443975295931a35043629294a51317cc1fc9288a54324f44d0890f13361b146c5cd8b18e94866950893924322c6a950cd7b1a8324ec6a0890ca5134a24396529f927a2684487899b12c625cc1528c750be61334700529d930a42366e6893498af42344d44a758d8a29d458847fd8ffa36ec39389a112a2258c4b986c50be6315a3fec8b314f6) (ReplayFast.packedGroup 6 0x169c1e983db1a8a0ebc1d5800b0b7a194c8a78e07005e08c433a86530d22075c8b186509c0f021c2d3907d0bce381c12b8777185d381e25d84ad010e169c0f0857920fa0c9412791429a8b07941d780870aee0ef432989bb1e1a49c436181cf006a35147034e4598f21d32703c5d90b7a164c4c687571c0e235a6a2c1e5010e15dc1d792711e1a00d42ec85a713be41f411381cf07a626ec36185bd0b26194c36b8d451c8a26a470589409c8b2c6c60988d712a2266c72289729a8b269c60989aa83cb021c0f0804f092a07948ca83ea83cb15e483e8183830621841334183856a088c1944087830613bc1d680870b11073e2e885d5006904d64a7890d12e224944b08f2111e5021e0e78b9103060eb41d781bb2006073c344868b0ce219f42de84ef001600241de865303ca0fb401180252266021c6a281b5026a453c5b18bb91a1a235c43e924883cb07840c183ad039e0ebc0dd90030ce21a2c33e865303ca1cc495992ca83cb073c0c184ef075a0ebc0dd90030ce21a2c33e85bd0ca607948a792c71635400e0e78b91039e19f40c184ef075a0f148b583af037619c434585bd200545ae2eb8d530069313e89f916b189d400e1de86530e460abc8a7836f2359073e0c183ad09de073c2c44f2f929e243452588f2839f060c1d684ef0012073c801858f078a3cba849d09311661c9c62b509394f62c545dc895512ee267c6fc8b76970f2e1c4735003a006175c0c184ef075a0f1401a800b075e06ec0e780090b1e3514010823703c2424c8c8c9831c56262a6adc7450d62356a854c365126d424e373800b0cd21a043b387052125400e0c181cf075a0ebc0dd923f0b7a194c3348681131a355e90c89889aa32d045dcd2990ead073e0e78183075e0eb4277858f23221d3a3fec919032e2402148c74f07ae42a20e7c18309de0eb42c780ed075e06ec3fe85d3078a175c01a81cf075600240f083bd0ca61b9c3e082910ce619d432881bd04f644745dc87230ab2260c00d829b055e022c0678d51134e26844a88963121e249c2f6834117e1354659f8986977319d456183ad09de163c07683af07ae009c8c883d0967f1c9c45989d3177225b44778921012e3f021e8cb3f21910a460e785bd075e0ef43298c91052248d40c58d5707a235444d3897512ca1c9c26688b3162a400a6a8c9831aa21ac43c84d57804e087c149919104b50a460e786e7075e0f4c1eb8691004e0a446ab9191862a1c8a0e7c3d9004e087c31081cea2cf3d7c1904b3f967e0c828b0c035212707641434791929e1e444b0899912e23c3e2668b769b07248480289289aaf087c8eb825a985f12b425d870e8ffb060c1d684ef0b1e0f141d781bb0ffa16f40c183ad075e06ec3298a228ffb03b427786530c420f541ed866907b2009c3fe8035043e073e149825b062a4aea0ddc4ef078a3c3c93880348307060c0dd8c2f03062e440e74d538ee632ba0e7c1cf009e08140dd81831aa6335c2c780ed1a5e1c1a6a9c1cf0376013c0f08d532306463c15a90929aa7335c62682b5064233de0c38722839f060c0dd81cf185f16242468706839f07840278cf7039d2ebe18f86ac8dfb1ab418f872288871dcc36c8766839f060c33e804f0d123824626418383c2013c0c181cf19ee355c6a981e1009e060c0e78cf7175e30bc0dd869108861bf267bcc810b0a081a37ec6fd189a319638f858518c91bf637e848d06ba42ac67b86fd0b0a21841948227045a1a8c0138123001a48dc8ec4d538306013c0f08cdd1aa5355e913848d1899337615a8cdc9aa7073c02781e11aa533de37b800c975f188430d81cf0306013c0f08baf1aa60ad41178cf70311354e626858510c20c8a5d7c61b039e060c0dd804f03c21bf42c2820710c22c3a50ec12300b9218615b800c8dfb163c18b86ac840f0ad410346f78bb20adc07a8ee323b1073e0dd8589091a489c0e78183009e06ec76e82270b1603cc2c4847303c21bf41908b07167e1bda37ec9fd143a0964006860f1a9e355c01a41cf809e060c0dd8edd044e186c3548621039e1bde37e825a839f060c02781bb143a2c3a0c1cc2f030645848c88c910376013c0f083bd0ca6480c2de8cd70b1e0f146a987430dee1a3491383e908fa1d3c6c183170df21c140e78035093217445d792cf19221c9c45d88b3111629ec568916714e6092c3ab8271130a1b14360837310c12ebe5d789a8839f073c1434baf8e5222cc58a88bb111625544cf85bd0bce25dc5d784991972466e3e88a0e8def354c9018c2f0306464410286530e9e16f41de832b237a27ec49389a1121e264c37b899a93f71cbc45a887b1922304c4fd902f0c32065c48586c51219354e0dd804f2406335c1e28c2f0306458415a919103c2194c8cd868d23fe0c8411480350ba208c68a78231245a354a8ffd19b244e0094102804f0376480c66b91ff0b1d48b639388bb111638ac8b3519b830646441029203185e194c8a785bd077a45964fd91652335480e6178183009e458415a9191037608140f083bd0ca6490c8c7868d04460c8419583512406453a8b2c72f116a21ec64889fb22ca33a430c5203a28a44fc3588ac68307013c0dd9161040a07849018bbb026a03b415a90710dce08a4190836105260a1c0c18722a40706ec0f092588ffb16f42e887fd131947fe0768360a323013c0dd861b1fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8445a88b3117e31045438a7b15a61e4c2e58f9d0eb21b34124879c888f29fc4a78971121a0fe45e88e2311761c5c94343ed8e5e22cc53d878d06de1d6481783ed1e2e091c4ce43ed848e268a1f5c99d1222269c898892886bb09641b0420584b20c92043c04f0ce2021a0f0c4ef031f00d40798590810f021c10285a7009e12540c781e0840b013c0c791352321078633983ec831f19a4027c18f009e1884043418f809e186c0438495031e297c1f684471c92164c0f082051a420d721e8c95f1f4625ba1aec3ed07d60ef43298bd50ee21a343b58a3d0d860f4211cc35117790816027861b06ba021c24a83eb09de063c52f8591001216b410280f7005e39241f684471a9a278c7ba85930472277c1298e4484730fb434683eb00160ef43298c91047222045498a3d1d0243240c5861914452a4e8fe920e840b013c30d835d010e12541f584ef031e297c2c880f313c60d441f691971c92078434682050e990f46648888107a21c9c45d888b1aa22a4c7d187fd0c310f464cd890f1326300c49342058df208141e84a5f809e186c043849507d613bc0c78ff294472a4c4b64621892a288a30dc087092a013c511804f010e2d846a292010c42002c1d689e3001216b4277818f0b2203dc017861b14be48444ef461b8c42186c11c849518a247948648a3c993b0de473c4c5780364a1253fc7270d8a29fa5b0cd4524020eac1d6804f031e021c2c98c5720ba0ef4329919f16c2258c49e8c9d12e53546481896f12e2071c8b84c579a8a48041d684ef031e1644043804f07aa0eac2c983bd0ca6315c4dd86c31aa2467c5b092a51351315e2c88593077a35448cf8b6118ad354608d8ff70a853516310804f031e021c24a867f23a60f9427783ab0b22046c07980271a8a0d443a687030df208148644d45809e021c24a867f23a6063c1f284ef236d313e443888b156e22ec3978b75124d1c1e0e3890083072dd4492404f831e0784784804f010e125433e868b0b4e41f428781e1077a194c0c192cb17b21c1c8a74bd9a3be0abc12891668e0f4514715913e8307013c33e86891c12138c0c7859101b2021c24a8e4921861a2c00d8f710e0e169c83e850f0b5214242c986531376277c93892330d861b6c10a825304a200d47fb8141019e2f6416f898b0536313c0c188d711aa20145f9927b13f6351455b8d4323f53516485899f06de3cfa6a1c5eb1621060e9238182989f1d1c4628a7b101a491c185894097b345ec88f9021163e491a5eac6d91375013e0f0804f031e3c22118c5f30c79013e043850909c6063c24a804f17aa392429d4205843e46a2027c0870b4e2f5483e85930ca6013c1e98231075e0eb44dd92330d86262439488b511662adc53d9265248e1d1c0c1c3311281013e04385a717aa12540f083bd0ca6013c1029227216241f411381830e3e183c90e826697ab138c1ed921b009d060e83e86ad0afe060a511c67d2449063e0c780870af215dc2ba84950b2607841de86530cfa1a2434586710e0e39247b883ed0036002400585090b52143c83e85a717b2288c2ea91e31aca1c8c9388c4f0572029c3e08bd4989f087c157913f064a350c19591450e8e1ac46c188cb121a065c7a84bd98ee64aca511c087031e19f424a868907da169c83e868b0ce215e40f083bd0ca6288c96585bd04ce0abc627914e9447021c0c7867d092a1a241f685a720fa143c284868b00363dc438386710aee16f42c983bd0ca6277c7868c79044e179c0a88147019e134c4cb8955133e244c4a08e7911f2004460c49fb925a23fc951894c89a7262c0f2d00d1269063e6a289fb03c2021c2bc8bd913c607940e78831144612542c986531aae0fb4339868d232632442de83bd1aa2259c59684d3031d355e4c4866917b21a046a281e1010e15e44f181e5039e20c42de8653243227ec3348bd90d020784043857913c607940e788310ca6244c4cf894114b31c9c50dd2ad116520c61a88a1a83cb27ec0438bd90b5a278c5118d4503ca15e424a859303c220c24fdc08717b2278c2eb85d90ee2470401a86e7205120c62de83bd0ca620c41f686730d1a27ec52c929f1351296639388b314f62ee491749fb99220d4456b914913f645144cd890f03d2249a418c0090b7a0ef432983d50d0219a42ac87c12126006c1a88ad701160be406b8831188229625ecc087092a288c2dd81271a8a15e42de81e1077a194c5ec85d31aae0fb48a786730d1a45fc56b91649aaf2f642e891c11a8a174c0e78087092a288c2dd81270af216f42c981e10ca61a0433491951aae26a44a08e0b135546562e9832504e609fc8a14bd9810e125451185bb024e04840928d4503ca164c1de865317b2481c8cf4bd980120ef4329862107aa1a0433485590036467c5ec919505c234e48d6c0cf05f94656907916b957240825ecd19f003615642de91df1a720be4069916b124e258c4b98bd911e945ae39388b5156e2dd448f4a239a8a021c2d38a2303ca0f6c8b1c5930ca645768af8727200722d4703cab7167f0c3c4c54a23810e169c28481e507b635141d585bd0ca62cfc6908a22967f0784043857920fa099c15785a703ca0f6c28785a90a120f4c6a280090b260ef43298d391c0e41c43738293043e1f041438325037a0cac59f867522be1c9c55d84ae967f006c56380cf167e4572703c1e5010e) (q (ReplayFast.packedGroup 6 0x1814301871d0bd219fc340865311020d8c50c85d7001a03d44fe85910b260fac7d78e8f118e266c48789271efa2dd2463c72d118e22ec49188fb1236222c8148e229d1f29b40478e8f18e6249a747c72d118e22cc49188fb13a6071c17648819e12175c301871f142e03d4133832306c2008c09387e788f23dca3afd1d913f915f662080348aeb021c3158e8f010e18ac0c5857d0cfe1a040c6865310e61d7c0d98007056a3dd42ba835d01da44941948761070a1c8c5b782f9099613a405690d50fce2204393896b116a22ec44589850be6229c814c29d122e4a0447d4575836621cc2ba83830626286414c912f0dca12a43874575856a15d41944f75856a021c7ba83270e0603b439180270b0e125a3afc68110e6063412a8259034e3cbc0ec8c41143208147849029029a1d7c1438034988331048da5029840a3c240a68c2f201f32bc01a4f7d838e232c4028f4094ff175c81641c183820c8a2bec18d010e18ac53f857d1d1f0abc0d48e8e9ef326744a983f912e9220644089989e7722ec44588b5156e1d1c4ce891112a617cc8234e8fa18e1c8a2bec68110e63a3c0d9907d056a34c42be83269d1f1a044398259034e2d847478f2f09c61d841c18385001a1c8c01a831b08de164253fc0870c561a040c68f3b036206a47bc8f5f092629fc7be8383070a0a643878ff98dca00d27bec2af03820ca27bcc2af144615f62be87229e771a040c688731e7606cc83e8d311eeb0ad4193832101da0e0c50c802705321b94261870e9e771a04439818d04aa09640d38b611e5e3a3c1c18385001a00d4372846f0e1e12ac6cb4e8f840a07062bc8f08831b021c0e0818d0c0218ac75a87a51bbb180434086f91bb91e9679d874a888f13c4391418d8382194c340867f088e17a438f86030c0a187474789a9001a06345808efd0b26169c02f869f00ea259c5f78561223637e20c6c9a912aa1cbc45d888b1166003407a87a51256244c4d2899f2232003401b8329042a06348c581c7208e0db48b884a507e6270a747c4470c3a181430181c10cfe1a043298f79142e03d47ba8b011dfa2b3c2d3869f00ea0d8c2b0911b1d1d3de622381c10ca63de430286030e3e3df47fc89fd142d3fe62d58c27142d3df60188033001a03d44fe89e3071a099a223c98d0382021c3158eb50d02194c2238f759336268448789271ea3071c63a829d14123aca223c681010e07043158eb510e6194c22381a702ee278c3a5874f0e061be43828353004e125c2328f5106c645627a8c2b506520a1c79fc0f30069111e34081c1010e18ac75a88730ca606cc12c8f2f1ef2111a797c2b71ef93ad658081b113c5111e04381c10c5619fc3408653036609643a687030df200342238eb506c61cbc4598a7b0eb240bc94d91ee9e1b47bc4924eb583660954439820501e64582223c46f097a10444c2836f088d39163c68bac9c8341f428c4a5f855e03d452f89fc9c17101c1dd4dbb8d3e145a6c1c4ef0b1616240768469004d35de07a89fd04ce0c8c2c8907d024e123c2dd457581da0d720e0c0870d0207042ba86011aee18045258d65006a03cc3d282070df51e961b1918a8aeb07043008d6514961a0404387a5006a03cc0a982071b060abc56b82670ae9360e0a986fb8c5608164398205036515d61a68f5f224611b437d84970aea1c8a3d2c1c10c0219fc34080870ca61e946bb86011496359401a862b01e618040c5887313be1ab46c1846d0366009c6dd82b5040e449477f9121028a315c3f34dbb90e6360c0d98027056a049c1934d8384b2069c43083268f4b070430080870f4a35de31581a9055e431c58747a58f4a07026b2c6dd1d69355e7f68d008f4b194c34080870f49353669883249a8b403c0d947a58e4e22cc53d87a498ef3ebc2a14a4b88e61b6c35347a58c0218ac4398c770d5107064c686530d0207042de8d7687db1ae44ed41c18cfe1a04043865307da0704947899f122626942f989a90e4e22ec44591191166274c45a895509e6158c28e81c7208e0fdc1f987a521f632d447c8a17136a292a3d2c99f1226071c495918b053a3f044538139008a39020e0c67f03821e9253ac5110a32020c2af47a59312194c53a898483830fb404387a5038232d615784e3000e03d44fe807d14be16945e8c1b123bd07062718bd116de16240e0851897a341f40d88bd0952716948ef47a593120fb434080870ca6261439388b314f62a4c78b87a506c60adc07a89fd189f099c83e4a93924a0dbc8f747a5916629ec45d888b09c62edc78b83ef06c6285c31588730f4a4a2c2a48a8a8f4b2dbc192825920f9070650b862b036206a454985b6831b063415081c10f493106237800c980711bc01a4b61804a3fe230dc90718ea261a1f6c67f0d02194c1f6928f1312194c340867f07da186a53fccb522290fb634080870ca613a453f89fd0b12162c07683ed16c22f4650b862a96c306c40d48027152711a400643ed931a0fb44cd890f134e268449386c5258929fe27486810ca629fc15787230c06181430e920b0b76009490e8a5e94ff164c53f89a91356231c4954a7f8b260fb44cd890f134e26846278c7494bf16442478f5f14472b5c193827d04651f9e4cd8963121e254449388f5053a071c3f34881921a071c79746218d721e7230dc36f1572111c4ce894d1332257c4b78dbb099a) (ReplayFast.packedGroup 6 0x3df44598a7b204e3cfc4fe8edd205e1c8438e86a90d5a1b0c2c3875906c60ca279fc5bd204e3cfc117822d218a40fc2dd846d243a164281fc12501da1644239800d203b0adc6bb901d00693cfe2de9027207e3cfc2dd503f81da049c19390379e5e40fa817c22f001940a67c4846d0d59409e3068475149635940f04fab804e3d7c09282e09f4f412c0134f9f8992450a79fc46d0d561ab436d86dd1e7e1c742c84f89855e40dc0134f7d96c20dd44fe8985044e003430782b51bca499c3619026910b183c0cf82b51bca062436181bd11093de63078d6500693dd61a58297044e06ac12d4f63853a1f5279dc60d18f93c1e8fb86aa9dff183c6a74e0b856e35da6e1c3711b8502d605a8988912741f477f47cf8c1a11d470540b5831a1a4444980b5173a1f3c2d380870e9e17247618123004e0d448e24ec7a0fa138c683808522f11f3e5d6818d0d22224c05a87cf173b11b426383dd0b4a125a5a0cfb112211f3e3298b410ca61c9c0438893016a1f3c1b7878d0eb21b0c5ce8d0d22f6091c48a4b9d8b7a35f42c98b9c9afb2dbc1ba84811d8646248be4b9d916a262c435cab7104b1fec49a47cf916a2adc1b78893016a16f43ac86c3104a1f3c2c9907d044e1aa438f86d306561d1c1f548258b7a3d7c15786d30f9f0dd47d38b9d1dfd1b4e369907c8ef7343449b46d3844e1aac2bf83268d8311b426385ab092d173623684c7092d1726740874e833324a467481991b420f1c3604523809a0b7a1e8c2730d5502d605a8bac867f3d7c157813186460c840768ebc816b224c6fe80b5130a04c4483415d851e042a098c6530e52256c32985eb0e861a4c19f891f02ba22cc53d8ad9026105761b18369126a0abc5808d0f13c504c632988bb111607142f58522816b37f40c688930d22194c098890b133a1c9c4598a7b116a2adc4af86930846194c2b18fa10d7a02d428e836f0eb22b640ae80290b9a02dc435415d8da6227405bc6bb0efd02d645a8ab70d7a257c7d088bf0f2622cc53d88bb0f1e2a1c4b785c90b9613341e8877f0ef61f3c412828b06e20e643ac815d04de07b405b80b5165e35f476343d192be0f342cf83d0826337f478389111202194c2b18729116629ec45d888b1f7e22fc3c988b50d762adc7d086bd1c5e1e8c3bf8ad90fe62704147813107313c1e32987271bfa262c783895a912b183444a41c5838a1b447da4f1392ca0f34244919e9e0f22cc53d86531176222c7df86bd0ac638bc56c86530bd622ec44585239166274c2b185229d7b089c0134e41917e1e4c45a8ab7068a3eac3a34e2f8bd622d435d88b314f622ec4458fbf156e2a1c3aa813d0c72128c3bd87b09bfb06344c14df393c63b726eec46d092d2f9e1468f8886930d247cf4bad97ce2eb26e6c2511f8d370e7d08f12912737344c3477b8b9627043bf81138b42044c3a34523838e18f4176852302761ec2360c6c11126225c3d1806d1c5e1dec161433f832e1ca445a887b0c320f1c24388bb11161e3c6f988bf0f2622cc53d8ae71b861b3c6ee8373067d37763d388930d8200740cc82a303290cfe12486c11126225c3d387a3025e0cfc1cb4dc3832e1ca445a887b0c320f1c45d888b0f1e37cc39488bb1116385c31c863b116629ec45a8c130eb2128c09e8e691b8637f47834dcd930a194c39788b314f629226d4c6b504352966251813d0f61284649c86c5127526a65088b80890301f4761418d890226a40c68a589b1736a46c54a59933e1a0448989410ca629626d4c2590c0206a4740846d20ad362e0d889e30e9d32264e5892e89031204027818d1912362c300862b036206a44f190570e9e11b47404d8b9b5206346c54da9831a1a043299154991312040c68681009e194c64486010c5637743a5874d04b2278a644d291191135062a989ac998f17d431c49ad89c626b2659c543087614f245ccae7117126d63c683370bed0b961fc82e5198d12060c6804f1a82180424089b513562504300804f12560a7c19b862b135224ac329818b196526d631581b11369120602784811a82180431581b1031a26d60d4905708ea26d2683c4e3010a39024dac00d09e230ea240c18d1a821a043298481136a269a215c789107e10aa4dac927127a0a7c19b860106f236a42fb48b9936a290a2fbc81111ae0c146838758890306346a08681009e194c24044c1866e0a7c18244858bee12120f3c1c503cd120639788b314f6130424089388983180426089ca89030e3c39788b515ce22cc4e988bb1116180447e8915038e388c175837f0902130636188b88903304c31d8e170c7e39a42fa877d007226d4161442b885210ac24084c09a8306343408d411b9a25020adc15b0f3937364cf891313520a9475e4d41831a1a043298bf5031a1a0432992a10e4e22ec459878d111629ec7b18dcd1a82266415283791c9a22cc53d82a513a622d4407837906720cec79d4d4198ea35026e6c90b1b9a243279dc9990d6e0a941c089cb1d721e6a644c38f13362684487893d18ea071c1bc8c889d1f41f45b748c79e1219fc44086050c061c7c38e85e90d02194c2e985bd001a03d413383230656231c53a89890e4e22ec459896b11162c544a4898512a30fe45bb863d099a1c1a463c59320fa231c4cd89a7121e25444b9874707f2232c5f99046918f1e4439388b51e762adc3a38f789103))) (q (ReplayFast.packedGroup 6 0x183c86291c283fb0abc0fe8125024e470a0fec2af05de2d8436c92ab0b761c74307860d08da124c35581fd218a3f3a0fec1fd04061c3c8488f0919a217643e085591ecd330e5b080b50db21a348588cc31f560494093910f0d523f1c17e82e09f572d8405a85bb219e3ba6236905299871a345b080b519863ba4867802305fa3eaa867c7030d1a005c5b08087016a1b6495585bb0e3a183c306846d0d5642447848cd11a8e11462ae8450a1631a3405a90b116c23e7c36c90e5024a049c56f910f0d523f1c86782dea21f1c7c30781b5241543965b08f9f25560d7c38f860f036a0b7c862c075001942c605a868d16c2330c8588ee9855e482c5b086d90b76131c6578ee8a1631a345b08cc3055e02d436c920b255616ec38e860f08da1aac116909121273c2c8378f08a1231d848488590a09b174c00680a11965412e0408f7c93b301944ec503fa4563b0a815c2271e5d40a613d817f03b93f162a985109f6b16ac3a54f7d89c63f1279fc46d21553b46826874a831308bc0c44e6986de091a669ccd321a108fe47187fb11ed038e14f833714860b040c8823f007e087407184c0816b02d44c64da9807e01c2507c70f1c421aaa2d0c6c7141d13d62a98f6488c717ac42e82ab055a1aec2d0879b106a13d43bc86b108c535ee6e7910f0ef1330e0da817d02f240a227ac3c709ea217415682ab0ef12f8615a8326968709cc387419b853a17ac0cb8c750336221a448c27d064520de14f87d289f3202c176445f843e0c82121c19703362d0a10dc6dd1acd066e43d8ae709f221720c6cbe1198502d64c4819b016a1a340c686531af6086c8a88727116629ec937421b8ca60bfc3938991129645444c78c910ac622d445d88b31122222c53d8bab176e338478b826d09460fcc73487eb106e117c121821a9af72614329819b1b5235ec4c34da9831a02d40cd8c910d1a194c2b189490e4e261c3628da88337066c4c44df393c615dc2bc8bac8ea342ac3a84bad86a2089c919871f064d066e5d6819b1311098e3ea85f6833706340cd80b504c6260a4dac32d0729098e2de8263010e138c2d38b6f0b121d3c1ba874b1d8611b437c85b723120d448d942638ca61a3404389b5130a17ac3298727116a1a346f982630e3a132c3a5874f10ba1be463c86a908da094c2e4802706a60e3a131c7271176222c13189491a8625aa6f9c68d0ca6278c6f9871d0af631e490886ac9be7164c6f9894912b60f2c7d149b58b7a13a44da85a716de16242888ec308da15242e48dec936b261427485eb0e4e22ec44588b314f614742b18df304c61d6431c89b51f69098e2de858908da17242c580d90e4e098c45a880f0eaa24d45f2891e9be71c9c4a485bd0bd6098c45d888b116629ec2c98df30eb218e47da813d04da128c64483cb14e22cb40b38ed09be7278c14b85930bd6158c3aa84a70da21c9c45a880f126a256c3d883cb14e204dc596818b0e320c1c186832b205529de06c8be484c7409c6f98351052e29da086c10d04c5066e0cd89889c5f132464d4dfd85de23d20cdcbad0336262253bc2271e5e412a0cdc18d016a1a3432985630336324453b898f22a2252c4c889950e4e22d445d88b31122222c53d8bab176e3c5c13684a31cd20fcc3f5883708be0de435c821a94ef066c0c68c91016a1a34329856314ee26744d1895323921c9c6d4c8b5117622cc448888b14f62eac5db8f1704da128c73483f30fd620dc22f83791b5129de0cd8e2a94b30d2c0d582af05b126d61368a588337066c6fe47dd81d6161e3ed800c833729dc04385bd0b0e066c4c5458789c641f4747858908da16dc761419b8ca61c9c2c38a771f3e16f405a868d03be194c45a8ab71e7e40842c989350fba003430788b50ac626144ad819b053e1af471789b49e7f29dc2c385bd016a3df479f87dd89e2162c2c480eb0fb93cfe329868d057622d47cf81df03351f6e3078a4b1e7e00d20cdc87b130a25244ad800d0bd61aec1e5816514761af40cd8ea70fb649dc3d14f7d816a161c53b88b5156e3e7c2de85931efa1d1c159832b207e11b40138201824a0804905503f856613c42c8804d1ba1080610082da9f87062c7e14f9f801618348724f7d8b0e22d455b85930e8e194c05a868d126a0cec35d824d1292256c00683cb0f3605946e78b2c9e7f1b7411a4a77831a260c4c585bd0b0e3e7c04380b50d1a194c53b8b6f1e7e3df40268ec29efb0dd414b800d06b640fa79fc4e30b120a5c0128d7d035629d436186a31d8643ec393825b05aa006445d88b30412222c53d8f7c94ef161c7cf80b50ca6164c8b585930ca606ac39388b5156e2f74572859309c60a5c04386532126183423a83bb0d4e0fbc3618a771e7d3e7e2c385bd0ca61c9c4598a7b16c20dd405a8297004a1a3485884f10b1616240788473211e3e7a858c935001a46ac6f2509397ba412e006903f833e089412d4f7d837a1d647da91d095732ae47bcc59320413cfe3fd89389aef1fec49745238566148a2c3c18d0b0e260a442c46d1901161e2de9027016a1a34329858709c6224c7ba8885133a248c39388b5156e2dd42c989fd16de162400680f308e63de2442c5bd1126089c44285bd11263dd414b8227004a138c813800d01ea0adc6bb8f2f0b22096423987770992326c80e807703ba46fa2c3c653016a16f439388bb1116) (q (ReplayFast.packedGroup 6 0x22d45738753006e13c407589cd0b1e162c2ec85d30ec200d44b580e30d4a1c8c14d852081c71cbc45a896b04ba22ec4458ae710f61a4c2b186a9050e17a40de8935256e18ec31e84a50daa0ff444e87c50fd61df415580e3132a25944888f130331038e49a880f15ce260c42e90830d7a038c48c4c838e5e2f6e45a8ab72042262a290c93513064adc2f590830a4224023a8c60f0d521a9c0c28c828383164c0f986530e5e22d455b813103811b0639788b5156e07068109238826307cc5d98691010e02d409887710d82278c3a8413183e62ecc05a86d90262424c0768d0717b6175c0e080b51a0e2f6c2ec85d70db21d846618d218d521c7c1944d078fb60e141034cc3845a00d2098c0b50db234c40988faa838328643b34131816a1b64098802308da221495586ab0e3a1c7c84881c0826302d401380ed02623c245ed83850fb504c63b0857702621c7c63c4bdb816a3c2450c8473218e16425d9c0b50db21b4c5d9877114fe1d943b385d917b615dc5dd4bdb95fa00d25d9c0b50da61b646f281b706b62ecc53f87650ece17648ed8034976702d45b086d306b61b646f281b7219208848388abb86ea3c2400691851a591b4e05a857d8db2089c35486ab08e62864104cc651e1107ce0f98653010e15f439382090597008468342098d1a021c27180b50412009423685a5212640fa104c4e30db2009c7ba820914ea174c6be4209852e3dd436c8de51166274c27182e10b260824195825313be1aa4355800d0e3e15dc2bf807d00ba3094047836315762ecc49f42098356379412d822103ba082416f82b3219e3082104c08300fa00640068209059634ea2bec1f30d222e742be8ec7004d15f605a81f30d22021c5ce86d91bca15f466186d30eca29fc5ed4cc389c6146424090cf24551b4e05a86d91bca021c3698f0b1e122f6e2ec88958aee49ac01a46d38d22350405a87612362003417e88aa8afb3794157833f1ebe40ac3698383070a15f2295c8b313a60bb2257c5d30ec91146774802683fb13bc44a41f383fa02d417086d90ca6158c6618451004600847cf81f3149612bc346841b0e4e22cc58a852b0ac2348429182b103421f6c2ec91890b16132c784836312b61c9c45a88bf0f262a1c50d805f05be0cac124910e943713fc3cbc9490796260a291c00d00f2148a295c0211f3e01fc29182b120f1148e93e800d218e0acc2c5805d0b7a174c047896b1bc614ac3cb895e895f02d436c81f30d52330c22880211f3e3f1c2578523000e0ac417e8c968a4700341598522895f114401080b50db2330c7cf802303fa0b84329856314361f6c2ec91890b1613a4784872906c622cc4e984af170f48e439488b512d622cc58a88bb1116203c45e8b87126a118c1528338970f48e4435c72910d622d250dc07f24fa431c006858b056616f42e9805d011e1c9c45989d3162a25ac6f184af92be4a5449741f3998611440108f9f03fa02d436c871d0e3e183c4e684af0d1a003403c80eb0b16163c02e85d90ba61a9401a8295141e1d8414381f321ca02aa257c4af001a148e03c9272895f00840da8691016a194c03f904d05be003408c87270b16017445a88bb116616f4047888b13a62c5493d8de30a4e25744af89010e321482228ccc303fa021c05a8451004e11b46ee870320a5114632980b505c2148c39388bd11662c544e988bb111622d455b8cc303fa1b642b1823b1bca2f6c38e860d08a2273434681ab052e3e0c2b08d2114363c242de85d9006a0884143825b037a468c19584af0e8e25ac23182a5170d286e11d8563143600d48ed832b12b6443e39388bd11662c5445d888b116a47d44b5846313152f6e36c8de5221d11463488017016a1b646f2823b0ca60b8439388b5198607f4043871d0e3e183422883630ac6003439482fd117622cc45e88a91116274c58a804d0b1616f42e991a324f62f6c9534451816a3c243b38cd11a8e1c0c2284a1b8bb24612291ccc303fa02d41708a1b0a464aac013835f0e3a1c7c236922b2385148e36c8de50356439452586a90d4e49841298522a1cb0bbc30690c5220d286e66190e512ba257c497890114362ea2872c0b50db2021c0fe86910b9a009c6f2823b19864394887ca4b0d521a9c930825304a2148e23a800d09e2148c01a85d90b15439632980b505c21a4439388bd11662c544e988bb111622d455b85630e3a1834826927b21ca48e25edcab717b643964128463899a260c4c284631269330e0fe80b50db20abc6618023004203b419f8f891dc60e148f0822f0ebe433e23a800c998707f405a90931eea330a849c0870db2009c2368ddd23c21c0c3b34cc383fa021c34885cd004e02d436c8de5044e0d2c81589df001907f605a81fd05c31dc476841fd8b2602d432981fd12ca330c3488727116a2adc3fd82e1125d3eae6578767040329fc8a941fd96c202d4661869103fa0b847cf8fab024e424c1588200a127049c00682b304013eae5b08f9f0ca61c9c4598b15116a2adc54385930db24aac2dd871d0e3e183c23690511e1233442de8579001a468c6a4805d00be2f043fd897485c30abc170812704010b865b086d9255616ec38e860f08da1aac1169093070a4244101ca7f006907f65b082ef03fa3e7c7d58125024e048417081a10406035c0668559216302840064fab96c23e7c955835f0e3e) (ReplayFast.packedGroup 6 0x8261fc80b5a5462824823407b80f602d429082390dee175c2ec8575041200d22bac575201e02d22bac0b50472013c3b088c70ae91bde05a807b0a4232d43c880b50aea1c74301860511021bdc0064cb58c021b647ae90270d521604117803518170e14006895189e2382a458ca0300691e4605a8239016a1e442ba80b50f22180c3028881196a00323c8c6010db21aa411388928b031804525452180f619fc05a8d210bae176429087710a472eec5de89e30b56095c2648a990e1d148605a8d2100f619fc2e985bd0d02013c32985230b021e44231c6010db2118c29092828b03174c4588ee90ba61c9c45a8ab709c6175c20f858114ea37cc2c985770c561d1c6cb871f0c0a0cac605800c8b031c9c27185809163138c2e986010db21aa44568ec68a4702d4690807b0cfe174c2de8681009e194c37c85231dd222c43c8c7270f2222ec459888b162a25244b589850be62542774c99d134624444a9928912e922c603d84e30ca602d402786810cfe34842e98727116a2adc2c08a751be6164c31587470e3e0cac84e45819166274c45a8ab720420e3c2c987450f5e4af448a45238ba617642eb86010d521a9c11a84750b0215dc7638727116600d458a82212556148c4584ec794ea22c2690c0b51a423c22716c141006937ce0d8907d14e935f624785909a5b1b646274d2186c6194c03d86810e4e22cc4e98935054a45b41734d078b26209263dcb6f1d86052c8d94c4f8c023fb43548f2d0c55082611686e70706359410486aa976b0adc55c4bb384fa1aac2bb874a84031dc4100407b80f626225c3c331101e38b2369c1ab115101ee05a807b0da608e65dd823913c52aee14e87ae8a07140c4a54ab98af2313a50dc00908f11bde4fe84d796c2297a257c341158d0b8e31e82e30fa5090e629898a8383217426b84d913890666358923080f702d437b86d300f6066434681c10ba6194c5dd87271166274c45a8ae7171a32444f18b13048507060cc868d016a1bdc3698b8d0ca61c9c45989d3116a2b9c03d8c911776278c58981c104870e3c93d82432106257448c889f1201090e1c78937125e23f41218914838313a42578cb314fe3c243738f52833302d437b86d30d2206642eb85d915320702281c98f12ba3c3c4b64199816a1bdc22886910da62e3432987271176222c03d8c911776164c4f1823b16260e3c44e81990d86140c4c7894b162225b2281c727116a22ec4458a1b210625c448d85031289286e4af89571a86250a44ec03100661b941c3876a912b002400583b918a1114627485d3095e29fc78486e7006a174c0a7814b08a216423f5c4cd17691f1695189088def02d43b886d380f64642360c93f125215f6196829f0f5d11466598c7683e73bfc00641b789c6038e2c591b30a3101ee071807b171a15f405a81f301c601ec36087510bb2175c23186d9010e1b4c34680350fb606dc1ad81bb09c6003437b87eb08a11bde1ad86d923b61d9a369c69109921c3c14a80348d8302d4100807b81c6021c0f980b50db21dc438186d306b61b0434886f70bae17643b087db0ea206ec6ee8035001a1f14013807b1d851f1638287c50442475a37bc6d30e06038c2718087016a1b6444a83750b16377437b4895816a1dc44c5865303e61b4c55c46c1816a1dc40f986d306b6038c043868d0d82175c2ec87db036e1d440dd8035173a138c00687c5004e1fae075807b0a2604a42a981608f8b088486447518bb2175c44a907c8d83038c5ce86d309c6021c05a86d90d820dd42c586f7a31246cc76146c1816a1dc40f986d30d1a164c32986c08da702d407186d90b9a17643b087db0da61bdc0dd800c8da741f42bc82271a41173636c88931eba089c3558c2508e6454a2bec0e309c602d4369907d1dba1bdc0dd85d90b0d148610085d70991118e011802508a107065dd819993c616ac14b91a081c702d436c81c10332038c34682010bae176401a82950e1e283c26482211dd1080636c876483830664071868d03e602d432985630ee21c9c45a88bb116622f455b888b162a25240e08f090b7a174c4b582012042260c35e846312b508064ce8f0f12c906ee30684750375070632981f301c61a3405a8727116a2b9c54381990ee20d6c38180870db21d840e08ddd06ea08043ed860f1bca46240a292ab0b1604a41c784cb00be286c4b289191ef624ba100c0b50ec2194c0f980e30d1a06643b8870503820dd438180871bba1c9c45a894915ce21ec1ad8abb001a431c7f6827d0b1617a4075802704b6062c49a8201132a28ec4b242019486247a0e0c3630e4e22cc4e986d916c21d448d8800d20a2413c278846d0afe1aa4013871f024a0174047838f05d1066605a86d903321dc40e0876b1be62eea0e0c771038106660f980b50db206647d541c1870608020ccc6d90afa0664290909301da070469045218db234c458381c1845a41c4784419987060e143b087db204e06643af800c833334c400684f1056e1c8c098c71d01ea31ec79740e383e602d45d980e313c62eea071c1f30ca61cbc45a8ae7026222cc4e980b50db2158c07184af0ece0d8c49a92b71ad22e1c38340e38ca602d40f986910262070439788b51766021c2e680271f3e203c36c870501c600343ed860f0bb21aa4784821506c648e41c7893506620c12071c0ff0e5e22cc4e988bb1116)))) (q (q (ReplayFast.packedGroup 6 0x13645d1510f83522d124f7c4950c450efe03589ee8347068c1df4c33838e30cc5fe4ee9835e0bc45a2820f8426083c14a81dc9a4f0da4198881b11ae0e54693875897f7062c60743bf8c02188c31291d3077d1b4e1b486d286bf262c4c289350116045c1af910f17f644444ad896b099a0a9477451118c02188c31291d3036206a482b510f86be2fec08b808b221d3ba64c68ee9130e229c46a510f926a34344ad8e4d03471804311862523a606b40d190569f7b18047de4fd5990a1dcc7ea4bfba21e022c3b98b2317f5443e1af811717f6022c3fb8a250ee61b9c37287690e760e1c17a814b18a21c7427884ef1b7e003431281a705321c4a7dec6250c46474c5cfd2711e5a1ab22fbc2f50e750d7e49a808b221e2e7c7de895b11da25ac4c684cd06620d941af8ba1054a17a42f988050bee261a5cfc557173d443e49a8fbd0116343487385571f9539361c7833112d6261c266898d06ca17cc3ea8e4ca1cf256c131c8ed071e0cc448f8263131921d61798874a1cb45cc3b6505f825205140b04fe98e4605ec3124fbd811632142ab8bfb8ee61da408b808b0e76289437286e70fee0e1c0a58bfb05931dcc3b4808b0e76289437287f705921c7478dc4f109de2cdc00642c9829647c42c58591091e11e43018723059218a25fdc2f718a21c7427884ef17f60032628c58b0b22123c23c8f1318a12e7e179873e8f970a945cf46d386620a7c71d426386d238ea08bc2630ee61da453f8a250dce022c64284d306c61fdc64886d3127e26744b2899512ea133415287cb0e36222c405811713f24a8c7f44c77854a39ec95146d384c61fdc90344d389d2152c01a814b029e31dc2c8426389a6098c36984e9130a262c4ad8935131a0da41988f1b123e0e3c6868e3b05ea23b278dc98d05e2241c951880320be162a369c263130a262c4c1895b126a26344b585eb06d21334369891f071e20ce3ea82468da70bcc369426389a620cc1314b9f973e091a71dc06b10f338ec1234263930a26344c185eb131624d44ad896b099a098c48f838f1b021f5446a88cb248e3c6c58d8fa10d7a1b442e58fbc84c726344c289830bd6022c43c82630e7d21e64ad896b099a24d4369c8ed06bf0a9442e88031f0d098e4c5898312b626144c6896b099a17ac26985571292195c903887906ea098c2c5811906be34f400682b300ea1b4c16e4263930a17ac4c5895b12d6133449a836906621c7415282629b3b133458d8d8111a920ce045873f0a96415208bc5eb0796195c6a18d9d1065022602681170111134e2c98563130a262c4c1895b126a263426988250bd60cc41b48b6d094e232c46286d1101a0a9484bc3070faa04dc26687b0a127153c7e54a0785361c6450382daa12327c44a9508d8bd60f2c725500b93062634483900b130d3eae497895d12ae17ac7d5419b9306256c4c6891f120e261c32c819aa0f3124c389504f8cbe2422045c07b016a022c2718b8d0b4e1cc4827408b80f61a2c0454c05980a3c4a045d079016a01ec8468c870ede1da414286891416080400d8bbb0b5616b41c38ffd028a052c789808b21221cdc8fc50918e7a03342ad4f13801213c47898590a11b01ec345908c9c97392c27d4d758bd635d2846d1c520f301ec05a8d518eea3b42504cd5114123cf2700ce011621417e06c9096a0ab13a42c585891f5e4752815c28103b9212e4b38977109623e22f1c6050bc53d5e0d48f56a04f0f2c4aa4f5d84aa095c16f40b5816a2612537d02712e902d603d86890cfa29bc7ae89830d161a2449a896b129202d44834ed981060bcc2aa8ed89f872fdc1764f5d8a8e40aa60ccba5110d13e65c4809709f221625f8c90312360a7c5f840b587f217ac05a4bf5910e411a57dc3cb183121e61e58afb05361f4c43c884314763f0c27f4afb87960b6c16c805f03162bea56fc177001929be03d868920aa29bc49a85eb0d162524483896b12b60fe42668f5c94df01ec33e8bf50fee1a2c344902b0e6e47142748d3d15be3ebc2c8858902362d841af81b514de415a815c4e9205614f256fc4e91a7a3fcc2a191d503fa34442c5869f08da2d842dd812715bd415603d867d13053ba6846898697eb01ec33e8ee90d16194c8a78bf500f6414e33e9206983300441bc8c18a09f021c288504d8012029a81fc379125d40ae29d8faf1a213f8e4a786c512a93f1e4b086c512cd3ba603d868b0cfa1a2432987730ed211443b286c3010e3f8c63d859320563f1c49889751dd235427e3cc91204e3f1c465830e9f8f20145f98fc6a04f24fc4a9820912213ba6447880b1dd21ac43e24fe380f61dcc3b284510d1619f434486530d863f8c8158c91204e0a948c0502b9332439c4ce5027a01e13347d59138a01f1f2c38d888b10163f1e58889fa9f57250c10489009ebb0a9470090469a23162468885908af7278c2bd911093b301b44ec4f53834e18aa789c4b508f12b36566874e9dd32664951890c98a3002c3018c509d8f0d945cb47ed8062002423780f70b21097e1ca839704be04b43f64e0b924217ac4914bbf8972417a029c053177e1644247858a9b2f0dd45b08f9e9a4312143cf4157846a055c0064cb58e4e1bdc45948c78dde34aa440c2a520a903560a2814f01a91fae1cf86388f2311b48c446f7927e25943f5897480f701ec4c44575a546266a290c7711719) (q (ReplayFast.packedGroup 6 0x16ec1938125203a36ac23c800b046536ae23a902e99fb1dcc6a991530ed133ae3428aa283bb06bc887820e834726244c2893503ba068c08b85bd19d6247c2f589830cfa17a4551898d1b56241a675c5f3022e16f42eb85d9225a33ac3b98a9d0be617a467e8de922a225c26f4c7730cfa2c8c38a85e9006a452412288f299fb17ac38b85e91922265448490a90db24a8c5c3880299d717a48a8892483bb261449a81a303ba256a667c2f119f9281e4778245978e2f8c5d04209950e2adc42e8bdd140d077608b8209123e16f412281dd05e6328e3448cea83bb25ac15281dc848b23b44b584cd17bd082608b85bd0bae17641048d51123600d48668363071e3fba104c773022e17642eb85bd123e2a7466782450ee62a747ea867d12da2424104894a848b045c34485d70bb21dcc12290cd006909161228ca2999f1dcc6678a6f1c561b643b38387141f09dc13e8a0e999f1dcc3448ccf0db2328c3b34ccf9c5625d41528cce8347068c4c44cf393a62c5476d8f410a4a07247414bb397663c02410ce311d651dee7b188d683bb1334410885d1082235478781dc86bf025c47241dd963625520d1d12506be261449a8de90be617ac15d81a318a232443bd868b03b9068e15d8d0d0d16439c67989830346261a873c2bb21ce262a6f4c5d90bae1dcc01a86e7219a09dc6f485e91fda3242896c7730bd2314464886d92259454601a91499fda43321afc35f130944b63b3912d0e9544d65e388f8a19b1dcc37387669ac34abc44f4cf38aae00543478d610bce05440a38cf29b3b13dc1604ccf86ca3fba291c2f5199d0d7e1af893488c718047f6435fa24a256c23185bd0576148c686868b06be36743ba87411c9b24543a54d9d92ea36744d5435f853e0d7c58d88d7226a1f52291d12512b639344f9852297e325141968bf08a4716f4231829f12b6175c2ec90cd0ee6148a866c975219a254a726c96b099a0cb4726512184ae1c3a628c7750cfa314439c45f78eea1a2c2fb49f38d12155c6424463926a16f414f846312b625ac26687d511ae2c6c4c6446393e6175c2ec895b0ee61b643b3912108c644d414f87d30fea00d44c1889f04ee241c345870aa243448489ac4cd12d544861988e4d853e1f4c3fa912088c7379c23149f3857627cc726895a93e716f4903867d190a256c4b58331053e13343e98c8d0fea0fe45b989f2a2630d9c5f25125822e262271dc3411c751916271864485cb196c1725119802a498a84ac00721290efe14e83be9a87195c6a150598c1a4162824c2ef2091432e26790caa2231ba43038e9115e21d942ee8fed0069065632c81948c8b19142884df389c637ca80ec0f52039204e14f8812a20318049415095a12a03f287fc61322d1288e1578a22a1b3182c8bb506b838e41aa845c6551f7d22763b8889c838b19640e24bd9804a2f62844c50f258141760a99184a0b31c74914504b8be64462824c4e121fd410e2e9905c99a71c8466950398b52412a0f9c6f103e51f3e27787cea02f0a7c8e3500fa3620dd27f0c15321153f0e27390889f6b13848184fab8bfe40e27a9c51d22013cf62738fe09e63138c82c4e7d8c0a3d4a6cbc4b72349349e15890d899f700cc8214c2b8bfe30aa64ec3ad1e611b2636481cb22e130165be90208af700ec10e444d992221721afc977128223e46fc82a51cf62e8208bc11701160d7c0eec7750e96245460287750e961d344f18d51122a095c38586dd0e26096439d873905ee113410681dd0af6183c8ba4c518eea1d34678874b0c06278c12c8257194e44a4389435f822e1dd4045835f17222454602c5570e7124562d589e30e9a095c3e2419b833626121afc1171aa21dd4045835f15c61cec3a582f70b56278c425c2970f8b1c4c69484c886bf045c6a8838f06be1dd40458935193a1f143a6874b13c61ce412b82590ab61c4c2208ca68f8b35443ba8b911a1a256c648859313c60a5c3a6870b06561b0c48f884b0eb2235c3fc87d50582133403588e886bf045c6a882011416022c3b787390e76321c3b4828506c61b0c1c3814b06be1c742658cf1180a0bd42ab8c510f8a24e449b891511fa07a41e5892c99e33ed473f47c599220e3c67889230f8a246a678cc91071e20dc38d87f510163cf495b87c5a01e1c6c5a9880b0f8931467d5895e980b0e3c2ad9049192224d473e87cb202e23b419683bf12d51f2e678895686bf29fc100874b0b2231442d58c0508f2002c1dc91e51779045e045811706be33ec69387351b2e1dcc274853d011e1f2c7ad82f11f8626126cbcd9702f53f0e8a88941127623f41b781c71f863c5a693c35f022e022c39c854b19f61f2c178911109a6349c4ce89532586197c4884d278116045c3e58cfb1eb60d7c39c854b2222134c89a898d2292201469347cb99f6449439a87730f954496045835f0e72153c269898b04c6256a269c7650ed229fc37384d28f971f2c4c5417b89d214f430087230c4a01540bd800c8f9733ec1af84e90a7a023c3e582f523891f2e4c68263125e246481f87ca99f7022c08b835f19f644c489291110e7e153c00c893522a326344c3929d11ae20148a4c9851dd2450e9518906a26b24b449d894112723ba447e836f0cbe4b3478b513186be022c39f854f12b644944c5826384c624d2897cfe50421449604587730e7544865b988ec9747) (ReplayFast.packedGroup 6 0x423c3dd433f801e02ec37e90e70a9e0bcc39f86530cfa2d0419f914f228a402c8ce4bf9929a3f8c7d888fe96830abc2748df11f26431445446fd931a439c71d86fd01762d044af89611202250c48c865f1ea12d0605d90e70dfa003c5a0854f09d2261448f89870be636725a0c99d1222254c32f8bf88dfb1bf48738e3a8dfb439c00786fd09d237c405d8b4119b616f4726c9071f36247a66dc00f0a9e13a482a853b0a7a2d847d780a10146423c00685910c1a03b48914b4192ca26544a983cb227d02ee4c6800f0d1602ec2a58a8521262b8c3ba8e3a947700340538cda817726343458e4d1682003c75a8a8505e2424c05d91908a6713a48ea85908177006427482af1a7a3e4c1078ee90ba2175429982af001a00d407a805d045a02ea43ecb1b11ae21f44c189490cae28ea774c2af1f2613a469e8723013e00326cec29d06820dbc5548ab715ce21746ce874683072adc0c14eb58d16393400790931c7537c615a8df0837306e41074e4d8eea39320c1cb75200e060a5a0c98d001e1a2c8498c511d6a152c56e8e3a910b13a429d853d110a102c5a04edda2b22c3c1ea90409d6b003c345909318a200647748e3a906713a429d853d1f5e20ca37ec4e90c0245648e98d650dfa073c2c84e3b92b6262c476891f06de0a7471d4ddd91fa3ec449b4c6785e6319a6d5c1230e9d2dce49a895b11da247c1968b7298cb1a1477444d7801e13a426b905497f3268c494899d1ea224425acc23306492d067378b378b2240042c54ae988aa0ebc7f34ad18e9e11a48554acf8756188a442c4e90a7614f41d888339cde16423ddc22d1e5e3d7c23686aa8f4b13a429d8faf0b111d7e2a587338d1e1ce236dc36f08932fe43ac400f801e25aa223c33f2016473219fc9ab23922d020fdc7731539003e4198d51001e1e948c8413185521e0205dc2d7064d003e39281a3106601d400781f30ee636ac3fb4075855e183c1178d650d521b6c01a80f3064e22147af400f90661c940d182af088e3ad404f8d3f0e4a068c41982af0f4a3544223800f1d6a02ec847809f0b7a03d41c680350ebe099c19184ad0b260a64195870f0e1a256c344873300ea22a402f8ae9178102ee04f82af0fd2054c714832b18ca017c7b985931f4e256a04fc0f50e3a04c459b8590801f111c38e88330e4a068c1578f751d6a03d40078d3f045a16442368f88801f1c940d18833055e1e946a884471d6a03d4178868b0c1a003c847838d006a1d7c19f89510646164c5ac84c30b7a351c195870d12b6027c883805f1f4d027e38e85e905ae07ec02e8453011e13346f18851041201d64ce90911329003e39281a310660abc6a884471d6a03d4178868b0e7e3dd438e803100ea2b3c04f855b2282083c7b0805f098e1124195800f08da37742c885930b7a3e9c4b387cb11ce0dbc56887bb0175111e419872503460abc2238edc962f133458b4b41933a26545a089aa9f4f2f0442388cb23e52b3e07a84f1055e00c403a809f05ae3cbc3f48ace813f03d4278805d1a92407203ac075013e017276ec725034620cc1578eb59f2600325b1cdcd036a09647974b3788da3d7a567c0f509e20abc76e89510b220c442368fa68f4b1c940d18833055e1e94567867d1aa61dcc7ea8a7f166e2d8c3018605006a31a62ec8c0a96c70abc3918fef09de33047ac802708f206a401a920b01da17642c64b378ee619f46428f9322b21b6489491008313180415781a903112b3e39281a310661e941578eb50cfa2b3c6348b370e3a180c3028a1701ea2d8c13381b116c20d2c82e91db0ebd2d8e1578a5f01ea352451182d500b92cde59b8fef16c63d627f7c1b10c493d667af802701da288a634cacf10663ad433e87250346443c634802516c61c74301873f0ab63fbc1ef84c7035e3d646a38a5f001931a61578f5f1ec20b6c0d8808914452b3e4ad898d099a1c940d18833159e19f4179910f1d6a0abc5b1873f10ea45344c289871032241c4a4836f07f2197c6348d78a29b19f40d78ee901923f3a5b1c623091a2d8a7f7cf611da30f7c6534eb58e4a068c41987a5055e180433e858122b2359431281a903623ad419f8f5f004e45341c687e9001a13c403c901c9d6b11b45b1c3d9092a3132567c2f3055e3d7c7b082db036201fc01347a5855e3b441a787a5143a2c042d585ad13c63ad45b18f6109e203d47978733159e087c909862c943b180475a862b010e1892419c96b130a3fbc39281a310661b0c6288a1d131a354c3b98a251b5729fc8374a1d8d8619f43628819130e16043128d650d4e1aa401a825101e636ac89184f1056e37a43f48151143920ce41988d70e4a068c5948cfd13193d8e1338232998f0ff46634833923e3d8c4195161a2aa00d28acc67d18d520ce7f7880512b613344c68c511316208614e8821106545562ec83850ed1454614e8b728f4b1dbc3d25149870a45220f9c1f3056e03d4771514981e6081c01785d9225a302a7e5c5570d1e3f2a896c47503c107ce378822d03e61834892c4750d5d3c1e2eb8a2d9e1611cc3778a2d218e3c1a7f7c72503463fbc873c7750f4940be15b87e904ce3fc402e4fef923e262c4b5895b1ec626344c18985099a17ac419c29d06de20ca7c9c60d1f2527664ec82be9ec71c940d18cfd9aa61dcc53f906f19f937a601780f30b1616442478d3116c2))) (q (ReplayFast.packedGroup 6 0x411a376c6ed1e9931a620c8cda87cb189431181b3004a0f925accc510762336a3f6c6ed0d5d080e2c8858902361fb20cdc19b04061dcc8aa43b781e60e142ec802f006231a474d84ef055e162c1db8b6116b1080e0cd87731aa6080a6aac00b006a106437a8d5491470bcc4514ced8c160ad401a8a190dea33b26a6c6f5001a10246304d31870640f213fc6f3082619220cdc00f033609fc304860b0c0e34c4079815318f934fe14c870c9a63439c007867104fe181c30586090e3e1c740cd8e6d01ea393401986e31a7e0ed43f38d310c9e2bac6a64d318a7214c402e82d50e7d1f9e6978d310fcd030e2ff871d081e152c574853f0e7e030c00b4eaf93c634c2726c38d1d35353613d889098fb00bc00682b71d35305660a875684ff066c007867121ce3b0413f82b516ca00d407981530652081c0bc898b1bae481a13fc00f033619c476090e7218e30f413f86d7206a448c0768d4d1d5e31f40064d4d945e393401a427f801e431c61e90e7033609fc01780f31d5e00346a683b1078a2d8469882331d593536007819b04fe03cc0a990e70ce2431c61e8eaf1d8216f4324864d1a9a1b0c0de858f19ae374c8a7875711ae20149038fc9125109fe3388ec1145e3ad4006803504fe224275ac6711d82002475a4ec1896e12ec3244eb58bce43c466d4eaf82a2054c8174e9b9ec60ca2726c6ed045a1abc44890ce9c6f09e413a864a84ff09ec13f864a9bd3248464bc96d1f7623ba613c97712563eec47c419b801e439c0cd871d0c16181c73680f513fa07742c88b61006611946f441dd81ea309c4fe419b801e19c40ee819b16ca44ec726800f0ce2066c15a800b21ce077451780f3192e13a471b8e9b08324644660858d035216ec09291de9d3719c432681770c4a464271bc19b03ba439c15a800f0ce228bc64b84e901e6393400583b7064e05e40bf864d083246443388cc11c6d0ede69883b71a5f008c6974e4d8336003c36b8efe9c773d0448f419b801e19c4863819b0dc231443248591082648720cdd0e703ba003c3388a2f029e03cc0cd8363192e47c42c8858b05360adc2c9800d0762192455386c312b6374c8a7875924a2260c46a84cd1d5d066e873800f0ce2292c007819b145d37a62dd8233024e3cba6bec223064d309e6be8c26992f30f46f4419b81e6066c00684f1192d28be66d8aeb145e192a64bcc3d0b161644698848f08ea16ec0068125056e0ed480e41dd801e19c48738951192e13a47368b3b0b06077264bd0e712a2003c3388e6d192e00c401986e117f22d3c3248413001a0ad40e8867109ae32da64bd0e712a2003c33881dd00160ad45b28ced006a1b5c079826706460ca40bc817f0c9a106464b8023024e0eda64bc361192e0bcc6eec0a902c6055264bcca3192d07768738951001e19c40ee800d09de37746a683b103c2164437180ed0c9616ec13a84930e1937762c4858b01e6336c1d8800c9a9b439c5b0800f0ce21934324800d0dc63f94277823301e630f46a649c78826271a689c29d124107760ee8f1f006933b632581d502fe451c01a4cdb8c9a3f943244c51896a12c43244bf98c9612e4326458d8b1a344c1db4b538b2203d418d8a170e452d061fc8ec095ff3f8c4a64ae38962113a48ad0370769224615b8afe8f772d4c3dd894a90fb085414347cf92da252c4c79281121104d609a89908f77413c4c7473784ae0c9a37ec97512ca26544a9892912223c8447b44d78532093c12b832089a709e413986a8888f04bc1cb433f853a3b4a0eec19b01e62544103800c833700bc018912c801f003c04f85d30ee611442698738822f3f1c4af40bb92520a744948bff11ed027e04f81170b7a02ec4c689851636235c4028187a28624d205dc0bb1aa2003c04f81170b7a13a43458a8502fa0bc42a5801903ba26348c8895b0032077469e820f031626144c185eb10f902ee007809f022e17442de80bb18a21dd4571874b0b56278c48a84c90d161d3412b870f0d86447c6868ddd127102ee05d817d22f6447c68690131f3623f20bec68b212502ee71d898c813f05f4344800f0a9602ec27490e70e7e061c1578f5b05e61c8c0cd8ae90816101c22384e9055e1c8c6f8800d01ea027c2ea906d006a017416a83b483370bcc157854b09d218042f18603110a00342e885d501ea00d41da8f5f05a63b420c3c17d001e152c344873f01760bdc0c3819b21ce1a242a584e9067e17442ea84d70dba33b400646dd8c0a3f6226bc4e9056e03d4050803500ba01cc1da8d3106ba3dcc4278ca6876b2244193433f8a7a14ec0508407031b285c7ec800c830f003c0be854b0d121cfc05d82f721ce13a476e8df1031a16f419f800d056e03d405087230a7e01742f483ef00be061c4cf891312563a6c4cb41878d2639340c3433f8c1a11d40e786dd1dcd06362748ff30a7a1f3c858418792ca26744948911227e265414e81c7079a3acc4018ae71bbe064c6db417d931a439c3dd833f001e02ec37e84e9055e1c8c26b817d0b7a2c6c46b8bf30c362d020bec00f09d20634157872321ce41544198b61076a18440be8187192e3e2439a8737092614ce389870904f20a621dac3b9076a14ca5a0cbf91295135e26b85bd1636235c5f989490c372614483865f0c35135e30284d7142d1eee00786fd09d20abc6f88f931dd217442ea800d006a) (q (ReplayFast.packedGroup 6 0x32e44598e3f193e2c54363919a84eb248c19b899c82f7069c5a240cd819a174c13a910d082e403c45686450cd234b4284817a915b033413a86071496174c100910d082e403c37480b50c8a164c83e85a509921aa46f2824f001a1c3446486530cea320c3f6c993134e243c49e92b9124d1916886860709c627342c58c7b0296021c51744178dd2181c2e98d311a5622c213ac0cd0ba6138c13a85ff0dbe19a46688b3b158e28ba13ac0cd0ba6138c36f8cd104ea00bc56386750c8909d606682750dbe334420b85a5115a00d426487ed206522b62e98f508fdb16943f686090c8611e482147ed99a22bac2d485d309c6194420a8b3718c63f5a20bc275019a1b7c66885d309c616247048c7a84eb033436f8cd106c602d429085d309c634c45018035082e150c29d808f0a9220547378883014e162c74780070b2616947fb8f9b0ca619d48af872f116a22cc55b89d31fc2400434e892883c303c459b40cd84ea1ba430381e1019a44348078a4b08323ca43248aeb050219d40a586a91d1e08940eb40cd84ea1ba430381e1016a175c2ec9071115a3d3c38280cd15dd1c1637486070e0a11d420c8cbd1e511c1630387ed18f209f474842758dbe1c1413a81e109c62b1c3b68f5115be18245174adf8eda0e1c7a882810832193a563c0311f111c16334827503c202d42908f09010e458c63d46458062052c59b8591001618241d88ece84eb09d43348cac84eb1b7c2ec85d70c8a00d47e385d90bae1b7c3228035016a14846768d5503c2033420c864f04ea3f541f384910e19033600d84e3001218245ac8c612456163c1d5851301ee447453a82f90abe045406646458a4202d40f086530c8a164c8ae464795ce2adc18791991329191683880870bae17646aa8647001a02d40f08adf0c89191e05a8521010e457c32980b50e4e22cc4e988b5156e182400486750dbe175c2ec8d5503c2138c53a86470ece34e41408651076248ac2c7851301ee157c08a8c568c8f182433a8653016a148436f85d909c61c143b086470ca20e3c0de8f47061e1d141738ac70d6242a2323c0090762191c2c7828701ee008411b4ced8dea074c3258f4d0c9d32b62ff8b3907b62bba56fcf771d85160e5f2893e83c3078430386e903e641c469591532219078605a84e303c2194c36f86690cea160c6988f0918b61d941c2808715be164c83e85a5138e32b43058ced0afe0034809900722bd404e03e8f9aa00f1c9c45a8ab71fc2262c800d1af095f12bc8024fe18e8e26544948ce91e5533b63218703235132b636f858303c23c241c28d310cea138c01a8cad0962194486c81d6995b160c0f08f0909c646e24e3c609138e00d256fc4e30b12162c4fe80ed06260c746018035001a12c423290ed004e2b7c864458383c2138c2eb85d91aaa160c83e8577195a00d45dac383176a0032656c6df0c123f84838821f05260a1c04386470775160e2ec85d71aaa07842c18035177602d4271800d056e03d47b98087076a11e453a8d2e8b072eec0f086750cd21b7c05a8fe120e22b0c382808709c629d430486530e460a6c2c185850762194413d832522be0cac56387af200e24a22c1c6090776163c323831f050d09fe7bb851083c3138c13f8a7f0b06078253fc5ff07b61b74430872283c334c49218e0903c1160e13f85d70bb2335c67691cb19b618242ff8a7f189909fe2718cad1a621b7c3b68385006a09fc2c1858913fa3f922c1c03509c641f42c18ff6895f1ac42574ff7801a03d42c884a90962193c0eb8fe7852e1c3213fc60904fd3f96628860b188132b605a85d70bb233b459c86df195a00d43b88fc71fab138c53a8ec30a22017c2af8077001a18243918f4f0536457c39588b515ce3f547f1c995235e49a27eacfd51fb3198433188fe9fab1cbc45a8ae71faa24a467482c29fab40141a08e509f8f41f42d28fbb85263e9e264870c816b430405a4f219a2211e459b80231fed2bbe2eb85d918d10786304827f03c129fe2d28f71010e336a05ac0b514fe1dcc33886df190a2bbc3b287670bb20e1c1408f21145d29fe05a877314fe1b7c8aa8cad995a00d27cdc2af23be0d2c12883269f131db40a58b370b223d8e1d88c609ea31bcc8724f4d8c1210626c8c7731b21374e2ff8dd29e43193c3048d969dd31b7c5124c0b89c6002415b80f5181602ac4fe850b00b937761c280f31bb902d63b980b4867f0d0419f4c198bd60a74823819718313b9e03b8516935b155417989ad010e1cfa76ece3917412b762a88adc9d7f0e3c46587f91d7e247a62ecc5d123d33f670486aa94b307f4240800c816b33f405a90c10db21d9c53f8a0f1dd102d653f80b488a3155474f42c985e2296205acedd22c211441648555190a2e3476e906f016911462288d6c85933b748b082c894df3ad438c80bc85933b742718ee9059207ec7738895870e1d8c0a58591112a2cda164cedd1dd229bc33e873b05ee0b24773d06f0ed10b261c38763059129be76e8ee90d862e3486084e319221eec53780350bb21da41b191f118f6164c5048ee7061d3ba651287670bb20e1a76ed0c1195e1b9c86682771dba1c2c271870f010e132428c848b24553b9e4658bf324e93b762d28e2e94df29bc4ce4ed1a56e24e275fc341057d1cce2a8873295df175c5774b899d6a0fe438a8b889d6b0fe40e380971d7e) (ReplayFast.packedGroup 6 0x1e442c5442783162c2a1e8c5a7139d08ee38c830683fb02d44c480cd007e02d42eb807b047617642ba83130e4e07f401a43139496196c32e8601154623fa0fec57503fa196c1e841fd9166274c271803f0ba6175c2ec80b5019a14840fe823b09061b6403d84df0a261f6c00682b300fa14542af831313f50f4605a85d31166274c45d8b3d09c600fc2eb85d9019a14840fe83bd047615d424186d900f6137c28987db001a0acc03e85150abe0c4c93d85bd07f232e4213808f097e0174386858507a115d606689848907033401f80b50bae1b6403d84df037508ee0fe83bd007e033429085d30b7a13cc2898985047625242b1865b0e4e22ec59e88b515ce2adc4b58935123e408456a8b8109060cd412588628477254c11d89748a2717642eb839083fb00fc2eb86d9019a02d403d84df0ba617640fe44dfa0fa16942bb84c9093b1aac127870c83fb107c0fe827f8fb60034271827f1d850e460f980348627020c8e18fcf226606bc1f3423b8cb61c9c4598b151176222c59e83f919721f445bb84271c7e011404d8715093a3e52105c1ab041906661b689c4830706c4316403f816a00fc4c441118aea2e846fe890e818b0e1c92c403f819a04440628313011600fc2d388b1131503160cc803f055e3f5c18985a51ebe41f408880cd016a01ec0628f7121f620cc28591df05b606ac17e403f8626169c2c981c1016a0c4c2d2907d0b260444066807b007e060c062c4e30dba0d7487a800c807f0444189907d019a169c0cc80b5133a254c4d189290cb61cb445a88bb11662b9c3c7888b13a6031401f818b132a303c0d683eb12220e4474e403f9252254c066899d0cb61cb445989d31176222c45a8ae710f617cc28e823b09e6158c14e80c503160b0c1e1907f10ba00fc26f40c5819a26744a9865b125202d403d84e3018a0d8c1f58f410d3a0a5c0de808f1f5a46fa062c0cd133a17cc05a84e319a21da436187010c7245c45fe83ef037a24442a1853b237e031410541998a260334088819901160c4c32288b196fa1e92456c2970356084a3d2d07d0b260c3c3a38fef03621814301832b0d832b9400646458626169c4c545138626169c0cc8593038330144c541998626169483e85a9016a0704284850f03320abc7af8bd91f36477c16d8385223a06ac0af801b2359066618981c1016a169c2d2907d0b26044406684e300f606641ed817b082f00341aec0f503ba3c4c2c884a90e1a093c12b8f2e838302d418985a70b4a41f42d48593019a01ec0e08f5f06ba37cc316435d855e1cac64888bb1116105c8e68c53192225c44a7899107f222b41ae8c9e882f26744ba8953132a0fe48238c9f12220d760de8297230e06ac10682ef0031070606680b500f60664311862d0c060d741288f2f20e5066639581990382060e39581831169070664888b313a622d44ce897512a6268c49489950d8e3b6c1fc829d0382327a0ccc8bb111622d455b8417239a06644b8894f1a86264220bc99d12ea254c4d18a4b18210c4e08880cd09c616242c58faf0a260c4c20b84e302221624427917324b11686494893f06ca38cc2c14417816a14842718a75019a01ec18985a11d86017c360838f0e5622d455b8ae7061e1d144584313819a02d403d84e30222162418984e31c12460c0bd918e8627138c0888589082e162c0798c0313fa033405a807b062641cc3114313816a14842718a750222162420b858b01e603b44fe80cd1ff219141b18313063a00d42328c41004e1e9414b91a69497195432d894a8f4b1cac45d888b19221f3c1f586b11e191916088876c8a274a343d2441789c604442c48033109e00bc0db818d8dce0e0c3b64111819a02d403d85d702221694264907d20e21b9c32241118a4217642eb85d3019a02d4271807b022200d48af85a1222e0f6c1f1818c8223033405a807b0ba6138c08885a1222e0f6c1f185d90bae00d42eb818d89921b9c3868293004e03ac50b8fe9001904460c68521016a174c2de80cd09c604441de911701b2105c289898f12da252c4c8893707f2196c1988727116a22cc4078b151c7e2ddc34a87190615144e358899912e2253c49d8bb10caa0fe445d88b3167a274c58a8e3f084e1f4424e88808223262c53a8c9109e60e3c39588b5156e2b9c42e902109121d14458805f022200fc289855f015e01c43db87870d7a1ae44c848b19fc60b04802418d8a4202d40c6915f016a033403d85d309c61b742d08cd707b631322d0c4e31d8614442af80770373285c311418d89c606e466b91171ee616841ed818c8b43033405a807b0a42174c2de84e314960abc39190711ee21b9c248870d052a1eec39388bb11662c544458c910f9e22c42d04a4b81da033405a807b0a4217642eb8a9914961324013864520e1292e1eb8d2f045200320dcc0cd016a01ec2e984e303721b7476185110abe01dc83086228c8b0a4c38645a1992226744ba8953134626541fc865b19722c443e885a115e506e62e980b509c629d4066807b0a4217642eb85bd1d8614442af80810196032420b81b90992009c3229087052e44bc7f346458372132439588bb11162a647f3864483731cac45d888b004a34bc11481b90f761912458c6b1115b26644b8894f25022432114c2b5006a08a450c83208c8b324425787ce882f26744ba89531346265432a8bb107f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fc83e80d102f6188c316860304aa003407b86e5199503de0f0803481a303dc13f859301a2105e29080b5080b07040d3c88516b103de13f907d016a00fc60584e301ee05ec31189cf20c103de01f855304fe164c0688053038202d4605852109c603dc36f86e50c8e005422c86ff112a1da207bc03f04fe164c0688053038202d4605852109c603dc0188ac70c8e20cc0d3814b03bb204c2c841a784fe02d4290859301a207042718cd108420ec42c880d922be16845be830e81ef00fc2a984e3006a03dc4e78ffa819b148406640d18382034405a803f1816138c2ba862d135e41f42d281a70c06105a068c053038202d401f8c0b01a211942d4888503ba10143728ddd0069101605a803f1816070423281dd01a2014c29084af08090776290803f09c61c040ee4405a0fa164c6058035098a3f9c00b8453081a101400682b50446457c843844b06564004190836307d5119602981c109c616242c580f308ca12d401a4465807e02d460581c100a6138c2c580ed01e616240688035098a1194258802708a626467f380168c23269c90b897281a3070405a803f1816138c2a981dd01a203cc1c284af0b221da440986ff089d07760ee80f501ee1642068c1c1007e02d460580530aa618442d4852109c60342257c3850ed903462a9815f006a131422c844f002a0fbc20684af20620be402f80ad01a112be648915f0e5622d45738a53210e12bc494899d19d22904488461189c616242c580f3006a03de2628ae280a702d429081c1007e302c2718033005e09fc2c985a920fa184407b800900a62cdc8d98479110a2d646cc862d031606b491c8ebf2041221601f8545110911e60af8553153103de308827f0b4a00bc01981c1016a00fc60584e31ff611e41dc8623016a00fc60586e7006609fc2d2802f0382138c3088ffb08f216a407b881318c2164c29086471066029c5368b589067154c73246478c8e457a308c1c10319112e3959087116a2adc7f0427f9322070605a803f15be175c2ec803503821b9c66b844b106609fc2c983e10ba614843088b5890670f7488b8f73259203ac3f6c02705263562308c44b016a148401f81c107c2175c2ec803509c613d42c9827f1805112e05a803f15be175c2ec8035038220cc0038009176a164c1f085d30a422d6441985a90f82148456f80070bae176401a8009176a41f40e0850f0b2600fc1f086e7016a302c27187ed0c22281422547ed98422b543f64c218526074c327842f0e19302e339807a88970f7401382931e66112c5a2c4450e1920ce2eb85d915be00d401f81c107ba445c07580270526302c66b86e71ab24b220e0cadf007e2d1433f81c1106612020e0c0b515be2d142eb85d9006a002400385211842164c5da81c11311308601f867f0dce002400384e318163b0c91584790c5a009426390d3036530466a4805c9817002429080f51ee60adc1c183231a5e11e2602c6df0ce6193a56fc03f15be2d12601d0031a6d2d6656a893d134e25cc47a8edd061d09fe1c1827e968b14848c840cda2be0e3c2d0872b116a22cc55b880f13a60c3c6ad80cc9623356428a4aef81a23ccc00a82f895bf19fc50b89ae95ab400c3954647a10e1cbc32388b49533446417c80d094a7344c7f14a478caa260a066c0cd1241273e2a98ee6932315d401f46278d0e189a458c38f123e24d47bd898a8afb262449a857d123d20ce0c1907c902712c41d88b368aeb138c7e285748f230e0c22f4701807e15142a9800718151b061c280f304cd0c262ff872284533d7c114427f855e2ae213ac3b11a8d07f64d185ed1329055e20483ba819b42a464b403f807e1b6406681fd0e02022c0ab86010b0236fc35482038c4a1c341398f2c82af02d40ab803f03fa08044d386d90e0224f4066808b09c6264c101803109061b042c9907d0b4a249c52984c911961c343fc8297113e243a101c0b502ae00fc0fe8201134e1b64380893d019a022c13a859320fa169413f847304061aac49382151e160d8c409427f9f7600d213ac0b5007e07f438080cd0116138c4e683750f2209fa0abc1fd007e033405a86d900f609d436083090c0216046358fef1a2a2f540ab8e8e8d83138c018848320fa16946f284c90e1a093c12b825513be1b02184c2750e0200fc36c81fd153241f456a82039bca138c0198473040600343558c2100fa3cb418442758e02033405a807b007e1b640fe899104ea3344807883308361e440a78a6c90671b6427189cd08e641f482184ab09391e4601f81fd0db233444e7803484eb00fc36c81fd04ea1db2241c375090509d601f86d9019a02d403d8701132209d4525879103fa0804271814b0b16164c6414275807e1b6406680b500f61c044c88791006207f41008923127209d44c78a47121622c441949918c0216046df86250d521c34796829510e51e463c8803f0e02138c4c88a4b0e4e22d455b8ad51ef2273256ac701019a02d403d8035007e1b640fe89cf0ed92a662718375248606da4e7c4e3201e09dc9218c7b0b4a3e9a4c8c791016a00fc0fe8701019a138c4a689231272263c3308727116a2adc60e859306ea09fe921827e9163052c3b6483389c616447478e211fcd1e4601f81fd0402262a380c03f03fa1732322c1b11bb515d62718e028a273e0c582862289bf25ac6a18982897f2e8c42e44838b12) (q (ReplayFast.packedGroup 6 0x22cc58a8b9912d503de07b83ef1a9617a490390851969034606883ef01ef03dc84c40f58dce0e0c07a889115ae09cc6628f5e80bb0454170803f0bae174c10d805d03a6088e903899483a7457c7ec8727038322cc90381fd0ded01764c1898707063c042e9909f007e174c08a85d704360e0c7808ce70bb2355437381c103a6456c7ec805c83a7472c0528cda838300fc2e981150bae0e0c7808ce70bb235543738653010e457c02ec4cd055e431c2de872711662c546f18b99011e0fbc0e080f500ba017c59783cb21b907068638e6d001a19441dd827b0b0a0ca208ac5d70ba616f401f811518162d946a6813503a6088c373838f04ea260c13f81c1134224946c9890c838317b40e0427f92e6246c6c98902838313340e04275871e088c49e893b126224dc2f6908283a71b9c14a81d301a209d410684390e1909d63738c8f050e1d8438541a7927a44e44988a630a4904d6004803f070603d415b8f010fce0ed208ac03f0ba617642eb8d55218e086c0d3803f044609d42e985bd071e0be408a813504fe264c4908e5311dd09fe2f6827f17e2246a13fc4cd21062f7c47a41158036174c01f85590bb2175c7b3815f022a0474011812121aa163c50d8d3884eb24f449d8937125a3ffc2f68a708447258c497895d1232364c48041a787063c0417c81a7026a314c37e41a7803615647b3815f022a047408f90d5034e0c8a10dc67519d9075612288de83830d94646871b07de202c598864e8333136438c8199186106e65c78934834f015469c41838bfe3eac33681d519b6431c204910a82230a2443e40f793ca1caa068c67b1de103368e58622816b278c2bc8830814b0ebc1f44059930a256c4a48f0f12d5014e4ad8bc112d500fe068907d00a61b646f28f3b019a00fc5ce84e300b204440069189056601f402e814f0ed90166068907d00a61b646f28f3b0b26016406680b5007e148427185cd022200344c480f70a8a029429e40f78eda0d8c0a28ffd03061cac45a80f7156e08fc04b896a8307154c03b8aee8223014c05a803f1816016406886d920fa00d42628473093903ae3038b4e81a3138c02980cd0db2120c8ee8059819a02d401f8c0b00a62e7436c852109c600bc0f980e301a2164c2d4907d02be016479d821b04420a4c3ed85e90e3e18042bf870d001a1db41b1818301d601f402e80ab1a820e6c83283bd2472069c49e8973256204420d3c72b210e22d443d8ab723f618640c58bdd15c903ae1ad825b031603aa0c1c5450a7614f42178dba81d703ac79e808f01ee1cac493893d137e269a07bc38f172d03ae4c480ab0e56017445a805f15ce22c2068c03f01a2138c066858b00a60dd436c81f3005e46cc5ce84e30a2a1f743f640e3805e00cc8868607145d034602981f3005e138c07180cd8bb2175c01a805301a2138c066803f09ea02d42e9805318162e7436c8d3d01ee0f4c00682b300fa14543f680eb182103de2718d3d03e6174c01f8519090229649158d4d04e903360299071019a034683e85770435033605a89890bb200fc029818307a606e40b08521019a0d6c0d381c101a2003430780f6838300fc02981830a4203341ad83e1077a2e74013822124c2096c2f486070316260c4c2865514e506e67e18586834f2e7414987db004e003481c816101a1060e0298751019a02d4271857c81ef0d6c39588b515ce22c402f81290b0a49c2068c0eb1c4903362ec85d70722014a062c00901ed014e0e08053018a41f42d2803f019a0f4c2879223016a14841f08593034e070402980c520fa169401f80cd07a6143c91180b50a420f842848c0b09c6034436f84330dce1b942c88d111c5a2304799839b086a48e482187a5119620143c6927b0306063e84387288307044449e40d18382014c062907d0b4a00fc06683d30a1e488c87281c100a6031483e85a5007e03341e9850f244602d460584e301a247c43b640d189c60f4c790850f20fa16a40af80351e660a4c5a240cd818a41f402980b5007e302c0c180b50a42033401f80531a8203142c98404819b00fc0298d41018a169483e80b518160abc7af86c10f2200d437282af1ebe1e4401a84c5019a477c12a870c819b142c4c88458818b07042718589019a213c0188033018a02d42718053007e07042c480cd109e131421983dd18160abc8c1918f1ebe06947f3909c819b014c01f80b51816148424081b92321014e01f805307c2070429080b509c6034484480cd0dbe10cc37386e50b1216446888e2d0b26191c20b80151e650336068803f00a60f840668593082e014c06685a901a2422401f83d3038202d4271876d23e2138c8b98f2108f103360c780b5007e070427180530b12213c818858b01b203441f080cc831f00fc02980d121123df2068c0530382138c06884330dce1b940c740d1807e014c1ee83e1016a14840e08c0b01a2164c2d4907d0a1e12bc1118479110a1db41b1827f0c22249a111c521007e138c1118383006a40c41ae80ac8447254466880ac81a3070401f805307c20ef405a85211816138c2c4858b13fa213c2588fe501e603b42629031223a03446f6822306c6262413fc72b1166274c6f48e2b243d088e271918f2306088c15a803f0642095c58840d18aa611e422b805f002a44fc8af90870e5222d443d8ae721fe294a029c053038202d401f8c0b09c6) (ReplayFast.packedGroup 6 0xfc06882290422068c69280d10452017401f82110346443480783630dd2181c49e80b5054a08044d38b870486200c59a425d950e2b9c4ec84fa842308a4068821104ba3c2c143871d118d0a1e23986ef007e27345b0905084bb0344108822912d60a1c01f898512b6262c36c825c850f08a406880b500ba4434374860706c6403c121864b037a24d44ea872a84ff262c39582a5170e22d2121c6070dd219cc33a84190d523ca411ec17f03ad08e64d4872a8453034402e8a2d04520e1405a80348453017461280d08423017410080d181a226220e0c60b1151034601f80d10ac60704108898712d609fc099c92f06ca04ca108c96b01a2070403d823d2322262c39588b5156e2a1c02e898704520844121859313fa08e2121c2af00ba00fc0298bc90e8e017c1de832b05be188c0d481b10e3a297c50b4211816a00fc01a910f076d070601f80d1016a01741088f510dbe1db474282430e5622d40e08ab70cd217fc683858c848724fc152872b116607044e98b3304e908464b5805d0dbe1db406882430ca6084413a8287037a1cac45989d306c638ea108c0b50dbe01743b68385006a481c329805d0dbe1db41b1803f132a42144008661042223dc4a990c7002a10342628ff308a5090e06889870e4e22cc4e9805d0dbe1db41b182430cd209d40de8e3b050f17fc78d8c3c8473443c62040f584a208ca068c0f5007e034411c81a281a3261c07a80b500ba00fc068895712de0b8403d85f312361cac14e88b5116622fc57389d30f26377c11c8931050e0d94555883712da3bcc0e486b31735034607a823900ba022c11e80d10be60b841c79082850f2274170877119e21c7476a88950ec90346266877105c20344395427f930a24d42f991ec8453261448f85f303f9088e2ff91028437017c77e42118c1607445fc41fd853a420a0e9c79712b502d601f80b5001e1bd402e8a24816b02d44c441a791162bca05ac72b1166274c02e8229034e1bc405a896b09d233441b181d3011609dc019893515fa1c347108da516a1078e55b880f03e5074e3038fec834f1cac114805d03a61b9c05a821b12d6334413b8363126a22d455b828103c622cc4e981a7101e13a415281f3866237d20d3c08b09d200bc0199239054a0ba40478a6d0a7a069c20d843d0a9a084410681af05f5078e395803f00ba00cc8c08c910ac604cc4c284e9005e22d445d88b31116274c90389a3132a0a9432a885d1e8e0ba40478a6d0a7a0fbc0d3841b0a9a18e447b86c701264202099c965125e2584198872b054a22d44598e41101e274c35b86b902660c1a0e9c03f00ba02d4114821b12d61b9c668828106c600cc274802f03a63c8459b8a6d01b20fbc20782750446078c90389490cc226520f1d1810e4e22d445d88b3117e203c59e89d30f26481c4a489950b0607f41e582a503e629c442e84291e8e059c0f18ea684eb17fc81d41a78012069a12fc3651269063634a830c816b017401f851d016a097c0c681a284bf02d401f821b0452256c3738985131609762668935054a1cac1b288b52106229c2f48b87130d08f601f895a845301740c640e38c4a06b401340b5807e086c28e802f0066017481e8d310dea0a040e980b501c60704395915e81c740f414080330c0e038c5a5870484472594497872b054a339c45a8607170d086e02e80f50dce01ec3b88ca10dce1dc43b541f3865e0e5411e830283a700243048651034f13bc1d88ffa81eb017462d40b58bfe42da02ec5d90bae00d405a805d01ea43320ccc6070cf21bb207ac03f001e181c37885d90bae174c140827d145e3ca43578677201102d601f85d3016a03d42de805d03e6068c2b18693033225ac49a8985034e0ffc1fe872b1166274c440419992ae2594497833106ca1cac1528e41116a22cc45f880f13a62c543c98339060a0c1c6b4816f1c1e097a07ac0f500b902d64c4805d03320fbc2e985bd016a069e0e9872a8333181c37885d70ba631fc6a58704816b181c37881f30bae174c01f892f0e5622cc4e992610d5202d47cf827b1696106207ac6f10ee22eca05acb851e51017601f86e700ba003c86687730ce2328202ec5d312d601742e9803f016a068c2de80f512b61cac45a88b303a62c544c28de3130e0ff455b84cd0be621740218935131620941558fa10b3e0fb207ac05d0ba600fc05a81a304ba16f4170895b099a1cac45980f5162a266449d89251bc60d9404c8cf281eb00fc02e807b016a1dc4170895b099a22cc06885f3123e20dc49a40d1916622d44918939053e20dc22685e919e102d64c485d312d602d4068805d00f606648c880f50bb2175c50b8cc11fde08a47ac41998e5600fc2de805d016a256c45a88b3162a2e6455b84cd130a261c48f898b07fa229c1a486b90d6e0a8c15089da8307261432d8948826b292c08ac94d01ef19844c740d1931200fc02e85bd0ba603444a4896b130a1cac5e98f0e816b0e0c05a8bba81a3258c4ab896122de257c4a1865b07f21cac45d88b31116274c58a8e3f0c7a2ddc3e886c70331017601f85d30dce17642eb85bd00ba19a42ff8b6519b6192c1f781bd01a2060c6a68135034e03dc0e98d3681ef258c48c8365216a1caa068c5d70ba6176402e86690bfe033466d405d807e174c2de811505c201746058b651a9a03d41118ce713121b9c06880f683a7))) (q (ReplayFast.packedGroup 6 0x19c42e685510a8e164c5c884af0a3213942768c7f2321174e29984910f8a3dc471b82988b9b164c2e6803f0ee61d2c21e45cd8b262e4421645a1907e3c0a01cc039085a3bd42a584af0a4235443388c670a3a241c476895b130625e45ad893503a6133c0088665054a163472588490bda2cf44c38f6d0851126e3039108885b19c4257803918ce14744c6890711da256c4c1898b06de16842b1819b126a0a9419885bb0b3e10b4408881b11ae0c1c5f38b1b15b204dc0ad442d926a0a944768983100a20bc0dc82291d9206f40e1808f148a25240e980110cca10a42168f03093627422ddc2a500ba40345b688cb094e20147648d090f611686338836f131612bc4c1895b087a25e4267805d119623144238a7b0eb21b0c2c680c31b7916364ad81d309f5017641286b1130e181c36b8f1f00ba192a078cb1b11aa1ac442d89870ad6181c36b8c3e807312bc01c819b1ad6148421e80f112d62634476895b11462c6c0e9901f11ad14863ba8aa481e300e40cd835b1ad625ac4c6897906de2f1c42988d71e2100e60808039114603c46a88d6b07eb23b44b58245126903c633884af020200e44518907131624d407886d70a4104064b584cd12b500e6257858d015e0bcc5ca898d12d6160c48389491316256c4c181d3126a0cc415280391022206c46b8305060e0e5c9238ad904d6040201cc935054a211c40288530faa13fc0dc8f6b1b460fd42f7803903861e0404d87aa8b1b12bc338855b0765161e6fc803f06b51616193832102963b92276c41921b613b22bcc95712ce1f2c4ac8f1514aa1d621adc57906b6255a2c1c36f1cf116066b4920905d915f64a983cb132912be25781a91bad13b63708708895f17fc33884ed095e2b3c6cd44af895e13b22bcc35b199113b62ff867119d613b42bc87390afa16042a885828b03436c20c858103ae2fe22c1c6710bfe33ac2bc857d0e722c8c2768cf50ab5160671b8b568afb17fc5ae82008af31dd433885ff001a2324159872309e213b43b984cb087a35ac2ff895b1b822632292c033053113e601781d689db00342ff84ed187512be2ff86710c461b8c55183ab1fb50ece292873f05e623b44b58097190a26341b78ef513162a1448384af0c123184290864b07de0eac20483b3037a252428b801109f2017c38c8b928a4b3bd44c5873f05e623b44b58097190a26341b786c30eb2235c402885313f20bb438c81bd0a4a144c4c145258bfe2e2c32644af9dea262c4c185131dea262c39f8a85120e321417984af0a4323b44b58097131a0dbc4ad8d351036232c46b8be716362b646368d6b033624d441283310b3e056a257c98b1306144c25788ed12d6025c4c6836f0c9606f4176880511ae2c6c71a910a8a271b5c71544af9306262c3038e2a82bf099c7f88322823f047c0a0815e88cb2c6c1b791ba86070c0c2de8a33011e12bc81085931932017c2328aaf0a2512be25788ca8607151c270852100be14542c983028a432c6c46b87f91161144e1c78c5c89b3205c53d881b100a2c6c6e59066814f138429f853b02a2029a229c453110512be4028464893b0ed41c64465871e419a025c54708ca012a241cc47123d11e615a8d7c88cb1194237c54709c2396c51944658a8e138405384538062054458290c2814f220c0538515001216bc1f3444d8d161dd46b6404b89c2145c879804b001228cc94b853e889715542738ee687ef198439442c583160b121f9c3f307ee270a21ecff51315105e75185f8854339cc15086bf080b17ec42e43ff868221e21f6c6790e75056e1ca83970516056a1dcc15107350ede6718026875f1c7c39083ba8737178401f85e68723176c29d435b899e13344b440d7810a0bcc2aa907701ad09e61ae8623006609e41ad870886bb188c694871306b711046df4349899e2602197c19710fe2a3c032806d1d310c0e58d8b1f20410ba61a0836f16ea091c76f88ce85c30dbc7c382b7900a091a155c6010c5606c40d49057091e009a151c967204e265a143c8c30e1504b61528ec6820304b4080833284ff1adc35c879e8487217459382e6830f1b9c3b240b58cfe132202ec1d702fe1aa201fc0b5007e003c02e818718b1084633c8bc283470ec420c41878ee602d2078c96b130e23b44c182a5174217b473d40b5816a2622068c80f17c902ee0798b36816b017406880bb030e02ec0d1858101a2068c07880bb016a1b9466840b589d201745a986dd08de02d2100c5ff0cd219220d1c0bb1e0e03c48c840b5816a017401f800d13fa2d841198a5f1d5e3cba0c3cbbf22e63342078c05d142a02ee05d86d901e202d401a80bb229224d4068805d09d202d401a80bb01e230940a7803f0296162c2c8846d0b76049482c836304fd04ce0c3898481e3017410080bb81a2017405a84e9006a090c6688769050e1bfc108808b034600fc2b1813301e2410c553853b0866028c0a48f210ac21cac2c583b908a622d42c98017156e2b9c59f862d1546062c81080ba81e300fc02e80d1016a13a401a824319a20a1c108808b0d860fbc15182ab080e3c8459b853d01e21534006872b0bc622d41c78ae716e50aae1f78513054726146488a4714f10a1e068805d016a00d4777824389d2053c0a581dd14d908a612f82e88423034427480b500ba00fc8a981a3006a03cc1db800b166d068e02e8ed481a3) (q (ReplayFast.packedGroup 6 0x178e2e08b191e21178624a81270b71176640f88c484e31d5c138875a8baf18043a58623092a39fa2e9ce43120917364b68a07126d141e8b9876709761da2251ccab0a0e42e2172c2af069e42cc66c41e7802210aa09ccb030d9e128c31f40139166274c0e388bb1116197431d871705d60b9c09c85f50c7e385c58a878f05ca025c04c8e830ef2004c0f345bb950e37ac42e457d8322136c42e447f86221aaa1b3c47f0ae104fe127820c81a303740ac83670b860254068813e8a5f3c542e08da68a272c748a840bd94de1c5405e42e1853a0b8227cc78104fd13b60128532893f071c14e809717122f8c7e043ff86de0a741ff44818cda193a216c2f101e1105e345873e879f145c24a8c9884d71c2c1358708878314e40a88cda83830cac77b4039838200e21d9c54705e6035c0418ea4861f235c4028bf305da2a4432042bd8bfe2d746cd42a19bee36f405190e8821f426c28a403d956e2a1c2678ef709f6093408784870f361e1c00f87b710462264187803d00de0af4150841710b900f6001803d079d0c3e54384cf09f6121c42d83cb07821afc150806f007a00ec42e869721950a8654384fb090e27ac15087788597000c01d90cb1cae0b1e24f84608387138464c851707c616e202ec0f105e60bc40e084af0ce2070c4c1898d11da01743b988c509da25ac8888e2a84d71324012829883df00842dc41c381e20bc43a18753085a070c2a881c1095e19c44c183b300ba272446281e58b7a23420e1c0f105e21d0c3a9842d05e60704257867103ca09ac4c1890711da25244bc836f00ba004433288cb118a233c3f2880514f61e4c0f78b1b15b216f46b585c71466023c17681c30d7627040ad83450efd09ae15784e3187a44dc13588d5156e1d1c1958e6d16c62b92135c4e3187a0abc89b836f0c12138c3ad85bd248639ac03e8b63152612020f2c0f105e20bcc0e084af0ce207942b18983104a24d447688cb0b7608fe40282d083cb1d4c07886710b060bc43a1842d05e6070425781e5047e13844128935156e387211fc7530b061d0c6b58b1b11ae235455b830f047e25ac36b80971a69079607882f10ea610b4179854709f103c60e084af1c7a36445ca80f103ca0b1c1354217842e0c12135c98d1316256c4128935119623141988847100a29ec40682cb0ac609ac4b58bc903a6228c168426b908e0da44ad854b0b1a1c5438c89cb15b20c1413590968597256c6b589790a960b26267858c858f07940788b951b22066c6b582c9131507961638b951b2207044c5898d12d60794164c4af130638f4715867118fe181c2978c3c858f12bc5ca80f11b22070416388a3059225944d5857d13d22f22164c4af0382364407882c7114614744c1898d12b604040e9900d179224d44218847033629ec40f8ad3119625e43ad856b0d7a11fc6e142c781e2364428e898d11da04046778b1a81e319c471e8b951b2207042578fb7114a151c00c80f1115a260c4c688ed131625ac1b78097058e2c6c35888d7130e1b5c69a42c7931625ac476898d0b7a35ac83e82c70592144c71c882481e338f42a38b951b22070425782cb131a35ac4c1898b12d625e426a80f089f335ac58d88d7100a126e4b582d191da2e8449a42cb9c7a19c45ca8d91038212bc16882cb0d861b5c24d860918360abc2c1898d0eb2381c46a449b89c622ac24d42cb89c622ac165849b8f720032165c4e30a8e002c3048c610c960eac20982cb09f20e6c60d82af24090b4625788ab1c7a151c452867105a23d8c7358c511ed10b462578b950dae46420e0c4af0ce207041788a85172a0b442a3843d09d217349038c7f082a126a2e6c1c105e22e544c542d183820bc45ca8671150a0b444518555087a174c2e6898a8ba71c7427784f1001a07446cf45cd8ce2070454282d10aaa12bc4c182f1172a173424d92068b9b10f42c986b10376261a168c671095e07040fd82f1172a164c4c688ed12d60b1c2e685bd16362fdc16845cd91da25ac04b898d1e2a25e41b7898b1306164c2898803100a203c46b875916361b0c16489350e8a1ac41528305130e085465f42c9855e0b22289c097131a3c544bc8ba11f0e0b4449a829b059327f40cd82c91c6a360c89b800c858f025c1b7885910a6202c46b8ba105da3c443ac8b1b126a06f44bc86c30b7a27f4736864a838319c42e681c1007e36443b986df05e635b4476897912d61354163885910162e8449a8ac3144a1c241c284ad073513b601f897909aa2c54163cbc70b7a3ba20e0c5930b9a070471e82f30ce22e44257898313160ecc4368c991b8a01f40068f4b16ca0f9c01284910532144c38641c18ce2164c2e68b91095e15542a381c1058e2b944c58983131a23b44b5836f09da1c7c14d82af05623e1c49a8b5f001a200c3a286b10762203c1828987042a28a2276cae505be1414391913721bd0b4667f8f86858f17342a385510ce2164c25782c7001618242728b5f07560b42163c593058e1c7430581b5004a0f9c9268518858f367c7d9817704aa32dc5af41c18b9a15442a384af0ce20b1c39a84ed05ae0b3412c88a903823ecc0058d9e89db173425782c70e6a22ac73686710b2617341638735095e22ac27682cf0a0a1c8a276c2dd220e1c84158851916be0eac00642c78b9a154425786710e760b5416384ed0ba600947ae87c489db) (ReplayFast.packedGroup 6 0x23434486710d16194c1ae87750e3207541ad8a0b018a07ac12e82a30586071c1978b25069210960c98eb2865f0cbc267808d0d1216040ea835b141619c4345835d0eea11042908556865f07544ad42c392fa133c4af42a3928e133c4a1425d92f6133c4ae41eb920a133c48041d58b9a132c2c0808d0d121a2c00d86710ca60d743ba81d50aaa03040f48ed909aa01944bd8947120a24744be851f183103062aa808d06ba1dd4592873d00ca16f45198a8b0182145428b85af1c9107563ba808d0d1219c41ae86530d1617342c081d503d242fc02540a78a7614fc05381511106145a0f4c96d128a240c4b789312546064c85f891a83ab1c6438a84d5128e24144758eb512f9069e81f896680cb0d744c1806500db0234338898480cb01b448f85eb011a1a2c338806514161a241ae81a70ea21734151882a834f0a74505836f13ea1604046868b120a34343a088fd099e1734480406d923e1dd41ae808d0d1619c43448065141601b4046868b0ca6241c0c9c80711161e3c401887b0bd6071c823819703d610946d0406d9296245c47f894d12aa0a740cb81c71d66303440140658b02023434486710d160d7403285cd071e01b44a58945128e25344fd84d50bd639ea036c35d130601942e6808d0ce21a2c03689311236240c6b0896e80db01942e6838f011a19c42c0868b06ba1dd40368923127225f4768836509aa0cb43fa880d103e1f4c18285e9192208543a586ad0b26289a036c35d011a1a2c2c080650b9a01b41fc85eb208e241447d84d5168101b64438ae700da135448e85d3126501b6446884116ed019604686710b021a24345865306ba0d6c032895712ba250c480895f24fe071c1fc81a710a901963ba874b0b260234344858106b6075405786710d160d74036894b122e251447f894d053a07a42f58ac5079a065c0c98ddf0586097403287e30f2d01b63ba874b0b26023434486710d16194c1ae832f1242344c484896d131e140c1fc885110aa216458b8a8715ce2cf4445880b00da17f40c98d210f9d0cbe3ba874b0b260234344858106b61a2c1e591131086213458a87ff065e2ddc3b581e912050cbe04683cb0b0219c434586530eea248c485829d03260cbc23e88108dc724ac4cb8941122635d44cf464192da24c448d89031aea25ba2ebc94b122e24b447f8d751299160604686710eea2e3400741d5811a1a2c17b87750e7a0234344855b011a19c4345865306ba1dd439285cd238a141c0c082b90d861b640ea897f12d2241447580bd12f907562c0893506ca282426a81d5123e09146ba88f08b9b1dd42eb874c8b0325b42e684d512f5155e3dd898112f6251c48288eb1266256457d897c888325ec4a38905123a23ac320895886932474267891885731d9c0a98764830300d41cd86e7144905ce0a98766818b0d244b3409f92de17044be408d811a1dd43a5874d024e1cec39c8173004e3a0485582570e261c2c69486c30f8a152c2ab8551086e204401f809f18fe1b8c32680c503021c8c8638a2b05ed06060c082b8818b06f401f84f1018a160c2de898d0eba235c4028580811b1dd43a5874d024e1c7439c8173004e3a0412b87130e1634a43e28551011a10dc408803f013e31fc87486e31cda38a406241738eea049c01285af092614cc0b98a9d06b10d763ba867d06ba1cec3a5874d024e095c01384950926329c0fc853286bb19f43ba87130e721d2c3a69079024e1f14013844104b2329a13cc35d04f21892418c67f198120be77f89b887b301fc70c42cd859a0f64315482391b615aa409c153073520463a58db50e9909e613c82550531200601f85b485572a943a5874d147a049c155407980f200323f6cb670a650f962179126857b17fc311873b05ee363415e83e50826472a3f3c4bb07351f964dc8c3c8fbb19e484947db922a0ed40c288608fa30bd47db47b7896e054401a47a58016182c6cf475f845e1804311875f193a32023ccc6890e7d03365fc80cd0c991e5e32c879f0f323a2a3c8c9b906111dfe15783268ef70a9473d8d688ebf1c7435484b50d591d063bd8b1a8bef125428b45d7a1561dd455f40d38aaa0bcc04180d2874f256c49a8985054a42320b9c19b0b661dd40b94285864e0c840a5838c82e7066c2d985210b260a14345817306b6256c48f896b053a144c17a874107da25244c2805913e221444c188a70bae261a0b9c95b14163a843af8979123e23b44c684cf053a0dbc3bf884314f6274c40f87d30eba120c7598ec90ad605cc68483a684bb2a1c5e08b1d04b9144e48f896b179623b2142c95b0b7a066c2d985130eca1da41428385142a00d2289c19b0b6635ac3af85210b2625e4267891f0efe21343ff85f70a2623b23bfc4fd09f601ac0e9852311d91dae48b8f0f12351d464cf891325462502313c22f17c10dee368837b0eb117d62fa8dc6833f139c272800d0e3a0f84313413f833e04fc933470588121c061e9844e8dfb189431181b115911bde7608cda8deb1c8479c46ed8a8614f420785608d83054c64945e389aa178a34bc51b0a3213842af46958dae181c386848b0d4d039e073858e8ccb165c4b346478b2e2dfa320c06b032e0a745ff8a83151910362068d4a8c7f181c72e463b8cea075a308c6c30c9a06f422445fb8dbe36f20bbc17703ad17e63398b4c8bdf3c442f3ca551e29)))) (q (q (ReplayFast.packedGroup 6 0x6c4733851705b60f6c868407191460b72000c071000215ea455cc1b03352296452889999560d5444c48a59156229456687998c0a1e62455c76b11531464452c3e30b91226665581b111320b7c451c71f1366434244cccab0362143c3158e7d0f3122563b287670706358a448cd0d033624d209fc1d1027d223e441904d07ce145a446c82f1879170e30392148a4f048c19240cd9b66033204ac4d50b860254293470185de155a31ec4070e0118e631e826f0c71111e1b98446910b1dcc6a988818182325243ec6b919c23c5c7388bb690f316746854861a43a463242ad21d03b921362aa8ab2907f0a3c1cc48378dbe280a1e5c4cf07963c62419c72b14fa3cd2415d0e9196103de52580f6903f321468646f78b2e00f2202c2a70809028640f853f0a76028c05086f6903f1c744db89b89023172c7d24393854a0e4a0a4c8110292001a408d293029203e2406c49507cd201e58186cf1dd51ff6337807a8fc30a741c047df8c7e0a1c6fd47cf8b8e0dcc3ad45cd80d6064a061c0c30b991f3645180ac8f8334f492645e78bce3a523dec5551f7109e62f482788f33180c926479788de145a181c54700962ab4181477b8aaa1cfa3bac6850c490b2e2aa84168057133c2b6856b0596038401584608ed7429c0d480e88ebb017c8c6459f8b3e121c7cb47419f421adc3cd8dc31d721d62392c6bb21161e7201eca87007a0cf20e6c7df0399085e304860b0d3d05d615287810efa1eac0ba82168e271dbc3b3471181d21c8a05fc069017d0d7e28e835e8cef0e3c5b944eb89d619da075c6e901d51c1e0778c7c885b26e470a40d389c6034a1d3c2b1074d00e6216803889df13bc4e344e79846410207ec6e917d903a627280fc801b03a400640ef81de0032039c073001901de03b800c80b7016c006405580aa0032028c051001903f6273800c809b01340064037806e0032004c00901f903e600480f8815300240544007800e03e22cac5410a7e17742ed809e8793133c2ca83c916591bbe8208b0e8dcf1a1470f46e380be0cf233bcd630a75015e02b80a886bf28842938b7706bd12164648d3b0019112e7c2895e8767443c03c82da85cb133456942c58e9e18b419582c480fb049465585a700fa094417243938cc64092159d0ef2209004e45d88b30026222c4e98b1520d6411c04d87150e2e12146f78d090f55050e2f988a717e9034e04085a90a2902b604182f30aaa006c06b8c1701a6050c22583b3015a3b6415983e307262cac16e444b81a60bcc2aa8c170286112c87d80ac8c8348cc83e42b7856e3d02308c02f050917f614e85fc89430dbc25045fd832e175a15eca5b0a4619ac2ff8de70aaa2c8c15e8db1019902860508e6c8baf091c1a08d1a8b9b19dc207861115d916de0a98a2e8b3319f439f458189c641f42888515222e0f742db455781063a4a28fc5510f31140e4c284f18f9a2632232c36f1255078627181e10b22473c879444180964642212c64b03ea1c420f0c4f1001200c40f040658e3e0ac403243ed8a7a1f0406743a785e226c21aec41518c10d26091825905ae0d62197c09708c90b0e17a83ec85471dbc0d3425d864e0ed411941a7a1421d2a062c0c502fa012c0d380c50a9e1384274895b1292247c21e898b120e0a740ea83411bfe26344c1822b8cfa32120d3c0c502fa069a0f4c3630ed1075614e82e8834f03142a784e109d2247c4c28907053a012c21e898b15661dcc174898c83273fd457b8b74818b1384274804b087a247c476895b12f2262c5ba806b15ed02fe05f859913da1ef2060c5db2059027e4dc822b2149023637786f1006901b6275800b0012152c203853b0a7e054451d4065856643c45af404b818a0234344868b003619c41ae804b0182173404f8ed90bae0d744c180c1011a1a2c1ae86890036012c04f8ed900ca16f433885cd00da03142c086530eea07a40c98d430d86321c37185c103a9064e447880b0182023434586710b9a04ca060c19312b5027e02584e10181012e0c9808d0ce21dd4025809f217e257a04fc04b013e1dd485f409f809614840c980c5011a1a24345835d12ba250c48088e7125e1c1c2f582a51d6a1dec4ab8a0b034d012e0c980c5011a1a24338868b0ca6097402585cd128624044af88e712321ff438385eb00220a743f0404b8326160404686890ce20d74161894d12be012c032809f0546267a161c38f04ba064c062808d0d121a2c32985eb065e250c48088e70ffa1c1c161432f811a19c4344835d009609742f5838f018a1a2c19788ff12063a5c46f432f811a19c4344835d009609742f5838f018a071c197894511ca025c73d82ea865f0234344867106ba012c12e85eb071e0cbc4708eb512350cbe046825d0bd60e3c0628653032e0cbc6ba88e2865f071c161c0110fc109760c9808d0d1219c4345835d124224244a5898f12ba23bc025849f12d9064e0c98a0b011a097429080650b7a3c2450a838503010a8e50580c5011a19c4345865306ba01941c785bd144a1fdc3618c910fa619043fa8e011da1097612e808d0d1225220c9c08d0d1225240c9852104bb13cc3ba808d0ce20974062874b0b260e9a12ec35d1305064e0c9806c83d7274c099419386ba260c48f808d0d160f2c329835d120e0a740e381931d6620aa0eac97b120a25f44c0891d053a071c21240c58b02) (q (ReplayFast.packedGroup 6 0x89c90e877e90cb1ae435b879a905f1af47d0879a8fdf22cc58a88bb111614a617185288b47168c4bc47df88d61a9a3c1c7830f911f6648d84d512391f4651f89d31865091e123880510411ea61b78f110dee23523cac88711162adc46c8fa10f9e1e722fec5fd131d1e2e6ab82848dfb19f437e47759236240c0ea897485d32484689890905d226522fec923121617f44ce47439fb2301c484467b8cf6264a36dcc81091e241235fc70f19360a6233dc99b0bd619ec4cd469987f2004c396467b927a31dc48742a19636267a120c02311c105260a4853e813b1534150840f10da3d5429f4045901e0a944e58b1b06f2368c75b8381094e0274016804500821fbc42e8cbb061a090470243a5a1a21c842a9808307490ece86883b2814319ec207854d0141192e3b287671fda358a2f7c5451c4d16de1f087990a2d0f46361882e865f2a040d68caa85c31c743028603122904c6153813081cb08bc11380ef01ca11ac0134209a0361a9a0ccc19905ea36420ccc6790c0e1ba41e8898b007e25e40cc832f12d6135433c81990dd2181c32581d1065e25ac47680970c920fbc0de83d1007e14a4428885910160b441758fc105c21c5c48f871105e210f4104895a87a3192446788d0865f358c77442e18c0e19e482082e1131a1ba432483b101f90b86820829b0c0e19e4170896b06ba1054361864d037a1b6a170c60705c20cbc4bc836f1636235c40288530bde287c33c87530fa234141f7864d037a00e471d432f833622ac3e882af11da0cbc48f42e18c0e14743a985bd1ad6066c45587d111260abc47683d1123e0b844c545a3812e179a165c2f50595067e0cf8e108afb1e6428c44f7801a009a0d0cfd1034203a2260c3d30a210f7e58584c11fde188c5cf83df091a474c65585c8898328746c5449f8c0e10a636b82878d521c2c143827305310e961e98516868f119c35543398c023fba19bc6071d610cd619a859d0b361e8a19ac747068a1aec3d1430b8f2a22ca125ca7f1ba505a655b83370e8e12243c5824b101e0a7c1b484c1161205a408387a30f0e1e6c44b8865061621746e785a28617092c30b86990d7d0b069498542843b087455b83370e8e12244078ae7053e217419a83471e863d1434c90ba843b2adc19b87470912203c573829f17020b0419a824b09ee218c214879e82db18048f34001807e25e401f8005156e0cdc3a389890672260c3a1843d066e2adc3a3859d09e612244078ae7053e290c160818b04961e8c3cf87ef0f6a10a442e85e90b6e05b445c8625077a0f8432989490e5222ec59e830b0002087400883a51b1d0c2e4078dc90d320c2a214c56709b605a480b43a5874a10a219cc03f067225e2185cd8f06150ce655b83370e8e1af4244859d0f3e2b9c19b829f17023d0c2be40058672001455b9207101e112c19b87470b26127a2dbc24b0fb2254224fc77321821fdc36c876706c6054c26082150d5633f42598dc50301112e24f8ab70e86112a002c005093f00fc19cc33913190016002897880c33b042db40058fbe2b9c3a1829f0f5210f42a385510aaa25ac476894909aa217452185e9031600144c2849f0eea241a002c4d5053e21745738a4302da062c2f4833700c2025c3ef85510a8e184c407862f0cd62d541ed8d9f037a3f0440488411e4e02541f8817500091f7e5738ab7066e1d0c14f867d0e8e290c16085930316017c312871d0bfe1454007843c8ba7062c7ee44bf8fbe1aa2225c43d18390ce64078ab7053e0da45ba84c1161208542258613240e231c433833912be003c2f5896312b10ce614f8ab716ea203c1b484c1042a112c3099207118e2c240838489067212fc2b18862897f2adc5ba880f06d2130410a844b0c26481c4338b09097e184c573829f05760bfc2e989691da112fe17f830312d6112c55b8b75101e0da458481070912130414f833915ce0cdc5218f430f3605a425f48c7956e0cdc2798ef712f2003c433c607118d112e55b8b75101e0da4584810709120a7c19c8ae7066e1d0c52182c10f46062c44b86bf0d26481c6eb886709e613dc0078d790895219e55b829f101e0da419c8b7509122c2408387a3112e1afc2608699003e219c2d1cab716ea203c1b48b09020e122414f885d0ace168a4b4c5eb12c7159c42e49518c2e393a214c6670851252e2ce8abc928f41f455c82671cde28ca20bc551082d22b634589ad003222b24a2d041064d24ce3908f91137124963c3879f0f921e041d08eca81cf431c093812301ce11d48c6491580ee145a482c00b0c1e238243ec6b710f9230612c8123004d2226863921d0b1e3cfc46041c5838a1b441b8888891f734644ab48f79e5a00cc64e4435886a033a1efc60116162e7c3118c9d07be0f540198f2d11c1135e26b870c91eb139428a851101020a42038c08300e1223e2708547218614fc0a8888e91df01dc28a48eb87b61bba472c14b000d238e1578d4f0909238635486ad096a11da46fc033005e0e6c69848d1990e16dc389455792d625e448f855711d9233e25b8c869193493416d46438c12182c9264537882a14dc321910a8aaf135414e8f6e81af0bcc2aa80d70aad17f61b785fc918f1b5c35448c380f24632460c8c1076a162c2c784b30069230607989fe868f0d1c1258e7491631c8428848a38f9e1e9c75c8e588af737b40af407180e2) (ReplayFast.packedGroup 6 0x21fc8468843108e1af40b58a7b1196397c3e78fa1105e49e40e287a68b4325244c18533099e195c27981d30ee607ec4838b2511da16340088849017e1aec35e8b3d003e1682299c96b000a27c2277c4f309de1dcc6c882b115660bcc2ad44ef89e600e202cc00500b1139e0d487e4897f04740b144518096262a212c0ef0645104e4b2843d13ed033632080cc86eb11dc355423d84f608f2159c6df1dd214a413542b18ee619c436f8ab30562289406085dd0a6220aa158c773158507ce01f8383045a3cdc355848f0b7107a600584132209078e01783851d3506de30183ad0c4501d61588f90800b001404587731ad5001601f898d00ea24d40f1868b036e017448f8005100623547e489cb037a1b0c31f90f9088106de01f81e30d1601d449a898d001e3f340db891f000a200c29941b783c61a2c0078fcd09c601d42de82f115ba22b400c907d18ca481c69e83751d1e490c92d81b683c701d449a82a5007e26344838d0d00ba003c4c292a310062adc40784e306d216f40f94075833601d427181e3130a19c49038a7f1671078e01f898d06de066c03a898709c601ec78b86b1130619f436e81e300e20abc61e80ab0c061e6443041e3923e2454770877b05ea241a03ac4e300f616f4449908f1be2009479d91e909ce01d490e8593123e099c5ba83631196201434e833f011e1d72045c5bd011607a44c387f71ad6078c49a819b0e72154448741e383d2261c2de87f71ad6263417f836905660a9436186d7248e003c46a84e303c50ace2de81e9130e1fdc4c68d6b01160acc4838a9d123e00142128803001e114429942b383d2261c198808b084a0acc4c2442585fe181c25f42b390e20a2438541e98b7a10946b58187126a0a9419881e912f20acc4838ee9130a17cc9518803101e0c1c2b48c76884b0acc483808b007e26341b78425123e1ce402e89851e2e235c5f9800f18ea154432f8948884b00fc4c6836f0566241c04582bb1dc2109478b89850e76213417b4425807e2242159c785007e2634159893506d22a74349808b09de003c22085ff14b63a3429189150ab61d643618201086e1092277c785007e2634159893506d22a74349808b0e66114439d89150eb23c5c3618441130a30ac10085ff1b2a1092159c785007e263454e8693011616f40cd84e300f61ccc228836f123a00cc42589151e2e11044c28a7f05661b7427788549097138c25a858920fa1694425491d86de00d414a870b0d861d6448ac8d7100a14ca3c2c5bd1ad61e140c389348f0b2a7404582ff0e760bd44b5891f05a2001440141cd8f0a0732045c5bd01161a2433e8915030f1da43b283850dca061a48ac9830b7a35ac0cd8e2b121f01ec27188931be2423c1138f3b09ce1aac91090192241022e2de890f1ad619c4045490f8b7a1fdc829490982660bd416849038d923a0a26fc94909be2612208c411199911e62d78cab0b4e42ac84a847891b30f841708c3891a316bc65585a7044a2412467c71d0a291c0634684c708b10f6600a82ef07b21c023d1c7a30fe5065e33181971529114e6e284531931231e82d875891733b8415b8759115706f43618274912f21cc6a246e18f4e21921d7c3af208114a6019802f073511be38c8a3f162a14a21e0cdbd1392297433986e10781114e229846e90db0f8422a845909563e044d7426b8ee6289413584ad0e11110e0e389f51d660d8c221898c8ffb0abc117871080e3155417980708f8b3ab42f2432f8d0e0cba3d2c687065e1592383c0e90a31128e25180e88df7176c7da430189c20c02342c0330dca34fa0f7c02503dd19b617790fc80e3020c0388d2701d11906019802f18d118a617b8ab484b71d3c12d8caa8a6b40548c6445fa3b6117a299c8ed12d6025c24141878736061c01a452581060bbc83d84f482af18240ab44c98a661f1429284c888d314d48c641e183c203a21e2c9490cbe2612105c1ad150107fe1f0849303fe2a020f0c1d10f4907760d78ec4839f1c7485e80e882f70d24315415382a22da2073c5530a35035630186052189021e329820b0e8501ee04384e300f6169c56883c48177138c0e781dd218501ee03d808709c611d43068641078901ee03d9190810f03cc05d8b6f0b4e3a3c01f904104ce021c11386110696053c2c984e31be2463402f898b067e247a05dc0872082138c0a981511572039c1e2408789c6410401880bb02a603cc1948cf70e0d01ee271808700f603540bd40e781e60c8c133846d040e039c01340d581aa277c0dd822720f903561ed86030016021c03d80f3005e3a6c15786230ffa1bea043c0f3005e138c36e808720fa3a3c1e2815301aa14640bd846908ea009c11981231d5905ee36e86ef0e0d035627183db0dde445a043c0f309c6021c1ed90410dde47c4133408789c61b74079808704ce1c7c15786230d0a1bea043c4e302a619f4436407b82a6138c06a808710da01ec271815301e63a3c06a808710da1ff428b8b6f0c52053c0a281e11b32315c336408781e6054c747814f09c6021c1ed904102f64632336c5091b32157a0f0caa70612105482040d581e6054c5b78e8f0c52138c285850f10da01ec33681e10ffa006c17c80d483c3138c0798b6f0a1616a47e98fb90dde0782436c0310c4631ac30180ba8c5316947cd81b11ec2302428787990ffa18a203ac0751ebe))) (q (ReplayFast.packedGroup 6 0x1544344844e830b0abc69d8df1187a31143e0918d029e061404686ab044e0c44792408d811a3b920c2c6a50efe3d7c247848d0a3101b601f807b071a01b413e877f1ebe11b4798406d89c637c403d803f06c644f41c68ee50a462dbc2c78475242a144c30384e31be2061403d803f0736114c2a3806c8a4700fc4c684e31be206144c5859320fa3cec90a87db0c0e0cac3a38d67118a15dc53d875b000a151c519853b21623ebc036c06d05ee147a1b0c12706c1144e074855511dd13fe46588531e2a25aa15bc5110f7a1462087c2b7021d13de6f084fa89e33bfc35483c50d4e039456b44ef8c021aa461c86a720324452273c4871b6d13063cc861f225512be38e889907c615f2166c71f059a4342250c083238511e63a7832b0f5d079e2ff8c5b03ce0f6222acb07044e32aa0ecc6d90ee207643b3444b837a194c4eb42c18c1e183435284b309620b043bf44458c1a1a9a096cba30fad024e049812d0e5d110e0f98d62887338d45f444378b6211e20b4c16924d910b666e8207029a0464003440f978a0c121ffceb71efd078e0a681e287b31dc456140b982b2024c05c43d18d6a1acc3cd43c59ebe0f8c31581a905ae1c1a123c0e90982091a105c68704150d9e07484c103f50d9632e8728822322fc3c988b313a622d4407836502210ade47a807682230a941988b8f1abe0c140de811082e30d0415b829d02e10c3e75e88e0858b368c764809113890b0e14e8eb6827b04f413687b081cb08b411380e5006a119c67d84f6857b17ac40387248567154c1ec8524851706bc0d18aca8507024c3d3428180d60624242406f89fe49dc03742799bda230419342638b7a35ac83e8574848f03a4288851507ba49720fdc0e924a906ee03d81bb208248741948e87198506162d381fb2082222202acfd70eda1aa418c84e10d521a9c62781851f5e0f6c02a8542848b434424241d38b36074a0adc6bb02b507fe00b868310ee15441f0886d08aa0bdc27084070b6e442a0fdc5a7037507b62a988d883cf19a403041db985e22720ecc385070600d43728a1509661aac188874c83ab103c60241d390be0d9a0dfc1cb06d60b9a0d9c65d038e14ac39441a381aa441a0c9d0b10a8506063788d6282e707fc0d98a8082d7146402f82c4808b22cc4e98a7b116a36e40df8044828700d42f2853d110639bc28a85170bc20ed2036c06d20821b9c6f88143205644f41c58035211e0a54116816b0d1e41d4106870d08721114216851682d748841da87c5252614f20a1c4e10af6145428b8947092a16e408d8a00827308bc66e8d2f1209040e1b783ff048e017c2658514818b1f3c72f87a6818731440d140bf8d524044387406b83b2076c1418efe80d3116c64040638ee6141c0b9818080b33fac6b18a0f0ecd014e6578880807300ec08180e0802301ac37b400f80221a240298c010a9632144c684f306de016448f80391eb60bc40078985120e45b44bc80630e2e01a438e80bf130620641878758817f13cc3098659038a3ec435e8ae90d761b3c1f7879515e501a603182a5126a004434480531802016448f82f1120e152c64284f3007226144c680691306402c7d883d1187901a603182a5126a0044344805300b2247c273862480c713cc008868900a6152c6428059123e00e40078979099e3fd460082f122da241c4c2898d06de11244fa84f110062adc42e88250bd217ac157872313061d7c3f2405980221a24029854b190a26341b784f305760ffc14e82b7141a3f2c061916c80a702fc4c684f300b2003c7fa8005002227cc476896b09e6003c4bc81010a26025c5e7824503f6214442c916d150e216c4058efb00a62f242b5856d05d60db4031806907420a9c3c180e0817f13cc02c800f1fea004405f8ca31f960bcc48381d5123d02fe02c896b09e6003c2d188ec80b3016400880bf131a1dcc55980c5086e17e2062c7730dbe36346028d4b0ece17a430583630502155c66781d6817f0164279896b0ea600e40f3891e80b313cc002803f0336263401c893503da247a008c4f30022247c02c88ed141a03144c68139033602fa09cc4f3032625e2062c4f3007e04e202cc011123e252427980c5007e1dcc4bc84cf03a625ac131816b0a46261402c890707f2216414e81431016110c4c3426389e6004448f80c503a600fc7fa8773068225244c18533130a0b0c4c1891f120e252414e8dff130a19c415941d38ee60ac42a78e9f110a24d4099844b100503164c682630a9e0044062891f06de0a746ce82b70bae38c430b8985130605ae008891f02d6074c4c682630fba241c1b788b884c7004448f84f312d600140f3819b126a07b6225926c83cf12844bc41d38ee60ac415e416b802213cc0b582b10ab608aa0b5c8ed123e13cc131819b027317344bc40bf8da624d2008c16b095e05ac279800f130a25e4267867d00221dcc0fd822b1646241c2ad8885126a09e463b401182d6263433e898503a6006427988ed001e25e42678ff50c262524632916d120e0f1400880bf09de1f8c401882d110e23540f68eb31ed604e43e7828b05520fcc0f344ef86de133c5438ab710b63e7419e84fb0e8e1fec031824d124a3d141538d7883a713cc0078ff512f202bc6338059007a21420b5c2bb09e613bc007898512f23fd42d0898d1306252432b85eb0d76133c27981d30b1a) (q (ReplayFast.packedGroup 6 0x81c08c80070062036419f84e50e42132c38e8c81078a116c2b9885f10a601ec2a885550a0a1cd43988419074e0b747d9864d06be25aa03dc06d00ae03a410384e31902337408c80070062327419f808d0a360b540a44057811a37c402b807b01de423a03dc05700da34ec306831f0d5a0eb403d8f371ba901ee02b8d3b063e183435683ad08d6116c6f8807b055e036415b89790156023436185930b720a8c4c68d6b0ade236c3ab405780da02340be8d3b1be2015c04c811d0a2e146408280d3034d04761eb8143004d04162a8807b12f2262c05580051a76023436185090b7211ac1d783ef0972107c374898d0eae235c4298d0512d502666f8806d011a05f403d897900ae34ec157829b0c1a0e740558fb90aaa04744c580050242057c11386a3004e11f41eb83af0a22279c2c986d907de1b0c4c684d513161d5c46b88d5182a214c3ea885b049a46bc296856d0be2026408289da82bf183419286ad14720eb4288407b80f6277a090c0ab12d504760d388f501a71d2466f8caa80af01b4046817d0c1a37c405580d3024a020408e81bb00ae057a069c06d011a05f406983ad0d463cdc28c40d3811a1b64055806d011a05f430680d30aaa37c4356807b1a760abc361898d1ad624543ab40d39be201b4046817d0c1a1ab403d8021015614542c98cab0242034c0afc6d90bbe055484740d39a760abc4bc80ab011a023c05486d90d86034c39e81498df21cfa069c98d05ea14bc3ba40ab811a01b42708df10156034c006817c81a713842a388d3004618341e983db075a0eac44792710a7e14ec06984eb014612ec2f240ab89c237c4046806d0156009c1cd814902be05f682086a12429057e2708df10156009c1cd808d0d8634ec30683d708d60abc6e283af0822279c9388fb90b2632ac1f78407082a00d40518a330b7a06044c6875702fa235c3dd8bf305d22bd42fe4149809a34ec306846b175d02ae2708df10a8e01b411380ab0a22326412081438e3e41041d69232815701b4270854701560d4411380250286099c82089df0b71050e03684e10a8e02ac1a88227004a37c418a81430b7102ae1138321064a1c7c820923313be0ec40a4408d9dfe03a4046822701561c7c820815f0a8e091e35389bb08d6234c013415f811a02ac18f90410e3e01b477f807b045a089c07486a7137611ac2388027006a234c2aa80570636177c0aa8121023a14620a8c511146e123c35340ab80da3bfc046822701d234ec3888b0f06520c8c1a380ab03f614441238f711a5e01b477f87110c0e0d1c69d8513011a089c055824708a6107407485150d3e452c58785111ee2124419486a500f608b438985df02c612f40aa80348157012c0368eff1a760ca407480ab02be4632055c54700da3bfc046807b12f234ec1a38513011e02ac0a8876d131a179c4b5434780da0ca4191832b1dfe03a469d808d00f625e41138593024e32ac013898b068e0d848c6839b011e0ee43b6898d09fe1d1a1b0c08d00da3bfc1138cab065203a469d815e868f01b477f808d044e32ac1948323024e009c0748d3b00620d1c0afc7c102bd0d1e07483cf23190ca6046806d1dfe1c4430386a501d234ec03d822d044e003402680ef004e00d41cd8347092a124c28b855106510d1e0368eff0e22181c0748d3b009a0234113800d004e0e6c11680ef006a1a9403d88cf0a3215442488329883a12f42ef831b8ee61d9a03dc22d044e01ec449907d006a12cc7438c4d063e3e4a046c06d1dfe02340a1871f224a41020a1cd3b243a0ca2046c06d1dfe02340a182419a7601341944143828602340368eff01d21c7c15790410d5e0eb428885551f7237b42934143811a01b40a58eff160e1aa47af90ab0e3e1834026815e811b050c046814b891e1aaa046c06d02863cdc04641439dfe03a428a85190aa223ac67e408d8d5201b40138eff01d21c7c3008d0f0b720d82036c06d06360c740a58d3b028603a490e804d0e222c3c046836104820a8c2d7913d06e90906036831d028603a418d8d3b009a1c44587814b011a0d84006921d04820d1c2dc4361919e14642a88cfc848301b418e831b1a76050c074921d009a052c04686ab030b11dc64e848f0a31050e036831b1a760c746f8860f09c60904472406d80da06140a1822f0c4e24140258d2e867f08bc36d414380da050c69d860d06320cfc1c5808d0d5e0ec423890c31432179219fc04b028634ec18c860d0d5a262c0a18d3b01d206140368363075a11c450c898d06c222c428b859300be116c4bc833f12361f642e088231e210d864c6898b0aaa001448a875a828703a40c2806d208248541b086a5064e012c0a18d2f08ee12cc3fb436186c21dcc1b08385070600d421080e92082061444a8765095a113c193822708fe12748c680ab0aaa3a7c35f449d80ee142c5bd447f81d2144c055918d2296009c24b850d16f5113e210847e86c310840a18bad195611fc3a74143a27a03a490a85e920820614036836306c2155c2a3838b02850d8682080e900ee144c8c681ef029e0d8424e442181d248542f4818500da0d8c046838b029e416403b8556879f03a41cd80ab0aaa17dc289439b8a8e0f3a0c2c06d0a42262c1578d3b06c6061438e80e909c21ff43138f5f11c61b0c0468031070a26343ac88d717e61b6c64083c5091a122c02e842109be) (ReplayFast.packedGroup 6 0x5b436c8eff0c021a9c0728015011631ac315867f0d02006c1028ad705a63d7c1a682d7091e3a4c278855881171b6430086a7007e327425990e080a3001436c80551dfe180481a801500a230e4074855f048e1bba028c6d90c021a9c02a81d902da3bfc072822d007e16cc045876d070a0c4418c803502c22c3c238846700a20236094830e811701540ec803f087a1d4c00a858700b2180436c86a708b625e42de84b30ad6327442f8e4518d5015630086d90d4e05b401f80550cfe189447b8c6a80ab180436c86a702da406410186810ca61b6430086a7002a02340558058802b016430086d90d4e116c0b6803f0c961dc402a80152032022c0568033005e09f42698c9d013e1db438685bd0ca602f42a48150817b00fc4bc843d0e4e22d455b885b126a15ac26787fb12c902b636c816d0c021a9c045803f1ac61db40568c9d1a5902b636c876d02da180435391730117280c77f822d006a26e46b1808a80ab1b64300864b0ee21a9c0b6803f015a1db42318055070a3bfc18e8311063200d40b089b91fae11c425884670a8616cc18788830251015636c80ad0eda118c30086a702da3cb4312862b1bae19fc02a91d2815b1b6430080590d4e05b401f8d630bb608b4269827b193a09d4056867f18d502b680c870d0ca61a04055c72703d622ca00ac67f007e005424584a9036e11da00ac54d0e1a09cc1278299002a115c22c840b1939023610086690185022e23884b1032501ee01f897912ca10f472b4073a0821092038c073231901b61a5821f0efd018e87d849509423f448248f5f20c501765ed872b00b300144c4404b807e25e2007d0d119a6101c0a98a4c800f190c391400580c6001448380af000e24d4025898b001e0cc44ad807100f626341b4805d130a01640ff916d054a21c426c898308920a341cb86cf02b2056a02ec00500da018c05782f70096017203dd0c105620162038c04b00f501b6025898b001e256c0368985000a241c031851f1292016405e896a80db0014003893501e23644686400588a20014003800f12b6151c3458c8506062632002c063015e001c49a807100961a2c4c5800f000a256c036873b082e022c3b9801918ca26340b4891e80db012c4c5807112d6001c49a82f100da2422045c9830096262c007895b000a001c49a83310d1625ac03889850e76105c3b98949131a0fe41b48b1b201a178c35d86bd11ae23544318853101e041c11d8b7680e325ac03180af000e24d4038803f12f2066426a898700f61dbc108825f05a20e3c48f83f5012e200c404832d01a20efc2df880f1082256c18283070e66086406f894907e205d203dc96b00e200fc4bc84d500c602bc003898b000a0fd2038c96b00c602bc003898d0096262c0028b1b047e235a031c04b00c501a640d88d702160e6456c87cf0665018e476898b001e256c0348063130a1f34007895b0aaa001c49a8671103d01a6476898b001e0b2c4ad4063931618bc0038063100604ca031c8ed001e256c2aa8007126a087448f82f301ae1cfc344801a80b3012c4c5800f12b6147402c8007126a263403180ad1a19018e0038935054a13842a3837915522adc22985930096262c003882480b301a400387f70ee61b6402c806280d31144034896a80db247c10e880280d3151c1159206809f05e407a4007800e184c03d400780da2614003804b1316481c025898b009e01c44c68773011601a4860803f12f201b4003822b0aaa006405584d506be21440468c65130e229c05dc29d123d023611585550ee619f439d8d53009e061c860800704d60bdc3f38763055e02340f187e917b218140d4834d15f102ae027896a80e311441b780ab11ae235446e87f9100a214c55b8793017601c448f829d16ea0d047708f411fba3bcc0b8859314620724410819d020604b470940718156235c40288530176001c903806d00e2033456e81fe819b001c903806d0156235c4028853017601c400c8c65129202ac46b8bf300da001c30d40bb800e481c007836f0ea6013c036819b12be0d6c47d8821123249fc003806d022e066c02788750af102ae027800516350266098879e811b02143cc86fc809f001c220804f08a1015e858911a809f015c027860307b61eb2027c4e10dba0234820854709c2001c04c869f0a2a013c010812704b9013e27080990d3e0e6c0138bd109c2026434f839b004e013c2a385172162410405592bb0c5102ae2a3844d0385013e04c90b109c21a7c2f780190a8e145428b839b011a41040368007009e16644a380bb0e223e6c81582770c3e083417b4099811a41042a384e100da001c519853f231a12dc926914b00ee106c43b8683009602642c0820b03fd026670881ef02e616e2046c54709c201b4046804d252617bc3cb408d89c21b72036c06d00f617fc034866b149e374c1ed808d20823f5a046c5ff019901ee003844080bb01744c5406d80d201ec270804b1316001c036920680f7012c4c58007240e01a433c8a4f03c201b612580698096262c02bc00f12b5001e025898b001e256c036808d0d86015c26584e312f203a410380d9000e0a8c4c68e3500d1001e036805701d2138c09c80ab1316001402b84e312f201b4074820701b210b4265808d0d86001c3b4898d00d31d5c46a885b00d215ca003c06d00ae03a466e834b0156262c00284e312f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1af432a85eb1ce63bfc3cf879b006e1e0444d803c80bb008c02a898b16fe247a011c01500aa01cc00689850db24344011805900ba020c0d082b309423f44525832b03161c9c45a887b23ea164c28c8983077a29a202ec03f12f200540068073130a01644b584d5130623b432a85eb176226f445d88b31116274c58a8a57012a025c15487ef054e0ff474189c506d60bb2014c4610ae1008e0028989007e25e44c287530d26421c39388b5117622cc55b878f11162c54011896b09aa29444c5859d0b36260c48385eb0d7a26f419a879f114200f401482ad006e3bfc49a403d87fa00f466340298f02065470b80290da9008e4c58005210e434401f8abd0656008c0458eff249a49ca011d0d1010634746e686a90d561c743078185036a119c0f7851909ea0f9a006c073004600344c2402380c61b6404f8eff1372014c02c805500ba008c3068bd50821017601f843d055e280c50c80350eda3b8c2de80d900ba01ec61b885e8047001436c809f1dfe26e42ed8023098a12ac29d854321621582011c6d9013e018c011803f00aa16cc2ed8eff1372005403c83910a7a102c258869f07d2125c06140798bb600fc02a85b30046027c0318f750db23bfc4dc8015242a0294013807901873d7c15791df05b637440fc870c814b119c24b84bd08620292006c09f00c60abc36c8eff1372280c02a80151a761f0406180cd001a14641f38e0919fa12441168d63006a033c3b6400d813e005436c8eff1372018c1578d3b0f82015406180cd00b2292c24285e900463dd4501803f12f21d4c3498593088607cc3b6803506c61264006848f0926052c067c4bd063a11a2006c729117e1e4c45989d31176222c45a8ab710f600dc157802723be03fc006818b231a023c17681c90396260c30c80cf0492139a067c74706861aec19a879f11421e0436a87ea819b07ec40685168187280c77f85450df60d9c0f9803480c71b6404f805300b2008c0ef807300aa00544c58a97130a00fc4bc8ab715ce1d4c34980630e8e16742cd8983123e1af47a1829d066a1e7c45080ac80c72adc43d803f12f21d4c349832b068246bc1a283431c161aec32a83350f3e2284056829b054e04c403192790eda18641e18a19078e245c37d8918815b195439488b313a622ec445885d037e136c0e48ce5193e129436a409f802a01cc011805903be00fc4bc89830e5622d445988bf156e274c3c98985013e1af449a825f066a0cc415287f3072a06fc147409f80aa262a046c249107d017601f89791ac6018c1168ee306561aac06c874708b617642b74023800a01cc02a80150db200fc4bc8023006600bc04f823500ba1db42de808d045a2c1c35486ab06561c7c306845b1dc603640268185087a15bc42f88570f1a23340c78747134d023636c805d004601cc02a8015000a48e44c4818f022224d2045d08710d50176002802300661b640178235013e01cc02a8015007e0e0c7f6827715fa1c7c3068c9d08ee44cc247848b19361c343b0869119660ddc858869f087a0bf416d805c804700140398055002a1b6401f8d630eda008c0458a19006a053c0a29239011a194c348843b087e32cc26584e1214a10f46e680ad019e017c06180050cf5030e6218bef125d02b6002843d05fa1bd402e408d8db2358c3b68023011600d40a7803f011a4114012848b1a7d023636c876d143201cc35386ab20a21c747c1824f16a21c32045c00500e6005436c840b096212ac34886ab0e1a093c3424023800a1b646b1876d06c601cc02a80150116008c77f8a03143226e42a1808f011a1c7c30692930d3e42c40b09273123e0fac05686ab097a0c4411384c3004e04a42c98c72815b023438f86d909521a9438687370d09023636c86a7206a0232011c08b0db2358c3b68055002a0e1c7fe91730d82435c852871d1372373411286a70532008c710870c811b12a4342408b800a1b646b1876500e6015400a87030d22022c005860f1dfe1aa43538f2d0047358c3b6803f070e3ff48b986c10b2a293423b854d087a008c8998f8b00b9022e00286910ca6358c3b68363007e26e4659853b0d82023c2a6854502c200d421e85b3097a11c4949869f070e0164045899d03662442045c47108ce2dfc55e891f06560b0404640738db202b477f8f1f00e6280c87180c3011501ce36c80ad1dfe181c78f80fd00e602f472380c38cea075c7944073800a02b478f86d91dfe03f43038055007e10345a586731a9603ac2048a19193a411482080730eda1a54697848b09ae1edc0a381f703ea1214380855d218a33e205ec0c30c9102b607e86d90c0e1aa401f80ad1bf609ec0bf8025208a18ec63f4001926a000448f40ad800a03f43038055002a2d2c7948eed0c7e0ec42588653083226240568727116a2adc57380bd130624d448388af123d02f601f90d11fae10f43fd91fb125e24b460f8c34815b00fc4bc893f132a254c48883f7116a2a1c5738413113e24a48688fd68117181c78f8b3b0069018e6b187611a0101565de87710e9601540ec86d9007e049c1ac825704a6076c354860d146a1aaa02ac77103b21b64589874d0e963a043b3848f20a101460318f52807b18e436a401580aa014405781d902da08b436c8eff00b21804353803f12f200541c2803508e24854074843d0e5622d44c5803d12b50056002805500a2) (q (ReplayFast.packedGroup 6 0x6ec0db8510801343dc3a78cab0016226425185af0b6204b402c8009010608fc3a1801b010e029c87d854907ce011405183ec814f160c39788b314f609aa043c2af1a1e089c07a8611227a03e40b4824080131d3c00580870b62058c44c8cab025a01640f781ab053643440228009071226344a489830cc22fa439785bd116605544e9808f0451021e3a7800b010e32ac468924d073a142c44c8059048e04fc3958093916629ec4e98583131a23b449a81b9130a2b6415282c4810f2344926807b825a058465585b1008a058c44c824701520e240048154808b183484786a70d5211c492f400ba1ee002a018c38501f1002e3a788990b5e16c4655812d00b2002c0578083047e00c428e90fb07ce01ec4c68983120e24d40228ba880f70abc8ef807b01e900c63a1872f116629ec018858304ae26944cb89771282244c26a839280632f641b1826a80171d3c44c85af001600c428483e70756029a018c00b0e9e22642d78cab025a016404381ef03564344018809283570b7c0d281aa806307cc0b68031096620520f7c8990b5e32ac0668276810f01643a7812d1132002c655850b010e024c09fc0190c86029c20a90d1249a069402e8675027d021e3a780591132006465582af03de01f4133825b2052021c13ac98d0a0622da005c74f113216bc655812d00b209d428783e7001609dc10c41ab83560b7a10cc219131909de15791df035706ac045427580b21d3c096889904ee00dc251851704ce09d213bc72b1176222c28184de84eb1cac4598a7b04e5099e157826684e7160c135c2571319099e32184a30e45095e788896a8433160c4c18987129224d42f68661054a1ca45f488b7137a22d42e385c50ad21b34407830d0f56086426d40938e5622d445d88b3111629ec4e9824f132e23e44aa8941134a267c5c78661054a024c36481830392229c26d87aa849f140c59440e78106039a0bdce81069e1dac1f184af02f61462125c1110375091e46890bf0e9232ac1578f7500ba01f40454241a11e1aaa073c3dd01cd01ee03d80f8847f0d54336423b804e32ac6d5851482af0f4c0ab42358242056a115c71f0c1e1834464421f82221ab210ec15f02b605346314217901e37242cd84dd0ace1e7c3c08219061908461068eff0295083608b844483970dfc36881cb118d082e3058c4a840f1c7c306814b064d07fe30386eb03fd080e10186a6840b1a9c81a82038222009a0ffc1210d4d02f605e86a683f704440ad41f9852a1c2a0fbc14b02a5027e04f8c2c83e7002c304841513720eea0f7c24f05260a1201dc03b0a0107ae1de8c2c83d31d3c1a4851880e343ec1ed90d109c2152487d8f65092a05cc905811b035201c20ebc2db05be06bc02a4187844617fc3348dd701a21b7c31181a903ae08040c38e370e1a10bc6df4171855e0d3c580812713de046c0b841e38bfe19bc68b41e18d0206bc54f84c10c59076e16d82d90112049a0ecc0831fae130470d41c3820e0c22093c77f076a013a03dc02f009e1842036c10716020abc3dc8723027204a43048027029603d403690c5042e047403d409d8ce6027208ec127023a00d20dfc14d01f506ee0ad925702bd06de66b884f257e054a0d0ccd7091a382421981530b92356408c8ca4833b154c570419b8c1648520ccc52902a5065626d879e8327165c62141878de6080425582230cd23fbc34241858be609844ee41838be61b1c535418185c2188a0bfd015006905f62678e891ded05e60069206814f138405341758e2e11ba009c3f90025003e2a2800e81fb1dac07e40338de600ca0b9c5630b7105c62b185b48013158c00440f98ac603e20b6c56308f505a62b1847681f7158c07d41618ac6177a0afc58f12f1056e2c4897882a7162c4bc4151a4b625e20a5d21d12f1052693e8978828f15dc4bc41458b4a25e20a1c5a912f104e62d68978826715fc4bc40ed81da25e2079c0f312f104b62d38978825316ac4bc41278baa25e2090c47312f104762e88978822f11d44bc411188da25e2085d0c712f1041e2748978820b138c4bc402b8b2e00aa081ca3f05c5003e1d2800e813b028404e4071937201c2071c68101c503f644c88a8806700cc0f440f7892613b207ac0251f3503c630083de81df182487540eb8a8a18f2072c6530625035e27085ee81a70bbc14540d18dbe09d2067c5af1cc5033615a84368187108c07b40ad801a2632052c18300b1027e1d583e4813316444bc4095807a1c22038d0b100e10016002869681170014939407b800a1bb203cc00518ad01ce0028a7480c7001491c405d800a427202ac00505f9011e00282fa807f001417c403d800a1dda01bc0050abd008e0028926802b0014348400d800a1a4c00a805500e6003401189890ea6161c01f843d12f2262c4ad898312d6261432a8bb10bd62af47d189bd116a22ec4598331068a0d0c1e383cd10b6222c58a879b14ae1f0c41a84610ad615c409b8046804701cc0068055002a00fc4bc8023073a016401b896b09aa262c2ce859b1306261432a85eb137a1af404c40379316260c4c2803f12f21d4c34986550bd62ec455e88b5068a0d0c55b83350d7622843cf81310159008e0028989004600fc4bc801500aa01cc00689850db21cac45a88bb1166222c58a805d12d6294448f898b007e25e426a87530d2616742cd89830002) (ReplayFast.packedGroup 6 0x162001c05914ca001c00280030016002458d85bd13920e3c4c18935123e160c4c286550bd61ca445a880f10ba15a45f2400b8e5622cc53d80a90013001c39588b5000622cc53d880f025a2c6c2de891f126a054c1b48a76800726340048e3505fe00142118059020a03a40b284cb21361cac45a88b310b629ec58a8ad304e21d6c3ab88111a0a35bc4e087ab00061df44138043080218cc42e4009931a01640058007000a260c0048b4911ae20143c687290caa261452e808f09050026002800b019e42ac2a28009139201040d3823b044e01dc84786f90dfe1844075904080ef089c06790350d5618347da81688083260c01bc9850caa09d2005c0d90011000e00183a31ae100260028007025a00dc043800b0a8a0ddc00485148017001439588b314f6002c58d4037825a1d3c07d90aa801704b4003874f06a242ac1ee8262800b263402c8439131a0164002800b000e2fa41c78983126a247c2c1808b065a1ca445a88b3117e203c53d8793060e26d41cb80df0ad23d2440e8d808017263402c8041006e002c28e800700f2152403b807b0ca6292c08a86d706ba170a045c9830cc2252203dc1a70e52304c45986c314f63bfc3ad810f06c61d2422a40778a9216f44a485c50b8e01dc4c1891f01862614394829d0bd6072c45a88b3174a1f4c3d5819109b501e65f480070e5622cc4e98a7b116a010434980370b8a171c4768045923e120c048829d06de0b0c7e480451efd0106020805880ef14ec29e8415033642c2020cbe9000e00dc00585bd1292260c33087291166274c2418041011e3eb2020c8ed1306252433087291166274c53d88bb167a247c2e385c50b7a120c020808f058602cc2a183ef0855010639488b515ce247c4c18f231166274c53d898704ea120c317829d05863f240488dc9032e073201bc98d000b01640058007025a2fac002400f853a11e2002c04102a6056c2a48ded1c120012005c98d00b2002c03c872b116629ec2c182568017003c005898c801f04b403c80070e961d3c654808b06b23294129825900f6146428881bb006e045c06480cb00ee183c35486f904264712005c05900f204b439588b314f6002c00785188017001c096800b0a1a04b448f8935053e11e203cc98d00b201e406c812c80f3001c03c874f21560d4c02c80fb02c2263439588b314f603ec12b813f06c61b0c77f8119208203f428a8519006e38242488cfd1a4608b418b841d231a12f40bf40fd9dfe01dc07e41198c1a1f7a07ec037097e37b47dc8e550a220554704849119fa348c116841d235103ee088815f01cf0844079908e80f301644c680d900f1024e4598a7b015101f6049813e80f3001c39588b301ce1d3c07d85150a3200dc704807d0522056c08f80f30296365c3f3911d00f2050433a812281f7039c3a7832b000e017c07d80fd1c1201f4148815b01e601dc2de8529006a1f9c25b872b116604643298743024605061b791568247074432741198e5622d45738c55179a119207ecabb123d03ee01b8ded00fa1442073c0ed00fa14642888081006d036653280a9827e095c049c7551635022e09181190a3238240af4087833a42b203dce091ee21ab2020c1051c1a056a007ce091692056a004cded00f9001e87b80091d0216bc00380591ea60d541a78583001e07bc2d781050222056c0af8529029a423c766400f80120d3c2c18e810b5e001c07380591ea605ec00781b7132e25044aa8977134a0a9433084d52049003e0048e810b5e001c02c808302f60d3c082800f0a3206840ad85bd0e56160c4598a7b1afd003e2d781050016092c28a4007a1ee001c3498009069e0cac02c800f131a160c39588b5116622fc4078a7b13a61e4c58d8ad9037224d42e382611b460a9465d8f7f008201162fa89c4801f001c0048e81069e16bc1958059020a04440ad815f029a036412082150e5622d44078268800f00241a78e8100b2001c0678156800f00241a78e810b5e05ec02c821900b200241a78e810b5e05ec00784e107120d5c1aa800b008a1ee411b80070a32068403e83d7043a056c0a8808b023a43a414a89e0808b04d413a400f806e1cac4598a7b04e6002e082800b0a29001e1678006801343dc0078009074a1284022808301fa0b7c6e6855300b2058c3a7812d195616c42d784a3034a145c04383d310ce421c03d90b1231a06fc07d8541028210d203dc72f116629ec4e982570ea1003e022874f113232ac00480930356434400790f700f5024e87b80450e9e2344926839d1132002402c807b0152091c4c18093047f19544c2409381261ca2022d0f7008905b6025816d096612d487240458012016402280830aa60e942508d1d114a37343a7812d1956128c0d2851707a6058c0f790b114ba421c13a41ef931a06de532825682c70d8c66c8582808b002402288a50e9e32ac25181630a8a145c1e990d10355058e3a7804500b207bc0abc72b1166274c24d413f9e6a25aa03ec15f19ae054a022c009008a1d3c02c807d131a02a4532924a8153190c1e0407d810a033c0138545055e033403e845f00ba4934346840701d6131401a87e91515029e26a82570b820d8c7cc856c808b016439588b313a6126c3a7812d0a16128c2d78009055e033403e924d00ba1a3402288b314f6028e4c3898d14922612022c70502ae13140b6400b820a))) (q (ReplayFast.packedGroup 6 0x1c3b88aa50e96164c0258003003a258449d872b099e30d415288b5129e21742f48c910bf6002a00ec06d000e012c26785ed126a3aec395400f9852001e02c898d003a003c003869300061cac45a88b312b6133c4e98a7b123e0dbc14e8fc90eb2217431a8090803b01644c68023001e007458682ff01e2194c33480aa8047000c003800f003a2c3439588b5150e22cc53d895b099e1f3c4e9836f04ae2b6449a890700d22c048348f6b130a164c17382ed0cba3e3c27d87170552040c4e0839f0ef90076003800f0006010400e8059131a1a4c395895b099e260c1528022808301644c6869312b6260c48f84cf053a1cac011c36f116a22cc42e85eb0121007602c8935131a2fa44c6800f1602164c00380030b8a17042e3895b130625ac2678069130a19542f58729039622d43d58a8701622172003c00f000e1804001807b003a0104011898d126a0cb40248681168e3ef45858623021620c40c581ad07aa038c64581490fea079403240418006003c003807b003a24d4686868116162d1c08581ad1f7a180431183d51062038c0a480650b7a2fa454d8040803b180415580f10cfe31e408891d30b92191400e407b801e01ec00780e72156189c08580a301662b6c11682071fd902ce8558325044e00743a740a381ce42ac0328099044e045c4a24007800e016203dc129022203ec640810a80cb028c0a9801d8272009a003c98d0006007403d800f0e5622cc53d836f0eb21d6c36185bd041a3bfc00381390252009c10290ab044e081a00ec01d0e5622d4407800f0dae181c354821500ca160c1c789351542247a032c00f0dae181c3538111041a039c78f8eff040a4104855832315b604e4003401d80060074007806500f7256c2c1807a81631c6477c813080f7260c49a8985054a19545d885eb039622cc8418a7b13a60e0476b406581ce0d3c580877f027204a475e401d801e1b5c30381ff0d4e0834354811121a23a042e48139028e04cc1018205044a0944110838905be00d4862869f097e0552007c059003a003c4c6858300ca29941274065926a0a9403d400f930e2634007872b116a2b9c543800312b602a4267801d0006375c33485ff185a062c0b883bd09f6164c3a790af123d003e4c3898d00ca01b400e80a9185a0ef4007872b0b061c5c38a88b511662a1c4078a7b09f62ca42c9869b081e24d2007c715001e1cac45a8a8715ce247c38a8dd7185a062c1de84f71ce9003e5808593027204a45f7800f004d01964c68065015326145328a4880cb01b400e8c2d077a19a4001836f0e5622d44598a7b13a62c6c3ac8ad90d9a019448f81fd0fc21ec2032c2230152040403281c281532a1c27d885d0b260a94580893480db000c4ad401d80b200744c64037916a217445d888b116605d47828405120500765f48983006e0074001898718de256c26789830bda17042e385c50d9a3ae43c487ab0f6620f4414806d00df0a746c3406d8c5e256c39584cf0bda22d445d88bd150e21742028f05167a04c41e3845d0752100c33083c914e201bc93b86b51bb249e200ec983006e0074001898700da1cac4598a7b1652147436586cd0f6204ec45989d3090501b628e898700da24d45b582a50d961b343aa87b1026e04ec6d18803101e063200ec987130631bc4b585cb0d9a3ae43aa8ea90fe225ac001895b07a20074054866302b902a639388b5150e0422051c12903f5026e53d89d301222ca456c87cf1f1e419c17387ab039218dc31a863109b6040a048ca7b13a61f3c1ff40878e56160c45a88b314f6483459484cf1b0a284203dc72b116629ec4e98b2911560b9a03bc675017d01064a080f100822c2a034c607055e0d3c61e888d137208bc2c24045899e2de2021c5cb01362f5a020cdaf1255003e0d8821a800f042c0fb400380b2003c001800717762ef465582591cc1001e003800d001d001e003800f0086011448f804b071e24d44a48985014a261c19687290be622d445d88b3117e2174573880f0bea222c4e9879309ba2e040208183030a27043be81670371011600185ff001e1dc461586691cfd010e851800f8006001c007804307c230e4730871d03d20cbc8e24043801e010c03b898d000e000c1c78935014a0cb402487290d0222d44598ae714f60afc213924a801f010c0018007001e01141f08c390cfe07b4730871d0e3e1814034872b116a22cc5738a7b13a605ac197896b112e0d8c7888c2680d3035c06787a510e609e2022c00f008601dc003898d130a029439488b5116622fc3c68ae714f6274c3c98e5f0f9e3e3c01687f301461a4c022829d06de388c0348ef3051d01e67d4896a801f010c001812d020a1d3c85583e3001d01de0018dd70316010c03b8239126901de001866921ea375c6158a4f000e42ac820874f195603340f1825504a21e4444b8611196e44f44154043800e247a020c0dd2261000e001805880131dc462d86df001619d40fc8d628007260c001800d0012001c1c780410006247c02584f3192224d44c3898504be0cb432a8e511e561ca40c888b5116622fc407885d1b92274c3c98be509ba1de41148b8301b61ecc0588da880830104004800700061dc456186df0e9a2bc415c838719522bac0ea8e2e8083000c004800b8ee22b0c62d8507102500268518002800b1cac45a8c911b11000e4c680030872) (q (ReplayFast.packedGroup 6 0x1b2c36680370c410066022851d00322982022c07b00de011403dc065000e31c40008601041a1a9c8688723021606a47ab91eb0c4901be530806994f6274c5948631171e2842022c729116629ec45d888b116a2adc5438065000e184c03480450d8a2eac78b8c8904da044c43e4069800e184c39488bb1166222c53d8bb9008a17cc5d58f17100e04f2022d23b008a24ea032c98d000e26142c180650ca601a41f08c6b0e5622cc53d924080d300044c2865b01ca2bfc5334065930a160c01e80070c261ca44598a7b0eb21b0c27780451421011e00089af0f32035a01cc0c5129a199c4854007807e2634003898f0e56491449b88b5116622fc01b8ab714f61e4c01c91fa808b1ca462188b3117e00dc53d879300733c5c015c24909123d12003c00712724744198872b1d5622cc45f803700de29ec3c98f490729001e32a8729116629ec45d888b21161af445f8793126a01a40158007057a00de1b48e4080570cc41b484471dad006649c8379054a29ec4e982a11d6e2b641c087b0802f08fc4c1401185760002007c2c70055001e2e5837d0eb5000602c8045123e003c00386df01a208040de83ef00021cac4598b1513a6012c14e82e706c61db42de8d0312d50006003872b116a00fc0078669008a1b7c1ae85ff167608040008837208200d47eb8e37013d001e022891f001a012c008872b116a0a744b584d5000d004601f8045123e012c00b872b116a00444ad4017806e011448f800d0096003c2798019002e00e44c3872b116a22ec459888b13a6261455b829d10f2219435b86b9018a02fc36480650392339417586c7050500e633f854501ae0f842b2812508b2131c05b4019806e003c022804709c2247c340803900321cac45a8ae700021b742e9820e8073003c270891f0a8a0d0414e80ba806f011448f800d009600e401b80b1014601ec14e85f30cba071c1b2830b117622cc267888b13a602ac0478230806f02bc022891f001a012c0408037053a0d0402b864712bd015e2f98056810300e40578045123e0034025800f09e602044c38985017f031439788b5156e2b9c43c829d04fe229c3da8da91ced020633f80dc807300fc4c280af008a247c006804b007200dc2f9829d0682015e0be895a806f00dc4b04039801e1a0448f81ed0a9202fc1f183db00ae020401c830081bb0f8405f408f85d60fbc0478ab081b70124432409f8cd2027c38640cf890e0d0c7a24011950e004419e40cd9272196c49640cb9262284441940c992720d9447e40c58cba196c47f4045808a0162061c143004d030636184ee80af1a040718b4700ad02fe2a481808177389c0cf805f0b263b4a007c00f00b101de36b86071e3e1a9c104901900ed01c675c8d1f0f4d000e0018070816f000c0b9409580060252059c0032391018e00180628163000c4d1403d800600f2055c00312c9028e001899c811b000c4d5407b80062442037c6bd016d01b60a280fa805b195439488b314f622ec4458fbf0d761af445f8793005a04bc1b98e410f460232016c6550bd6201c7df82bd005a0d143f9810d157901a632a8729116629ec45d888b00d20cec4a540698d7a19542f588070e4a019e1bc8f1c80cb2b9c45380670329018639488b314f603143cd805b868a252a007c03f02f2003a029d2070c0e1b5c35486a7050e19cc80c8b43017d003e001800f135602b4903400f8e5600fc007891e809f2c5453d84d50b823cd4569881104e22dc2024c7cf1d72347c4514045923e00fc395878d1cd2263201fc003131500e62c98b7e805300a439340378e5600a637b88b4803719844a1400f8f1a39a2004c79f07861e02003c985114e261a002c107023a08d40a980f30069000e02c800900da001400180071776164c5de832b001a003c48f804b003622d43968653130e133c2f98e4b0e360ef43ff8bfb0c59006e004806d000e012c26780031776164c5de832b001e247c5738c0f031616ea002c0051309002e32d89428013003c05d40058006079c003400380b2001c00680070096000c3a9800f123e0024002806d099e1cac45a8c9110ba00a41c740058b0e0012004c0070096002c03684cf001e000c3b883d90dbe316c014800901820ae41c7803f15d607543a1801b0e5a22d4573885d18be14c429c8dad0ced002e003800b000e00dc2f4871707b2316c1b18a1900c2112c50940378006001c3a98587001e01bc48f40298ee2014a00ec2af00aa076a007c059000e0034395800f0072001c014804b00da133c01b801d116a2a1c27d84fd077a017c7ab89b90ee22ef45dd80c103ba0d5c74082cd01ee1c8c33f861d0c06106c16e8055216246340df85428083261c4c28fdf126900e6014806d006e00744228039000e012c26784fb077a3d5c3c890d103e605b424782cd0e9d00a6014800700da261c4b589850be6420c1528c29126900a6003801d009601b4267803717de017c00585ff069e0abc46f87231dfa01d4093804f00b600a466c40398bfe001c001834f055e1c8c5808791126604947ab8495100100de5448006806717cc01b40298066286200ec007001a0072011c615099e2a1c27d83c709fa011442d885d054a02c43e38839007200a200ec0070096000c3b88aa5003a42a449b895d099e0a9439588b5116621744e98c91171e1b7c0058c5b037a090c29b8c5e803b) (ReplayFast.packedGroup 6 0xfc001898c80270004083803d055e18040738d6500ae1e2c08e86a30131000e009803b0052000c01c80358bfe194c02180348007000400980030bfe19a47f78029007600d203ac001055e18041404003800201d4009803d0e5222cc53d808100060504060813e80eb00040148013007601d42ff86691fde00d203bc077000101864b78061099a2042030ca7b12de257c4cc84cd15a6018203bc0670216311203ac01300761ca44598a7b007a0dbc3ac86c30a06180402b40618d721d02014c007002600a40f680af0e5622d4029c6f712b500ae483865d130900a6000803d01a60abc014860100ce039c01180570216431429a908e8053000401e867f01a60abc014871d0c06181406a814b01ea4634511901521623d7c72680f7033100a6000867f10623fbc7af802701da01fc03a8a228027004c01f402192be1f3c0104019a10e165c2cd890112ba257c00ac6bd038a0182009c029015e00643a180530056006401e8007002601dc9034013800200a400c87430e4e22ec4458083007a005403c8997122625544cf80130bd62ff490389770d860c0487d820901ee3dc203cc0010052006400a80530e861c9c4598b15007a001c157894900f22b041958d1d1b9a0c841428585194101e600085931ea601e44c24053805200f4029898c8033263401e802900f6006403e8673093e481a03ec0af210e00aa010c34505790066010801901b10086003818f116629ec010807d036d00860008083060243ec1ee92071ebe02dc8ef80210236189c0da407b807a00a4029c05300a3421c903800700ce018a014c03f131a00a4045802900f60144040c0af005501460008007055e0144045807181261c9a014c07b131a02bc0148071130608fc05087a912d500a6057802900e101ee037803e8037006c4ae406f80de2634903803d000e019c03180770269019e00080e700f5018e0008727116629ec00380e7055e042c033877f076a2b5c1b18adb071a1d6404c814f0d86018a037c98d0d1a00f49038001000e039c03d8001000e039c157810b00de1dfc1da8ad715b60e3404c814f0d46018e352811700c6081203dc22f0c4e183c10f8f5e80e30004159895a80df0004003832b1ebe131c00380e7022203ec38480990b261b0c2de8c1480cf0004003832b1ebe2af4903859301f5018e461800080af1a9c35482870222048405a911480a3014400040478d7a0af2011c67f19a90066270809c800f00fc0038019004601060c38000803300040118019000e19a402185ff044600d601e87ed0991008e90380570046003434980ad0b062984003862f14f6274c78880471261008e00680570032018c0118743006a01040c989668083015c00c80230e861ca445a8ab700c600d445f8793116629ec34980070c5e1fec03385970e8a32241b48b1b072a129c1328b70806b24b449783cb126d008e0318007001a015c30386930cea02b47a78583167600d4095872b116a22cc55b8a7b13a601bc56c84cf0b2e010401191fa80c7001c0318001001a1b5c33a863f04160d7401e870b21a249340fa81f105b901be003862f12ce011c49740698b2e256a031c6d70002138430387b90d52091411e80ee80af015c003806300321b5c30386a70d52391c11e865080cb00f40294063800e012c00c838900c61b5c33a86070179018e00086750dae181c0838b2106ba3d3c10590e321a2047481181510a7a05548c680c7097d015e0008007020e1b5c303820d2215011e15283791d6e0e047bf404584460002021c0010bfe3fba020c72b116a2a1c55b84fb1aed00de74a8956803300040038019001a061c90340198002001c33985830e5622cc45f8a7b0f2624d401b85ff04463fbc4188019004e26344c380ff15b20cc4432844700e100de3958935117e1e4c2c1803d000e481c36b870b0512357200cc6730dae219c635823d090210bc04a4007807e01040528007001a00dc02086530032012c0238043008a261201bc007006e012a021c0470e5622d45438042806f1cac01b88b4808b197447e890d06620a9402b4041800e0034003804b0e5222d449a8c430b3a261c12f80410d720a9410b40438002012c0ee83bd1f1a256a01dc001035e1a0417781a30c4900de4b584d5008100ae014895a803305e4003c001003202340038063161a02cc6374019931a26142c18019000e010c01d8331005600dc3948069118a205c77b87fb12c24834124859d054a235410b8d788057000419886130d262c34015836512020a9477b809b118900ee00080070032010c01d8b0d127617cc04340438032011400c800700ca284402188b70d02033402380ca80cb00042c18019000e18045868c39019223f401c892d1166388c0d987d114f61c5c38c82a70552040c36887cf07e50116395803786d222d445988bf006e2adc53d87930ff6397c033837b049212243ce4043803224ec06488fd1176197444586b90d6e412c030402b86d222d445f8037156e1e4c01587fa8077006449780c911fa165c26788b511661e3432e8abd150e29ec1a183451cbe1f3c7c780610f42074c24387c90076038200cc001000e019400c899f1282259c2c182a51c46244c58689a50e5617cc1528331116a22cc720880f114e274c18284d11ad221940b78d7a80330194022893912be01ec4cc801912de31bc395859f0086)))) (q (q (ReplayFast.packedGroup 5 0x5439488bf0f2622f43df88bb111622d455b800900060014007899f11f226942f98fa10d923c1401486e10d8e29e467283fb09f100a60018007010e05641b680b900520e5a007c51d0e5222fc3c988bd0f7e22cc53d80090006001c043800f004a00dc008836f005900e645d888b10f900de0018025000e021c4cc836f1f1e00b676b8447017200a6195805f0175009600188f1149223ca007c729116629ec45a8ab7150e002430985971dee09347d0886f090e003c7a24005916a2adc5438003000e021c05a806b013e26e400280139dee0cac37180ba800b18046b280b501ce004c002811d0132123c04a4015802a007a010c02500fa024a00fc98d0152261a00ac009000e02d403a895a80230dc46b94009807e05e40049206801f01243cd40098012019400a4009802a007c39388b314f622d443d86930c5e077c0568039001e25741b780370d7a39040488337054e0aa44a186bb0022002200fc01d000e021c00a801900e202b200ec007003a007a00cc60709c202c405b401582f2481c00a86930052063c45d88b3111629ec0168019157a093400789670042257200cc0190cc900b64c6802900a1005600386930052063c4598015003e00b4014818f116a22cc53d88bb1116216c003803b157a25ac19580a7131900ee2ce896b130626346368046803f021c082806d01ce025401d80a0802b001c00f8029009e166c4c28983120e00544c6404f8052000c02a8007010e2af419580bd1aae0a1401dcdcd00b9007e270808700da039c04a83b50142001411380c2801f133c2cb800705fe1c9c55e8b2d116a0d141a18a8710b60cf4243801f0f0e20ec3e48ecb0742003a01cc00700ce018c4c64029a40e0034014402d92de013c4cf4029930a077c4c6802d1305007608280070006021c04e806d01ce02540138323010a050c82f4003807e000c02580af0e5622d4029801d000e00a401d8003010600e406888df185605dc04d4039930a00a40f6803b00720074483896b0d32252200ec00300520104014803b0056015a000c01d0001031609380008183078400040bf839e0002053c0a7000102f611580008177075c00040b7890a000205acb0d000102ce260800081631ee400040ab87660002052c3390001028e3cc800081431dfc0004011802249e204fc189000102767ba800080e701cc000409ba3be000202ec05d000102567af800081273d84000408f95ae0002042c0850001020e0418000811b0b7c000408b85b60002043c2af000102061a5800080ff0d34000407d8362000203dc1a9000101e60d7800080af0004001804b000e00a415781d9010100a601f81790007) (q (ReplayFast.packedGroup 4 0x1ec01680c500620132016c04b010e0c841918233009a00bc07c40258012001c1958095157a0f8c4188593017e01ca009c003000e00240438fd709c202cc05185190176164c6244011801a0016002803e801f01a455e4005804a00440098729001200144598a7b116a2adc543861300b6003c4b3859703d621ba007c0db001e2582008c0110e5222d455b802512ce3e840028009000e021c0e1858712ee004c4d2800311f222f43df88bf0f2622cc58a8029226a025c79385cf10d22192012c009004a0012008c0050012004c0128009000e021c0e18729117a1efc31788bf0f2622cc58a89d314f622d455b8669005a00440198c6d006e3e8417286e0806f000c473836f0f963e1c45b82ed0e321b0c0de8d328067000c474802906de3b5a016c00311e625c41b7809700521d64176826f1efd00960018007010e19a406080159856010c02a8095004e02140454013801200142ff8669016a00f4214400f8b2e3bdc067886e800b1ca445f8793117a1efc0048003002a13cc002800f0026267c47c89a512ee161c014803280271ca445a84f311662c5453d8ab7004a018439488b313a629ec009897106de3e1c04b875902ea18dc17640138e5222cc53d8011116a2adc7d08038801f00540018729116a2adc5438009000e021c0098076800b) (ReplayFast.packedGroup 3 0x440468089011e286437284c5168e1c3414b825c803f00143298003000e180405288310046025401380550155003e007801780560012009c72b17de22d402f8ab7038202ea005c0050016257a008c0050ca6001c040807f076d003e00480b5003d002600b8005800a003c0208008801f00fc0018007000a0044009804b0012021c39688b5117622f445f8a8711161efc3c9800f0176017c044833d011e257c473896114321b2402d802909321b82007c01306560014007804a802700440038009018200840048007012a0f8c1958013004a2af438e80a3174d00860038009000a000c02a80210096021c05d805d010a))) (q (ReplayFast.packedGroup 2 0x2c00289070cc6260a005c009008a05e4903806f0012002c002872b116a2a1c00783370036165c164400b8016481c0048007010e0064006400f81b22632006c0d90159002e00e9206801300fc00b800f0096002c2cb84cf0012001c00180870025002e003800f001a0024060800300f2001432980870016) (q (ReplayFast.packedGroup 1 0x2400680050022003400485ff1062001c04a800f0016000c0004011801a002c00f4005806a0012007c00d0016002400286530006001c0438014801b) (ReplayFast.packedGroup 0 0x59007e003400480410016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h54 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,Z992,(R Z1769 u3 3),(R u121 Z2519 121)⟩,⟨⟨Z460,Z3782,Z460,Z460⟩,(R u71 Z1153 71),(R u6 Z1918 6),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z635 6),Z4037,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,(R Z2142 u58 58),(R u120 Z2894 120)⟩,⟨⟨(R u65 Z832 65),Z4139,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1553 27),Z2313,Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3629,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1034,(R Z1798 u67 67),Z2583⟩,⟨⟨Z504,Z3824,Z504,Z504⟩,(R u57 Z1225 57),(R u7 Z1974 7),Z2739⟩,⟨⟨(R u70 Z674 70),Z4056,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1476 u125 125),Z2185,(R u121 Z2944 121)⟩,⟨⟨Z873,Z4159,Z873,Z873⟩,(R u1 Z1647 1),Z2348,Z3376⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3701,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1065 6),Z1836,(R Z2620 u59 59)⟩,⟨⟨Z556,Z3866,Z556,Z556⟩,(R (R Z1292 u28 28) u58 58),(R (R (R Z2035 u8 8) u48 48) u56 56),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1494 32),(R Z2221 u123 123),(R Z3103 u123 123)⟩,⟨Z902,Z1695,Z2394,Z3439⟩⟩,⟨⟨⟨Z424,Z3739,Z424,Z424⟩,(R u7 Z1116 7),(R Z1875 u5 5),Z2661⟩,⟨⟨(R Z601 u5 5),Z4016,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u121 Z2093 121),(R u120 Z2838 120)⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4118,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R Z1533 u96 96),(R Z2275 u112 112),Z3247⟩,⟨Z952,Z1733,(R Z2430 u112 112),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1775,(R u121 Z2528 121)⟩,⟨⟨(R Z469 u66 66),Z3787,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1163,(R u54 (R u6 Z1925 6) 54),(R u120 Z2690 120)⟩,⟨⟨(R u6 Z644 6),Z4041,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1452 u61 61),Z2154,(R u120 (R Z2906 u118 118) 120)⟩,⟨⟨Z840,(R (R Z4144 u48 48) u112 112),Z840,Z840⟩,(R (R Z1582 u91 91) u96 96),(R Z2323 u125 125),Z3328⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3651,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1041,(R Z1823 u44 44),(R Z2591 u122 122)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3837,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1988 71),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z682,Z4061,Z682,Z682⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z880,Z4166,Z880,Z880⟩,Z1661,Z2362,Z3384⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3712,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1074 6),Z1840,(R Z2641 u123 123)⟩,⟨⟨Z568,Z3875,Z568,Z568⟩,Z1297,(R (R Z2059 u72 72) u112 112),Z2819⟩,⟨⟨(R u71 Z723 71),(R (R Z4105 u48 48) u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2253,Z3200⟩,⟨(R u27 Z913 27),Z1704,Z2399,Z3446⟩⟩,⟨⟨⟨Z434,Z3750,Z434,Z434⟩,(R u7 Z1124 7),Z1883,(R u120 Z2674 120)⟩,⟨⟨Z612,Z4022,Z612,Z612⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 Z2102 121),Z2843⟩,⟨⟨(R u1 Z798 1),Z4123,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1538 32),Z2289,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z973 u28 28),(R Z1743 u66 66),Z2488,Z3515⟩⟩⟩,⟨⟨⟨⟨Z161,Z3593,Z161,Z161⟩,Z1002,Z1783,Z2537⟩,⟨⟨(R u27 Z477 27),Z3803,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1190,(R u70 Z1944 70),Z2697⟩,⟨⟨(R u6 Z651 6),Z4046,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1456,(R Z2164 u122 122),(R u120 Z2910 120)⟩,⟨⟨Z854,Z4148,Z854,Z854⟩,(R u32 Z1589 32),(R Z2328 u125 125),Z3337⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3656,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1051 u69 69),Z1827,Z2601⟩,⟨⟨Z528,Z3854,Z528,Z528⟩,(R u121 Z1251 121),(R u71 Z1997 71),(R u54 Z2758 54)⟩,⟨⟨(R u7 Z695 7),Z4080,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1485 32),Z2201,Z3095⟩,⟨Z889,(R u65 Z1679 65),Z2374,Z3390⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3718,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1089 70),Z1847,(R Z2646 u123 123)⟩,⟨⟨Z576,Z3880,Z576,Z576⟩,Z1303,(R u57 Z2072 57),Z2824⟩,⟨⟨(R u71 Z730 71),Z4110,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2263,(R (R Z3210 u118 118) u122 122)⟩,⟨Z928,Z1720,Z2419,Z3472⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3763,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1130 7),Z1890,(R u120 Z2678 120)⟩,⟨⟨Z619,Z4026,Z619,Z619⟩,Z1416,(R u121 Z2109 121),Z2847⟩,⟨⟨(R u1 Z806 1),Z4127,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1543 32),(R Z2301 u61 61),(R u120 Z3292 120)⟩,⟨Z978,Z1748,(R u57 Z2497 57),Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3615,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1022,(R Z1794 u67 67),(R Z2565 u58 58)⟩,⟨⟨(R u27 Z490 27),Z3817,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1210 u72 72) u96 96),Z1958,(R u54 Z2707 54)⟩,⟨⟨(R u70 Z667 70),Z4052,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1465,(R Z2168 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z863,Z4153,Z863,Z863⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2336,Z3353⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1056 u69 69),Z1832,(R Z2615 u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3861,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1263 u91 91),(R u71 Z2003 71),(R u54 Z2762 54)⟩,⟨⟨(R u7 Z703 7),Z4084,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2214,(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z896 u66 66),(R u65 Z1685 65),(R Z2379 u112 112),Z3425⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3724,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1100 70),Z1851,Z2651⟩,⟨⟨Z580,Z3884,Z580,Z580⟩,(R Z1317 u122 122),(R u57 Z2080 57),(R u120 Z2834 120)⟩,⟨⟨(R u32 Z745 32),Z4114,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1528 u96 96),(R Z2270 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z948 u67 67) u91 91),Z1725,Z2424,Z3491⟩⟩,⟨⟨⟨Z453,Z3775,Z453,Z453⟩,(R u71 Z1146 71),(R Z1901 u69 69),Z2682⟩,⟨⟨(R Z628 u69 69),Z4031,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1423 u91 91) u96 96),Z2126,(R u120 Z2890 120)⟩,⟨⟨(R u65 Z824 65),(R (R Z4132 u48 48) u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1547 27),Z2306,Z3317⟩,⟨Z988,Z1754,(R u57 Z2505 57),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,Z993,(R Z1771 u3 3),(R u121 Z2522 121)⟩,⟨⟨Z463,Z3783,Z463,Z463⟩,(R u71 Z1155 71),(R u6 Z1920 6),Z2687⟩,⟨⟨(R u6 Z638 6),Z4038,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1449,(R (R Z2143 u44 44) u58 58),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z834 65),(R (R Z4140 u48 48) u112 112),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1575,Z2315,Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,Z1799,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,(R u57 Z1226 57),(R u7 Z1976 7),Z2742⟩,⟨⟨(R u70 Z676 70),Z4057,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),Z2188,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z875,Z4160,Z875,Z875⟩,(R u1 Z1653 1),(R Z2351 u48 48),Z3378⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3707,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u54 (R u6 Z1067 6) 54),Z1837,Z2623⟩,⟨⟨Z561,Z3868,Z561,Z561⟩,(R (R Z1293 u28 28) u58 58),(R u120 Z2040 120),Z2806⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),(R Z2222 u123 123),Z3158⟩,⟨(R u27 Z903 27),Z1696,Z2395,Z3441⟩⟩,⟨⟨⟨Z425,Z3742,Z425,Z425⟩,(R u7 Z1118 7),(R Z1876 u5 5),Z2662⟩,⟨⟨(R Z602 u5 5),Z4018,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1336 27),(R u121 Z2096 121),(R u120 Z2839 120)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4120,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1534,Z2276,Z3257⟩,⟨Z954,Z1736,(R Z2431 u112 112),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z1777,(R u121 Z2529 121)⟩,⟨⟨(R Z472 u66 66),Z3789,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u32 Z1168 32),(R u70 Z1935 70),(R u120 Z2691 120)⟩,⟨⟨(R u6 Z647 6),Z4042,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1453 u61 61),Z2156,(R u120 (R Z2907 u118 118) 120)⟩,⟨⟨Z845,(R (R Z4145 u48 48) u112 112),Z845,Z845⟩,(R (R Z1583 u91 91) u96 96),(R Z2325 u125 125),Z3331⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3652,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1043,(R Z1824 u44 44),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3839,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u57 Z1234 57),(R u71 Z1991 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z686,Z4062,Z686,Z686⟩,Z1481,(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z882,Z4167,Z882,Z882⟩,(R u65 Z1670 65),Z2363,Z3385⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3713,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u54 (R u6 Z1076 6) 54),Z1841,(R Z2642 u123 123)⟩,⟨⟨Z569,Z3876,Z569,Z569⟩,Z1298,Z2064,Z2820⟩,⟨⟨(R u71 Z726 71),Z4106,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2257,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨(R u27 Z916 27),Z1707,Z2401,Z3462⟩⟩,⟨⟨⟨Z437,Z3752,Z437,Z437⟩,(R u7 Z1126 7),Z1884,Z2675⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 Z2104 121),Z2844⟩,⟨⟨(R u1 Z800 1),(R (R Z4124 u48 48) u112 112),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2297 u61 61),(R Z3261 u125 125)⟩,⟨(R Z975 u28 28),(R Z1744 u66 66),(R u57 Z2490 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3596,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1003,Z1784,Z2541⟩,⟨⟨(R u27 Z480 27),Z3810,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u120 Z1193 120),(R u70 Z1946 70),Z2700⟩,⟨⟨(R u6 Z653 6),Z4047,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1457,Z2165,(R u120 (R Z2911 u118 118) 120)⟩,⟨⟨Z856,Z4150,Z856,Z856⟩,(R u32 Z1595 32),Z2329,Z3339⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3658,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1053 u69 69),Z1828,Z2606⟩,⟨⟨Z529,Z3858,Z529,Z529⟩,(R u121 Z1252 121),(R u71 Z1999 71),(R u54 Z2759 54)⟩,⟨⟨(R u7 Z697 7),Z4081,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2203,Z3096⟩,⟨(R Z892 u66 66),(R u65 Z1681 65),(R Z2376 u112 112),Z3412⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3719,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),Z1848,Z2647⟩,⟨⟨Z577,Z3881,Z577,Z577⟩,Z1306,(R u57 Z2074 57),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z732 71),Z4111,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2264,Z3211⟩,⟨Z931,Z1721,Z2420,Z3477⟩⟩,⟨⟨⟨Z448,Z3771,Z448,Z448⟩,(R u71 Z1139 71),Z1892,(R u120 Z2679 120)⟩,⟨⟨Z622,Z4027,Z622,Z622⟩,Z1417,Z2117,Z2849⟩,⟨⟨(R u1 Z808 1),Z4129,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1544 32),(R Z2302 u61 61),(R u120 Z3295 120)⟩,⟨Z981,Z1749,(R u57 Z2499 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3616,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1025 u5 5),(R Z1795 u67 67),Z2570⟩,⟨⟨(R u27 Z493 27),Z3818,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1216,(R u7 Z1965 7),Z2713⟩,⟨⟨(R u70 Z668 70),Z4053,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1466,(R Z2169 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z866 u2 2),Z4155,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2337,Z3372⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3670,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,Z1833,(R Z2616 u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3862,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1269,(R u71 Z2004 71),(R u54 Z2770 54)⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,(R Z2217 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z897 u66 66),Z1687,(R Z2381 u112 112),Z3432⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3733,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1105 u118 118),Z1852,Z2655⟩,⟨⟨Z590,Z3885,Z590,Z590⟩,(R Z1318 u122 122),(R u57 Z2081 57),(R u120 Z2835 120)⟩,⟨⟨(R u32 Z751 32),(R (R Z4115 u48 48) u112 112),(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1529 u96 96),(R Z2271 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R (R Z949 u67 67) u91 91),Z1727,Z2425,Z3495⟩⟩,⟨⟨⟨Z454,Z3776,Z454,Z454⟩,(R u71 Z1148 71),(R Z1902 u69 69),Z2683⟩,⟨⟨(R Z630 u69 69),Z4032,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2138 u44 44) u58 58),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z826 65),Z4133,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1549,Z2307,Z3318⟩,⟨Z989,Z1758,(R u57 Z2506 57),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3575,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z995,Z1773,(R u121 Z2523 121)⟩,⟨⟨Z466,Z3784,Z466,Z466⟩,(R u71 Z1156 71),(R u6 Z1923 6),Z2688⟩,⟨⟨(R u6 Z641 6),Z4039,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),Z2147,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z835 65),(R (R Z4141 u48 48) u112 112),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1576,Z2317,Z3325⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3644,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1037,Z1803,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z513,Z3833,Z513,Z513⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1977 7),Z2745⟩,⟨⟨(R u70 Z677 70),Z4058,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R (R Z2191 u44 44) u59 59),Z3052⟩,⟨⟨Z876,Z4161,Z876,Z876⟩,(R u1 Z1656 1),Z2360,Z3380⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3708,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1069 6),Z1838,Z2624⟩,⟨⟨Z563,Z3873,Z563,Z563⟩,(R (R Z1295 u28 28) u58 58),(R u120 Z2043 120),Z2817⟩,⟨⟨(R u71 Z720 71),Z4103,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),Z2251,(R u54 Z3178 54)⟩,⟨Z905,Z1698,Z2396,Z3443⟩⟩,⟨⟨⟨Z431,Z3746,Z431,Z431⟩,(R u7 Z1120 7),Z1880,Z2663⟩,⟨⟨Z609,Z4020,Z609,Z609⟩,(R u27 Z1339 27),(R u121 Z2098 121),(R u120 Z2840 120)⟩,⟨⟨Z792,Z4121,Z792,Z792⟩,(R u32 (R u27 Z1535 27) 32),Z2280,(R (R Z3258 u123 123) u125 125)⟩,⟨Z963,(R Z1741 u66 66),(R Z2432 u112 112),Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3589,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1000,Z1778,(R u121 Z2531 121)⟩,⟨⟨(R Z473 u66 66),Z3791,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u32 Z1174 32),(R u70 Z1938 70),(R u120 Z2692 120)⟩,⟨⟨(R u6 Z648 6),Z4043,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1454 u61 61),Z2158,(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z847,(R (R Z4146 u48 48) u112 112),Z847,Z847⟩,(R (R Z1585 u91 91) u96 96),(R Z2326 u125 125),Z3333⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3653,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1045,(R Z1825 u44 44),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3840,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u57 Z1235 57),(R u71 Z1993 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4078,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1482 32),(R Z2196 u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨Z884,(R u65 Z1673 65),Z2365,Z3386⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3715,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u54 (R u6 Z1077 6) 54),Z1843,(R Z2644 u123 123)⟩,⟨⟨Z574,Z3878,Z574,Z574⟩,Z1300,(R u57 Z2067 57),Z2821⟩,⟨⟨(R u71 Z727 71),Z4107,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2258,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨(R Z921 u3 3),Z1710,(R Z2404 u48 48),Z3469⟩⟩,⟨⟨⟨Z440,Z3756,Z440,Z440⟩,(R u7 Z1127 7),Z1886,Z2676⟩,⟨⟨Z616,(R (R Z4024 u48 48) u112 112),Z616,Z616⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 Z2106 121),Z2845⟩,⟨⟨(R u1 Z802 1),Z4125,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2299 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z976 u28 28),(R Z1745 u66 66),(R u57 Z2493 57),Z3522⟩⟩⟩,⟨⟨⟨⟨Z187,Z3613,Z187,Z187⟩,Z1004,Z1786,(R u54 Z2547 54)⟩,⟨⟨Z481,Z3811,Z481,Z481⟩,(R u120 Z1196 120),(R u70 Z1949 70),(R u54 Z2704 54)⟩,⟨⟨(R u70 Z661 70),Z4049,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1460,(R Z2166 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z858,Z4151,Z858,Z858⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2334,Z3341⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3661,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1054 u69 69),Z1829,Z2607⟩,⟨⟨Z532,Z3859,Z532,Z532⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R u54 Z2760 54)⟩,⟨⟨(R u7 Z700 7),(R (R Z4082 u48 48) u112 112),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,Z2205,Z3097⟩,⟨(R Z894 u66 66),(R u65 Z1682 65),(R Z2377 u112 112),Z3415⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3721,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1095 70),Z1849,Z2649⟩,⟨⟨Z578,Z3882,Z578,Z578⟩,Z1307,(R u57 Z2076 57),(R Z2830 u56 56)⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,Z1525,Z2265,Z3231⟩,⟨Z937,Z1722,Z2421,Z3483⟩⟩,⟨⟨⟨Z450,Z3773,Z450,Z450⟩,(R u71 Z1142 71),Z1895,(R u120 Z2680 120)⟩,⟨⟨Z625,Z4029,Z625,Z625⟩,Z1421,Z2122,Z2850⟩,⟨⟨Z814,Z4130,Z814,Z814⟩,(R u27 Z1545 27),Z2303,(R u120 Z3301 120)⟩,⟨Z982,Z1751,(R u57 Z2502 57),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3619,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1027 u5 5),(R Z1796 u67 67),Z2571⟩,⟨⟨(R Z496 u3 3),Z3820,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z670 70),Z4054,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,Z2170,(R u121 Z2942 121)⟩,⟨⟨(R Z868 u2 2),Z4156,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1640,Z2339,Z3373⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3689,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1060 6),Z1834,(R Z2618 u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3863,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1275,Z2005,(R u54 Z2771 54)⟩,⟨⟨(R u7 Z706 7),Z4087,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1492 32),(R Z2219 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨Z898,Z1693,Z2382,Z3433⟩⟩,⟨⟨⟨Z417,Z3735,Z417,Z417⟩,Z1110,Z1869,Z2656⟩,⟨⟨Z596,Z3886,Z596,Z596⟩,(R Z1319 u122 122),(R u57 Z2083 57),(R u120 Z2836 120)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4116,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R Z1530 u96 96),(R Z2272 u112 112),(R (R Z3237 u59 59) u61 61)⟩,⟨(R (R Z950 u67 67) u91 91),Z1730,Z2427,Z3498⟩⟩,⟨⟨⟨Z457,Z3778,Z457,Z457⟩,(R u71 Z1150 71),Z1905,(R u120 Z2684 120)⟩,⟨⟨(R Z631 u69 69),Z4034,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2140 u44 44) u58 58),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z828 65),Z4134,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1550,Z2309,Z3319⟩,⟨Z990,Z1760,Z2511,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,Z997,Z1774,(R u121 Z2525 121)⟩,⟨⟨(R Z468 u66 66),Z3786,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1158,(R u54 (R u6 Z1924 6) 54),Z2689⟩,⟨⟨(R u6 Z642 6),(R (R Z4040 u48 48) u112 112),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1451 u61 61),Z2150,(R u120 Z2904 120)⟩,⟨⟨(R u65 Z837 65),(R (R Z4142 u48 48) u112 112),(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1581 u91 91) u96 96),Z2320,Z3327⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3645,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1039,(R Z1820 u44 44),(R Z2590 u118 118)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3835,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1978 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4060,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z878,Z4165,Z878,Z878⟩,(R u1 Z1659 1),Z2361,Z3382⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3710,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u54 (R u6 Z1073 6) 54),Z1839,Z2630⟩,⟨⟨Z566,Z3874,Z566,Z566⟩,Z1296,(R u120 Z2049 120),Z2818⟩,⟨⟨(R u71 Z721 71),Z4104,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2252,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u27 Z907 27),Z1701,Z2398,Z3445⟩⟩,⟨⟨⟨Z433,Z3749,Z433,Z433⟩,(R u7 Z1122 7),Z1881,Z2667⟩,⟨⟨Z610,Z4021,Z610,Z610⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 Z2100 121),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z795 1),Z4122,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1537 32),Z2283,(R (R Z3259 u123 123) u125 125)⟩,⟨Z964,(R Z1742 u66 66),(R Z2433 u112 112),Z3512⟩⟩⟩,⟨⟨⟨⟨Z141,Z3591,Z141,Z141⟩,Z1001,Z1780,(R u121 Z2532 121)⟩,⟨⟨Z474,Z3792,Z474,Z474⟩,(R (R Z1186 u8 8) u56 56),(R u70 Z1940 70),Z2693⟩,⟨⟨(R u6 Z650 6),Z4045,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1455,Z2161,(R u120 (R Z2909 u118 118) 120)⟩,⟨⟨Z849,Z4147,Z849,Z849⟩,(R Z1586 u91 91),(R Z2327 u125 125),Z3335⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3654,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1048,Z1826,Z2594⟩,⟨⟨Z527,Z3841,Z527,Z527⟩,(R u121 Z1249 121),(R u71 Z1994 71),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4079,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1483 32),Z2198,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨Z886,(R u65 Z1676 65),Z2372,Z3388⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3716,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1086 70),Z1846,(R Z2645 u123 123)⟩,⟨⟨Z575,Z3879,Z575,Z575⟩,Z1301,(R u57 Z2070 57),Z2823⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2259,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨Z925,(R Z1716 u2 2),(R Z2406 u48 48),Z3470⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3757,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1129 7),Z1889,Z2677⟩,⟨⟨Z618,Z4025,Z618,Z618⟩,Z1415,(R u121 Z2107 121),Z2846⟩,⟨⟨(R u1 Z804 1),Z4126,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2300 u61 61),Z3291⟩,⟨(R Z977 u28 28),Z1746,(R u57 Z2496 57),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3614,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1019,Z1789,(R u54 Z2548 54)⟩,⟨⟨(R u27 Z484 27),Z3816,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u120 Z1202 120),(R Z1952 u118 118),(R u54 Z2706 54)⟩,⟨⟨(R u70 Z664 70),Z4051,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,(R Z2167 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z860,Z4152,Z860,Z860⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2335,Z3351⟩⟩,⟨⟨⟨Z368,Z3663,Z368,Z368⟩,(R Z1055 u69 69),Z1830,Z2613⟩,⟨⟨Z538,Z3860,Z538,Z538⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z701 7),Z4083,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2207,Z3098⟩,⟨(R Z895 u66 66),(R u65 Z1684 65),(R Z2378 u112 112),Z3417⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3722,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1097 70),Z1850,Z2650⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,Z1312,(R u57 Z2078 57),(R u120 Z2833 120)⟩,⟨⟨Z739,Z4113,Z739,Z739⟩,Z1526,Z2269,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z945 u67 67) u91 91),Z1724,Z2422,Z3488⟩⟩,⟨⟨⟨Z451,Z3774,Z451,Z451⟩,(R u71 Z1144 71),(R Z1900 u69 69),Z2681⟩,⟨⟨(R Z627 u69 69),Z4030,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1422 u91 91) u96 96),Z2124,Z2858⟩,⟨⟨(R u65 Z821 65),Z4131,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1546 27),Z2304,(R (R Z3313 u96 96) u112 112)⟩,⟨Z983,Z1752,(R u57 Z2503 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3620,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1032,(R Z1797 u67 67),Z2577⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,(R u57 Z1223 57),(R u7 Z1973 7),Z2738⟩,⟨⟨(R u70 Z673 70),(R (R Z4055 u48 48) u112 112),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1471,Z2181,(R u121 Z2943 121)⟩,⟨⟨Z872,Z4157,Z872,Z872⟩,(R u1 Z1644 1),Z2346,Z3375⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3696,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),Z1835,(R Z2619 u59 59)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3864,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),Z2011,(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z709,Z4088,Z709,Z709⟩,(R u32 Z1493 32),(R Z2220 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u27 Z900 27),Z1694,Z2393,Z3437⟩⟩,⟨⟨⟨Z421,Z3737,Z421,Z421⟩,(R u7 Z1113 7),(R Z1874 u5 5),Z2657⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,(R Z1320 u122 122),Z2086,(R u120 Z2837 120)⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4117,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,(R Z1531 u96 96),(R Z2274 u112 112),Z3245⟩,⟨Z951,Z1731,(R Z2429 u112 112),Z3505⟩⟩,⟨⟨⟨Z459,Z3780,Z459,Z459⟩,(R u71 Z1152 71),(R u54 (R u6 Z1915 6) 54),(R u120 Z2685 120)⟩,⟨⟨Z633,Z4036,Z633,Z633⟩,Z1428,(R (R Z2141 u44 44) u58 58),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z830 65),Z4137,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1552 27),Z2311,Z3320⟩,⟨Z991,Z1763,(R u121 Z2516 121),Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
