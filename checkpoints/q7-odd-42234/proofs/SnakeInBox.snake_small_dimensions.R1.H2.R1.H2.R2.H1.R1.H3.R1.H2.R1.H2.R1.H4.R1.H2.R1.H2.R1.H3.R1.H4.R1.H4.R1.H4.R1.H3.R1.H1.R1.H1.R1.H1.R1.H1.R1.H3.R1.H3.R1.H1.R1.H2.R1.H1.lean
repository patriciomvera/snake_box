import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2460609 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144045712696983758) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 3506559) (lf 3422904355) (lf 3422904355)) (lf 4228341791) (lf 119311441764505)) (node (node (lf 647175) (lf 141304359002337) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 15436144742) (lf 128105521160359) (lf 128105521160359)) (lf 954873085387358340) (lf 121510733455517)) (node (node (lf 6641530511650192507012) (lf 3195173) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122169894) (lf 138549740404776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979607107) (lf 9445746397716005191840)) (node (node (lf 981886983818403986) (lf 3490133) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1396149972701069334) (lf 17047486590) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1728595) (lf 66527500738601))) (node (node (node (lf 873787397950718084) (lf 1859795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 12482723845) (lf 55528894275619) (lf 55528894275619)) (lf 105015844126878) (lf 136903761928345)) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 1826911)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288703017) (lf 117660227125306) (lf 3288703017) (lf 3288703017)) (lf 1053962173398212802) (lf 15504007331)) (node (node (lf 10805813397) (lf 3342687) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 14430134419) (lf 7181459499))) (node (node (node (lf 1237127) (lf 140754200232120) (lf 1237127) (lf 1237127)) (node (lf 810742502202318980) (lf 15704342533) (lf 810742502202318980) (lf 810742502202318980)) (lf 5033730115) (lf 12765570287405265141786)) (node (node (lf 82814444134824463330082835) (lf 3211535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 15704662122) (lf 837765199746654370) (lf 837765199746654370)) (lf 40136939708425) (lf 140202833862871)) (node (node (lf 101715094462601) (lf 3440955) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840787) (lf 136352864600136) (lf 3959840787) (lf 3959840787)) (lf 14832738501) (lf 61029808136231)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 119311307415701) (lf 876589))) (node (node (node (lf 368669) (lf 210015244632158) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 12080701492) (lf 783718705347707014) (lf 783718705347707014)) (lf 8338874188302428700867) (lf 1810525)) (node (node (lf 29139004497941) (lf 3424537) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 114912455598217) (lf 123710025212121)) (node (node (lf 50031738724379) (lf 3408201) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740181) (lf 128657222615126) (lf 101716973740181) (lf 101716973740181)) (lf 14966972619) (lf 1071983720075411622)) (node (node (lf 2214830105) (lf 3449251) (lf 2214830105) (lf 2214830105)) (lf 95509714816837451367415836) (lf 1540282755446259734) (lf 8523735143)))) (node (node (node (node (lf 548883) (lf 1144045712428351662) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1089543) (lf 11476967587) (lf 11476967587)) (lf 1040447) (lf 136903762043081)) (node (node (lf 1302673) (lf 141304291885280) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 16644104312) (lf 128104447385737) (lf 128104447385737)) (lf 47833655337027) (lf 139103322218709)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 116560312827956) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 1859683)) (node (node (lf 4093878299) (lf 3424599) (lf 4093878299) (lf 4093878299)) (node (lf 136901614182553) (lf 16912449636) (lf 136901614182553) (lf 136901614182553)) (lf 5704933395) (lf 7047028777))) (node (node (node (lf 303109) (lf 2039929) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 14227767301) (lf 55528894341157) (lf 55528894341157)) (lf 139650795946142) (lf 9150593986187843141784)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 14228267092) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486189767) (lf 69825364451407)) (node (node (lf 963857191810515078) (lf 3424565) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97318457409680) (lf 126456320278586) (lf 97318457409680) (lf 97318457409680)) (lf 630859) (lf 57731139264581)) (node (node (lf 14832345237) (lf 3424613) (lf 14832345237) (lf 14832345237)) (lf 103916399648939) (lf 1744981) (lf 131407411962059))) (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 16912449541) (lf 3154452519) (lf 3154452519)) (lf 5570617411) (lf 121510733439179)) (node (node (lf 14161191059) (lf 3326223) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 16912621692) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101532526851584983048) (lf 122610245099727)) (node (node (lf 119307280490633) (lf 3375425) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824099) (lf 119860995244116) (lf 12550824099) (lf 12550824099)) (lf 6376005711) (lf 13208364209916567142438)) (node (node (lf 10805829783) (lf 3457393) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 990910679573217428) (lf 827469))) (node (node (node (lf 1417361) (lf 1720444884026638398) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 13422878792) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 68725718605901)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 139648178307096) (lf 12684992677) (lf 12684992677)) (lf 128107668971721) (lf 123710025179345)) (node (node (lf 10404368998033204142098) (lf 3539273) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 15034171482) (lf 103915996881045) (lf 103915996881045)) (lf 16040845519) (lf 57731273498697)) (node (node (lf 725166411895472272) (lf 3187075) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021037) (lf 122609976631495) (lf 8523735087)))) (node (node (node (node (lf 1335429) (lf 7449944113) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1089553) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 136904298930389)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 17046757502) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 139103053717709)) (node (node (lf 47830836387863) (lf 3424553) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 12080414772) (lf 12819226791) (lf 12819226791)) (lf 129207314784459) (lf 6778806307)) (node (node (lf 6241394717) (lf 3359067) (lf 6241394717) (lf 6241394717)) (node (lf 136351858360472) (lf 138553901154406) (lf 136351858360472) (lf 136351858360472)) (lf 6107586627) (lf 128108608430249))) (node (node (node (lf 1351813) (lf 25233924200) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 14630469637) (lf 95119098552483) (lf 95119098552483)) (lf 4228259873) (lf 52233044189211)) (node (node (lf 1543675923) (lf 3227913) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 14630920282) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 12913148743045081579550)) (node (node (lf 18143619751945) (lf 3359031) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 139650460008506) (lf 434227) (lf 434227)) (lf 6241755205) (lf 55531981545509)) (node (node (lf 2214846491) (lf 3359079) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 1531274456545771588) (lf 130857656139978))) (node (node (node (lf 110512261243017) (lf 17181941980) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 1187847) (lf 56628003266595) (lf 56628003266595)) (lf 13356277955) (lf 122610245066907)) (node (node (lf 12013756563) (lf 3195157) (lf 12013756563) (lf 12013756563)) (node (lf 4094009387) (lf 98966247473176) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 140202699612319)) (node (node (lf 7969714099905612644488) (lf 3522881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 128657088397396) (lf 29140480991253) (lf 29140480991253)) (lf 6375989319) (lf 131407277777095)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 1761367) (lf 8389435469))) (node (node (node (lf 1679493) (lf 141304358756543) (lf 1679493) (lf 1679493)) (node (lf 10920688686960707141640) (lf 14362402902) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042054213) (lf 12839352759550854397980)) (node (node (lf 117108257235091) (lf 3408159) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 116559507521576) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 141302345490593)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (node (lf 846776247694688404) (lf 136354072559706) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436448841) (lf 7047274537)) (node (node (lf 1335331) (lf 3416479) (lf 1335331) (lf 1335331)) (lf 851282596235411612) (lf 8191327264458147414166) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 11274616837) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 136903762026649)) (node (node (lf 1695919) (lf 3260675) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 11275477032) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 9298167940976811344028)) (node (node (lf 84023517438318590189256710) (lf 3162411) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 10805813403) (lf 3277149) (lf 10805813403) (lf 10805813403)) (node (lf 11584834534455804051498) (lf 139653681234026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14295916739) (lf 128108541313192))) (node (node (node (lf 188423) (lf 141303956054201) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 819205) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969645944864) (lf 104575551798932480008470554)) (node (node (lf 1812127763) (lf 3260685) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 1187940) (lf 102816082649251) (lf 102816082649251)) (lf 8486466154191170060422) (lf 123710025195727)) (node (node (lf 1261025489527668744) (lf 3506487) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 483379) (lf 15034024008) (lf 483379) (lf 483379)) (lf 13758980293) (lf 13134550210374361710628)) (node (node (lf 2080595991) (lf 3506535) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 1531274456545656852) (lf 1071985919098699946))) (node (node (node (lf 237585) (lf 16980345020) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 10201653272) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 999920078253867162)) (node (node (lf 29138736029715) (lf 3227927) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 117657945423896) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 8265145767599913156766)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387137825643986964) (lf 119861129461846) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14027448519) (lf 1071984270166999238)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 8389107765) (lf 52232641372183) (lf 7449960551))) (node (node (node (lf 918828892453732484) (lf 140754602934462) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331913224) (lf 1835143) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 117111747289283) (lf 139103322218715)) (node (node (lf 99516339658901) (lf 3244321) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 11275108392) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443753096) (lf 141302345441441)) (node (node (lf 120409073901723) (lf 3375445) (lf 120409073901723) (lf 120409073901723)) (node (lf 170428463464486) (lf 15436873830) (lf 170428463464486) (lf 170428463464486)) (lf 941365585509941392) (lf 8121032805)) (node (node (lf 6644080675) (lf 3383707) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 999917328870719638) (lf 140203773485263))))) (node (node (node (node (node (lf 548869) (lf 1144045712696983726) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 3539327) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 123709622509769)) (node (node (lf 647199) (lf 141304358969569) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 15704342535) (lf 128104984289445) (lf 128104984289445)) (lf 954875284410613892) (lf 139103053766861)) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 1286173) (lf 3539285) (lf 1286173) (lf 1286173)) (node (lf 101716973658265) (lf 15435874404) (lf 101716973658265) (lf 101716973658265)) (lf 5839167571) (lf 57731139051561))) (node (node (node (lf 1089541) (lf 1859763) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 12483338298) (lf 29140078370853) (lf 29140078370853)) (lf 139650796044462) (lf 8265118743802991411352)) (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 13422362641) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 52232909938767)) (node (node (lf 711652314142883974) (lf 3440943) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 401453) (lf 119859250413626) (lf 401453) (lf 401453)) (lf 1679437) (lf 15772442819)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (lf 105016045559987) (lf 14698569923) (lf 61030076801099))) (node (node (node (lf 1368199) (lf 136904768684216) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 15704563818) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 122610379350227)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120437257) (lf 123710025162911)) (node (node (lf 119307280507017) (lf 3522875) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550840499) (lf 138551887888456) (lf 12550840499) (lf 12550840499)) (lf 990906280989769924) (lf 13208364209916567371846)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 4094124085) (lf 121510330671253) (lf 8389484645))) (node (node (node (lf 630813) (lf 210015244632126) (lf 630813) (lf 630813)) (node (lf 1035920284480454790) (lf 12482723847) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1613893) (lf 51133398294605)) (node (node (lf 46731190542357) (lf 3473689) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 128653061865496) (lf 12684992683) (lf 12684992683)) (lf 128107668906181) (lf 123710025212113)) (node (node (lf 50031738740763) (lf 3424585) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995733) (lf 136353804124246) (lf 103915996995733) (lf 103915996995733)) (lf 16040714443) (lf 1908841)) (node (node (lf 10625473221738958618640) (lf 3473785) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665325) (lf 122610110882003) (lf 7449927759)))) (node (node (node (node (lf 548899) (lf 909417) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1106053) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 119311441666201)) (node (node (lf 1433745) (lf 141304291852512) (lf 1433745) (lf 1433745)) (node (lf 101716705222793) (lf 16912449543) (lf 101716705222793) (lf 101716705222793)) (lf 56629748359235) (lf 123709890928797)) (node (node (lf 1677910035) (lf 3309863) (lf 1677910035) (lf 1677910035)) (node (lf 11745452199) (lf 117659824472116) (lf 11745452199) (lf 11745452199)) (lf 129206509478091) (lf 6913040483)) (node (node (lf 6241361947) (lf 3473751) (lf 6241361947) (lf 6241361947)) (node (lf 101716906541208) (lf 17046683748) (lf 101716906541208) (lf 101716906541208)) (lf 6107619411) (lf 66527500509225))) (node (node (node (lf 565253) (lf 25233924200) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 14228168788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019321196232862) (lf 9150593986187708924056)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318609451) (lf 14362001425) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023060679) (lf 69825364451359)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (node (lf 97318457376912) (lf 128655343566906) (lf 97318457376912) (lf 97318457376912)) (lf 5436448837) (lf 57731139264549)) (node (node (lf 14832607389) (lf 3457381) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 51132995624981) (lf 131407411962027))) (node (node (node (lf 79790579942186610048679940) (lf 8389369917) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 16912523388) (lf 56628003282983) (lf 56628003282983)) (lf 6644359235) (lf 121510733439131)) (node (node (lf 10403111059) (lf 3490067) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 17046683665) (lf 1417261) (lf 1417261)) (lf 12101532530700077023240) (lf 140202699612375)) (node (node (lf 119309428007061) (lf 3408193) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824083) (lf 15034122324) (lf 12550824083) (lf 12550824083)) (lf 7449747535) (lf 131407277777123)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 972894631594852500) (lf 827437))) (node (node (node (lf 1679505) (lf 1720444884026638398) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 14227767303) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846773498580123812) (lf 98967321215016) (lf 846773498580123812) (lf 846773498580123812)) (lf 128107132035209) (lf 141302345490649)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571364) (lf 14630551642) (lf 846777897163571364) (lf 846777897163571364)) (lf 8781650092566125297862) (lf 57731273498665)) (node (node (lf 1008894837821505680) (lf 3219847) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021021) (lf 118211661586583) (lf 69826438324327)))) (node (node (node (node (lf 1597573) (lf 7449747505) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1187973) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 123709622493337)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 10200743953) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47834057990211) (lf 139103053717661)) (node (node (lf 5838675991) (lf 3457321) (lf 5838675991) (lf 5838675991)) (node (lf 16040452263) (lf 126455917625396) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 4093878293) (lf 3391835) (lf 4093878293) (lf 4093878293)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (lf 6107586579) (lf 136904835670185))) (node (node (node (lf 1613957) (lf 25233924200) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 14630821978) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969645944864) (lf 51133398212635)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 1835025) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 12913288357382577569822)) (node (node (lf 1261025489527685140) (lf 3408183) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3959857203) (lf 116561655005256) (lf 3959857203) (lf 3959857203)) (lf 630853) (lf 7047258181)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 1531274456545771540) (lf 130857656139946))) (node (node (node (lf 6198790635083801870468) (lf 17181941948) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912532515) (lf 1105937) (lf 6912532515) (lf 6912532515)) (lf 13624713411) (lf 122610245001371)) (node (node (lf 14161240211) (lf 3227925) (lf 14161240211) (lf 14161240211)) (node (lf 368683) (lf 102264782405656) (lf 368683) (lf 368683)) (lf 110514274869385) (lf 140202699579599)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 136353669906516) (lf 33538661720085) (lf 33538661720085)) (lf 7449731143) (lf 131407277777063)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 52232641470535) (lf 8389435437))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 10920940892388331929636) (lf 14630469639) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 55531042086981) (lf 12839492372788972978204)) (node (node (lf 99516339626131) (lf 3522847) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 117659019165736) (lf 4228259887) (lf 4228259887)) (lf 8560226109437932765320) (lf 141302345474265)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163456660) (lf 138553095848026) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396576851988690042896) (lf 66527500755017)) (node (node (lf 2617548835) (lf 3441021) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913260) (lf 999917878962176150) (lf 140203773485287)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 11275378728) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 136904298930377)) (node (node (lf 927837191354318982) (lf 3293443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 12080021521) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217785703672605851654) (lf 9298167940976811278492)) (node (node (lf 87421443301523) (lf 3195179) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719401) (lf 139650057355316) (lf 3288719401) (lf 3288719401)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 10537361557) (lf 3342685) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455804051482) (lf 138555109113976) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14295916691) (lf 136355079848104))) (node (node (node (lf 319495) (lf 136904835801273) (lf 319495) (lf 319495)) (node (lf 774711505958748292) (lf 1089636) (lf 774711505958748292) (lf 774711505958748292)) (lf 175926021586976) (lf 12765570287955625000986)) (node (node (lf 5570224147) (lf 3293453) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 15435874321) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489772093574) (lf 140202833862875)) (node (node (lf 88520954929301) (lf 3522871) (lf 88520954929301) (lf 88520954929301)) (node (lf 417827) (lf 13422592072) (lf 417827) (lf 417827)) (lf 14832738507) (lf 1892455)) (node (node (lf 4228112411) (lf 3539303) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 121510330785941) (lf 876645))) (node (node (node (lf 368657) (lf 140754468700348) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 11274616839) (lf 127004935774371) (lf 127004935774371)) (lf 15235342531) (lf 999920078253801626)) (node (node (lf 46730922074131) (lf 3277079) (lf 46730922074131) (lf 46730922074131)) (node (lf 368677) (lf 119856968712216) (lf 368677) (lf 368677)) (lf 119310502125705) (lf 9371954918371161194654)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 11363464594523139899412) (lf 15034138710) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 1071984270166999206)) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 1540282755446358086) (lf 8523735147))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 819207) (lf 101716168335525) (lf 101716168335525)) (lf 117111747322053) (lf 123709890977949)) (node (node (lf 117108525703317) (lf 3277089) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 141302345375905)) (node (node (lf 120409073868947) (lf 3391829) (lf 120409073868947) (lf 120409073868947)) (node (lf 170428463464470) (lf 15705309290) (lf 170428463464470) (lf 170428463464470)) (lf 1008921229322190992) (lf 7047258185)) (node (node (lf 2886000675) (lf 3408255) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 123709622509781) (lf 140203773485231))))) (node (node (node (node (node (lf 286727) (lf 1076488969238724782) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 57349) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 516143) (lf 136904298930391)) (node (node (lf 647215) (lf 141304224751841) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 15704580202) (lf 101716168319113) (lf 101716168319113)) (lf 954875284611965060) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 102266661453876) (lf 11879702695) (lf 11879702695)) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 2214830107) (lf 3359063) (lf 2214830107) (lf 2214830107)) (node (lf 136901614280873) (lf 15704342628) (lf 136901614280873) (lf 136901614280873)) (lf 6107603027) (lf 8121032777))) (node (node (node (lf 73733) (lf 1728691) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 13422362629) (lf 55528357437477) (lf 55528357437477)) (lf 139650796044446) (lf 9150593986187843240088)) (node (node (lf 663569) (lf 3482023) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 13422960712) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 69825364451415)) (node (node (lf 963853893275631750) (lf 3375413) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 401449) (lf 15033909306) (lf 401449) (lf 401449)) (lf 5167996997) (lf 15772442787)) (node (node (lf 14832378013) (lf 3375461) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 14698569875) (lf 61030076801067))) (node (node (node (lf 1630343) (lf 1153058409375531192) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 16643981317) (lf 2751782947) (lf 2751782947)) (lf 6644342851) (lf 122610379350219)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532530700077023300) (lf 140202833862863)) (node (node (lf 119309428007063) (lf 3277117) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170915) (lf 139651399532616) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 13208364209916567371814)) (node (node (lf 86441664369572614550798358) (lf 3342703) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124077) (lf 990910679573217476) (lf 8389484621))) (node (node (node (lf 9887797121271134814212) (lf 210015244501054) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583082487942) (lf 12483354682) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734143692867) (lf 68725718605909)) (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 136349643374616) (lf 11879686309) (lf 11879686309)) (lf 119310502109321) (lf 141302345490653)) (node (node (lf 50031738707987) (lf 3457353) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 138552827412566) (lf 99517816152213) (lf 99517816152213)) (lf 14966972615) (lf 7047274597)) (node (node (lf 123705863954585) (lf 3506553) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 119311441748167) (lf 7449927727)))) (node (node (node (node (lf 9518817198302440767492) (lf 909393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 136903762043033)) (node (node (lf 1695889) (lf 141304157634784) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 16912539772) (lf 128105521225897) (lf 128105521225897)) (lf 47834058006599) (lf 139103322218701)) (node (node (lf 47830433718291) (lf 3375401) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 119858847760436) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 7181475939)) (node (node (lf 2214830101) (lf 3490135) (lf 2214830101) (lf 2214830101)) (node (lf 136351858458792) (lf 128658296356966) (lf 136351858458792) (lf 136351858458792)) (lf 5839151171) (lf 136904835915977))) (node (node (node (lf 1122437) (lf 25233924200) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 14362001413) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228358193) (lf 1794139)) (node (node (lf 1712273) (lf 3178761) (lf 1712273) (lf 1712273)) (node (lf 96218878664867) (lf 14362484822) (lf 96218878664867) (lf 96218878664867)) (lf 118211393151171) (lf 69825364418639)) (node (node (lf 18143619768341) (lf 3506485) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318323159184) (lf 136351925076026) (lf 97318323159184) (lf 97318323159184)) (lf 6241787981) (lf 6778806341)) (node (node (lf 8117414157133615939732) (lf 3506533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 46734814781461) (lf 131407411765419))) (node (node (node (lf 79791760533807327459983364) (lf 208915598639164) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912548903) (lf 17046683653) (lf 6912548903) (lf 6912548903)) (lf 6644392003) (lf 121510733373595)) (node (node (lf 12013723795) (lf 3522835) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 17046839422) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077006856) (lf 122610245099679)) (node (node (lf 101715631349897) (lf 3440961) (lf 101715631349897) (lf 101715631349897)) (node (lf 837768498751226002) (lf 14227898452) (lf 837768498751226002) (lf 837768498751226002)) (lf 5302214727) (lf 128108608643271)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 990909030104334484) (lf 1024077))) (node (node (node (lf 1286277) (lf 141304358887647) (lf 1286277) (lf 1286277)) (node (lf 57727112241189) (lf 14228185172) (lf 57727112241189) (lf 57727112241189)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 86321931657363) (lf 3244315) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 128107668906121) (lf 123710025179297)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571348) (lf 126458467762266) (lf 846777897163571348) (lf 846777897163571348)) (lf 1712209) (lf 8121032807)) (node (node (lf 1008894837821472912) (lf 3375485) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139100905971885) (lf 122609976533143) (lf 69826438291535)))) (node (node (node (node (lf 1204359) (lf 663601) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 10200743941) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 136903762026697)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 10201735192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 9298167940976811344076)) (node (node (lf 5838659603) (lf 3506473) (lf 5838659603) (lf 5838659603)) (node (lf 16040583343) (lf 128654940913716) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 6241361941) (lf 3440987) (lf 6241361941) (lf 6241361941)) (node (lf 34638576115739) (lf 136355146301546) (lf 34638576115739) (lf 34638576115739)) (lf 14430150867) (lf 136355080093896))) (node (node (node (lf 1105927) (lf 141303956185305) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1835013) (lf 99517413499043) (lf 99517413499043)) (lf 175926021685296) (lf 52232909905947)) (node (node (lf 3422724115) (lf 3195149) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 1835153) (lf 129204227498147) (lf 129204227498147)) (lf 7896134315035445444742) (lf 12913288357382309134366)) (node (node (lf 1261021641035644936) (lf 3424567) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3557187619) (lf 117661166649416) (lf 3557187619) (lf 3557187619)) (lf 761933) (lf 7047258149)) (node (node (lf 4228128799) (lf 3424615) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 1531270608053633044) (lf 130857655943338))) (node (node (node (lf 7379382255801213173892) (lf 140754468700348) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 1187975) (lf 6912598055) (lf 6912598055)) (lf 14161584323) (lf 120410684874907)) (node (node (lf 7748434236364146507923) (lf 3277077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 109961363914776) (lf 3288703013) (lf 3288703013)) (lf 119311039013063) (lf 140202699579551)) (node (node (lf 7969822186296669536392) (lf 3391811) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674136125476) (lf 138552693194836) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7449862223) (lf 128108608413863)) (node (node (lf 12819095703) (lf 3506547) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 52232641470487) (lf 13429788190295175299116))) (node (node (node (lf 1679517) (lf 140754603065566) (lf 1679517) (lf 1679517)) (node (lf 10920940888539839889416) (lf 14630838362) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 97926681079912863791333380) (lf 123709890978005)) (node (node (lf 117108525670547) (lf 3178785) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 119858042454056) (lf 7449485359) (lf 7449485359)) (lf 8560262138234951729288) (lf 123709890961569)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (node (lf 3422871575) (lf 139652607492186) (lf 3422871575) (lf 3422871575)) (lf 123709085573321) (lf 66527500754985)) (node (node (lf 2885984291) (lf 3539325) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 972895731106496662) (lf 131407411994831)))) (node (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 12080021509) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 123709622395033)) (node (node (lf 1187857) (lf 3326211) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 12080783412) (lf 1400875) (lf 1400875)) (lf 98531217821735768226848774) (lf 9298154428528259072156)) (node (node (lf 118207768879251) (lf 3244331) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719401) (lf 109963645616186) (lf 3288719401) (lf 3288719401)) (lf 1053955576194228418) (lf 15772475619)) (node (node (lf 12684861595) (lf 3277151) (lf 12684861595) (lf 12684861595)) (node (lf 11584834534455803985946) (lf 139654620758136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14698602707) (lf 1925227))) (node (node (node (lf 581639) (lf 140754200363224) (lf 581639) (lf 581639)) (node (lf 810740302977712260) (lf 15435874309) (lf 810740302977712260) (lf 810740302977712260)) (lf 175925887369248) (lf 12765570287955624935450)) (node (node (lf 3422773267) (lf 3326221) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 15436226662) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 123710025195679)) (node (node (lf 101715094462613) (lf 3359035) (lf 101715094462613) (lf 101715094462613)) (node (lf 417811) (lf 126457259802696) (lf 417811) (lf 417811)) (lf 14027432133) (lf 61029808365607)) (node (node (lf 6375596059) (lf 3391851) (lf 6375596059) (lf 6375596059)) (lf 846779546229620890) (lf 121510599237829) (lf 1024107))) (node (node (node (lf 630801) (lf 2089087) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 11275395112) (lf 127005338443943) (lf 127005338443943)) (lf 14161633475) (lf 990912328639266970)) (node (node (lf 46731190509587) (lf 3375385) (lf 46731190509587) (lf 46731190509587)) (node (lf 499757) (lf 15033630744) (lf 499757) (lf 499757)) (lf 128106595147913) (lf 9371954918371161129118)) (node (node (lf 50029859676187) (lf 3342663) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674136010772) (lf 14362116182) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 16040730831) (lf 1044962122311188646)) (node (node (lf 1318945) (lf 3408249) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 1540282755446358038) (lf 7449960527))) (node (node (node (lf 385041) (lf 140203706269886) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 1106020) (lf 128104447402149) (lf 128104447402149)) (lf 7822338331541218279556) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3522851) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (lf 50032947060803) (lf 9445746397716005191888)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 170427658059798) (lf 16644833400) (lf 170427658059798) (lf 170427658059798)) (lf 1008921229322158224) (lf 7047258153)) (node (node (lf 3422871587) (lf 3441023) (lf 3422871587) (lf 3422871587)) (lf 516155) (lf 119311441764553) (lf 140203773452495))))) (node (node (node (node (node (lf 286739) (lf 1144045712696787118) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1105925) (lf 11208532131) (lf 11208532131)) (lf 516127) (lf 123709622509721)) (node (node (lf 9961593105864873607174) (lf 141304291885304) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 16643981319) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 123709890928845)) (node (node (lf 7822230220957885309060) (lf 3162407) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (lf 12175328519692063703115) (lf 9445746396616225063072)) (node (node (lf 1946378261) (lf 3408215) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280857) (lf 16643981412) (lf 136901614280857) (lf 136901614280857)) (lf 5704933443) (lf 8121032745))) (node (node (node (lf 172037) (lf 15168323762) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 13422862408) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 9150562459341049888920)) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393167559) (lf 52232909938719)) (node (node (lf 963857191877664902) (lf 3391797) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97318524526761) (lf 12483067962) (lf 97318524526761) (lf 97318524526761)) (lf 6241755211) (lf 1053968771877191842)) (node (node (lf 12684861589) (lf 3391845) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 8043744303020015894674) (lf 13355938164155175485482))) (node (node (node (lf 1122313) (lf 1153058409375531192) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 16644087928) (lf 56627600613411) (lf 56627600613411)) (lf 5033746499) (lf 122610379350171)) (node (node (lf 12013707411) (lf 3293455) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 16912449553) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 140202833862815)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 117661971955796) (lf 12148170899) (lf 12148170899)) (lf 5436465223) (lf 13208337187768711561254)) (node (node (lf 10805829787) (lf 3441009) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 8117540287063797563540) (lf 1024101))) (node (node (node (lf 1286289) (lf 1720444884026638398) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 13422362631) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55530236715075) (lf 51133398294557)) (node (node (lf 46732801187861) (lf 3522841) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 138548666662936) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 123710025212065)) (node (node (lf 10404224882845128286226) (lf 3490121) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447573) (lf 139652339056726) (lf 103916265447573) (lf 103916265447573)) (lf 16040714439) (lf 66527500755045)) (node (node (lf 123705863938201) (lf 3539321) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 122610110881991) (lf 8523735119)))) (node (node (node (node (lf 1204357) (lf 909361) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1187845) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 123709622493385)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 128105521160329) (lf 17046683655) (lf 128105521160329) (lf 128105521160329)) (lf 56630151028807) (lf 139103322218653)) (node (node (lf 2080579607) (lf 3408169) (lf 2080579607) (lf 2080579607)) (node (lf 16040452267) (lf 15033860148) (lf 16040452267) (lf 16040452267)) (lf 129206375243971) (lf 6778806339)) (node (node (lf 4093911069) (lf 3539287) (lf 4093911069) (lf 4093911069)) (node (lf 136351858458776) (lf 136354877866086) (lf 136351858458776) (lf 136351858458776)) (lf 5839151123) (lf 136904835915945))) (node (node (node (lf 1220741) (lf 3080313) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 14362386518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228358177) (lf 52233044189259)) (node (node (lf 1204243) (lf 3211529) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 14630469649) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 69825364418591)) (node (node (lf 18143619768329) (lf 3522869) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (lf 663629) (lf 6778806309)) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 51132995510293) (lf 129207851638955))) (node (node (node (lf 79791760605864921497911300) (lf 141304224522429) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436131) (lf 17046741118) (lf 3154436131) (lf 3154436131)) (lf 97322144410151951708749891) (lf 122610245066955)) (node (node (lf 14161207443) (lf 3178773) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 92369177608216) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 140202699612367)) (node (node (lf 6789122479188201341064) (lf 3473729) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 128108608643239)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 990910679573102740) (lf 1024045))) (node (node (node (lf 1417349) (lf 141304358887615) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 14362001415) (lf 57727649128487) (lf 57727649128487)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 109962437656616) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769540) (lf 141302345490641)) (node (node (lf 102814874558611) (lf 3244363) (lf 102814874558611) (lf 102814874558611)) (node (lf 828761849185206420) (lf 128657491050586) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465225) (lf 7047274569)) (node (node (lf 1008894837687255184) (lf 3391869) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139100905971869) (lf 999917878962176198) (lf 69826438291503)))) (node (node (node (node (lf 1335431) (lf 1657385142991847472) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 10201636888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 119311307448473)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 11274616849) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 8265136760400524181660)) (node (node (lf 5838725143) (lf 3522857) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959783715651750) (lf 136351522422836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 6241624093) (lf 3490139) (lf 6241624093) (lf 6241624093)) (node (lf 94902964506261946789871642) (lf 138554169589866) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14698586323) (lf 136355080093864))) (node (node (node (lf 73735) (lf 141303956185273) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 1835141) (lf 99517413531813) (lf 99517413531813)) (lf 175926021685280) (lf 12765570287955625001034)) (node (node (lf 5570207763) (lf 3244301) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 819217) (lf 129205167038635) (lf 129205167038635)) (lf 8486430125394151096454) (lf 123710025195735)) (node (node (lf 1261025489527685128) (lf 3473719) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3557187603) (lf 119860189937736) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 6778560549)) (node (node (lf 6375612447) (lf 3457383) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 12544200348022960848916) (lf 129207784521898))) (node (node (node (lf 7379454313395251101828) (lf 140754468700348) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 10200743943) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15235326147) (lf 999920078253867210)) (node (node (lf 1220629) (lf 3162391) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 116558433779736) (lf 401453) (lf 401453)) (lf 128107132035271) (lf 9371954918371161194702)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674136125460) (lf 139652204838996) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14027448523) (lf 127008828350631)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 47834326425623) (lf 1957999))) (node (node (node (lf 1679533) (lf 140754603065534) (lf 1679533) (lf 1679533)) (node (lf 10920940892388331929608) (lf 1835015) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 117111478853827) (lf 123709890977997)) (node (node (lf 117110136283283) (lf 3211553) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 15033761832) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769480) (lf 141302345474209)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228177943) (lf 1835108) (lf 4228177943) (lf 4228177943)) (lf 123709085556937) (lf 57731273269289)) (node (node (lf 3422855203) (lf 3359103) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 999917878962077846) (lf 131407411994799)))) (node (node (node (node (lf 1597603) (lf 203416228479026) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 12080685108) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866527) (lf 136904298930329)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (node (lf 32438747504683) (lf 12482723857) (lf 32438747504683) (lf 32438747504683)) (lf 98531217821735768159698950) (lf 9298167940976408625308)) (node (node (lf 118208171548823) (lf 3260715) (lf 118208171548823) (lf 118208171548823)) (node (lf 401455) (lf 116560715481146) (lf 401455) (lf 401455)) (lf 1053962173398221003) (lf 15504007363)) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (node (lf 11584825526706189451290) (lf 139654889193596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14430134467) (lf 7181459531))) (node (node (node (lf 1122439) (lf 140754200363192) (lf 1122439) (lf 1122439)) (node (lf 810742502000967812) (lf 15436128358) (lf 810742502000967812) (lf 810742502000967812)) (lf 1597507) (lf 12765561280206010400794)) (node (node (lf 5570256915) (lf 3162383) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 15704342545) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 123710025162959)) (node (node (lf 101715631349911) (lf 3391803) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840803) (lf 128656283091016) (lf 3959840803) (lf 3959840803)) (lf 14832771277) (lf 56631493189671)) (node (node (lf 4228112407) (lf 3309933) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 121510599237781) (lf 876621))) (node (node (node (lf 237573) (lf 69826438225983) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 12080021511) (lf 127005338427555) (lf 127005338427555)) (lf 15235375299) (lf 999919527894007962)) (node (node (lf 46732801122323) (lf 3408153) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 10201366552) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 9371954918370892693662)) (node (node (lf 32437539397651) (lf 3375433) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447603) (lf 126458199326806) (lf 103916265447603) (lf 103916265447603)) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 2214846489) (lf 3424633) (lf 2214846489) (lf 2214846489)) (lf 68723570810909) (lf 1540278906820018198) (lf 7449960495))) (node (node (node (lf 647185) (lf 141304359002361) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 15435874311) (lf 101716168335497) (lf 101716168335497)) (lf 918844288368394372) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 136350717116456) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 8302034753247350751392)) (node (node (lf 981871590655615122) (lf 3473749) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 170428463366166) (lf 16913268860) (lf 170428463366166) (lf 170428463366166)) (lf 1008921229187940496) (lf 66527500738633)) (node (node (lf 6644097059) (lf 3473791) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 136903762043093) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p2460609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2284493835d143a056c02f8a0d0002281420483fd080a2934510816706863254475854517753316646892484e320342664003945a33145228003021209c266dc5ff1081308e61189f699b3181444186c10e0a17cc2fb859f0ab220f426b84b698ab00ac0138c5499a71f844314c998c0a220c36087050bee1c042ac84ab0a7e15e2138cc99143233645268cd306f220740158029004e00941928271121a243c45588a113ee25ec2da8a2918621a844324cd38052009449888ab121a334a66cc02b004e3364486890f11562284498897b06f220742da8a29199a28d266cc029004a334e19282709933336450e8c99147a1e3c6694cd98052009c198835906f2335e5e6892499a73274655c6051469326651a873b03ba281c01580290c0a334c5268cab1036326451c87390fc2269c3a28cd5914226ca655c029004e0de449888ab124a0d6450e8c9d19321e4c5128a390e1632aa669c60511061b0438285f30bee15642cf883d0f2612da662ca2d000604246624cd18b2a28d443285fb199f1a842f94ccd8b2a17ec665c6c10be53146628827499931b342fc4cc5998a207451a8caf105d331e1f38852995f00ac01389db13ba22ac45089f712f616d451485950bf617cc35086c1195d33161bc8cc398ee24c2660c6d30daa026a65fc7d70eb532ee2ca85fb0be5000e0898002988f165c33a8658925f22a44974003988e28b40018a1902120ddc65d8a450486326451e8c43144a1dec51c4c998ec6326265accb512f532ee3b68cba997b22ac4fb8862997728f451a8cbb104228e43bf8a250956180c2fa4cbb947a1d8c121875d09561e145124cb986b232de4938cb5914227744174caf90ca293264fc83113ba27c44938358988f28b40018a19048604241ba8377188e291464f87930f1e289451c8a3d0e1632bc51a4cb38b6a32c64538980995f18146554cad910a2102655c02b0052009439c89a5134e22ac45089cd12c2207c26485811953121c2fa4ca78b6a26ae4d589cb12fd32964c08ca3934624b2650c9f112f5327e51a8605193228f46218a251472327450e802b0052009c0128359124e24ac45088a512c226ac2648739090e1c243ae4c9d870a210a64dcbff1255326651a8605108620f41c28885110628745248a4d07b2325e3f08c2f10c5311e6238a2c992b283c50386c118360efc0ed887d061e026a643c88110a5311e1218c47147a321c51c4c93906632464318c8f93b632364fc89f6990f1c2c6434c4f8f8e28e2623c02b004e00946238a39144a321c418881913ba278c45088a512f625942da84c91452121c2ca8c4f0be9322e4198743191330f44ed4c87805600a4642c739183330644184c8393be27844e34c818d9617e263fc48f0e8531f638587388007044c0014c7b90c631e64fb8c77915631164ed882e921327644844003800628b41218c45148a04241268a3d18861e2451240038226000a63ac399127b22ac49e4c73866631c6014802706b131be2558c5298db09e4628cc51122531ae63289148007090c0dc8109049a0924192800298d30d6450e4c67899231964538966988f00ac0148027188e12ac4ee8c53114228a44bd89a70b6a206439c8a3898c71a244284c61892e176c2aa874298bf26244f089fc988b1e0451c449f89561d72001ca2d147a28340158029004a000c50282791226245445288a713c6259c6238a25188a1324043849f1186256e4ec895a988f310c6234c5d8e26207a62dc491099131662c586a3092e176a62bc4870e8531562c285b498a716542fe85f498a322944f18830989f17ec51a4c4d9156312e4ed8830989320c460bcc17124d311601580251889311e4198a44988b13242a384cc988712ac3c686090eba20842fa4c4191de247e4e1891e987f0ccc1e78354987b27e44d84c3b8a8201e261cc4710e7130de0d5869b0a761eda61ac8830c3e2102619c53b10a130c62ca85ff0be530be19889f713fa22ac4518925129224d41ab8437025a0dea613c567184d30b63ff8567013530ae15f87b89853096c3c7875c984f0c5404d4c258e8a09cc4d88c2393f22432610c3a710a9307e41283ab0cb1307615783ba9837107c20e809a9833269c60bc9f113b9305608b8115177d304e56e80e5161d30461bc8745181f24dc606c9cb136d302e3dd8b769813035c2d94c07819a209a602c41f0daa21f25f9c8b317e5300e1dc81d90cb130060bd865897ff22944d54bfd82260dea5fdc4710b612fe6126837897ef17742d98bf597d226125f9c7cb00c92fc6450892706ad2fbe38e882697db22844bd85b297d7037c2d94be9915625e25f3c8ab130a176a5e9c00d04522f4a5f2c68300f12f8e43f887897c3230445ac065112a22d25efc7d90e892f763dd8b7a97b7224406f8bd9911e00325ebc7230a321eda5eac00d17a7019444789e911652f461bc8bcf93b62f364fc893097970fa442c4bc98a2e1b3c32b4bc78826218a5e2c4ab0bdd2f0e2388b38894312845e0c51308c12efe1298255177b0034043889313d623025ddc895177323040434bb7914627ca5dac9cd13f2276a5d9c45708a61ec25d8c59f0b4200825d7c25b0eb92eb63bc882c975720942cc859b01fa0084119836e975303f42e54ba78eda20aa5d2c76d169d2e8e5d18b870eca2e3a5d1c7790eda2e0a5d0c02f018a066c0be808900f1) (q (ReplayFast.packedGroup 6 0x287468a8a2d12ce00a4013838914320cc41ac8927125a2284453890f1302343441e86191a6d34560008a150c1a21040008a150c1a228c50e8029004e0e2450c833106b2249c450890f1a1a20f2678ca451146287451a888511062924526840919e1344620488649a0b317c2ed498993c22622669c9f91309259e68288409147000450a83871a3e228c6888763005200942048cd314320c9413c890d12ce22ac51289f70f1a345268fca4d186a28d2688c001142a0e1c4218d058c3e28d2451ca2d000228541c3860d108234145168001142a0e1c30688a31085244668f8a3c914710243b18001142a18340848a0f140e00a4012802319a628641928279121a244445588a313ee2534688843b00ae07740ab4cd38ec61e3c51c8a3d18fa351466940018226000268fcc7d147133461f6885299731c4c3b68caf89221d0a506c67910ad28160148027066232e2472c5810bf1131e2a48d22800304240008a45021e2834516802b004e009441789dd13c6279445088a5114e25ec4b288e50272077451a8a05149a1b046668d1f1452180c2da85b9144a160433085f90e06121c2b684c6940b20bc51a89dd114225ec4ed88ab13ee24c45168409195e334440e8a2918aa2812506c00102122914516802b004e009441789dd13c62284452897b12ca28d46a685fb0c061bac5148a250b6a16042fc84870f0a1322502ca0d140a1024431886506f2155435882fd1193268444fc087113e23226a6ca45105e28d44ee88a112f6276c45589f7145a347c52684091a99347e6668d1f1451353651a8d1f19a228a2000c113000135061e7839a9a3b26c44fc895e92cf00ac012890d122a22ac45389f712ce21942ec84c89a27208c3d94cd982f6197a655c59d1a3900065168cab0001319e40e85b480033534516810919b204240008a2d1a9a10246338cd9949a28d45078a070d8217dc41e887910ea309c3a881cb19b1319e6338a291a26289451a883d0ec6347c0158027004a25e44bd88ab1142264446f89610272132426681dd090e15b42fb85f50e0e1a8435b85810cc23502633c595186217d43508a35199a2934204848718cd354e22884b698cf20f43b1802b004a319c689c83d0f1a1e4c51e8a19049a344a6a8c7ed10c134166828a4c9a9f13ec31f4d1f8056009c68f4d4d946a22146278a489a970f9c42c4d4982f60efa48bc8a9122d351e4f089109a8b32344d24d43976e21326a0c63b146134fe6538c388003044c0004c7d805600a463e4bb7976e24a269ec7e11a771c2c3a14d398e161d1a40ac815099934de6798a289a6b1c2c3f08d338eca1d12698c9a7121d34be3698d2d8ffa21d2695c4ab0eb134a6188809a97d32fa44fb4d27929610da692cd211295348e2a588609a4327c449348e991d2218268fc5b518aa16045188d1d8d6e17ca4d3c9f1134d346e5e6890c9a33268c4724c6790ca28946338a009a2f2e9c3f08c90800300045164d13908220f43b1878d1a2634566698a3c9a2700a401289f713fa22ac451890d126a09d41bc8a1906620e1450e4d1199a6219451e86a11a1312ac2fb4d0788f61712660c931183727e44a448eb9146277a474cc8f174d238e4f488e89183277c4f0894c912b203c21d40038f263272000c003021200ac01380250272237446f88e511562284453893113ee25ec4f28cc107f600044178a45112a293443283790d422074689489587f60de45078a070056009c40e83390b6a28845148c1b0da630c2000c3fb11c2228c4a688dd115627dc0dc837511c629241fd8a0f140e017c5068001140a10dc21d83c905e228840b388eb112a2304043854518362934681c8650aaa218a471c8e5114e279447088a3129a237445589f71a0e238a680c3c110a9238e47288a713ca20bc4714cc191ca229c4f288e11146253446f88a112f6237445589f71262056c084802b004e340c6808a491a12345447088a3129a237c4508927141e281c01480271a220d7450e843707fa28841a1887710f20efc1878cc09a13042401580271a123456526840910ca0de441786a1103a2914689c5b5186228a2684c82f148a34164418a349a03056c6808d09149a10241bc832f06620ce450e8cf5144134066808a4d0812341421d4d0386ea0ddc6818a4911c2228c4a6815b086e34461e083d9079228745108d0f86860ee2681c8e5114e279447088a3129a237445589f71a0e34245268d0311c7291465588e298d3021c0b488c1122727ac47548e391c6229448988df1142249c0148027108220f46868a19070a31a2686c76300520094685c32504f1340e21d8d0310c5342643c86c11469341e21d8d051a022932682c863146a22145228d03902220ca680c87f105e2912001c113000533fe28c865c99fb20bc647886499f7176c2a9886099f31f9c4304cf7915627dc4324cf587ce0ee2678c029004e0f641ae892519e2249a679c02b004e33ba678c8ab114227dc4a58863101e10d2677c5830b6933b61e4884c99d722944894ce98d12339e440885099cb207c49289f91399326636485170cbd2eee23c85c48007000c64c8bba99c7249445589f710c1326651681dd0212283c5038a350812293464c8cd89777000c5dd8a2c99bf337c4174bbb948a04240dc8bba99c320c466fc84d19bb277464ac9f113dd2eee0ee8029004e10bc51a882f13ba) (ReplayFast.packedGroup 6 0x4246544e2186620d5270ac0d71c29387e49383549c3b0fec70dc7d710ed386607b83709c2f0e3407e83909c2b118c2e548a197ee209a280c06b00ce228428086c10d961a5a709c7ab077d38463068d1e9c1f102443445018a022ad2706c3b91541380e255878d0c1213da6fec60910852fa6072835895331c2c433c24d0e8914065668dfd11422aa435086610dc21b9435b8ab10b0a380c5628841107a140455e8867153a2ae47068a9907121e4c54a8aa501ca11c42dc8be91a21383655e8ab90e161d8c3f0833119ab093440f874519aa273a705c4091a2236661bc8c1b93fa24d64f0893490cf0e1454c8ab9049a10243b1870b0fc2219c3a28bb193fa2b064f089b48a03023452a8a1315721eec560871d18360cbc413850117621edc15f8d989837161441e878f18362a62704c22706aa326c61c4c1b90a60f042048325086a306c3d149f7996a16ca3d1c991139a27dc31b881f10c213ec38487a30fae1ec45604e078fc21f6c55e8ac11c0b1c743d84e03959a38063508dfa9bff33d45504dfd914201ac033869f0d6e1a726fdc82f1157276c45589f71a2137d61e1839a9bdf26344d189389143228455a4bf7803600743934bf5930e27c44e748a58b06124423885db17ea16c2450caa9155a160c35086610152029c3708bf7114a2b1441789db13ba22ac450898512f6374406b8151136f376454a48a5811a02240358067114a1b9436f887f0d3d22964528840914f0f0442648a597ee2ab455486a10cc202a40538ab50dca229454e89b7152a05441c480d715320cc45548aad1572089c1ac892d114e26046e849b7914a37bc54e48a58b060e1c1c28a951532044c2ee8985131622ac4528979136e20f46fa8aa517f62ae26fcc24d1bef0c9413b4df58ec602b4053878d15722af4385824d0b621d1c231848709e137c64c088a7125a249c1ab4def8b06379a5fbcaa90d421984046808914aa01ac0338bf70dbe1a7c6fa8ac510fe37bc6f881269beb2ab40848df38b0637ca5fbc10915522ab42c186a117ee2b146f9c5dd18ef31dc4c24bf79552198435086e51bde2a740848aad0b0637c454a80e517ed37c654e810915522ab42c180a9014e022452a81290662006c06180cb019a05641c48a991be224e4453898d0bb937c6045806906fa0dec12683fb08120ff455e8acd154221dc1df87f3058537be05480a7011229546f78df1158a049c1c381589be304245568583015a02a4053808914aa17744c288ab12f2276c2d88463024e05641c1883115321d8c3c584f9154937be0848aad01ae160c5fb4ded99a6276a6f5c5831bb137a6198835697572eac4c64de781ca37446f2c979022622ac4c285dc9bbf377c1ab4de38b0616c26f0ccd706f5377e66989249bbb1f6c4304ddb8b4a05f26ecc1130bb9375e3eb887498331dfc60c8c389bab0f0442c4dd3870a20fa6e8c5830b652ed640f8bb51061373e28e865e9b9b32dc1ae4dcb8e4e209a4a8ca03086e22a645489509b931fac3a14dc7915627346d44dc586720dea6e1c767105537063b1882a9b7f1e044154dbd86f209ac21a4dbb822636e61fe837a9b6f1cdc2d84db58cc221626d9c24d0e8d36c62c3858917a936be4188dad979e0dea6d5c93113f223726d4c339103d369e43f88509b4b19fc4284da388120dfa260c5df098204d26d0c1e101c204ca449c9eb11252f865f080869b3f121c2ef4d9d8226177a3d3c33106f5140e3d385290a05366e3f58d36936331344d84d9986722a826cbc0e106ad33be0728cee9b2b0f0c21b4d9386660f0c1aa4d918f762b026c7c7910eb122ce459806499bf0f6466f4d8d8b06362e07285b297b30cdc448c89117b1362624885da9b0f20ac07289e5196216ca6c2c3d91099360e07283569933167464c4501904e11746bb864910a113fe15082a50c7618dc0b081650a0213fc5ea496b93d225aa1fac4530a72120a1f9c3f500e60fca6c0c5970cb135fe4f68d7d915627dc5e34d7b819a048a6bcc25f0eb535de619851a88fb150423e4d7596ee18145ae4d739ae62ce43028b349ae7182430d8b5a9ae315042414d6f9ade2bbc3be8b3a9adf1e243bd8af89adb02a40568aad156a18143824d6b96ba1d945af4d69944e1e0c51d4d67809204e25f2c68517c9359625487589ac71a846884d6193ba20b26afc9fd1abb23ac4154965939625920a9c8a302a6281450e4d5b84861d826accc6d19e5355e37881569a9b121c3b0415382a6228c0008a151a9a20bc4ee88a112f633cc514861314693556121837898b700ac012877318b535360008a15145a181c51a4d4599422772636c981175720b445389e482a735144518001142a04245078a07004620bc4ed89dd115622844fb897b13de35346798a2901fa05540a98c6d00ae2eac2e585c90cc215040d28079046e0dcc1e083ed109a2922636cd450002285408488a3105e2774450897b13b622ac4fb8d4d19e628a407e815500a231b26a6c1090056009c5168d4d145216d462a8581146217cc36586a11a2229326a6c001142a042407e859502a617242f986e7146935164518001142a0e0c636cc6d143134de20488629a471c24121875a98db00a40128787064a31b268fc387108134561c3883e9a1b1c743ac4cf1991a27b24b3c7630f1a2442451ca4519e2228a493c3c110a5228e0008a151146))) (q (q (ReplayFast.packedGroup 6 0x11fa242c033090908fe018823e847700c411d423d806208f211cc03104713aee29c8eba87eb00cc1fa4f5f8c0a21027aec37f06f6090c40e8d9f0ebd223e38587150e2e0034116888f13d223fa7adc2df06513d660d5869f1eaf01dc1fc4f558a2e195a7a9c5170f6d3d46259876098bb1fd47a749cf93e2273c62e4f4f8a2e1ec27a6c77f1ab93d2e28b871d0fea1ec27a4c5170ad53d1e2ce85ee9e8b11443ae4f438832218a7a0c05102b124a64f08928937b27c44de4f3f83a60ee279ec2b7076d22fe45f80869de712447794f3b8d8221e279cc3df10993cde17f82fd06f13cd60ca8356917701944cf88ba9e671a94798c58b0bb53cbe22c87b09d1b3a341be4f2d8e162d32795cb510f7a2d52449c89300193ca668983b69e4f0bcc17883789e4b0af41db4f2381ae0d5a790c81d1bb13c7e3c9883e908b1e4c31088449e3b082411f4f1b841e08341db4f1980a218840ab4f1798be376278ac7e1169d3c4e17083b69e231f5c43e4f0f8eba090c1be4f0d84a61c5c3a24f0b8aee1bfa784c2b707753c1e15f83b69e0b0d0c1db445d86961172781c4a30bdd3c06365887c9dff1eec5a84ef39de61d0a77ec7bd16a137f63c98dfc9df71e4c4214ef99dd62d5277bc51508c13bd62c58b489de720642ef4ef193fa2182777c71d0f653bb618587b29143034c4504eeb8f8e2d32774c33908260e6a773c113130a3672212c1d503b230c2211c425012a108a772c773092220ac6f685e09dc7106c35788649dc3206c74788629d231d244dace9113693b7e57b8b81164a0c9420184349dbb305c1aa4edb8d261a4403c4ed98d1a1a3c03c4285850e0a1427c4ed78a8e176a76ac07500ee0fc2644c767105a32243a34ed387922caa768c3391d9f0ff41bc4ecd865e209a765c9cf103d30461268c109d5f093475787429a53010c6944ec9883a21da763c02f0066172a762c58517f53b0e17383f09d8316542ff85c89d7f2a2404d4ebd83aa17e26d4c70b0e1a2e325facda917ea3762698cd3104e922fe4f488be9d77114c28e4eb9903e2fd42ed4eb7805e00cc2e64eb5911a21d24e0c9e913813ace1998354935716c44d587389d633a042ed4eaf981e0de2756c87f10e93aae12687489d530c9440b4ea7857e1eda4bec9e112f93a9628c87b09d47220c750c7f310e926a64f089a891c327844704e8f9d1e27fa74fc43719820dea74ec7af0cbd3a5e1988e971b09258e4f089629c8f17f47234e9b8fae34da721c3fb1c853a6638987eb10cd3a5e4f98e95926a0dea49dc95312753a4e2048c7a9d2327844fe88629d1f30343a14e8d821217e2745c01d0196373a3d1cba70fc21e8a744c7af077d3a1e068817c9ccb007425881230bf138a62ce88269c0f0cc40728c9387b20d5a55ec7d70f65277e23885b8926320ac3d1c9df13c21a764fe8d368a031f8469b445d81960ee21cac3fb0875019e28080ad0152019c0358661156224c455c8e290d2e1a743828e651cd6213c5668ac50ef20e5455684091926023403587e11c0e2af428d845d0f453a163f08e2a9d07176c3a18e81981a262a73fcd5f10c939f622d8e7b869a209a73cc9fd1a2139de3b28d3d17622192703c7d71c0d39d65d888609ce7096c3ad4ac98f8e2b224f7c9f113de3612738c4090f4d39be3eb88629cdb090c1bf4cdd99ba33b2706c8ab10650e5641786a50b1627744ef89db13e227844fc899313fa0e523d1c4b10bdd0e563d1863b10ca0cbc0ad83fb072a38324e5c9ff102e27264e589c89cd722143824e698686209a733c7851cc1399644087049adb27844ef882e994716542f74931956214043308ab50de624c45568d6d0bf6180c5628aa9154a16147318ab89303260465183569cc71dfc2388e6198da16c272fc4910eca34ea72ec7e10922396668288609bff044c6ec8409130b37bc1bd493192622b140358067156a184434e861f152a2aa4558858b011602243308985159a1a946f38a9d0852044c6ec8409130e26344f889a3132624e431d837b02b60cbc19c8dfe930b2ad4379806b00ce24c456286110d3a140443c83fb0c3e2a545548661130a2a8472c8cc71539396e00d801f0b4d396608980e50662374472bc37b136f2f344bc49858a0221e40458089072610824bdc33306ad24c655a86f30a02019c0358661130a38a4554869d15621a94566858b105e27744ed89f113f225ec49885b110f20fec4db837b06620ce454e8cc7154126de08989b7152939561bb87489ca7206c1bc4e5186f630541bc48c39186021a714cab50d1238a2727c4910bbd39362488d9c99bb33744154985956a2ac42c58661105e27744f8897b1c9a1a2455485b1130a26de30e8aa508e22ae24c2c9db13f226144db4e4d9562162c4ed89f9130a2ad4033806b0d3a184c4db4e4b98360dea626cc4d126139264c287731899391e2ca8bc49c8b00740bd8dce9c8704241bd4e41904a146432f83b517ad38fe41187b09c7b162c6ec4e3b8b02209a71cc3a90f6d389e1e7884c8a0314047144e258b2e209a280ce250a020234044867f0d121b62712ce251c4e38a67148ac89c6f1f844304e3587b238ba719c8090f6138c607e81589c5f33c44264e2d8f0a20b2474c7e111d138ae6af88609c531f1c55c4e278a020234044867f0d121b72712c6c11569388e3ec87130e8530ae3928c2a9953) (ReplayFast.packedGroup 6 0xd627f5c7db178d3fa64168fe79afa276a7f2c7eb178d3f8e38c8fe18b2225527efc3c306ad3f7630085c49fb73f2c57f43cb8796088c1aa4fd9981a27fc5e34fd79db621427b6caf71eda2de276fc3c31dbd2f9e5f389da932b21444298c331fa513fe4a0899509fe0e627eac4131f293f4e0d586969fa3317c4304fcf9152280a7b6cf6d0826093460d8f949f9b09347ca4fcb864a10d27e4c41306f53f1e38987eb1f8b25544fd88609f87159c25a4dbd86663db44fe8a03125224d44548403078636f4759431d863a205a7e0c417082a2f827dfccb714a53ef638689549f7703ac44c88d49f7327f419c88cc9f6f05945ea4fb58f1a20f2622c33112a92ac6385870d16521fcc5954a0b9562006400a80171325255e4658c4488eb0c94505400d88ea00344ab4fb38e161c345a787f316a13ec619c89549f5f0ccc4aa4fad905e2dc27cdcf9b02cd3eae44b88ec91b323644614fa992aa27ea7d3cc3308c215044284fa58cc221427d1c333103e24bc5294fa188e616c27cfc9550e162d7a7cecb610fe62d7a7cdc91317713e662c585dc94a70f0c5294f9797022da43528b5a9f2b0ce41bc4f9385621ed27c8c6d30daa00627c7c55b0aca13da7c6cf7908b617d27c5c3fd079210d27c4cb2b07fa0e6a7c3c9a30f8627527c2c1d302fd3e0e5c5878116053e061878313042d3dfe12f87609efb0afc3d94f7b8ac21ec27bcc045008217d27bbc1d7024d3dd62ad857c9ee7159425e4f7183a605f27b7cb990f862e2a7b6c41310c93dae36b85690dba02540eb88090ea217d27b4c56910123d9e04a86de8db71c941a288268daf1b6c04b86d69ecb024c04786de9ec716647b0c723104d3d6e0eb81289e3b1c7c3ac4ecb8efa1e1c5c340a7868a209c105836a80af029c02b4e658f7a1f1c5c24d3d801e00441a64cc18f8e2e1a548c11315b52a362e581a90b892a261a3859b104d299600d834714c92a167138a818f8e2c4253ec75b0ec213643cd4a7980ea05f253ac031005e0dca538c04500861d822ebc70b049a25543a385d706f908e6104823894db1e1c4164a698c8a1ec2532c0f714c30dbc1b682e9047529762cb85190a22191423f85c494b3185452ac78d1085294e199822706a9292e1fe843494671464230423985c208e2505c33907fa09341bc8a07998210d24fcc59f1cc927c63b28d3c804328bc01049eb945627aa4f4ca4b13d1278651b89e093b3291c4ec49d7949e275a4eaca4313a9274e51389d293a3287c4e849cd942e27324e1ca3f1385268e51d89a2933f286c4cf49979446265a4c9ca331325026e509809a9323284c4c8498d9422263201fc02d007d00d65048034928f008c4a3430380623c72055c3030155015e016805680a700b40294055805a0152026c09f0099012e04f804a809f027c027404d806e0132025c0370095013e01b804e8137282c04d40198032026a00bc0170135005600a809a804329c401049eb94da00824f4ca8d0041278653c802093b32a2401049d7952200824eaca850041274e534802093a3298401049cd94b200824e1ca810041268e53e8020933f2974010499794ca00824c9ca750041264652a8020931b294c010409181220082047c08f0041011602280208087010c010403f807e008201ac0350041251e50380208127024c010404180820082032c94700c900364a3800c810f267c043489b933e226a45cc9c3117122764e1889c9133270c44c489793b2225a481c9d9120523664ec88d891a7276446948b193b222c24b6c9eb12d9246e4f5891a920327ac48048d193d6234248cc9e91231241e4f4890691af27a446b48cd93c223324aac9f11d95113e4f8844e92a727c44c9493f93e224fa465c9f91195250e4fc8990840b254c10241c592a60712060c9530181248e4a9894291cf254c47348bd934622f247ec9a3132d23ce4d1898c903f275c40f48f193aa207a466c9d1103d232e4e6881e918f274c40f444f92aa113a180c9230601081647e8204838b23cc0e248c591e20712060c8cd018122f646580c0810f231c04348b9918a021a032c8bd00c922de45b8064913b22e4032400d913a003244dc89b0019226644c800c912f225c0064e098f06382260ac03918292efe01d8bbe914303444504e8b8b4a3a2a732c0191cc939162d28e44911f00a44474c898e16322265cc7d9197121161c488449e330e2478c4cf5868633d2616c0451859046601c811883c702840f140eb804e03aa117c029045d08ae014822a845b00a411642578076095a24cc03d0931127601e849c893700f424d4475805611d22b9c0a50ae530a63908c28809b0094026404b804a012a027c025009d03a601380e89e3b0b8478e40ab81563d6a6a9c0451aa511f6019847c9ae300cc6b84d7b808235ea2bec0ad0af912f602284bc896b011425a44b9808a12e225dc045097512de02284b6890300cc2404057807e015a2bfc0ad0afd15ee056857a8af302b42bc4101805e0402081c02f020504160178104865702ac195432d81560cb20f4c0a903d107b605481ec80a700fc02941ef815207ba02ac03f00a9309e0228c268247010409141278082049a092c04102490996021826484c3010c1304129808204a2083c02f020d0ca60558328848300c412041eb815207aa131c04304c5099e0218266890700cc241447f8066)) (q (ReplayFast.packedGroup 6 0x2d1c56c83c3200634946c15113910a44748898d211296400a09dc8850d124484618914702761c028a3c8850d1244846188701018606840805113a02e0ccc88886a90d56451c88984030786294c80083571b0629ec55b894d1292037c49a8c8d11b2218a8a3c3330786294c1ab8b5d01ae44828a2ccbd1291405e19986af0d5a1a945398aaf08060f0c800894d12962524494893f191a3acc1ab83cb07361054431821b030e2ee43ed9016a2873b042e586872283134489fc45108fd44f62cb86750b9144ee3dd8b6091932324358513988b2157c25a5137994a16d284fc8611bba1f845c64fdb9fb62a5c52d8aff080631e4432841510c6340c3ed8af907860ccc5d689dd1a4224fc6c983990736088411481bd213d44d64b98572a2671b0c35f901aa2631eec57e4fdb86663f6a17cc2f9200144be2b68704a25b02940518816882b1054895c7e910c544a681c8227156d449e0d08706a24b11b42625123805e00cc51586890b9d4486344911f8b2a172288ec67910a122f62c2833301be059445e511b807a00e42ef5119915a0132802c6410c6e05940b0866317a92f6e5ed88b29fb736f48028a871586100c7ed511791722ee44ce86b10b0a22d423686630b614016536900513cd445628885789fb73f6c1e182f9929a252c4a48929127e32341e58eb307360be41cc511394a62d32888ca5316d5443e33c8858978b180c5e24fdb87863f6a886c7431032176a755c7e110c627f45608eaa848f1c5c1238744a2171714884c453220f14e423f51058cb242ac2e651038f8e2e2a880d0d9098943fe2c285b0a1c7122487150fd822a225a87dc7bb173143e62ca85fd0b8943de30085c8a1eb0bcc13b50f38b2e19fc2e4441188222ee2878d0ad03c541ce101907293330ccc33086311d820e6c06b8998a1df24a41ab5081917624841e78333210143b63e38b7685f3340c431821b037a0be4875cbb90fb6246a874c5390cb9439e3e38af8a1af028c5254bb7976e389a840cc3f2102435a872c5950b2e3e5a747c7ed091e3a3c6a850e38b1a176a860c7cd218143863e787c7147222d286fc7c715bd4376013802906b5436e14e87d70fd20aa449088bb157e3bbc55d50d999a6257a86bc39f04360aa286ac7c71675434e3e38b82a1a31f1c3f08b82a19f05540ab81a103d543362c58954a197183442150c98b06176a863c78d1a5529563108a54a18b090c7ca444b8896126a861c609178943066cb83cb116942fe7b8865ca17b3b048558d80a15f42bc32b50bb83660dea4dfc91905511f564df87d4a1731eec5ca50b78e4a209a85ac29d0731149e31d85270c8135361218d4ca167012426450b1a1561972857c1d30cb942b645c88faa157066c0628100a153066c2e650a7927e252a852cd21207d3cd60ad8f34979f1dd4126882d179e3e521e6c33307993cd66ea839a98d30ccc1ab839b0732037c0de8c68879b0f3479a50a39dde2d42850c5351169427e5dc891b92360aa284ec03900760e026cbc333079a365a84dc39921330a743d943d187a20b4c1cc431d8fd20c727e4c3391f91425e415878116212f463ba824d17a220b284ac46d0999424e54e80150032005c4e850918f9a22d2847cc9519d942362ca85caa11706940ac508999e22192843c1b9017205a2842c1bf036a04da841c70b0ed61ce2840c1bb20d931d619983cf1c4e14d463a8671031606541cd899986ae24a44a046718ce222744cc507f996e0d5a83ec017133d41ee00b89d89bc3228c6f08c70a0f320bc5434c75866631d283bc0b10b1e177283ac0d71d8141ce3d082a88003009c0128001026941c64968d19026941be10d8bd4a0db0ccc1e58357113a02cc4778168a0d30ccc1e7906b1a0627f44fd8929192a24fc80f83cb1c4e0e6c336906911c622ca835c333079e22e445f88ef20d6389c336866f116631d61e582d318ea2492835c33313e627b4494893d20d20e6a3d2c7a5055141a6199901f06ae037c0b44beb8b122faa833cd3520cb30344634cfb8d5a33ea831c5530bb541863e788b2a0bf1ab46828d50a0bb0aa41cf504f917e413c5dc505b8e1a2c5282cc7e11625415e3ed8b14a0ab0424725505381c604e2828c4710991413e459846911254136388870f1125412e3308856a0931fac5bd50478fb62dea822c5870b12224a821c2271711410610682c0a07f24cc4fd837b10ca333e0848ccea07b160c5b3503b8c1612ac2fa5039813e028c13c503782b6196281ac58901be27da234c58708d216c2819c8eb128123661bd8f3711b20462818c6091f6931060b48c41055140be3ed8b84a05b18847da502b8c1213e2814c5870e322332813cd2506ad409639282b50f65408e2c185dca043160c466501f86660f3480ec0e706ad406e00c80150085406602482769fcf3f9c41750179226246c154839f016605a280ac2270f0231247594c6985f231a2809c5611d754046805839a9dbf3b7c587500f8e2e2ef2806c6631f413b7e76f8b76a017248c5014edf95ee0e4c5298d2112963b7a804c7e116f10f2e19983caa00f0d6440c85ad0e7140164549003880640061e18fca9fff1f845e34cd799ae294a7fec5870b1222427fdc11906f53fe6350810918613fde2c988969feb17fc41e4ff3957629fc5f04ff1844e38527f7c1091b713fb61928a4a9c2b269c69087391c2a) (ReplayFast.packedGroup 6 0x3a8e5178a370d1228ac0078a4314761984017802d10763a8c35086e72352427450b4ea394861d8c3308a2f146e1a245158583110a003c00980110cf2264c51d84710b6225e464691ad147e1e3c4cf91af0e1a27547518a4f23631a9468851af9356089c429835f143d46b62c184710b6225e461e870b092222943a186a50fae21d45274a43945e28dc3448a2b001e004c00886791326198444288410c3e186c37089cd144e28ec8d486a5149e467452151ab878645da8d4c58308e237942d851a782b205540e481eaa34b1eec51d51a38fe621da8d0c75b0ec2467e3c684b4a33b21fc43c83a310a5466e1aa8ca50b6146665f582290442039c8cbc47308d62f528cac7c71475464e3fa8e3ea323158432e518f83a210828c6ca1f0686265a8c5c87f00da01c436586c123121a5c4285189904a17fc7634a4390fe288c19780130022003c1fe8a430d423ef401086c1146d3ef60098011001e044c1bd893911e63764811858b13d636944c94a4394460ff443f8841065e3ab451b86050c22186c5178a2b144e160c089837b126624e44798d9d092228fc3f98a3b1f7a290a376c1ef03d21bb40e58878a23f17ec88f50fd849a1c5487e837ca30f0e1c8c2c0fd06d9460e2ef8e810e8d10c6126811309221ddc0248d9d1316263c67588e7127609dc09b843106fd460624a8497177945fe1f683ef00f130ee429885107da0fbc61d517d92f2260c5e688e706f610bc0994fd787d23f5a8bdc5df12aa261a8bcc92722ef160c0729175930216d28b9c451097945c64aa8932a2df0dec5f8cbf1126545b61fe8b3099270cc4649516b87720b8c1df5169879211d28b3c1c70dfd0a9e17b81fb054d45961928787102d458e1ee81e10879458640d8354a2bf165c89e86752156196452e865ca2bb07340f4515b956a005c00a89e0a2b31c4419a88cc97a708845e951578e220cd44aa5155879e19948a9c357194a16ca8a8c6d30ffa21f28a7c1cf0245453638f872113a9452e2a8914983862ee28a3c37b05f60df2875c58d0912177a86ec0d9066e0d5a5efc71317bd436e23d90f8a183005c00c8040a13b3d6c0a850818d523542838c02f0066173a836c5f50aca354a835c0a5013e133455150698d52218280bc6a516b940462c2863a9d2b030c0804e599c8e2d926f0c6890cea2dca09dc13b000a439a6dec6b10731305e072907e9333305c1ab46b183ea0b3c15443cd8fce123472c43cb8ef22be20fcc1f90459001609d83cd1b7a104c0024081831619c2002cc75133237841e7833301020f2c4cc8de1000a249435840059c4e19bc3e7866d117624841e787bd0cca0ccc49e8c8d20d60e6420a800505511ac64cc8e270cde1f3c6f0866d113a26741e7866501020ccc1ab85ab1d2a41b480886b1073600f401c89411312177a040c0830102021435490689333378463a89989bc320a41998de098eb1f1c55b4999879e0ccc80b8999079727cc4f68929126a24f46468c3f07960e641cd841510c6086c0de87db0552248484e808693330f3c7138c750d4a4304535899914dd405e3548d0319e231d27edc027004a228c638907114290f3609d8edf202e42047ed83cd08062b0c5438a45079e0ccc35290c116c627cc30385fb12522b946c18b529fb70f342018ac3150e29141e7833321b627cc4f68929127a3234835839b082a340c5a981bd1fb62ee286dc3cd08062b0c5438a45079e0ccc7138c750cde19b483589251b06404457286af0c0e2d8a840c413079a2b0c5438a45079e0ccc84086a90d5643044f989ed125224f46468c3f07960e6420a8863043643aa860c6ab0d520f3c1998e270f9e18c4334866b073622d44918bb914061052840c3cd15862a1c52283cf06662dc484089f313da24a4835835716a6035c89e5081879a2b0c5438a45079e0ccc7138c750f9a19bc835892520223a560de81c107363a544a05011879e0ccc834906d20221052835c3cf066624f4646839b082a340c0de906aa0bb1ef45ca43cd879e0ccc3c38a6d13ba278c4ed8c951a4224fc4e48c8d1c4e1f3c86e8355082a0f343e687bd043641741cc88630fc2436a82ec3cd06660f3c86e885f225a22cc84089190c6241727edcac3148a184c7ed50178276104c43289fd11d629b46604ffb8cc2389a7edd0c115c93f06334866b1f812f9e2c18be685f3248c4fa413b9dbe3f6c17c8b01110a3fec09d860515e61a9488e8af4923716d446dccb111e104ee350888514b62a5c199911d08060f0c57a86a90d561a94579813b15e2161446d89251a4224f464688cb12960e6420a8863040610d45dc87db0646246a46dc3c30806296c54b833306ae407c07280df202e24d446c837b10c6046450188db115222e4889c31f0869405e201894d13fa10dc20a90f09ff70ccc20183c310ca27f44948ffb0c3e18445678d8315e13fee1e18403066621944fd893f0736280c45489fd126a24a41ab8437202e035c0c380b303622bcc8908af101ca078c47a88d71ff5405e1e18403066621944fd893f07360e6450188a913fa24a452d83571d6610dc21a80d7030e02cc0fa82cf03ba06c418f901715e2160c07288cd03c6223c47a890704ae382a80bc8850d12173c38387010ab614f441e84df0af10be67ed83331dbe36f480b8a8b158e100c1e182f8a02f0ccc44291130c3e1844302911d202e)))) (q (q (q (ReplayFast.packedGroup 6 0x3944c08d8ca3f70f646f88a2f02260cc4019802f0b9e28ac0728a4306ae1a84492892d179a34641bd81330812077452788830e0137c66f88a3a9d47102481f48578026004400783c107b227a444288569be318147638a2b1be219840098011001e3a8c8fcc88510a137c60078011002637c44f491f787b20cc407291f586ae24a44f98d849be318140958331069e22148e38841107a03941c587931476289c2388df10b7137962c28d8d0d4a37926d5c1351b560df284ec2270f0642728f9c2610ec147c611188b48837106c1bd81c110c947be0598166a3db106c087837aa3d720bc6f6cded0bbd47a633f91e78b2e17324a2c89d1289475688e8992a3a7003c009801113d6184c89151cf8d4a24e44798dd89d8f165476351cd8e163ae28e5c70d1475471e0098011001e27ac3089122a3830bdc45f51bf92760df24c2c9851bb145562c29154a36b2f341be515581ca45528c6c8cb13b546263ec871319a93b5e0098011001e198433c8993197b16142d946e38fce1ab4434435f865e004c008800f2312276c5e691d306f604248e789e7115227746508a37238e28ac8ea835f0dc610dc0f091e3142e46fc01046e380260044007918c898710ec0c7843486bf0cbc008800f0dc646244f189c913b62f342618ed7239e474c1bd8a37238247341bc824323962844504802d004600c445988bf236a0c641928a1b052232f4527888110f2214c1d1835f069932f68e78a3723ce46244ed91d31979479e8e587d70fce293c8eec88110e946d62618a3723a646244f388a913c627248e586e3102e10d43f383c1190e293a76bc31f1e6e205a261ca37238e28ac8e6918913b62f3419791d306f2279c45489dd1942472c5088a090046130c18f824f23ba10ec21a852f144e0f040c78859116628ec3308ffd17f5130e8e7832f00260044007918913b62f348e9837b146e47048e38a2b239a04244f388a913ca34644ee8ca1104a284450480231dae00842f991bf0c06273451385710ade2ee445a81e101c610dc09c8197098616e276bd1cf065e46244ed8bcd23a60dec51b91c1238e28ac8e689e71152334c4ee8ca1239628445048023236a478c8f288b3117e152476b51e58a5614b46f151e3a3c210dc0c8818d1ba147860cb81931ba146fe41291bea383042441280130022003c08b810f2381477e30585f2a31b0f1c1eb918ca3bb090c037802d00620bb412482550652286c51f87910529476e6ea8434a3b3375421b51d58f9228ea8e6d1d32312279c4548323239a10d28e9c409149e472c8e783fb23a621e28e8c0130022003c386870b13aa1fcc51f51cfa39e293c35088ab2311473e8e580130022003c411806f14761eec4ea91d123aa21448e787b10f6e1fec8ebc3a90581473e0098071239d47568e591d3910228da8e8d1cb1046004c038885310b221b43d891cf8ac2191428d51cd8026004400783c507aa46328e5c0130022003c8ca43cd8d5a0f328e4c6bb10f1471e0098011001e2094019802f0b9a1a248ca46e38026004400786e313b247163bc8a3aa387037c1ab5195a32a27a28e0c021142e46fe30385f2a37b08a41ea8354a3770b6c5f051b988323cdc43151b7857a1eca8dac825006600bc0098011001e162c2c1899313d619fc2e651b388120de2396cca112aa1cb42d851898026004400786e31d3f20bc4ec4e1f90a627a26b6c02f005a07940ea814e995b00bc016815902aa07740848e9e94eb10dc6b6894c8dc7387c50f918914ea0d0c371806f00da0fdc51b8605195946be2388bc713fa1f2c4d48ac1119a1ce4786918b9ffa23fc11551898dc644dc51b91af106e1d8c70f8a1f0686288c1fe80130022003c1c2899f070e27341af86e3231228ac1978825231628fc3c68a3b144e0124238919513d221543308679132616142d8897912fe2f344b2837b195213228c5ce1f143e004c008800f070a267c8d788370ec60d0c51183fd0dc60cbc1268379126e303451d870b1a6a46543a28a4f13d21f5c8c58874a35f004c008800f107a28ec51b88851d4546b60ac8155023e07aa8d4c70f0e22224270fc00f0022004c8ca89e91c3e221451b4e1f8dc6387c41e91378c0a28da70fce1f147542762388c3906b2206489b4e1fa13a289c3719189145611c40078011002646544f4832f1c3e46744e680e510a2214c33083c1130216e28cec60d23370e244204e1fa13a289c371918914561d8c0078011002646544f4832f133e089c8cd89af125e387a8cdc22708e20cbc61c881910a2214c33083c1233542763b1800f0022004c8ca89e9065e1e4c3c68a3b133e270c113885307820d54495824d19d6419e19282728dc71b8c51d4fbd8e0620d437f46e38022003c00986e31d471f1c4f44ddf844e28ea371ca37110a1b8c4284d3d8922388a521c58301ca377c6ec46e3946e221451780130022003c33086890cf228ac4c98583148628ec75189d30c3620f47da87630f26270c4cf870b0dc634f423591ae8dc700cc01680130dc63dcc2784d3d8e16160c84e870b065e093469e9067149d34f61978879233a0fec69e8fbd070e285a84ec32f1422282401186a30d4a293c43c83fb22e23942751ca370d1228ac5178885001e004c0088679132628ec2c18661065e11c42d88979179a334c751883d0c3e1b844e68dd90d4a293c43c83fb17f9) (ReplayFast.packedGroup 6 0x41ba10fc3310dda28ac0098011001e27640198a1720e2187470f8a4f212a20c44ee8d21203a276c66989e312ca289c2c18a111412008c29688ad116222fc24685db0bbe152408a84c508da119445b889307aa087c1aa501d87ae4072296c83113ba328450880130022008c007852d07820f641ea89e9116a22048255095944e1dfc51d452d906227744f18d2112ca0d5c1aa80df14222824011852d1126086c10f804b212914b6508802308ca12246f184c5099214b48f8804a84df0c64121802d00621d8c13782951435387e0198a1720e2187451386ed1456004c008800f13b2160c1988a111412102441789dd13b6279c6508bcd19a622a41bd91e3022e47f48dd8e1f086e10d40f18f272159412e236904b1bc546ee356848d0bb5387e1e0800f0022004c41789dd192a34844ed8c8d179a328420489e71152478c198837b022e46ec70f51fd801e004400986ed1456276441789dd192a34844ed8c8d179a328420489e71152478c198837b022e46ec8fe89e8a37710241988a111412008c1ec88631b0a0d546818f370cda46ea8fec34f066210243768a2b0026004400789d9105e276c5e6837b021200bc0198a17005a41c437c814f071a09a4379811713ce22a464689e312ca2774650861d144e471437191fd063e476a8fed1e3142228240118bb9117e22b447a804b03c610dc1ea9095916a479484a50718dda004c008800f13b217440198a17066200bc01690710b4e47f45278409105e276c4f38bcd11520dec084815103ba10dc1e083d9221e27a28fec34f06be01bc03680130022003c35d91fd07f60ff443c887d132e22041fc83b9076e05e490251fd8066285c1a7806f00da00bc01680130022003c8fe8881105e27a41fc89db13ce0f645e688a9086e474c0ee8150a3fb00cc50b8331005e00b40098011001e20bc4ed89e7179a22a41bd810902a2077421b83c107b228344f45071869e00cc50b85d11d6e0e340098011001e276413486ed1456160c2e88033142e0cc45088a09005e00b4011800f105e27744ed89e7194234845e68cd3115241c48fe8151021204a48e9914706fa17742ef81af078215441ab83551186037c0f989092302095a8fec0130022003c0ee8d9523fa265a6cac3fd1b2947f60198a1703ca07741af806f00da004400791fd078210dc1fd8409149e2204900817f077e480c43d9205861e026c3fc82c2a4071b1404d830f10ed4806440911ca3fb00cc50b81e503ba1bb4515833106be01b400791fd086e0dec1bc91e308760f5408a81171e4e480490292030771481e3ed8862a40b0d7c036800f08520c341de9203a21e05fa900c35f14222824037806d00260044011800f11022154506866102fe0ee41de841d01360b0c2a28bef209e094c4e151fd86be01b400783fb08120ee4527817f11022832838c82f13ce22a44ed8bcd0066285c1a7806f00da00bc01680130022003c4f483f907b2474c8388150a3a71744198835f0026004400781090252073c1bd81d507fa0ee44cb50718066285c1af806f00da004c008800f03ba079421b83fb07fa10244cb8a4f07720edc0bf86bb10fa21e418786f705863d5404d46ed8066285c0098011001e16a430991d313d241c433a89930b161bb28a5c72b10591bb60198a170ba23adc838866107b20cc40098011001e1bb45238d4306aa0e246ef899e9d6f00bc016800f02aa0564517c1c90251215e3c788428ddb0f646c289f3125223ac4668355105a1cac51d4033946e1bb4330800f00260044198885713b247f44f4898513d600cc517811307b228445048023105e27744ed8d21179a334c86e835506f6451c1be81f31d6e160483885df1bb2183c8a58a2721d6224a75bc6611d6d00ce019802f0bf616542e351fd801e004c008885713b228dc37686611baa47f28ffc8651a0623228fec3311422282401780130022008c0078c1713d641c475b911f0c1e1604517882f144e044c4ee89db1a422f3466990dd06aa0dec8a3837d0bbe43ac6ec81f3238f224c8a546ed80260044007885713b21bb451580e5238e264c8fdc58513ed471e51b800f0022004c198885713b21bb4515898513d219e46ea8c16930b0f6460b46ed946e004c008800f006600bc37689930b2e19d42e646ed930a1024527800f002600441fe899707f628dc42b89d902560d3c8e386ed19be27a28e3c62d146e003c1a7835f00de01b436286c71f0a026c1dc83bf07f20c3c4408876a2471c4c4784985946e0cc48e391fb149e448c3608a2f0226162c4c251fb8026004400788571bf627628e3ca370026004400786a12246293c35280210bf63b1a891ca3700260044007812b069e1bb44f48e970212044c66680208ddb16a4037806d0d12448c440885510ea0fc437688790e06107420f917d8aba026a42bc857146d3b5e7c2809b1be30c3c1df48578662004c008800f1be228bc08991fb110a471c0728857148626041ab84c10d42198449689d31a32186c09981dd0e01215e6f88a2f23f6471c07281130662215c8be8ed6a3f737c451781130662004c008800f13d20f648fd86110c3628ac51384c181ca160c8bb8357124a24b46698d19098147ee0078011002627a41ec806f00da0d3c1fc8df1145e044c198835f005e47ec330898113d644f474b83fb07fa10244cb8a4f0772220c7c288789303)) (q (ReplayFast.packedGroup 6 0x32ac4c94c118b0a19942d94a178066287c1af802f00260044007803114270dbc1b8838507823f2c4cf42d587aa0d54155c2d50869081610283d505551b9e12e875e829f037c060409b9ada230a038c87f10a501be300908c80db240c1164033946e01bc036834f00e20fe404d8a4f001e004c008814f00421b040198a1714261b9c1af806f0026004400783fb07fa265c1db920510f9284e303802f005a079408f81508dcf0cc40078011002601c44f483d90066285c0a780210c0e32b404d8a4f0d821b9c084813f06f63a5c49d866113ce1c044418e9e8dcf0f64303802f005a004c008800f02a2333465581dd1456264c21b86650a5b27bc4a5409b801e0044009807113d20f640198a17029e0084303833114222824017802d0812026c1bd810902a2077421b894d129224a4646835710c6340c20d80b111b1026e1ec8a111412008c4998935192a34844a689fd1b0a0d5437a843710ca218c68182db0a6a064417a81b717c101c60198a17001e004c008814f0042181c198802f005a14b4527840900e21a8404d86f11a2241540a8409b8a5a293c00780130022053c01080710d4210240198a170c0e0cc4017802d1a2227f4501893511520dec084815103ba1b9c680843680e314b452784090066285c00780130022053c0108607066200bc0168071110a27648e2882d13b6279c5e688a906f604240a881dd0dee4762038c52d149e10240198a17001e004c008814f0042181c198809b02120dec49b893b181a279c03885ef090e284c4e18e9f06be004c008800f10820e2441e8827133e1d8c3848db294270d7c4178a47107a1d344134071866214b45278409013604241bd893b13ce24cc5098033142e003c0098011029e00843038071104216042f5895514761c2c51f87590ec21d8c4168a4710820e24863813f04c21c1404c85788137284c2968a4f0066285c00780130022053c0108607005e00b40a88155195617cc2fb81dd03ca20842c084871822026c25984a7138610240198a17002600440078e6f133e35a47554e6f8026004400783891a2e2762608c52d149e003c0098011081200cc50b8331069e01c404c82ed0a3630444ec838d04d239bc8e2882c9cdf284450489dd13b625546468bcd10c6340c1bc841b0e7a230c0ff8d6d9212095a608ca4f069e004c008800f0712267c19280050876265c4a688cd2396275415e87b8942714b452784090066285c00780130022053c010860706be01b4017802d0fae30440a88cab0bee284c0ee81e502fe159c04d830f10c60efc5018a2311523652608c52d0662293c204810906f624d44fe8e6e8b4f0c54214452d8066285c00780130022053c010860706621b04440887510f239ac18a852d13b2169c509813f023e45f43824a138c0e284c017802d02a217dc0f28c268b4f0c540198a17001e004c008814f0042181c198802f005a05546b6810901360dec3fe893b1386279c5d3452d802600440078c35071230444cf414f8066285c19880130022003c2e8814f0c3e3adc1c4899f0a5a293c44185a71cd63b5c43a8c119822474451d4ed78066285c0a7800f0ba2187c2968a4f0b4e220c017802d1eb6054437388509cd70d7c03680130022003c1fd83fd10f221dc4cb86c50d8e1aec76b4ddf857a10741df4c118c3e220c41e876300e221d443c87d7062a304451f87fd1f6a026c2bc81e51cd5169e0a7852d149e220c1a7806f00da004c008800f13d20fe42d3835f00da004c008800f07f60ff44cb887907721aec7c245a787b2053c2968a4f1106004c008800f0066285c2e8861f1d6e0e244cf8331005e00b42d3843703ba05440848f5b1d2e1bb633087008b4f0f644a689291bbe0d52296c52d002600440078033142e053c2e8861f1d6e0e244cf86ed14560d3c037806d0812169c4f483f92096218c8378935129a203c37a506f802600440078033142e174475b8389133e284450484092096340c7718bb907b20cc4017802d23a605440ee8437129a24a480e87cd21c1412e1ec8409066227f4501826b925224d4454835506f209ac37a4e1f8cca1a948448d848b4f10240098011001e00cc50b814f0ba2187c75b8389133e1bb451585830662387c2d3904b138609341bc893312aa1c2c51d504b86be004c008800f234a2fbc4ea4e1f829e23e6442911c8a5b004c008800f0066285c0a785d10c3e3adc1c4899f0662101418d824906f224d44a6852d149e1bd44f4888523aa003c00880130066285c2e88eb70712267c19882490df31a9470546f587b210d2296c4050662004c008800f0066285c0a785d10c3e3adc1c4899f04920de449a894d06360bb4017802d110614b40a881291eb6075443c452d91060d7c037806d0026004400781dd03ca10cc04d83c107b20f0c36289e9132e21d450687f902fe0b0c1de414f8dda28ac0198a170662004c008800f13b241c430e8a271c3e293c84a883113ba276c4f38d21179a22a480e821f029e1014793843b03c623dc47c88b10a59087e1988407022e0dea0a7c3310dda28ac0098011001e27640198a1720e2187484a883113ba348480e89db19a6278c4b28a270b060d3c5088a09005e00b410f88af177212342ed85df0a92042408a84c5099611b4232804b04d20e340a786f90dea412c1aa83c107b221544f4504b9422282401182238446) (ReplayFast.packedGroup 6 0x27421a843723c60c7c8784cfd959a102467e40678cf2019a67eccfd1599494e19c8db8a4a3305c633c0e518cd493e22d84b6a49b0b5c21a524b91022152924c80f23b5491e41689dd1a42491642c83c11bd132e64d88cb8a48705ec1de524191a603a291fc58b188948f60788628a4771b742f9523988ae120a91bc17b0cb948d65608866a467115c23f523192aa24cc5fe522f8b163ea440a4c079e360982067c0cf180d35561fd8d54a45b10643f48868a4570cec12291b2a4530eb442c5227976611fa5d0c15702b2030c094406980d201ac42c8d8117420f9c855522581fa1722911c25b0529488639c881b06b1487e27b917309f13cbe25e845b1e5d3c161f38f04a20f2ecc883521d96623a64595521b94064866454843488fb06a423e801d0205429e1fe83391496429c1cc521786860dac90ac3e307ca01e24e2c89f1389484e20e87fb10f90bce179912aa4231e3c64e43d3909a1f341e988b2a21b30f4669910c94030e141c3805291fb23f4500520d8b2a4832907c5a50d9a05dc32c520d8bfe17127fbc5911fed482e1a19184a413214476c8f9b87d2214a0ddc6410c6e06ec0c58f9aa40b26a449491610e71480e12e875aa3fb391c63781d7024547c64318d03005e0bd45dc51d99d9e2cba8ebc0110676225a8eac72f22c1356e2098bc706f21f5c6ad51918b2e46446c049cd952a005c00c80151399473619891cca3a70cc41bc51d1834e0402741cb0716161dbc2488e830fb22c528e5cfcd06f20dec126811315c1471e5758b1308ea2c127e6cb5f1f9a2c828e2c4e308f930ee1918be0801f003c61d4fd7801e3f5a8bfc00f22fd44ce0079132a183003c860501b801e406a048c00f01213d960078f64811f003c0474041801e0102049c00f0125010e00780429ef3003c7bc4045801e0112538c00f14e13e360078f8c9db7003c76d4ed9801e3b625f2c00f17c901e60078078a37706ac0cf83baa33346646e8514988fe173289bc6a510c126464c8868913c132de0078825226d26464288991110a27824c8c00f012221648a48991104a208c04989d9196e17348be87b7234b27548cac7bb134545f629c851aa2930b8c8eb50e185ce0ca265bccb722f92646007885110b2208c04790e10d42264467386eb13ae44f4844840922fa33144344991801e023c42c90e110a220944118991229221fc43689d914e2270c3b6882b13ba34848be85cd232a0d348bf83ef0a7242fa8cac00f104a0fa41d583eb0cba14e403c517d87820cbc06b836306ae27428a4c00f104a023c049888b0dbe44de2ff8f78a1c3209432c8c1f218f06740be50ad85c20b02844c00f211142760cf817e9dbb0cc476e882ca12b15248a4508d8e3a1fcc3b050898fae1f8453889c2a0e30db41b88385047541be2c18dfea0ab1c743b04f5d8d5e10344344bd388e611ac5e94f5b85f6471a112c5df0aa2177210ec225043a2f5276bc221066a0d62763c11302653ade30d8fb49a8b35142da4eab8b063a7e0728ca6976f2edc61f4e6f8e3a1fdc8db4e6d839e05fa735c6a51bb9329e3c18471194e28aa6d9c61b107935a61ea822906b9340625b85f8995b044465641c582c610040e24cad8d4e408a51dc321044a09ca50fc049143d28de3568d509447162c5114a2b844e427440d8c38944f1fac431446788ce1c3c39c4a238d4a177250fc48b0991286e16b8278942f3e944ef4a13881a2f8240ac6a510c90d7e2c185de85e3195c019c5690f6100c63fc86cf10f900be0da81b710c9004e17d8012804707f40f9835480270bc421a4011867a16244aa400f802600440078023232900b60588bd4804728dc0098011001e00b44ec8a17004600cc50f835f005e00c450991c506de0dc4511883307820ce44f189db13ce25945e688a906f610d421b832514360e0c4e68113025e00842fd86031456289c51d84711029293e2328bd4947f04247364a17802600440078033143e0ff450b402d947e00b451b4a3f802600440078023147e44dc0104a3f802600440078033143e0d7c017803106de0e144cf8325070e27341b883c1022628fc503837a948f24d44c48f5c8047008c51fc00f0022004c0198a1f0672285e4cb919514270d7c017803114230f9c1b84a0988d616c2011ca3700461024527800f0026004450488812329282601184091cd6293a016c409149e220c73540238066287c1af802f002600440078031004624d449d894d13ce20bc5098a468047004c008800f005a25344758e9f005a252c64a837904860dec0848033143e0d7c01780130022003c018836f06e20e141c383c1133e2734122824d022628fc0108c431d8e289c6b48a2b146e32ac4c9802313d209be332884c804716140098011001e00cc50f835f005e00c41b78385133e0e1c4e6804906e20f044a58953127e25346a3897d1422282401183e7144628ec192839b073211c413c82cf12aa16c438786310c664012016c02d142e291a016c37b06f204240198a1f06be2844504802f005a004c0088023001e00c41b883c1086e10d40ee826f02a220cc4e689dd022604b4650893f12a6008451b8ec7145632b44f483e7144634042c0859d0b6616d44c9895507360e640ff84450c6218cc16690049a033b1c51589dd06be004c008800f1956264c2c289550e12209a656ca37001e004c00880211822))) (q (q (ReplayFast.packedGroup 6 0x4b1a99bd0830be616542d08102a107030c0914f3f83b23cfa698cd3121054cd6126876b0e16089c39c89a5135e2f3448b892f06f209cc2168354a667208c3ae8f1d26630c4c1305101a202177a665c60519954cbe2e485cd0c1e11fa996c0670d0e1a2c03c532b9762495292dc7e124b634d2994c67d0cb94c9e3db87b1061e0b02992c067002e005400c8996a6431ec499087b4a6470ff472853218e4a0c34160531f80ce1a0c8bf8852a63b06a41b6531b849a1ddc3a34e81892234f474085e0a633157c22c851aa62f007c28a82c282bf019c28880790cf605b432c40dd8f1e1d6a060c8b5112603740af80c0893f1e4424f53158ffe21f2963c1cf258d4c4e0d081e8a60f076498353118efe11c4262530f82e60ef2986c2b70f654c2e25385eea6134b74588530783a21962982cc8d10294c0e2c28954a6031eec58852ff87b6493297ec57108de131297dc7bd16294be648c88b2937f279c45489db179a277449f8c9507920ce467687cf1f2a0e6c1cc853503161ef4459801303f626fa8f7c63f0c6e06f48f752f78f762c5297ac29d05d54bce2c1833923194bc6090808ea5df075406a428b80ce0a2c02952ed92aa40fa975c9fb178d4ba60898ad0a5cf104c19c8380a5cb046c04752e38af21bf2970c6050bdd4b7e4aa89fb10d54b763e38b18840308041544cf199e2344296dc7eb222d4b6628c84b4a5af0ce458252d58a761472969cb27044e2bb2968cb050792471a967c1d508414b3632f8657033e05f2965c0730d3d4b263e38b26a58f032c0be52a780ce21e49538874a183019c00a90c0a58b089c71052c38eca1d0a960cb4b0cca2da295fc3190525155e2ab85370af54af61fa865f0cae067c2a0869ea577047c2f95065a0ca388a0f6c1eb03da06840288154a39b069c1fc42058662160c3b2870b239a207c46389552572125c24a892f181a261c1fe8405080e408c4618087022a305444b892124aa08843ec820506a94ae62c18eb9103e125c24a893b1ca14ade18687b2a56b294c6929000a5671b4c958c7f910e94abe18a880497e32fc45fe52ad80ce005c00c801513d14aae27a84f70a7a120a954c7b11cc94a9e0ea8c26a54b1f1c5ae52a380a20a62950c3132037019c80d5189a5362e222ebc76b0bad356e19c8d5a94871dc48c4400584d2001209dc85d0275200e1988a429003019c0cd80788d33200404c88028d2b1a5403a8698a00b161480251d79036475a002c85d000928ae3c18a2a843b00a410e4bd380522f4a8c0c03d230104ee1a7813a99731dcc65c5155866645527f9ca3d1fe53dee2b48f7a9b931c4c6e44f8d90423e3269ec76f1a79425605290949eff1c847bf51218e4a3a9a839c5fb22410b4e1699072a0830c2c82050638abe418a856c2092159453e065914ea29b1c748a6529f8f7a2e3294ec067002e005400c89c2a5371eec5cb4d659aca4a5a94cc7f30f654a5e03380150032005c5384d2980ce34a280dc01720354a5647389829a87350c7105293903216c2948c339139d4a3e1ec8e20a51b0d24413528b8b2a209a944cca11bc5036606c8358a50f086476e52858bca20f2941c01b02014a061e48feca4ff03f493ec38306dd49ee76080c3186149e630c92778712210a93ac40923a549ce1078260997f090c65f51bfa37e26ea938c209047525164f388a91baa3fb21f0c94507c1315e62b84f0a4df185c2e4526d81ae0dca935c0fd06e132062ce8c80a4d3006c08252678706185c07e8f40a4cb0cc41be49c5938a1fc213ac37d1a3609d2931c33117f9498600e8100a4b72ec443452599c5e218a92bc2db116549563858744a293090410b511788121c2c3b5824d136a1d12831c459096d2ad62048c911759019e0338ab49e87064421b4d918b161a946c44d0b8cd619a445a4cfd90121eca67dc865187706fc2ee4c018b063982566c3dd159319bc4264ac58cda2ae623685b0955b23ec0f1843a95530c7c61d4aa581d2078c0db9076954332d46f14a9d977e1d1a54ac4031e2e2192528c429041a0efa507c5a3104d268607283d906622fc492f46b38fd23d0a313c89f13421aca056c1110d5e1772054c55520c502766698c8d19f502362d28c0081171e24044c0491a15019e55c8067159101a61ed843480cf2ae492c8885158a220456680a900ce02b467e86a10dfe01a45568607152a20bc4f388a913b632344ee8ca10c062a942fd8aa914a20274507847124ae0f049288a9d07ce2a8420184151a0610dc21a81b703c20c8c88b40698152019c0569259110a2b144408cfd0d421bfc566808b011202343528a0b157236443138aa90c26165c32b851900d1189e92c8885158a220467e8acd15721de441589e71152277465086ad0d5e495c1e086270256102492a4627a4b22214562808d011602244408cfd159a495c0548067015a1a8437f8ab90ef220ac4ed8c8d22922f1c55083e721260f042d489e51a3227746908ca10ba2294404e8a0f152a189c86e80e524a212fc1ae925b17a5497e2048bfca4b7496c6d0525d8a32195a92dc9e51a3227746908ca10b06294404e8a0f154a187454a810d01ca36342da835d1dae11ac5e9822711260644457804f027149660338850a4af019c42c514990be019c55c87791056279c035c8a9249101a60548067015a1bfc035860f0b2e01a48a4525594a2) (ReplayFast.packedGroup 6 0x17242a08edb22fe4fc611b8372a7df17bc2f984b3023e43029f6cfb707354fae07e806e9f6f05847db53ab89564eaa9f4ce4718de1b5436990c0a7cf1ef4595530b8bfa4c2a9f2c5cb151a04029f1c6eb0dca17129b9c79126e54f8636291dca7bf44ec5ae53738ffa4dca9eed38716b94f6e2588044a7b31eec4ea500588ca40129e6d3c927994f5e950875ca7ab2e2c9e9c7c7173d4f462588760a79f1b8442853cd83b215a418a93cb802a00644eb53c98ad2076418a801694370aac50d505383c2414a9e3cb990f762e2a9e2c7f70fea43029e1c903116d486690c89f4a78312c4259801500894efe00c8015002e00829ded36f252e1d3441085f8a777223443c503799da0e6c3309036a7731f1c5c853b785320a5c1728328a76b1fe443e53b380ea06849d941a3834606ac9d9c5790dfd4ec6390871f00814ebe3de8b3ea75b1eec5ae53ab8f221d7a9d4c55909694e9e309932d0b914e9625385f682bf1af40af5125a3ca44926f6c5831bda20aa9d1c6650c7d1cf639e8658a143165c6c0873d8cae05cc2888078805b102439e871500590b5e1ec894d13e627f437a84371b0a0b5c8f8819121411bb61ec894d13e610dc6c281dd0dd94e8649a88cd0e2a39429cfc8210f614e5e2d185a51385345668a8d1f0c421e629aac4351a4a0d52925c5ff19453cf61f48f3ca2bb1a24925514b91023cea834c70722ba1bf27e0c85310a21a448bf402d87b20cc443189fd13f6280c4948935192a22a41bc837b1b0a0b541ab8023032a14d401642c585c60b12491c4130b2a165c5ac906910423f045b283c90672218c68187d7155629bc51687db1246426c5b050698b0216542cb8fc116ca27ec84783c90b36166401081f106722d64335866913f624fc4fe8aab14de28b41cd88cd07a2059445b88970e1e2d727e1c23306d53f062ca809b16c62d6c7cfc88518c535de3ad8fc30eb9342e1e4840319da10dc21a86690cd60b6445a91f0928b27744ed8c95191a10544a28d0b0fce41a2685c4170f9e3f0445f83d2928b276c646841513ba32543e788651a061aac45f8bb91a160f4a491c93f124627ec4fa841510ca1f3c42686ab0cd219ac5f0409b8b2a026c5b28d7716422aac516894518930ff49aa49458b2a1de45ae42bb8576005a04dc5951aee2c844a28b6708062d743bc859716b2166c2cc802103e22aac5378a2d0b0220b44ee89db13ce32345e688a91a22105468186ab117e2ee447a833901360dec4aa8325209a10ec261810b03c525162ca85990b3635dc5908b5d128a31245858779105a27744ed893f179a3e7c862c3fd21893e7e2ca8b21104a3e7c1e093969f3f16542cd85990042208441282171f3b0a741fe8339073131263bc8021104a1604410833307863e7c10b829d202a452c4168af3128227741cc895507f61c2c3868b5f16c23e749c0908d0eb61e4425a49458b2a2d743bc8d77164208644a28b0b1892364a4a2c5950b361664010823315e608d476d8b5d1aee2c844a28baca73b49244314f9f866640544168af313ba096c7cf539b904a08d41f68370a29723ac49483331b26452c46653678e264d9a9ccc7ff10ed4e5e1b885bb10b14e561de81d102fd4e4e04c84289aef16546bb8b5ca7231ef45b0538f90b24e361f5938b87d201e29c4cb6127071f6c69b4d77905e276c6468595270635dc5b387bb16c23a6c9c253878f8e2d929c2c8210f654a1e42983e91db535de2ca87c716ca4e0c41789e3181a166c2cc80210b2e209441087790f762d843d991210fae1fe47ce8d7724aa21bc12183b71e0a085c1e092871615385e1b58e1706e14e0e2ca859b0b32008415f913aa70320843fe887d0aca1d82926c4910d4a2cda16cc2dd24990aae16c82aa9fd321445878617110a3fa458b537f82fe01e40e883e905660eda7f4c68926fe17142e4847708f603ec4008b1113a22f2c5828f71030205f442880970cae220475d8b1b0e4a0ad43bc87b30fae3fa29bfc0d326f14df643b8879061e15a400a537b90422f129bcc0f124dd28065008af90eea2e0a500c7670f022bea033c0671401485e0339216a413019c904400f80ce003a7ebc0671fad45fe033917ea267019c899401780ce005a00ac0670029006603380189f23019c7c84edb80ce3b6a76cc0671db12f960338be4985b019c616405380ce014a02ac06700a9309e0338c2680f3019c03c509d877a0edc0e8909ca6ef160c4ab53758b0e16245df537389521d7a9b8cb73102a2e7a9b7c0672036005400c8017008a1d7a9b6c0670d0219f403c536b904a16642cd836f046601028c2c0fd034606948c288250b914da61999367a31a2e9a9b2c2e9047d4d8e0ce817ea0f7019c00c907a9d7f019c36786d11d7d4d862f68f76a6bf30f45e6931b26bb206c1be535b849a2de29acc40906f54d5e38087050a7e15e29aac9bf10594d4e7118c0f06f54d463608f3b10ea0c5421092cf039617dc26b8704a69f019c3608f3b10ea107c61385ef0bee4d362d08122a69731e440a521580ce48529a4c2e903560fda04dcbc70fc21054688855508260ce47ca841b0135234646888f6a68f019c3c684f309de188402953459e964a5a9a1c82f07fa26fa9a0c5ef0bf2182c091533f80ce0fac1f483a700f22f94288865aa0fb019c00c907ca67b158c99dc59d0cbe320432b9339833e)) (q (ReplayFast.packedGroup 6 0x51f4a6d8bb3220e1c24288809109c613442e4948d0186360462989bf0845538687789fca9bf39fca61cb3117262c6c5d38333133126fe07b859726f20c1c18683fb0ec621c442894c3043208f43c989bf170e2c5c39c89a7285526fe642882b14722adc59389bf17114c861fa947929b65374a5186571ef615a491c8077264153761fa8a7900321974241882100ee4c9aa6dc3151f264c82a6bc9d70d42535aa6cc9d91cfe275aa6bc8651abe2762a6ac08d297a195aa69c0150ac248de2d29236a9a32e645a28b9319722d9a70cc3471c313a665cb8b911d322c02a67c5f90bde18348a7521d9652487457654cd900e4a5aa45d48b165d415e82b8b1aa9971f8459454c9965a2e7409d8b169f9b3f3457954c791b6378aa62cb2d162e0ccc1cd54c381ee03d41f982eb00f153065978b9f291704ec58c4a15964204ec585400180022852a2ecb51168e2ccc5a7945d15ad5106a328b211bb22b4a6fac3331be931ce6398a20a86b50d4a20948aa97f17fc7bc54bd9d76114c049548ba86a515c2cb9427280e2144a4690f309c64424a458656a97748942e4908301ee4f6c2fa52d3a5a62c12a5cc0f7012152de268949988a212d2a47c38306d950d6a4783f5284e50d44288871293251e421451f38f1e47caa5ac5a5296750644f454b18762209aa57c015234952b67c389e8a95709345ef5499a91e0fd43f594890cba05ec1d894990121528649a87a6a933115c413548f87ea51e43f594992942523c21554a99dbe529e59587bb164d523e1fa9479294a29e4a47865aa9430fd4a3c842b07ea529453c94a0a94b1b3c32b94a38b46169404954a1a8c2527e00c949d802a526e7c392ac94f3006400a8a79090552661fa87eb2912195ca13948f0845525e4509495a18e2162a49c19d258d5216a4293c6a923067442c548f90e22142a46c0c528ed522e4388422a913168c2d28090a853137c29e8484a29301d403b83f6a17f134422884808fd750a43f59457002e452485f87eb2883501c1d39440a90f0f645885473906e029a85fd4290fd6515c85f8016a8bb044c74045e78bce12d2a2bc1d903a2360294dc889108142fe85f91498e4a51f285fc0950fd6165c00f801b280e05f4a3b807528e211fa6ffc2b9042d308620e841f002d1fae85f83492852007c1fd84630ec6120c1fa848100ea01dc89084e309ce1344a2b81d9002e34a415c841d28e61fac3c988691a96521c8a448699ede5204732929a8fd7076400b841d057234a435091210692006c1fd876328ba352c0829487042e08641208287184204a40aa943926024f1c3f5882d16c62b942c183311bfd1fae6d489dd13b6269c64687390fd621a2610c59d0d6e19744458c20a90f208442c83a70cb951763b183fb22425172a39c2b90d420d243b1878d0e42085c10c9473290b21944fe88eb1056520e85c8b86a8e72e2c5cc943d1739515e890834907f61d8ca1a865b0cae05e41d98821002e34a418a841d042e3dfc10c94570f263dbc6d494810e721f1c4d28b9728e62e42a40caf917062e145138bb11d3151ee5a88b4d169e4b6c57850bf803e006ca3d882109060fd403a90bf0cad51fe8048862982f2cb458f8c1715a551f618a92b6a8f750a400f848307ea51e403a8017062a1ec4a3d8422a8af1d8ca2b547b803605f432d887110a2509aa3cc1d903a2196aa3ad4751dbe4b22a3bc19b02f951d676f8b2ea8e73234513547189c617226a0c3331a8151be5898b0b162a34f4583546d8ec2083c4135429a85251ae04c8097084151a657d8b2920022c4a6a2cd451055519e0aa8157034204129add35b15ed51965908583163d518e27184d10bdd5186367865aa8bb1a84a2e545f962a089c57e545d9ede39fca2d54579ede515ca2dcb9528b32e1c3e18b9aa8af36a441689dd13b6269c646873910c61fae5c287eb170551564158b7c9edf3dbc5cf54539cca2dfa7e1c3851f8551461c2836aa89f2e245c88b0116324cd61989334a85350a4a25544d8f762e326d4cda9170a1c4c5c1544b8132025c214544984ca085aa23c721104d511635c94272887222c428544190b2509aa1fc36b06e20e0c081543d8e1a3212a1dcbdd16ed50e677f8b4ca86f2b8c3dd8adea8531b3ca1494350a124e3aa1ac65b28670e9c42c4e25803e1e5424087211c4950c65b28b43172232e45cb542f892241923aac755042d50a6a14942f0d9e165c32b856310e950be1fa942da242509aa15c93313ba20ac572926316c550a6367801f10de50a432b85970906120429e84d10ad550a628b94279cca4622a12c7bb17114c069808b14a8472e1c3e38b9aa8430fac03c5089a1121f843ed914d1385507e048808f012641ec424885d100e12fc3eb85970cea38b44ed8c8d10c21a8432b85110af2221c37e541d8f7a4ab2a0dcbbf06f150663e389a2a82f01e4a0ac5110f614c3e90a930ea82707540e783bea8230c44214540f839e032c094525d972219945b649b18ece26c492a44118b464972207c40f082150362fa85f30aca493aa05c6c30d7e4f2e00b93caa81314f42a08706a0cb1c4c8324a1186862842a03c59723223aec32e507f8b9a035c83f5405a20e1ec2a01cde30b6216145ac5401856a1eda9ffc7f310f94ff6411836ea7f7168409085f8a7f30d1c1a293daa7ef026c9fac60124494fce30093eb01fa) (ReplayFast.packedGroup 6 0x55861e7839eaabf17d40618f78aabb1c9415d87b2a8031c94a00555b82da05dcaaa8078aab301e416080f50121555e32b8a650cb9200632c910710020314aaad025011d4b5e19892d6aaa7501c8798a6583a65232517c15914ca28bc0aa555189c6137c37e554f8cae33641fa4fe5965e2e447f28b96aa9b17ec655554b88062c9aaa4d10908fe150432b554788062cbaa98c403165553be1138b18a96319fc6b850338d9e1b44a7a4f53802a05f2769c6751ae12f3e59783fd179d336632b9107012e3aea434d033073d1fae450817c8e9f0b1c18b874f104d1f0ea7f884d0f863b4a215c7e10fb62e321d3c42b19b21fac1d394f9085633643f585a329de115c2299531074e150424287930f1a1d8c2d194b110d23d4ca1355458d7215aa7a9c3e90852550411e882690d30fec5f2886899b355141d385412a6210ac33083fb08c64504241847f0b2e19d433f936d09be1e4c3c682b71ea654bc411872519b219341de83c1242a513c8818e2f28fd33663da831529d215a466c80929ea7107420f8f491ea554f62cb924b2a7a17d2aa2c3a70a8253e4241423d868608f2aa0c30d060e0baaa58c5a32a7252c2a98c42b2a621fac1d394f92a811fae22b84530b461edca3e8bb30766197c0ec87eaaa830e9ca14953108a2114c2d1842b29de509c5f283e92a82550e5f283e92a5319e4a945541883a0064367856b10de214aa9fd43927be539c60090b8aa7310743678018aa670adc3db54b1a962197aa98c3a72a6254cc2a095390ec611fc3c8867f0cea0feca9f882d284554fe4ed8c8d28fe4f527a9cf5328e154f636490c0a9df0764a77553b904e0d2c1a48f78aa730e9c21595312a6619fc2cb8797284e1c747378429104e0d2c1a4808e847b0d2411e550190461c94a8055378d963d1c6138874aa6b2d9458c926315cd54ce1d395310cea10ac20f841d0cfe15048a0847f09be509c8ad8f498d9e1fe47a44f478d963d1a213c343084d54c66b883a6aa5f51f415b87b30f6e145c404552d8766197aa95c1d5218154a64458852801f222c00755279f362f9250aca1516cd549632287b10ad220228e2c5bd23894b469688b18aa470dac1b9834702054f362d193ccaa4330044f5551f904e1b6c1a3808ea79b007428c93ccaa3b19ec03c551b83b21b246948019062a1d82a8ccb550b062d92a8bc345068e3de2990c091264153964be88eb29c954560d481ab06e1544e590811315a554465cb8b4316ca34f45c8550f862a21d2a86d4c91dbe542658f94651cc1540e10b8090a97f2c7c5ab813b16111fae2b4801888571fac1d3842b0c8a536c0ec8420885710ac2115435a5922cba7a9c2b5002e1c947a9442b874e1faca1a94bf08ee170c27384e30856540aa83c01728e1540e2cb87632a061e4c3c69507062a21bc21092cf1082072c0e881510716197c36d87a91512023aa83d36d0cfe1a0433a85970cc20fec8128875106e541c0ea81d1011e03545328823065e1ecc14e95092a172cbc58c94f7878653daa84d2d125920f3c71382f90731541e0f5842102b251f4a6d8091024e208c32680d4aa0719fc33a85970cc20fec4468875062a108496781cb03a2054432f87a92a062a24a82c6db011d540e5bf8b2507922134a788c9528562c5aa80c0d5011d51c6a3892ac979f2cbc5c88b9b179e2c02a7fcced164d50d62a09435090910ae1d385412282167421586cb29fd10ae3f583a72a02076432294db085554062ce83a70a824504a7fd4ff09c617baa7fc59d0a82121488486810b7a53eaa1ac597221250d423f54fda1da2dfaa7dc5f7258e197a3f5c3a70fd653e633f9426a9ef2cbc5c88475160153d69568f878032005c00a8f86a9e71c243b08da8a9e320ac4ee8c95109a2dfaa77c09703a23aec32f47eb874e15041fa8d71247200742d187eb284e197c21185a3003e0074438885329d745fc73d54e7969a30045c349ad935a2ffc65889e329cb20ac5a98de316c55366a268b82a9af0ce49bb54bf9ae2168c1fa9435803a4f363f5865ea1d32d545b28c0117351fae0cf81d102f9109e90a8370874f109ca6c85970fd621641f483eb074e43a403c47eba9de5364a2b842729d65394a6994350fd61d8c9e6847729654f36a2b94d30d42165c1fd910929ce19743eb8569279a0ecc00c87b713a6535c384871d253a21ac4fe8ac1195e52fc9df54efa9b2515c21394eb29ca534ca1a87eb10e221cc3678bb310a253b6a0c92aca9cb53ac35094d928ae165c21394350fd60fec2318099062a1074186947d1cde5394a73882302f6144488483bd09c6134426f9379242a172484180f518a601e436f83e920d2221c3c9944f220621943e38b1120962be2a75d4d928ae109ca1a87eb082202346c080911346024c1d3885929c71f1c95654d9884e50d43f583fb07ea51e491b94e329ca539c439856900321a843b1848101265364a74c78d1011539e3d887b510420ecc32e54e5862a2ecc04854e38cae196c41083b30f6d535e00a94d6a643006435d915a9eab16947aa8014937f074404785a50cb1109ea1a87eb2642515c4df94e310a2441c4388426a9c726fc3f594352642515c21589bf0fd650d499094570b2e2f2495687eb286a4c84a2b89bf0b2e2f2400c9471802a5062883c5970cae1964884948d28e126fe3f594352642515c2cb8463062a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c76a90e102b60a441c192e9a5d22cb45b18ae506720ff41cb8bfd126a2502974c8691649459e64287cb1f134f0c1154c4b9a8a065473047a1a6fa52c416385a50b2e50a41fa848300ea120427189992b5e1604a21885907820fd43b186d10cb6056ca41882b13ba529c19c87a094f30c9457c47a1927e25541cf87a11f1126661638597090601dc03a83f50b4a20849be94b113321ec43db9577264d26669be82c70b2e0fd4a5885a5090601d40be865b0d421d8c4cc86bb14f126669be82c70b2e0fd4a5885a5090601d40be865b0d421d8c53c937d058e165c1fa94b10b4a120c03a817d0cb61a8424084e709c6216442890bf0b3a160441086cf10da07ac76a8801290626640818367174126663b1882b13ba276c66993df0bba04240a894411b523ec2400d2971efe29c2163d37d29620b1c857910909c6137c428880111161af48b3865890034df4a5882c7215e0fd488484e321e6035c04b8ebb0a2221641e0917f228206bc1d387630da255d47a38659100205dc85587d70f52023c7f4882703e20cbc3f58a4515862cb45c38b8f16c61c2c1ab892b124a30345e687450e8636e412a811523011fae4cc882c858f4df4a588763058e1facabf8c4b10b2214488383c10dd61a8489e80d72aae14448bf92e925ae52145ce8b1729c23442a42d48529be530c20994caa90b38aca61542b8e4a52da974d37d2962312c42c82c70fd6441c42886eb227a555c288917f0d720f04abc9559002a005c992909320f641f480a89a298971facabf937d29621d8c241848107ea01d427184e70cae1974aab92c70d421adc42886f102a2312c5968b9d16c62d4c57285831529312e6258c8d19a634445b38b571bd62ba23f5c2c726fa52c41d387630fd61e5427184e709a2521442c847b21e6214488383c122fe035ca4681a711160fc48c886cb10da0b9c171955d25ae4ba45968b1713b24de41fe83571a4250aa974d4dd26f2005418b8833048627744ed8d21179a0d5c1be92e9161553764e189d113322e9aa5bc0c300815216a58848307ea01d432b865d2aae05f496386a129e2056c00d86cf0d9653743fd87b510b20a741e081eb02a22df441589db19a6277449f944106720ff41cb47eb858e4df4a5883a71e9655c4abc879b220e138c26895732aea1b7a163d37d2962553c16386b91d761974aab94b70906521403a87eaab571eec59554b7aaa61bac42854858906120403a807709c6139c3c88e8702fa4b1c00d885110b21bc41f881511c4b0e4453042c7a6fa52c4aa782c70f2a138caa9848307ea01d43f5865c94f34f1ca428413294d1d3e4018ae4858f0b1c9be94b128850b1e9be94b12a9e0e9c36786cb1d761974aab874f10b243cc428819d09c618a44368e871ea611fc3cd8e25104e097403b8ed5058e0e0c18b828327f91d3ea5b8483090229e403a80770f221ffc743832d1efe1d3a9bec3a7284e4df441085970b4a35c4241848128520fd403a807709c61ec43db95a7264e55dcad595af8d7a55baad5c0972b56202436893baab571f5c3b187f32b3f2e045be882b13b63234ac688630f8e551aabbc17d057615a432d537da6fa3b4cabb86bd2a92196427184df22cd55de9be957f0ec6567ca1186a12aed569e3d8830f0f6d556638e87f72aba1ecc15895590b91567e9be8ed30cae441c1fa558d978e2c9aabfced30d76552432b865909c6137c1fa86ff038e441a9bec7632afe1a849be94232aef55dc415558793f63442abbc9db191a34449ea54f19ae2120c1fa807500ee197485792c71ee2006c2fa8f690dbe0b063da809905814df6a1395772af21e54268957f0da2137c7a483a726fa508ca7888232b1a4db4ac39506ab1b1d8ca1395772af21e54271957f09a2137c7a483a726fa508c23d86d10b92567cad354f1a84e55dcabc87950ec60e9c271957f09a2137c7a4937d08f61b44a7895ab0cc24db432295ad2b1a4ab2ad6c7fb1f2556ae3b194272aee55e43ca84e309a2137c7a4957f0da20e9c9be847b29e21724ad3c0d72b4e01e46b083a71a42541c3fd832705620c5c13e82eb25ae0f04ad487c706ae2c62ad4c3571621569e07a95a5ab06568e3fd95a1aaba0242a78d59f0cc2170ca78936cab3f172407b80ff00f2560c3fd959da04a02429bec6d11ae2120c1fa80750cba3dc47a987fb0f6a22349be559b96ca2d5458c8cef15cd55fea1395772af255fca118795257a11ec27187632b2219842e1936d2b3253c41a2834729655666a119597ab1a2dfaacac231042d564e04a88092ab5564632b85170b92441c400958f812a2022ac6c82b13ba562e64a9588a9e308dc1b883c129e1562654292c8ab0f1fec15887b2ab0b05dc0475583a55a560600b9418aaff0e9c9dd557da84620bc4f28d19000255f45c489b1172155f6964957b8f8e2adc62455798f223d2c38e9571221211fcaa487b1265201d43fb81d31ea555dea1383a70f361e5c26895712aee55d6aba93feaaef1e5c38e94752ace2a24a5955758e3a3d2c8d186d110da42343d9830b252d55ce38e8f4b0bde31bc36690c1278a1ecc3b082b1208155c638e8f4b1ae2120c1fa80770f6e42bc15d9326aadf196c37f81c702f955b63ff825d0ec155ae11b836aaad31adc6515567868a511a66cccd9280e29942e455658ac63aeaab1c2e306e121a6415833910d1) (q (ReplayFast.packedGroup 6 0x4f9c2d2882129763dc435c8754a703165c24180771e2612043c88241217e0fd42d282c1074e55d49c091a4a7fb165c1fa85a527fa0b02a70d121296552ee0488093011e53326accd5914511d56a5d88251042196c2b583ad0ea952ee41288210ea615a410b9461875a196a9c0c825104251d4a308f1b270237faa30c82510423d9c1df82170ca21d4c43e542d904a2084a70541f857e0efa789c2c1074e0d0ca30941f0a82170c9b692151e26109aa0fd4610b2e0b041a18d4b283e50b427185c1107644241b78827246e082ca59542da8c2165c2e482c11a960e9ca5d9109285952062049480a85b165c2e480f71a9650b2a5dc0f701fe52ea8cad195229950b6a598d4b285952ee1a195e0a83f0b046a594610b2e0d0ca0f84e3221248dc3ca8bef295a165cafd541fa8c2165c2e480ff283e0e9c1608d4b2bca03dcaf59549221242bcafd8045012227a404994bb0dbe55d47c355fb8686511aaf5c34308f6485403c83b71a1e0acc15b82af02f227a40498f86abd33de47b255e5858251842cb83a71a965792a0fc3a7058251846a595e90b2e172407b95eb22121e6caa490af0d761ae4af689d3134627a44eb941f0f7627548a687b0abdb0d0c390823304b637faaf5c5970b9203dc07f834308f6485403c83b7056e0acc8d255e98b2e57962e480f701fe0d0c3ca95e188f6485403c83b7056652caa30cd7128c1572665c89d4a9c3005c12c8dfea8eb05e436894e0a5b72d7c57992db16c1518616083f51a9648dc9fed42d29654f9e0bc86bd0cb53d9e1d682b929c251847b34dff9bfe005a7b8c801264253327b3c6d1002d39e68908093058f1ec4ad388088583118c16395dd058252c44288859110a0f0473c8ed508fe1e4c3c691c71dbe3a1e5938aed266a2ca273cc2c7058252c4428883510b245fc29c8e790b2e555c8794e79858252c4163885907de45fc29c8e8707da0f044288885106e577424087931cf2209caab95e127f939e63c68793104239e47b394d89ed3552ca404f67964a285623a8af6858357741638a1527ce0b043c794750f1a442423f80750a823a1c3c785972bb6170441d944714c1228604c8f6685834f9c1638a152bba5724884847f00ea01dc2a085972bb617fc32b865d215e3da47b886df00360b0445055db8b2e555c2e455c9abba4f9c16387932ade43b4ad7cb9117122c04ac8c7e1222d55deaf292c8aadf57ac5cf53e7858e28542cb8ed30c2244f49f3878d29e14f9e1638a150c2244f4769859727ce53c68849556a7cf5774163879329e24f9caee82c70f2653c49ea8a1508f6184476985972b221a8468895f513fa24d4af692c8a9e30b1c50a8611227a03dc2cb8ed308f65774a1395b12afe1b6ca5fc0912a0d2856aee82c709021e4ca788a1528e939e63c695a71c661ec499387b70b4a53a404b9576942b53c416384810f1a1e4c271848300ee01d41fa94291ae257749f392d727aa55bca5f95c90e12208450a86570b061a844668e78a7cf1d8c9ea93e7176155be71987b1264e1edc2d295af2aed53c616384810f1a1e4c271848300ea42fc1fa8d712bba55bcaed88210cae1974a7888a11ee1576e1fa95daa43b27cc4f68ac12439576e03b80752292576caf4556f858e12043c6879309c6120c03b807507ea50a46b895dd074e4524ab795e9041608eaab7cd7107ea120c03b807522920cb4af4823b0412081c00d87b72b5e55bc34c86b9062e541aafcc9351b7157de5988b9308ea2c0aafad2d7165e2e445809547049a1f846cc8bc6abe7219c57553e7abd64f9c09d83c9162611d457555f1812e5232af7c13d108157b609d8b132baa2baa719d5a705e238caaf5cb31172645a458155e99d0e57641b885a52aad5776aee82c710fe36946b88850abcf2e0c57d8a53162557963e395e3a2d22be2af0c20b14c157761d395dd058d577e2c189aaabbb4724a7e55db847608243db9426abb30dc41b5838702053a1e412865d215e3a1a8e4c88323914a26aea9289126533c66788cec9aff35fc67655d7896e17da66eccdd2a1157561268ed0aba70f241ec8b04a99721345978b6515ce36ee19c8dbaa36b46d44bc4fe5811e532a74ccfcf178d2ec674c8bb11fc957460898fc8ab9f184c91255cd832210f2ae5c565096d571eae38b9cab93167435b8656ab8f2b2c5268b3118922e7a90ecc8d178e4872ae2d3130e01570e595813b1629570606580409993167466455bf88062ca2adec1cf0bf15346a688b9ca07b40f45ab55bb978e2c92a50d4a113f956e618482eaab6f18048a785f885e3145c17855b58576540a019c517006556ce0ce8e86a9271adc2ce8659292617daac9c59d012e564c3668658ab6355fc35e95930cb155fe28b86b90cad540e3d992a12a062022abcc6590cba1b3c75d4bab97563622ab9cb5f1bb22b82ab8cb2d2ab32bfc23a8b8ea9c321f4ab2865aa9bf2d2c5ad8b0f19de2b72a6ec16d00f1532e83d8017264a4ab44a3898d189152166388a1ca6fb124498d4fcd96420ff47e65321904a3e04a44499981ca35123d0c6cf26410b1e9be94b1058e165c2d2885109061204a1483f500ea138c4cc95af0f42222aa20cc1716091e864cc809526fa0b1c410859707ea1e843db90ad0b4a023c106829d296250a424180750902138cad784e710b20f0485f859d074e1d8c36895750cb6) (ReplayFast.packedGroup 6 0xe9c23187631da62f9433c867f2bca228400f8457090a1e4c3c6952513560b2419594a922fe0bac10c8b791f8e2d9c5ab8b0325122cc27e3cda91ed251ecaef92da935736a4350876322d633d41978b791ece5204a3d92db0b063f1ca2f89aa9da73c1c14085411da62284a569239090a1e34a929426a95b509c769828126da5794350866117ae0adca568b80abf733c496455e58502191c1d395e49da70a043228ed308ae52fcaf5d5a7284d579616091c522d60d2c7b255c7963a2bbcaea8b3ca95b2dfc6788b249e0f3c1ca5686cb0ec6520c350882b13b6323468893c6aa8b0c3c1858760aa1b1b3c3689399003152b614094ad1e0e1984a72c4630ec654fa60ec3e9183952b678394f905013c1e7838457050219142318763176600ccad387d7297e551400c94ad29c9003e007950ca9cb1b44350866117022184a7289fca95b3c1c140864508ae569c01980190da252fc5d987d717ae1a843b1936d0cfe0adcae38e2b16f93c1e14083a705823c1ca5885410906191c9b691c522d60d2ca5651c586920acc1df4f0785020e9c16091c50c8a190c33084630ec63c1caf2882306961edc4ec8f79056e00849b69520abcb191c1df82b726da35c2af0c8590cba42bc41383ab218d551636486cd003154f636685ff2a7952fe35c86bd0031525659f8afd16c22c545a88eab15c50a0614084530b460074a5f95450cba42bca4a55b587fa2c9aa5fd5450502115c22985a30cba52fc42c55759612089c578538b90b211e49c555458502114c22b8283284d540eab6879aa9df044c93254bf8756209aa3ac30505d53d0690a83b68f43160c6c442f1855e3d0417542838b4642bc17895a700310a0614082830f42518642890bf910a50ea4e5c9cb10c11e861409426851b2d844018ae2842b0854413428185020b041d3828d217e023432b86590e7a518460f817905d21e8443e87a9104d1e8628b82c129661c943d095b4a17f0a34141828105820e9c78390bf07d60fa4428807910fe20d44428539246e57a285fc3a705823c1c1469503074e0b0478394ef074e0b0478382830502158474491090f1a33f4413428d85060a0416083a71d0a2164146808d0cae1cf40488093056e3ca485f91c913c142fea74910893870ed43db428d874e0b04742828d29dd1d3e3db83b5104d0a3632990be85070a34141828105820e9c3b1874f1e0e52fc4e18e89246e1974857809101260eb43da880910da2144a8349c3a8ea14e49c68f071386540e78994b2a97f0e9c160828d0e9e3c1ca5f8e8910b253be91b94b2a97f0a0c1d382c1051a1d3c783828105e252fc91b82c70f6221b442d94b2a97f0a341d382c10e9e3c1c3298859217f0ee41a594b29e0f4484329941e9d13208c3298e889d0b0d2478349c3a8ea194ca0f82f10d4233f41df82b7057a01e40d389c3217e534a4e1c9d913863a144eb4cfd86960ea40488cfca8eb1974a16c3ad0f6d507e1a4941ea17f075c06a4f138da20d2c0bd8ddf29a51d3e146828305020b041d3808d0cae196439e94610a2e05e415b874f076e0d24a5f474f856e05e40468c1f05d21d3ca81872529651d3e0bc92132a0d0a36a13885905820a041d38f13050651d4a1690bf202619740b98795215e509c1f4807908f60eb41e084e709c61a643cb84632886006c08286a10ec61ae435b801704b2503c18b828d28ce07a43a7542d85820a04abc817302f251d41a4801b05063c4c1d384630ec61e5427184e709a23d1c85f86a10d9e1aec00b82b9076e0f04a1383e900f207ac23d81050e9f503c9808151285a2d4c3a78b62a85b20b44ee8ca128724944a1b50bf869242fca16547585820a04a6a9013246e4692a16c6570cb214e40b98078a72f10ac69b428385820e9c1418f4b1cde4e5c1a482bf002e4ff60bc83bea72f0a0c9fe871d05020b043b1942d272e518614082c117961cf2a16c28327fa0b0438e82810ec650b49cbc6a1272e51161a58826a85b0234a5953fd9e960e9caba87f309a23c0425a539793b2275c8448e2a85070a041608283280e05ec99a91a4a70315942b48760a66b1c8494650bf85660edc1f4942685070a041608f13090612041fa90bf00ee1e4491b90af0cae090414191a5288a0d243d0c7211bfe097c00b42838d9e1e8441182828f4346943908dff0ea620023aac34929750a0e41383490f410a061608f1308c6165c2d28281050612041fa87930eaa44844e889a3272e4cd44cf47558b2e3c4c14084810f260a0c23187630eaa509c428888516f23d9ca409381162a4cd457e53818f7652027b3cb8b16064cd458d47558502369ca1342838f1a1202140c2c127fa216442887550b2e0fd42d2882105021ec43db8e7910da5182140c7550f2e0b049fe8597217e0fd4a1485a51e260e9c8d2828128861a649f39545285a005c18182831e8309f418b428188c63c4c41285a50b3a1d5416093fd234a1e5c42c83c10b2e120c03a81050902138c1fa8821074e1d8c6738f6728ea07ac1df865110fa1f5c140821704320a1c7a093011dba53ba140c7970ec6090c1408f4126024e04a77cb5316c62b941989176a70336a441589e3181a1d14a6c4f71a9de2c023aac597090601dc85f83f5285212042d282c11e261d8c3c8824127fa21641e0938128864f9c3aa8f4b224239bc83e89d913a2268c1138edc8eab))) (q (q (ReplayFast.packedGroup 6 0xb1a7e3d121057e085c28b87b31ed30c4c4044f67a6da1732783c4a308c13b4e2d186590cae05cc28680789caf05ec046916b0772197c9b68bb1035614ec34f470382e60bc2250c4a1012513a638184e90e01340600a907a99bb20941df4be3a8fa3c925d8c6772a3926b683185f8935700648608d008f8719d42e2474f8b8a173407e86288d3345ac9b646438a26024a273c5130031120e03b92ca874f343c1de830d05850e7e55f8a8314820b5c5cb42f185d20fe2140c59d0cbe05ec15982af008a12b4160400f85021504164800f0c863b4c33f83a705e24ffca1342f18592003c3c682810a823b4c2cb91090c86197c178847f2466209c197815b0cea19fc330942717662f5c3eb829d16fe0e7ca5e89fb0657325417cc7c729fd0bc6164800f0502150476985970f1a48cc88486430cbe19fc3a7400f8592190c14085410cc20e9c2318763001e4ffc178867f296212142d194632a7d0bc61d382c90c86003c9ff887d2aca1ff43a88879262a0a0433082f126760be433a888c85f31d8c2318cdc85e30b046b885970cbe05e4a7a42c18b4600640bc865e801f0b2414082f10cfe150424287910cf20be416084510d0a168c32184530cbe4b1c00e817d199219842318763001d0be6140954305e3190c14085410cc21d8c8a082f1058200742d184530cbe067c963817d19920be45d987d7065619d4acf432b88c61d8c87487c729cd0be62a091410b46114c32f819f258e00740be8cc90cc2539433a945285e30a0432183a705f2165c9b6832b08a619348b594ad10460bc2195c2f90b2e0b24321828126da197c0bd89ab08ae1c7439091a485f30a042a095fe85e30adc78342c98c860e9c3e182f117c61f0c178864305f20a042a084850906168ca31879307ea197c33c868517ca007c00e92390cc2118c3b184e702fa025c04a82c706560b24a54917f104e0bac19782190d3236a439c89a511963f1c81e46999ed22e2a273c64305f20a042a084850906168c17894630f8619e43c983f517ca48e433084630ec654cc6d48827065e0d0c5bc8f6728f6520496d8583298d0bc617c83f50502150424185a30c861f0c32f815b17ca19e4342801f003a121427384e32472450433084630ec60bc47a38699258e05f404a81c70f2e54fc5d98bd7053a0b7c1708827065e09a48d5834f04ce0a441c189ad16a62d8c5728b2d07fa378c0898e56935b539c4d687d72a1220b45d889e30e1631f44d889c90e721f240f9912d22ce0f1c97451ab820a05449098b53162e2d8c57291ab1659484e41589dd1942537a5d8cb4f18022d7a34cc7632a6654fa178c2f907ea0a042a084830b46190c3e1865f0d0a007424284e32472450433084630ec60bc4a7d817d012e0b1ca9f42f185f20fd414085410906168c32187c30cbe2f94a14923922820e9c1f4953302f21e5c34c856b00320c9c17847c38502150417c84830b46190c1d392130f86472495e47c3ac020be41408541090a484c3c984830b46007491c83f50c8619843b192bd0cbe19ec0be8097058e3dbc5d8842b243a1f0a909c2f90502150424185a32282190c33083a708c61d8c95e95212426580466ed0e919ba508aa90c2810a820be424185a30c864af433d83f50cbe007424284e32472450433084632c0205f4a7d8097058e1d8ca90945aac030a042a082f92bff120c2d18643257a19ec03c83f5247226aaa73d4e716b9577e04b95dd83924d5aab0c41322d9548666e90e8a9db2094325916aa4273cec3798f46a38b41ec00b9521277d3d265cf87a3172133f61268af085f3190c1408661074e165c34085c326da19fc33a95df19fa21e443e88371e92577400e845308ae197c413815b02fa0cbc04b8095100a2f5c14e82e305c20dcc5bf87c716222c9ca7f82f92ac13d26aef8643050215048a08cfd074e19fc9b685c30b2e118c7a095ff09be11dc3c991c50c9a509c0bc817b24263d24a0094eca38b47148b5834b2832513aaffd1092466197c3a7c74f284d57f611b836e99fb190c14086750cfe1a042cb8cfd0582007422984570cbe05f404b82c728a533f6140867f074e509c9b68cfd056e2f5a7a0c42706860b847a055eb8e1632baa5ed5bb29790e7e42689ed191a24f4add839f166157961fe8b2eabbf577c1408643074e19d433f93baabbf0a0433f83a70f2a11dc1608cfd284d54f612c959499fb19fc9b68cfd10461c948b5817b296533f6a9982b70c9a145c8e2916b19fa0eeaa75c045008217daa5ec3c9166152b632f91c522d60d2ca5e4f078cea4db43db864d238a45ac1a589e09da71e3424248a185c61eda321cf070502191c32286430d4215041d3876311421b2c36486cd1da653ac27184d10f261e342fa923921820b1ca9e94ad08563da4a6c8d1113fa2b0492a87bb049a2bf2a9ed427183a2f92a75ced30502150424254ad97262c0c5cc8b312956517e60795d49da7228436586b70502191c32183a70b7a4db47698477058245ac8e2834b2bd13b4e140867f1e0e22843228541228248ccaf5953c91433c1c14086430a8222847698be510fe214c1f495dd003a007c22b94eaa5131eec5a64ed391421b4436782810c8a15047699239090657ac00c4ed391420a049b686d10d9e0e9c32386451da6577400c95ad284d3b4e8b58823135754cca1348a19e0e0a0432385410cc2) (ReplayFast.packedGroup 6 0x2fc5c3879508922e0c3f08b8711162e9c4ed8c8d178e2c9ca93944288932e0c3f08a7b156e1d8c3168449170a305c588882d1c56278c4ed8c0d191a37245ef8a270aa2070c17d88c90ba60cc49b34c178cf220b44ed8c8d144e352caa5444997061f845d389db191a2f1c59381998cf2003cb2b938e817f066485c80bf0f3a06645c796552c8e222cb2e83c1089102feb23867903322e3cb2a8795001e595c3ce885907824e3405f45f1880e39420cccc572caa591c3ca8763001e06646d48c17289a510c3e192f710b20f045d3842b13ba278c4ed89a7194234844e48c0d191a31f4896960113e234d42f8802321ba35f4928846b213e3d6ca544c17833236a462b96552c8e1e5425f87630cc219fca268c1725ed366e3dd8ae2982f370c4ee89a718fa34844f189db181a3234b0089f10be2305c6becd9b16a1305e0728d871dae411484f89592ac917c66cd8ae28333003c62b96552c8e1e543b185f116262b8441689dd182e06645af94431a423284b2b87c3169e33bc2c1938f16520ccc7d7873117d106663ca964718ae17c40cc8c178cf22de22f8c7630f2a591cb2a8c57001e35f42f89657288517c6a2187c31056276c646885907824e343f09509178e0cc460b41998332510a26bc59d0cb2537c06590c68333003c2ce8f072cae1adc30195b10cb2066437f84d70be1510615b921c9afb1d8cb2a96470cfe19e444595270fc2315c429882d25ae0f044ed8d7d288153169c68852a21f0c2c106826698d305ec0494c5798d242e4634944d18ae222c8878c692c8e10ac5d389db191a2f1c4288683271a56aaa49c6170b89315e634944d0f2a1874887879718d210ac02896470f762e9c4f189db181a323462b8bc70aee4e345954c69acaa591c3ca879d18d22e3c58b910f0782524c4458449acbe02fe3f0870b162e2a1c5228b2d08060ccc5e389fd13f624a456088cd127e34d44f88449298a0e6405f81fb05ee226c49086b11c41597e9c6868310a1524e30e86790fc21c2c00796570f864e345a98b2d06662f1c4fe8ac1119a27c42c1848729262d8a887d10f111659764299646aa531464048510fa21e591a937c59724dd31a6634888b2a522144b2355bb85d20b9c1484c698f2a1874add83c12a525954b2387630c5a003cb2b938d0f86597455d8a7f16262d3cadf8b29066620b43f589dd13b6039c690893f191a2f1c4328d0318d1597641587e10e1627744f189db134e27246068c8d179a31f48968d3513e2121ca498bc7160a2c84b078495081230543d356598a224e3262bc7630e161f841648c56ab77591c42c9529ac8e1d8c5f286792a520fa441689db191a4024add5529aa52591a193c0ab064e1ecc3db8563101159563ca96552c8e42e4b2896591115548e11b9522acab591cb2a96470cf21d8c41589db191a5974215885907ce218c3dd9530acbb1e54b2c9646acb701d4b0556598cf2003c42c867922fe595e2bb8320acab222cb2856538af613c2b28d31f10a117c68a785f0ac9f357ca545647ac8e4f524cdc3510e71137e37f84df0f8519ce032899b0ce5593615f8216ac97102416b5647ac8e59269dc8b82aa2f3ffc5974f039e06545ab23c7a32845591605b80eaac87185c912420b8476082c104930eac831984426563f86920ef2b1ec73919363882b1dc30d077158e619988caa2b71964aa4915a9bb7195c6ed865aac6f0abc1db515ba156479a803c01922b52fde4d38d21200e2552281cbf728890a9e1538502ac6b2f9432286472c670fa415b953310460ef2b18c3c3086958be5908333161558b65928333161d58ae0ad8df4ac53029404f8aab0922132ab13c5530a964c42b12c25524a936c62dc85b101ce36c2b11c5970b8958861f1823706860daa936c21924d9587e5928e27161d587611882b505d5586e6768996a5df14448904e578696395c9778014a61f4c3c28887b6a63b4c7403c530f86864c3c03c561986622332b0bc7231d4954b6a9687b4ac2b16740bd834b1cae32641df86cd057a0052b09c7251ef958461a58e569427102c509560f8fda125c3a14fcf9f9e3442100c39d04020e6a850d36d21413c1e39185191e0d583605080a3087551de6c084112a3a479caad9476a0fb005483e5421ac123cf4a10560ba2fe2162b04c3b9076e05ccb014a338e4628cab03c24b0fde4952874cb5508e614d48745605849a09dab01c2b700f13d0e4f388a913ba32541ee8f431099580601e803b0e8d2b265f2873c864314442a14069864201a21efc3df15911f0e2cb860f0f8549c6170927094272b3450955ff821217daacfc66f23c22132ab2c5510ba6112424c4199833207a2aa1d1e70c2e42aa6cdc83313b632346cd552190ce2be23e2c7c51169547607b91e6aa132f1c58254fb867237d46dc81b901722efaa7ac8590a2245faa73c66f0cda22ca2f8c59d0d6e180c2f84ba98c2e2ea2a72c7150e852ea62cb8ba8a9bf17e426c85f29cab124472a8ef29ecf165c07f8f66a9a70f3c1998398a1fb1c5c87e50f5849643d2a63c1e117c152f62cb86752b9d52a62158862a94b10245ce547ba6da3602a14d4d301191c0e38183be8c87190ca5252e9968612445b252dbaa4e2142965c34b0b4a209a921c331181e46ca91cc349077e0c5c0bc8016a43b0d2c9215213883623628d5c5a320f7146423087b10ace)) (q (ReplayFast.packedGroup 6 0x388a6e7d4df1b9e182c745812290d3137c34286830cfe198414780bf0ec621a47a98ab12a7e19fca5386830d0a3d4c0d78be50c5a144c1e0884f10f6074432f851d087e4c0441689e711520fec21b92d713ba3484a42893f13b636a43f5818d218e58e41cc839b0b5a02dc152816914d63eaa863cda925e5310624b8e229563530c780486989be2f9414780bf0ec6025c210887b109e144e41689dd294e279c454893f1a420ff46be44e9970a2a0c5ef8b50859f025c00e851302fa197a147c79709be02fc90080bf051e1fec3fc84df0ec613a441088250b46165c2ce85a5105627744f18c0d218e0b3c5588c41011e08ccb2d943f2c160f04288865b0f6e056c14e886898832164b0583ef0a22376a558c7d7164e28845948a9f163e2ac49928b21132e49543a181af03e209540089180859f1d8c05f84df051e1fe43fd84e90b2e1674863882b13ba16048cc885925ae20ac4f388a913ba24fc690879d0c5a0f044aa967f0732390c8b0839b059e31028cccb271562311458250c78b2e20ac4ee8d210b4a16742d18825104219845f286850c921edca0090ad05c6265c0478947287e424c8cc8d9289d30a3c3ca84df0ec613a432c865702b61ea42888827001e2164b05832f01a20f048639671105a277449f8f2f25ea3fbeb3f839a9e5f550cb1144e9817e0a3c3fd87f90f2a137c3b1867f17ca003c7f786db164a471441589dd127e0ce4b3f8f2f0a322f5c32f829d09d13cbe36d94f5002a4a749df89a31e5e27aaa7ad51f0f524cf28e2d4df238a04848604fef89be2f94165867f017e0a3c3ca879d0ec618b47f78dc510a620ac1e089dd13ce348449f88a925ae4bd4b3f839b07325a0c620c3550fd607d4059818705df10d421b82ef036231027f7c4df17ca0b2c33f8661017e0a3c3ca8763109e4b5c41689dd13ce348449f88a929ea3fbcb3f8d7c9fdf1d8c41689db179a3fbca6f54f5a5ae20b44ee8d21290a278c6068ca10fae2c9c5318b29153e2c7c5588b0517ee1f245f5901d1e1a2f4c6d851c59e0e0104a6f5199905627746508019238a4efc4d1898d006a466279ac48714650a3e05f84df2ab61d8c147882110fa370479a90b5a82a582a79acdc10b3a20ac4ee893f07f6208496b92f510b21ecc1e090b49c872c443858b129b83208432487b0851f02fc26f955b0f2a0a3c05f84df0f2a37044f388a913b62f344ee893f1a42556c96b8e4325ea59fca7a8f350cb15a0e5888b1316123cbc58554f5a9ea2f92b3fc3fd25e953d643a887d109e0fec6be52f5964e2ca458f8b211e5f1c2c9bb4e43a5ae390a6becb0f0666364c1e1963104320e6418c92f4851f59fca7a9651017e2f94341884f046e003c8129683012e15ec7978a33011e0d1c1b8836b01de0a3c6be5683846e21f4b40d541084159feb2894631e0e537c78086db259e0104065865917ca213c11b95409c87537c7218f00a9eb53d432b5199a33227aaaadc5970cfe556a8a4d1490a3959f62b3856308c2024ab3cc097012a201265ccb29163a2c8465c8b2aaaa323dc0f1533d8cbe5004ac2415f9762057c32b50b98ace4cf26e3c4a3268113a60ad83a089bf02fc3b1879509be59f4274967917222e2438590b91b8a371a85cd0b91711371e41585c79b8e276a274c675188e554427481c70b8d59f6b3c8b7e9b8b371443c50b99056276c38590b91b8d59ee24b84952645459e1e187eaa1d31fe4a134dc5862a1674a6194df184e4cf486044df8ec620acb3c8b9117121c2c05f888d09be2d545978ac7151629243cb82690f2a1d8c31689dd13c6276c4f38ca11a4230345e68cd3115237145b290e90b06318419c83fd22ce4c8e19c9322a2cf478c005846b1802459c8de86729b8b276c5e689e3181a2e443b1859d0c063d1c2f9848702121d0c3eb887d07f637121fbc7b305c60fdab3cc7632ce959de0e581d502ad59d63e3967394722adc6248b26ace3167432c81cf29bd59be402887c9b9f537c7a392c70946373a26fc795111a19d4623860f2cde071c26f566f8592171aaadc6570a223604208955b220f441c97b566d8032560600a95809b8f2cbc5aa8dc716c9171e2cb8675188e183ca4685c6acd72d545b28d8d163159a620f808f2c231694b0856678382189ab32c1cb0841598e29d865eacc336048f381d12919426e1e4893f21354bce5a88b6110564bcc595565d87f621eab14cabb2c522a8ab2bcbe51a95595608b9180ac8f005c00c89a28d33191c34c55b18e8e0dd446555ab969e2d1caf58b3288bf007400f845f1cf53d4e7a980191b9d530e36581d503a2530c32f4dc78b06371a2d7c5af0e715596aea8af8aa4f2cbc58c950987860ccc83f54c3a9be26b29b3d61301214bde2cb8659291a1732141c7230a320a0a74ec82102f63a7490e4f6780e63d9a87dc9db179a0dfa85cc6cb10e928ce2d18a32a03f1b444df4f5b823a01026bec62509e1315e6768b24982f03ec93741998f9222cc76b83591ffa1cdc2da40bf817e06645c04bdf81be2f4a0ccc0bf171643ec05f8b9d2c8e1e5433c800f0f86595c5ab960b16362f7c574819901ca2cc41e194c297bf2e4c33c800f2cae582c58d8ba713ce22a44ed8bcd13ba34843e18b5717162934565812b03322cc4199901f237a1f2445a88f71b2a36e4513c1b303c5174eaab91e6889324d492f40bfac8e) (ReplayFast.packedGroup 6 0x31043068b7917021f845928b0f15ba104ca7b54fb963e2c241fe8ad729ef2f1c1e18c2ea9eb0b2405b876329861e4c5bc8b77109218b4a7a8b80a9874eb477094c2a9eb1f84a6fcb4b29af28d45598b3915622d6aa61cedf1651514e46d85b09f471c2c7d153ad859202dc3b188f9275a1e4ca298b7928e709a4a3153ad816e0b2447c93ad16f1518e1a79651110a2ddc5c08b2528bf1f843858bc713fa26a456096012b561d1463e8b39135230e416d81f30672462c4665453816e0e143c982c926723104341868517ca18348bf9522a87f0c84b0553ad816e0b24b2888851dc14e86ac88aec9dc32ddc5c0959115ed281e192935485930b24b2442e5940e474a164c0b705ca0b243c9950b016e3b8416451af981e498a636c3fd29f5130611082ee859302dc2608c6d16fe0b248634c6d898202dc87685970cea431c8839109215d130617280b718da130466b879325a255dc8b7d4f7165d335e2ce916f016d130617292d7016e13043c991af165e2e245808b19049a335c8ec51af816e3b863c99576898331b405b87630c5a13045248ac717122d545a18b6516fe220c6eb8ab089830b9496b8c6d016e1d8c3e38b4d164e2cec5888b5d09220f3c2c19065170a43b48e4888328d621d43fd842103964d5c30f8adf02261302757c015134531b605b8eaf0f2631b405b87630c5a4ce48d787631dc14ce62ce86590cae418ca674ee18f8e2d3459d8b8b16ba160c2488e5d079a1abc77052f5a356440a8a4ca49158e45245c451ab8f8e04ec5884c6d8cc20b9405b87630c5a3abc3c994fd18da46ac8e287c725e71f845cf51c58fc22e2a8d5d1c52b1227b464687c723554a2632f87b101a205f4936c0972b1d47165248ac717122d545a18ab116c947065bf92d725925624afc89f2a35f29245638b8916aa45265a18b9f16ca1f845584f53acd62b9a757c2e52ade55dcafa40a7868a029c41382112b750b9605b8eaf05ca3d4c00790c728a53d4e00780b70f263d4c1c285971ece45248d786db296546bea8e834701ee57f49b6514994660b3c25d4eaf85ca02dc3cc9149284e1d8c00785970db618548638ba90b8a172c029867d01ee46bc7b193cd14660cbc43e84870fae55dc5978b8916020ff43858eaea35f01140499652a35756345c5514985ca509c00780b70f3218542cb85cb01ee1b6ca5987232355431e2cb86750c221712172d0c723822d5417280b70f262d0c1348b890e1645245cf87e115162924597834f0ec60ce48d742e585ca431a8e0d0c70f8e02dc172879318da2dda172d14905ca509a8a4c59d016e45243c9916f988220d443c886910ea530c9598315135545262ce80b70f321824a6f85ef1e06192425384a3254e209c41b832d0e4a4524a39432da96e298218bc47116890b963cc859d016e18242f784a3094e3c0ca6f94630db6209c32491c504c652dc3d487af08460c5c19682e505ce0dc2863c0b70ec618b4a7e90c7165e29245638b8916aa2d94385916f110621d43eb8ab116861e4c5809199a8be219a8b7cb89158e292405b87630c5a2e7c3f08ab116861e4c8b04ab18b0611c4af589b30f961f245585161ab5e2e7a863d4fd016e1f1c5a68b2716ba160c86391c907f60f2419c847515f21e4c1c28b3b186a3b9e2488ee715bd431e5ae8583164e2adc53d8a39016e2e2c3f090c50f262cec1e6958d08260ce49d089fc9dc31f845938ab714f628e4aa583c9178e35fc77087cf0f9a27f44fd866f158224fc459874923820e62862d5e3164d376e03a80770a2219dc0af8dda9fdf0054b234a2f81fa0e1c30c8a2e9ea717fc6204f2f8c3e347a745c67b020934fe2388d3f065e232c4d28979187249b42da4d3f88e20db41b580d7043234fa103c207008531062ce8c410be5388e2cb86750c22373e00785c4956332845588de29b5b00740914ab1956216d2636c6050b3a32ac620c5ef20c619225efcc6d1ba121a643a886910f12ac60ca867290d342e495746498cae4ce432f45ad97ca1924a0045138822561432c44df81ce2f7a05fc11501be45ba05bc4df016e02fc9008b7c89bf508c05bc0bf09be480405b44ed971a575457e44e996c22ff4571428f8cfe4bda05bc28f0ec602dc2c0882b13ba36a47d894a688874abc43c40b7851e02dcb3c87950ec6110c32c86570ac613a4883851288870a3c05b96790f2a137c05f87630cc219fc3418685088642e46e744e9a9be4b1c06580752682128c28e44d787fa36b205bc797051e1e5426f80bf0ec602dc27484d71056276c5e684ed0a27529c6d490c7275a535c94444edaa9e441cb1191e7012a13b4592885906d20d9c87090c5052113a605b879709be2f941f682370cfe198414780bf0ec6144c221d53f1b52529c86383391056276c5e689e3181a2774015967f12aa110c2748583275913a65a78b47188213a2289cbe51e022ac4b4040b7851e1e5426f80bf0ec602dcaa7865902b63cbc26b8dd5294e20b44ee893f25ae3fba26bcab109ae2162274cb4f14d62a9c7288b46816f137c342868317ca19fc330828f0f2a02fc3b18869013202541768dcf2a7e36a496b882d13ba3484a5384e9290a144c1e1884f2cba02da274cb0926ee2c2a05bc82d13ce22a421b960d13c630344ee893f1a42276c6d48d930fd60634274963907320e6c2d680b7054a06c45a78b472302)))) (q (q (q (ReplayFast.packedGroup 6 0x369a035cc7d169643b4350880316b618b403549d3802a006400b89d280d72dfc43f806b078611d454b8a1914b6081457c406b8712211441f876316ee2ce4a6b83fd0f4222944c7866100d5200e63e8b4b0d422d6c1998fdb10062a4c52b83fd2571200e1e18802acb7005c4f54fbb9c420d5c1108fbaaca72d94a6f8b9eac470f0c1998d8314a62b3a975d2650e7e177a63ec201171e2a6463e96230cf208045968b6316a6160c5c78ce7173a3ebc3f092eaac8f18740f28700a38722cc8e18890ac470804a11560781ce16ca862c4132189550e1ec954299b3165c66c43d38f9e0f4a72ac7731ca94dfe00d937e97e30cc45f8475586961d52aa9c67f2aa554062589500a9571dc4a5554fb8e4653ea9f9c38327e54e8e2c293a2829f0cdc0a7541b8fe61c748d18d2f10ea1b54a0d4cd199a256ce76c8850aad31fcc441956190ea1c74362887703b2506ea3e9296a08b0dec08b8115283506663e5819895631dec55840c1a08a0302773c4091dcd336666c85c4a6a3180c9a84e5782f6395a016c03b005947c605191f0a67b2f5c99e537fa6fe06027f4d6431fd134c63b58d30a0bf125c82f518b8052462a3aac8230ea90e9e1a183a6aaa7554c990554f8032541aa36c72128d94ef686093bcaa730afc9c253b383524eca9afc24d26bd287e3bb8a1e800b0d3c00242518e2e0942250d4a30941546e3b596069e8301dc7a055018e3e546a4dfc1d9137d53ee41095009bff0d246ff53f38b2a4fca97ec77b25f94cce00f9332a6771b2c99d5463866236e20a7c589029d3c0e4128f02982f1a0460b53678ff64d9a789cf1301193c1e2d18f06a8bf17ecab453cda79a1042a05c1d92a713f0e1a28fc2a6f3166c9bc530b8b2a4c2a9fbc5d127ed4ca62cb9328a6730e4cab053218cfe588a98bc8212641179e2b285e6a5131b04a05518d81324c5a23ec5c308f945f61d595b2a057114c8be4dc3916a22cc5dc8251112136c605080a3087931f61008b7c95331c2c5c342518fca09443a24a158fca004c3a249e18fc62ee24d6c70b231a370a145d2d71199080605b8201135a285447c8a990b3a0a2cb2886db1b62310441c933917ca213c63e8b791dc2278411b834706d536c62ce86090be6210c32480670aae0fd427c428b840223e41458b2498fb167439184110a3238a434292888517080450a80b711f226b454c828b188218348158b7726723b7c3308be504d20b2c5bc92d70fc21c2c3b28bc713fa27fc4d4897d158223344e48c7d1a6a580489694fb167211c461c81f30f9236c48c5502b935a080447c8b808517167447c86090be617bc421883d0c92128c2ab83f5205605041c5914f05160a1432c8be5109e587417594eb0f5e03347144a9996f208044d696472a9e594c59287e1069e2f1c4fe8ac128be1dbca318a9916ed517e3f08b3b222e1d94a2f554f816e596caa79647164a1bb65bc8b5b0fc21bb2b2dd647135a594eb298b769b4f0ccc6d35653a5ae2c94ab08b4b28fe2d6c4fe8583119a1c2c5bc5647935a2e02805c403178e402c6fa55ab968e36ec56b50bf90b206741f850218eca56aa376cbc713fa24d43764da7978e40845ad4a15840242fc100911d287526b6100887f2ca2080405b887f107a26b441f887907f6369c33c88530782591c1c48a151649591e96b8b5b16962c3c5f88adc935b21d4434887925661fec4d656398ede1dc457755fdabaa2c02afcd5d515ed57d6acd85318a6219ca5f8c0e517e157ae30f88469ca71dc41268e5310cd211e1c48846abc7100caf55593926e33ac139554f8c42553a7ecd46b10f91bb66dd8adc840353f410086ed2bea1674970848717122e445978d7f973e4bcc7ec89f08ddb08045aa8b650b062e445c4870b165e1bb45cf8fb92a2d1bb61008b9117122d5459794fd016e220c41e861f2bc62b9a100d4fd0dda57d42ce92c90f8e28e45c18ab7169a0f245c591c52a9635fc5e386610cde19b473287bd0f9e27ec208957f1bb622ec49f95932b02196449082ed02b60802afac59d0c0a17cc9708883254d553e1c388429dcf0ce4aa746eda9fa3bac3e38b8316ba160c3768b27067256d477346ed8b062e0c59383c9156e28e4a7e862d0dda220c5c591c52a96218c6bf89fd13f61f343e7866f127e227445d88ef1242431649a83391dd223341cc908705a6095497346ed970653f405b8847164e431419c95b507120e1456f8b1117fa24d437655eb87920cccaa141c9839207a2773c61b0c3e3b9c59d55e3a3920fec19c85830e1648c2addc70b126624dc49a8955181a27f42c6858f2c1e34e47718bbe81030f44040839aab571dbc59d558f867245c4aea49ad8b3a18244d581d103aa26b432f5021a04227f2aadc8cd05ad553eafc82d6aa870394a9fd0ef05ad548e19c89551266497aa6fc58328d334447d789faa75b3ee46884dcf818a066c0814cd78c1a49da604c32f103a30241b642c98e1611c4a2940b7816e0b2466b85971b4a19fc41a8dce99af0b249d69201059202dc9d68ead0fae21243b1862d28d21e4c66b94df16f153d64b284cca9bf537c5bb5469816e0b249d6887f29ea21e496b83fb10a60f048e38a1515da4b4c5034a15942a3496a348d252bcd542e1139354a67b4cf441087b6a9eb0b2405b93ad298721fc98f8da6a75b02dc16488f9275a02dca7a94c30f26) (ReplayFast.packedGroup 6 0x1dbc6e4457f8cae15ac341857ea5874f1c84f89fd158210ac6d48b7725865132b51c4f508ae4aaa6e4cb83170a26d46e456a1a90210ac3dd8b8d222e2bf2b4fc8590a864e32b4ec3fb0f4d36ae0728daaad3724d49ac55e1abc25a5e42c850d27193da6019859d1ed20d0c36d8827141e38cca59961502f64c7464c86cd002a169c15e921d2d2b485428887b4ad270ba412056918b3a17bc8318656acff38bc688563586120a627b4d4c3006658d47b494fcacd31824a08c79310793da696d80330b3a3da441187230e4a50443048f7902f6595c90e8e9d07720af43668428acaf213c9c68511246d50460198f690e4a1c8c2ce80550902504441c8f7902f632642be924f2cd217d42f7921d03ae0af486054118e4a1c8c411859d2cae05ec64c857d2cd2487474e83b9060602ac3669411052159a642783212719595e7bc8043012220d49db4f698b3a209c1a4955b106a20e43048055060a0c0c11f9533064e1ecc28b8f69053158d6a7e83890c1a167442187932ab638a450787251ef204740bd85f5193212daaadc59d06920d2c7bc82832c6a3902a28c40911b538d671a88629b335a44a9948db9b32218a038c8db1b1500ce019882900d659fca288071284d549619e889680e30f9c03854518066509ca61882900d65144b3f54c39dc22de2a40cb8317162be43b89480a8a30f9c1a1969328a1505e9779214a63b05ec4108e9d263a197a7e3c1172045046e077811b01a900ce414806b2cfe00cca6190c51f8e41ee6ef8017184256fa7e3c0332cfe20a403594c3218a59a46ef955b2cd900ce414806b2cfe00cc391872529fa38ce1a183e72cae510479e80912d2d00ce414806b2cfe0d0c0198fc7105201acb3f8033046608d41054033905201acb3f83432d2a41ec019836b06e20e1c6e783bd1a1e0adc15e84291c66025c047880901e6505a019d2150a2238cca5985a502f6197c01982c6a0f720a4035834320f608ec93882e92a5e0eda83dc82900d60d0c1c282371c6652cc987907b00661b7c1638f3f263b144490a507b82f616941a1873d2c22197c1d28511263938ce2d185191c6641ecad3952525795a561a183e72d2a28441b583871b9e209c5078cf50b4a5a66a449697811e10a2b4ac3432d2608eca978f3cad2708dcb2b49d7a46e275ab48c64d07755a3e8b582c2ad1b101418f843aa9cb1254a72568b880a4602016c331005a37bab44c6d1083e21e2b43c3311b055a1667e9274acff2c3c5bb8b5b16f22d2cb3f8b812d0a27f4204947ead0b1c2cb41c5832c315a068948a96a08b0cc42049044acff53f4414806b2ce321fc96d5669a18a377cb29d2ad26cf107cadf4eaf9d5e56fc7f78ddfa6ce0d2c0bd8ddeab7f05e4a0f955a9d5f1074610841f00323abaaadc0950da251ccb34552d8c4249de3c99276a8e7146416053678ff60af49b3872328d314643dc50c58d9e00c428b87f91856528ca964f6d86963cfc8b591cd01a93c7e43087d72c2537be19884092ab5283e3918a0e9b4f02540bc86590cbe14ec7ac84830d3e0ef40d48e571ad6147400f82c29ad7146415f808e99e333c447c943499e333c486988f9172133c647c93dd04021aec6b586a10c5a160c6d3881b0e162e245c58ab714720f2467884031a2219b433789fd13f624fc1e888b311c624648624da79ad6160c10086bb0d424eb49ea4d6b91f23be2182c29b052e0c1413346ed8c8a56b45f2406b96fa01ac5bc4081a10e3ba2035d4d716f22c940358b4b1bde080435080811e3e2c2c5b38d1113fa24d4aea8af31ad61bb46d394729e3f01ac5a58def04021a8478f8f6d17013c7e0358201169637bc3508b810dda0ce46d396529bdf020443f9651161d31f61c28f1e98132b7c5facdd9153337bc6dd408184021a8404048a7994232544aa88a718110a2e46780e881032dfc0408b5b0b060ce475c849116710206abb8b5b161e000c310858317ea2b72035c06b18fa020435d8b2d16a62d8c2c18b8f0d422a64a348b9c81032df4035cc7d0d4201ac35d828b1036020459487150e2e23e45978b31163e2a7c5108a630fc221844fe89fb125232548e1c3d9159a36143e7853523850d6e385881916ba397459d408191f2206c35d86b90d7a1a84316808106b628f455d929d17262e4417695bf19e22194336866f13f624fc1e894d31176248416954df98be1e821adc70b0c5a1a8435d8081171634444fe89fb1252325449f87170e2a1c2c40d834f1712552c55b8a7b14722a141e783df07a219b48e1402d805a46ca145cc7d00d61aec350828b169e2d7c59494df17250a2e63e806b0d761a841ad946505155976b0c89fc85172cc41a787e110c20a2c4fe435b80d623e41ad56538b0623c44aa88f313f61e84b2e435b98fa01ac35d86a106b516260898ad486b70ccc31680812ca62aac5b38a2d14de2d946788403078619b43378d1113fa27ec49488cd127e16242c385ab07a20e641ad88b703ea225ab35cd8315d1594e2c1965328d2440ab2ecd111689596e6c18ade81030ccc5538a2916ae2d541e18cf10806344429a89fb127e0202035c06b16f2535e3858b7680d701ac5bc52b9988a261a102c0150032596a035cc7d00d61a845908b1f164e2a7c5108a630409200e44b87c1116d01ae5a5806b1005369e31080510f263e3c36f81d7039a3c62401cb810fc2)) (q (ReplayFast.packedGroup 6 0x33c620f841d18420064a384bb1870e30d2140c79307124a8a11cc03304721adc100859d0c0a4b8474782810686209c22d8bb1000637bc1a188270db64c74a594bb180661adc10083430b3a4b84302969120c619dc33d8bb10cbe48540bd95d9046a0112140c03304721adc1008e8f0b3a18142f992e11df24c2414084a70946509c084859d216e52cca5b9615069605ec08e8e5706620fecb1d837b078224cc690873dad0e0c82140c03304721adc1008e8f284e00cc11c86b70402167497090630cbe05ec302969117620a0474790b72bf908e6019823919e10c8686f8ae6847300cc11c83211a921cf46b58defad423dba6b5c8850cf20f9c42a473d80663a3c1a1873d0e4a1c8ca59817b263a1ae435e954f0b4e0c34b4a963a8e7b51f4a97873d261e10a45d885a51ad64f9a6a4c321047200cc8a483e7242a458473286770a2248dc977828329650c8611c80330642186c001473da8fa54bc2148bb10d7a1cf211cc033047226fe7479426847300cc190823929c235241fd8e8f1df2487c88193dd0b065abc4df8def28f926fe35091030852025c40489bf17620adc3d98def8e121f1c6f754e184720fec19080330c5a5aec7698f5329c257d63e39486a43f2e445cf8b1916024bcc198824d11b53d4e5ab8b6716362ba41ec8bf09da72d945248b9f158e2c645738ed324c60f5c1ea8933194257d47a94d498c3601441c496770852026490f423980660c8411c96bb1df2352417693d527ba160cb598da92d7a437c2048113295227f44fd897d126a2624466801119e6498c05682250bbe446c19d929f15362ee424a8892ad7b2c64b2e9396ad6708e401983212d764f54a7083c11a920af4742921d2bf926de4db925ea9c34f7477c8ed321be10245f88a808473352404a8099064200cca708ef9243e458488193dd0b065abc3508239284d5abe8b08d1113fa24d43e38b83147229ec55b802d162108e615e961104723a141db8e41296508e6b0882bd04722ec4a768bd72d7908e6b088411183e024411c87251f02584a90fc61b0f260144af58389243e1bec5d054e19d1e00ca6a4c03306425accb5d8d49284d3b4e2048ed29a9300cc19096b32d763524aa786b90a2e5844a70851700661ae439196aead670c840198e8f2d7e0994a138d492a9e1ae4b0896b306923a1415f87250472085ab59c6b929661c8cb5956bf8066186c93b56bda16e0242b5dc61b110a19e442a83eb271a15dc8344d498d7a56fa381c34b1a9108e611c8702ad731024198824d0fc2236ab3fcb5d16762e0c9be8af8a92b52545c251498686343c1db817302f649c4aec4def96ba28e453d8ab71622160c6f74eab96ca2d545c48b4316322c047558ae699bb0d6c66e86589da72d945aa8b191cf32fc4573435b811a0ae41578ed301210c860198cf1006639e435e86b90d4218b419086610c8e19e4aa78ef92292440cb3f835b0782597e1a1963a86430c84b2f56b78c3e466c90bc79910790c8673c86a100663a3c3168ef92292440c1ad93dd0b0634444fe89891bb2437c1c3861f06861af450784811a3e1bbc378884317421e641448321242d0d6e77c8d1127ba27f42c18a81066223341ad90d2acbf509cb2f8032ad6b2494710565f910a597c42a56b38a325abe2088e9daa662ec273cd6b300663a3ca138e9d0b461694a598e790b4e54e273cc5a50b4639e274ec62d1df2452485b96b5069605ecb08808d104e0fec3308e9d263a0f04b5780d701aa042442689f3126a1e9c54056b5a9661c8c28c84110cee12143d88a332cfa12ea73cc821283e195473c56b380663a3c3168ef92292399404b8095101200cc7478f472b7e5acc4df8dc10cee19ec5d890b7056e52cc90e8e57242a041a4dfcf4702f21964a9c89bead6700cc74795bf1e8e18b477c9149012e0254404861f222a19846e08bb1216e0adca59921d1cae03bc1e080d72d5d44560e5809728f2445437f514997222e243b29148ad5f2a04b38c33123e945268a48b90ab7f3d1c0bc9611283e023a7a3c095012e51ca747c88525b500ce019859d1d1e1b2c10096710c123d1c2f984a7254e21fcadf96b1218159c60198e8f0d960804b3896af00663a3c36582012ce256fc2ce89ab2d63377ca1355bf812e301420f95bf2cf15abe8629426ad5b025c6d34be194822a0c55f8be0ad5728e453d8ab717c1010602280410bf157f65eb94b289833acc16a8df509820e62afcd5f916494d86afe8b2e86cf16741a18827216e01140bd931d0d9a4d8400a80d506ce58eeb1d83bca16f0d2485b56a981ca04e227bc4f709ea14f42bd54c3870e1e644214e8f9d1e530ab53c38721953da60d388589d1f3da410086a100663a3c304800325ae462c5c08d1113fa24a492dcb2516962b7458783c31b05462e3c98cd69d1f3da410086a123162c945bc8b4b146a2acc5bb8b8115ba2ce468884030e161d9419c8e8f13fa496cb5393aca87f1c2c39c8463287d5a9e9ba893523d9462e7b482010d4200cc1c490cb0ec609a4b53834f17021d8c5928b79169629dc5bb8b391a22100c385925b08e227f412987cb275a26a48c58738ad4f2e045928b79146a2acc5bb8b39161e3444201870b24b639dc4fe89fb1d1e122c49a893f18d95a9680d93b6ac7358e457d878916794b5632f92d50cb13da67b4943a9b9310ac5c18b3b0812) (ReplayFast.packedGroup 6 0x8047478c0b1be239bc00a4df19b4e1fdcaa74da79d4a29c2605cf47288a023a157c17b055e02323aac0751ead1a168e98b0e8c97412c431457d89061a7c16181ab2439090628b824089030d24a23803284831fd4615423d85660ef2100c201289600cc12088210e3a1a1411e817b055f598c7224241855e509c019864b0f1a1e3c2408349003e006c15782bf0afa16749518179077a54e43a9821705d24c3c120457d869200cc2be93168c9708042408349055e00cc2d6857d284e00cc2d6817906920fec15f83bd0f6e0f044448033107a167400f8511242a54e43eb864b096a188498e464b8eba30a4121864b10c627f449a837922920cc496e457d9cd2369a240c2af0afa509c15787550b4616942ce808f09011d56019878d055e0804605817902f60ecc5eb8754981700cc3c682af0402197c32c853b0a321a7ca3e81a91cae023c3aac041254515f61578201006616b42be93d70eaa168c2d280428eab05e40198e692d5a197c22c87548afb05e47a3808f0b4a15f22d6cdef1a52309c3ad457d806639a432c865f1eb214ec28c869f008606a41a5963b1cad0abe019857d040200cc96582af003e0d24a238e290b5a39046f8878f0f1a015c25a88010ec205e40ea81cb041a0ef41f583e7271a0414341865b181630ca6f8c20100660abc1a494470b5a39043ad8d2902f237c2720c315100d37c60198201055e0d24a2385ad07f6090c12d820d077a0f041f393330c972c6c3258b028b5b4cfc2d68858855f4b2c15785a32d310abe9658df1104e0ec432f8e4129761164157831506221d82720c3af1c821ecc04785a69be3010c2d188270762197c720845927ad010e02180450eb9301e32b865902f237bc22c8044978312bc5e04685a32a00ca240c5a3006652240228a7125de53a49514201806608042ce86850902584495e84a1180e3d2c6f84c07806608042ce84812c22128495e8685180e37c6946848329764f6c230853b0d3e46ecaa282c2980f58442ce95bf1cde15fe00c80170081120601982010d0a1674341938d090212cc2f785f90c121174250857e89031a0c2ce84810e3a3914250448197ca1a0c2ce83091c5239141a4875509024f6ca56904727ad1a162ce808d0cb21204250c71f0e420102240c82706924f6ca6742018066080424088230e3e1c84049817b2c2202348b58be48903080404c8097006612043c684a91aca15746f886852c22128400f8c291ae24d1a250d4a3257a1282342cdf10cc200cc1008099012e12043c68d650fae08e41218d4909521a145f28c0703d653b461488270cbe503c197834b1e321284231945116ae2d9c5748de3022646d26f8c2010066026404b84810f1a35943fa8239048612a40468df101263c6c61483c12752352ca1353a9a78e4cce9808b770f76102457e864b864a0b92240c201006612047a594270aff00cc7a58099012e1a0c5f2848529da209c1a4834b0eaa59f425784e70afd12061008df1090200cc100864b284d37c604c80970b46139c32b4481840212046f893a90abe5a7a8a4c331162137c60468201012600cc6148df107ce45226f8c20109024ccc2b18df0a667080404b808d0066192c0498129266630a402b87611e360fac0f58105181621429f3cb57168a2c6c5818ae91d3e2e2a999c033040212046a487591be31574b4f464b811a1fd420896130125080601982012c224654100961100664ccc9f3878d27fa4f5c25287552976209c60f864b1be2201a9fed6112b7e39bc00c8017008a4bba9f3c201284e584401995bf1cde006495153d78eba1d641898806a6670804a139611006656fc20892a30f1a4bbc0229317ac261fdc00b52efa7ae2002951c4b510021fdcac14201806608042bec71d047a1a0c7229194847b00cc046919484030804019857d17ca0c24a7688270eaa08f43c690e9894a4cca11ec57d061200cc5f294ed104e1d541a486850d063914100938d2292041402b8485047a411c22c82c10cbe0254a0781eb10a6302e41a815118165252823cbe529da0c24230864d183a0abe40391f2847b15f4184803317ca53b44138755040208f4341938d25de0b0415790472b721d6a823c2af28e936663ed8b5099bb411c5c0457d840200cc04692a30afa1e3487488250b4652ec60f880706b64c5c1db83e91e0a090260fc75b04be08349fe936e8afb00cc951808d0afa307c41285a3096a1204a5d8281100e337432a969e85031d84400820d27f90806019878f04020a04410871f0e421c746cc8683296215ec7228045007e13ca6ccc08d0cae5354022803f0aae13ca140c20100661e3c1408be529da209c1848755094a4bbc3ae825d05810c26341938d17ca0adc6cc4281806608043c7808d254643a441285a32976096c3ad8807012a0d6c18495ed076e0a041e0931d96962e045ad8b0f15ba10245f850e9904e195c32c90e90ea94a8e60f88252842144442c942d0cb5307e4138c1f10b1080601982010e3a4654722868301194656390871f23290806019878f25462f94a76882706920d2c1008e4128754bbe5f284590c9a1d6460e8806a5471e3c0468d6b0b46195c32c90e988b205e46f7c75d25421d626b5c78f096a30a41004d498ac6157c3ac4c078d064e3460342398eb6159c3ae4201896a010c3ae4033806608e435d82011d1e220c43a91c921d2))) (q (q (ReplayFast.packedGroup 6 0x1b4400c528d87b259c2939cbbf24c931a62cb8c68a407101c8c0918298d31b3c3fc85171e9e197c3918c68a3930ff499251b5a0fa11d499251a1803a007c1a68f62a2df5a949509634a08f03c42e54021804237164418d2590fe53f2175c6150005008601082ea98fb1b3c368954e804340bcb448ddf004247240189006804340bc2cb90b71bbe5a24692919f1efe0fec8b7887521421f5c3fc917d253a00544e689d3003226ac849802102261dbc9318937127230344798ef285d740bc2cb8da518fa371443c8875016e0fec3fd883d084218440e8865f0cb251ec5bf87ad0cc20fcc8d0831905d60864ac492d713e624a48238b0ea3434684ac5894aa3431bd45874dc59b4a1aec5bf86bb21d931f66e28da51a4a40bc63e8dd3016e1b3c36884bb236a21dc3fd954e9d5f4ab43e38eae9a4b40bc6928ddf25b65a248d080312a9d46866ef9689234221d48b7c6bb22dd46863fc8cf0a2df1b3c8034d259b4a40bc90191a11b4a4b448b783fb259255dc69251a19b4a371481791a1240537167fa86cb10ea17fc6e28c40a40721e443b80310da21fec956929d20fa45a499251a18b2e40bc36d92030c2a20f405b86d110e6108418691a10b8a17245d994b8a40751ac25d902f0b2e1e6441e91b510ea4f343fd954908424b3cb30951f03a216fca7d51b58b2e1b6c368887308420c348d091b5237f44243da51b59466547404851a18c8a1ed28cfc619233545f61c29620a29b3694a0e4f599eb22074218445f884221cc0e8865f08be4b5288ad5e71651411e1ec8354a05f3694a134f7f8c2a50427b6c5972af2479a7b2c6cf1a593d66248824d022646fc98d4f578fee480a7a9c4b51bdd3c6e442883c9da7352422c8dee9d17168c28c92cc9c8b20fc3758842859f197c32b819f059d082e019820104161b4420f96890e074ffc6b5420b840200cc10586cb0d9e1c0c3c68eab1d163912755c01f002e12d43ff8f7e9c8b080410580330d9e3914755464b8c962c42755c0191d4b406c7f78045211a4f62381c20104161b3c0198c1f0e063a2e00a8e45883a377c9cc8d6b90fe509a52ac38714a9307e3908349002e30843ff8c1e8e07080410586cf006635ac43f87031c5f10749cc4d6b8402082c36780332d621c0e00c8fef00861eec8a6457d8ffe02442528f1c84170904100803319fe15f43818d6b0416005a6b5c033048215f41008cff1ad61c7c3a5914d01263ab4a0e4d6b848215f4019820119fe35ac00c92971fde1fcc9ec4d6b840200cc3fe94a301262f0475692bc8afb00cc1008cff003616940bd808d002a197c3fe85170a123ab42be4cff883a4c52381c703002e00cc100820b8ffa3ab41054a0d94f210d2381c20100661c0c38f914d0122024c3dd8fee8e07010c32885ad262a0062328c7fd095e1d62120c201006655a444186bb239234b4747841d1842527a100c0330402090438f87210e3a19440bc81d90c8d050641084ab0c125a8c2fa88430282014a328c6510066090438e943a8ca3080435c80330482208c8ca817b002a58ec01982410e3a509c4428679271a30cc91b4647812a023c1a58c5c861338bc43042818aca15a43ac4241840200cc12092cb0612007c1a494471c521944745809503b2507c4038c1f233e0a02184c7032596080418485a30b3a3a3c7b243098e064b2c12082010c8e05e40ec808f141a0c2467f4a0d8e06080412086470d7a50ea323c033104e4b2c1008d6b0c8e3a3c96d86df106a556a323c03304024b2c41394bb299a283436f93db2a0255143238c1d07762f94722938c8c8f4b2c32395e0941b221433c8a0d271a45f4722c50d0cb935ae0218d6b1bde221433c8459141a45f432e4703848208040198703104a168c2ce86511c8a3a2c04a81d9077e507c106880723413a2e00b82b9077e16b418a878d096a3dfa722c7030b3a16942d18241040252247458f648e0700cc99a80331cd209041008703284e39bcaa781791c8a023c28c87b1001e1d445194e8b8d7a553a6b5c6df27b637ba381c7030482080401994271ad61b7c6f785ad2c2a4f6a6b5d4270e0600cc734820102f2391402185190f621f5c6b54e4583ae07647b64d6b8d421464857866116fe35ac6f8d5f5109935ae4f68c8d10c22e0262ed68f077d1c0e019824104021af46f785ad18ba509c3fb82bd0f721c0c28c804498bb1af4a5f801500851ba637486ef10792946185830f0eb50906100803301324e042b285690eb21e3c1209273104d090604c8097104a528c3288a5084170904a1342018066082c38e820098172d749318ade937f2d9c58d926315d1082e019820b18ba0802325cb4d2292596a105c20b040326fc1004481a05e2e2a105c0331816006c00f84810f1a4cd42ce84b50416005c3fb8800841700cc1008c0b09024cd42ce878d0f1e3a3c6f882bf0692007c00d8179077a0f04a9c87531ad6085c1f1820a890300cc1008e8f181637c415f8349090216742d68179077a0f04a9c87d7282e00cc2d681cb03aa0fec00f801b0c5a35ac7228e8b15021f1c5c5864b15f13a2e5808b1917123dc41988a069c8b096c78c82171da608647a9886313fa24a47108a809ad7072c0ea83fb006635ac02b8e450c3e445474581509c8b3aac3e38b4d16ba2c445f88ade9be356fc98b44818902302e1008e8f1816168ca5a4c0b8066) (ReplayFast.packedGroup 6 0x30344b284911dca438c6c484c5221a02ec08b88190a962a72108c86d10e219fc36885971bbe50a485b92a11322209c74487b5245219720a5c2110582165c0a586750cae418ca2f814b19b20084a2d814b19b20b04a1893af0582052c15c94bd06b62e345208abf16c22b8c3b98ba713c6276c6068bcd19a6110e24881131b3a43ac7798819103a163c3f1874717fa101c5df42b982960ae4160835b171a290455f8b61167e2c543b98ba707b20cc44ee89e313b61fac6908c0d179a334c06b821f227a184c2748ae31caa044c86e87e321d649ca1adc7bd0573052c66c82c12861052e0a5802116f9052ea7c82c10b2e084432b90630cb20d6ca1380210b2e084432b82c10296442415c414b8422052c2cb86590cae0b04046817909ce3db4914943309ce0edc9c68509253a4efc4e980172b910d6eadb96908297026410882c10042052c446844310e9052e04c85970422195c75d80950cb20b0401091e926424bdc0cd80c5083a0d6c78281010c02052c0a4841d012a02646d48795174620ac4f18c0d10fa45bcb3f87bb0941140e4cb950913a112865c68b61167e4df457e4457947a2aec9a18b90842353e410886d105821474a039497284d0ae63a78ba3290620ac65c89e3181a5424a374211a9f2509c01082c10a06128441185e70a3a115c39382b9076e0f0410892330a462e8c36586bb0d9e1a842cb85a91e0a3f5c4369483247220ac18c89e313b6279c4b28cd311524c049ef96290662281476e843d0fd6035c83b818d0b9218a409580eb11aa22741148b768a3b0b0401086bb0d96165c8f380d7284e1474a4145e78da21b3c95080170e4d14763a78ba3105627744f18d21181a4914a3744a180420b0425085038da21b3c365940b083a308475f929d277e0054ae489d28943509c250940702e6404c91b8597104e4e2c7b644a1a84e0b0436586cf09761aec0108597104e47a499085030c523db407d92a108c2194c2868c1d00f10b0616084a10a3a1b2c2f38675196d179e9ff871d0b2e2f2432c966103a2003c2d6451d8fe61c743658cff1e9e30149de44a1a9f2509c16086cb0b2e19642f3865722124bdc0e7920f199212c402284a11c520d1428e45e7858219242f386cb0b2e190c3fe82af094253e432c8c0702f2307a321c6cb19fe00842cb8c051d6a4dbc33f86428c931b2c2cb954d188e517c06581cf096612c461680450c92308478045e7a9f20b0436585970cae196488485e70e961d44ade91068e971b2c76445e78b2e1b2c32c8657004233fc046817909ce01043a580170ffa3ad2160c5970bce0b0433a86bb188e2f2420893ff03a212d4694908c8583179c16085971b4e4ffc9e6954927fe598465bc7f310ea008465b4eab9dda42326d3c6cf0da23aac2f3871d0fe63714010914d096a00746d3514daa0637ba2f3cf5329f2179a85fc7851675179e01085e70582165c32b91090e9e1474a1350338ef62e1a73dc779171114762cb8657221219648f4828f217e031404b80770a3a007c38f8e7a9ea73364a134ec9acc221f266cc8811b49179ea7c85e70d9e1b447558ec90e3e3d4c36886cf26de005466c89d49ea7008416086cf1d921c7c25a85e70ffe1d7c121825d2906529c6b7883313b62f347684ec98bce1b4436782c10b2e3d4c6f78ed308a2555c8f494268bcf53e436786d11d56179c7644cd98d9e1b44436914c8bcf1b3c3688eab0d760b0401085e70e3e003c66c8091247a479a2f3d42705820084aa995030b2e179c22884592aae47a2160c2c10e3a1fcc6ef8dc51e9e4ffc20f92969b8b1b3c3689296978303dc95a42c18582003c1608dc519fe165c5e08675188e195c046817909ce1d2ca134bc1978253e40108dc519fe0b042cb8659011a05e43a58eb50ffa3aaca4d474b9eda209c3a5943310f93db61a489909783371467f80210b2e1c7c5e080192d1205e465b86589b8b0b0400786d10d9e3aac6e28ec9a54252ba6e2c0210da21b3c75586bb0b2e10749cc8cb71b8a02440bd8f6d247a17126e2c0210d7610749cc8cb705821e6c7ba871f2ada1164b4f888c996f19fc44642c18b2e32dc6e28cff2a9244241604dc5996e1b3c3689013183e52646f7871f257a48dc048936f10da214481946438cae023432146518e3e194265bccb719fe165ca13867f0cb2195c046817909ce3714321cd490e42190a6e2cc1f1ad74f647f74cb79ad632dc9904d6b80421b3c3688c1f0d76223476487ff2542527265bc0210d7618a4a13867f0d9e1b4460f86bb0b2e17340788cb71d9221cc8d24cb79eea21b49b780910e3e3b4cb4f4021996e1854010878d1b8a20f265bc0210b2e35ac3658c31249612cc25892cb0c921fcc5f793ff019a32dc212955c8c93192428e92d500ea4b1a965c0210d96492c25884b30bfe165c99a92cb055e3de26b5c0210b2e35ac38e87f325964bbc36786d125a24a5ca4c95450f654bbe3f9871d27fe40bc9e684b5211a1d64a36831123e54b466b592cb0042165c5f787f30e3a1b3c3688a691d564a5c2e69557018e54a2965c0210b2e2fbc3f9871d216e377c1a58c6914e24a84a394f538d9e1b447a942c18e3e194416052bd8cfa48cc0078deea34b54348d24ec99d924dba95ac343084e0f8c17083bca05f1ff47ec4d6b9ad640ba951cb0117122cbc95a8b18a2e745cc27b52a18d9e)) (q (ReplayFast.packedGroup 6 0x36ec56744d1816e165c33f86591746185c9378fe90be6035c8b987eb00a255c20bec597029619fc32c82b1029211eca48817c85731924588417d80f213a40be4211829211ec23b8abb0b2e32dc9ff871d0fe62f24a2b85ad228220020a5cabb0562052423b814b0da21b3cad18c7c82970084365814915760ac423b814b0da21b3c2cb867f04220ae4268838f1356172427284ef10da1fec8b78855253a0f048da44ef88ee2e8c277955d13b113be96b882b13b62f34ad093bf139a47245fe44d1801e0ac215cc67f02922aec23b814b0da21b3c365861710a2003c43691732aba00fa0a5c6d10d9e1c743f988011b8a29c4268814a85632aec0a480210b2e155c2be866126da19f433f8cb70a3a2ea4158801d01ee172c2fe84ef1746264415c87f9059d0ae62bd84bd0571264611b8e19078251544ee89db192a2f34a6544ef8b2e377c3218e56856314742ab8abb0292165c15885fd1e0e1b6ca7542b1829214745d48abb0aae15f465b867f0cfa4db40108597132202dc5c6857b05622f2c60587d7197213bc2df8d7899732e8c24394231056278c6068cb89af328cc27982b9011e08dc3928345056a0dbc13f8216997331a486994d70e8531a65c48d3b17210ac604a8e8b097a0ac415c49918cfe2aec6ef864320f64d9c4c84c5b8c864d9c00a451d8afa2aec2ab851d004232dc33f86611746566262bd61f16fd307e5938a851711302e9b696172aa9301e5b28ae729de2c625e5c01713234ab400c94188a3b2aec2ab857d132219fc321851c971b025c28b92cc94fb2c9c5c483cf2b51264655d867f0c8b00842e9c7fb1d6915f62ab8abb0042165c5e484110cae1964288857d1ece547403c85d30c8a4bdcb30808f27fe1c941a28235056a085c121960b28ee1f5c5bb8b7d1362115a322c179200d174e04a8ddf02f915f62ab85d30291155e5e585570c8a4db455d95ad18f9155e6038bcb0d962aec0a485970afa29f4b218f672a3a479caab85190a22155c4c880790da21b3c55d814900420ae4a8382b181220ac439283452a7929f6603859700422f2c5c694228afb2aec38e87f31b8a301c55d87f30e3a052401085970b8a479c5f79557018e1464048857d041e29f2603cbcb0da21b3c55d8ddf1d5d2f2e55d80210b2e19fc8f482112aae1444b058b7d171b2c94a848b0e8423084496d4abb9ea650ea54ec67f2c1529762af845925a9174e2cb94930ba5274620e96369357474442c44d389a60a520a5c14b1af1264622c8f728afb1e4412e857d0e421d6a3cbcb970e1a2e223a5c4a508c11926ada8c0a89cf1de4588432b9daa216215cc79700a613ca147c0171ad5052e38f872101210526010814902963364a11414b80422df40a4c5970296052433a82b90822311c1478177011e1b6c15c81490b2e052c33a8bc90cae14442bc8c47051e071c37f86130822456a160cb1d164e397c590428f857205242cb8675051e0b040a5428f8292052c33a85971792377cb36828e859f40942cb80990a2e0b3c04987b51c7e03dc856956285831044aa492f6851f0ae40a590a11bbe190c274965282930ae40a582c10b2e139c0a486490e96274452e828f012e179c330876d10560cac4ee428f82960ae416085970db60a3c0108991135529760a582b90b2e1b6c1478b7e93a3052c15c82c10b2e1b6c147845693232234959428f8b2e19fc289828e8e9743b43a5474f82ee197a3a5c02102960ae40a48b7f0b2e19fc20895490e9d19260a484e702960ae485083e300ee0d0cb04841f0c8613a475746438ff2145c6158c688bcf104432c84b7039e32022e9c597220914265ad8e5f16ed052616085090292115c3b696750a122dfc0a4c2c1057202dc0a585970cfe196432b828f0a2205b4289817700f21c9442c83c105ce0ba4884882723ce1714197820f0202052483f8295238d14260a582b9214213a427385090ff214769b390068a13052c15c90a109d2140e0108eb489d319fc5e544e780420ae40a58ddf0ff6025475a828f8b2e19fc14784112a91128632295ac8573008435d82b916f90d6e9b686451f250ae635d82c10572128422b85030ee60d6c3308b7f1056277464a8c5686b71aec365802106b6165c3a782b909420b040a586cf0da2008435d888d08ae140c3b985970db6139c95080151fc9139e0a587fb10ee0c348df44a18d761b4436784a102950d6e35d82b90582052c27384570a061dcc41589dd192a0d6c274866118ae2dfa1adc2b90d961aec160814b09ce115c28186a108c60d6a274c0210d961aec2cb84e90c521712281ca2516862a8c9a18b1c89d3052c16086cb0d9e1b4415c84e70b2e13a42888503097628cc2cb91e72a4e03c407d80792b3a5602281c7fb264a542484944e98b2e174a22bc4571651139e35d86d10d9e12866ef9006857319fc428867f0d763dd401086cb05821a840a5859710da0844250874f08c62e8c8848b792aae576c314882b13ba276c4d38bcd05722ceca1f82190f62208c93e95c685732d6c41589e312ca58a462d82b88943052c10886bb0d961a8416080210942139c3148a5c89cf052c16086a10d961aec43682110942144428c91090cfe165c8f480f101f601e4812850289432ce433f85972aae47a42318b7906b71dcc41589e312ca58a44ee8d2125ae52145ad82b98ee620ac4ed8cd313c6) (ReplayFast.packedGroup 6 0x50c0a2886722de2bf43dd95208aaf01ac6ef93de8a3b0b9c67f8ddf29b1144e5cb87130b8e2e9a1bac76d16f10ac68f583750e8d01ae316885d05da00842e882b109d2144c0358ba309c7160c41589db19a6446c4ee8ca119e62f344f18c0d16f22acc5928b7709c61c2c2ed8ded18c2599a289cddf2875140e173887c89df20cc4f189db181a2f34a72932289d300845a542cd878a10d4166839689cb583455488b5078a10d2270c3c511690ac6270858305ce4c5418687ff19fe2df441789dd05623bbc5bd44e185ce4c5418687ff00422d343dd90a285cf0b9c36786d1200d134600a80171d490fce8468d6a85cf0fcca1d8ddf05ce4b24010803309421c743fd8af706720ff4268928087e750ec173802100660fcc8d1887f16fd134684d894a89431c743c78f5687e70084019871d0ff61b4436786cb06220c342d6908d0f721e3496c438d853a0e82173c0210d960b9c25086a12876377c03582ed08ae0e343b6882b13ba276c1f98ca1179a00f45ad8497092a33cc559932316490e361c68b4689430b9c5d184a105ce13843658b5b00421a8436582ed2876377c035882b13b6334c55984d1179a27746508cf309c700f4b3d8b7889c3008435086cb05da50ec6ef806b1056276c6698ab309a2279c45489e3181a43245af83fd16ba1c2c3a186ed24911346a328a2116522c842ed85dd022a045c8c0871706764dda250d43b1bbe1b2c01082e700d60bb43508b47169e0e365d28b1f14d62a9c51483fd067220cc4ed8bcd19a63e541bd8253022a045c8c0910d0bb61f8c2c6932285cf50ec38e82e7111a51f48d142e796fa20bc17386cb16b650ec4ed8cd30e3a1fec35090c9090e3aaa173c02128760e34173882a871b1c743b187871eae2bc2173d43b0e3a1fec173943b0dda1fec6ef89db179a008458f86cb0e3a1b3c1fe8f950486423414190b5096a1e441c643f393b6334c8648b5a871b2d4c58f8b4d16123efc578435b9b6a16c218cc77916990b3e7688b2485632ddc592870d1f610a5e5f3882e84231e44373420f96f22d2c59c87a116b505f619887ea82ef2d2c6e88b5a82e30d5c575415f940220b20a5ca5d0cbd052620f887c82370974028829481a35a0454d402181a21aec0a48c470c1e0084062913c80432aec2cb80d10d7619d466c841117920084a8295a480432aec06886bb188e052466c85970cea2f2420881710c1e046caa7808f28ae071c9ff86ff09c2034435d8cd90b2e2aec33a8bc926ce05243078c47038e0fcc37f856d0042508c5d181cf02be195c2888411265e42ac0ab882d071a278c4e490250fae587418c8816823703443e1814881a32aec0a480210b2e0ac423d80d1029608445d1817d068e03dc54e8297016e083c167809702ee134432c811b01aa19842de812122e6264402942cf802a3d543fc82cf26d9083e0a482b108f6034455d814b153a19120bec02102920ac40a582111746034423d84771576083c54e817d06b61f5c2509367011e13443928345056a08d410b9449048649fcabe44a1856203440a5817d02922aec23d8a9d041e553a1adc2b101a2052c0be8abb029211dc23d8a9d041e553c047902509a105f655d814908ee083c0b8c0952b45052e0688149056211ec55d85970d961b3c368814b068e03dc00a87fb06b64de47bb80d50ca605c47c9807882971b4436780d102920ac423d8a9d2a9e2aec0a482b108ee1b4436795a281a3128401082b102fa08440688abb02960a5ca118ba30b2e138c3fc801502ee1964330959689c703440be850289430084068817d0ba62aea14bcddf18b508460a4847b1576165c65b93ff0e3a1fcc5e49457042103460be814b003605241588463157600842cb867f0cb2144c7899379220e03440628bef21e617f4272829685cf29443d942119a5216b48a0876082fb0ac455d86cf02961b4400a8ddf0422008436582e702fa2e8ca11882b13b62f3425044cf8f8e2c02250c2b90f8e2dfa0bec6cf0da200543fd81490b2e1c745f78a69018e05f42e442e782920ac455d86cf02961b4400a847b182e4de4250807884232aec367814b0da200543fd8ddf0d96006c1588149004219fc9bc821116fa4b5c5d1867f08c620b44ee8d2110b2003c1e08297161e13941ab80d721e50a5e5d1838f16fa21641e09365060a471c2748e86842305242cb871d17de031c879817d899e138c3ac414b9576052c0be820f8b2e190c5c6417d80420524158814b042211ec23b8abb02fa083c9b3808f09a201cca1182e702020a5a173c597157605241588477041e023c0be936702960844010861725760b9a14bc47b09a202dc5d18597105627744f18c95181a592481287d709de090c62b935b0cc20a5c27285c8852f08c414b44efa4aa2dda14bc38f052d1346a6e947a85cf02dc5d1847b08c6185c60b917300f20144a11883313ba269c64a9649204a1f5c17380d724de198460f870b0e724b4c5428f7085cf20cc4ee8d2125ae0b9c53e8b1085cf20cc4f18c0d13ba269c96b870b2be61ce43f592d3079e3dc2107c17d02920ac423b95a5157505f601081490562052c1088ba308f611dc2318abb0b2e19fc32c817d02f205b404781cf016e01e4392885925ae0f0417382e9104e083c26890ab071e172414985fd238e3a1caac84e9905627744ed8d21179a3acc15c8fcd044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2204a13406b965e0ce4329404180820b9c010803302a61fcc43a871d27fe052c105806b231e4b3c2c3859d0cb217cc24188350eb5161e0108041041601ac173803302a64ffc3f9814b08424f3438e85870f1a1d6c24185e7203d120e24190410f65161e010804105ce00cc0a987f304164ffc9e6871d00d6161c25a908d0eb247cc2f3c20d0f65161e010820b205e00ca281c78f1ba513a6a8a95d888bf116425a4153a84e052e010804100660b9c43f8ead10f21fcc0a9857f02a6052c010804100660b9c43f8d2d08be168c2d2808f185221443308683296215ec9a38021008200cc1738ead0fe650e410594a7067213a222fc2e7008221fc43c802100663ab43f98d2d041601ac428931f08bd13a65ad8b7b16ee0a3c2c1870d28a5054e010804100660b9c75687f310fe34b4035815282970084020820b05ce21fc43c80331d5a1fcc616857f03a2052c2c08d2d0b4612d481694a709b32d6c5bd8add16ee0ce46dd870d22e101060208b7c872f24fc6fa414982f24b52020c2e70292010426c8041218a0e5ca1344d9a17251ac780439780820524173806b2876326401886d1231d02de19983c3072d010605b943b05ce01ac0a4859d09ba01049b393bb03aa32042438b79105e278c60684d90fae2e8c3a18c690e1659ca26cc04105ce3ad205bd43b05ce140c020c2e70292167403584dd2876136405b93cd0f42075464084b7069a008441789dd1a4201042f3829280830524173859d00d6137405b81d5287613649e687a1190212dc1a68021105e278c6068ba3090e18aca8f870900821d0c3a7404182920b9c2ce806b09ba02dc0ea943b09b24f343d08c81096e0d34010882f13ca4c1c33081af1a3200045f29025008202bc27481d1090e18aca8f94fb01ae27dc2c3874f0e12278c6068ba30e8e2acc3f18bbe8e9f1e845bc462b8c5620ba05bc7a128760b9c5d181490b3a3c0403584d909ba02dc99d8cc90a3204242f3882d25ae276c5e686e6816f1e84a1d82e7174600840a48f0100d613642ce84dd016e128c1a685e7105a18ae4ee8d210525179e2ce951f0db61ea43a78040869b047c8ef4293a5ae496a05bc7a128762e8c415802102920b9c4ed8bcd00d6136405b859d09ba31049279063096e179c315801d003e2f94133933d1c5242b416f834d05261f0eafc8b7885270e0c14947a185ce01ac0a4943b09b2167426e93ff0e3a506c1fd93cd260e2f94427951f105e27744f38d21127e22a46be8b248aff16740ea81d10296320226ec0150afd13662ce8ac9056e0fa490e8bd709b23a1402044d9883e308400c8040829305245be43d38f9e539c1e941498042052442e862d09b21372376c7e52c4913765ad8b7909ba2d2a298c339135913765bb876709b9136626c943b05ce140e3f98eb489c7083413044d985ce50ec0a484d90ff23f6226ccb5b287613643f98ba30292138c42e862d09b9138e010882b13c630343f987d714522a9c5358b1f169e2d347d98743092e13ba26cc4e909b218b442e81491746137641589db179a138c5bc44d9a87613a4173850300d60524210918f0dda14440e592cf279a0fec38e882f13b62f3426c875b0486474c7ca84dc89b320bc4f388a92c1a277465091e30e3a212431684d889bb2c148bf951f1b82216226cc82f13ba328467989e71152276c5e68583164a0b3c6dd824315ba1d8425a84d909ba1e440a88af701ae3fb46e885b5078a14c2376d4791b82197a271cb250a3a138c19c825506f10b3619c837b022a22642e988ef02d20b32373cdb9164905260a4943b05ce1b9c3fc8eb48dcf1bb420f86e68ddb052417393ba8da31fe43684149a87605243fc806b0dda107c80346ed85ce01ac43c90071e8e05e4a0f808f0b4a2b24b2b944082930b9c0a4943b0dce1b4628b8c2b29461b42373c06b200d1b4656482b70f691b3e9ff87f30e3a107c9a246cb8a262e4233ec70d0ef22ed22e9c8b71166225c2e98115228d194e3cb8e7b176919269a18b2a8c8b035ca47464387060daa1afc03d00720d7c53745d3917e224408a82248b8f00f401c8ded14dd01b60b488ed0f7601b20a9c01502a516f68e98b108b1b1c8412d82388afb11c46a2455786624dda1e5cecb07962bfa26dc7bb167d0abe1579033168113565a08471170d0a3e5a58bc316ed054e00c828e80d70b9c010806b00664c540a9802100d600cc3ff82e71d5a509a035c06b16f90c1e00e8dc68287325449f814282a71c74a3e406b85ce50ec3fd806b1d69050e1e4903680d716f41738099028650ec3fd8557174601ac78083fb06220c1c9e684d50afa1634384882329b6144417380b716f220ac4f388a913b62f344f18c0d13ba3484650960d0b3a0ce4aea8f9506f604240a98c810be6121c25b874309b6182c3f18af92c460e445678aeb14c2043cb0580d726ea19842d9457d8ff615f22dec1431649136e30584db05320a541c7823717ca582a26ac59d004202dc5a78b1f169a0ce44168bd113ba276c57889a7179a0dec0848c810be612dc30584d509b60a6414a838f043208dc5f2943e80d701ac5ad458d8ff651f443e457d812a0264aae455785ce50ec3fd93150e3a4ada28ec3fd16490abe3bc90be8287147441789e3181a155c20e8f010fae02641738ddf0b3a0abc67f80951b522e8c3a18487190217bc9a081230f2a) (q (ReplayFast.packedGroup 6 0x2f0c9e3445ba80254cc22d8f78978736a42158dc91a6e27f45608743289908f61a4823c975301dc8a0920d0bfe418c243887f0ec622142ca8b81064e10ac5d4801f096e159461881091b52050c4fe893515821d0c20487a71625050e5e38142975339f47bc43278b2a4684a008f78814f1e3c5c688370f261d8c442887f0bfe16545d4920d14d24c8476d884f2ad6208c0538c310bea1a847b5848720c61ec46d493c708562f2a053cba9241a3b6c3c785ff0f2629a45c68837109e55ac1978823046e165402a80a722fa1d8c442887f021235ec04a81d704ce492c1488487064e36a45e1842b02862f245e34bcb9a222f264fe8ac10e862de25e1cb93173245b49a94ba98f1e1e4c55dcabb15912e96879867f21612b262ff859515912e362ff85951efe3fd4420919f0f1e0e145348abb159341b46184abb8bfe165453e8a85812e075c6a9924a94fb420c09185c9003a29c6348847e94d316542e593e50186007461895cb0be929868fe8c6f1c8e030c09090f30dba3e3c2b4827f2755288630c859b208d0d6e5c5835b1e9a2e724ecc7c917e50d6e5c58b8127a62d5c5c584bf006224a41ad89d90c3e288252ecfa51bc52886442919b258a2c0a1adc8eb17162d5c5108b9d097e00c41ec83c3173e2cc41008b750b0a0f044be835a94431dfc41649d9925225f45748c672cd527563088f1a937b0d2c7b649ad8916123c5de49ab96f238dc5c04991a5822dfa4c0c6bf274925be44292088e371c6c4aa486987b254fa3ecc78f107d1ea68c380fd109e45fc23d85ce8f4310d421b831b298d1d3e0eb86ca8dbf2d5c81e85b48db3208c41284608da32dcc367c7c716d51b2e36c80210dbd1aee2c2858316b104a600e812881b30cdc06c46838aba15a43824653911220f20acc0ff070e18648c281588c4f093461245e78b0a2dd22bfc88519a114b6346917e89bb17cc08f84dc8a27144c100916d070a2c6c5ab838915d22cc41e18bf10a5a2d9a289c51316e914b658d833115d22d5c1008b310786360c4928bcd28c604246558b808a2732741c4883d16360cc45ab8ae901ca2e044428b9f07b219948fa44438ede110a277cbd30b69084e1098d1289af332c95392e089070f64192852d086909ae1ec84091b0a0b5c13589f4862f0f643328980859b102492f893505ad0816436886f03b5052e3fc87f3096d050e3448b2480d706d485d40418986205c2a3864880632d5c18b8b8a804301040188021006655a447c9426806300c42f39422806301ac02086bb00624ac4035803100821aec750814300821aec2ce8f3b0b0e13740ea81d10295050e2f3814300821aec75080210c5a0b320a5ccab1902197c30190628287179c102403180d6050c04b8099218a1084018414380d6052c31680210082220410282cd090604242ce84d709de0ce41fe8db9028624ca277c02100822204102862d059a120c08484d716521db4b3a44d797222cbc25acba70672135a241c0410d7632ac64086030de6104425b42cd8f3a2174166848309de0ce425a44ef905e279c45489db179a277449f84ef07920ff43e78ecf1b723d0c1cc839b03f602e417744ef890612d65108a63153e2c840a98b28859b2e445b28b55158e29245458b2f0eda160c5d383fd067227744f189db13ce328449f8c0d179a334c45491e323b20dec12a8253022e04548c090c90c4e02a4a7282cd05cf14cc29a8c00829701ac0a58041110208142ce871d1d9a010435d859d27fe0fec38e882f13b62f341bd810919561bcc32c947d231d052e010804100d6220410286bb27fe0fec9e682e700821aec9ff83fb0e3a1fcc01084b5103a0ce4198833d06762c7c5108a63153e2c8441787cf13ba276c7a18ca1179a1f340a588b3116e044c44888d301d216d42358b26896b010435d93ff07f61c743f9882f13ba426c96442e78e3a1fcc5b28b55158e2a2c5978583067220bc4ee89e313b6279c65089c9179a334c4548dbb23b236e48f18243022e42343ad8487096a176c3c88b010c9202a42a49164840b010435d80211bbe1b3c83d9367255a081400c90c1002a4a744c68947006a011464093bf02a71f3c0a9406b80d60b9c5ca44978362061487842b195a65a1c582414380821aec0a141538eda20bc4ed8cd3179a278c606815313b90a9e00c8015002e27520a9c7cd192a2b342c188b702a6475c40d84950561052e8f58d4d06fd01ae732814b00821aec289806b0b3a3cec43a857f09ba309c2b195371902197c303914e80d7052c28985e7054e00845b28b5500821aec7b28879255a107c03542a7972e2e443ec876d0e262a2c5248ac716ca322c24b82a709de2cba153cb9717221f64389876d004220ac4f18c0d0f8227745b28b5519162a2c524862d07261c4c3a28495092e160c4de895523ae24744b782a680d7160c0354649864a0924878843a8c57255469183788a270104440918885cf179ca2c414b80821aec0a585870a260b9c82e4587aa1e3cea173c02100821aec0a585130b0e17c442482e68a27010435d814b0be2161c2f38b9b1722010435d802110d2144a2f8c7ff10e9179e90080408b0f052c02086bb083a21e2241ca29154e2c7c5d28c4885cf0b9c5168aab16422d945af876d18910b9e79586cb105e27746508cf30f7a2afc32441538b064ddc38a87170ba6020c2f8414b8082) (ReplayFast.packedGroup 6 0x11c48bc43f3a00e086c30d89d30c3e273400b8019002a18444f58d7d277e0084505858b1106011480d9093080241f46da83f3253910066be93bf0226005c00a80191ba6140c3b1929d13461c2c24884711b3a44044c58c0d101a32ba10dd0071106006400b80150436267c2009093070a2102200c019002e005401f90c1069e10044e68389233e519a200cd7d277e0084505858b0032005c00a883d0ec61e4c3c789a313a64a74089870b0922177c4c5898f181a24ec6578e1d0f4d0e5e0b181df08021a9c08883971189086e00b80150032134494e87711afa4efc19280211416162c8038883131a251c1268dc50226045408b89cd1a3e424c6e491d307f6101443b88790fae1a846ec91810e2e086c3134dd99d621d226e4c24d0ee224dc6758273044e3fba6e2c4d1253a093400b801500321dc46be93bf064a0084505858b200e220c4c689471b8a23cc2ef85dd0d421a9c6e38937126a27244a6887910ea0fec3eb843b102e07748974dc786fa0dfc19e833b2d1537161268915127209cc1be837f03ee206c19e84052405370651186a51fa136e62c586a51cb9134600c84d09af3406c8468d789afb35f430290069afb005c00c8015008a43042fb8d7d0d82401a6bec017002a00649e58f792112011486085f70d4216046be89eb1c1e27f44be8db913a637043308bfb134537066dc89d32796005400b80192112011486085f70d42383c4fe897d1ef2167436e8fef0032005400b8f790b3a282c2c08d7d13d611c42d8866523f227a26dcc017002a00649e59089008a43046be803f2036310c94e89a32556445c3c9899e9b6b3d6440c84309b4f4ae46ce4d7d8bfe35f2434c409066221a26bec5951ef135e63dd82a69ad70fec8e94d5381f6079c0a84d4d8d1217224e5c6a50fc2272a667cd11199e494a694c5cb0a823b02684c6031a11348e08a8c150e921d1c3f2900e9a271a1c785445589564aacb51801f08aa3c743ae8bc5062644ca66cca2121fe2dca665d1d906722cba2f6c5ed03ae37ba664c2811bde075c2fa4bdb864a089c2048d110662382c4fe9355048a24a446683d507ae1f241ac870f17b505662ff838702b203f48d64cb98f8e2dca65bd3310eb9326637e8705190306940f44c7d81361722450c1ab0e46150422988a100f1275e14189d698cf2abc0108aca98b7002405993a32022315e2a785049893184489e4c4180e61a6a616c71d1cd1309649a8c16983f0a8c1cc44e1878e138260bcadd1b762c92021c8210b461694021825b1aed302e790925e86370c6c21d4bf3817223625f3cb4b17a70a3c2d84bd19bb226244fe881497972d6c2c18b4a979340f401086ba97872d0c5738b0116aa2d945c48a21009236743c190d909912e961de83b703a2169a4dec3fb076e2e3235dc9bd0d762d1a5c6c40922d92aee7ca951306fd29f65488b5894c330442da8a21968611c45c449bd8d763bd23abd3391f291c9e36186050be511765648d53012e420a193c331064d116e8b591cd077104866888409294104066888b9e814f17fc2ca8b8d10fe2214053884319ae32740908a6102021a4433f884f08b6208c38f87212466172c06b94b72abe30c425986a10dba3cfc96b8b811a2227f44948b251fbe2c3a22dc5ff0b2a209c22d82810dba075c2fa84b108fe172c06393e488b717fc2ca924b186212c4066847f27c908fe4a48c8d129a24d46888ff926b104060538cd7171a21fc2ff8843110a04845308055193a16549068ec122122e9411f827b08a212cc23f807500ee040493d80c70dba025419482950eae209a13dc5950bea17bc0eb8a7c847f09ec11f847f24663d1211fc07500ee040400d823e86572a1484141218bfe029c64e8cd7171a221443f8595024248342e5932127ca1a4476d80d72156006c00e80c3018e557c6188827090e4c6435087272c66116a193c3c3204e3652090c0a719ae17fc64e8327171a21fc442812118a630c424386a125860c9c62984a710fe30c4442848706561b7404a880903a6109423d931908ee117406b8a21271a26f41dc4a2198621a841938c53090e116a22ed4fb0f610cae350832708f6221443f85ff0b2a43cc5d286cd01ae42ac809832b08b72e0468889fd1582117499c8b7908b639dc588445d964e27c4594445b9a2227f449492d71fbd0caeaad938d2c12050eb1d8428824317fc0538c9d19ae0484879867f217a075c8414121814e335c2ff8c9d171a0cac09086931d8249ec8e8869310b10486193847b0656492c98c930b229e11dc43f8079028649ec09080cd002a116c427963b0845050e8a7810910fe22142ff85951ef204042e4884f280208f45c0842b0285116e985810910fe22142ca801b24f60484066801522d6209c5c087271f261f5c0a1c45b126a27f40a1445ba5ae4d62195c10910fe22142ff85950d42075c84181230dba172404c884f0852117496b8b811a225a6c4fe43278bfe2aec53440a7971a1e4c3c780a727e621fc2ff8595064e3b6c9068ec1159203ec078810900f211e47bc832b08b64f1a195d0b70655116e510842b126a1a72193c87f110a17fc2ca845b0bea17bc084811d023e1a8419393c7213e27f449a8a20975339c45874a219ce24c02193c327001e4c82193c0731f0a1b742b09633064d116e03b887f0ec617fc2ca848720c645045108ba908b6))) (q (q (ReplayFast.packedGroup 6 0x209c7c68723023e05fc1d3419f86860f9c0cf4401910a21fc5c0417793fa25f40bb4317acee10a2153c6611a95067e9ca8f04808b17fc255878d1c8e00d67c784f680331b042c3401789b62cea00acfef08024f2c00b80150032011401a8d79253900d601f8d01033e41f43ba82a7279620cc4ed8bcd191a278c606801700320054022898d128e00d4860824d081248ac1bf91b310360cf4688831710c61d1c35085d903821fbc9df8bb90bee224c24589d30c06401a18bcd510fda15443a442a7a1820084505803f1a02067c83e87750032005c00a883113ba0a9c2c593bf0b0a264c4f542a7aa9e348400c8017002a268c01f8d01033e41f43ba82a721260cc4418822706aa278c4ed8ceb179a09348e9842d04e50a9e00c8017002a268c0cf907d007e34046df89db179a0a9c18b43f39102339c2968852862f00fc680819f20fa005400c80172baa265c1f383431422352c70b80d70cc227dc4f542a7802e067c11d83ed10a62204803424f91024822123c9db179a09344f18c0d0eea1d1440d837d06f206fc38a8749048e334c6758e55022604548c08891223243d20cfcfef29c6067c20093cb19ce401a0cfc017002a00640cf89eb0d12401a0cfc4012796005c00c80150042282c0cf866513d2401c3308ce6833f006400a801707e6265c19c840127960084505803f1a02093c2c2819f131a251c01a882f13ba276c650895312aa2f342d8863b0c6e1c2418b84451f2a13ec292929d03fe1c4c7db82a705964c9a1f9c03f1a02093c20093cb0042282c2c282690032005c00a8947006a0e4c1f98331067a0cec4fb882f13ba279465089531a3216c431d86371346061c220847123ae226444888ed11aa22b40b380e9009e077c0dc813687e7006401f8d0108024f2c0108a0b002e005441789dd1346161439642cd874a1ed2127c017003200543cf89e908024f2c0108a0b0b0a00fc680819f131a251c4fb882f13ba276c6508bcd0b62093c4cb842124a60ce47ca81c10162255418b8445253a2efc351885b277d093e01f8d01105e279c45489db179a277420093cb0042282c2c289f7033e0e4c1668437086a06340db832308024f2c0108a0b0b0a32842d88953033e006400b8015131a251c01a83f3049e22cc45b88e3117e47bc793844123ad0fce20093cb0042282c2c28019002e00544c689470d46153c9df91ef200e23bc1f9889d08da274a166c393002e006400a879f13d20b3420093cb0042282c2c2803f1a0227dc0c9882f13ba32842d889db179a1e7c0cf8019002e00544c68947006a2314236824f13a61a8c9df83f3200d0b361e0840127960b2c80388810599093e2c28ca10b62254c23485250c7e47bc05981bd11da244c44b8bb923ae093c1bc48c593ee064c41789dd194216c44ed8bcd131a251c01a83e111660cc48e9903512aa07fc22288908f3f10049e580211416161401f8d010032005c00a898d128e00d441789dd194232544a98c110b622b34676884d05ba14cc45988b711c625ac8f784410a9e475c282879f12a9067e20093cb0042282c01f8d010032005c00a898d128e00d41fd88c5255a20bc4ee8ca1192a254c0cf89eb0b0a19941378acd19be586c2d883c107b6424c2998d0f11661014203815b117e40442a793a2833f10049e5819f277e43044c9cccd200d231620093cb033e4efc1fd885ba296401a0cfc3fb08024f2c0108019002e005442d89e9118a4724849801519ea05fc0cf8d4a918b1014203840127960cc401f8d010042282c2c588c5253a0c5c4ab48c588024f2c00c8017002a0cc401f8d010042282c2c5898d128e00d441789dd13b625545e68cd30e2a1c5c62c8bb911260454975485ba3920fec20284071f0e00fc6808401279620bc4ed8cd313ba254c6908c950042282c2c5801700320054022898d128e00d480d908d253a316445f885b212623141e083db07ba343c459815b0cd214a431f48c5802a005c00c803f1a0210049e58021141620bc4ee8c95131a251c426866b0cd2418242dc98d128e361419883d90cd619a492b83548803102400b8019002a422420044d185be0a52200c03f18f634021f9c03f1a02005c00c8015008a430480d86030bee3e343509289093e23a494e4317802e006400a804520364234153870d13450b3676c885a848331643b6858b1b12124472786a71a45086e7248e4e807f005c00a8019200e00fc849966d0afe27a2020c24d10c6236c4fe881b246900fe6be93bf04364f2c8038019002e00544c6803f128e00d48608041110a4ab4120833110d20b3406b89cd0712187c0aa424184364f2c8038041110a4ab400b8015003241f4204904b2112218a020c3f320fa005c00a8019064a35f49df821b2796401c4c6803508120cc48448317139a187c41e87630482282c2c586a5102a1be46e089fd13fe280c08b8989139222a402085da8483005400b8019200e0fcc10d93cb21120c5c4e6861f107a388c120813b132d0fce1a7821b2796401c00b8015003200fc8609089062e27341c4919f0c3e519a18bc33104364f2c2048d7d277e401c00c8017002a26344a380350226498c1668939126a27a447989fd14462f1c4c98e8f132d086e8038d7d277e006400b80150042220c505821b0c22187c30d89eb139a0fcc198831713d2005c00c801513d6274c6be93bf1346) (ReplayFast.packedGroup 6 0x31760fe87650e16198c33387cb232e1ce40fe83311f1107de5bb870b0b0a2334560897d13521d9453b8a3504d216a41478b390e721f2c3e481f717cd2f6619c82c883ef07dc3338ab317023e2445b89f1066e122c44b469590ae16143bd847104d2220c4428b9f14922b1c5458ae717221f843858d3713fa26a456088cd0e7231a40fb87cb0f92122c34a866713b22f647c44695919a0cbc2388d71261226a44be87390b6e086406b927c89e743545a1427f84161a540338b0f16961984105869504fe21fc2798b690b0a376456e80e518ba2e026eccb810712462c30690cb1672215c3b18b77051e2de43f0870b0d3a35c64d4897d119a30e469ec3510b6d31766bc89790b6513ce105869500ce13cc5874bd3877a0edc0e88428914b1f8489b44f389e62d2a328c53b263113ce1c9820b0cc209fc34a887f0d763e5c53b8a3516d22d6c5c0812106621be46bc8409245e344408b811503fe24944fd901d12a6404431b8167089a3eaa13fcb4b1a7a198413f84f3108a46745bc8b5b167222945bb44f384fe2d2c105869500ce1984279966916d22c3c5bc8b390b0a0cc41648b7689e72d2c69e820b0d2a019c33086bb1bc909fe5a5820b0d2a019c330878f0fb220f41c48bd30c4637646f3827f10ee21e49cc87fd0d96074c27983491cb6511a279c6950c8e317438f84a5104a3e9ca62427f883e107400a93731a5a15942ad865104fe35c42794de78f1e1fcc75084a10e3a468c0ec8d649bcb2c3c5ad8de715b937661058b8116d22c3c5ad8de515b92f4e1058b4b1a7a1984b348e19170210246ec886513fa25f45e94e199a5e37146efc41f083a00526e2cd2f10f24e646dac6d5002934f65a586a104161a5403386611b6a21d443c831507f6107c00a87fd0ff2371435d8b0f16f22dec5ad83310e26207c463893b181a498c69e8add108a2ce26e2d6691b8a37662c28b689b8b2f4c6588b0f16f237145bd4dc995c22b8c6e2c331224536d65c0820b0d2a3e5cb3480670cc22da42c28b0f17a635f64bc8d79866210246468bcd1196218c8e987090fae1f8412180dd16f103d607a808e9ae70cc45f44d5180ea1d5473683b89a474d6c6fb4a4f8b0a30442d88ac501c6036c5274d05857e58fa680c7151fc113469db809522dd08c611884d12b2933d6390825f1f021d6a676c71f096217bc35f85ed8bea17b42f74cdf81fe1a2c2e44cc795d21f6c5714cc5a296509a64dc01504c24e02640c2811bdd30263bc8b6a97a3075c5d04bc18fea28ae3fb801484fb1d6413e8760942f0abc41545a58eb608e440345a38b4a168c047479f83b23af2049c71d002a3b4c8c940918b161e7a047c08f0126024400a4a0b8b9e17342ca862882db05b432e49eb8cca337a0ccc197033127a6072822706622fa464d8a2a93a72d5c3328b74939b1a945b949ab965236ec57049a395b22bcc59a8b471d3e2d724cfcb770efa2bda4cbcb890efa2c024c9c3391641263660d881492d71f5c3ae824311b5251e6468bcd1a2217547e448d5a24e41a237ecc810df9231607e88998c26353242dc8150fdb317c511479f8d4a341440a472d8a8206ac34d4697807200ec93245bb8f1e04ea2c3c0150d8a4ac22a7d66526ad1496441883c89d30cc469b8cc506a910065498a971586211455142c38802221442983c124120cc4b43892d196224945e680e5069e13a458e82c31b7635cc78d44e9910a285a222c6051e350b0e5e6812b0b52285c6dd8d7310820e2c3c78033166e0b0c59e4401910a186ca08812b069e0e2c42042c38e1616144654177869e0f0c1aa81772c4655d2100d11115e905deb2d8b4c8207339c3d987b50d1a1c8c28d40cb96ba302459340c3a8d621dc2b48878811b3b6c2dd939a80cf0f9c1a18cc7110a21fc081801b003a080439d8445011a166c07b80cb06da41c40338837107201dc2e58bc108fe05d49c99172811b111466382010e760234081887f110a05dc1a183e70802373c06480c32c76209c1618429012e3cfc9fd842d8be6182492743a788e22b52161c73b05862d6a100c2010686040c2d08827011a006c663888502ee0f9c06584011b9e03cc21683a70e3a2de2216c0770d2e352a200c08d0206006c663888506860f9c838807700e61a5cb0540cb888a040c2d0808d198e21fc442834307ce38642ff80a7084a49c421483bd0132032c91d4201998e22145ad8cc7110a21fc046810302ee0f9c22283fb085a2e02046c103003a006c663887f0402100404692372a3a38cc80944458206006c1a183e719ea03147a09070885b3e5c21686bb16d22f4456e442d803a006c1a180f71c3241c403b82e1256a2e940ba84290132146c3da943a8207040c6a542c39f2e1aec56e8f171355040e663887f110a05dc1a183e7080242740818edb22fa0adc17082b306e211142dd88270e3e2f74a40410389d2082417082c3020641c2200c67f04010b0e03981a920e105de1f3885306860f9c1c3836d01de0dac905820b01f2067c104844505c201e4442887f080210b47cb8469012a0b0c28787230f621f5c707834307ce0e1c1b680f92416082c077819f06d60824170887f1a961984442842d01ae05da26dc85724e111a61a1817f2c7610a4687444581260244047803e885b0d0c1c3836d01de03e4905820b0c1a10b4049808f0dba53aa216c3430b3e)) (q (ReplayFast.packedGroup 6 0x834222883d10860e2c12d80dd1ae21f5c1048e41100e294467a821903460edc17842099bb2181410688430716096c41080dd0fae165441e82071ae2209402a8231088a16846a1859d09420ca414a82190412068c6f382f1937a13a45738b1929ee2cba0d1c75503460bc2274d2d709d21c0c6c586650bd5362e5188a73155e550c58644e996120f6427445ebab1227b464687c72b19083630282070b2a37640f8859d0ec61e3c785838b1082221410687510bd635449c282bf25ae2e349518eeb0cca56244f989f512fa351c49488a901a2521497f8d8b14b62b3c5278aee9b171f1c75f4d518c0a0e2c5f68840841b1e3c2c082070b2a4f9c2d08d430b3a376441085f70246453c04a81d51aa21d841069385284d354678587d7100e507c5c692a31dd62a043328e349a87025c7ba4bed910a509a37ec6830aba1bf22f1c5e3176f072c9ab48dfa0a6199c5f688de900b16742d0859f1bb2209441082bf22421ecc36490630a36202418a8d510bed1c0e56d8ad115a619945db45e3a6ae3af40f444d18cca28c45398aaf161a2dd4af18b22855712dc2ac80971931081e2ca859d0b3e1604381820709a20aac30280190d824d3c967946b2bad0aae38185950b3a16046ec820709a20aac61092b328750aae2ca87030b3a0aac2c0820709a23d42155c703040e16542ce8b7907f6160415585e289a321fc44185e311062de443f83fb05572c3c49a892912fa264419887a70d2e2fe426883d91c420d5c6c280b1119a27d444788a9055513465738d8b16a9081e38185950b3a160410386d310f24ed443f888309a2178e4c889f3161e36145bf44d196f226444be8b7b0e26134466c8b5489a3586497d42078e0616542ce85a10b3e37644128581104212dc2f1887910fa21fc4418991040e17dc0848123229e59e4a0f91c0840f220c43f8055107220d46e288051a861344103820d05360ca43db80770a35350e132899116fe2c3c6a18219042e0afc7b94d4387b2350a6e2c87f0ff6509a2f1cdd9104a20842f186d5002a371443b883d10823e04143838a9b8b1b042ca859d0daa21fc436899105762dfc97d8efd23ee2b7215dcdd905764e12437c7f90ff60052381c86f1b8a454438185a10b3e20842f486d510da2002437cf6710de3db4441859d0b2a21fc4c888710b4237642c08b7f1ee6308420f8f758966048c2fb4f73ab1227cc4be8be69edb208441a85e50eb13d9e7b3838b108218147b5d41b28753d9e6ec878f250a30a27b2caf116a2290c5a74f5995d6290c58a4f55acd221fc25e449f84b6127a70cc87f1c310d1e1a393db196d3a8638e91a31d4207647bd86ca9ea70ccc4784f5190a63b547444f4d87fa38727a3cb6d0b0a2d3a7a2cb6b0b0a2d3279dcaf50b0a2bc2795cad70b0a2b6a13dc5ef0bea09ec0eb90830b953c9e5b3858b16e93c8658d8b8b16622c0c7d18b929e332d745908b0b15e63e8c5af4f179b4a00ca789cb5d0196162c5b54f0b96d62cdc57a8b0d15b627a45a44f07961a161458449a393462c2a54acb2b152a2b8a780c40316453bd640a8b0a81ab03540474ef39dda192c3868ae31b062d42158c2b1163d3bb682d8b109dcb2cc41998b1a8bcf179c5ab4ed396be1a945b64ecfa02e2daa0b8d2d7222a2fe40b84ecd96362b445868b0516161a945fa4ecb8c121e3425590c30ad217b275fc79b0f323b2475f8b89110a2104668838a9d93220c36088750ea217da75fc32519562dac5c58e651d7e2d343328ec908121994192848316220d9c1e0921904dd3b26593954b29fe0f2490c4ebf864a165461887270bea1a842b280151cde2c9caa583c91f9e10d275ed35700ea06949714eb58e2e25540fe8746874f0e9c56b4cb7996e1d62758ced91a953abe09581e29d572214af54ea582263702747c6050a4913deb098dd881f303e48454035806a13dc2f785f7012e4d32745c8fd0c6d3a264288fd310a53a1e1a28347011d39f676c8ce69abf357c40a40f381e6023a736c6c51cd9153e75b914b0c0a1b0400c8e191a5e153a73bc7cd1f6d39c63c78cd69cdb1b1c00a434b8696023a6b4c01f0e4235da0cccd6906b23b5c1ae833707ae465a06cc82f13ba348465080e50ef21f2c06c8d4524a220740cc40d981ca3b5c39b80d906ba065c8cb4e5d8e161c4412b4e57929a27cc97f8acd21213956089885a9c93496433286ce9c6f18246ec85f29c670d0c1de4e1d867245c47ca46c9904211a63d985630f6d10b63fa8f5086cf0d0c1b3842d0e3a209c2ca8dd91a0a0afc6e78de706d90d9e1a18099057a58ec1db8315229e11a41b8836d270a42dc413836704761c8c2ff80771f26082c28d436781320d0c85b88270bea08ec391836700ee146c7c94469868658ec15e83b7229e107404a80c50336373c23485950bfe3d8c61886b7216e57a2216c343085a0dac1b69271076e0ef40e886c9002910b61a18de724e20afc1b88dd9104e1c8c04794b7018a0ee470e801503b210b43cf4e1d812e10a436992b3107217ca6f3c3b7077a2f4c0e8914f002a1b4c3fc92b3107217cc2fb88210abe1ee2364c0c50336373c0bf85ff0d924cda6f2d65d1a2137662d0859f011d36ce2a085ca8c430c943be8272850312cc140924a897b1e4c6d98b8083db1884028879328ce3c6400e81ed012e12f427b4db3910a36ca6b8c8390a25) (ReplayFast.packedGroup 6 0x27da7c6c66d0a662a827c3c33701be0d625fbc819103a2fda7c2ce6d10f13dee48582569ef31c7c39094b6983f1d34927440f8672225c44988c3081e307a7bbc1d7278915662bc85590d7e328a7bac87f10ed3dce07b88269b8758046e14bd5804e2f525e1d5191785237e07188de9d7b206c87e45898ba216224ebc02113ad285e4148a169a671c2c69940bf866202fa196ce87065938162cf8ebc8087167402143078b3e0c1a323c1750c8d33b66ec955e8d03165c34046ed8b3e33b22cdc7650dd904163f98e0481ef1664082408f81ee023a0b7c16f011d05d60ba808e81db03b404740f181e2023a077c0ef011d05ee0bd808e818f031c04740d381a6023a066c0cd011d0326064808e820b166c04740c5818a023a057c0af011d007600e8104830300740c0417f803a05fa092c01d0249006e00d817e8247006c0914089960202245a146d58bee17d436a86d305753db65cf92f31d7e218a7b3d2f30fae3c4443b86c111193c762c2866308da3982006d035066234040064efd8d4e3f1a6dccb9f17222dcc5a18db916c93b2e35d8b732a6a2b9c8e78b649d7f10245cf4ebd9f2217ba6c4c0d702120552067c0cf02491626ab985dd1b12162271acb2515ba2fd45ad4587910638c420f841d0b0d38c6441887910ee1fec7364a8995123d8c0474e1fa4ba2d3a70ccb9126c2306c1064c91973e4bcc6488ba69bcf3d5c6b24dc58b0602721a5c3490695359600a87f51ac926063018980833f06a476d867f01ee0b840cf45278c82149c2824d8b93c6276c1238c0d179a334c9af931b022e206440d90fd01523cdc4614a2f8d4a537c40a46c58e021c1c36285788d0303ec34085c882b3015c517859502b238426bec3310e161dac7f84d71812a2f4a6a8c70b102a48bc4fe833b067a24d4560837f2caa34e25eac63b0c6e061c2208bd49a87102470f4cfd8662089c46596b499eb1e3481d869d023b04749d84159870e183491281590dee38c2614d1950e9a04742fa4a51896217b24facd8510d2198483a496b8f1a12ac4b58d2a8b5b07642d649bd81fa469a493c6152535201e5bc90491701201633a86110d6e335c64e90bc900322247fa475788122c6a381c6190deb0e2442b469d9d9634aa2f8c5eb284d0d1e4118345868a0d1a2f5d4610cf250ea2f4d20716f517962588f1c86d3069c174836907e1168608981208a9f0e243ec44e990f234b42f884d1883e0052241c87f04d90aaea9696b684db4a1c4284209857e1b220fbc11f0d8617da0a5c209040e18342ca859d029609b48cd888510fe2d2c5b48b8103ee1f8434e426d8296082439d82070c1a09b4442921684db1cec587935b0662485c43f8b8104631f84a28414b841253f439d82070c1a16542cf8dd90b0209b4155884104621b0443c887502964abc34185670905052e36092b302964d5c241c13f0bed08c62ca90210e76167411882f18e760bc2155c5811bb21654103860d04da408439d888305560bc65758b1b20b2102402042ab8b3a220c2c08dd90b2a081c306826d0e7608c611887e106621cec204921f11b60f6467e824d24b2199457a42319bb23dbcab782bf100a1b24361823084db40840f8919b11064c2477c93d506621f84204886311b627f44fd89ff007624a44668c95139252143858715225a470c5c44209840e183409585950b3a08248cd8e7107122e0c5bc8b6d169e2cf43e3869484130aac136848304120bc4581813b12de2bb2178c2f109072214222854f0f310bc61048885064a0cc41788b8b044e120c9aa92091719120e1e083c310aa2cc47cd8ed885e30cc4204813b124e0c949aa920925a508264428dd9104a20845898aeb0a9e0c94104920910a62c141e08fed214e253414e8935042e090c3ab426d855609b498442e5881227b44fa8c8d1152344468188630876130c35587e921e109b6103812b0b2a16742e8826d14b62bc454b8af515f62c04198866505e20f64581826f23ea10244f989ed01be496449a8c8d0fce484a136c20709062174103812b0b2a3764412832504da530482182ad0782462415f8ba5270909b62048325066217441ec87c720961bd415682e51a06218c4a6803b04da351c494893522520d5c20d88d901be2d32241c48305e24f52241c5950b3a2d3c5c8925d1726120c360888307f621e2194c6c110e90bc630685250d82220c61a8ec91a5e04fc9ab42ab96f253f457b8b0f064a2ce43c48595051e2ddc11382ab2c7a1c345bd82ad170221fca0d42ad866210249aa42ab9bb20f041e18b251c321eec5bd8d051d0a0afc0e885a727090a1e6ec8c290bca215a103c1a3161e068c2ca858115ba2d2c59c820715ee3a7c5bb4207834616541038b4b17022b740728581051e35f42da4209ad26214a0d1c821034617a43618287088a3204104428783461afc36180150c0a3764412882105561e3c12c8209110a21041438217055a56ca155c79903461afc36180150bd216842cf882110021fdc6a842318b3a16846ec82bb2792507c9b18e848347068c30285a10b3e082444282ab0bee577c0914209840e4f5419093090b2a3be42ce8581046210241048dd92952218c15f87d7270908c677c8321261203945c68209041a0f642689670841b545c5c8420981ca27f4617897d07b229845b941a38c0a081c2ca859d0b42376441288211a86)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c70e8955119a232c12a8253129625044928d9507320d5c0c682a90f9a4be2160c02116d63d142c582c116b90e062bf8b89070218ce2c38e64870315fc5c480d30702220c420838515f22ec456f807128d60f249408475129a2e0c49a8eb71b76178c3608b5c870315fc5c48e311cc9034e069857f07020a86ab4942681a71b841c0956901a60fec42e86050c222f2430d80210c661c243b792d700e248c459a8b59168e0a845b046338dc24b5c1c0956900e2034c1fd885d0c0a18445e4861b0c3e220c01088290c661f64785876f1346044ca4a8bfd246224cc49c8eed0e1a1c646508d211fb62d3455b8a7b15f236346cb8d73117a198c11146338dc20e04ab480d30c0a184430f876f0c663f945b04633907618cc038476f870255a430f94368c674b5c1fd885d1792044c5fe8f0f12663bb469083c31de50e06370807110ba18143088bc90c36187c1c08b35168e2b645af8633161603946ba87138e1611c46598f528c6718141c086e10c222d1c0108b590c362cd442e8bc91fd2264c5af8665059235d2150ca6f145a2aac585962f01ca0f0c6c18925125a24f44a18cb11bea0e642d985b50c6218cc15082a520090e0630286e100e221743088bc90c36187c1c08b3b17062b7c2488a991b390e0630286e10c22186c30f888300420e0459e8b4f08e21c4c49989aa8e272d3c65094030cc2214470f43818c0a184442e8bc90dc201c4385833912aa1b84038802111061814308861f0c3621745e487650e260ce42c486a10e16034c1fd893312c226ccb148c610ede28945998b3715aa1a9c089926311e245ec1c08b07196212542bf8bbf01b629823b7cdd71cbd1c4e38589870dc201c442e86050c222f247d846e18b0e25bca1340d38c0a184430d861f110600847188ff90ede38bc43b88792cf239b4370830f0e260d0c1df83b7033a05fc00d80d31b951c4e42e8bc910f21a842c4898b181a1c4c42895108e2721745e48589130e3284479945d00424a7c3898dc91b1a199453e8b6f1d022cda3b7cff91c621814308861b0c3e3a0c7f88fef00e221745e4802125ae403c726876f16263ad45b64e4da01e405c7268b131d6b2d3c8aa8ae09c9b3ad4a178e4ca02f2db4a178b6ea01f2cdc5838b3322aa2b527f8ce831ff238c4308861b00423fc4650900f16de2cfc5a886651bc611c45c24ff19106187c7f88e8300e2252c80b8ae10a064a04567501792663fe46dd8070a01f1ef47414ff19d0601c47fc8e3110ba18143088bc90c36187c0108eb50f7a393659f8e4d15c5293e3328a4e9d6b261c948898b181a261c6508a83157e29045b78b3f16a22b8c33284910ede3ad43e78a4e9d0701c4718885d0c0a18445e4861b1fde403c7419511172e4a444d94e8391063fc2389cb150e263a0a807cfef11063fc45c84f0f903e45ec49d84871e1d401e19c80709ff3181471893910c0a220c5b28ff1a79e21e27f7c8831f0b4e647c24fe98afe2d927f2c7bb1ae938be44184e989d238bc7364fe18c361e4c2924fdf80e221748d594c08223162c35381110bb93f666da930b069a00524dec3831379393e415849113c6276c6068cd32b62393a6dac6d31b693ce63358f389fa7162c5da4ce586623394b434fd1909610d27e7c6871d813f3676f80708e370cec38d4cfb975e17d208ecbaf0bea17bc08f811d19012ebe4108baf1bb122b63578cfa899b13340e7801a899b57040e7817e845317ec25985ee809711c43bf8819190a089c11482211ffa22b445985350a5e16e426680e500953eae5828071165a4b5c3f54ea18662106a5fbc6ab081a2192576c8851d6d0ac6a0d8ea080e32c940388fcd0f1e2bb419282b1163e1e3458e8b2708e21d8c7d58b8d25922cbc4428853078210d44a689a917ee1ce42bf92d297ef3eac5c680711f9a1e3c576832505622c7c3c68b1d164e11c49648b2f110a214c1e08435129a25f45fb92929f9b50d47e68ad305622c7c5928b27058615fc5824fcda5922cbc5928fc78c3e3c6a7d9c6a11c8d3eae0389569294d3e9e52a81589f47101c0ef843a9f371b6c04747ed8fda46c27cac6110b2a483466f90690ab314f42ac4e7d8c32498272bce87104d33e672b8bb8986b043406d81358b6a4a5409a4bf7964e2c9433087c723f22cba296c6ad19f113be255859d0d6e17ba160c8830d823334953924a85632c947cf9434829f165c89e90c70cea53c2038d2c9165e2c947cf803316460ac459882c1164e2c7c5698b2500e24b242bf8b2e80e32ca42c2870b153e298c58292d700e2039446688cb103e199c4fe8979124a35cc2778d11021618c40a74071960a4b5c03842c185622cc45948b2705824e82158d435163e00cc5918b29164e16141588b2510fe1c2c30d883d10a61e4c1e08aed19fa2c142968850856300cc5918b27163a4b24597887f17ee3e9443f8b1f08e216142d8898310a624bc1e08b250afe0ac25fbcb25108b220cb5b473f8c32210a160cb2516521cfc59887e125922cbc4428d37233a21144fe8ac105811cfe1c48c348ddf206c39f837c8af315e404b855b2b8915c61108bf722ad040e42980211cfa0b8c9f0810285eb155417a88be89eb15c426644558c12000c02990311c061e3425584f5006a1154377859525c13e4e2c2863b0c6e316c0b380830a093e46361811f1a1119be3378f8f81c6) (ReplayFast.packedGroup 6 0x2d0c5c8820d1afe27f44fd848f091624d4560893f18da34d218ac01d05420bc43c793090c0a052cae9807106662e34881903f0f8e325455b8a7b14722e0c4fa91c5006639245a642f1803a088c302814b05421e6461494270c0a54ec85b84b10bde1b0c7378c9a85430074302814b088a335c111942705424c240a687c722062be4b5c8b8285431bb4146c71d2a75088e03892f5298105c60d383ba829b3afc90f41039aae17ca069c2f1162503263f289e0803b034c4418103003a03245d8814d0ffe1ff473685e310f10536064888301a621041c28525003a1e62064c01d0206034c44180c90ffe1ff47f78e6d002a04fe04b8bb68193220c06488791106034c00e8103108a178c04b86fc8193220c069801d0542040c35086c71cda1fec422814d02e2220c00e88450542088c146813f019201c2146cf9f284d05c601085810d7617242e2931328121b120a6c01d020639b442286c70ff621cc350942702061fec187801d0542088c01088491f3e1a3c76c8633027e01c41f48c1d076e05fc1a5413fa8ba36a41c992d7118e3034a3783c30f760a3200ec103003a39b43fd814d260204fc03880d30a4a1d8c7f08103003a39b43ff87d704461f1c2bf84d6829b0084150814d0d76220c081801d1cda1fec6319426829b3f84081801d1cda1fec3ff8da9044604fc038833312aa1eec49984ec827f220c081801d1cda1fec064d209284d00760818443062a0fec09f82a101a6220c42e852510823ed47f0814d0afe13fc429842107160f040e596470e0a1a3c34484eb1792054406b801d24d2031c06488270e124b5c4aa88cb126624940b844ff92de05360698fe111063ed442084430206088c27f8cf1083e15d434185671932053479784f108c61f1ca2744ff9106034c29287631fc23ed408187d7044601c43e384d797222c0438591988887220c43c413f8206220c09f887907030c54a95413f8206034c44180970aea1a0c64c813f10810a8608180d311061b0442082a10702025c2ba89810d0604fc64c438185421b047478883070238dc43c8c2126a10e061508e8f0f1a040c1c08015062a1fec6624381acf2075471842a19106034c0818e8f0d820a843ff87fd1d92577400a42a19106034c74788410d821e641c2814b09ad040e44183290446220c06981030a4a21041c282a10f3255a489d81031762110c3198883070201c406982a109fe1a842bf8bf515cd18ce01086bb1f3e2d942c58b728887220c069810305421494420838510761e62150c1031106034c42083850a4a2ec41c0807104461e3415087c710ea1a843198e311eea2e4458083fd088518ce06981030a4a1e3411187c70c6615fc5c846338e16220c1c080710672034c292878d17620a843e3887507f61a840108633239624e4479857f16ca2b9c71e8b728c67220c0698841070a2ec40108af5159e2bcc2c3c58b2461110e03883390042472c49b8939181a23cca558b6f16c22b8c5cb858b1bd63e7c7b242a191060e049a842018e16563a081c2a11106110c081832916bd040e1508443020600845b680d311060e04038858b04020aac27f8ae10d422fd2221c4430206008458682a111060e0403880d32d6e2b4427f86a10d822c2c2c58bf48887088c081888301a6110c15083810042080415584ff0d421b042c386bb1f3e4e1c2c58cb88b0f01c438583fd0b0e2cd49188ad48b0f1c2c2c3848f0922122c5558a2d119a25547a68941126631b22c3c3fd07861c2c06985250ec63ae456c8aab145a25548328ce50dc224ccad58f9f16c913fe43d946b0bc5080608180d30a4a0a843cc41039106034c292876308860a841c08071004221747f086331eea21d41fd86a10d82040c6d488510cc21a245e488cb103e3c6446689a5121a249449d858712ce034410084ed0d2e0f0c27f41039106040c319cfe10542088ca1384cf1c62220c43a8e6d061a1b041c0807100421f1c3d98b7317222d94384858b2b1d161e5898b0d0b163d62221c88325ae0e0643b8875083a39b2150c223054255a406985250f1e44c2150c223054255a489d888306510a86ab493010ba238bc03895690446220c01082a115da214433086890f762cfc5a8847114a63294a0142c19cca2e22111c2c10702452451c8ab701a6220c1118e2f0b0e2e0c5c28a43139e2be4499898713660aac7f08adf269e2cec2218b5c844700845b582230c662e24160838122922c4451c8a7b156e034c44180712b6a030c1e1864b170a214433084ff0d4221e443a8315255e10845768bb68c9701c40108b6b044625041c08b112b6a37d40b2816302c20f0c4a6888301a6210451c8a7b2ad22e0c32587150e2e224c47b876f14f20e2c75784328edf55a471888830186034c01082ab1fc2178c35086c11e25192e5c1838116220f0c3198b890582452444188cb2b1e249457c82ab0c95088e16083812292088c71785871b522332111c935125225f43198b8905820e045889149147229ec55b80d3110601c41e1835706aa192c8cd8af92aca2e0cab48aed170a214459d86610d122d3406f80e720522ae4111464b87023e7c32546338702521c31995b50ede20eeab48e648edf18cc038838116221f3c0108b6b229228e453d8ab7170611d4732879d05821b8438a87170ede24a449a835706aa518c058888e8edf250473b8df48dc3)) (q (ReplayFast.packedGroup 6 0x2774650847d0212136a23eccff15a22bac54d8a1d14be1ef458a87f30e3a4ffc60283fb002a27e4034842d09660d2c13086d5251607c423e8b09149e2c1a26dcb171632133c58584d725f633fc3f9871d27fe30141fd801506fe090c21644d78d822c3a267c9db19a6044c2c591eb1c7a04441128a23090e1a8458d84cf07f64ffc97d44cf8226279c4548a9b143a297c1bf8f4300d2090c124908d17721f1458a448f88860e7c568848f1616044c6dd8b05099e2c6c3ab885a899f2c3c25bc88109d1123e221839f05762c5c575848f161e1e1c3168ad11536287452f888122961b04a0d8d2f0032477458a80150702107c6668d09160a4b5c5848f07160e494c7688bb51e3a012408582450e32237c401448f85762c5c575878708862b4458d875705e21f5c82b8b0f0e3a425c4f189db19d6323443286a1091e2c1c0248df704861e6c3ad448f895611766848a3f0ec1110e15d8cc3162d0e7e15d8b1715d62c341cf8cc315a2044c58b802116360bc43ab8a9b143a297c92f837f103a0bf441789db13ce323404e88a91dc622fc5888325098627621cfcb0b05762c5c5758b0d00422c6c178875715a20e7c221871d1c521174583847d8c062c3a22ec32f0fae2a6c50e8a5f00921e2c41989e313b6279c6758965179a22a48d98f3723da286c1218761090e12c426584c90696152c2958b05177213843d04443961a008482b439f961a2c2c15d8b1715d6008458d82f10eae008482b87870e3a2c3c7148cab065e04246d7435b841601c215dc38b06b62bac1cf82bb16150e7e568845d1612110c568839f02262c6c3ab8b0f10b61844586915f260111761cf8b07022601242d4858308862c6c3ab885b161a082c03892532a4624dc49c89350e1233ac47989fd0bbe218c24387d70ec21d6412187631bed110e00e8b0e873f1e34421861b161d0d6e587801d062b034c58d42f190ba1d5c63d42bb87162c3c30288411622221496e40d396262bac42e877101a507263b5824d2a3635420a3c595020618140a381c905761b94343868b1862492c74a913f0b950aee0a381c9110a1654081920d223e0aec228847f00ea4a0ca5b8ac90e4e4f0417884a1284d0bc690682bb08a2447c081814708fe01d494194b715920724442801d27aa30c49068451110a0e2c722874d1fbe1654302953a8577040c88f85950c0a4b842fa82918d86420a0e4c595020618140e492e10bea1b0c14890831f9d0a86930928319d907267fa81c90b2a18148a141c98c0a3fd408181c908fa450403a853d20d107263028ff5028e16540818a69151a1d342589283018e209a0a3c595020618140a38ff510823e541c286870f320a443a681c88523165430292e10bea1b0c0fbd0831b5a11fc2e541478c0a1654081814725c217d436186e52106447a0a3c8850c0a040c00e8147193a07dc14886610d0e0a845f6921506cd0a862ca8071171a55bc70c8339211e40fa148d20d08ba447a0fbc605028e16543768e87052207dc88f42918c0a1bb474385950d0e11fc2e581f7a88e023a0a3c6050b2a040c0a393e30b9617148638687263218142ca8cdf265a221400e883700aa4cdc04b8095183e07dc3cc84b7046e007c1338291284e202405587b483ef16540e4c4b11cad051e2ca810322821144343853d1d0e051c35f8c1f104d051e302859519be30c40e48fbc820718140a38d1f2d4e040c2ca922527d61b9434391412495040e0a386051a3e221400e8103054207dc8c482bb1edd07deb53860505e21fdc3fa875103ee005215dc2a1028e5a9c3c7860502061f1c15d42f18e3a0b9627b8e688577082c1a183870256007455b8a7b14f22d345b582e504de39941e08e6f06d6136c5e942a18206082c0a383432d4e181468f8885070e04ac00e87991df24f54279840905761f1c5c191c51c920f047328fc3291e37647b080ee8207051c3028d1f110a00749ea8071020618140a38d1f110a0e1cb5387991df200cc09584f305420aee442860517121a545b942a188060f248688e48820718140a38d1f110a5a9c00e93d5020608364108c288207051cb5386051a3e0e1c3c780570f1e01c44428605003a083453c8b891f1625347328935020508361068325099d08365c6812b0ba208341e483c715162b1c8c48103126a25344fe843b1a06105401790f082070ce48d98fc904860424216810302ae1bc40f285f70ea20aea106c435129a252c4a48935127e32343e38a8b158e0ce47e4835b1dd1051e09586050ba200740a582a1041a221442096b7233a051c178896f00e24b5c5c6831515d6297c54d8325207e24fc42983c114960e6c4a68949126a32349ac835b88362f1c6818bf2862b16ec03842f1910a467400e8b8b168a2c6c5818b5706b6250400e83311596293454788850f961f244b78071171a0f0c4288e090cf21c4438793ed16e9051e442860520e61a240a387070ab24832106c01d27aa4c240a583310c0a102481f82a105e21e3c0a5820d08124c24302831525c217cc8318109023e1e9c49a89fd240e0e7c85b8f5b0e4612b4ad38014862b0074690833118e2325420486050d4234444fe8a031c1624d418a88a900761f1cb068b831b0a00b44fa88690b563be218acac1126a2e245c889f1090e17d40848ebf0f4d083600e82a105e21e3c9848071062a2e7c5c48a49158e) (ReplayFast.packedGroup 6 0x32546c28535127e100c6a0818b06660f440b483cf1a42534c1ab80271176241461f81f5000a1f1c116416985a62b0c0b4843995960074559416982d22a9c1698ac30146028464a83cf0806361421c8661129232342d580d7064d16ae7608aab102a2acc6248aae85a734841e783331e4632542d58aaf1566348402e805900fa01fc02d807b2d5605a45538333187e1cbc4aa858b05a62aaa2d5c05d00b201f403f805b00f65aac0b48aa71a4232541e78597109a19842e491e708c630fc417873513c62acc4b2860f20d50b4e7fd911e82d332540b48e2683f31cbc0fc41698cca319c03e807b00b224fc69083cf0666104c1ab94d31a82037c2d5816912aa23bc48f82d28cd719ac67046d59ec6023a34ece6f00290cfe8bf837101ae32d42dc41239c8e31bc0eb812286031c4419f88ca8547279c45488eb063e004c1ff87df05460c0232ac89d116e23bc44b844123dd05b62d181ab034e05b428c80d48c9f19d40bc86bd1b01063e0c78193027113e65e38c2301150fd607885ca84e3007c392856284b3168c0bd865d2cb2096212fd4fd0daa295422a80530f1a3adc341861b016e1bc43eb82710e3a1d6c37e820b0d3a108c41380cf04be4e7c6b283f50caa193c27c86fb03b51bf605b86f10fce1fa43eb86d514aa11543c686fd15ce3afc5b28e5516e51bf677c92a50dfa3b8c8d88a73081229f45238a31155e33e2378c6d514aa115405b835b0de234dc77586fd93fa26243e38ecf15be37ac5ae46f1816e0d6c1058071171a34dc50188a90f8e0f24506435b95ce3afc5b28863022627f46e0893516e636ec1ad46e1aa361fbc20589b48dab1b5486980b70fc21f1c57c877108120934431823113fa206c56095208dab56bc05b46c79d9e1a9465c46c596de19945a8469d8b46209a34ac34b104d1a2e3c685950d391a0e8748e868b3316642e485c501f64e2a0fbc5950bfe492c2fa81d703ed02de5c080b7171516b607885c8816f4f1c3ce85ad168a2c0c3c48057149a2a3c3e38b9f110a25bc429857f00e20f0458d8325044e294c49589251a422ffc6758bcd127a252c233808b04e62ba430f8103171a2d9ca318245049210cc084811503ba0544448889b034e23d449083f1144e0b2c0c282a9016d16b62d6864b971622149e945ad971616b458d857f27a518ce0e8801a8bc70d0c7be8a888b5b178c9ea896f1e2e0d3c7cf85ac8bc72e2c30d878d1e364f4a2b1c7b30f6e158c28d45ad8bce3c822d0cf8110110c461db8ba517a60c443ad44ed84e213b22cfcead0b5a3dd227ecb5b16d22c3c27e8adc8acb15947564575811e0db22accd2b18de391c7bc86e5223d152e6358df6815b3b8c62f80ac8a57346c6fb45258e3e1c8404742718fb609c47328b9684e32174138852513aa3372292c85d04e214947e38cdc8a4b2174295885d198e17ac27f8d990b0a1f6c215852516c21a945bd854b0a06168482b454b96c2152c0338a948a974824ae1452584e220f442e860519b909c627687db0a4a09c4a138f9f16f51496a1385eb09da13fc42e842b0f1a16142c58d990a962d840a38cdc89ff1f6c5b7427189da09c4a13885d09fe415c033900684e313b46cc885d085612043c694270bd613fc82b85250a962a0c5208abf16de2cfc571847104e232844aa87cb0b6a1c3c38880db112e16c40718663116d09c6276842b0f1e2bf43c68b3f0a4a2b8c024885d090211c43b1896104e1152e3ed84ec8a4b509c276885d0a4a14ae4428cdc8a4b13b442e8f2f19b913fe276842b0f1e1e346cc87db15fa21742408b3f1d3e2b8c27f810319b913fe2768d9910ba10ac240878f284e17ac3ed8a8314822afc5b78b6115fa1a945ed44ed89da0074a1d44fd8b160cc491844f7844e0c941e1935489db2e643dd848089d71844711884289d34bcc5c844db8c0a167c97085f50d8636b226bcb8119ba2f1a1a2c71d1c523a1c1a285190962003c36c44cf88d61ce2079c0f301a9096612c963b0cb219742b0801484b305e46014099813209646ff448f8eda2eaa23ec8250b89110e35186a711850dfe3f386a91c550c5635093fe80d30aec58b839f00d22c6c82c82f080d301a458c82bb073e0c5218dc87510ee10746da431595d62c5c58987751062276c5e695d5160a093c587406995d60aec58b839f16261dd4568882d00d22c34010831480d3276c6698bcd162e093454d8a1d00d22c2c089858b23d604446e3406993b6323403486a109ae344458d4069962e278c60689db179a0dfc087810b0212279c45489dd194221243ba824d1536287452f84431e860de440d833b0e8e219c243855300d22c242ca85f880d301a43328c11209e04b418d44439536287452f83fb0eae101443e87d70e923c3424389ad0bee2c1c30193ba86ff1dd4126837f06fa0fec3ab881b09ae3c44433439f85762c5c5688aeb1536287452f839f0886123c58c882f13ba276c4f38ca1192a254c64688a9099e2c2c23e8b1b0eae48ac6858d1117ee340c7a180690d422c3c26d810906f60dfc40e833d049222e45dc88ef116a224c0b3866909fa18fa26dca9b143a297c6848b07149e32ec584447d95d62b4415d8b17073e110c2478b19105e133c58589dd192a11f45828b0f2ba6494c1378109199a2c2223ecad105762c5c1cf848f16322bac221882f099e2c2c26b89e71152))) (q (q (ReplayFast.packedGroup 6 0xedc15b83b902d601e42918e8502ea1c8c21f80a51e7e4ffc01087b110a61f5c43f888101a221643308edb0a7e15045bc8b4b17463a144138dd9105627746508581076e0adc2d980d7001a28441b681390c4a0e441428be68273035ca47823a826f348c57b400d80b220ac4ee8ca10b6200ac2e389db19a6278c6068b5b16d22c3c1208f0d001a1c2c2ab40d190a6220443f8b7c814b0afc15b817502d6143c03c40a3939a2d92050c71d0eb23d3c22f87b0813f37c43e386f080ff1e3c3f9871d00fe0074a7e407f8eb215942cf407d9b6a4fba03dc66d1f41017698482eb09e5016e08987ec80b3132c1ca8ac300b22abc04f83771b4901661ca8ac3087201ec03e805b00fe016402e84611fe602843b28ab6814309dc555807b00fa016c03f805900ba11847f980a3014a272a04fc3951586027c09b8a9a813f2a9c04f80e50141027e04f80a195660e54561846100662abc5538277155601ec03e805b00fe016402e8ff301a200744428acb08021024517409f872a2b0c2308033155e09dc555807b00fa016c03f805900ba3fcc04f80a102722acc46e801d191a22945654277872a2b0c0688a97014209dc1c2838915362a4c3258ac7014e2a9c07283270865192e0688a97072a2b0c13b838515360cc41c48a9307b21cd44a6894b125232541ab8d8301ae2a9cb208ec084ef2acc3258395158601ec03e805b00fe016402e888504ee2b1a325c39515863d7c55944618996034454b839515861e3c230864b1565118623080d1152e0e5456180a3013e02841c2838915362a4c204833108762534470893524be2aac05396a9154d11861ca843915850e5602d805d00f601f403f80592d561de402d805d00f601f403f80592d5620b44f388a90ede1f5c3e38ac7072a11845654395814602841ca887711022aca3b7c779175a320c896474d821234223a3c16f00f108ae11587388e0f1c1c393d27f046603da383c0fd24fe08dc9d340d18e4e2b0c03d807d00b601fc02c805d01a23fcc3ba882b13c633ac03d807d00b601fc02c805d01a23fcc3938ac30eea1c1a393c72700f601f402d807f00b201740688ff30ee2028c05289c7102e1f8421c472780f601f402d807f00b201740688ff30ee21c9a39ac3d91b611c9e6a3807b00fa016c03f805900ba03447f987078146027cb02465188ee1712068c0d100b6017403d807d00fe0164b55805b00fe017403e805900f61eec5f045b9821231ba068c0d1099731d456344618812583213bc7c72d55034655b82771586034409bc57f1565034609b877d0e3a09a454d80d1121e33ac6a38d21129e271c5298db1225a2a7c1e087d7261a21643ac87b117ca194213bc77d026e1c74051809f175a278c4e48ceb225a32fc13b41378b722b0c02d805d00f601f403f80592d561d8c1348137153603444878d210f8e2b1c5298433953e25bc55941378b722b0c3c68aa300b6017403d807d00fe0164b5587630146027c09b824304ee2454632906b08e22a9c39a8fc106ef221455941378b722b0c3c68aa30ec61c7404f80a5026e24546a38c65138e132c24387610fae44b209bc5b91586016c02e807b00fa01fc02c96ab0ec6028c04f8277207204dc3e38ac715660dbe4428852826f1d8c3c68aa30e3a027c05283c1026e20941a18e8706c62a7c1b7906b0996118c238848714662a9c3b084610b9a172c30887ad106a3f0461b436f878225a445490d6826f1d8c3c682190146027c050870706de0e1c41b8a930e4e25a447388a9026e0ddc2194727954641ac2388aa71f821cd2383caa30e3a1c1c39b906a8e0f035c04f80a112c225a465088e702722a4c07e8aa708e21c1a2dcc72713c633ac2dc472780b6017403d807d00fe01646df96aa8b73016c02e807b00fa01fc02c96ab10521d8c13480a3013e034413b9039048608642dc883113b632345e6879b0e8e0dc41e087268e8f1c741a18e87153e12948468d5b15951cd63e38ac68e4f2eb44608db08e3311dc2e547138e3a1c622dcc763207209a4068805b00ba01ec03e807f00b25aac38985b91d0d1c6625887610bde3ddc2fa45b981ae1d8c04f80a1106227744f28ca11a3204e454980fd154e1cdc2dc85b50cc216141418aae8e27035c3b19039013e09a4068805b00ba01ec03e807f00b25aac38e80a1106227744f28ca11a3204e454980fd154e1cdc383ce3b0b691c1628587b48dfb2dcc7998b648df71af432c45e782d23582289c7230a323a7414144bd80f24cb468340b7816e144c25e93d48a271bec5ab8b81016e00c42f3878f0dfa0e141c4851316362ba4302833116ce45dc1ec83c3173e25bc59846fd816e179c3c78b8127aa192e442883e8bcf2e4c5a286fb16ae00cc2f38b8b1702192c3e38b9f12de15fcb5b8b3116362ba407287128c97192c5c046fb9702192c37d8b810c222d1405b8841107a0e143c78b1b1716051c5c9870b16ce3c9c24880b70712369c57446fb9702431c33a86110be24424aed912113ad024e28c90af012513be30184ee879f57042fc41699a420f3c1998c7102d24d0a1e7c3cf19811bc65a6866516d516ae3858b5c87a32a1c5228bbc879f0f3c00e90ec83f30b6c9e181f8879f001488142d387a2001464a83cf05a62dd41378b5685a70f4464a8849003a0b4a1e8c0050042440a169c9911c4d062e79185c8800b) (ReplayFast.packedGroup 6 0x35ea327c6170b9d191e39287b682db2d942fd8b7e82931f5c77784ed135905160a4859702da19fcb4b90ae827b051409e85ca842b2e745c589b1172505b632794fc829305e40b68d810cfe51ec010834b22d6052415b8d7107c6193c0ea86610b2e42dc06a80d716fe4a34587416d82920d2c2cb81d903ae1a640b690ae8293165c1a58097029207640bc83bf042a191a4d6c7db172905b60bc83b922d61444a0f816d00f113468ee914b0ff61fe426849ab8b4605ec32e47fd9036276c5e682470ffa3cdc38c4915ab62177a46ecd7d126507b605b8f971a2227f44c486bb16b6177408488cd041e02dc0f680d311ba1c2c48a41ed871207b24d1cc1716b52686585858b161925a67968b4e8b5716ac5af46c784d258e43f086c6805b0b5c49a802c92cf1d642b1496198720b6c459494f8812044c4d0885b1619251605b84091d9a2fc456d8a2f15a924ae4608d34910728c44418b6a920b1bc42b1404188121f84482804115e5241648287e1049a3a449268e0f13fa24d45608e52923f042450181571152077421d491792de01c248ac6bb147a3b4c5a788b515f5241657a8aef145e2bc246ecb8315f25ae458848d9945a2d944348b0a917b2f8c5e9474996be2db47528ae08d8f093443089fd126a262456087451e1a1d2440c881b0b1228b459a8ad911b647b43778419021622f21e8c6c727b904e65c880a309d24ba473a8c68806f00dc09c405980b20f420fcc05903f1195601b80590ca9012e01b80590095232601b80592c95110e01b80590885231e01b805923fd072602c81c8819300dc02c80c8881f00dc02c840e85eb016401b82f4918700dc02c8bd489c3016427048c1806e016462e40d9806e016406c48bf80b2276245ec03700b226b20ccc059006e066245dc03700b2293a123c03700b2091a120c059006e090245cc059006e271245bc03700b2465a434c03700b221a245ac059006e2f6a24bc03700b2125a459c0591f11174e01b80590ba5139601b84e48c93016401b864887a701641e9415380b200dc0a9489f80b256ea44ec0371f75226e02c8dc2912f01648224893806e0164773402d806e01640164891806e0164554488f806e0164af1488380b22ac226fc059006e137a339c0590ce521ee01b80591ca121de02c8037119121d601b8059142521ce01b80591f6d0b5e02c803705ad211e01b91a8908b016401b8944818300dc02c80c087c301641f041bb806e01640dd483b806e3fda401c03723e1087601b805904391ffe01b90948ffb00dc75e47df80b246023e2c0371ff91e9601b904c8ce3016433847a1806e016446c477b806e226a3bbc03711251dbe01b88968eb300dc4484735806e01645dc4719806e016446146f180b200dc45f4697806e016444f464b806e016445c4087806e0164043462580b222722e3c0591175019602c80648b3f016445b456580b222d22b1c0591165152e01b888e899b016460a44cb878643ba264c777195d09ae02c80371622452451c8af904d62e2224dd1210a7609c2230c059006e12446c58830887f4cb488f44398d424b7a219c339165910063c8871d1bcd0dde2168a2a86bf01d42b14189899a17d205dc059006e24fc19c8bc71a22104c7e491b90836155446c8087017602e449089551dd20e8416887a482d7257424d403d87320e840c4908680773a1c412861701fa1c6201cc6bf0d86005201bc039007a00da01cc16b150e330c1bb8a7f007600e41be832f17de2a0c3dd8a7a807b05ac543809b0b0231dc88d4037807a00dc547803b0072276c5e68da2807b05ac83c403794f629ac0b58a87007a296c1af802114e6161401d80371b7e1e044ee8c5104ef32846db427589561e445d78bc4807b09d4537837714fe00f42558791175e29dc3608bc4823b1e44255860b023900f6535835f004229cc2c2816b150e00dc01e8a6704ee16c44bf896509921dfc53d435f804229cc330866514ee339c545427584ea29aa13bc47114f509d62e8816b150e31dc1af416b94ee0ddc53f816b14ce1e3430d8f1b04ed05ae53b82771f3e09d45378037007a29ac53d84710ef613244af8cd302d509d61bb8a7f007600dc01e8a7b080240c4533827514b61e0c2198a6b08e2152c264443386ee29fc2009031028e29da13ac27514ae0ddc53f8401007600dc01c85030f1e297c7fa846114d509d61bb8a7f080240c45338a7b007600dc01c860d1c22297c198843304ea296a219c78f108d09d63c1822704e9100653b8a7b110a10fa1bbc43308020ddc537843914f61da43b58a672cd2296a230c3311b5510e621c870b14f510e623084392c011186b008a7b137231941bb8a6f0866100401b803d14be1184b34838514ce336c8288a6a88c358044dd8a5b122e00ec01b8df688031184543876d08c22a1c01d8039105a278c4ed8c0d0801118601d8a7b08c22a3c26592431a69132e52f8461151e29ec01d87c70fc234d45458c0d00ce27fc5e38a6287ef1ecc15f83f688c329ec43f843f8f8e2a2a21cc9bb12761a5a200cbcd26ba58021bbc377080229cc2c5803b007200f453d870b230510062008433950e00ec01e8c8914f5100639d8a7704ee0e564428f1686ef1d9453d427795161f1c53d416b8ba20d7a094c0fd24ce1c1c028838303ca3a1c094815482730ceca9240d196ba367456f400d883e)) (q (ReplayFast.packedGroup 6 0x28845c48a4904160d140388b652a320d6ca9183cd015a30d43f487a50e69062e5358ae71d7e2e7c0078b5501ca062c316820b00e20f0c5f88c2f0d660c9c0ef88c68317003c5aa8ae7066203941a78a6b1d7e2dfc5cf8a2106de3b2c2c281a30b6a328481f4139801e2d545c48b9100661c2c1b785851235048e42388be801f04e4535800f031617fc140878f10023fd437681470246391c3458c6f296e1b944de42818316003c09c8053050201160228e471c061e3437444118c9623ea0c5c18b16020c945bf861114d62e7c5b2800f02722b9c8c48ebf02261c74264878d10b62dcc2cb915f1cd21042264c71d14d63afc09c861116ca2e7c421838b08220d0c53989f501460c4467b83c1129210d2208ca6b1d7e2e7c09c8ae700e236ec49a89fd102a34449b88de10d42165c62484112ace023a0c5cb7f0c222d94007813915ce29ac5cf878f24222c6475f833124c624cc49a8d2113fa20549b88de10b2e17c40c58a7314d1003e5358b9f001e56ba02ec57300ca25da007ca6b001e0dbc5c48b910eca1c2c2748b9f099212fc30a805d1d7e3db4198922f13fa27ec4aa8b65126a2b042c087a7195234ea264c00f14d636e4140c14716fd053630a8efa801f2dfc8c48a6b09d2003c279814d218e11dc2318c490b2e3e6ca27414d989204e45358b9f05d61e4c8558ebf100a311ca9a86a1126a3bc2007cb8917221d943858a6b09d204e457384bf29fa051c863846309922c048638611284e003c64e915e82730534535919f111229ac0a6870324f21d8c1c4952d173e040c2758138848b4cb42e7414d829a29ac8b0414d94d62e7c5808b891f4e2c647b8814d1042209407b9425172e0c94a4582ad057e0f0445e414d9f4e2c641988b01029a2e247b88a6b173e18640958ebf23120c94a45871d055a1a541eb8245121e24cc4a589fb0c4210ec121806b0e262d943718648848b1d8c5c48a6b173e292469089531c2a0d6440c80d70b92172c3308bb30ea622fc389800f108e0dbc05180b30c7505365808619171229ac5cf873f1d7e0e1c58c8f71066205345b28595048a2e4467a8b430f0640fc6908e1514a61c24597869505022942122c3310489053639f83870c32053441e424591ba2fe20a6c5d116320cc45c48f7114d63afc5cf8b0114920c9495188892312053415683d714e60dbc05186f9245e0484122870f022a29de3ac88be94e71c7486386750b2e0514abf869508a237ba277c4ef006529a61e18070948f146c3da44e38f660c2e18584e2942716542ff801d0042509c52387f90ff600546da8a13249648345349063249e275c36d8e69264d291ea13801d0042277c52385950bfe150429d8a690b961ec436d8723011d291e9138a4694df121c69d4a6b803a2dfa533c7cd0ac9298e37887cf0ac5259e06f80e712cd1dee3bd8f7a90f727744ed8d01179a21ea406c80d2621142659c850916f112b62568ef694bf01449114a5b8d223b6c33f938d26fe08f252bc6911db619fc15a8270937b20842e440f980a20e0c07c89bc8f031e041138c9e839f071c0e78156836f2dd4204836f16e20c9453689db13ce3234454843b036e34dc3f487e710ed293e3f08e529487130c45f43f78e4a0fda1b7ca4316d22dac3e3836f16e5290e1e08a4300e22da41558af516d61b447f6894d1252294c2bf8b0c9487290c368419b86860db41b592711c6635c46e7819b003605fc0774a4392de2da24dbd6131ee5227e3f3873491071bc445f42ab96d20aac3c786d1113e2d245b5801d110a3c6c7558eb70c0a02dc6e98adb166e2d64586847119de0cc44db42ab8da2212444f8b4916da0aac5b4801d1e36186c30280b711062cda217c7cb116d0aae5b4842f0da2227c5a48b6b110a0aac4208adb070a0b0c586442f906a10ba441cb590fc2220a217c6d11f4a10ba44fc89f15b6290c8cf49dfa41a3b045649405176650aa4bdcb6b0f8e21445b9432ba41a0cac760489f96d62da44ef801d016e18445b58a311efe210441e8b37070a1d8c3c78b0d028e2db41988b5924be124444f442f96d610bc5a4897b161a290c7bf919f166e2b6c527878f16da2da400e8147016e2d643f08e5f081246ba527c42f1692290c41e861116d1291e2ca85ff241a2a3434d497b92f6290e5b58b6913bf221465c497b885e2d243678fc116e510be5b4842f15b6187c3688885233510be2178b0d0d9e2dcc2bf8b6891cf4cac431442f81ca2dac2178b3713be260c4978a4316e62da44b7836f00e20f044bd442fa3ee2dcc527897913062f34473892f148e2d640728ec724c610bcb434a478f26291a527d1f716e61e4c6c68b59148f11145b44a43930624bc7034a3f8f7a2dca104c2091bb11b6636c834a922b207461e8cd3122928ce0f292e502a128ae350865b1f2d286e49a95d086570cac564408981122b9a509ca85159127d61a182bf1ee51f561e490a68b8f171c3ea47a985d6185468a803b0f51023604680f693c31b4c98549d98b2a43da4ebc077188127561c193f0939f1a246a549cd811e17224e5c4e50e6914ae59c8ed115ba2bdc024852a938f2b745ad81131751271607e83830c2e0144b21936b02a91d2e38f874a8e4f209439349bb8d1221624dcc5f327663a523c4cb390f122bda4dac25b1ad113265a18b6525d2132468e90b2935b1bc489a469983ae) (ReplayFast.packedGroup 6 0x88c93b90df21da007405b8333111e00ac8bb8a2c84bf21242d490ed003a186c12f800304160dbc332826b1be227cc4be8a8124ee0dbc42493dd0cca363486f425f909216a4876825f04160dbc332826b261236141ec826593e624a4132431386623a8a132d18b0e79098e13182650626584a135d0ed003a02dc42485a904be082c1b7866504d5097e30d801d0007000c12f43d58056009c2db400b801614148f7439589f644821adc7cf0ca900d63c68609095600d2161c71d1cc90aee059818702cd09ae3e3826a8557574420991ed02ef10544634141851e16d2056c7cf1175028e00780a3028205dc7cf80ac8317235429e8578815b0074056857f1612062c585858311f23b32103c8910869062e442818b223a0dba0c5c605015a081c222801d016e01c4201858503161e3c72192d725d9062e05682ba82ef050400780a31f3e007405b807107860ccc1a78403015a05dc56f8b4d2cb603944928d21191a2f3449e894b1bea400c57c818b05560e543c784450571062e2c291530c6234420bbc071003a02dc0bb84ed0bd60dbc0c58da906662f1c4fe88cd0b0a3bfa0c5c01d0bd60dbc05b8333080602b40c5922f102a1c344fe844915c5062e00e80b7227616ec222417780e205dc0c5807107860d3c056801d05862b642c1835b072a2514570435b803a02dc09d888510a60ccc1a780ad00aa16ec25089b521c24d9414a82430df24474155418b82ee1e7400e80b707860ccc20180ad15ae2d1cad58933127224d40898d21127e34644a6885b1b4243742604177803a02dc0568885088a1814420817715ae0f0c1a78403071630bc3c78f15178d05de302834f015a081c222801d016e0f0c1998403031605dc6c1878f072a2b8481f8f2b0e163eba0c5c605069e02b4103801d016e0ccc20190a4828325bc00741018c0a007405b92e10bea1a840848e4b10d502b647c88852d6e187c0818fc723363cbc4b7801d06de02dc4428071171a16ec5758b0b064a214c40a83c12435028e007888515da186c78d879301463cbc00e80b701a6007405b813b122d028e00788850c36210478d87930afe0e2a007cb7f015a028c304810100062c643c9800f16aa29ac277836f0b0a2e245cf8ebf066205045c884ab12d609d41568709087105063858fa91ed904060078b5514d6028c05684ef06de16145c48b0104be265c58c833102022e44274870b19a904060568a6b001e2e7c3c681411d7e25aa051cb7f001e028c1058a6b16ca02b4080825f29810406007820b14d62e7caa380ad0c3601c45aa80032a5a2c641e18e78814729ac5cf80a3031629ac08042c982ea0ee20c5ca6b173e27f44ff898913921bf40c587e70a8e0b2458089971d510b26056800f14d62e7ca96835a855b1f5c68684ec83172e240078b5516ca29ac1b789fd12fa0a04a8c8b9f014609243e5818a850311cc3318de2849327ec4a989fd12fa199c2d981870c75062e5b28a6b06de2e7c4fe89891446280c45480a3001e54645c48a490ac63afc08a8117108e22449d68de507c210d209ccbf7245a1cd209acb5513223b12056c13903162e245a1824916021e0c09c8a6b173e003c5aa8a2115ce01245bf860516ca54645e18113186a122409a80e3015a0dbc5118987131632846758de30cc6087404440ad801e2d545738249160204e45bf86052a322d0c5b2843117222e244f480ad163109265bf82490f1e0a0409c800f14d62e7c30282ad16e617c410580430e3a01c4413833915ce2d94089951916aa2884929906f126624e43508ca111e6376cacd8d9d090a3cd474342ad95ce2d940898a6b173e3afc42d4249850204e4007803316fe18141248b64850304e40c5c61f16fd04e609c818b05021bd4580428194d62e7c0078b5514422d0c5c48a490f060a04198822705920f94105836f1d7e0c9445a81a3055a1aac35483d507ae0fde39a87c90ac90f9614080711712089c5a1878314d62e7c0078b5514420f0c902894d20050b265c48227001e2d5440c85850e722dcc4d7820b125e294c038428184d2062c09c800f14d62e7c58c828116e6082caa382c92a320d14a1342c9801e082c038833914d60e1c134805702562e7c5aa8a211686509c1a28b65079a0c940d182c9129a27f421d84c31dc60c9e20881e2859325f449a85b51b12494a140cb7f0c5a04e458c8a6b070e09a402b8b9f02063afc5b2832526e2247c42d418b8502003c5aa8139144209a4a61944e8273003c5aa8a2116862e245358ae71d7e062c5c880330e161da41b7858502720cf41648049049a34c419388df043a198c2d8897f0a5e53d2193ca1f0916257c61e931a8593062c1404139801e2d545108b43064e29ac019836f0b0a2e245c887690e162e7c524813912aa0b2446580e31266198c4d291b317f2094c4b04327801e2d54072833102710a060078b5514d600cc1b7858517122e443858b9f14923db44fe89fb135225f456088cd002224ac66c424994d60dbc573805b173d062e5738a6b1d7e2d0c0078b55173e2e24524818b163248448c48b01064a1c74056836f038a2cbc73482491caa2d92124c3671bb20f041f283f7086a1f5c8a241c58b0a012446f83390346092444186ab17ee077c08781c51405092635487e7275a1cbc27c41a38fd2092446d40ad95ce2d0c580804914d62e7c007918916aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32345e688a905862c3442c8d4b2c160f045918523086e10d477483391a06106c0c2889085870dbc5b8840916d62eb45a487c716e63784518806d0f962c8c42c89db179a1e9c19889e71152277469083c1271a10dc1ab806b0a4604b40c682c28a170dbc3d18b7087a303dc32883d089f303dc328836689931b4426484eb96ea220427544ef8b3203c2275c3f3241213a6586806d164513261b78e0116e113062c78954814b0af415b80a5002a142c8c687468523391c6378291223d121631288fa889303dc5dd836687a7105437883d281f3185c07c89c485df101c39a41f59cda22320d8cd6d0e3101b61fe806c8167246445f406d878611244f388a9086e0ccc4ee8d2106ae063480082d51b2624fc1cc8df503ea06c4059806d05dd117e38b876e88930dbc7d6444584ea2cda012c3c906de2dc45188787064a3384416802513ce16a445487cf0f9a0bfc338443996d600845c54431822e0dec0e18df2882316d462580e887cb20bc4ed809d1f1a24121ecc3492c990f5624f84ab1bb217e21e8c0f70b8a172423d80f500f10d9e07b89cc8237014414a811b04b600540788a3285070514141834b02f60efc8c882bd0029096633f8367069609621d3ce8715110d9e33f828286b70954202837880d7279c45489db179a101c0358436862f203c06481b5886a06d421e42d38eea093487d882c804b29b419289e711523f441928a6d13ce22a417f878713c627243e68ceb004a276c66988491322198416987cf22ca158c2b2856d109623dc4ba843d03ba06d40f183671c560c5c4e9866506b6151c2b790c9166e2d6436086030dfd0d6e1ad86f086cf25d43ff854906b70bec80c8572862f0c9453689e71152278c4e4878705fe0b4c425843d036a1f3467580250f9e159447b81e303ba1ef4362856322ca276c66988491c56274c18b86bb168e176c2ee8547025e1bc417d8df6862f15b41fd89910cc21b0437f93ff0c06387c599856f009243d437842ff87ba5732169c78714da278c3e6832519d600944f388a905a606d4425843c804b0094014827885a70bfc1fd82d314c62d2442489910aaa1f8c3f385530fba387c4e982970d8a4ffc3608b5885a729b44ed8cd30f0e21244c886650f9e1ef42b185650d8a1bc4064837f0aaa154c70f89d327fe1b0435d85db168d0b0e2b295508513078c21e426b9eb617e212fc01d16f105263fd8db48207005436e85f32106453c2e485cb0e5a58ea06ec7930ca502b615f8e850eaa09c2016d0d3015a007405b80a10c22040c06e86750059040e00e80b70c221654198840901ba40fc33089ee815b007405b83d9015a54b486f8409192d02b60508147003a02dc308802d0cea313c056402d816e102442493dd10520dbc1e8858b0242228c01640dd87b20cc420480ad0052281c50c40ad881221a401680d70b021722050c0031dd5027e5fb90810de1022e58a80e515c501066a4845e8007000c87685a9011601040818e650e3a00cc06e404181160b0c2d4803306de199404f800321da007405b80ad04de399405083c1070a0be46b78367008102b642485a900660dbc3328585000613cc86f808b0e1227cc4f6897d119a250c1ea8a61158a16c419c833d0676038c1ad40a1a1da007405b8003109216a4019836f0b0a027c332808b0e12229c4fd882304de39941e087250e460db406b8dcf296e29844bc88cb067201c468783fb102a4f74302813a8117027c2d490ed01421814045836f006648441a28e648117027c00190ed0142040c3028849003a02dc2c2814913e627b44be8d47191a097c59d8adf14c22b14071808b24222e0c8408bf70d661f3cb55408b967619942c283d51ade2be4024808b1bee07cc056425f80061614332884917f613ca0a4c665013e000c87680a1020609bc73282f9078239a41b38fc31bb1028604f85a921da028430f838701ba00cc42b85a921da00741058071006602dc41487c715f229e494087d512920a7464681491a6d037642480dd27b9066e058837a81bb0dbc33290ed0c3e027c1c38843003a02dc35295fb033627ec3e380dc83370d0c33285a9192a254c13790110782056c0cd836b2c76343c1448316814343b400e8003109216a405b80a106de19949ee86a50812219442d89fd022625f456f83a72805028673285a9041601c419c90ed003a2e34019800304be1f5c84d893312964a040508acf17fa2bca050c78f0141097e19c90ed003a02dc69b89fd0f8e24d456f925f16b901062c285a904be01045af425f8d4a162462f8d10827720842fa85f30d7e493a06ececf1a21027e5408e65000621242d490ed003a02dc06e81030276082c04f89ed191a0f44688413b800643b47328a8101ba040c30f88490b52007405b807104460b4c1c489fb10ae344401983d081bb43b400e85a9016e097c019820b0e3a01c496b8b8d05a624cc4fd8379178e037409d425f800616a4876801d016e0dbc04f825f192a18140a5831281bb1f5c12180dc84cb1a946468943013a04e431d891302cd097e316825f1616253c568425f84be350c56c425f8cca47da001d0ed003a097c03880b707ca04ec12f83e521da16a413584ef06de212400e861b0006574c132826e87cb43b42d48849003a186c001930884d721242d490ed003a186c0019309109216a4876801d0c36000c12f95d300e2) (ReplayFast.packedGroup 6 0x40c7b183af0e461edc00781031ec603dc12c80dd07f6114c28a8143016e107423e85cb0cc2035c27d8025251a2c2c4d086a51d16205220ec00f0c2243b21fcc9fd126a271a0a1c41f083a00fa081c0f704b203741fd834b0d2a1c240a187af077a13f430f81030eaa007428d85610ca619841fc461f81ee1a543848f9f04da213c1fc44fd869603dc34a81430f5e0ef427e826d271a213c29c920c89fb17fc1a580f70d2a050c3d783bd04b203740818755083a36d498c85ee8287187c07b86950e3a1c241a5825901ba0fec0a1801d083e107400a84830ca221c432986610b5a13f44f089de8ca700743848653296e03c461884fc8ca7003c07b86528ca303740a18483001e007430f80f70d2a1c241a5825907f60c6c1fc86610ca2194e06a81090f8e3a5c588465181e213f21fcc5ad09f90b363e39149290e47d458841438c3e040cb198edb059a2162081d44b01ee1a5438e87090696096406e83fb0c62050c27e85ff084a040a0a1c34b01ee03c42d680d513ae07541fc81428c6300b4007461f81ee1a5438e830d083e49b230dc0f70bc6049c30c8db30b59178e2ff8d2884b30374033800f04b2208407b89f51a0a48542f193c9061a072c24d91210a6e43b4214c6110dfd09661a18f63216e39a47cd80d503aa096418687b5056e0e94838430d90de169a12cc7af1c66485429d85390b9903760108145085203741868e33242a144499440dd8b2e42dc12c800f0042512c30d8d810cba146434a85ad0e3a0374016c02d261103762cb90b704b2051401086cb065617fc06e461b8b2e42dc12c800f0cea43b206ec0dd0716249a1fcc1ab07f116b607b86190b5918161ec969310b10f6639283d88b8f27cc4c48a2316b516ee2e28e7d0b99163e0388b2c8b1302dc5ce457f9db60f42277c4ef18f915e61eb83568983089c3c08355032622fa0cdd1d30486423205dc7df066e130205ac0b50335001e68183390176001c3d045558f0e09e22a4c8190e623512285c59f116e234c20844ff8212494a275c0fd291d13a642c8f29056e3b6a264c2db13ba34844ed901d0ac6171c38582210991134637785de89931f144654465866e1dba1e7c9db179a277419887a712aa0424472436f8c962672183c3071eb50b2e39287230f5e15842af83cf1c65087639187b0814b02943d84213a1ca37ea0e9c3390cf906de3498a5a830b3a14a0f81d3033a006a03ec56924da1b72036c7f304262fba012cb69004a2c340368b23036e13242328cff043a061456d860700fa37641658b731102452c6968c2085970874232818515b606dc1b78b71004a2c340368b23099233fc303807d1bb2208419882cb105a276c5e689dd1a421ef49478b6f04324ffc6aa83d888cb0dbc5b88025161a01b459181b7043a0b2c41689db179a13240c28adb0c0e1b44268914b23ba59e41fd8c272bfe1e9a0c2c025161a0cc41b78b71036e0b2c0c2882d13ba3484b43898509fd06f641689e711522774690806107ae40740738dcd103a0cd419b8d4513ee11c423281910eb210f447f83250459012e41689e312ca277465087cb009506de5ba82cb06de2dc40c28025161a20b44f388a913ba34844758a3111920cc420482d5203a06dc57a81bd0a162db20dec2cb06de2dc40c28025161a20b44f1896513ba328410e84c9146209d459b8b6b009711c40258e670a6a19ca0dbc21d06de2dc45ba8409059620b44ed8c8d0ba206dc432402586de2dc40de8af514da278c4ed8c0d179a00942758b6d09d22dd42048a4e89d300942a486d0804b0dbc5b881bd15ea29b44f388a9164613a40128fed09ff2dcc1e08c8689d713ac5b784ff16ea28fc2a4c3e7190d13fe165836f16e213fc49844eb843a06f457a82cb0ba20dbc5b884c90e3a1b3c5b984d1185a2dd40db8dd91c560afc55e44e996460dbc5b88a6d13ce22a44ed8c8d064a08742e88b751e0205dc017843a837b06f45b686d107e6142c5ba4445856e3b6219fc2371d6104ce0ef810f026506f6368836f16e2061410e84c904ea2cdc5b584710f762dbc38e81bd0cc23b643468e6719a208dc2c086f3067e4fe42f741bd86de2dc471689dd0f762dbc4ed8c8d127e08742e8885111022dd46a5885916463c041e08d11178e05dc0de87d721320e72165c21d09920dbc5b887870eda1e1457a844516d908765b587c906de2dc40c28b59181220ac4f388a913b6334c4f18ceb13ba32845b584eb0d9e2dcc2748a3123c615543308ed915423744165846b0aca167c47b88d30a922bd4192843b154a036c098821d04f115264ee8ca1030a2d643308dd101ae1b3c5b984eb161a3b6434689db179a152411b84271522494c591455586de2dc40c28b59181220ac4f388a909d2277465091e313b632343678b7309d62c345188ce71a962dd459186e3082a3b8c4e545498cc23b646e883ed01ae2752275c4eb0f922daa275c18506de2dc45ac882f13ba34844f388a909d20cc416a89db179a498c10f8ca123c632343678b731462159447b81e30876224437184ea890b121451344e989d21b420dfc1bf0386408a274c4e9110210245ba44e98d9e2dcc2a4897b1db20fa41f684e88aa7312c073873703311526367885316e50b0e4cd8d44830b1b445a4818519d22dd20c2c36f16e22d24518840916d62eb43e389dd13b6279c5b98de1127e)) (q (ReplayFast.packedGroup 6 0x1a847cb80dd9d5a21fc056887880eb1cec01280b700ea3404ac340c58d762ddc57b870b19f902b63fc814280eb3e5c35d80b703da34444fe88e1126a26245bc800116b646cc2ee905f099901ce01f820b216e396c15f87250692019c138849b2242584c3648851205614dc3eb887f016e2c3c0a58331081218244b588db0b424d6c1428dfc807f037401f87d700e616042cb802501ee507c0ad8075015a120c05b90e510c227ec4a983950c8102b600790ed00eb037403980f7283e165c742819d0036071c15081850c223e7c37f80ad242a14dc890407380ea00fc3eb80dd216e01cc07a834b0d2a05bc062817b02ea1c743d5886f076e047c09e8f9f265a3d04318413d8cc20f0405b8f97027a1a44184800e827b4e3434d411fa16e01cc07a8695018a26f4308811f00ce53f208fd0b701ea16b403980c50d2a26f430a805500ea05ec01f817510de18447cb8025016e03741a587ab076e1c7438487d726ca047c1368839106a1d2418286c715ed047e05b8409039503d603980dd1ec61c8c1da87b708a603d48dd90a881eb01cc7b183b50e461edc229850f09f642dc0a2834302b603d42dd802500ea00fc3eb86610d36120c05b8f970c7a23f443040f580e63d8c1da87230f6e114c30885cb01ae03d2039c0dd007e06247b1807302e204f42e585cd083a047c136413d88f204f403c4171a16e037401f8189028a01cc7b1834301ae498430c80f502e2003c0d082b700f211e42e286610599068639183bb0f6e30dc22985c4828b05145eb417184da166408fc84f1e123b6a07acf63068601d401f87d7003a3e7c28980b711b2009400e80b70d4a338c7cf80a30686324c984407381ba00fc0c48f6306860cbc39190b700ea1f5c03980d7034e06a407d81a107760a0c42c80cf057a1eb400780f508a217041d7801d016e040c00a81db0d420b1c43089fd125224d48d982430eba1e3c6498068820715a42ae86fe81eb037401f81891ec601d436c8a8d0ace184430a84bb002a1fcc07a407381ba00fc0c4807308a61eb48dd85cc80e701cc308810309060eba081c07501ba00fc0c4872300e6186430890b70f6e05147b183430fae02dc7cb83f910c101ce03985c91db64cb4a7e407d9582142203ac03f01ba165485b807d00ea05bc0c440758b2a17fc546807300ea1c8c23b845308a207dcad385f50bde1a0407d93a71c0a047c2b486dc80fb165485b803f01ba040c03c85e302e201f40c4c34b1c261a5203ec595216e040c03c85e302e200fc7b1872308f2143c1a1920d0db212b4ad3932924c24cb42588015023e30c40a4807c82e303147b187230a1e270a081c595216e17fc06e82b702061714760835f027b208c1a584532a65040e06e85950bfe049c1f482b700ee040c8b58823069654cc5eb88a108b21a6c2fa85ef09b604f43728840820703742ca85ff024e0fa41f182b700ee42dc1d58f6304b20a340814127856e0edc1dd8823069654cc5eb8459031100fe0b8803f07520d2c41180dd2c260adc07b87b11766143c03c8a8d0c2213a41d740f58dae076a01fc0dd2c2605c415b80f71ec63dcc1d683b90356049c1b385c507a248cc3aa80dd2c263dcc38e81ab1ec616b40b882b7024e0f4419584b901ee1724a5b80f50b8a48cc29e83ad0f5e051415e8f9f1eea1b5c0f7856b03b600fa093c0dd2c263d8c0d585ad075a05c47b987af0bfe184409380671eea02dc51583f91a21049e06e96131ec60eb407b812707660352093c6110bfe0374b098171028a00947b181ab0b5a042409381d710fa02dc3f68b5a835703741d683b90782584c07b8f6302e2051401282b70cc206ac76d932d00f2003c1d8842501aa178c084874f10fa02dc2e3884c884b05c406e9613056e3b6c1d680f71ec60eca1d8c0dd2c2605c415b8edb075a0ee40d5807901ee3d8c04b83b107673e6c22d43b181ee186c06a43ad82e20adc1d68edb265a0eba1d6d6131ee63d8c0628171075a26f442c841c875f43b40074145857a0adc0a290a126da00542b0919113560ed4507417181ba584c0b88259104651a41a542599ec605ec1df417181ba584c12c817106bf3d8c06283be82e30d7c12c80dd2c2603dc411834306961ee422985c50c324984855817086bf096406e83a32c263ca43d99215271a208c39180c508b509661af8259074714ec3da425981ba0d7c8dd825886bf584c07b835f0b9109663d980dd00f23d04b0980f710461c7479e83a3020718c434d40dd81ba0ec41d981d11ec6040c07b817b018a3dcc18683a304b2120c348944b148d096606e83b3020603dc1d88f63018a3dcc0e8830d074605bc0bd825928960074382869a874726f41afc5cd0c2a46fa12cc0dd07660ec47b1810301ee05ec06281d1061a1ed428d902b0a7617320e5c0b726124f74198922e820703741d88f63076642dc392859706be18ca06ec3fb01ba096408190b70e4a0afc6828595054209c4890961328fa1b2429b87d72792005461081cb0eaa02dc2148f97101221ac4fe8935216e16544e386850e06090c30242a1857e126a081c25901ba03dc0818f630e460ebc1d185ff084a0c343dc845308b214549068a8d0b96492c2fa82a102861b7437295ee8747040c7b183af07461c8c06e802507f611f47cf84831f2e02dc43289fb12a6216433087b709f618dc2c58b5a88fb) (ReplayFast.packedGroup 6 0x59459c90eb081d00b60028b5b016e00fc0388403003a04ac01685e9008330944fe402d800a2d6c05b803f00e2100c3c7801d02561c7401684010846305c067893513fa20545e38d11004a1f5c15686a10eb6129412d95850b46076c32c81a503dd00b638e800516b602dc3c7801d025600fc0388c1700b624d401289fd00862f1c413871d0fae0ab40208e3e803b001401f807115ba028400e952d00ae00b43c7854f10fe02dc201807d13fa2f1c2f487d7055a1c7402087b080fb02840028add003a54b40168703051e2ddc02b8b5b0a9e21fc05b803f00e2100c5e58b4b0f1e28d44be8935131250ec6f185b50e3a1284330819500fa010c41380931d0e35dc121868480fb02dc01f807108061e3c0128f97012241dc243875d04864eb493a8847051500b6002805701422b7400e952d007e01c45bc802d016e100c804947f00fa27f202bc01d0142001456e803f00e239c4053919d16f200cc5a5887f16ee009405b870b0b0a40247dc8bc6803b02840518057015a008400e40ad800a015c01f8fcc80af00140518b4b15ee0c9456e8a35007e01c41c380ad14aa015c06280b70806030430696a716ee0a3c19c81a30f762dec38e8345004a1614069897d126a23343e5922b0dce1c3c084815502ae433c06b81dd039a16dc21d85f70cc6252c3a887b310e624fc1c640d3929a27f4261843b1a062fdc19340c1807e01c400280c5016e028456e80ad14aa1e241c380a316b62f2c59c83cd08060d3c5a58a3516ee0a3c3dd8b7b0e3a034c01280dd12f2260c646893d06023b8c5e386b30f96021c32587d70e6a24844779415055245fc69f881b0e1e00f43e480c081bb21246f185b5032a1f2c3e4867281a7205435289fd049225f44c487cb050216d42cf90772481031600280a1015a02e643f82b1287502b600280a116f22b7468a887f1dc1028e050800515ba028c0ac8a550f51028e01f80050a3a001457b8b77000a2c3c01f8071078658b4192950a814300141d74075800a43b2016c00515ba1cec01f887f005a24cc4c389b30f86467ca96820f0a121a846eb402d90fe00145ad8ca11a4200b48cf952d16960a3c52e402d90fe1cec002803f00e22bdc68a8b7714a62c3a00ec87f000a00fc7a84005800a0284051400580ea02b405c8611007e01c400e80b7005a1c0c3c78b8d25ae20f44918005028e12ac2ac87d702010016051803f2ba6212400e80b700e228b45858ad911b20014449812d1a4d02e6051884905d6051c9ee40ad80ea184401f80ad05d6053c01f80710146007405b861100ea02b490882eb004a100c40a89fd131221242798d9121a502b603a801d016e028c01f8071005a1c0c5c692d7015a1c0c3088597227a19d42f890ab22be1bec20040ad804a20544fe89fb126a00145fe8ad080eb01d40a3803f00e2028c00e80b7015a009495283c90806205450187c711522832056c03f00ea18440a740758146007405b807514b200fc03883c90806439c3e38325170610d48e28e9880eb007401f8075070e01c405180b7017202b495240b9807e01c419c80a3003a02dc11f928121cd02b687387c725022b7c50d894c80eb028c424801d007e088a016c0a3109200b201fc03f1cca028ca1d407386622272033c5ff0b2a178c2e5847f08a207da01fc0670146000c01f896f1df1019e033803f0142003a033c03f041601d405680b7018a01cc6ec806701ba04f407a885904fe34444fe81430d2a02e4737811e8173082c0338935016e0e4c41480d3004a041c05c4143926a0094384871d01a60cc446681078b0a5a147a340f581ba00fc03a80ad016e03140398dd900ce0fac07a81430d2a1c740a281071a2105166ec8f5b0289041e4fd895313fa082c012810702b640445a541458c1a462ca064107926a0d2c6ec810701aa04245d44143a71a1c8c2878e39104d03d61e080dd007e01d405680b7018a019c07a413d81ba00fc03a80ad016e0314033885110a609fc1e080f59a22082c1c98829140622a40128409086a0c945758f3b017102b643f831b015a052443c40dd90521a8407a80dd0b1103d603980751bb2019c01f8b0f01ea2164429827f15ee5ae45bc871d1cde1a5408fc26109621c4c41a8cb681eb00fc10580250812019c5878331146a1aac3548b4b07824e3429180f510c627f450189291152407410340f580e601d46ec80f4818b01cc03a8dd900ce00fc10580250cc2216442883c1271a21fc29180b70812031443180f58fae402438e882707521eca062c40913fa280c494893511522d2c5878a3517525a1c333833105aa121421b407580ce00fc10580f500ea198442c8851078221fc05b84091a22280c45480c5086a0c9457b40c5816e344450188a913fa24d44948409161e271c34283311c4207b41c48243043210d43c792be80eb03d401f806700ea09fc428887f016e082c35d8025072620a405c8b0e80eb00fc1058075018a21fc12f89950209031606280f5007e082c35d8025072620a405b80b9866234440908de51c1627f44fd88a303fe24a44a9863b0c6e02e40dc844d0ede23b415d857902cd03160338b0e80eb03d401f820b0d76019c414873b00ea2c24069858910fe21444298e891622390c06287d71c360e941d140c595d61dc419295f30c4e09dc4d94075866201d443f88530782031207ac03f0416))) (q (q (ReplayFast.packedGroup 6 0x50e0018b9a8283000c446413d80062d0209bc0030c51047e0018b62820f000c5a9410180062c5a07ac00315c903760018b8e819f000c3ca40c580062e1a060c0030f3502e60018ba2816f00ac51c8a3d145228b43b38c00815b129c30585ee814f000c5cd8b2f17123efc58040a59b6a21c4792404180824fda051c76706622ed2050cb910a622e22049c70f0e22174a03fc9190eb21ac42334075980a584c15e80151bb236d428a855f04d501c61a582c880cf000c4158b9a80b702943d940458006468c0fa93fe808716c42d980e3116d01069f5854109d649fc9f99215269100fe4be88590cc2378a01acae9173e165401f8035171500fe4628b80806b2c6c2c4877915d22e7c19880350d122e0201ac58913b2035c6ea87ea8067000c443818a80430084012402d9d0e3c0c251869918a500761b286d4801f0814437400586723ba41cc82030ede21cc14f8718800700cc0028003007e01c40168af7003a04ac5ad8c17126a2534940800f008621fc1588021004a162c26c403380660104002803f00e200b457b801d0256000c5ad8c17126a2534940800f13fa24e447981130a3a02dc6888bc70bd251fc7cb87d70e3a5944a0a8837153a0ab45e58d9e800700cc016801d02560e2c01f8071000a14740168af7064a007441480450b120084012800316f21f0c3b88475126624dc49a83c107923284675894d001e04dc21d887f02623f0442a8b4b0cc232f2001c033000a0074095802d00a6000c01a859500ce0d8402bc525104d000e0028829008a16245a580030172003a022c03f00e20ce4002851d005a007402d804500ea090c03f8bc713fa24d41bd81091886015a03fc03f00e20ce4276871d12d6015a03ac005005a007401f80710672016c28e812b11b613b438e896b0f1214aa02dcb7926b608c2022c005007e0074095802d00a601c402287890a56090ca1d85950bfe1c743898e56808300cc016801d02560e2a019c00516ee00cc05b805b16b600fc0388403005a2bdc51a832500821acc6818ee30de201d44a68a4280eb016c002803f16b600740958c248083001401f805b16b60074095804080b700fc0388005006602dc201801d005a2bdc51a8b7700b62de43b586e120120c945e389fd13fe280c56089c9115227c440b843b098622fc2a381df0de1016e0028b77007e01c401980b7080600b457b805b2c5a13dc587405b800a2ddc01f8071006602dc016801d025611543c4852b0f76090c5bd80570bfe165403387131f35015e57b8b77007e01c420187bb16f62ce451a8b4b068a015a019c00500b600cc6928cda8067016c00e8005005a2bdc095803f16b601d452c87891672012401982431bee24345e68c16806701d4002801d16b6044c0198487211a50ea019c00516b60074019812b007e177c4c7893b182d01d60028b79007e01c4019802d15ee08045bb405b800a00740958b4b0006003c43f883f1082016c311878d0085016e002802d1696000c007887f108220fc30487991696000c007887f1ed500ce002803316f2206400e802d15ee28d401f8071064a1dc402d80b7080640245e389fd13fe280c56089c911521d0c3a28817086a10ec12585470a5e13840ef873480b700140198b79005a2bdc01f8071004200942c5858516b62d2c66d887f22d2003a019c00500662ddc5ee805b0f8e003a02dc71d0f1a1d8c002802d0b020074095803f00e2209c02d883510fe3b7c743852b04861c4c5ad8bcb0b16009433f85192bb5016e0028b77167200b457b801d146a00fc03882b1016e3b7c2018fc12ca22d2c02bc1c5004900ce002943b000a00b42c0801d025600fc038871d0066090c11c875b0eba1f5c3f987f7016e3b7c00a8bc72a3e27f42588935134500ce0028581003a00b457b812b007e01c41fe8ed1126a25344fe92812002003c1cf883f10fe135c38e8827133e1a0c295402d803a04ac002803f00e209a401685d100ae016c05b840300ea2d2c001800f1bfa0154019878f0672024c03f8585004a17ac2508f4b276e005412181af2366306c0bb4093800a0074016812b04d2016c05b805700ea37f4019803f00e20ce4143878f00aa100c5bb87090e1a2dec25093b70486096c8d988db12661f5c1568d210bca4f04a8f829280ff0014016805b016e0074095826900ae01d46fe8033007e01c419c878f00aa3d344aa824313f64edc25084d680672d2c01f807116ee28d45bc803320121c2c0128bc70b0a27f44d4897d158223345f38d350682230203ac005014e17fc94d405b8042009402b802d000a01d4053805b00fb16145a5407580ae0014016801d0256003c0018b4b0bfe053442b8a1280b72ddc43f87d916f221747aa8b39014e2d2c43f803f00e221443308bd880af00b400e812b000a00fc1c28075001e029c5a58293182624b4658805710ba00840128f550b0a050202bc01d02560e1401f8005005a01d400780a70526249449e8bcd191a01c458783c32c5a02dc68882ab1af218d4774402d805a00145ad801d025600fc28e8c17126a27f402b947f016d015e0168043807e01c40108025000a007419c851d16f22d6c5bb870b0b0d00b60028b5b003a04ac51a803f00e200b4010802500fe162c5bd80a110fe140c28e8c172c5a2c3c71a8113126624e41e1839717e21a8c49f88f316960e641cd8f7f054a) (ReplayFast.packedGroup 6 0x13ec5ad858b0c7d007600e88590d12143416f81a51066276c5e6869303de01542908edb1f8202341af852b038e208c1978e87030204dc16786e70486042400787b304be02ac17085030f8504de09b81250b96003c5d9401d8a1a216416f81a50d1220cc4ed8bcd00aa148452b85bf011e1c8c0bf819f2516007413d83610962033c18287c285bf216414ac6890699099e41981b793b62f344d1419f8a1a21640d286891066276c5e68055134605fe04686931db60d7c1a181b713a2067c04784f7030a033c133829505be38cc782841f02fd071e1b88235038d14ae3488edb036e146a290c8590d1250ea28fcb81100e24c20e3c1c706e1146e1a18427038f08dc0e34519a3622d847f58b208a2f069441989db191a144e8d893888a2320545ad44e781fa139a286cfc1029e1a244408589033a143407e88c509e627641508155023e20541928a031152476a286cfc1029e22040ce85890d1203d4286885907ce0fb41f781c50b1e0a0c49182a1131a497a286c0f5076a3f040a78881033a1624344850d10b20f9c8bf850f023e044c42d82a1055a0fe2287c5950bf61b6c224450d910216243449073023e044c42d82a11a9a1734375910906e914269f58601221211fc22895ad1c09140e067910f052913f64f089d11bbe36d49f4966e89ef0d0c02b8a1089e71c9c46244ed8b2a4fd2274c40310b5139e23d864e89bb215461983e707f1136e1f689d488eb1ab423a44d38c1e1a242c48b8b175a277410bc8591a420d3c07b88250b0220841e084db01ae173c23d938d16623b946c98a5312aa0864581870b1726096c3c882170eba02ac26944db82fa162226cc70b0fc631fa0e1c1c31875135e1e0938d086a10dc29184d583c22242266c2a1097a42ac01283670a724f8a25ec2a10b921734375853906e903ae05a80ea85df101417744bb8ef220ac4ed94270f961f2452080210b0a3514625856328760fcc1ca80df108e32141a888ca897301e476d8f690b9112ce23b874a895b44242e644a785620dd2250ccc90bdd127e41187250e4615d220cc2ad0f6d0876157821c84ab10643f7825511cd126e3908e72877b208c391817b077911e630396131cde376423c4499ab4e448400a82ab06560dd2242c7e9113d116e38e87f508b5120e3d8847d855a01e223cc03909b911d624685e084731afc25982390bde096c6ec4467822e045402c41ad8e161f847e240ed82e634140d682ab01da0abc012445b85621ec222bc07902e60d9a22ac2b1064e0dd2229c2ad06e9055e0ab8bd10e01014e2fe90f927d612ac723805309e214fc2ad857a884b0bac212444d82f60d9a219c1950ce50c26166830900f110b61758d4a88530f0c2c7442585560dd2211c5951fb910760a5826c869b052c7e043079bb217cc1a68306881f006c1df40e581ca40745f48ed70ac61cdc3e285b487f30dd4532802487eb404c75d95f106cd0f46390871f01e10f2e6f481008793185c683416387320e8427081630e690eee06d8270876b051c3dd80c4876722047c242c5858a085a0a1cb6502860a5c5aa4395872a2c421d8c21500890ebe3608229180a33fc00a4395a6022c3c1ca92dd075b1fcc4409560872b0e5458743ab816a1dba1d4c49912b225743bb82510d2d0e8e4f0820f1bbe4e342744395962204045d689db179a277472183a3160a4b5c929810912aa0e5401043a3849e4c221cfc7731c9d08266ec82091bbe3a121cbc1150eed09064ed871519a630f412043958b0a162c5848ccd16150e4608b87fc871f14bc40b438d8efe15f2049c819012509ee2ca827a8717206c48a41298b0a2982016c5fd0059017e3c2805e80b7584c02d40f9825203e2114c6bf045106063168180803718b400d417f8c5a05fa1c4c62d1cb50e1e316851e870b18b428d43778c5a1482012c65d00490dd632b802486cf1964012417b82f600921b2c64d004905ce0b9802482f305e4012435f8cfe00921a4c50d00490d16366802486571af401243278d72009218cc6b700490c2633d802485d719e401242cd8cee0092164c67500490ac628b8024855f146401242ad8a220092155c5a300490a962ce80248543165c01240939036024a14fc0270ca90a4e3328f92851f32440a1428b987a56c2050c0a10285066601581988493199462d402d807600b20dec585049104d6316813480bf017c0de428788ae0372142d673018902de05b814c8507183c25e427f8f16406213bc02712cd04a630e812883b303dc1fa413f83b204fa138c02b116d09ae01488b280ef01dc95a40ad8da602b2130c7230959097e38f93d084b31c741bb41f9805207e204cc095013108fe2ca8fd88453165411442398e3a10b2118c60f1a25088e3098d52842b1c747ab420f8d22436a0dbc349036d082e3bc8588840f1c8424f42058632041a101c4e7020108061ba814e83ef39ec0a141f59ab205320f6cf830b11076e502814c83af196c01241cd8cbe0092001c0030429072e0018a0a838f000c71241c5800610ca02cc00300b106e60018f668357000c26a41a580060aba0d1c0032775068600183ca833b000ca52418b8006508a0c4c003179d06160018e1682ef000ca644175800653420b8c003288505be001839082b3000c443415580062bfa0a7c00316f905360018a448297000c445414780062e520a2c003071d)) (q (ReplayFast.packedGroup 6 0x183c0078689004a41cc06b806925ae2e3406589fd011e2c6c5c58b310416459a065c93511d620b410180b90b721e9a047d2d71a6e34443508e47017241643f583c30a022ca202ac00f041e4f1c980938f25ae2e34a538055099627f202acd111f6652a2012c02d0c1e003c344882f13b62f340128b1b1716014c105806909a61722012c00f105e276c01289e71152323402a802d0c1e1a240478b8d2739023e03485c918fa03dc3528f1e80d321640d383e9250615fa012cbcd191a0154016860f0d12003c15085c51a9a11dc855802506ce0ac4350832b002a01a4688805280d3032c1a5963a80ab00b4307800f00aa20bc4ed8c8d0a262c6c5c58b9916ce1de409240558d120a842e28d4d215603fa016c689001e01540ce858900d241cc2fd802d0b2a171406b800f020203d40a688590782069c61783cb24c22fdc6818d2108fe252c26b8ed480d3003c08080f5027a047c9318113126624dc49c89351a422594479894d08ea003c0808331027a05340d280c513760f0421b8357011a04c423784f480ab1a2409b808f20e617ec2ca85c501ae01540078145034a21641e081a724c24a0c23f93651daa0a34067830502fa01a2047c00f105e279468c800113b6334c5e68103034a26ec0478b1b17162ba45b38053137e1f2c0888057022610149c686f11b42148c2b1408f878220bc4f28d190002279c45489db179a32340a58b8d05721f24047414b87824e342918409011f023c681808c826f040c0078689034a04dc83980d7248e4c0209bc1a50a2e2c6c5c58b9916ce049638683311fa5040e007802d105e276c5e68c8d05421a244dd80cb00a63444350836706ea42ac25640cb8d124e342668fd6805b0a843449073063242ac1b3401d8aca0bba007c00f005a0fcc1f3851d0a1a003c8bf8691003a00b41f993f716b6003c1e0850d22fe1a4400e84e7005a06941f983e70042148c2c5883313ce22a421a89db19a62f344ee893f146a2ddc5928323067201ac5da839b02c2024a056cb77164a074c5bd40979702100c592402d869a003c8bf86910a1a00749fb84e701fa0fb41f383c10c2613cc01684490b9e26f488480c1171a025c3d886470fae41046b482c72bee040c69b81dd12a1025e28b93c6811b10d40468436811f2b6440a8ae8811b077c26a40579066276c669837f168a2d9c24686a31e610076007917f07ce143400e8057041e06da02bc00f07ce14341e0917f003a015c28e81a50a4601fe41989e51a3200044f388a913b62f344ee893f134e1e7421a8437063e0c8c59c8add16ee2c9416781e124a60ce42b1810b073207ec03f4057a87600761f98fc10296007400783e7171a45fc1f783ed0a1a015c046820f0506160404d808f1716014c1058c4c811f205435289fd019623ac5d6408d801e007402b917f0d22148c1f3850d034a143c5c6883313ba276c4f2893f191a2f3468c800100a6205468b808d0e3a2d7a046c8631a0620543eb87e91642264c3d9829d02c5015e8bf869107ce0a8415683f90059007600e943a803f0a8409b85c8803b003c00f801c80a72ba45988dbb16cd007e8bf869107de0fb423d860f050615dc22482a1003e150c1bb8561012e07a4118401d801e0f9c5c6917f0d220f0428681a5003a014c2ca85fb0b8a14f49e38e0d29521a8450186ff1152077421b4053834a20cc4ed8c8d295205d200ec00f003a1654839836300ad0076007917f0d2206941f38b8d0a1a20cc4ed8bcd003a0a84016813707f213741b483630a4a1bac1a48367011e2aeca468243012a0b12016c691097a3f0200ec1a5033d003e286801d00a6003c07e861700760dc4275821924e20b7c010915d10b23b6c3498691011a172c5f7846308ee00b4056823f070a56b2016c1a11066276c5e687c3034220cc4f18ceb001a38cc0f681eb281e1c240a88c85008e2be453c8554801f014c42c8fc114ae1a2434981ef0d223b6c1af801d0a1a08f428d81c710463a1c0168181052a049400787b30f620b8422c837302de363c05c8266847b014c42c8a570d123b6c00e850d011e1c8c16f81ed036e00b494541ed86860034437930c80a7014c8ae943a80a70074286805301fa185c01d89bb09d649ac938821910b20d7c76d808d046a172c2318477047a07b47ad8c6f1402147a0f6c1ed18f2144211ec3fb1e0a2e32029c01d00a6216476d808d047a17f42e584771d0e071a11ec85900a626ec286852b036f06dc41741ed97322e2c0f6943c82ff44dc5ad40ff804a404c1b3405381fe05fc42c85c3003a143402980b90a3d014e2fe85950956014c2928791094103fe07f801d02fe083c03c85fd0d1243e427c84771d0e09ec00d850d003a1a249e38291171a02e4b27401b856608f46b8801a84f71a2487c820f00f217f42ca8319026e08f41ba914f13023aea0bfc50d105e05fc42c89db191a0d7c2898b80833f20cc4ed8c8d0a324f1a0bfc01d0d12183c28689cf026e4f1c28c89fd11d64f7c2c586a5175a032a09bc2a107f20fd42e2401d8a1a21643448edb0a420b7c0d2801d01fa136c060883313b62f3409b882306860b3c3e182430fe61d6a09bc50d10b2069434485211db6007441989db179a03f426d808d17de1f0c42c8edb003a49ac17082df0a4214340d286890d22142441989dd12a603f41af8661001a01dc437815b0f6a) (ReplayFast.packedGroup 6 0x208404d882f13ba269c03980b912220e5441781f113ba278c60689db179a2de410f870b0b3602ea039c2bf253101c62cd8c0f06b501a6039805500d2038410785fd13c24e346ef812104da0e8c85b886d10de17bc25180708243083c9c689e10bfa008425c838709fa0d2c23b84a30db1038607080f1803e2dda070c01f00d20154070943b0c02174413690b709de3b6c3498691109e0adc09381251bbe09840ec40e180aa003c00f80f1072a2ce40d2882d13ba269c48889db179a278c60680211a421f2c56e8b790662166c38584d91a021f244aa80e1080e043c3d340e18b261c2c38c889b1076038476b410386de1ad2078c06900aa025c5f787f30696301425885e504be030412e8db51c0a18044fc4097803e50ea034c01f029e01a402a800f072a007c04b80f081f720bc4ee8da9188903c641789dd00422ddc5ad80f1105e276c669802116b6162c2ed848728761fcc38e908d1b1e138a04bc01f001e01a402a882f13ba0e540108b7716b6025c078cb790e1648fa065c3d7117d025e5ad8b770d42025c1978bef2875025e010858b219a19f43848b7b0d2a4ffc25985151bbd01a600f814f001e007c02a81a5105a276c6698bcd13ba01a41ca802116ee2d6c59c858b1f323cc424790e322ae121c2468b790042162c51a8331022a19f43bb8b7b05de066a034c01f00aa069441689db00422ddc5ad8b390b1601a45bc84910436023e385828a80d3015400f8b770d4201a41fd93ff17b901a602a801f16ee003c0d2802116b6162c350882d13b62f341ca86850662090c7e9867d0e122dec9ff8695211a12bc6ef4055803e2e0400f80550426053a02ac01f029e31e4007801f00aa032c034808f1a221a84723962d16ee2c94587809716f21d9c385882d13ba24fc4aa86351be901a600f882f13b63234034808f801e007c41789dd0196276c646893f06be023a075c2af0965023e68886a1161e2c941b384032c55002600484470375015600f8b81003e053c00f8213003e2e0402a8073803e053a02ac0550196003c00f8dfb146a58b45bb8b25161e025c07583c3105a27744ed89e7127e3234454839b2c6210dc0b2863510061e947d74055801e007c02a835f00e61a8406592d7171a023c080858f0786344461789fd01ea24a479189d881d72ddc3bf8b388197007c20e4095855a4e3a047c01f00aa003c1af8e0100e7040c1b383750c0242ac88481ca80ab007c5c0805506be053c63c806982fe144442f8d1080ab007c0b8402d834a3572012c8151a2e2d7a00fc68919ce00b4012801f00aa1a244ec90f908ee03c407d820f00f216540398725056a1edc3d98469070a0c64723836724da523202ac0250d12007c4ec802d01ae015200fc069001e007c0808331023e16240ce802d0d12031404788210b020a8407b86a50df206b412180dd0122121c3ae87910c0a05da047c00f0202162401680250c261a2444c85c500e6035c07d84770b1e216414180f107860b8c39283cb0f6600d44924069876a007e01680250c26003c344801f16360cc45c5820b175a277410b868900e6025200fc02d004a003c344801f00d2023c96b8b8d01d602563098689001e22641e485c501ae03ec03c847710b20ba407883c11d861fac3b180b914be0682047c073054203dc04d86a518f23c7a034c025005a04ac00786891622080c3ab8b0b175a27744ed89e7127e3234454808f0dc60a8444c83c901ae21641e0938d086e3eac96b86b3092e0e6a00fc0250c261a24034801f18f21462034c00f00d200b401280cb1042160441282a101ee144c4fe89fb126a23ac416876301720684198825b0b1a01442d28409012a0dec31581091c820c3c111840e819700b4012868900e70f249c74069a0ae0bc201acc8d1d3500b6012800f0d1200b40ce8589076a00d4034811f13b2108c07d813110b101a6007802d004a06742c483b5006a04042c783c30662031403482a1102a48bc4fe892923a901a630986891132171406b910906ae0fe49828924806b184c3448599006a047c2ca89d9216e03c201ac00f04da184c344859902020cc40a6812b0b52031442c83c1271a01a440a86a5245e27f450181210e1e24a4454811500e60d5c0c68436805b0094344800f005a17444ec842301f600d442c80cb02633b541f882e3024b442491987b6806b00943448035001e00b44ec80d725ae06949809167294d00d63448025005a108c4ec86130256212401a81a5105a276c6468d110d424e5c2ca83d10bde1144a9d40eb85424d2c04d40cf8d4a38aa016c02d004a04ac00785a9034a20b44ed89e7179a22a40678b1b066204945c68b310f4e0f0c6ca87eb031a289c46880ea824b184c344885907821fac06b85c90b9e26f407b91091d4d033e0d2882d13b62f3464689dd005a0094309812b0d12033c5c68d1110c61a8408188150d56001c5904103854203fe8858374819f184c344859904da21649c6806901961a9478f80f701e22262065c6890c26026c85b84ee811f1d5c77a4069855a12f489080f0805b069441689db191a4f1c01286130d12144c15085c52212358c1ba4025805a183c0078689004a06742c480f50202023c08f907300d2163c1e18c2f1a223ffc3508e4701b9023e080833101ea183c344925f126624d469089fd102a0a846a680d700d210a41ab4025805a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c0788585001e2d5c73186610f0a312c1c685d11c5a276c5e68a4d016a352c58d87a7066222fc4cc88d7108e046460c835300d503c618c8078811f0074007803117162d5c5a28e2d13c630344ee8ca10f0a29345e48b670dbe398c6258e5f0cc22e4c01780ed1a962c6c3e58cef117e037c312884711f630641a98a75015a078a017c02d005d0076007803117162d5c5a28e2d13c625945269627011e1f2c3e4801d00bf1e1402f8c4b16361614216408f968a003c018800f16ae2e2c71689e312ca589c1c989e71152276c5e68a4d1092023c0788b9305b21f24407880d086a130c3a091d307c103c63eb800f16ae29343ce873b0e3a0b9458d805f066222fc79b89c10fe1023e5c58b571c5a278c4b2878517922d9c7318c4b011e2e4c070c4911019023e71689e312ca589c3eb839313ce22a44ed8cd3179a33ac4ee8ca1134e1e14526879d10921cec01780ed1dfa224445c84351e6e0bf4198808f14760f82017c71d261a1e14526884900f2012c241832b064e2c6c1f581732cbe0052003c409000d00b63fb87f5005e0cac00a4007800e00b2063c8910f96025602e8816805b218c01689fc80f30bac38e802f261a01e2017c7f70fea00540bc809503ad001e00b800f0242031c0178b3b1c5a276c6468bcd000e03dc5938d1103823f22003c00f002e0484063802f167606942428e2d13ce22a44ed8bcd191a27743f08b830e3a28e42e887e90fce1f5c0708b27118e001c78e80f081c338b44f388a913ba348451c930d024e3c741728b112292017c16a8564805f285c4ed8c8d01c2276c646802f13ce22a444a41318b0a2eb44f388a913ba328407684e109ca10dc333818d13ed03b62c2900c81c31f9c3f4871912121bc43f087d701da17440d28bad01c227744ed8b1d167a2f3419c88c70b0a04b2076c7e70fd21bc42e887e10fae06945d689e71152038459e871d026103865d689dd194211c4463858518aa051a063c00f002e04840d2882b13ce22a44ed8bcd191a278c4b289dd1942003c3f380ed028a12140638a39164e2cec5ae83391a2203849ac414582a2264c20d40c79056279c45489db179a32344ee8ca10fd21f9c38c8909018e2c7459a83391b763b449bb91e30c923972063c14b03ea031a076c82b13b6334c5e68c8d0fc21f5c0a28b8316ba1c7440a930d05d601e424186a107d6302c0768ade828b20ac4ed8c8d0fc21f5c0a2816102a22cd20b0cbf7035e3b8c4248a2d16be1c74986807909060c9c0c183eb02e6005402582bd1c662c2a0a8c6af022e37ca0a2c82b13ce22a44ed8c8d13ba32843f487e70de205145128137166905163788145029711c43788a2d118e16140a3cc4b117d05160fa8137a3c622fa090c7e1169e1c745a68b3314521f9c0d2882d13ba278c4ed89e712ca32345e688a90242174409b8b1f0672356c20d8487090a001c97e80f0826f1f845a7871d0fae04c69868ed9249104b61bc89550c56397413480c0824f0c6403c4121979a32343f08b4f14521f5c5a3881502422c7c19c8fc9128e3b8c4aa81150f4a1212090c71d261a01e419583270d3903b60f380ec80f30bac09082ad055e4e3403c806902e63412090cc2b084903de5fb80cd85d6025402a408f90360cc419d853512c1005e0078017011e2e6459f8b2b16a254c40a38e2d13b6323468186b310c6279c4548bcd13c625944ee8ca10f0a39fc5208fc90672106c39a80e1019a001c23680f189c20232070d1e30bb2449427240cd9a061acc3c288c70e6a161478e8c4b09c9032e3d28bb4818f11c468186b30f0a160c7718c4b110502be1758858815b1a9c0d98df2812f199c7c7408f802e0ed450b93c713b6323490387bb2a95005e00b83b480ab0c6417582a506e9005e00b8b85001e005c5a88b3f1c5a276c6468785173229044248055162a017c3e5804b1e3a2fdc1bf85650d661cd202ac00f002e2d4459f842d0b0a0a9c731401b90b23b64347801a802f005c71689db191a1eec02a407f905e279c45489db19a62f344ee8d2106623bf438d8fe305aa174a036c0370e3101a6155844c80ab2e149c18b8a80472bdc9ad9066803f0cd4232401387fe444a007c01f029e007c5bb8069001e4b5c009801f00aa0e5401080230f3a02e441689dd13b6269c690893f179a24445928b790a3a0b3c1e18d9306b61c2c1cc936904a61ac441d891c804701a400792d70026007c02a8395004216a46d48a35164a2dec5bc851d07861d9c3f58edd105a08844ee89db13ce24fc4aa8fe3179a22a46fa85930eb21b9c6ca8161119e04b4b22401381e2008c007806900aa4684009858117de01b406680c70042162c00f8395164a2d6c28e83c318de1de404b87c900fd004e011800f00d201548d0871d072a004c2ca928b00da02bc0668c6f034a4b5c047409780de29c44ec408f905a27746908c7312aa211c4ee8d2118e6032c8ea40738e1e1dea009c00f00d2015496b873b003e0e54010882f13ce22a44ed8bcd13ba076c5928b5b219a1b9c167915707864054387811500261dea011c00f003e01a402a8b770e760e54010882f015a164c2c889dd1a4231cc4ed8bcd164a2dec1678a5307860a8c011877a80d3007c0a7801f16ee015400f80691042160407b8097013620bc4ed8cd300e602e407085df011e2de2070c00f00d203dc04b801f00aa) (ReplayFast.packedGroup 6 0xb45d686a5115500d63f0801b006a00c45c140358fc2006c21683430ef2352c00b8ed90e3a3cf45af83fb1abd00c638e80168037001400d8031006a0ed2035c2a5178900d601a93c680bf137c3f540478956084401c8274806b00d42408fe7164d00d601a80b90342380413a40358f762caca98882b13b632345e68d1129521a84255937b1ab500c69e383b5003600c43bc8b852a9631e49034031a7be003ca1c81f5105627744ed89e7194232346e288a90d663b8c3788031170a552c90340318f7622fca9891e280374f1c0028031001e006c023803480b31f243e580d901ca20746c340478c0612fc255805703420ed4a1c9301106627744f189db134e34844e48ceb191a01645c28afd0f961f2419282270c4209e4121804700be1f5c8b2856d09e2118c39c92210e221c3c13b405f970a1d7ca7987610e720834045819880b31f6c3dd87bf240e1acc53c840d102e131c4d640578956180c13a82070f221b0c01c86ed19f608441a595c1061e169c1df401b800a00c400d8035817210ac49883b480370f9c1a18d4b085a4824372801b1bb22f12018d3df278e00c40078005260250e425f8035076a20bc4ed8c8d13c627244ee8d2119422e1424087c10f7e3d746e286b32d561cd437891e1203a039c480897306ba0cd42b99165045900d61da882f13ba32846798d2113b6160c3bc87bb0f961f242a98c8d1b8a1acc7718be08063352c21686611db20ed49e38031081206846af93de8063003c11b8a110062035c8fd40319b320814498401786860f9c6a584451179001e2c782eb015e582c1e08419053a429a002c007033a001400380c5001e041c0d581a50b1204f40a68017006a03743f080310202015c17582a506320d9c0ad900b019a163a02bc70b0fc2161443189fd135225f456088cd187234cc19b8351044e23042db4031800e031401a80dd0e1616243f08005001e041c00b805710c627f40188585038a233202bc34307ce48242168d4b00363b6437982b71c6622f439195c1027500d60028007018a003c08381ab0b1204f439d805f0b1e00d4080805707860ccc17582a506320d9c0ad8df5128224fc4948d8301ea181c189403580be001400380c5001e041c0d581a5027a005c018858f0b121c740078107029a071402c885907820fb403c8155064a292c0358035129101e62c282690e7601ac3eb88db1a6e27f4501897d126a233445485b50e221c3c00980b50ef501ae38e87b3053a41041cc8761128224fc2438963129627ec26284351026218a02cc5850cc216c4a2989790e221c3c646894310c6340c3598bf70fae01643d881651a9d017e00b873b000a001c062800f020e06ac09e80f1003a015e08085850b12053419880571bca207c47888cd28a61f2c3e486ab0d5224bc65889fd0cce039444886b301a5015e19885850e221c3c02a8c8d179a012c68186b317ee1e9c65380b100b1015638787110b0a25e44a489250b6a03b416a8276809732345e68d030d662fdc0d89274803b1c741a183e71cd20b946ec82bf17490016003819d001e001c083813d023e160c06281ab0b120534424800501ba1f845178e5f13661f2c3e48ca11bc610cc2da4005801e001c083813d023e160c06281ab0b12005c00e83cd0096163c08f810709d2160c40a89fd12fa16d40588de30cc203140768091091221641e0881513f624fc2c7814d038a48bc08b80048097001c00780170b12041c0d580c500961f243e5800f027a1624083811f003a163c08083c30666160c0a6884922ea0154073867328a50156007813d0b12041c08f801d0b1e04041e183330b0645d4073870f0e22163c08083c3029a02fc53b404b85d6003c09e81070356031408f801d0b1e1c7405783c122fe0fbc1f6845b055a106424195a7053a1f5c00a8bc7065627ec0eb893f02b60e7201fc70f0e22163c6468bcd1dc61acc38c846712123974973401d8b06053400e8101005a2054352809113fa06f4244897d131245642da907714ed00b638e82eb00f200b41958327261a120c00a83eb02e60af4b1d87b9055e0d2a00ec3e7085a205401f89fc800f00745c6800680630bac02a82ad2c1500be0708e5e800f001c00e8b31001e00c45c58b57168a00bc71689db179a1e145268339009616141c68c4b176a02d4091404b9c5a276c5e6925302123b4419c89e312ca277449f8a4d05d60a9418c83670bf217cc0ad84870c0e0e6c1d0931125fa2ba427082f70ade043c39a402f9662003c0188b8b16ae2d1471689dd194229344248bc916ce1b7c3c28c4b1c5a279c45489db179a277465083391b7602d4218802f01da015c44883012c621f2c285402f8f0a312c71689dd1942012c5da8411108e233a00ec00f000e00c45c58b57168a005c00e805f0e7601ac01780f10b0a003c5ab8e630cc21e14625838d0ba238b44ed8bcd149a352c202840716360cc445f899901be235c4838847023230641be81f3044e095a017c06b001e00c45c58b57168a38b44f388a913b6334c4ee8ca10f0a29345e48b670dbe398c62581bf0cc200bc0768d4b16361f2c67788bf01be015c3128847112223ec60c81e306a610f2035c00f00622e2c5a2806b011d017e5c58b451c5a278c6068785149a2e4c3858d3b1a661f2c3e48c190916017c2b1821903e61f141c680d704ee284458d406b801e)) (q (ReplayFast.packedGroup 6 0x2c0c19282d3036610ea042c3e713ca346419f8a1106d6035c1c1813315d101663f1858513ba254c65080c90206220c3bb866708d618ec0c385b6809f012c5c5800f16ae2934002801b000e00b441689e319d627746908ca109561c7400e805716362c0c113862104861d8412c8f9100b22ba2025c01b000e0334002802d097e021441689db191a174402585011705012e007882d13b632346888d37105a27744d3891106fe276c64686b317ee1c644ad873513ce22a45e68d210fc23c5442f849d009e2c4c1988571015e40743d3927500961e940858648809f217c3f0882d13ba269c48889db191a1acc1bf8bf70de2279c454834307ce013c57d83251485013e3f0837f105a276c64686b317ee1c644588269009e161441689e51a32220c333905313ee19145704085800a006c0038057095600b441689db191a3a6c38e84e30ec100b6301876301720684255871d04722ebc2f6401789563432003c017000e16240078b8b0ef22d9c5ab882b13ce22a44ed8cd3179a2774650802d01061f2c3e48b310b1229345c691e30672024c9bb402d800e2e2c00b802d0b12003c3bc8b6716ae20ac4f388a913b62f344f189c913ba328400284bf166216243bc8a4d171a478c19c8431007f1f24063402d8b12003c3bc8b6716ae20ac4f388a913b6334c5e689dd19422f24054802c806b0f1c21e818d03222f7a016cb310b1229345c691e3067210c479b8882802f003c00d8007171600d42c4877916ce2d5c41589db13c630344ee8bc9002e2e4c385859b007d005e1c98589001e1de45ab882b13b6334c5e689e3139227744a98d211942269c5268005097e1c740168efd01da021406386a3044a0a5c3e588bf022a153424980170126238c3ac8b1b02ce088476b85af0c710216016871d001e2d5c3338dd1002e039c58d40358b121de45b38b571056279c45489db19a627745e480a9006901e60df80ad087500d66698bcd194216243bc8a4d006a2e4c38587e5007f334c2c48a4d26ee155c008833b07162c6c3ef8efd085900d61c9879d10921cec0168efd01da22e418f840505fa10d426191d30f960f82018c0ab05320a6c11b9040800f00d40188007023e003c0838583018a001425f858f178e280c45489fd126a351c201814d038a236c466935924be07fc385870f022a1e9445788f7009a00fc3bd877d064a1cbc13c403f863e5a342618a26800f00d408f80310fce1fa400389fd023e003c0838583018a24d40e288cd26b21c4403c4007818a006c3f487e71dc61bc42c78403102a1f8406e871d001e041c01f8269064a001c0bb40798e1e119a01fc58f0806160c0a6803f12f2252409b403f838a00fc46540359d2600c4002800f006a2d345ae91c518f2160c3f487e7164e552c25f8ee3090a1bc434b88f512ba01e44088339105e4ddc4ee89db13ce112c6508bcd19a622a42ef91e324be289c21d4079947220ac4ee89e7194222a417391e309c901ce35687e90de2217c41589e7115227746508136806b00c40078035168e2eb46478b2108061fa43f38a2d175a276c5e6814500ab121409888c6806b31e43bc91b105d620ac4f388a9171a4922018c035029a031408f80790062040404789fd126a2b0402a80b901ba1c2c0454055806a047c03c8031011e27f46468101001e041c062801b000a00b4039968310361ca40ce805480e7041c08f858313f6455c352873b13fa24d404a80850b0605340ce87a723a622d46f2811500e502564fe8935023e087c25f814d023e1a9408389ff139227f44be80ed037a031a047c101001e041c062801b226e00b405c879d029a44dc016808f01b902461c78094811f1c2c7ae91370b061acc29686f10e32023c4d994e5003e232c492901d117d023e39a896d0e321c2c2c1915712aa02ec00f846b089e14a4283403180f2003c01a8107018a0e4c00d800507ce10b4047920913fa27ec4ff8a0313122b044a989c9115200c405c80dd0f9634d408f86a50b0606b40fe870b2c1e539469d834f029a1e7442480b1012206bc2068cad01ea187408f814d0392055442c838300a21bdc5d040b188160c7c50a84c3071e0f82048c7df0e6a02f44b6852680f3003c01a811f018a006c3f080dd005a01e4058811f13fa040449a821f023e1a94083814d037a0242058c01b006a1f8401880dc81231fa43f3888280f3067440a403580361e74424803500f202440588a3916ba2c4441789db191a44dc01680b9017e2e0a067c5330a6a378a05fc82f13c63034a7289db191a3d744ee8d211942160c6e286b30e6a1c6400f8bb50e2e1ddc7c38beb0a6a1322058c035156902be2c28ca1134e255400f846b089e1ce43178d3c812300d400d8c79011f0d0c43183fb1e7a3ac203cc0350036003c5148205169a2d1c03c8b09175a278c4ed8c0d191a2f3489b802d12d22d3c045d60f29ca225a03cc00f168e081401a80cf085900d61c9801b000a12fc3f087e70fd200d403c808b16ba2e0c2c1802d105e1a944ee89db052e254c6468bf7102a1a5c004816a81172eb44ed8c8d0ef21fa43f387e101162d7c51e90590b0620ac77189dd0de222fc690855281171de43f487e70fc200b42c28bf7090a021c48591b1145a2c2c5d689dd13b6269c6909157179a022c57982271f0e1e942678776811709a412b927480f3003c5a68b47169e) (ReplayFast.packedGroup 6 0x2f34ae8405f8e3a017c3c884ab068a3202038c3310de2130202fc2a5040e1c741ea8401229e4bc415781cc80ab129c1b381790029005e3c88016806f0a84075403585f609fa00ec02d0349006e41789db191a10543bc8bcd0836104c6fd8bc71f92231c24281150baa032a007c2290bf6165472389b8800b01d43d94003800a000c0a7400d8f9620bc4ee8ca100aa269c00d9157176a0cdc13882c2800700340028003001e0072011cd0108be255200ec02100fa0e540108b4b003a2ddc00dc81b105e27746908ca101da46f48ab870f003309dc1ac872b0a9100160018021001e00140838585018a05340068395066200643ce83ad049e03742c780710e16232c46683fd078624944a08eb30732407405986b080330ed4002c005001a000c1ca8881004221740078019017220c44ee89e313b6279c4d38d21127e30345e688a91222093c96b802322960ca41fd830d0fae006c4aa85810b0a1e7c5a68a6f169d006e00d8b83164e2fe416a8d93006a37d2011c0b9106227744d389111792279c45489db19a62f344ee893f12aa16ac00d8b832b6a316443d401b8e221c3c3858b2907860ff40398ed08033001400188810032452c194801b01864aba00dc0030032452c1fd888106521b040028da9001a0e546ef80b90ace0f3c4184019800a0034001839510ba003c5e480fa800b000c1d684b7294e003496b83b328d60e54440801b000a1b0419480190702108468481a5027e20c430389dd1a420f0cb438d9b2cb50016001801b075a12dca53800d07660fec0108585072a008c51c8b85000a2d72011c39507864b5c3bc87bb0976017c76e401b80060eb403f400d801a01e40a740078e161de421787390f96001c135801b22c9003603c8b77001a01e400780231696000c0108585146a2c9428e8779067220ac73089f7176a27744ed89e708e611ac3858711127e2f344548ed1016a01cc42383c7078a158a011c00d00f2000c010800f0cc22d2c2c28a35164a14743bc833910562ed44ee89db13ce1c2c388870f127e2f344548ed11baa01ca006c07916ee023c03c8003010a00842c282a707ce0d0c006886f006e0c6c052808b10fa02e41fd882b1cc227744f189e7194233ac45485b301ae284410c80d70b0a2de4011870b05b2523c5da8add0676038c1dd4037811e01e40018085004216141538e63146a2ce45ad877910562f7c4ee89e313b6035c6508c0d19a6284477e809316f21c2c2cd8c61176a00dc38c409387ce000c1a1800d0042003c38e8bef080207b41c4823a811f01e40078b4a81170f9c1a1820917dd021603c8b7700f22f7203fc00f287101e61f9800280e70ce40098fed073605943bd4037903a282401b40298b0a32844a985b30576404200ec33112ad000e00e8003029d0076001801d1702402403c40278056009c0149221143901766798a2c803b000c5c0805d13b6323400e8d3680bb2eb45bb401d80062e043eb8b770ef2003c5a5805d0e3a3444204882d13c6276c4b28bcd00e600741218761009e121c4068b38803b000c167801d0d0901ce3bc882d13b6334c5a58a3517962d6c456807280f30804498405d800650ea02cc333078636f46c9405788d609c43b788730cce110c80840558b0a199cb03404782f20cac1b3403582ca152a00dc7e5105e276c6698c590eda279c45489e319d627746508325006a01e437888f500360f1421e82db03c609e4833812f0e8237b200dc0cf0ac5001e8f2805c800b20bc4ee8d21066240743df807e8007000c062800f020e162400280070c06006c0ce80550b1e071402380dd0e163ffc4fe89351582233492989f10b0a042424383190bed011e0e2858f0b12011c43188db13fa090c49a84ff00b1011e25581c50b12180c3eb804f008e090c1858e0b0d424e142f7405580060674062800f020e16240a680050036001c01685d1097e03342c2808510c627f44fd89a91582254c02b80dd0e16564412a89f11a6a3c34466801111821f2c198805501161aac31b9011088e057453b408b8e161bc41d488ff08d608aa02bc003033a162400d8007019a001401680c5010a218c50188a913fa24d4494800f020e16140a68057003a05540808227116a0cc480e92751ae61aa43558648810b16243eb87e101ba015c00e804f02aa04041218325044e564c93a40558d52153431b404b89c6013a001c00300962cc45c5800f16ae001400d8007005a20b44ed8bcd13c630344ee86030672494c76881090486015402c8b930e1634ec24385f726060c6202ccd09009e1fdc01c4055800a006c003802d001e20b44ed8bcd0006012c5988ed10486494c5c58b570c061f5c0278b930e160424598833913ba25542c08585063217ca027c4ab20a9012e00180050036001c007802d105a276c5e68c8d171a344469b8d170d42012c5938b830e9a494a025cd17005a20b44ed8c8d1a061acc5e689dd134e17440258b2912223c5419c841b00a9012e3eb84ab0e3a1172001c04b1716013c5c9870b0036001c066800f16ae0014016882d13c6303402c800310ce3c3458189dd134e1f2c3858585149a32844aa8011065e0cc4460804316362ba41f3833f0c8501660258b8b000a006c003802d001e013c5c98b57019a174441689e3181a166c3858585149a279c45489dd12aa0044197833106762c6c02c8407010a))) (q (q (ReplayFast.packedGroup 6 0x34644ee8c950f0e1f3c0248035031e21340c881951acd00d64ed8c8d0a5a01243e680e70aca276c64689e319d6121439a886305e600d2073c82f13ca346435780e681e3567c04240eb98ae0a4a073d0851cfd038612689dd13b6091c4aa8bcd0fc60e441be40478eda03841208830802b011c22a801481cb1abc20b886481c70a9422940e18ee63f4a03ac82f00ea276a006c00d015902f6959831b1bbe052405e40038006050a06fc0032bc9028600180a0808b000c0224033800600ca06ec003026903660018320819b000c0dc40cb80060a3a064c0031d7d031e0018128818b000c51040c380061e5a05fc00318d102f600181a28177000c9ee40b580060a1a059c00303ed02c60018ef8815f000ca7e40678006019a056c003031502ae00181888153000caa340a78006332a051c0031491027e00181588137000c5cb40998006050204ac00315cd024e0018b5480ff000c5c8407d80062e7a038c003168501560018b648047000c34f401f80062e2200cc0031601003e0018b2e801b000c007807114722e245888b8301722e9c4ee89e313ce32546908c0d11521f3c00c80210f9a3ce42cf86250aca23eca438317001a2d742c594e5003e2ed41aa802303f2437419281b505110036001800f00e22e0c5c48ba713ce22a458889dd192a1f3c51c80b9003200843e68f390aca521c18b805513b62f34690800d0b2a17ec66686c10bde04248a4848706fa4a3c645824d03f101560388b768033000c0388b891622003c5c18ba713ba05a45938c950f9e279c45489db191a348405c8a39001a16a45c591c50f7a21845c286a116ee37c435986610f9a0064150807f0ce201541b382af05fe01f40bd8a7904320226392809880ff0a84164837480e3000c3e38b7f0f8e000c006800f00e20e5403f8767105a276c5e689e3181a022436085950bf633342f78109090e34ecb4e81b88113000c385802116ca162c051407f80064ee2038c7c70006003c7a44019905a276c646809f0ac60f74335400f80322ddc00180191712003c1ca8071290e01fc417800317121fcc38e8395001a27744ed8169179a2c9c9548059075e39bc89c8045211a0fec12185bc80ff000c5c481a115f220b42f389e7164e22a47e583fb1cde0112038c003058200663e3801880b3000c3c88401083e0ec200cc019005900e638e908d2ada090c6da8e8c805b000c5bf4019975a276c5e689e319d6003c0168003072a0034a1381050e3a1fcc3d983030156006401c9139075e333427f8b2e8073000c38e908d2ada090c6b580448033000c30787910032363c25284a902361d6c1218c06805b000c1ca8b011ee21eec5cb871d0fe601fc3108243211a1d6c06084a91bbe46dc02240198d82391a007c00327aa003c02c8b76801f0064007802d001a022c02c803901122c9c0b489fb00e1022600682c90542024a038c2c90542202c049958c80730164045800d001e0b2400c82a1005a20b44ee8169007101663e380188073024c593401980062dfc001800f17122eb44ed8c8d005a003401c84bf00b214b400c405980060b241508b6502da0c6407f401980060b245c48bad13ba276c64680a50f3a24fc69082a1003100e6001800d001e0b245c48bad13b632344ee893f1a420a840168b4300d62d9429680a50f3a00663598ee3010e24840498003165e551c02c400f801e43b40018b7f001f00b403881a5105a0dfc4ee89db192a32340078f390f9e1f3401c8a390032158a01cc7c7001f000c03881a5105a2d0c05280891712276c6698c8d13ba00b4006809516ca026c0b68229014e2cbc054800f0fee1d4401c8ca2801f003438e940504521c7473784790f6600e400782b7048902a63768215069600e400a85f325e20afca0940a7979a323466740958006292435290e30129029600191888113000c0388b89034a20b44ed8c8d13c633ac4758b011ee2022409583250d66102406940958b1644dc40a91570386288c1cb848480e3003430780710f2202543e38e650e3a029451c802d16ba20bc35289dd13b632546468f390f9e14b45338138814b16540534095800601c43c8800d0c1e2e245d689db191a02545cb871d014a2d9404d80a7845212ac2f640a580063afc40a40958006377473586a11cb101c601681a100e21f1c57c882d13ba32543e78f3913b62f3464689e313920dfc25f8a390f9a158c2b289750ae60c7475086f080e3000c0d0882d13b632344ee8d2106fe00b45248b8916021acc5fb80708127011c047c45b0d39022e001942680ff000c053407d832a065c1ae402d80064c2200cc6b317ee1bc2006c003031600345bb87c700062dfc006c0031df200345888003171200644f58438803301fc4178003034a2e2451c89dd13b623ac64a8c8d05ae01f43e787cd10ea00b42968b5c801b0064010839513d6000c010858503ee003200cc08b0032000c0458a4903ee2e7c41689dd13b634846468bcd0f961acc75f83311d42340c80e83f68117000c96e407b8b06009e359808480331de441789dd194234843e98019134e009c045401990362064388870f00f6006203fc003171228e403f882a811720b44ee8c950ae21f443e983df0ac61f146224085905e276c6698c8d115a0f92034c375055e01a203fc8eb119101ae18c806a80fb000c160407995a62c840898a2280eb) (ReplayFast.packedGroup 6 0x1064ed8c8d11d6004c095807d01921acc431880f01a5009e009882d13b63234001802100fa03240528d1710c601fc3eb871d008e023c10e961300b64b94155809b01a9004e0208013004e015c00181a1034a022c02c882f22061f1c4ed8c8d00b901060098003004e01e40459103009a010203cc01301021f1c02b8b5c80bb46c45ae404d808e1c743f989b68027015c8768013105e2774650805d13b6323464a80211dd6440c3e387cf16ba2b3403d40278172009c03c80570256057c4f18ceb189e1f1c3e78a7916ba2e0c57c858b08c237e412680e1009a09cc19d88af1202014a04fc0bb220602063528e0c804f015c8768021002602ec058910303ea20ac2c1802680f3015c8768003008e027c77580790042199405b87c716ba054c5c14079a1da000c023809f1dd6015c09580bb220607d4415840913b6279c7a18e7f191a22a47c6815110c60b642b1862505ea2ab202bc07900ae43b4045801d00833bac332858501161e743e387cd0f9e28e44168ce113ba254c0204051802e014418396130ff221bc6ef81cf283d01e6001806f21d900e601c83d880df0084023808b00920adc01e80c31179015e8768003008e015c04f801313b201bc2ca843f0d0e00f403c9271011601dc040812503a20c3423b87b30f6a02ac1c2408f811e022a06ec0470542209a020c12b13ee064c032859f12e2234c124804081871c941de400d893e003205eca89001902d605e850a81570b2c00640a99f360032053d5670019028607c800c813f1c1c006409b81de003204cccdf0019021e719800c80ef01dc0064085865a0032040cf41001901e6213800c80eb06140064073817a0f82033d21500190186687800c80af03f40064053817a08ba027c3730019012e1b6800c808f0d0c0064041817a03a201ec3e3001900e611a800c806f08dc006401b8466003200bc3830019004e00682c90542573a007c0f30019001e020800c8007006c0108013001e028c003873b003e0ce40598bad13ba276c4f3893f179a22a400180550b163f4c180870f014e037c929803700e5000e0068013000601c400f8bad13b62f344ee800f000e006c19c801701820d1c01c858117de022a01ccca1003e00844aa870901861fcc315928b07f6037436093fe802f001c009801b003e2eb4001807113b62f340078339014e037c00b801f175a276c5e692530212090c4f388a913c625944ee893f06720084051873b12aa0c04061870f00e6506c84683c7078a02642438ccd25fa024c2cf83ab0719005e2c0808b001a00e49fc8bee8007004c00f8bad13ce22a44ed8bcd13ba003c003801b06720084051801700aa162c4aa80c30006006406f92531f9600de08a83c70245000e3f9802100aa162c4aa87090f22363c03a862b090e0fec18a8002802f001c00d80170115006e009801b00e21e1403e800f0146001c00f882d13ba276c49f8c8d179a105405483391fd634445e38fd51f92106c68187d70c96021c38c88ef1216248401b812d0c6a20ec0fd83a0806f0ce401e81fb05520b4403080808037004c03e800f000e007c5d689db191a2f3400d80a91fd62f1c7ea881501361f5c121804f00a9006e009801f00fa003c051801a8067160c0424031801a16542fd84ed223e00cc2e240138026069407b401b8672006a009ce65002600840038017006220bc4ee8ca1192a017417c8665040a55ec58f40318026001c3f9871d00ea068441689dd192a24fc17c92c910963e743d940178fe61c7400b804a8027399401b8057105e27744ed8c95191a0be4009882f01424b2402b8037013e001c4ee89db194232545e6805d05f219848768031008e014a018c00d0f221c7430e8051070600c40ab87b303ca2f0202bc0070e3a12ac02b882e80bf047402f4037801a00dc03c806701f202860d080f680cf2e3441789db179a014c9a58a2d00cd01e6003871d095617f42ca84a10ec603da01bc00d000e1c7401b4075801a1e4438e87f31b1e126c25283a6808f011c071807515bd011e3bc804680cf276c669884500f1015e88189db179a32340038d5b2591011e64680e301ca14b41e980f515ad00de15080371cad004e3328b5723622d1a003c0fb000e004c02a80b5001e0254010858b00fe1db40898339007720c44ee89db01fe2552009c0fb001e01fc05780b50142333408484b4800f03ec03f800f014602d4010810100aa001c0238070800f03ec0808055016a01fc007876d0146008425f803b0126019c4ee89e313b6279c4d38ca112a62724454801f017a334c62c858b0eda1c2c140830126ee0d040038061078e312c00980568077003405780fb007602aa080c0b5015e03ec0078101020e02860508092820f003430386c127d613b465184510d0e11fa080c00d015e181c05a86c101f601fc00780211e060ce40558093174e16144ee89550e16007a055c00d0e0e02aa07fcbcd19a61342023c339008d03ee05c80f78f8e0a12050c0210b0a028205ac0b500fe01f40548d16816b02d45c98a4d16621db4abd40b5816a2e3468b405d80ba28a207acc4d2ba103c6006860f09f1039e5ad8b4b179603c2071c413067232345e68d112372340c20d8876817b0d3c006402793ba276c3e78c95191a2b340134091813202f201ac7cf064a00d48b1809080930a9418c830901c6115a01ac82f13ca)) (q (ReplayFast.packedGroup 6 0x399400381a5000a081441789dd13b63284646800b0002199487f873300ba00745bb400193b6323400680030036011c02f82ab000234443508069059a0c240338009056e00dcaa08bd28017082c5c54005801a001c00180470016003c41789db191a1de4002400f80060094006c0b9000d001602e8b8a800300144f28d190002276c64689dd192a328435987cf01cd0026033804700c20edc0b99602800f022c007800d00061fcc38e80070a8a377c8db8044800f00240038093001a001404a882b13ce22a4010801f13ba3284076800f0006004400a83930f96028c2b180730de2023417683fb0089004600280950042005400180a30726020c2038fa3011a0c8c039400f81160024003800d000a0254049882b13ba01fc0108585003e1c2c5da801513ce22a44ed8cd313c630344b289c90146003c008801300aa3164017803f0fca220a00ac585012d0046004801f000e024c006882b13ba276c66989e7115201fc01085850e162ed4007801313c630344a989a7014600543f180bf136215442a6824d0022230431b40158012003400380931056278c00b85d113ba008442e801f0146000c1c98014802f30342cd801e802b192c081888311de199c01440138e1600840028095194203b42c2800301460e4c0d78083195a21bc02a86c110fa0fec16c808d00220cec03981970085003600480a50012001c0498005012a20bc4ed8c8d00fa007c05186b3001a2fdc2c2837f0de2025c45f400d800600240028095003e001c049882f13ba276c646800d001e01f435989e711523284051801300320c9400a80551b8a3b8c37888bf03c2478421e40158e3a011c0358049018200f415b831080271c74001807d0192006c431886505561f5c3508069061200f415b87b106ca021a006c07f0192032a003c003000e0034026808a801b022c004807d000e000c023800b019201549a58024800f022c0078009003e0034010807f0e16001404a8bad13b6334c4f18c0d0146004c02a858b02222ed42cd833b067a001a009c003000a011c9458595199a004c39180a9229e01dc996400f801200b2006c01700fd00267328009001e00843ce800c8013000c0078009009a3992007ce65004e1e74006800f000a05bc004871d0006011c0478e6f08b605e400a8ce107822f4c79f8d05056e0aac034804b039a06a423e40158cc243b400a849905560ab40338d04801f3994013879d001a000c004801b0556009c023808f1cde05e400a8ce107822f4c79f83b9056e01a40e681d506120ab4157800f00450056330801521d9006e38e80470036096cb2640279cca009c00180470012002c04f402780060024012c71d01b9002e38e8595014e02f2004ce65001200843ce800b0019004e023928b0122165488f87230151002e0058005105627744d3891113ce22a44ed8cd313c6303467580090042004c3e38adf15f22e0c5ae8a790f9e1f340888c5922c65aac2cf82510496240c02990668027000c0028047251602443918725199a05bc04240099cca1e740098009001b00ac05840098026001406c879d0016057c4ee89db12a6003405d910319a604442c58c8d00060e4c0128a230d4a3ccc04e840b021a04e400481bb12da1414031866904c9003600580030b2a02bc2fd809904c60034330803101e200e41414013a206434c005800501b2009c05d882b13ba269c48887c71056276c6468a3713ce22a44f189c915f2471401a400d801600140b78003008e33841e0800d17c62f4c93880748017399400580210f3a004c015c5850cca000c1c9882b19c239844ee83dd07b600ac6508953182214cc032862512e223bc8f7844101d5004e0098eea801739940098005001620ac4ee89db13ce269c66988a91222036405d80b10b0600cc3368113044a001406c9103109610240464033816220ac4ee8c951942567c2c189a71222276c6468ce12206033c16e809d10ea44ac019400b8f3a004c002800307260364058882d13ba276c4d38ca1192a254c6468911004e19942c28c1104de43fc33780db07b6440c29980650c4a102414f897111de340c0054027800601bc0574013800a1f343e787c715be28e45c1801316ba20ac4f189db13ce30346468bcd19a622a401380210b16044462c80d102261bbc24a803b06760cf444d87df063e458a013c7c7170639940019103114a23a405782a10d420b2400a806900360222009c7c71706399400987a32205004e0018005008e165494587230152024421f8ccd229e01da002c0130166001200bc0c91a2e01f2002c013000a006441689e71152276c5e689e3181a277400f80a30006022c3e487cb002e0fec0648405080e010403f870b049a009c4338d3900aa1f8c24a806d0bad01067378044804f1c2c0668866802f004c19280a300060e4c7e584c300e500160138017002620b44ee8ca10006022c020800500a201fc38e804d1cde01643f981050126011406387b32272035c1d2827d009d0146013801300aa162c41689db19a6278c606801f01461c2c2cd839f119601c419d833d0142024c77e80078fbe0e2a002c013105a009c02080030116007c00387090e1601fc3f980050209001e0458013105a009c0208003008e001c0498585003e1f2c3e489dd12a632844ed80a302560044465833b016a199c62585b3018a230c30586a100a1) (ReplayFast.packedGroup 0 0x568007016600040d080068003000400381a51cca003402c80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460609 : (runProg 6 (evenMask 217) (s2460609,get4 s2460609 0) p2460609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h54 h56 h58 h59 h61 h64 h91 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460609 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2853 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z809 1),Z3885,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1537 32),Z2253⟩,⟨⟨(R u7 Z294 7),Z3293,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z3968,Z986,Z986⟩,(R Z1743 u114 114),Z2362⟩,⟨⟨Z468,Z3489,Z468,Z468⟩,⟨Z1132,Z4046,Z1132,Z1132⟩,Z1869,Z2484⟩,⟨⟨(R Z631 u69 69),Z3713,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4146 u48 48),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2064,Z2662⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2942 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3911,Z854,Z854⟩,(R (R Z1581 u91 91) u96 96),Z2269⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3331,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3988,Z1013,Z1013⟩,Z1773,Z2382⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨(R u32 Z1174 32),Z4080,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1904 u69 69),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z670 70),Z3757,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),(R u121 Z2106 121),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z897 u114 114),Z3929,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1647 1),(R Z2302 u61 61)⟩,⟨⟨Z391,Z3384,Z391,Z391⟩,⟨(R Z1051 u69 69),Z4006,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1803,Z2414⟩,⟨⟨Z561,Z3593,Z561,Z561⟩,⟨(R u57 Z1235 57),Z4110,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1949 70),Z2613⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2158,(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u91 91),Z3948,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1687,Z2329⟩,⟨⟨Z433,Z3434,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1838,Z2462⟩,⟨⟨Z590,Z3653,Z590,Z590⟩,⟨Z1298,Z4127,Z1298,Z1298⟩,(R u71 Z1999 71),(R Z2646 u123 123)⟩,⟨⟨(R u32 Z751 32),Z3861,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1506,(R (R Z2195 u44 44) u59 59),(R u56 Z2811 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2857 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3897,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2257⟩,⟨⟨(R u71 Z301 71),(R (R Z3314 u96 96) u120 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,Z3974,Z993,Z993⟩,Z1748,Z2367⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4052,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,Z2488⟩,⟨⟨(R u6 Z641 6),Z3719,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1421,(R Z4151 u114 114),Z1421,Z1421⟩,(R u57 Z2074 57),(R u56 Z2666 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3917,Z863,Z863⟩,(R (R Z1585 u91 91) u96 96),Z2274⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3339,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z3994,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1778,Z2396⟩,⟨⟨(R Z526 u91 91),Z3566,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R (R Z1213 u96 96) u120 120),Z4084,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u54 (R u6 Z1915 6) 54),Z2544⟩,⟨⟨(R u70 Z677 70),Z3778,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1459,Z2117,Z2738⟩⟩,⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨(R u27 Z903 27),Z3935,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1655 1),Z2307⟩,⟨⟨(R u65 Z403 65),Z3390,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4012,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1823 u44 44),Z2419⟩,⟨⟨Z568,Z3614,Z568,Z568⟩,⟨(R u121 Z1260 121),Z4114,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1967 7),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3829,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),(R Z2166 u122 122),(R u56 (R u54 Z2765 54) 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3236 u59 59) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3956,Z951,Z951⟩,Z1698,Z2337⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4031,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1842,Z2466⟩,⟨⟨(R Z602 u5 5),Z3660,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,(R Z4132 u48 48),Z1312,Z1312⟩,(R u71 Z2004 71),Z2650⟩,⟨⟨(R Z786 u96 96),Z3866,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1516,Z2207,(R u56 Z2815 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z2866 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z834 65),Z3901,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1546 27),Z2261⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3978,Z998,Z998⟩,Z1754,Z2372⟩,⟨⟨Z481,Z3510,Z481,Z481⟩,⟨(R u71 Z1153 71),(R Z4056 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1886,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3733,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4156,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R u57 Z2081 57),Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3921,Z872,Z872⟩,(R u32 Z1595 32),Z2280⟩,⟨⟨(R u1 Z370 1),Z3353,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3998,Z1034,Z1034⟩,Z1786,(R Z2404 u48 48)⟩,⟨⟨Z538,Z3572,Z538,Z538⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4089,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1923 6),Z2551⟩,⟨⟨(R u7 Z688 7),Z3784,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,(R (R Z2138 u44 44) u58 58),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨Z187,(R (R (R Z3205 u118 118) u122 122) u125 125),Z187,Z187⟩,⟨Z911,Z3940,Z911,Z911⟩,(R u65 Z1670 65),Z2315⟩,⟨⟨(R u65 Z411 65),Z3413,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1065 6),Z4016,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,Z2424⟩,⟨⟨Z575,Z3619,Z575,Z575⟩,⟨Z1277,Z4118,Z1277,Z1277⟩,(R u7 Z1976 7),Z2626⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2170,(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3247,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u28 28),Z3960,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1707,(R Z2351 u48 48)⟩,⟨⟨Z451,Z3462,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4037,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,Z2471⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,⟨(R Z1320 u122 122),Z4137,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u56 Z2023 56),(R u56 Z2654 56)⟩,⟨⟨Z792,Z3875,Z792,Z792⟩,(R Z1528 u96 96),Z2218,Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3905,Z845,Z845⟩,(R u27 Z1552 27),Z2265⟩,⟨⟨(R u71 Z313 71),Z3323,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3982,Z1002,Z1002⟩,Z1768,Z2378⟩,⟨⟨Z496,Z3517,Z496,Z496⟩,⟨Z1163,Z4061,Z1163,Z1163⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3746,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1450 u61 61),Z4161,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2098 121),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3097,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,(R Z3925 u114 114),Z892,Z892⟩,(R (R u32 Z1611 32) u64 64),Z2298⟩,⟨⟨(R u1 Z379 1),Z3376,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,(R Z4002 u114 114),Z1041,Z1041⟩,Z1796,Z2410⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3578,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4105 u48 48),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1938 70),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3791,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),(R (R Z2143 u44 44) u58 58),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3944,Z925,Z925⟩,(R u65 Z1679 65),(R Z2325 u125 125)⟩,⟨⟨Z424,Z3425,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4022,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,Z2430⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,⟨(R (R Z1293 u28 28) u58 58),Z4123,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1991 71),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1494 32),Z2188,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u28 28),(R Z3964 u48 48),(R Z977 u28 28),(R Z977 u28 28)⟩,Z1724,Z2358⟩,⟨⟨Z459,Z3471,Z459,Z459⟩,⟨(R u7 Z1126 7),(R Z4041 u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1851,Z2480⟩,⟨⟨Z622,Z3707,Z622,Z622⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z4141 u48 48),(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R Z2060 u120 120),(R u56 Z2658 56)⟩,⟨⟨(R u1 Z802 1),Z3881,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),(R Z2222 u123 123),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2854 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3886,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1538 32),Z2254⟩,⟨⟨(R u7 Z296 7),Z3296,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3969,Z990,Z990⟩,(R Z1744 u114 114),Z2363⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z633,Z3715,Z633,Z633⟩,⟨Z1415,(R Z4147 u114 114),Z1415,Z1415⟩,(R u57 Z2067 57),Z2663⟩⟩,⟨⟨⟨Z35,(R u121 Z2943 121),Z35,Z35⟩,⟨Z856,Z3912,Z856,Z856⟩,(R (R Z1582 u91 91) u96 96),Z2271⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3333,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z3991,Z1019,Z1019⟩,Z1774,Z2393⟩,⟨⟨(R Z521 u91 91),Z3539,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4081,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,Z1905,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z673 70),Z3763,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1455,(R u121 Z2107 121),Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3930,Z898,Z898⟩,(R u1 Z1649 1),Z2303⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1812,Z2415⟩,⟨⟨Z562,Z3596,Z562,Z562⟩,⟨(R u121 Z1249 121),Z4111,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1952 u118 118),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1482 32),Z2161,(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u91 91),Z3951,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1693,Z2334⟩,⟨⟨Z434,Z3436,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4027,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1839,Z2463⟩,⟨⟨Z596,Z3654,Z596,Z596⟩,⟨Z1301,Z4129,Z1301,Z1301⟩,(R u71 Z2000 71),Z2647⟩,⟨⟨(R Z761 u48 48),Z3862,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1512,Z2197,(R u56 Z2812 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 (R u54 Z2860 54) 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z828 65),Z3898,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1543 32),Z2258⟩,⟨⟨(R u71 Z302 71),(R (R Z3315 u96 96) u120 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z994,Z3975,Z994,Z994⟩,Z1749,Z2368⟩,⟨⟨(R u27 Z477 27),Z3505,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1148 71),Z4053,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1881,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3721,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1422 u91 91) u96 96),(R Z4152 u114 114),(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R u57 Z2076 57),Z2667⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3918,Z866,Z866⟩,(R Z1586 u91 91),Z2275⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3341,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1028 u5 5),Z3995,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1780,Z2398⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,⟨(R (R Z1214 u96 96) u120 120),Z4085,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u6 Z1918 6),Z2545⟩,⟨⟨(R u70 Z679 70),Z3780,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,Z2124,Z2739⟩⟩,⟨⟨⟨Z162,(R u54 Z3178 54),Z162,Z162⟩,⟨Z905,Z3936,Z905,Z905⟩,(R u1 Z1656 1),Z2309⟩,⟨⟨(R u65 Z405 65),Z3408,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4013,Z1057,Z1057⟩,(R Z1824 u44 44),Z2420⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,⟨(R u121 Z1261 121),(R Z4115 u48 48),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1968 7),Z2621⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,(R Z2167 u122 122),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3237 u59 59) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3957,Z952,Z952⟩,Z1701,Z2339⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨(R Z1105 u118 118),Z4032,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1844,Z2467⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨(R Z1317 u122 122),(R Z4133 u114 114),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2005,Z2651⟩,⟨⟨(R Z789 u96 96),Z3868,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1517,Z2211,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2869 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),Z3902,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),Z2262⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3979,Z999,Z999⟩,Z1757,Z2374⟩,⟨⟨(R u27 Z484 27),Z3512,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1155 71),Z4057,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3735,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1428,Z4157,Z1428,Z1428⟩,(R u57 Z2083 57),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3922,Z873,Z873⟩,(R u32 (R Z1608 u28 28) 32),Z2285⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,(R Z3999 u48 48),Z1035,Z1035⟩,Z1789,(R Z2406 u48 48)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3574,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1223 57),Z4102,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2553 54)⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R (R Z2140 u44 44) u58 58),(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3206 u118 118) u122 122) u125 125),Z188,Z188⟩,⟨(R u27 Z913 27),Z3941,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1673 65),Z2317⟩,⟨⟨(R u65 Z412 65),Z3415,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4018,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1829,Z2425⟩,⟨⟨Z576,Z3620,Z576,Z576⟩,⟨Z1286,Z4120,Z1286,Z1286⟩,(R u7 Z1977 7),Z2627⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2181,(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u28 28),Z3961,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1710,(R Z2353 u48 48)⟩,⟨⟨Z453,Z3467,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4038,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1848,Z2473⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,⟨(R Z1321 u122 122),Z4138,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2033 u48 48),Z2655⟩,⟨⟨(R u1 Z795 1),Z3876,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1529 u96 96),(R Z2219 u123 123),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3906,Z847,Z847⟩,(R u27 Z1553 27),Z2266⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3325,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3983,Z1003,Z1003⟩,Z1769,Z2379⟩,⟨⟨Z501,Z3519,Z501,Z501⟩,⟨(R u32 Z1168 32),Z4062,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3749,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1451 u61 61),Z4165,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2100 121),(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3098,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z894 u114 114),(R Z3926 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2299 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3378,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z4003,Z1043,Z1043⟩,Z1797,Z2411⟩,⟨⟨Z554,Z3579,Z554,Z554⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4106 u114 114),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1940 70),Z2594⟩,⟨⟨(R u7 Z700 7),Z3792,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2150,(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3210 u118 118) u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3945,Z928,Z928⟩,(R u65 Z1682 65),(R Z2326 u125 125)⟩,⟨⟨Z425,Z3427,Z425,Z425⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4023,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1834,Z2431⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨(R Z1294 u58 58),(R Z4124 u48 48),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),(R Z2642 u123 123)⟩,⟨⟨Z735,Z3858,Z735,Z735⟩,(R u32 Z1496 32),(R (R Z2191 u44 44) u59 59),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3261 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,(R Z3965 u114 114),Z979,Z979⟩,Z1730,Z2359⟩,⟨⟨Z460,Z3472,Z460,Z460⟩,⟨(R u7 Z1127 7),Z4042,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2481⟩,⟨⟨Z625,Z3708,Z625,Z625⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z4142 u48 48),(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R Z2061 u120 120),(R u56 Z2659 56)⟩,⟨⟨(R u1 Z804 1),Z3882,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2250,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2855 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3895,Z814,Z814⟩,(R u32 (R u27 Z1539 27) 32),Z2255⟩,⟨⟨(R u7 Z297 7),Z3302,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3970,Z991,Z991⟩,(R Z1745 u114 114),Z2365⟩,⟨⟨Z472,Z3495,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4049,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1875 u5 5),Z2486⟩,⟨⟨(R u6 Z635 6),Z3716,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1416,(R Z4148 u114 114),Z1416,Z1416⟩,(R u57 Z2070 57),(R u56 Z2664 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3915,Z858,Z858⟩,(R (R Z1583 u91 91) u96 96),Z2272⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3335,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z3992,Z1022,Z1022⟩,Z1775,Z2394⟩,⟨⟨(R Z524 u91 91),Z3563,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u56 (R u32 Z1181 32) 56),(R Z4082 u48 48),(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u6 Z1912 6),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z674 70),Z3775,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,(R u121 Z2109 121),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),Z3933,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1650 1),Z2304⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1820 u44 44),Z2416⟩,⟨⟨Z563,Z3602,Z563,Z563⟩,⟨(R u121 Z1251 121),Z4112,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,(R Z2616 u59 59)⟩,⟨⟨Z709,Z3825,Z709,Z709⟩,(R u32 Z1483 32),(R Z2164 u122 122),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u91 91),Z3952,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1695,Z2335⟩,⟨⟨Z437,Z3437,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4029,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1840,Z2464⟩,⟨⟨Z599,Z3656,Z599,Z599⟩,⟨Z1303,Z4130,Z1303,Z1303⟩,(R u71 Z2002 71),(R u56 Z2648 56)⟩,⟨⟨Z772,Z3863,Z772,Z772⟩,Z1513,Z2198,(R u56 Z2813 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 (R u54 Z2862 54) 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),Z2259⟩,⟨⟨(R u71 Z303 71),(R (R Z3316 u96 96) u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,Z3976,Z995,Z995⟩,Z1751,Z2369⟩,⟨⟨Z478,Z3508,Z478,Z478⟩,⟨(R u71 Z1150 71),Z4054,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3722,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4153,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R u57 Z2078 57),Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3919,Z868,Z868⟩,(R u32 Z1589 32),Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3351,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1031,Z3996,Z1031,Z1031⟩,Z1783,Z2399⟩,⟨⟨Z528,Z3569,Z528,Z528⟩,⟨(R (R Z1215 u96 96) u120 120),Z4087,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u6 Z1920 6),(R u54 Z2547 54)⟩,⟨⟨Z682,Z3782,Z682,Z682⟩,Z1462,Z2126,Z2742⟩⟩,⟨⟨⟨Z163,(R (R (R Z3181 u58 58) u61 61) u64 64),Z163,Z163⟩,⟨(R u27 Z907 27),Z3937,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1659 1),Z2311⟩,⟨⟨(R u65 Z408 65),Z3410,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z4014,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1825 u44 44),Z2421⟩,⟨⟨Z570,Z3616,Z570,Z570⟩,⟨(R Z1263 u91 91),(R Z4116 u114 114),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1971 7),Z2623⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R Z2168 u122 122),(R u56 (R u54 Z2767 54) 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3245,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z955,Z3958,Z955,Z955⟩,Z1704,Z2346⟩,⟨⟨Z448,Z3445,Z448,Z448⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1845,Z2468⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨(R Z1318 u122 122),Z4134,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2011,(R u56 Z2652 56)⟩,⟨⟨(R Z790 u96 96),Z3873,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1525,Z2214,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 (R u54 Z2875 54) 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z837 65),Z3903,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,Z2263⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3980,Z1000,Z1000⟩,Z1760,Z2376⟩,⟨⟨(R u27 Z490 27),Z3514,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1156 71),Z4058,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3737,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1440,Z4159,Z1440,Z1440⟩,(R u121 Z2093 121),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨⟨Z88,Z3095,Z88,Z88⟩,⟨Z876,(R Z3923 u48 48),Z876,Z876⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2289⟩,⟨⟨(R u1 Z376 1),Z3373,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,(R Z4000 u48 48),Z1037,Z1037⟩,Z1794,(R Z2407 u48 48)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3575,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 Z1225 57),Z4103,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2554 54)⟩,⟨⟨(R u7 Z694 7),Z3787,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1471,(R (R Z2141 u44 44) u58 58),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z189,(R (R Z3207 u122 122) u125 125),Z189,Z189⟩,⟨(R u27 Z916 27),Z3942,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1675 65),Z2320⟩,⟨⟨Z417,Z3417,Z417,Z417⟩,⟨(R u6 Z1069 6),Z4020,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1830,Z2427⟩,⟨⟨Z577,Z3623,Z577,Z577⟩,⟨(R (R Z1291 u28 28) u58 58),Z4121,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1978 7),Z2630⟩,⟨⟨(R u71 Z729 71),Z3840,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1492 32),Z2183,(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3258 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u28 28),Z3962,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1716,Z2356⟩,⟨⟨Z454,Z3469,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4039,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1849,Z2474⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,⟨(R u27 Z1336 27),Z4139,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2042,Z2656⟩,⟨⟨(R u1 Z798 1),Z3879,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),(R Z2220 u123 123),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3907,Z849,Z849⟩,Z1575,Z2267⟩,⟨⟨Z315,Z3327,Z315,Z315⟩,⟨Z1004,Z3984,Z1004,Z1004⟩,Z1771,Z2380⟩,⟨⟨Z504,Z3521,Z504,Z504⟩,⟨(R u56 Z1170 56),Z4078,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R Z1901 u69 69),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z667 70),Z3754,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1452 u61 61),Z4166,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u121 Z2102 121),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z895 u114 114),Z3927,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2300 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3380,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z4004,Z1045,Z1045⟩,Z1798,Z2412⟩,⟨⟨Z556,Z3589,Z556,Z556⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4107,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1944 70),Z2607⟩,⟨⟨(R u7 Z701 7),Z3803,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1479 u125 125),Z2154,(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3211,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3946,Z931,Z931⟩,(R u65 Z1684 65),(R Z2327 u125 125)⟩,⟨⟨Z428,Z3432,Z428,Z428⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z4024 u48 48),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1835,Z2432⟩,⟨⟨Z584,Z3651,Z584,Z584⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4125 u114 114),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1994 71),(R Z2644 u123 123)⟩,⟨⟨Z739,Z3859,Z739,Z739⟩,(R u32 Z1497 32),(R (R Z2193 u44 44) u59 59),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3263 u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,(R Z3966 u114 114),Z981,Z981⟩,Z1741,Z2360⟩,⟨⟨Z463,Z3486,Z463,Z463⟩,⟨(R u7 Z1129 7),Z4043,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1857,Z2482⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z4144 u48 48),(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R Z2062 u120 120),(R u56 Z2660 56)⟩,⟨⟨(R u1 Z806 1),Z3883,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2251,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2856 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3896,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2256⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3312 u96 96) u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z3973,Z992,Z992⟩,Z1746,Z2366⟩,⟨⟨Z473,Z3498,Z473,Z473⟩,⟨(R u71 Z1144 71),Z4051,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1876 u5 5),Z2487⟩,⟨⟨(R u6 Z638 6),Z3718,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1417,(R Z4150 u114 114),Z1417,Z1417⟩,(R u57 Z2072 57),(R u56 Z2665 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3916,Z860,Z860⟩,(R Z1584 u96 96),Z2273⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3337,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1777,Z2395⟩,⟨⟨(R Z525 u91 91),Z3564,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1190,(R Z4083 u114 114),Z1190,Z1190⟩,(R u6 Z1914 6),(R Z2537 u114 114)⟩,⟨⟨(R u70 Z676 70),Z3776,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,Z2112,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z141,(R Z3104 u122 122),Z141,Z141⟩,⟨Z902,Z3934,Z902,Z902⟩,(R u1 Z1653 1),Z2306⟩,⟨⟨(R u65 Z402 65),Z3388,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4011,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1821 u44 44),Z2418⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,⟨(R u121 Z1252 121),Z4113,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1965 7),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3828,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),Z2165,(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3235 u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u91 91),Z3955,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1696,Z2336⟩,⟨⟨Z440,Z3439,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4030,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,Z2465⟩,⟨⟨(R Z601 u5 5),Z3658,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1307,Z4131,Z1307,Z1307⟩,(R u71 Z2003 71),Z2649⟩,⟨⟨Z778,Z3864,Z778,Z778⟩,Z1514,Z2201,(R u56 Z2814 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 (R u54 Z2863 54) 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z832 65),Z3900,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),Z2260⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z997,Z3977,Z997,Z997⟩,Z1752,Z2371⟩,⟨⟨(R u27 Z480 27),Z3509,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1152 71),(R Z4055 u48 48),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1884,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3724,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4155,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R u57 Z2080 57),Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z870,Z3920,Z870,Z870⟩,(R u32 Z1590 32),Z2278⟩,⟨⟨Z368,Z3352,Z368,Z368⟩,⟨Z1032,Z3997,Z1032,Z1032⟩,Z1784,Z2401⟩,⟨⟨Z532,Z3570,Z532,Z532⟩,⟨Z1216,Z4088,Z1216,Z1216⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2548 54)⟩,⟨⟨Z686,Z3783,Z686,Z686⟩,Z1465,Z2135,Z2745⟩⟩,⟨⟨⟨Z164,Z3200,Z164,Z164⟩,⟨(R u27 Z909 27),Z3938,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1661,Z2313⟩,⟨⟨(R u65 Z409 65),Z3412,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z4015,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,Z2422⟩,⟨⟨Z574,Z3617,Z574,Z574⟩,⟨Z1269,Z4117,Z1269,Z1269⟩,(R u7 Z1973 7),Z2624⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R Z2169 u122 122),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3246,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z3959,Z958,Z958⟩,Z1705,Z2348⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4036,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1846,Z2469⟩,⟨⟨Z612,Z3665,Z612,Z612⟩,⟨(R Z1319 u122 122),Z4135,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u56 Z2017 56),(R u56 Z2653 56)⟩,⟨⟨(R Z791 u96 96),Z3874,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1526,(R Z2217 u123 123),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u56 Z2884 56) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z840,Z3904,Z840,Z840⟩,Z1550,Z2264⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3981,Z1001,Z1001⟩,Z1763,Z2377⟩,⟨⟨(R u27 Z493 27),Z3515,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1158,Z4060,Z1158,Z1158⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3739,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1449,Z4160,Z1449,Z1449⟩,(R u121 Z2096 121),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3096,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R Z3924 u48 48),Z882,Z882⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2297 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3375,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,(R Z4001 u114 114),Z1039,Z1039⟩,Z1795,Z2409⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3577,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 Z1226 57),Z4104,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),(R u54 Z2560 54)⟩,⟨⟨(R u7 Z695 7),Z3789,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),(R Z2142 u58 58),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨Z190,(R (R Z3208 u118 118) u125 125),Z190,Z190⟩,⟨Z921,Z3943,Z921,Z921⟩,(R u65 Z1676 65),(R Z2323 u125 125)⟩,⟨⟨Z421,Z3422,Z421,Z421⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4021,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1831,Z2429⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,⟨(R (R Z1292 u28 28) u58 58),Z4122,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1988 71),Z2636⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1493 32),Z2185,Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3259 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u28 28),(R Z3963 u48 48),(R Z976 u28 28),(R Z976 u28 28)⟩,Z1721,Z2357⟩,⟨⟨Z457,Z3470,Z457,Z457⟩,⟨(R u7 Z1122 7),(R Z4040 u48 48),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1850,Z2477⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,⟨(R u27 Z1339 27),(R (R Z4140 u48 48) u114 114),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2048,Z2657⟩,⟨⟨(R u1 Z800 1),Z3880,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),(R Z2221 u123 123),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z850,Z3908,Z850,Z850⟩,Z1576,Z2268⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3328,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1006,Z3987,Z1006,Z1006⟩,Z1772,Z2381⟩,⟨⟨Z507,Z3522,Z507,Z507⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4079,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R Z1902 u69 69),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z668 70),Z3756,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1453 u61 61),Z4167,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2104 121),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z896 u114 114),Z3928,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1640,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z386 1),Z3382,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z4005,Z1048,Z1048⟩,Z1799,Z2413⟩,⟨⟨Z559,Z3591,Z559,Z559⟩,⟨(R u57 Z1234 57),Z4108,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1946 70),Z2610⟩,⟨⟨(R u7 Z703 7),Z3816,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),Z2156,(R u56 (R u54 Z2756 54) 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3231,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3947,Z937,Z937⟩,(R u65 Z1685 65),(R Z2328 u125 125)⟩,⟨⟨Z431,Z3433,Z431,Z431⟩,⟨(R u70 Z1086 70),(R Z4025 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,Z2433⟩,⟨⟨Z586,Z3652,Z586,Z586⟩,⟨Z1296,Z4126,Z1296,Z1296⟩,(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨(R u32 Z745 32),Z3860,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1500,(R (R Z2194 u44 44) u59 59),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3291,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z3967,Z985,Z985⟩,(R Z1742 u114 114),Z2361⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨(R u7 Z1130 7),Z4045,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2483⟩,⟨⟨(R Z628 u69 69),Z3712,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z4145 u48 48),(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R Z2063 u120 120),Z2661⟩,⟨⟨(R u1 Z808 1),Z3884,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1536 32),Z2252,Z2850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460609 ok2460609)
