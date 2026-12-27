import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140754602934462) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 11274616839) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 1558295504352788506)) (node (node (lf 647199) (lf 3457315) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 109962437656616) (lf 128104447385737) (lf 128104447385737)) (lf 125907840311491) (lf 15772475619)) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226795) (lf 58829979607107) (lf 136904835915977)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 5704933443) (lf 140203773485263))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 15704342535) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 139103053766869)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (node (lf 10994736874783114616866) (lf 136351522422836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027736546106338197510) (lf 128108474179749)) (node (node (lf 1261021641035644936) (lf 3424597) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959857203) (lf 1053962173398212802) (lf 7449960523)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (lf 11584825526706189451290) (lf 186922681647172) (lf 140753461969072))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 13422362641) (lf 6912598055) (lf 6912598055)) (lf 1597507) (lf 8523603999)) (node (node (lf 12013707411) (lf 3522871) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 128656283091016) (lf 3020251173) (lf 3020251173)) (lf 44535120437257) (lf 13208364209916567142438)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (lf 29140480991253) (lf 5436465223) (lf 8389484645)) (node (node (lf 270367) (lf 1187973) (lf 270367) (lf 270367)) (lf 855786745484361882) (lf 990910679573102740) (lf 25233924200))) (node (node (node (lf 9887797121271134814212) (lf 3408153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 17046683665) (lf 57727649128485) (lf 57727649128485)) (lf 15235375299) (lf 193520355377184)) (node (node (lf 83417800140907063963435012) (lf 3391811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 57731273498697)) (node (node (lf 837756402579759250) (lf 3457387) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996881045) (lf 16040714443) (lf 69826438291535)) (node (node (lf 6644129827) (lf 15301910628) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 16711885013) (lf 16980345020)))) (node (node (node (node (lf 548899) (lf 17249067261) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 12482723847) (lf 55528894341157) (lf 55528894341157)) (lf 516127) (lf 121510733439179)) (node (node (lf 1433745) (lf 3227941) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 126455112319016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377215173) (lf 15772442787)) (node (node (lf 10256524826167014998022) (lf 3178833) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16040583343) (lf 120410416455883) (lf 15638241481)) (node (node (lf 14832345237) (lf 3375481) (lf 14832345237) (lf 14832345237)) (lf 136351858458776) (lf 12470404363979179180050) (lf 9372022478413690945710))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 16912449543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139650795946142) (lf 139103053717709)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 116560715481146) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 1044961022799544484)) (node (node (lf 119307280507029) (lf 3359067) (lf 119307280507029) (lf 119307280507029)) (lf 417827) (lf 5436448837) (lf 61030076801099)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 186922681532436) (lf 811059))) (node (node (node (lf 79790579942186610048679940) (lf 3293455) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 14630469649) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 14967070927)) (node (node (lf 12013756563) (lf 3473723) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 119860995244116) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077023240) (lf 128108608643239)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 6375989323) (lf 8389484589)) (node (node (lf 270361) (lf 11275378728) (lf 270361) (lf 270361)) (lf 4094124061) (lf 14967054487) (lf 136904835801273))) (node (node (node (lf 1286277) (lf 3522841) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331929608) (lf 102264782405656) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 55530236715075) (lf 7181475939)) (node (node (lf 99516071190675) (lf 3162439) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 57731273269289)) (node (node (lf 1286173) (lf 3244397) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 16040943847)) (node (node (lf 12013838499) (lf 15704563818) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 16711884953) (lf 210015244632158)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 14227767303) (lf 95119098552483) (lf 95119098552483)) (lf 4228341807) (lf 122610245066907)) (node (node (lf 1695879) (lf 3424553) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670170696942895236) (lf 6778806341)) (node (node (lf 10671546515) (lf 3293521) (lf 10671546515) (lf 10671546515)) (lf 3288703017) (lf 129207314784459) (lf 128108474212521)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 14295916691) (lf 17248936145))) (node (node (node (lf 1613957) (lf 3227913) (lf 1613957) (lf 1613957)) (node (lf 2751782947) (lf 10200743953) (lf 2751782947) (lf 2751782947)) (lf 4228259873) (lf 1135028616763703452)) (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 128655343566906) (lf 129205167055019) (lf 129205167055019)) (lf 15503777987) (lf 61029942616163)) (node (node (lf 6789122479188201341064) (lf 3211615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550840499) (lf 13758980293) (lf 131407411962027)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 121510599237829) (lf 1859763))) (node (node (node (lf 6198790635083801870468) (lf 3227925) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 15435874321) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (node (lf 499757) (lf 136353669906516) (lf 499757) (lf 499757)) (lf 128106595147973) (lf 1071984270166999238)) (node (node (lf 120407194837147) (lf 3408231) (lf 120407194837147) (lf 120407194837147)) (lf 101716973740197) (lf 7449862223) (lf 1639378441197944876)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 14161600663) (lf 136904768684216))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 125354526933016) (lf 101716705222823) (lf 101716705222823)) (lf 55530505183301) (lf 6913024067)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 138553901154406) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 66527500509225)) (node (node (lf 2214830101) (lf 3244399) (lf 2214830101) (lf 2214830101)) (lf 1396149972701069334) (lf 5436448841) (lf 17114718439)) (node (node (lf 15235080355) (lf 16912523388) (lf 15235080355) (lf 15235080355)) (lf 139100905971869) (lf 136903761928345) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 3195179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827026554915) (lf 119858847760436) (lf 58827026554915) (lf 58827026554915)) (lf 56629748359235) (lf 13134550210374361710628)) (node (node (lf 13745439023113) (lf 3227987) (lf 13745439023113) (lf 13745439023113)) (lf 11879686313) (lf 129207314768067) (lf 136904835670185)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 94902964506261946789871642) (lf 14698569923) (lf 15638077617))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 12080021521) (lf 6912548903) (lf 6912548903)) (lf 175926021685280) (lf 6376087631)) (node (node (lf 5570224147) (lf 3408183) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064430763) (lf 116561655005256) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453701) (lf 61029808136231)) (node (node (lf 7969822190145161576584) (lf 3375457) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824083) (lf 14832738501) (lf 130857656139946)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 990910679573217476) (lf 25233924200))) (node (node (node (lf 368657) (lf 3211543) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 16643981329) (lf 22542605918217) (lf 22542605918217)) (lf 15235326147) (lf 6376005665)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 126458467762266) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (lf 99517816152213) (lf 14966989007) (lf 61030076833871)) (node (node (lf 6644080675) (lf 14228168788) (lf 6644080675) (lf 6644080675)) (lf 4094074909) (lf 118761350283414) (lf 141304224522429))) (node (node (node (lf 385041) (lf 3522845) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 138548666662936) (lf 97318121808009) (lf 97318121808009)) (lf 97926681079912863791333380) (lf 15504023779)) (node (node (lf 117110136348821) (lf 3457353) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 139653681234026) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 128108608659625)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 170428463366166) (lf 14027432137) (lf 17114718383)) (node (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 50033349713947) (lf 141304358756543))))) (node (node (node (node (node (lf 548871) (lf 1153061708313116862) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 11275395112) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 122610379350227)) (node (node (lf 647215) (lf 3522851) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 116559507521576) (lf 101716705222793) (lf 101716705222793)) (lf 125908377182403) (lf 15504007363)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 12175256455500821782594) (lf 136904835915945)) (node (node (lf 12684894365) (lf 3506547) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 5704933395) (lf 140203773485231))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 15704580202) (lf 125906229502117) (lf 125906229502117)) (lf 105015844126878) (lf 121510733455517)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 138550545711156) (lf 102816082665643) (lf 102816082665643)) (lf 13490512067) (lf 127558718603460)) (node (node (lf 1261025489527685128) (lf 3473749) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3557187619) (lf 1679437) (lf 7449960491)) (node (node (lf 6375858207) (lf 3473789) (lf 6375858207) (lf 6375858207)) (lf 11584834533905444192282) (lf 186922681647124) (lf 1153052362061512880))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 13422960712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 14161191059) (lf 3359035) (lf 14161191059) (lf 14161191059)) (node (lf 4094009387) (lf 136352864600136) (lf 4094009387) (lf 4094009387)) (lf 12101532530700077023300) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 3539297) (lf 50031738740763) (lf 50031738740763)) (lf 33538661720085) (lf 6376005711) (lf 7181475917)) (node (node (lf 2214830105) (lf 10200743941) (lf 2214830105) (lf 2214830105)) (lf 1548349) (lf 14967054547) (lf 141303956185305))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 17046839422) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8338874188302428700867) (lf 23622975520)) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (lf 114912455598217) (lf 57731273498665)) (node (node (lf 981871590655615122) (lf 3539307) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571364) (lf 14966972615) (lf 69826438291503)) (node (node (lf 87650737709102135901454371) (lf 15435874309) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714816837451367415836) (lf 14564368537) (lf 140754468700348)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249067257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 12483354682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1040447) (lf 121510733439131)) (node (node (lf 1695889) (lf 3162407) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 128654135607336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377247941) (lf 8634112179769926238370)) (node (node (lf 87421443301523) (lf 3211601) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715651750) (lf 129206509478091) (lf 15638241449)) (node (node (lf 14832607389) (lf 3408249) (lf 14832607389) (lf 14832607389)) (lf 136351858360472) (lf 1745107) (lf 17248936169))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 16912539772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 139103053717661)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 119859250413626) (lf 129205167038635) (lf 129205167038635)) (lf 15503794375) (lf 125909249589412)) (node (node (lf 101715094462601) (lf 3391835) (lf 101715094462601) (lf 101715094462601)) (lf 417811) (lf 663629) (lf 61030076801067)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 121510599237843) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3326223) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 14630920282) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 17114587355)) (node (node (lf 14161240211) (lf 3506491) (lf 14161240211) (lf 14161240211)) (node (lf 401453) (lf 125358553464916) (lf 401453) (lf 401453)) (lf 12101532530700077006856) (lf 131407277777095)) (node (node (lf 10404369013426501148690) (lf 3457381) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363464594523139899412) (lf 7449731147) (lf 8389435469)) (node (node (lf 88521290514576) (lf 12080021509) (lf 88521290514576) (lf 88521290514576)) (lf 8389107771) (lf 14564253847) (lf 140754200363224))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331913224) (lf 109961363914776) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 46734412128323) (lf 6778806339)) (node (node (lf 117108257235091) (lf 3211591) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 139653278580836) (lf 3154468903) (lf 3154468903)) (lf 128107668971721) (lf 66527500738633)) (node (node (lf 2214830107) (lf 3309933) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 1712209) (lf 17114718443)) (node (node (lf 15235063971) (lf 16643981317) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 136903762026697) (lf 210015244632126)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 14228185172) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 122610245001371)) (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670172895966150788) (lf 7047258181)) (node (node (lf 711652314142883974) (lf 3342673) (lf 711652314142883974) (lf 711652314142883974)) (lf 11215841098488869093392) (lf 120410416439491) (lf 16712016073)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 1794259) (lf 17248936113))) (node (node (node (lf 1105927) (lf 3260681) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 10201735192) (lf 56627600613411) (lf 56627600613411)) (lf 4094042145) (lf 1135028616763637916)) (node (node (lf 3422724115) (lf 3506485) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 136351925076026) (lf 129205167022243) (lf 129205167022243)) (lf 15503843527) (lf 61029942616103)) (node (node (lf 7969714099905612644488) (lf 3277151) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170915) (lf 14832738507) (lf 131407411765419)) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 121510599237781) (lf 1728691))) (node (node (node (lf 7379382255801213173892) (lf 3277077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583015338118) (lf 15436226662) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13356277955) (lf 17114587343)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 110514274869385) (lf 1071984270166999206)) (node (node (lf 102814874558611) (lf 3424615) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740181) (lf 100949364644900102929465414) (lf 1639378440795291692)) (node (node (lf 2617548835) (lf 13422362629) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 14966907031) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3391773) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 126454038577176) (lf 101716168335497) (lf 101716168335497)) (lf 55531042054213) (lf 6913024035)) (node (node (lf 99516339658901) (lf 3375433) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 139653412798566) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 15638257893)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (lf 170428463464486) (lf 12396576851988690042896) (lf 16040911055)) (node (node (lf 12013887651) (lf 17046683653) (lf 12013887651) (lf 12013887651)) (lf 851282596235411612) (lf 1117012018828214424) (lf 1720444884026638398)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 8523341871) (lf 990912328639266970)) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 125356405981236) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 128108474425541)) (node (node (lf 18143619768329) (lf 3277139) (lf 18143619768329) (lf 18143619768329)) (lf 797232803100295312) (lf 981897982156300482) (lf 9150634525732254580904)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 14698569875) (lf 140753462165712))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 3154436131) (lf 12080783412) (lf 3154436131) (lf 3154436131)) (lf 1441185969645944864) (lf 8523604059)) (node (node (lf 3422773267) (lf 3424567) (lf 3422773267) (lf 3422773267)) (node (lf 1053944578930204834) (lf 119860189937736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 40136939708425) (lf 13208364209916567371846)) (node (node (lf 7969822190145161560200) (lf 3408225) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 837768498751226002) (lf 990906280989769924) (lf 130857655943338)) (node (node (lf 1318945) (lf 1106053) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 990910679573217428) (lf 25233924200))) (node (node (node (lf 630801) (lf 3227927) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 16644186232) (lf 26940786663433) (lf 26940786663433)) (lf 13624729795) (lf 23623090256)) (node (node (lf 46731190542357) (lf 3506497) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 128657491050586) (lf 12685025453) (lf 12685025453)) (lf 119310502125705) (lf 1071983720075411622)) (node (node (lf 120407194820755) (lf 3359083) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 16040730831) (lf 61030076833839)) (node (node (lf 2886000675) (lf 14630469637) (lf 2886000675) (lf 2886000675)) (lf 8389107765) (lf 122060287819926) (lf 17181941980))) (node (node (node (lf 647185) (lf 3359011) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (lf 117111478853827) (lf 15772459235)) (node (node (lf 6641530511650192507012) (lf 3490121) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 50033081294923) (lf 16712016103)) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (lf 1396149972701069334) (lf 941365585509941392) (lf 140203773485287)) (node (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022027194524) (lf 1558297154224275530) (lf 140203773386943))))) (node (node (node (node (node (lf 286739) (lf 140203706269886) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 12080021511) (lf 55528357437477) (lf 55528357437477)) (lf 8523341883) (lf 122610379350219)) (node (node (lf 9961593105864873607174) (lf 3178789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 119858042454056) (lf 128105521225897) (lf 128105521225897)) (lf 117111747322053) (lf 15504007331)) (node (node (lf 1677910035) (lf 3342667) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 12175328513094859710530) (lf 128108608430249)) (node (node (lf 14832378013) (lf 3539315) (lf 14832378013) (lf 14832378013)) (lf 101716906541208) (lf 6107586627) (lf 140203773452495))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 16643981319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139650796044462) (lf 139103053766861)) (node (node (lf 1187977) (lf 3244337) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 139650057355316) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520195) (lf 127558718603428)) (node (node (lf 1261025489527668744) (lf 3490133) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3557187603) (lf 5167996997) (lf 7181459531)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 1531270608053633044) (lf 140753059315888))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 14227767313) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (node (lf 368683) (lf 138551887888456) (lf 368683) (lf 368683)) (lf 12101424440460528091144) (lf 131407277777123)) (node (node (lf 50031738707987) (lf 3375461) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136125476) (lf 7449747535) (lf 7181475885)) (node (node (lf 2214830105) (lf 10201636888) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 14564352199) (lf 141303956185273))) (node (node (node (lf 1417361) (lf 3473689) (lf 1417361) (lf 1417361)) (node (lf 10920940892388331929636) (lf 92369177608216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1613893) (lf 1859683)) (node (node (lf 83418980840616371454885892) (lf 3227973) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 128658162139236) (lf 3288719399) (lf 3288719399)) (lf 128107668906181) (lf 66527500755017)) (node (node (lf 981886983952629915) (lf 3178861) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163571348) (lf 16040714439) (lf 13503516619794991923246)) (node (node (lf 11208532131) (lf 15436128358) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 16711885001) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 13422362631) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341871) (lf 121510733373595)) (node (node (lf 1302663) (lf 3375401) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7822338331541218279556) (lf 1876069)) (node (node (lf 10268893331) (lf 3244369) (lf 10268893331) (lf 10268893331)) (lf 1450033) (lf 120410282221763) (lf 136904835899593)) (node (node (lf 8117414157133615939732) (lf 3424633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 14698586323) (lf 16040927441))) (node (node (node (lf 1220741) (lf 3178761) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 17046683655) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228358193) (lf 1135028616763703500)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (lf 13893165251) (lf 127558718357668)) (node (node (lf 119307280507017) (lf 3440987) (lf 119307280507017) (lf 119307280507017)) (lf 3959840803) (lf 630853) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 121510330785989) (lf 203416228479026))) (node (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783718705347707014) (lf 15301640209) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644359235) (lf 14967070879)) (node (node (lf 7748434236364146507923) (lf 3522875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 126458065109076) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 131407277777063)) (node (node (lf 87421711769747) (lf 3539301) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674136010772) (lf 6375989319) (lf 8389435437)) (node (node (lf 88521290481808) (lf 12080685108) (lf 88521290481808) (lf 88521290481808)) (lf 33539064504365) (lf 14967005383) (lf 140754200363192))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 116558433779736) (lf 97318121824421) (lf 97318121824421)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 99516339626131) (lf 3227975) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 128658296356966) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769540) (lf 66527500738601)) (node (node (lf 1946378261) (lf 3342701) (lf 1946378261) (lf 1946378261)) (lf 4228276263) (lf 5436465229) (lf 16040943823)) (node (node (lf 11476983971) (lf 16644087928) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 119311307448473) (lf 210015244501054)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 14630469639) (lf 125905424130211) (lf 125905424130211)) (lf 8523341883) (lf 999920078253867210)) (node (node (lf 1695903) (lf 3522857) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (lf 8412670172896167501956) (lf 7047258149)) (node (node (lf 1253401) (lf 3162451) (lf 1253401) (lf 1253401)) (lf 11879702701) (lf 129206509461699) (lf 16712016041)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 1728707) (lf 17248886993))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 3154452519) (lf 11274616849) (lf 3154452519) (lf 3154452519)) (lf 1441185969645944864) (lf 1135028616360984732)) (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486430125394151096454) (lf 61029808365607)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170899) (lf 14027432133) (lf 129207851638955)) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 119311307415701) (lf 15168323762))) (node (node (node (lf 7379454313395251101828) (lf 3326229) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 15704342545) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 17114587295)) (node (node (lf 46731190509587) (lf 3375425) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (lf 119311039013063) (lf 8781695141208057757862)) (node (node (lf 120407060603027) (lf 3457383) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995749) (lf 14027448523) (lf 1957999)) (node (node (lf 2885984291) (lf 13422862408) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 122060287918278) (lf 2072701))) (node (node (node (lf 918828892453732484) (lf 3440925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 128653061865496) (lf 128105521160359) (lf 128105521160359)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 117108525703317) (lf 3408201) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 136355146301546) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 136904835916005)) (node (node (lf 4093878293) (lf 3309935) (lf 4093878293) (lf 4093878293)) (lf 170428463464470) (lf 14027448525) (lf 16040911023)) (node (node (lf 15235113123) (lf 17046741118) (lf 15235113123) (lf 15235113123)) (lf 1135011022429913260) (lf 1794139) (lf 141304358887647)))) (node (node (node (node (lf 1597603) (lf 3326211) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 999919527894007962)) (node (node (lf 139273) (lf 3260715) (lf 139273) (lf 139273)) (node (lf 58827831861283) (lf 126455917625396) (lf 58827831861283) (lf 58827831861283)) (lf 56630151012419) (lf 128108474425509)) (node (node (lf 18143619751945) (lf 3375445) (lf 18143619751945) (lf 18143619751945)) (lf 1466419) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 1744981) (lf 140753462165680))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 12482723857) (lf 56628003266595) (lf 56628003266595)) (lf 175926021586976) (lf 6376087583)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 125357748158536) (lf 1417261) (lf 1417261)) (lf 44535120453641) (lf 13208364209916567371814)) (node (node (lf 1269787) (lf 3440993) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 1695823) (lf 129207784521898)) (node (node (lf 2214846489) (lf 1187845) (lf 2214846489) (lf 2214846489)) (lf 855787295844155546) (lf 972894631594852500) (lf 3080313))) (node (node (node (lf 368669) (lf 3277079) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 16912449553) (lf 57727649128487) (lf 57727649128487)) (lf 15235342531) (lf 23623090208)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 136354072559706) (lf 12684992677) (lf 12684992677)) (lf 128106595147913) (lf 1908841)) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 13893198023) (lf 69826438324303)) (node (node (lf 3422871587) (lf 14630821978) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 122059885166742) (lf 17181941948))) (node (node (node (lf 385031) (lf 3391779) (lf 385031) (lf 385031)) (node (lf 101716168319113) (lf 98967321215016) (lf 101716168319113) (lf 101716168319113)) (lf 125907571876035) (lf 15369789635)) (node (node (lf 7822122132367603810436) (lf 3539273) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 15638257865)) (node (node (lf 12684861595) (lf 3391859) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 1728595) (lf 131407411994831)) (node (node (lf 55528088969251) (lf 10200743943) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 1558297154224275482) (lf 140754603065566))))) (node (node (node (node (node (lf 548883) (lf 141304359002361) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 12080701492) (lf 55528894308389) (lf 55528894308389)) (lf 516143) (lf 122610379350171)) (node (node (lf 1302673) (lf 3195173) (lf 1302673) (lf 1302673)) (node (lf 128105521160329) (lf 125355600674856) (lf 128105521160329) (lf 128105521160329)) (lf 125907840344261) (lf 15772442819)) (node (node (lf 2080579607) (lf 3490127) (lf 2080579607) (lf 2080579607)) (lf 16040452263) (lf 12175328519692063703115) (lf 16712016101)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 136351858458792) (lf 6107586579) (lf 140203773452463))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 16644104312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139650796044446) (lf 139103053766813)) (node (node (lf 1319057) (lf 3260721) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (lf 13893181639) (lf 1044961022799544484)) (node (node (lf 101715094462613) (lf 3539285) (lf 101715094462613) (lf 101715094462613)) (lf 483379) (lf 630859) (lf 7181262891)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 1531270608053633044) (lf 811091))) (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 14228267092) (lf 127004935774371) (lf 127004935774371)) (lf 5570601027) (lf 12913288357382577569822)) (node (node (lf 12013723795) (lf 3440955) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 139651399532616) (lf 3288703013) (lf 3288703013)) (lf 12101532526851584983048) (lf 128108608643271)) (node (node (lf 10404224882845128286226) (lf 3391845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136125460) (lf 5302214727) (lf 8389484621)) (node (node (lf 270365) (lf 11274616837) (lf 270365) (lf 270365)) (lf 4094124077) (lf 14967054535) (lf 141303956054201))) (node (node (node (lf 1679505) (lf 3490073) (lf 1679505) (lf 1679505)) (node (lf 10920940888539839889416) (lf 98966247473176) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 46734143692867) (lf 6913040483)) (node (node (lf 86321931657363) (lf 3342661) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (lf 119310502109321) (lf 66527500754985)) (node (node (lf 981886983818403986) (lf 3195245) (lf 981886983818403986) (lf 981886983818403986)) (lf 828761849185206420) (lf 16040845519) (lf 13503584176538449985582)) (node (node (lf 11476967587) (lf 15704342533) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 14564270233) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 141304291885304) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 13422878792) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 8523341855) (lf 122610245066955)) (node (node (lf 1433735) (lf 3408169) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412634141899923931268) (lf 7047258211)) (node (node (lf 10671562903) (lf 3260753) (lf 10671562903) (lf 10671562903)) (lf 3288719401) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 14295916739) (lf 16040927409))) (node (node (node (lf 1351813) (lf 3211529) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 17046757502) (lf 1368103) (lf 1368103)) (lf 4228358177) (lf 995415378645057692)) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 126456320278586) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 1892455)) (node (node (lf 119309428007063) (lf 3490139) (lf 119309428007063) (lf 119309428007063)) (lf 3959840787) (lf 14027432139) (lf 131407411962059)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 121510330785941) (lf 1859795))) (node (node (node (lf 110512261243017) (lf 3195157) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035920284480454790) (lf 15302008932) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 368677) (lf 128657088397396) (lf 368677) (lf 368677)) (lf 119310502125765) (lf 131407143526599)) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447603) (lf 7449731143) (lf 1639368545190641708)) (node (node (lf 88521156264080) (lf 12482723845) (lf 88521156264080) (lf 88521156264080)) (lf 33539064504349) (lf 14967005335) (lf 140754200232120))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 119856968712216) (lf 128104447402149) (lf 128104447402149)) (lf 46734412161093) (lf 7181492323)) (node (node (lf 117108525670547) (lf 3260743) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 4093878299) (lf 3162479) (lf 4093878299) (lf 4093878299)) (lf 3422871575) (lf 5436465225) (lf 16040943791)) (node (node (lf 12013854883) (lf 16912449541) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 136903762026649) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 14630838362) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 999920078253867162)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 116560312827956) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 6778560549)) (node (node (lf 18143619768341) (lf 3195219) (lf 18143619768341) (lf 18143619768341)) (lf 11879702697) (lf 129207314800843) (lf 15638012073)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 34638576050203) (lf 1728659) (lf 17248886961))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 11275477032) (lf 56628003282983) (lf 56628003282983)) (lf 175926021685296) (lf 1826911)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 139650460008506) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 56631493189671)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824099) (lf 14832771277) (lf 130857656139978)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 121510330671253) (lf 2039929))) (node (node (node (lf 237585) (lf 3162391) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 15704662122) (lf 26940786663461) (lf 26940786663461)) (lf 14161584323) (lf 1144036915530023070)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 125358956118106) (lf 12684992683) (lf 12684992683)) (lf 114912455614601) (lf 1044962122311188646)) (node (node (lf 120409073885339) (lf 3506535) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 14027448519) (lf 69826438324327)) (node (node (lf 3422855203) (lf 14227767301) (lf 3422855203) (lf 3422855203)) (lf 4094074925) (lf 122060287918230) (lf 25502392380))) (node (node (node (lf 253969) (lf 3490077) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 136349643374616) (lf 101716705222821) (lf 101716705222821)) (lf 97926090784102505085681668) (lf 7181459491)) (node (node (lf 117110136316053) (lf 3424585) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 138554169589866) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 128108608659657)) (node (node (lf 10478020867438799962132) (lf 3342703) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 170427658059798) (lf 14027448521) (lf 17114718415)) (node (node (lf 8338730055520019054755) (lf 1187847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913244) (lf 52232909905947) (lf 141304358887615)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 121510733455565)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (node (lf 10994520702001000833058) (lf 128654940913716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027628456416746422278) (lf 125909316706469)) (node (node (lf 1261025489527685140) (lf 3391829) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 434227) (lf 1053962173398221003) (lf 7449960547)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 46734814781461) (lf 130857454665904))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 12483436602) (lf 6912532515) (lf 6912532515)) (lf 175925887369248) (lf 8523604047)) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 126457259802696) (lf 3288703019) (lf 3288703019)) (lf 57729796874309) (lf 13208337187768711561254)) (node (node (lf 32437673631771) (lf 3490145) (lf 32437673631771) (lf 32437673631771)) (lf 33538661834773) (lf 5436465227) (lf 1071985919098699946)) (node (node (lf 2214846489) (lf 1089553) (lf 2214846489) (lf 2214846489)) (lf 846779546229620890) (lf 990909030104334484) (lf 25233924200))) (node (node (node (lf 630813) (lf 3375385) (lf 630813) (lf 630813)) (node (lf 26940786647049) (lf 16912621692) (lf 26940786647049) (lf 26940786647049)) (lf 14161633475) (lf 193520355377184)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 846773498580123812) (lf 138553095848026) (lf 846773498580123812) (lf 846773498580123812)) (lf 119311039013061) (lf 66527500755045)) (node (node (lf 120409073868947) (lf 3441003) (lf 120409073868947) (lf 120409073868947)) (lf 101716973625493) (lf 14966972619) (lf 69826438324271)) (node (node (lf 6644097059) (lf 15301640197) (lf 6644097059) (lf 6644097059)) (lf 8389107741) (lf 14564368585) (lf 140754468700348))) (node (node (node (lf 385055) (lf 3424547) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (lf 117111747289283) (lf 15369789603)) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 15638257833)) (node (node (lf 14832345243) (lf 3424627) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 6107603027) (lf 131407411994799)) (node (node (lf 29140078338083) (lf 10201653272) (lf 29140078338083) (lf 29140078338083)) (lf 516155) (lf 1558297154224209946) (lf 140754603065534))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd244568821111e1f2c01380230dba3192678c1ab039533be4cf888e99db27ac42589c30bd231c44e58103004e009418f8349115622bc459882b1046209c4d489a1124a00a40128ced1722175c4eb857d0b4d33b631b8ce913e6201c4f78ceb87b61f5a674c40b0fd93196632826698e3212c4e183810bd231c43e84ce78dba1bec3838cc399ce278a638c715138e1b74013802318e21bec383826713c6330c4ef4ce797a2277a609c221182533961f787dc99c71c8c1cf4ce18cf61ed266fc6210fc1302e0138025063e302a66ec2210e16336e33d86a497831b9c3788bc09923150c6484cd98d5616dc1b44bc19782278a667c029004a16a2425cccf13d6009401187bd1326209c4338cc6903f021440f884a99af0f441ce4cd58f621ce2669c15f0c39326e64d85a899a3114c25a4ccf820600a401280230392049443088631042208c48f893d199e2e442d489d6999f18dc32e4ccd8ec21fa2665c31f06913326410891f0b51331e0e48124998b0fa43f04cc399562f42660c15f078132fe36e87a4912b20a444a4891931e224258ccb190fad32f664b834c997726a441589450d3132e65fe8b96996f01d424586aa97a300a40138bd0996b1ee436e86df1832277a58ccb19115d32ce58c89209963199c35d4caf8cce1afa656c74113bd32ae644888e9953194c653c7850ff9329625586d099471974650c7e9193f2f8c49c4c118ffe30444004c9d860a026264dc9210cc63266411893c96932d244d44c97991a235a647c867104e323a64ac63f19271984648c5450fd1323e4c987bc991b267c4564c8b8dca1efa644c99f128d321e595888c990b264c641c94110cd320663987ba98ff1c4c3e54c7d8eae1b0a63dc4850b7131e645b89ab11a931de411898c90d7265c4354c75878610e2639c98d131e2362638c6fb0e2a278c11c89c698df1c645f84c6d836e10a2635c7ed0aa21faa634c3310775319e0428149108621b64cc886c98cb08e437d89e298c70214421881710da18ec0a44c5f98be22aa630c7bd17ca1fb262fc82b18bb26a43f64c5b87d20eea62cc3610d55315e11087110d4931561e587d698a722c41338c51904a224a627c6490a2e1872626c47f0b71312e41589a90fd131263b887fe988f31043de4c458c521f6a621c7bf18831f5c61fc98b187b267c4ce4c3b904226743eb4c3997c622aa61bc5e10fa12ede0148025176d30d637d87ca986718dc3f64c318bc230be2c585d8985b17943e54c2b965622aa614c71517e1309e4108950984b18ec3f64c238c6e175a5d8cbb104cd2f3e5e78892984319342ee4c1f87d21f7260ec37317932f2445b4c1b8cf2306611086a4982f146430e4c1590861d8c04248b5905222d2609c70b0d49304632a87790131303e603891e981b20ac4d487ea98170d24604c8ad180f2084602c98b0f79300e3df898b133e22b41a44c01904e24925ffc4970bb12ff62d28bfb929625e44914bf986922fde4928bf5928222ca47ac8f517e7267c48f4bf186fe1f425f7c3db171d2fb65ab88b097d712243564be98f822f9e3f58be593122f8e4d589a897c31f045efc6bb17bb2e6c4c44bdb8d322f665b687be97af1ec41b14bd58c9617725e9c49b0d752f463338698979f25e44c84bcd8fd62f2e4d48bc990562f1e4c487bc918720ac4614bc586422f0e013802506912f064e98bbf89562ed25d8cbb111252ef624484f6975b1bd43e548fb904e23ea5d2c029004e00945d284ab13162ed441089d7123e251c2d287a70d322eb2476c98711d92e965d18ba4977719bc3d64bb98cf22c125dbc57f0b492ed62c585df0bb12ece47c8bb1904a26443df4baf905626243df4bad93be19e437b86d697571dc43d14ba98f7e2dae5b588ac974f15fc4eb4ba58f8227aa5d1c4ab0e02179436b87af0bb12e86438889d92e622725cfc32107a20d125cec31f04720d2435f88ab173726ac4a74b998a7201d25cbc4730d312e562bf87ac972714cc3ed4b918b1617842eb4b8f863e26a44d7882b104622ac46a88bb068e10e408b8374970f15945c34b8d85661cfa5c5c2470e061b5a5c4c7690e7d256e4d5895a970f0c2404c4b8590161ff25c1c685003d2e06334872c96ff0ab41e04b7d935622325bdc7b3075a185a5bcc2a307792dde210841f01312dd623285a096e719fc3da4b718eee2dbe40487fc96db251c5b5c99f13152da61b986bd16cf22f45b2c97912a92d8e06785a296c3108432a880496bf033c1a44b5d83160eea5adc3bb036e185a5acc15f0c2d2d5e412894a96ab11cc2d04b5384720dca5a8c6810f692d3e40a800a969b208448f85a29697035c2d14b49905624725a3c6ab0d461c3c1124b31801608245984b458c4a01d25a1c3370672007a5a0c843167f018440b8836967b09241854b3b9022002a59cc6870a321cf259bc6870d12007a59ac0df1667002c598c0611022265c41a4b2f86e62cb64c48b2b935622da594c841132e2422593c5170c9e1852592c4150fd52c8e25585d49643144c2314b1f847e090458ec00b010a20544cc88429637210c0424b199046268258bc97b1356262258ac45908aa1cda589c5950b2e007a588c2470dad2c3e1a28b0d83f21aaa585c4830d552c2607885bc960f1ecc2c7859101ee007c1098366960b12243514b0381ee16f2580c02d017e05ec0b0808700e9) (ReplayFast.packedGroup 6 0x26f404d85a90b4202d42c0857f0016204440a8813102e20d44988061038e05d4331865d087215bc20584090c8d209e6d18d630716209a6d6c4650b7d369e11c86be904f295c6bb8d63146e368c52d86ed040e28ec48f81f9104e28cc2f385e31486291c2398da71b57033c2d44da98b02160c5994da7814e0294098836b06ce040c1f4831d147e0ffc3df8da5965a0dd2413cd63146e368c52d86ed040e28ec0fc8a57104e36941e183e9147e07243e0898d10460ffc46c84389b4b0dac2d987e0904f04541038a3b03fa08140fc8a471b4a0f0c3a1882713f627040678d9906ce1104433c333066a007a413c6ed03921f044c689931046209c46c8867087e097c0924da580c627041b1836b066a03f26d1cd63146e07f4102891f14ae1a5c2f485e11466291c3a185a90b4216046cc4da18df620343e64d9f8246367645b89ab10bd366e3e387c91ab136664fb89bd0136034c06d8b329b2f1bec6a84d95901a1f6a6c9c3270f59363e31087da9ac707e405480a51ac6294c6c78a5b0e060a4c3e38d589b2317942f08a4308e6291a6c7cd6314a61bfc6a88a63015602a46c6c7bd131220ac4d48d8b88161fac6c4c7550f3d361e20583789b0b266440a4d83839210fa5a7c81708da2d3a6c0c1c716832d040424d79859a0b1c21f4d6f863e0dd26b1c1f91ade35e46b14d7b8e5a149c2814d7994ae35ec3e38a5b0f72262441589a91af235fe3ab8cfa9afb0704204843c9af719a405480a505120a4c11787c314b61ee44c4882b129e1af43ab8d7994c620246bbc74114bd35d61bf82929ac71abc0fc8a570cd202ac05480a5011602246b787410e8a1d0c34b87a10f4a297c3aa87890e2a1c5c52d87dd0fb6358c144822f0d7a2ebe5d7894e9ac70f0c52d8a43123e35bc12a897d115a19a43df89891056253c35e86bb03a612646b186210bc6292c5198d750f5a0c7c51d83e9064e28fa6bac9f7137a026c3d58587001620444098835110a01841058d7381b20d1a6b1ca43092e291c6b185a10afa17746b8c12f0be535be36f86e114b635b62f28a429ad707243304d69878a10e26b3c28d0eaa08bc35e4d6586420f141a24bab815602a44048baa9ac711cc3258a4b1ac315fc2d04d5f8ee21e826aec83500c132fe05580a9197d356e3c487a09ab302ac05487a49aaf1aec5294d498c6e18ec6a44d5587b6311a6a9cc3f0f79354605580a91a9f1dc43cf4d4d9a86295a6a5c0dd0b45352630a8a4a9677204c59d4d47932630042d14d4581ba0d1a6a1c741149d313e2c98c4e9a831fac3f685510c8234fe0428765109224d44ba4d3d852e0a742fe85fb0282051428084fd166523fe4cb88fe87ef1154298849287eb0fdc03783f49a77163430b4d398cce19a4577876915e934de3eb8d35933634ce41589a9164934c606381129a5f14d43514d2d8eea092c3694d2b9726146a689c4b31a2534a629c848c9a4b007425886d10dae1dd41264d158a72124a684c03f00861772680cac70dde2baa67fc6dd005e00c44ea86e90dde27944f08c658cf21aa2617c04702492d162f08ad4960f274c55f86ef1511274e37086e3150113562eb84d50bb923e63138b4491271ebc2de482598ca2c1c4e3889313a61bc442589c3020600a401280230f8226244c589911056208441289a9123e23e426384971782275c2d28bb70afa276c67f85dc9783178c6174ba58dfa1b4a449cc65160e271c081802700462f043df8d091322278c4128ba5112608bc1334bc19096270c2f38b07138e319408186dd17821bb437389d713be278c33c84ab0f7a1b444c587751042247c6804d0998ca2c1c4e38027004633c611c8bb0996b0ffc21c4b079096270c6848b06976718dc6744b079a4a32d46328103005200945838bb313ad2c1e68a884b1386040c4de89b7004203dc58381350b7633c42eb4d1598ca212c4e1837d1a29349e23e86a8996b32d4692c9cb18163192691c2151a4319fc3524cb59096270c1be804f020600a401285e7027204dc0dd80f713ae32d42ec85db0afa18dc2d28d1f923e208449d865c996b348442589c30206013c1be85e7026e03dc4eb8c6501d2347c25589e3123e251c6808bd10126277c3888cb49a43212c4e18103009e0df42f3813701ee26dc01086dd1a4213d427985d90a6a1ebc2ca8b130926084c3524d218dba212c4e18103009e0df42f3813701d204e463289b7004212ac2518cb513c6007c0d586df0426175c4ef87af0d49347e4108d1993161eea65ac9bd136e008425384a30132007c1098245051d2ece5d985d90afa1ebc2d2891f1042262c3dc8cb51a32278a5d9c9d3092e347c4f18bb31a3334644e94d1f8dca2eca68ec9af1a3731dc3dc4d198dba1bac60d89de976700a40118bb29a2f25e447c4bb39766131a68acc0b1395344e3b986d09a2319e43514d0f8dfe1e7a678c18519e134363b886d2995b32b44f34d098bc634244eb4d0b85d210f2684cc6500520094683c7bd1992262a682cbf31315340e49287bb104e264a680c9bd136e00a401285a5176e15f44ed85d90bae19342b1809899ff192c31b8ce913e533f616e807499f7102c3f54cf98cca08bc3694cf787021f3a67ac3810f9933b65f1899a98cb27ac6768c6499e70f0c3ee4c718ed62e12632c84b138617a43e7884b138617a463889cb004e00941c189c7063e)) (q (ReplayFast.packedGroup 6 0x187439a8df5077d39ee00d815f1b9939ce4058e731022019c0318a5b1012297c31a8e7b1cfb1dac4024e7b99b20ee41988d551475336652b808900ca0adc0fa81f303ce1ef44c58821133a33ac3a08a3b19b2293a73cc36506d208841c54e7782060dd273ac679149d39ce40587d914be0f0c6238a5a9cb7029c05283810bde396a738c7b10e6d39be2be87b49cdb2c641a24cef99de2672735c6f51cd319e43524e6787a21f5a732c0ab015236d43cf4e638e2e28da6f0cde114ad39863b8876b14a619bc52b4b7d8f5a099c5be897a9cbf1d543d04da78cce369a4d4cce907b6396241ac08713f6049c05e811290571f5c10389a7116a0d12408c811106a18dc04580870cae181c52f8a630112021c2148ce9135220ac4cd87d707860f6c1e58a3b18d228fa72ec0ab014a1b7437684f70912293a72dc0f70275396667687d69caf1ef452d4ded8156029436e86eb1bd9395668e87e89ca719743eb8e51987a24ea41ac8350116021c31086569c9f37dc5194b8d8d122e325ffc10317fd393618f83449c970ff43ff4e49892e3772722c0cf1c89391e1038e43863e37e66798344929f22dc4a783730d7a0ff43aa87fe902703c41b4481180c6019c3258633106a18dc05580a91012378c6dc87a50f421d543b88a5314ae19bc36e858b1026296c2f087070e261c543e78a4f102228da409c66f0dba27dc4de809b0f7226244c6882b1046253c49e86bd0d76196c32e8541038e070411c8241146e021438b870b1082290c52788130ae237e2625c38701ee0e2a408ce431476081c62588ab128a1a644088e4588ca16f2721c06713820d3c1ae87b50b7a11642474e41815602a43d04e3d9bfa1ed271cc7bf18bb2624625c82b129e388241ac06700c620d4325862e906b381c523863700ce018c531862f0c0a181c41a8c5d015202ac3d0876914a61d5471c8c4b1c7938fe39883c09c7b1b7449c894513121ee452d87130e2a1c1c5218a37149e11cc333865d0d3207241038a33147638ee2f48cf698bb38e436e808900ca1f643c5880d0e761cdc52d81f50f621ee415a8989077620ac1fe8c5c9c7302ac0548e350eaa1e944068a5b1c6f2f2c4a3c40b0fe120d641a8a56923f203437d87a4906b298c4fb89bd0136356c3f487ed0eaa0bd43ae875714a638cc52d87bd131626344108823123e251c49e865d032a02144208813106a38d436e86f30dfa293c52186690e8611cc5cb85a9059e05c40304e35815602a43cf4e33815602a440686fb0f45356e05580a9135220ac4c487bd14b620346ad8a4f1ba31c1c3d24d5b8e3a02ac054808b0112356c6e84e3199321ee2717ce01127138b605580a51c5712ac38085e509e938a62f287d09c4f37cc5194e2581ba0d22711c6671c4308e435e4e1f905625ec18f87ac9c3b1af4613cc2712f9386e2058ce91c330dcc70bc9af1177263c45d4e15935e384e4c789529c23081c1a28bed172d383e4d98c010b41383660785a29a8f351c3df4e0b8d021cda704c6371c09381e03380630c6938163de8e039312380641589a919d137fe1e2839c9bfb006400d868a9bf708e451b4df9906a1d140304b8393f627043418b829bef07243de865d193332644c64df587861f5a6f9c1c90cb937c6044806506ee0dd411c83fd08160ffc5298a63147e1ffc1e0877b056d37be1c0813a9bdb13dc5214deb8de21efa6f4c31f068d379e04480871bcb0fa42114de3815602a46f0c76b0f41377e0f587b49bbb1d5435d4ddb98560dd26eccdd114ad375e31086149ab71bec6ad4dd18e82375c52f4101820228cc2f48dd09baf20346ac4dd194b6295c21a81011466374452386690bce290c6eac6eb17b22e5a6e9c9ab11553746067874114be17bc07b85ed0b66296c51d8a430dd61ee44c58821115a0d346e7c3c30fc137261bf87cc962f1eb458b87be8203040408a8a570116019c03189c10e82297c6e4880d14b607243de898d104624f43f085b30c5e197407e85930c6e006c05f8dcd8a3a18726e5c405184937260808a570e821f7452f4dbf817a17726dcc8090fb9040608a80cf14ae19a405580a900c627041e1810114b61d0452f8dbf06c20d741f48db9147e1efc4c4898b131a20ac4108823129e247c46c8dc714c620246e187a10b661d543b88a4701fa294c2d180c3017a1aec2bf849717aa292a6e3c4051b8b072421c4dc390121f6a6dfc10114b60f0c0678435147630241a64db98152029436e86ed052628da080c1150d1a02ac05480631382205c40687a51b2a1bec2d9810101fa0d5c00c801b01861a2c3da4d9b936a237621c882990522372603c7570d7520461e180cf06ba0d3451d443594ae07e4408882110c222e446b8c0714b6366c6dc8a37040e28ec21a833106c60fa46bb443583f236e451b8207147628fc21a80cf1b7d370648e882b12f6364a6dfc5e50bd2290c5198dbd839230ba21ac1f9014e02941b3836b063a0f0c1ff837506e6040c12b8131086a07245194d9b980e366c52d4dbb864e0dd26dcc0a9014a1c541494c07980e20426dbc6df0f7136d636e87b89b671d5c35e4db18dda1ee26d7c3731b47095c21b4d638c6e1852498c1c9023d209e1ff8374902f35dc52b48158d2e1682408cd63146e368c52d86ed03fa081448f8a57104e179c2f18a43148e1d0c34b87bf131a208c46c893d13ee) (ReplayFast.packedGroup 6 0x1ef405580a9131a263c4d78ef18f423bbe3aa8cfa9ddb05cc32e4e9d8cde1d5c7104e35933a1edc4074d41934222ec1ba494f8b5626745318593102238d42ee81030816253c35789f70136022c03387bd131a26244c789ab135e22dc3f5837906ea1d54179822f064e350436d8a3f0e3a39ec5c1494f933a298c2d58593102238d42ee8103081602240438065138227ec5298eed0fb210a43de898d1312263c4d589af116e35fc3f5837514ae1d541938e9d147e2cdc086894e9ddb298c6ac8ec70dba2fa2460c8df118138d62d5899d0b261b3c71a4bdf97be36da71aca631c6a1d54775c40b17993ba64c789af0fd53b9e33d86a29c6b16ac71a86dd0f7226444c68979131e25544d786dd14a6125c0448065138227ec0458d7f14ae3a7433286870d7e12d4731c2391cc53a763da87370e7214640f98e9c8d9f16ac2c98811011201944e089fb0116019c25886cf0f6a2d0c76d861d0a3a1da439c81f305691b3e36386cf1c692f7e3338bde9dcb2d9435d499d8b56164c408808b00ce267431088091bc632fc7658a4710021ff452983fd0eaa39843dc8991131225e44d58955116e1aec35e84970baa17747668103045e02a4052808713f6044c11c83750bce04bc51b87ab14860a44748870b149d390608185dc933b16ac2c98811010e018c4fd808b00ce18d472087b9132225e44aa899d0eaa1dc4730876b14a61aec24b8e950bba178c771c1131d9b006c0628dcc933b204452f806300ce18d472087b91316267c4ce87fd18aa3b32720c0ab01521b747208d4f9a9e294a720c6df0dca293c52185df1c813b7e39a83c09dbb3b7c76e4ee183ea2cdc15b4edf87fa39cc1ff8a3e9dbb102c5314e73902239ca76dc08700c63b6606481609daf006c25881130bb93b562c987b49da70f6c1a34ddd9bba1cda768c4730b513b3e4e089fb10ce1ed2766c821147d3afe3dc8e37931a263c4d78cfa9bcf1d0452b494f810e27ec0898d31115b03141dd45ab80c6019c3178e37149e253c52d8ebf0b56292c40889c100ce379c7658a630c76162c74a84b10956123c2de8ded019e39543dc87551316263471a899f131e1bfc4568e8b146e28cc07b8a3b063e081c1a44ecb90123aa63b887fc9bcf294c6f3894f14b638dc52786df1d7e292c4048ea89d9334743f64de7929e296c6f38a529d8712d400d801d08ba39de19d87b49bcf38dc52786df1d7e292c4088089010e3a9c53188011bce37943ee4de794760c7c4a78a5b1c6e293c36f85ab102220041fe858b0f76374e4c489ab116e39dc2eb494f9d7e38dc52785ab10223b0c7648a6310021f2c3fe86dd0ee2398438a8a53146e1f741e18de71476081c18f8239068a374c4a74ec9949618ec7618e37149e16ac7638c3514a6199c3f489af131e254c6ac8ea18dba1c547504ec7815602a472f4ec594a61d5c52b4ec3901a3afa760ce150fd13afe03180670c653af605580a90e821e7c3b48a569d77091c3694e3780c6019c71b86329d731eec75bc98b1d6b267c4ce8cea9c831b743728e409d670f0c6204eb18eaa1faa757c33119c13ab661f8c549d571c345de4e41977a290a71bca4b1c6e3a6452d8e411c6a202436e8ea994c63a9e31d8ea59c061f02720ce371c812ef605580a517793a8e27c87369d4337ec35e4e9f86621ed274ecb43056938e619a87b49c6f1d54525806300ce38dc3b587690cf6298c5298e9914b638e43174e9b8e122c1274cc0ab015220346e84e398c761fa44d7898f131a1ee436e86e50d4612245214e378eaa292c05580a91c721bcc3b887a514c6203452d863b1c6d3a5e4c7898d0f7938e652b80890116294c3c4866f1c713a562c585d49c7302ac05488090f4a1c1c52d870b146e1b743aa8e389d2719e411086f90d512fd64928bf5068d3a463758e8f88e63a3668185a09d132cac48e4e658f520dca422c845010930fe61f87b89aaf19e45d5c6f30d451b1667984388b57292c03180670c5e18cc2f186c50b56178452d493f8392198a2d5c93f14c616ac40888091cca26444bc89550bbe290c2ee87fd1756125c3aa87711cc2355a732c809015602a47448e650ee2294c6db8a4f0e121e92744ca4317561f0249fca330c7637cc49f8941136618ec745898f131a3a22745c93d1be51b162f186c49d131fa43aa8e648d8b1b14531863b0bc2393c52d4e879a621ed264fcc9f0cb93a1670b83748d8b16ac4088e85147e177c2f185e11486296c74386390c7a20243fe8e8b0f6a19947448a530d8a3562745c08713f634c2744cbab10021ff41fe8755020627dc04d808713f626f40898327015a0dd445e897912aa1af435d8499163d3a1e5d58a331c630724718865c97571b743728bab14a53a164088e851ce739cc4004e8587fa040c2f08a5b1d0228ec18f8e8397920dd2740c3e91b7139fe3318e75928224fa72bc08713f603dc07881129043019c03188210c6533662c58b22904739d4529482194be39cc1fe881113f6019c03189c10c6a163466c87b5063a2d0c19883b3147618741ed84550fae26744d088211046235c4c588af08720d1c0e480cf146616f42f78e5699b339cc3fb8811170a296c3de8a5f0f62018c033863513f627044c58821133a39fc52b87d70e820f0c5278cd90cfe19f41df815f003d39fe4c58821133a1ec42c68a5f102227ec4e08b3702be))) (q (q (ReplayFast.packedGroup 6 0x2e52589c7af0e2a1f341bf89cd15362c4c684c2150d490ae678b8ef7013206cc32a880b18fe3c0447a857d172231c45bb8c311d120ae438a87cd06fe2a545498a9708e6309e6e085a085733c5c77b80990caa31c47808e890366202c63f88f50ffa1d545c88b7707fa2c1c15c8aa9159a2a0c193823916d10ae677b880b18fe3c046848f17013219543fe8c711b862c1c1288e890f6615f43d787551b72062c317806d00e62c4c15c81f703f22fec2398abf154e2a0411c8e1d1b252e563e683851b721e941f7831a91eb202c32a87fd0eaa06cc5c88c711dee3c5c5bb83fd1a123c0463f8eab0bae17742f4849719a212d422e87b5063a36e41aa834f1e161f3436e87151e0e3a2447a8ee3150a2a0c35d8c27172923d65668ad9157e29cc544857f08e6011c2d088f5098d3c1e5718abd15ca2a1c33786e91dc708e46ad86ba9a133c5c77b880b0c96164c40087fd18e234243bc8099035e06cc30b861d0bba18947884c319e023c5c4058c7f1dee0cf4618864b0b2620043fe8d0916ee1de404c81b31d5530c619e8f01101631fc7718c311e2a005400b89bb14361c1c3e687cb0fb636e42f0818b1a523c1c1f5862f1e1614dc11282770f493c5678b8ef71016304478b8ef716ee3c52780cf171dee202c3b88ecb186a1bec3ff86550b8e1b6464ec04119393b8e78b8ef710161dac6dc87ff1e020e9c5bb873b002e34aa618cf17101631fc77b8e891e3a17843e587dd1e2a1b7438a83c31e360c7c6188ee29e3b3a2478b880b18fe3bdc6dc8f071e360c7c7718a0f142e284c23989258afe16844928b951282260a78dc7791e33107c3ff4f178ca62dc278ac80b18fe3c1c6dc4f13805a00c42de4b558afe2d5263fc5e518fd3c1e78087790eee1dac77b880b1b863c1c32585930c4a20046848099035e06cc30e85dd1e23116c28e4f079b86062c783880b1dee3c043bb8779063e1dac3b883c31e2201cc03582dd1e26005c50f8a230cde3c5450d87071e161f2c2d88d289e2b274c6184f138132195440081b3172218ba618c03f0086283c6188a029e23370c0c5833d07e53c3e1038f0d88e62fea785c7070d593c1e4058ef71e021ddc19e87150f96179477c8f069e13164c30b4f078fb61e940c58f0585b60fca780c80b0ffa1ffc32a8f0108463c0e17d879c9e03202c77b87ff0ffa194c32a87131df23bfa618ce111862284a77fc4231dfb0bec3d04efb8b1617842dd4ef98af614dc3ed4ef78b56370a771c09916ee19544004edd944e0262761c1b30bb93aae76185dc88bf185c30c845f0a393a26333866915d932ae65582669083265c4204e8788aa1472739c02d006216fa4b7c99712dd37c67658a629ba3080c1eb832306893646190834497f716845fd86989ab72d9c1b94d43900e1ff25a1c1c9166f38bc32e494f90161f2a4a5ca4f015602a46e846098c121ed24a4c2b30e7924863b486d090cf27044fd8866916f02ac05487690f3d20864c789210b4120464c789208d9f146439b46cb931e25222d5c5ab1022021c4fd8593129e296c36585e90d9e17747438811129e296c2d586cf0d96350c40885ab0b2620844a78a5b0d9e17745a18a530f62199408186cb0bca290c2f48a330c42291c4e089fb166e19ec34480c5017a293c6c886e11dba22dc5cb81f9129628ec18f80dd06ea3a242d4494b9022253c52d85ab0b261b3c2ee81030d9617a4519882106d20d9c1e187d907d20dfc51f8a37039210e41938c791be122de4a2894b135625e445b89230b421eac1ba4d438b2617742f4808713f6022c0338ee29687022c0338b830d023b32367c94f14b61b2c2f289fb01162d0c22e86ce968716ac2c98811138227ec3da8d430c3a3b6c1d983b7168639cc2588a531672298c4108a570eae356c67d4d43929e296c36585e513f6022c22d86cf8d9e12d2365c94f14b620842d585931022022404389c113f6175475588071002108c36587b507663bdc5a146cb9042253c52d8eab100e16ac4088593011627ec3fe85d50f961b2c22e8d4290c7263c4314eab94c6253c52d8821101a3aaa772cee513613bde22d861c9d5720442d58593129e296c2eb85d508161f3c3e586cf0dba125c081808713f6294c755811307020e0c51d8a37063e08e41ba88bd12f2255476386c09d5727ec045801b1a871c4c25a48219042253c52d806300ce178431a482194be16ac2c988110bae040c4108a3b1a863aac51f8ef587fe3502755c5ab1022164c2eb81030baa27044fd8b4308b618741d98e7314c6381e2058d409a8716ac4a78a5b14be20442c985d71c0e20842ea89c113f6022c77a810d0f6a2e0c59b845d096a295c7558d429deb164c2eb80a9014a02240438065138227ec0458067022602f42de85930bae006c00c85d50f6a3b3433d8681091e08ac12984d1051a0e143e848218b56381c4a78a5b1022164c2eb8089010e27ec04580671cb628cc0898d31018a3bd453187b51d9a187439788050ffa20842114ef58b26175c062808b00ce3bdc1fe84151dea28fa77bc5930bae03140818a5f0fca0224043808b00ce10a40e48ef5147e0f2c193843918f20dd277ace7b07821ed4779c7350c39350618f8d4119d526763d585a291ef263c47b494f929e267266cc5df19b1377624b8ddc9dc3022403289c113f63b8271ac78b0e6d26764ce8a631c6a) (ReplayFast.packedGroup 6 0x26663418d24932f165476b498f8b56365200fc9d9003d261e4f88986930b27b44c2498393ea260a4c0c9e9130125fe4ea897e92f727344bd4979938a25e24b9c9e512e5259e4f08966928327244a0493593a224d2497c9dd125d02664e08098925727044954929937e24a201ec02b007900ce4dc803291a70084469405580560152028c02b00a1014e0158052809702740254049813a0122026c09d0099012e01a804a809300d4024404d806a013204cc9bb0131005e00b8098802b005404c40138026026200fca13003d261e515801e930b289c00f4983945e007a4c0ca23003d25fe507801e92f7281c00f497993fe007a4b9ca1f003d259e50d801e9283280c00f49359416007a497ca17003d24ae4fd801e925327e400f408f811e007a046c08d003d010e021801e8083010400f403d807a007a019c033003d234e4db801e8123024400f403f807e007a030c8d300c1002e469800a90ab234c42a4085926a0212488c935122120ee4b9883a903b25cc40e481b92e6206a487c973121d23be4b988ee914f25cc453483392e620ca43dc98710f520664c388189113261c444485b930e216a428c98710a120c64c3883090ff266443f491b9332259a480c999120122664cc8898910f2664443484f9332213a43ec99710f9225e4cb88969117265c4454857932e215a470c98f11c121de4c788769233267c5894451933e114243cc99f10f105de4cf8176922f267c49548c5933e2312441c9ab110521ce4d5887291bf26ac494487591be21d2424c8df1091233646f88cc90d3237c43445539282154a423c941108d24564a0892e83c725e40f147ad930a1eb2483c9830f5923864bf87ac910725ec3d6488193021eb22c4c91b0b1121fe48b858890fb24542c4487b923216222a9c9070aa51146470845083c722040f1487990fa078a43bc87f03c521d644181e290e721ec0f1417790e605da424c87902ed211e43b8176907f21d40bb40859092021241dc8470109018641f8060907320e4030481d90760182005c81d0015206e40d800a903320640054e118dde3842692c0171a492c7e01c8b1e819703240654ecd8b363b3276bc0171dad39ee2cd8e7a9bcb199c6f24f698cf63da263ec66f18f9316e1988c5a997f202465f4d2d8d0a34b2084c03702112e263408b888627028418940e3804a038a072c02501c9082e013820a841f009c107420d804e0832121c0390485127e01d849e894300ec2504479805211e223bc02908ed2e2e3428b8a8097008c0254049804601222b9c0a30ae50136011804c81c300940704f878e1a38a245bc6f3116d33460218cd09bc720246f14d29806234a268ac0311a2934c601f8d30896b010c25a44918062124202ac03d00a915ee055857a81f700b407d40fd805a03f207fc02d01fd0c6e054831a839b029c0e64051807a01420e7c0a7039d014e01e8052970f010c5c34113807e044a128c04104a10936020824c891b00c4246422d805e08b20e5c0a70395093e020824e84a7010412944938062124a247c031091d12560188494845700bc1154227805e089a114c02f0451089601782249e9300b47a44e878a623a1a1fbc03107ed3e1638787d09f07062c31a8f8180e60fea7bfc5170c293df628b873c977712cc36d497d933e25f45dd4f7b8a2e1cda7bcc79d0ab61e927bbc7550f39346e3758d1a931b263c4c68db69eeb145c2b44f738b2617527b8c4530dad25864bc89609edf106c3f54f6d809e04ea7b5c345115f263c457495d843e1a92421c99f12b920de7b0875d010a210c4cc88370e921d1c0304f698e6e14c43514f6783620eea7b2c2ab07713d8e2598568908321040424f6187c21f5a7afc2f505e60dca7aec41d1eb719043f64f5981b20f841a3483d80c224d441e4f5782060dda7aac667159536166c2800a9ea733541dc48e5930e23927a8c2e705ca0dca7a7c2b107713d360fc86ac9e97033c1a348e3921626644714f49817e05ec07f4f47809e04c27a2c1ef03da0ee27a1c7b10cf619fc15b83b89e8319f47944f3f8be21f4279ec2d507713cee3aa88049e731d045674f37847e19cc35e4f35890e1ab2353c2150d4d3cce3ab87e8965315cc59480849e6318ec72a4f2f85660ee2796c4a30bb13cae19883b89e5311f43514f27861a08bc14848ad867222b2792c4a30ba93c8e32588049e4315ac3cf4f1f8ad613ba78ec70f0f993c5e38c8e289e2b14542314f11935e1fa271ec4870d45032e0658e3c91d3265c4744eed864e10541ce4427836606dc5c84425884e024c2124ee9934224f477687d692a73ba44a94f0786060ada780cb6b06893be6315862900e93aae31d8df684fb09fc13e84f69c3b01c403983f29bcb1b7c3dd8bdd0d7d37061b38363030e03f2618c3cb1561255601886a8857330c415c808d011e281c4aa8de51b71255678082b9143e30c4503880b16ee280c11c8c7f141e1ba43ff87550ed6288c33786bd12aa25e445e8db907d2282c6c9c32718230ffc1b94b95863a1ed25bbc7151b910ae678b8ef71016304415c82fb0ef2202c77b8f1718fe3be43d04b1392fa1eb247ac4b90cb50ae677b8f1716ee0ff46188f01101631fc04c865503661ff463887551df223d42ca84b50bb617a415c8b13172a1b743838ae315ca2ab4543832716d308e43378b68972b202c6188b131dee)) (q (ReplayFast.packedGroup 6 0x21e272ecad715ce17847ce87cb135e26b44d98e13118a39d472e8abd0e02408c5714e5d9cba30d45714e5d949a28644ef832120b2404243ec3210b3a397431d8ad713b6292433482070dda1eec4c58c89191a246434c8345069202d43a18745088e0f3c43e8d5c9cbb41542ef8fe10dba1bb43738e5d15c633645df904f036a1a0c342865712ce3efe7df810d00a1419e1038e44a0ab3f8437690298de22af2745c9dd15d62a445708aa506423a2c31b89fb115622d4595899520522bf45c8903b8206209a814cfb30f753f660e481229d172a941908aff152228b44f98aeb071a3a2c57e85e11fb227ec45888ab11662d5c5b28e75186a31fc5798ac70bc21f2c36e82070cce220c34c852d0fba161c2c287db03160fcc15e88f50ea21afc4b2823316753f662f087cb1fb21c4c5634fd98b1617843e58fd91fb71bec5794fd98f961b745308a2d13e63f647ed894c9fb3081c19086691c8a254449d869908ca16f406783491156237c44188f50d761afc3ad8721046617fc3ac903a9c8b322464686991c8a0d22745caeb15223ecc3dd8fd913152776745904320aa18ec54c8adf13ba2b72699c7570f76292e699898893bb2774525903915b61ef44c58989191a2f8c832902915b141963ab8b24a0ab3a2c31b904313ea2bf44f98a2d14c2298c5488aff15c22a9481c86390c7a2be48328cd915e61b9c3dd898b20aa2642832ca9114c228b44f98ac70de21ef44c58991191a41548148af2a0c719d4830c585123141565b283210cde24642c38585205a1af43ad884510320a740fd81e2a05b08dc1198b1c9d17410c81689f515fa298c5488aff15c22a9481c832115f2415457986e70cde1eec4c589190b0e1614745505f878a0d1a82ec56b0cb53a2e57e8a9115e61b9c3dd89931cea262c6468c77064228b44f9859d078a3594745834703f62cec42680e320b7071c32e5055952219e4379904f158e37ac4c58c8d20531bcc81450538bc616e2824c1f91ac940c63ab8e54a05b410c8188a8f15f640b433c90491f3a26bc63b87bb0de2413c56250498dba3f867f087baa06340c48248f9d135e26d44578e1318ee20a43de8a8d080a0f148299054a0b316142c3866f0eae0c843748db30d7608dc119849b103240ec59d884508320e741e783cd20af412c6ae5055878a10144f68a5b151a40e457a84371b22095c6d9504b8ae2196a824d04b080a1fb44d789b5115e31dc4149049205319e41e29028a0930f14544904920a73594828c261086d413e66c8bbf194a159c0da8656a09b34bc2bd504b8dba10143f689af18ee1bcc824c7bb15dd411e1e6904584060d12821c5e120831c1c3e5503f96ca26c45925039a07240f677c87daa077161c2c28143163940e633d87dd05ba0b5c35587390e7a120c2b08d2aa0633f245504b938cf61cdc3ed87dd172640c281bc8c7125a34f41cd5035922e1c942fd5033882a3f1a818c18b0c5d40be0f286a4a05b408c578502b905226d2811cf9d082a08e481150299b22409e0fc86a4a04b15bc5a050239c2e3f1a810c2391f8d407e6f98a66a03b1c1c352501b935e26b44da88af118a20a480cc347073a371421c816b0162064480bc14901c64056428886ea02710541ba50118cde1d5c48c89ad0fd1403e33c86f50da140362c7848308c53f867f08988a017155c2bd500986423e744d789b5115e22ec4148405078a36bc6c8500796361d0c59f50058832105c5a05003981227ea800c0e31036214a7ffc6fb0f993ff64d7832711c13fee0a28b329ff3214441c4ff78e021f2a7fac0a3013e19827f9cc8d1bf13fc618f8918921f21c448785729fdf292c00b8013002a24ba7f6c9db142a29245428add040e1ef47ea898a9fd7220c5e34fe988f2002c4734fe7864e24627f2c7bd15b93f8e40c886e9fc32f8c7ce4fdf90b621127eec3210f5a3f6e45a89fa9fb332344fd4fd7935a3e727eac32117e6323448c83491b2219ac33680df01ae0f3459d8d5d1fa711d42d04fd18a0a20644814fcf880a317c4fd4fcd90da2c6a7e5c98b13262fcc48b89191cea168c2fe85fb0cd619b432d80b10a7e2c727e4cbcb1f3927ee1e289fa9f8f0c9c1b94fc5854a1cea7e1c5bd08a617627e0c6530caa005a7dfc5590ac613d27dec3ff079610da7ddc4df09ca1e7a7dcc9670e8226027dbc1b102c53ed604580870cad3ece57586ed15213ec6181830703ed092e12586da9f5f1d0457a4fad85661ce27d5c55f0e6d3ea637e86d09f4f1bb47184fa58ac6157c2314fa3808600fc2ec4db38cde36ca7d0c1b102c13e7e57c874115d5255601789549f3b10543f64f9b955e0c9c7ccc4150735369e5758a911b4e2bca7cbc6891f2b0ccc3da4f938b1e1a1c3da4f918d061b427c7c3330f6a07ac1b14f8d86ca0dac199822680ab029402a4f8b864e19a411881fd053a0ddc0f188bc9f1316342dd85b901f23a1c0b0861a9daf0034007833a9a4b2c4c31985b8962716f40c485b8945f0cd42c887b494570b4c39c4a0b80320cd45054a2780e20582511c02f005a0daa50fc04300821b6a50dc7390d56267e0f3899e942f19ec39c86a503e6267a509c207173d283e3028736941703c4503c36706ca0b741134a03832621024ffc5eb0e021f424fdc32113f3081c1a249f187fe10da4ddc51908c526de2f589ab8e1a1f424cfc2d50449) (q (ReplayFast.packedGroup 6 0xe741cd8347086e02c40a482e31f992e4e0ec8ddb17263f2457f5007802e004c0204fc995f62a3c5698fc90c6e046680b8a8f15f6401c31f86410c6e1ef44c58c8d208e262459589911a2e231419090870fce04641e79089868e05b41ce41198eaa323454789ef14ba28a4569908b06920dd41b98f5f015e08bc11c8b1b15e2213c59f867919b21b6c0718ac5092e0464844508b8eaa2a3c4f78a5d14520dcc7af822f0472096458d8af1167e19e466c86db158a125c844c5710991421e57d8a4b94961ef2836c5270e59401e31f8641151e2bec3de898b191a411c4c48b2b191227bc52e8a2906422ba43768ba9079e292c803906d1ebe34fa7e4cfc915f542164cf8738a10719ec355507f808e132a83ec6790de61a9280bc6e70de22bc466c8ac49727405c6c78b9315a141b610386670ec641b2803c75f200d2e4e5418a11148a2e4c320863f20e31ef4805c98b132a323446288291f970c8420283c520152ea610386ed175236426edc1d90bea3f2c5698a8f15fe41c431b8fd71722040c6ed870715d1376e1908ddaa0e33e7480cc9b5105226b446289af115e0c8420283c520313f2e7e590179b1e2b527e5c3210bea363c52389d9150629145088b930c6e190431f85930fb6189447c8405078a405c7e587eb11b2235c45788c5068e0e741cd80b1203705b4633c2ef18cd405e1e28321135e26b44da88af118a20a4805c347073a10dc6e28439016205ac18780e310a221127e5c7dd07860b6c2028dc50fd629b43aa85e918fe1e8480585d497270c842fa8405078a406c3f6487d8162405a394c55f1d0d076643e81d9154a2a5c53e89cb140a28e45518a9920e22a847e58a9b0f7a2a5c54c857f0c76262c4c4891717c617f42fd87ed0fd20e543aa891917261ca454f4fcb8afe18ec37687b91316262448b8be30bfa1fb40a18417072a3f2a838ca97153215fc8388a9b1b960c9c83e4dcb9b962a6283ec9af102223842d0866508ca41d638386a2a0e30c9c31d8a0513963e742bf89af135a26cc40888e1122e39d42d0866b0cda19a42fe85fb0cb611d40a2853f1fa1417e3af87ea9fab1bd4351444d919a26d20ecc32110fa07644f98a2d14c22a4457f8ad515c215fc2268afd0f7a262c5f98c8d123216843328fd515d641d47f6c46516193f561038fd4889b2b542bf8a9106421134575908114f603746a58927116a417a226c321040e2fe453d85e90f9627ec45588830cce3f6a0ecc32110fa41c42268fc90c76190431f8ac913b628545248adf1fda2b5c3de898b13122fcc6468be320fe211483e89190b42168c22480d7103207646b250478642411a83ecac9142a276c2c08583103207ec6b24fed8f7a262c6468c890f6e0c8410386ed1fda413e1a490418f4e167c34c444d889a2b4c56f8afb0c763e7431d857f135e20446a58a790bd23f3c8208ae8889b0c848348f9d0c76190431f8ac913b628545248add209e2b5c83f8b1b108a2104476908114de037483e8bf91a96080c48e8923124e220c68b88b5068e0f3c6ae90410bca2aec023846f0ae2132c26286e9089a128283ec63f0c8218ec31b857d0f4e16042c1907ca10317a4820507d942a276c6c281fb10da292419080dd069241f445588b30bca230c6008c83157616a4617846f038a2cfc0a483cd1dd941fe20b87eb0eaa1d7c5c98adaa0fb292450a89db0f96175c2ea86dd0e1a1bd4081849715762b64023902d0d7e04844348958a0f707ec1018da8a09f18ec5248a1513b618fc3208321209e2c9420a89fb078a22ac59588c311060dd47af839d0cd619b458d80b71b09413e31d8637064215f483d8a6f0bd2413c2eb4c2b985627ea83dc20701ba0d244598c010b5211cc63f8aba904311cc4104bf981ba2fe46a550798b02160c59d50778dde2e5a83accf31b2141ce33c86f3194a344c826879aa0e32a14541857f0c7628044e38321080a0f143f689af135a26d445d88e1118a245c414839d073617ec6e28145028607842278d8510b241be08483749d1718dc4eec103172121f64ee8e8b10fa29f454d8a990c7610143f689af117641bc55086ed1fc141be2f090599f8e08e461a8a9ca0a3161c40c487d9d162774190887d20b2400c56b863b080a0f143f689af136a22bc63b8829068a41443dd506d8d322c6c2968b3ea0d71d44030896ca0b3416456b863b201141a64d789b5115e22ec4148405078a10dc6c882571f8d41667e783210c6e18ec56e8b91209f040c6edc4051bb627ea7dfc443094121f643e83211d1627742ce8a87150a18ec20283c50fda26bc4d689b5115e22ec4628829073a0e6c6e28141028a0f1419084371b220d1c1638f510402038c150889d10a521f674589dd10fa2a1c51b8a8520b21b747eb8a8d0dd61b7c5408a890bbe33645df904f036a1a0c34286571f7e250282cc63b1cba2a342f09059186a2a2282cc5e10cd20c842c587570fd226bc45d8e130d76125c2ec81032025397631d8fe090fb3a2c4ee83210b1621f472e86370c762b5c56e8669040e17847eb85d50dba125c7228951180e30d456c4e5d90fa397436e8fd71f9e2b9a7ebc5e10f95397672e8fd6a0ab294450e8b409cbb21f472e82070cd20c846448c8d12321a642238349016a081c3348c890d3200a43a28743191a0c842c58e451b2217841e78a2514b220e440c829d0462) (ReplayFast.packedGroup 6 0x36447e69047068e07ec06e90cb0d890f363208e67134231dc1e687bd151932461908fcd068e035c0a44b4b8b062d2a1e6ce671342204466789a51cea266c5f18c77115e0c841e887bd1b223f348238347144a29640fd80d7079930363338e108d8b28c44fe83cda1a2076631f8c90810707640418aa515460f346c78a96879b2a8c53e83cd1542101436287ed135e26cc45d8e75181a407a742c32f167530362f490588d8b28ec4e686370fb623e47428a6703921b1446a8c0d0eaa1f741e182db0872236c73a86630ad61e82742ca3b139a164c3ed88f90c4e18941c685e92122175c3aa8327164a040c7424b9381b604921e6caa3147228144e58a7d071a10145c986ed0f72262c4c88989132a2fcc6288b2b17c620a43f587ed0aa218dc3208593079a07f410280d505e63f1a85cc1c914cd03564208b1b21a638342d0847508da357406a8d84879b2cac5f98c89147228144e590b1163602144ba90b921b6299c0e4843907920f1c85480d320820f3286dd0af1529436637e8ca4a1af11cc862d0d31d1942be2f385d720f7040c6dd4b939476273454d87bd13122f8c3f587550fba1f6c70e88f905ae0b6c3ce87a10e121bcc2bd8a9d0aaa1d5c39d8a9e969f210458d8b4f21a638325a7c0db01a635742358d84879b0f344418699065a2d3a1e6c66d0cd63612041c1d91726020c5478aff218a29e48578afb01ba27bc52e8a29064217d41e68347115622cc4618be3180241ec0fd8f9d0c8218fc86a8b1b082e0e6c17787eaa1ab352c869c5810b06361283dc0dd064217d48578afb079a0d1c4598c8311562f8c4618a5d145210541ce839b0fda1fac0ce82ef0c6e18fc2c98b1b10da41ec617811f158a040c2f285d6a0f706740e281490b062fe2734c8b3180222c45ab90b4879b03741e783cd082a081c574870703f227bc52e8a2906421f2c2f28ac520f639a43f589af102223842d2866508ca1aa2734ce6915e21d5c66d8af6a0f70c842c0858320f642ac237891d0b510f3606e8321069222cc60088ab17c62cac1e683cf13de297451484150fda1fac320863f06ea0dcc7af8105046243464208845103211ac6ae50af81ba297451483210bea1ef44c58c8d0692105485750cf83da0ad2862ca8f064217d48628afb080a43344fd908115d1433664690cb8b2643262f490c7917226b41ba87ed1847040c61150ab9656230c5f183730fda1fac7ae82310c7e42aa862ca5d1452430e3de898b191a10147edd0af1ac9020e5c981d901060c841ff8fdb14f643061e290949fb70ffc54890c115fa0c8484085e90f962bac4fd88ab16560dcc11c8fdaa183298451689f3064217d43de898b132a2fcc64688c510523f3482383c51aca0d1c0fd80d7217a0ffc84590bf82920e7285ec86f10e22064235881ca177179c25585d8a1731bbc6448b970cd2199c3b250b7813a028413550b588e61bbc859c5a10f4e2e5a858c2e905e60992853c7bd13162fcc85350af8f7a26245f187ed0c7e19043f5898b191a3f344628bf303f6009c190909b215616042d090ad88922462855c81b103221c4422814905de0e8a854c8411aba11d42d450a7908221146ae846b1032426e2c180d71c1911ae2c0846b0b413e6663b88c681070c8420283c5212a17d40418f9920d21fac84d863f0c8242a46c888b5132a429a854c5f501063e6484d86410c7e101483487eb06420f1484a8daf214f1ef4850c321144a296485088ab1656230c1ba90a39fbe02dc1ce50a186423f341a380d7214136be4c48995165620a46d750a1944a29647ef90a111713f7e1ba8f5f1fbe0422850c8c5073a319c1cd509b8bea41a47ce4c919922196a834c9af115e411c7e68321178626d441489ad118a31dc20283c5211610dc1ce839b1b220d1c187826103aa035c3dc8149144a21bc4388819113a425c1504f99864217d451a8a01151a10141e28f990f7a1fac3f6898b0c8218fc64688c51f9a0d1c1ce839b01ae319a041c083213641a485386370fce0e343aa83210fba1f6c1e18e1d0c4e36441f988ab191a0b6c16b88c311ae0e7409e90a32152371485050a98f3a1e8437d87130af6155430e873b0afa3a2444150a7810641a48534ff78bca3fda853c7dd0786364470088aaa0d341a47ce838d0fba1f6c70e862707e61f7416d87db0c4e0f0c3f38637040e1d541c690a9191a235c6e290a6a1531f7416d87db0c4e0f0c103875506420e341a380dd214f428c85050a582922e8415050a38e0e1e72850c06b212229c284dcb252136190420289af115e3f344d688c511760c842fa87dd07860d1c1ce80d701ba0524437909f90b641ba84ec19906e9426e04190690fd142662f284f6a12f160433a88e0810728dc4e4908d0c6e1f6c47c86270c4a0c841c680830eaa1f9c1e2909114ca425606e8dc52127325c1a350918b2617a42eb85d5021e04340b0861d0aba116c28e8fa3211f1a241548738810728dc4e4908d0fb623e415e8641140228d42fa840501061faa846c4050fda3e664da8829135a23144d788af078a10145008a350bea36448458f990105422e1e29087838210e27ccc3cd06420b047cc4083935e22bc7e689b5105226b44628321080a0f146ed8437073a0d1c04180b1202f052443888a706253f3619083cf1f93037c1a34ddb936a20a44d688c5135e22bc1908405078a))))) (q (q (q (ReplayFast.packedGroup 6 0x4648988a8d2276408c577513b951a26bc45783c51f9e364457381f920f944e657a866915cd44de4da8829226b1014899c3c51b8944c65e58118a25f1a243da512d828217f208cc1191f3944960d8861aa01744942df4a1782f602fc07d4119942e0c8431b863b02322bec56e86211a7604f420a900b224f0c841e28dc5073a448e46288d6a01718ec56e858d14ee178c8938c8d218d046631b8a170b3a402c08c8a8ea0171ef44c588c50c7618dc50b832120162a143108d3b027a1014891500b8f7a262c31f86410c76285c2ce8415225a2854524900a9f7f011c2648fbf099544b646286370642188469d813d224544ae20a91298dce08e43dd8b2d965a3f1a893c58d0c4216ec892c0cf1b9e0d1a891cdcf0739430e37b8ca498cf0c841a3839d0736035c0ce8c66942f285c7ce90a18c7628545248a851592430c56e4c998eaa32627edc4970991285e7ce83210c8218fc50b8a35138e28045468a830f7a1054592909b131626245f98c8d16563f7c7e38f5f01ba352c58d834903a6434a50bc63f0c82285c7ed9071882a430250bc63f0c82285c7edca45142241c45684a17942e18fc32085f51fb6105459283c521413f6e19087bd13122cac20a8fdb224300dc01c837a9fb71ef44c58c8d1fb535ce19083cf1ae5430619090c09b970e6c64cc2950e71285e051809f14b2198c041cc990f79000e0418003154a285c88f8dca942f020c50b911fa12226b2888c3d3058a0e6a6e9c419082e2c6a50bc00301062a946e99111152e285c4d088bb1f3a18dc5c8810320270c9c8095119880a43fa50bcf9d142e2c926e9c00301062a948888a971ba626bc63b8aa114fa44543dc4dd380062a840418aa522222a5c6e991191f3944762958b40a2370e6c1cf832f0291445e3b19117153a1bc466c8a94a23318fc320863714fa1ef44c88d1718a2262c61e8a39140a272c3eb83d307aa445420a87eb0eaa445c58d8b3f0a561d2c3a3852d15362a7c33d8739133e1a94384907f1529445e174876305e62a741348cd9008e2a526e9ca671542444454b858d1f3a18dc2f18327082a374c3de51158dba1bb437386f115362a745dc8a94965f1b9c11c8b2f0f75444651c89cb22222a6431d857f1b9626bc4d689b3187a245c73a87d70bfa17ec168852707aa0e4c03088e1120a113c39285050a7e196a50bc7d707a60f5450b51138a5e15ea888ca39140a272c53e90f51542105462a89a1133630f440888bb17c61fac3f68c6b0c82164c87e8a67064e0dd47e390c71ebe041411885e5163621148698819152a119c2d050ff8796371287ec5930bd20c9c86350819476004c00b801512f5285e2c9863f0c8228e450289cb0eaa420458d8b3f0e961d1c54d8a9f0e0e19ec50b87b4a1031d543b1875f153a2a7c34086fb210143d63de90e79316424661e8c54a1031cdc3cd8d13194a439a821d0b508e61d2c0fe8da90b41000e04180031522399c8488ad5134231dc4578a1315d61ef48218afc8007000c0419081150a10541e650818006020c20a83cd21ea1ef456e910d079a292450a908914262b5c8408a6f21fa43fa887c58b0b7942760c2813a879b18ec87f4003879a000c56a858d152217d404183ff213a443645a89a71ccd442e40e887106ea43760cc80b70291427687b8afd211229844f9832107a20d1c5098aeb1cce26844cd88bb11ee230c1ce910d2216427486e510d8162038c426886b06ea06640a4510b819e2b545a285bd08ca122456380470ae2132c36e87caa213199c3718698a1f330241a34003879a17d40418415000643e2881c015128143e687f9089140228d419083d10c8218fc73389a1133622bc4618be3068e0e741cd87eb0162319a44ec0151309000e87c85f506420f4484491031cce26844cd88af11862f8c6c89047068e284c1ce839b0fd61fb40fd80b105de19040a4886f10e2214444e80e305421d5c39588e110f6000c87e8a4d14a21bd47eb510791724416462839ca1130c841e89088a20717d419083d11cce26844cd88af18ee230c5f18d91208e0d1c1ce839b0fd61fb40fd80b105de19040a4886f10e2214444e80e305421cac470887b000643f43de8a58a2031ef451250f9a1f2432e19083d1219642267b089a1133622bc4619088a197432c87fc7ed21e626b2865ca11148a17d41908e6721fa30f48658a6ca1fb18fc320832107a2399c4d0899b115e230c5f18347073a0e6c3f590fb81a2319a7fccff901c543e656890f78f7a43d64c590f3987a399a878c9a51cea1972877c00501c543b63ab8aeea1d715bc33050e98ade2c6a425c0250046212c09050e78a2215ea872c4890b71438e6c8904721c307ec59950df890616e286ec321208e0d1c40e80b121b721c40a443cd81060f3454890919cce268463b88af06420f443de834714262bf406e8aeb210229ea648c46f158d0f3604184150799078619089a1133622bc47088c3073a0e6c0f0872b05420174101814901ae0d2a362c3211342266c45788c319220e721e6c32107a2399c4cd88c317c60e6c3f587ed05de1b141e650598e560a82362ce6713362f8c3f6863f0c821fac1e8832111860e6c177839d134a39d44d088af102230f42fa8ccf16961b1451a8a0110762c6c438814901be0d2c2d181d521a5407e06f834a8d8b20445a587ed0c821fac17788af0642) (ReplayFast.packedGroup 6 0x1c8c3f55155919a269a8a9c6650d4945462d2914d9802241a8a4c4d108a6123a88fcbf70b49445e1038266a1fb19a444150c380c2244a80fc321079e407a5dcc6792185098606e85a4800709845528bb90006101488a863b153231544d38c3d1052446487e8a66a22b101488f87eca1c71bec3e85087a10e2c6a85ec3d50fad415e49e8ee920ad000e5dc87d5101e000a855c67b16092ee61308003154620345dc4daf839210f25dcc26115462a9451c8a05139629f45508bb9152e36bc37887b91312264c4ca8b2b17c639d441484051fc231ac3f58641215642be19383751fbe160c0578e0ca15710140e48dc7087a0f241e3830f16362cfc728c5710cc536be1308a9515422a943de898916562f8c6d78a67082a1fb431b863b1532164c8574daf84c22a845518bb9152e1ef44ca882913122f8c4c58bf3154a28e450289cb14fa101475581c91b8e1fb4635843d07920f1c320830f169e0014004832d215519ce33982330d792ee61308aa114fa2ee46d78a9b0dda1ee44ca88291326320c4c48be31322314425b8aa5080a3f8463587eb0c6e18ec320858b1532188430a8e5114ce178c823c5b91ce7115472ec531091d39462ce8a39140a011c0e48dc7222e049409183c9163602bc42780e49b5f09845508a7d17722a6c3768a9504c22a942028fe10f7618dc31d858b13122a6459586210c2e177c58090af142d2ee61308aa1154a29f45dc8a950de21ef44c588c5154a3f8431b863b0b162a6431086170fc204f465ac3c31dd9324630b8a170b7d2ee655091210c422a6488a8e5c94271bdc5dc4261823209846d749f19ca2197a130ca9104c22bac362d10d1425098688690f715fa098456a8e67134222ec19083d11522351453d8b9f03f21b1431b914910220c841a380d71f9a298451689f30b422384232866508921aa4871870d19211b164f98a91173e07ec73389a110223f345309047145a0f44190834701ae42f44d388291ce6453c0e089f11336237c4d08811061e10c486886c50a7e15fc2fd4261a29a43dc57e859d168a162c5cf81f907a20c841a380cf11262b1c54885bd1cce11944d089a711ee20a44f8826104be132c32c8cb4a29b2a4487b8afd173e07e41e88321068e033c4498ac7208e453233ac6750e9d453e8788e66a29b0f445488a61145a27cc7338e73134a269c2b8856f1cea20a482d865d13e2452e59f81c1061e2c6a449c5eb0e1a122444986a89b5f04640018aff101a36ba8a4c57d0bd240ee81d85d6a28f0724071514588022d026d7c11915222bf419083c50f7a262c6468d6507fe36ba890c4892197162c2ef85b8a11b02bc0844b5f83f22d7a844c5e30b752c062c686210b7526ae2098b1a90fb17c44d5411986422c043ea83d1023228d4500887d1cce26844cd881111862f8c20a83cd073a0e6c3f68c6b0fd606741778637163621b45428593027a2a0c30b861d0a6618d40b48b4b0291078661e88b882332c041e88119064221f420a83cd2112399c4d0899b134e22ec4618be310520e743f68c6b0fd6067489081e1014227c20f0c3211336230c1cd82ef073a2684457908d010a20ec58d889f10e207842c190d3029207ec80f5089879a432c56450198d4a1aac386848c90fb2c041e883210b3a406431d8641082a45148448e671342266c45788c3068e21f41ce51459cce450e4d3882921fd40662ce8415079a40643f64ee58ec2126c7728ccca28312242de50cd987a431a846c025004e0d2a804c571098539ce7338e510cb5376e3a68d5c9a7b1bd43e84b0182320c845808a35140210141e28ddb150634f431b863b0c7e2a142c990c114ca17a42eb8103218e0dd464688c511823f3463389b50fd534f61e284051402271c51a83210fda26bc4d688c5122e0e6c14a908d150a15fc47085fb1a7a199427c873d1515376e08c8b01151e0e346ed86370c762a142c686210bc22e4430b85bb035a031450b80f502c1376e2ce8b01080a28044e387ed135e26b44da88af105244d46ed8a8506420f1420288c5073a05140a0839b1c3636441a382eb03b60b047394ddb8b3a17d480c4b0182320c840018b01101a28a452e8ad3080a0f148608a79201218ec320863f15be43342c985e91f9a376c59290c7118a319a89fc5e90fa13f2e0fc8e6a964717945914b01864216745808fcb145227bc56f863b080a0f143f689af135a26d445788c5105236441a3904707360e7489a843703f605040a2830f1ce544f646f8938a24f18ec67450fb9ae6411c59f4fcb823220340014e7381c6213444b8b3b20c60a82580c1190b3a17d420a8b0120322974514858d0b3a0c843f68c6b0c6e19042f08b91020639cc53c8375218e433459588c511aa3f2a739c7ed0c8231ac3f58a5d145217d419083c5226a449c46c88d7115e23146b9834721f60e6a580c4150bea167458090190fd52c0608c85f50b3a0e343aa90190b1a188473987ed0c6e178430a8d3b0b7616e42988455142e03d40758b0102c20254046908f1d0d44ee1e18346a24b449430a4119800604643ea880ea263214407150a18d5641a64cf873c823344c408c8bcb15a22a344d68917135e2044190906921422b742bf89190bf6199427c87251f9e2bd4573873d133e2dd43555069823244c45e58a8d15a217d4834419383260dd2898c1190b3a44c431d9018a263)) (q (ReplayFast.packedGroup 6 0x1bfc4ec89d512e611cc3d0856b09861ae48f051d58022003400789e90f62288c77189891656479c3698973132a20a418e802b005e102c1b9823913920a34186843d086e0f0c8f6837d23aa25ea8f6c011001e00348f5c1c912f147a65d985d6a3cf0c748f249558022003c00689f9130a0c743d886dd12aa278436f89e50da6479611791e388160dca4f4cee313d227d43aa8e36a3c3125c5958be3063a1ecc20583750fe2040c31b85dc93d31d54008800f001a27e44c287b30f6200c401787710ef21ddc3b58973013227a433786ab13c21b7c3dd899116ca1aec24b86551d8620028efc76921b147765f989190d221682771c011001e00344fc8bf58f7a2612511c011001e0034511897b17ea007c77189f523b30044007800d13f226143de898b131230f45f18ceb130e46a68e98ce89dc7288c8ec8ee32352476e3bb86530ff94766016800d0022003c4fc898500561ffc40087790eee18dc04c81ab036a04c48ebcdf712f12fd6008800f001a288c4bd8bf5078647561ed87dd130d47460db81b1077946a604c8f1b1dad3b8e2108ed697eb003c0068011144625ec4fc8985063a2fd48ad897897eb003c0068011144625ec5fa89f500d200b401591c91dc604c48d391a903953b8e2e4810f23561ff25fac011001e00344fc8985063a456c4e28011001e00344fc8985063a00b4015840b0f7a26244ca8b2b10520dd421c8103037604c2511c06b00d20cc451189d107862fd477189f507f247448e989d902d70044007800d13f2261418e89bf137200843de898b131226545f988c517c62cac4148eed07361fac6358fc706ea10e421b819d05de076c05b816b057e43428e9c7b3006200b4008800f001a16fc310863b125d4746008800f001a27e44c289d1005600bc67489af136a22ec63b88291f8e10dc117830d0512250412e87c09dc72fd451183c300d200b40158ee3234e47444e281310b9247228e8c011001e00344fc8985039246d621c8e9711b13b8e5fa8011001e00344fc8985063a1ecc3d8802b005e20043fe87550ee21de43bb876b12e6094c04c89e9036619bc2eb85dd092e12d426c8955051e27844a086df1dc546ae3bc877701312fd619891d113a127e64fc89cd066227445fa8a23236a46ac8e8c3fd082a27d43ff88010ef21ddc32a8098a36b01ac034880d07f146ae5fa89f9139a0cc44e891ab13b20044007800d0f9a1f3c63f8b770dba1c1c37d85e913aa25044f08973236a25e28e7d07919ff22141054bf597ea17944ea91ab13b21ec43e4895513c211cc008800f001a27e44e6837f12820e044bc804719fe1f1c19889d107fe01ac0368e5f13ca344c2bd91cf092e131c4798be323a21e8c36982f9063547463aa8771164a27d28e7c7b1239b1b448e5c6d70eea09325fac9f9139a0cc44e883ff0022003c006837f12820e044bc91ab13b22fd436e87c518fe1c1c37d89d513c225cc8dac04708e6397e33382391f8e22f46288d1716ca09a426586bd061a15ac72f4bf58f9627e44e6833113a20ffc008800f001a0c743d9880d1016261c4fa90c7187a46d24fcc011001e00344fc8987101a2fd28e4c069005a00ac0d3511f8cd619b459d4e69840e39a41a44bf597ea46ac4ec87cb0022003400785e912f227e44c3831d057227d4205901999e642525fac01123561ec4036802f17ea40626fcc473172e0d243d3911e97eb1c4c4ea91ab13b211cc006800f002227e44c3831d1bf246f44bc80dd0fba0f0c5fa85a8a37b17a48ddc3830f9d37e638989d52356276436e800d001e00444fc8987063a250410391bb129a22d46fc51bb840e11cc18e8b970f4e1f741e191bca36f08e413249f987b646ac4ec91b713c227e418e91baa36f46ac8db51c7840e1b8c5ce49f993f222bc4d091b49da719ac3368b3293f31ec44aa89e12356276418e8011001e003476980dd138a17a43e8838312820f6c4fc4ed3863a3b4a8e2c3811389069e09d8137034e072a80cd01913c1470e3bd87fea383025c21151bf835e18728dec34517ef2fdc2d051bb8022003c00686fb0e2a1c4c4b98941181a27528dcc47508da2cca8d6cc55235946de3d8801100da00bc80c51b58022003c0068c55126a0cc4675897aa3671aac4f051b19106266a8d7c55f0c3546b64e68331126946ae3d985e11e2546a60d48800a34f06ac0e551a581ee0d928d1c3c306d1468638984f6a33f0fbc1f8807497331f743ed83ef07e22e6267ec7dd0fb61a940c58cfca07b0fac81e519d8afe352a8cdc91911714666189843e9eef0c347bb519787fe2ada8cac31f1da5464e1dd82d707810bae17581db053d46463da80c1066e010a8c7c37522f21024420518d8f520d12598c201166124863408920a31719b41918918a31300ec59f917ca30f2cac441837506e619c40828107163d46161e89183868e2fdc2d15181835a044a8bfc6830d0a26028bec54d22f7068c58d517986ea0bc41bb517787b622bc365834d068a036406887a906461a643a5874d08d22cca8bac04f09e545ce350853aa2e31214865516f802a005c01f516d8e122faa321c643199945ae3b486d2a2d317642b18cd0a2cf0b643524bab89162eaa8b2c0a3013a132c52051638c861fa28b0c57f0bf9457e05e80faa2bb0b041cd515b81ba43e28accb6b068d0b060ea82c10541455e46389af0736) (q (ReplayFast.packedGroup 6 0x48a22e7c9c5063e26fc4dc8011001e00342f489850f7a426c4c48be316563d743f58c6b1fbd026603689f5081601a40e583db0fae350486b89a680db3d644e28069039601b42e7800d0022003c18f816b0f6a199404c85e90bc626144ec87bd13d246b204cc16b1eb2271403481cb00da173c3da8031005a16f44ec806d13d20034008800f063e1f7c4d08ceb0132261a2e7c02d0056170c2e781328fbf1994470409980da194c04c8069039620248d58f1b0ffe27441fe83c5110d01b67ac89c51b463c4c03481cb138201b491883c3242e23bc4f685e9100e350c40087df170e3dcc31748ef87b20f5c7ac89c51e26276418f833d005a00ac008800f001a00bc3db88ef0f7a0c34219898916560dd41b98103045e04cc09885e7070e275412a828d246a24bc2c99232a46b1ef44c98e751322345c4c58bf32136197431e84a0a467040c0b580110f6a17743638b7109693c4e2f18f1291df1edc7ac89c5063e0cf4016802b0f7a262c4c88989132626545f98d17165639d4414837506e610f408181c1026604c42f3838713aa095484d84a09067222410644a1937e26e4010810910b2217459f883311de15c4825846f08d601246c284c5047e153425052319b4601a40e58887245f0ff488e522d8a9a1aea443cf59138a0c7c016802b0022003c006888706ea040c09985e9130a1ef44ca90d790520972443c011001e0034460899505722fd212ec439038210dc7ac89c5063e0cf44dc802d005600440078021001a040c09981310bd2179c2f18387130a27544ec82550f7a426c4c58989021232345958859068a0dcc44382c703a6097486b820c9b4701a40e58f59138a0cf40358011001e00344c383fb242e368c2f48d5513093a0e59f88589b473d644e2831f005a00ac008800f001a472409981031b463a0c4c24da387b63d644e28011001e00341c1894119d60c7c4d089a7115e22ec41483451b460dc290bc16b00d60044007800d07fa0ffc49a83b9242e2012915ceb511ad48a60b587bd13da1f2c36387b4a44f0c6c3d0522585621cfa911c8291ad148861848428a43f0ac420f83c0a43b0f6c205831f135e26d490dc8af117620a41a2837304ae48661ed8436a1c3080c8704fc987b23f2212ec30d045e00ac01786dd04ba0a344e44c7398e610e26b4c3ff1ad1485e18180990f020ada90ac3bb126947be38187d09f6f11b440c4f598022003c0068fb7130a0cf408a8389063e00ac01781c90f7a26244c989951656320c4148f59130e48541b9843d045e0c34144894104b608e409289e501ba007c8f7892f1bee18dc31d8ecb13e94856006800f00223d644c38fb7130a0ff420589f51bee484e31b911d901220027acc011001e00347db89850f7a265441489931cea262c64681c9063e0f6c7ac83451b8a35e42038409039226fc4dc80211bee198c2a1911c9f6f0c7c008800f001a3edc4c3921324170f6c9055213a3c2007a7dbcfb723c2276418f9095078620343ee52118f9e48443e54fb782d601a4008800f001a0ff41ff840b126a27d440387ff1002192c32986551f6e026418183c0a4231c541c2520f8816431a906c3db063e482e06e9209868e481e4579205934233aa734c0dd1cd136760908d9d06ed37e610386ef1bf1480e8698b1aa403093436d51ff8eba21028fec6790d5547ee20e837523f306843f651f78162051a8fac41d020e0dd28f9c031005e47c638586aca3df00c4016862123db16342df48d1903a23428f3c415137e26e43de898917c62cac20c87eb18d642ba8f0c5e11e27162c78951d99bea0eea8c2c57f230947562ee85df0969474e3288614a30b03748c251b39bea0da28d6c883131127a6008800f001a15fc4f4508b87fa18dc4024f5b8806422a20cc4191eb546a621e8173086d43f62f385d69dc7080486949f987560ad24f4c64b125d255620e8b1a869f08241eb834482d727a44fa800d001e00440b5893508160d3c4ec89f9130a1ef44c58bf3066225ec5a587b1006200bc35589e1132639d44c48b2b17c60c744df89b9004207647ae87eb1fbe3d7c8ad80dd07b20f5c854416b8f6200c4017800d001e004435589e113f226143de89931cea26245f189e913ea0764006800f002227e44c287bd13122cac4f489f517c62c943aa8955080a1fb4320834f13b2262c5f98c89063a26fc4dc80211f8e05ac8578f5f078e0f245a790a90cda074c8208882869f0044007800d13f226141a789870f7a26245f189e9235227d21a7c7d513d20d3c4fc880e9daf106c7af87ea93d33b8c4c58c3d13d1288e158873893d30d3c006800f002220244c38ceb23590d3e77190fd13ea262c61e800d001e00441a7898713d21ffc3fe81b70022003c00686530132315478d8934869f288c4f490fd13ea1ffc3fe81b70c6e0044007800d13f226143d9806900da192c32980991e363b5c1a787df0c5e37dc78985e3138943f63d88031005e46cc51189e90022003c0068ee313122cac4aa8be31322345c4c58c3d063a26fc4dc91d508160dd41b991d9066227446748b2518d606847af8b1b103e25dc87e801f23a631544c350fd96563d7c1b989b90022003c010800d23c2250411c82310eca434c87e51e1937e26e4008800f0042003437f837d12e625e411f90d3230d47664f48a230022003c00689f912f60e1c8ec82850e2e) (ReplayFast.packedGroup 6 0x8dc85886bca38b065c08f51ab840a07f4599510f84020c8c1a44d059a0a1692886c0dd17f9435e8868b9ea08b1a043bf8a229eb320243ff4bfd8dde11cc5fe89cc9e270f5c104834c9bf319342eb49e1896a17724eac311040a0992238c04708e1274632287ec939b081c6fc87a9172d27263ab87ea937f11a4335869893732cec02484718932131a0eec2cb04d505ae0e08b4080d7482c3d58d4a80d3103c5a040318c2a159c39b402f8f02193c402402d832a065c3f6402b900a1e2c4004021987a235a007c2f1001d00460ee81d30689003e1728436801b00844f0800d23e62722006c011001a003c015897300d227340b5802d005e0da41e18239137d00ae01089e1006200bc8fe40218022003c006806b130a27543de89951052411421c802112fe00ac008800f001a179c8f5411b8656160c48c402193aa0044007800d00d626143de89951052411421b82cb0dd610e44c48b2b1322345c03489cd02d600b401789bf004211c4295874b0996261c12d8f5913920d9c4e8837d064e25e408d837480430044007800d00d6261482289bf13aa1ef44ca8829087210dc4dc8021003d26fe008800f001a01ac4c287bd13122cac4c58c3d13aa01a44e68fc7126a1f5c7ac89868043071c172816b005a00bc03489cd06ce01ac4df8021167e228c18982551e260e2a4dcc011001e003403589850dd627543de89951052411421c89891656262c5f98c89137e26e401084730b5216840b887ab0b061604820883906e6074c40c504580d227340b5802d005e468a7f1c1d306e5318e0e48df713eb198c2a1857293b3119c59949d580d227340b5802d005e468c008800f001a01ac4c28069139a0ffc49a8f59188e261a035c06b13ea01a44e6816b005a00bc1b4800d001e00447f1898707d22744193840b06ce0e044bc837f12820f0c01589bf137247842f289d913aa07240238dc711b2235c46a8863117623145f18123024a3f1c8fd839d18d61fb408280db046a318a7f1c40b002200340078069139a05ac016802f06ce0e044bc836907863f8a035c02b02d600b40178069139a0d9c3e3806b0022003c006904507fa0ffc49a87ff1e3620048d5876b056e06c41e05045802200340078069139a05ac016802f06ce0e044bc836907860ae44c38fe3839227b663a843893d30f0c6e2402b801a003c0088069139a00ac19389351eb2261c0b5802d005e27a44fa840b06ce0da41e187d71342269c63b88290f7a10e44f681c9238927a6006800f002201a44e6802b064e24d47ac89e9130d3d660b5802d005e368e1f4836893d30034008800f00d227340b5802d005e368c4d089a5134e31dc73a88290f7a27b41b3836907020f0c4bc81c9087219741fe89e89b4701a44e6816b005a00bc8d94bf588da1682015c069139a05ac0168011001e0034017802b07fe24d41b483c307d2261c3eb8069139a0034008800f005605ac016802f06ce102c4fa83fd1342269463b8e750f7a27b41c08979039219744f4c63713cb202c400402b80d227340b5802d0022003c006802f005622ec46088d9132a1ef44f4402b8022003c006802b11b231dc5fa802b06e601a44e6816b005a0044007800d005e0d9c1b4837f0786250411c89e50022003c0068c75130e350e4068c3498eb30ec46b49e993da0d9c1b48381078637144bc402b86ea040c03489cd02d600b40158011001e00340178369078610e40dd813323d527162bf85a2938308d41b9488787ae41122e7c3d7068a1286163843684bb092436c406d8ee22012034cf59138a0044007800d1e2627644e085e9130a1ef44ca882900d227441ff83c523ce35a487b89f50376221c4c3406980da024c19e806b00d212840d781b1034a097420589f5100220142e7880907f5173e0b5806b001e31d41dc425d8022003c0068f59138a27042f4898500da043c78989d921360cf4016802b02620e1c12a831f0f7a262c6468fc9132a20a44c98e7513122cac4c88d1717e6179c4ea818f06ea09741b944a19eb227140368f1313b227044f484210b9e27d212ec25d07ae12824f4c06d067a05ac035806907760f0c1fd89e9081627d432a911c93d33d644e2831f0022003c00689c10bd226143de89951052262459589e906ea06ec12e49c19eb22714036810f012601a4016802b0022003c00681330376469c0d481a5138227d44028da31ad2350c49a4da380da3d644e2810f005600b409981a900d2469c4e089f5100220140068011001e069404988d911ae31dc61e8d4313a2399c4c3880717e9350e0b5806b001e0f0463ac76b056d27a60b58011001e003421c8d69078648524e0cf59138a01b40878f1313b20034008800f00d200ac0168133234e175c2c9892f0afa06ec0c7831f13720084205863b19d226bc4d689b5115e22ec470891710523f241ba837303be17ec8b08d69089e02dc7f1814691df20a463a47df8bc6443a036cf59138a0044007800d00da3c4c00f45cf88163d642e740998dfe1b4a036c06d13ea102c7ac85cf001a003c0088099130e01b44fa840b00d2072c7ac89c5063e00b4015813302060dd445c88bb118226bc4ca87ed0fd618dc31d892f0b262fd46448f59138a47244fa831f02d60044007800d07061ed42ea89410cca125c48c87df1302338434089e112e6081c371904117391f7e3ab89e5101a)))) (q (q (ReplayFast.packedGroup 6 0x3b1451987bd1ab2262c5238c3d0bbe12d42ee87d7017a03141e185bf077e1a7c51f83691cce42026acc57f1ada296c33c8a530f62199405580a90f7a38344c58991019e03745f98c3d16ca28ec2d087d70a5a0f0c16883690d3a08843cf8a370eaa1b9c33986bb08863662456c8231ada296c04480870116293c6a686810d121a1c529892b1b6e262c5f98c8d1ab242044568a471d8a28cc06e89c51fde392451f832107a20d1a762c7af0bce04344f048ad811602240438d59210201946a68689045622b4343892b10461ebc2df80bd1acf1a1c34087af23a922b65278d6d14b635343408a531b6e26445b2898b19121f544568665015602a4052806708ca49dc34c84e5040e28dc6b3879e9ab3293c6b68a5b1a9a1a045298db713162fcc343868912561f5445687af00ce35646ec85bf1c9f177c93b4dd98d0e1a244958a4f1ada296c3408a531b6e262c5f98d59187a1ec40328067148e4a3c6ec8227236537666b68a5b1b6e262c5f98d59187a1ec46ec81f9236539263d78b589bb335b452d8db713222d944c58c890cca02ac05480a5172e290c38b84f11c921e7a6acc8230f5e0224043808b019e02fc0788617148e27147f74d5184a60a22456ca4f1ada296c36e86df14a635444078d58904735b452d88ad1486376437286eb1045379e33c867b1d8922b672788ad015602a4044808b1bce293c33c87092511379e7278de69dc3262c4c4891717c617ec39087e89c9f35b452d86810cf6294c52786df1bb322b45318d6d14b635de31b8ea4915b35dc6ec8e4f0ff222b452986810cf23532456cd6d14b612dc36e86370d5e1ee46fb898b146630f462a8a3f0fae35b43d880a7014a022403283c307b63d0c1dd83b914761c6c770837d017e22b40984e4f9aee1b746b68a5b015602a404480650f421dac3fd8a570f72262c61e87d70e820f0c5278f4318aa28fa6eccd6d14b637646bb8a430e12293c36e86370f5e4a0452385b90bda393a940c6370112021c045874d2502192c7f750c3a18615ca940cd6d14b61ee44c98e750cb6262c48b8c77013626f42bf8ee91d1a17ec2968b3f0a7e49fe48585729bb311642328d6d14b61ebc33280671bb2293c947848f1aee1b7437e871709ca294c51b85bb1b6e262c64486990e82081c52b8a3b0d1203c44954dd98d3635de05580a90f3e1fd43d24d6d9ada293c33d86790e0e02ac054808901161e7c3d2880b0f1135b693f85e124fe291c6b68dd914ae263c6bb4dd99bb249fc3e180ab01521e846ec8715146e49fc3e184732522294c2d5866513ee026c4de87550ed61cbc53187db14be35243a687e9250226bc40885e90b52410c06d8a329bb349fc05580a90bd228cc6ec879f0b561d543b5872f14c635240e48ca2a4ff1ebc2d5928b148e16e493f80ab01520224045880b2526293c33c867b0d364a22949c0670f5e16ac9458a470b721164346848f0e2649fc405880d14be16ec3d780ab0152021c04587410f3e295c3978689125602fc05e861b0cae175a945d27f0b561ebc05580a50116019c2ce928b149e4a3c406880b2342297c531928d25261d0452b86890d0e24ac25a85d9021a2d0c51952958392327a949ca4f25231a0437d8dd8a51f1164249528d8f5e0224043808b00ce18dc2ea85d70c76352422e8fef0a3a185c34480c5125535263d78d48a51719ec33c927f015602a4044808b10161c1c944c7890f3d4a1e0af861aa50b094c14652839c26388293fd27f14c61f2c33280ab015230d452987a10eaa102c750c9531d414a064a28b9b1d4149fe3e585ab0e0e293c6f0927d8fb6297a6f0c0ab01521d046f0527b8ed6295a93cc863019e049293bc459091d49d62d587da9abf02ac0548d5e9d7b3af452f5273865208c48f1527181ee16ea937c6990f520d22795c3e91e55397658a8e5ca4db2adc74e8ab0a4d70624694801b01f9448e891839aa4d30cc41b1926787ca0f9c03a5265883e1e0c40252638e062fc2930c37f0702014292fd161122a26ca92cc58b24b1497633f86aaa4b7166c326815b0c2d49662f085b8a0a3161482852578662469292ac4ab177e436436c8f91021a1a14020525387d61f72928c57f162d463636588af231a1a62927c6ff04921b4a926d04b0cb619742b781731681492e66c8bbf036a044a919c333066a48ca924c7eb18d600b41748b1aa48f304455a524582360ca440c524380c225b43a751af8b1a46bc69d52419466005400b801312f148fe18f83729733139469440c386ce030c6e0400d801a2e6281ec00d2079467e006919ea2df00348b74cfd801a33f28c8c00d2321401e0069006996f003465b5039801a40e2047c00d011d0236006808c807f003401f4091801a0242020c00d00813e8e0068fa2808700340214a1f801a287a77cc00d1df137060068dc091f3003447c4b47801a2d1a03ac00d00e9435606e81c9221e049486a882f009948f60c5817f077948ee2f680faa47317b40995233801a1ecc91952378a62146a4fcc2d713f148d6186828ca46717847d1523182fa0582630c63b18c148a616a82b4a42f0c7c780cf010f7545ee2a1917aa42b1a043bd86daa3e711cc4bf51eb86ca0da41bf8226966311d42368b30a3cf1884805c58d20151b56006804100861b7436f89730d021da436a51e18cce46ac8e4902d163609941658b3ea393) (ReplayFast.packedGroup 6 0x1afc194832b0206126409c88191466041c4224ea18df63a845294e57861e21026b6c5931ad927763aa87690fd6294c4d786670dc64a0a41ac0ab015220d43aa89dd14b61c543cf4e2d8152029414981e5052127760438089011620d43aa87bd13122f8c8938fef0b562774529875714ae164c04380890116449c7f781010e6e1ce428c8e271766185a713c08700c6389c00c82b302c1389e04480651256057c15a4b5f88b612d24eec0ab0152343a41ac8351dd6296a41ac40b0fd61c5420580a9014a02244d789b31cea27745af8a3b06fe0a4c1488213106a094a5afc8bb115e16ac05480a5063e48fc72b822f148e0a345af8efa93bb22ec38a840b0112021c04586370c763fbc7139081063e395c1ba89dd148d389e2c985ab1ad920d638a868d1c5a20d45238e5714762fc42f48e269caf22ec45780a9014a0c7c91f822f051a0a440fc83831c4a28ca6a8c5e30bad20d62d580a9014a0224032806724b2162c2f08efb091e007422985d9106a395c3e8822b0e0635428f3c0c10f6930be6178312a3ab057c69d51b38116019c2c685910b1e146c5c6892a9f6b00640b04f8987be1f5a7a4c46f0b413d0e0678e0c9db748746744ecf814e0294031813b027202f407f4ec59d4617ea731d1dd08f1393e2cc87b496b3166c5ac495593ee026c20689549be3086c1b44ded881a379e3b187ea886b146421a493780c224da6b6c1010c2e1ed41988eda9acf14647674d598f66165c07e83689a8f0f7421b4bd986620da25c1c5190c29208e06e8a32886b074449541018202351c5278b831ada296c033928f086a37b45ec8a530d02295c4118a5f0b5627dc04d89bd0f8226244c98be31cea1d0c3a28dc314c6416c3f687e91aba103420791fe970710d45ec8a531046297c2d58637251a37c221acd591466351c5ec8a530d022e0c52784350202291c6b68a5b0f5e19943de898b191242ec52186eb172d2e0e5ec8a53021a2e0a6accbd914a6019c6a38101251e35b405580a5022a17cc25586fd09e12f666b68a5b1ace351c52786df0f7235644c98e7520b62f6452185e71c4d2f666a38a4f1ada296c36f8101148e359c3dc89931cea262c6448d591046199404d89bd172e412c21a82cf17b1359e6a38a4f1ada296c36f86af1046297c2d587af0112021c04587b913122cac6f38de30bb2040c3f08e4f21020c7c1ba840b1acd393e4118a5f07d228fc724c327104d379e6b68a5b0202351c52786df0f7226445b28067251e199405580a509ee13bc24b8e630d7d37660df865c9ab318dc6a38a4f1ada296c36f86af0202291c3d7866501161ee44c58c891ab2290c5cb8de31bb217526f1c45d0969376635781011a8e293c6b6808b086a17cc34486871d8a24aa6accd591a8e293c6b68a5b0dbe040452387b9132a20a44c88b6513162fcc31b87af0cca27dc04d89bd059e376435d86bd092e15340e985d50bce28cc6f18241169d37666a38a4f1ada296c36f87b9132a20a46ec4d599a8e293c6b68a5b0dbe1ee44ca882913222d9431b87af0cca379c35f86bd092e35642ea4de79a8e19946b68a5b149e1b7c0808a4717b611b425b87b9132a20a44c88b6513ee026c6ec86bb0a9a127c4768de3048221126f1c82314be16ac3f083c30346065c21c4dd99046297c2d58d59251a359a6acc82314be16ac3f083c30bce28cc6e18a630fce37125ecc0610e3a25b43a847a3859610da080cd6d14b6351c527882314be16ac3d78089010e022c08084591ab216ec06787a30d021a24529892b0dbe03c484087bb131632343f083c31bd11e8e52b8bd91a8e293c6b68a5b00ce040493b8d590156029427a84ab14a61b7c24b8baf1a8e293c6b68a5b0dbe208c52f8665015602a460386bb14c61d5440487a297b31ebc6a385ab1ab216ec033810124ee35b452d86dd09a22ed42ea80bd0e2e28dc5ec8d59020211946a38a4f1046297c2d58665010e022c34c82070fc2370c51d865707d23e226b3cdc314c535660338d471c9e04060458d470b561ebc2df8a4f0b7204043448687125602f46b38d591a8e293c4118a5f0b561ebc2df85b90202378c7da4d599046297c6a385ab0f5e16fc52785b902021a24343892b01d628cc6b68a5b0116022404380f121021a045298db7132a20a44c58c8d017e1ec430d873523ce1f8419083c3147e0f046a6c3fd1b8935264c887bc9a8f351c4d785ab00ce022c33d867d0a3a208c52f8dc314c635246f387e89a8f35b452d8c771b6a31dc6b68a5b0f7219e433d882314be02ac0548089011632fc94448238b56208a456c15f077d208e3d788ad1a8e291c2dc88231bb2293c22c8d4d0e82295c3448d589bb31ebc2dc8459011619e487284b51d29351e6a688ad10461ebc6a3867d0cfe356649580bd0bad340e68189c49a8f22b42ce8d4d019e35b452d8067149e4a3c6f68d471ada296c6a68823115a019c2ce928f149e37b43d78089010e022c2bf8fef0e82185c52b8dd91e9135366b68a5b180a208c45687af0baa11742eb8e49146616ec5238089010e022c5f98d4d1256031430b8fef0afe35642d08d4b149e1d043498a3b1bb2295a724c823014e22b43d780a5026604342ea845d1256353633f86891a99366642880e0915b021c044808b0f5e208c03388ad0cf619f428e86151fde35b452d86790cfe24ac03282b70f62)) (q (ReplayFast.packedGroup 6 0x293c45b8a570e921d1c40e88530b56296c51d8d75146e040438386a504360d6425b808900ce011c0928123015e03942ce824d1ee212322d5cd8d015602a43db85ab0dba353c40787a48b57363452f87b9131630f44c48b2b00ce12dc1ac845700ca293c08080ab01520224043808b0f6a0c742d5879f0e161bcc51b8a5304720dcc1ff8a3f06624a7a2d5ce270202019c25b835908ae1ee44c587b5063a26445b285ab00ca293c044808701161d543b88e610ed6294c66886bd1d0e24646fd878b0fea1a942ee861503d2031c7f7892b0afe120c5234dfb80ca293c05580a90f4a1c2c6fd4e279b1a1ee44c48be30f6e02ac0548a63101e3bc26a7c0ab01521b743728d4e9b1b3bdc0328a4f1d32296c1ac84b702020224043808b00ce36343dc898917c64a942d587e107d228fc7ce8b250c6e18ec3aa8fef08ae185430b8e8708aa389a952c065149e3a6452d8d8d0f7226245958089010e022c84092a50e161bcc51b8a53254f102c11c923e88af115c2c5848ca54b01945278e9914b6363408086a503f216ac9404d8d80ca293c74c8a5b015602a436e8d8ca5470cdc3da529f99d642026c0c1c11b01252e032894a9b2f162c3da4cf18fae1974168802d24992e562e287ca86b30d640328a4f02021a8a1acc065149e1c1c52d86f314a61c2c51b86dd253e28ec678823900ca293c08086ab0436365c1ac81030f7e26245958b9506ed0d660328a4f02021aac10d8d97014e02943da835906a204c2678c065149e040435581f914b628cc0238cf0a543006407d529f80ca293c3838a5b0dba1bcc52987bf13122cac3858a3704720c7c4c88b651316478c531929f0eaa398435e529f815602a43d088091d6a297a629c04718a6389294ecd970f694a6e0328a4f0152029410a81ef05194a663878de0a4fb102c5c78ce89aeb0194527870f015202946ba527b8c7e333293ac0f720870df41b34ebd8bc603ea6bac2211ae937862f78d6787061f4265fc40b247d27de16682c904c923460f7824c906b16ac09280cf1df501962d580651ace49f2032c065106a202c531481783ce089a032c83514c637844048064886b23441f1406594b6410c52f8cbf0f82262c93a8de10e9a1d2c3a08a5702023af471a8a5b197e1f044c58435187a1e2c39c868d00ca1f5c62a83c3147e0acc198822706d110d661e8bf3102e28cc4fb809b0112021c4de808b019e03dc0748a471f12168c4e28d5d20f210d47f75275987a2fcc64488171466410c52f8ebd197e1bfc38b837d14a6290c33387d718aa0f0c51f9257148e2e5c23981f90b5246ce067836aa087297c0448087011642041ed8cbf1886296a75ec83514c602ac054874124f61e7a65fca5b106a298c36e86df197e3af45294de1a4ea3782686c0f706d12f562c98bd4902f3434529883514c6410c52f8de11016296c36f87b9132a20a440b8a3f18c70ffc87f481798c620d45319043102e34345298de11016296c36f8101236628ec94bc58b1d3d46ce52f83db242d378652f8d67906a37845314817906a298c40b876b18c6040404480650116019c39c8737236628ec6b3851b003a3e4c19882b49acf04042c68d66a36720d4531904314be37844058a5b0d2a1ee44ca8829131630f43a5874d0392026c4de820707b63d848d95293887210fc1738312a36710e421f8b3f05ce228c1894817902e410e41a8ef79dee298a631c5ab106a298c6e1883514c6297c631880b1bc1318e5238d0d14a6045441a8a630202026c4de808b14b636dc4c5899317e630f473a874114ae1dac3a6874b0e6e37dc31b8f89167e242c63184b708e62d7c2f985a10afa17526cbc5970b2a24aa6afc3fd06f134366868a43106a298c05580a90ee21bf43cf4d0f863e0dda686c83514c602ac05487711a1a343c51b4d0da526357c41a8a631b2e296c3e0899319062644628898b187a2fcc64481c91012297c3b88d0d008e27540928267040e28ec8218a4718aa1d0451f8a57066246cc5a8504393ee026c4de80db2085357e41a8d5f14c54a4e41a8a630dd6365c52d4d0d906a298c080822f25261b746865293a526290c1178101252e1b6c36984970dfe1bec51b8a5b046208d402387bf1322264c68b8c830992131c2b784691fb227dc04d89bd020e041458e5297906a1dc45315293820220d4531822f174b1dc45d252918ec64a363f582f1123d3ace75987b8a5171d2c5a04c8786ee321c1335289803603ea875ce590fd53b1e2f790e29d4311d47464e3785960b4421f4e338a56198a6b6c63f21d5247e33386bc906b20d451b8d6d13ba294c48f8a5b1c6e36c24eec40b0cce1b8c11c89530d79247e4ee80ab0152247a6b6c9dd106a28dc6b689af18ee36c452d880d1d8d389e71387389adb3a8452989dd0eaa38cc52d8835146e1bb44ee85ab0112021c0458d6d2102081c940cdcf242d35b604380890116449c7f78ce90c6e35b2750c0870112022c8938fef13ba1d5441a8a3708161f9421481010eae08e452b8ec7101a1cdc39c8a5b0a321ef47138989165648fc7e38a3b18b628fa4eec835146e102c3f280ab01520224043808b14be1d0452b89dd0f3e1e8436e880f0f8616ac37d87c50e26294c521866704723a843b08763250226bc8938ce91fde18dc2c9861516be1752940c40b13ee029c052809b137a22ec70991e306f2) (q (ReplayFast.packedGroup 6 0x36ca98bc3ff07350abe1578014a62b0c9c1cd53138f66085c1f78368a6134c4c1f783f126114c4e3d983690b5e1f82988c3bf035e058a987c7e1261b0fb41f58074a61713f45a053098f5e32da983c7af0e714c164048dc326071f74980c3eb1df14bfe1b18c4b06d134fe3f58c6b1a7d1e8e16887a289430b3425052fd935a231477652fb82c601d40d783eb25f30a9c1dc52f7876a4aca97ac76d0ede004a979d2f30d0e1a244a052f38e6e1cf4181876d22054bc69788a870dce2b8a978c6df0dda2a22930cae90dda2a3a031c06324c149a60319268801b018c006503d80c640f28cfc063233d33f60318cfc996f018c65b503980c640e200ac0630029004e0318012802f018c00b4fc180c63f0277cc0631df123e603188f880a3018c028405380c6014a5c3c063170d01d60318074a5df16042c18b1ea5db0d141a4869902ea14b441c52eb80c601940098017002a010c36c52e980c6188c30f8074a5cf1ecc2c7859106ce084c01f418381ee060c0c291a50f6616ea09fc839027e2112115c2dd04554b9633e867f13092276031801711393b76031864f0ca23b726e8cd851ba22cfa971cb9b16564abc970c7a906ed4b7e33f8679049d4b762058374a4cf018c93352db85ba4b660c583f8a5af196c82d90c2a5ab1ec43d78b730cfa2502969c5d50bba179c08952d180c6166403a88f90a1a1852881c063002e440a967c561259b164c30e8bd50c2a4b2e0bf8dfaa5934b1c2eb858b0b2e03f2963c0bd02254b1620f83b9060620127b3c1b71ecd32ae6559108929b126c2b784c8912b08e43718667040e1a644a2894d1656225445a837304ca10b41a252c38f621b5c7c8830704994b0670a891ea57f187c30d52bd8e7a1cdc18182b4a577018c00a8013002e24d295ac737256a1cea95cc84f10b14ade3b587370e761ffc95ac68925670c0415a52b180c618948cf87dca55f08e437486bea55b157422d851aa557007428a82b6a5530ce419b897aa54b1e1c4024dfb835a37ea94ec6f30da54a6e375847309854a160ba8b3ea49f055c1df524585561ce2914c2fb0f3d47de25385d4a3571d5c54f4a5f8e2e297a8c2c0eb021a04d2445c88b110946065298918a2ff18042fd819d23ed45f63bb87fca2f70c543d0516f845e247a867c32723594156088808ca05b06cc066500d8f36401e2aa911286f71054193837a8217042c0464fc380062a4a7d5c2d3063502ee05d81469f3b24644d687f299db33b46744f718eae27722a5cbe311be1fb43f485fb05ea152c69f4ef78e822a6a778c741153d3b3e1938a929d3314cc28e4e61955a081c53f4e5b8366108a716c61d0c2a05fc0b04e2780de18d26fdc0c502c136365338c631525362e031801322dd35d61038e4c9ab32a740358a72966b16041008b349a9f0ab41dc4d1f87ee187430a817f0a7218d2664c1c91a3e352a498c0dd126132760c383fa980f0c0439c4bbd8ca61e043fe4b5f80c6005400b8013130d2cc627984f50a6a124a58cc2fb0521298e9058a6494bf013c1484a5b860e0196031806482330cf408c4a578b163562318c06302f601d2316c62d00e218c2529c7a92489273637789cc949f009c8d54a47804e2cc208cc7e50231290e01c902c94670c848c249f98b1e3f0a4c7c9e320a925562b38faa929319bc603492b8eea493a45bc0a322f520d601d917c84971a1412548238d1225222e8c67d2019040617f90ce815715745af40a983e627e2053c1e724510296062918081171a048bf408980c60054009801712e5021e0318013002e005450f406780c63272032c015200d018e0338a4300ca293c38480671486018c45b8a470bce20d44c78a3301160224043908114b61ef44c58c8d063e0194527810101ba38940fc86a908ca3322031c067148602ac05284f50956263c0328a4f00ce290c5de80ab014a13dc23288230116022404388352102296c3de898b191a11f427a831f0152029c03189550712174409980cf01fe0d2400c81f925091746080810d0ba224ac94d87b49047022c0448087106a420452d8a470f7a262c1c38cc91d9e208a51fc869124d263e51f898f14bd28fe0458089010e20d48408065149e040451dc3db0d4a07e451bcb191c9926f623286ac92ab0194527806714861c4405480a501120a44716825292970ff43f548678f56478a41ac065149e019c5218101106a1a8c352847d0436219c94e48b780ca293c0338a4302022c1241ac065149e019c3848a428feb006410d8dc08b5718ec32e40678b56296c0808065149e1c1c35281f91b1a297c0448087011622dc4d788af00ce42041acc3db1c99019e41a8a470b56296c6ba8a37116e26bc7098811135a1fd405480ab00ca293c383879f0eaa0d6423285a100ce1e9c7108a52906b16ac52d8d75146e22dc4d788631cb628cc0e4804710691fd645b87f5135922de2d58a5b1296202c53180a90156019452787071b151fd62d58a5b1b1a297c61e8ceb147635d451b86e900ce294a04dc24d0dad019e6c68a5f00ca293c45b8a570e921d1c2d58a5b1296202c5318c3d19d602a405587070f3e1d5404d89bd0fae0f7c59f87f514660724033885f10c62f8c49e87eb1ada25523fac5ab14b6363452f8c3d19d628ec62a8a3f06621f5c1e18bf306b2119472d8381148e36ac1b24067813626f46c68a5f00ca) (ReplayFast.packedGroup 6 0x4ef61fb9405045a50a49de842b07ee5014a1c8a27285a18629dec3f7280a10ac1fb9439144e4ef2a1cc64f0c2a50de2cc859b01214ef69de9435802e004ca19cfb916bd50c63a08966944f005c0098a27092548c691887e0a85f05f46fd542d8ff21f6aa14c3f7045a5064a148614a85702fc9fe542985f60c24a0987a1284b1fe421254198b32166c0475417956a2a8c4fd8a8ea827138429a8494a35f2f6ca0847c580e201cc1fc422da35e08b4a0f8015282e504ca0c87c4a82719fc35094128f8b505c8d7822d283e005420f939107521f842c68e870c2a18dc19b82fb06120ff42329425276e1f1436e87151f1d4fc61ed8a9a9f1f4f147cf87ed282226bc36593f08f8b00743e28f8ea84f085c16f4f8f8e261e8429a848e8f8b1f147c75425a82e08b49c883a90fc216348d78e870c2a507c00a841f28470ff4a10c6dd2775505e8d7822d283e005418083090b1a505c33f848909161ce47438615002a109417d83090ff215ec3d0541f836e06bc69d541da0564462a0dc74115d94f969f28af4a82f505ca0cc689180d505e049822d0b1a007400c939102c24ff40389403a7f2123a116d1af003a500c116867f0d42504c00a815d036e18647438511282b1c242465413866e0c1415681f6a7c7107c2108014845b500c8d7801d08ca124c1fb849100e613449f18713036e005420f82ad00ce0cdca098cc5282a07dc38b822ca82b1ebc3f083a90c35504e36e83fd10464eea9f1c823066e0ff49d886190c2a05741da87af002a019c184841f03ee092c0fc871327c550465438ae315ca272470a8e9ca81336c45485403a35e500c3849408980f0c24603540f95222bcc5978afca81346bca0184e1003a124c1fb940500e25024212540d8e822be29f1c6dd27c5502e3f693d4a81300640b08619002a501e17d83090ff21e82a01c01d0922123433f86a100e214c4a019405836e06bc30c54038032005403381610602186c3d981f6a8032ad49ffcaad0e822ac29fec17b02c14fee0018ab4a7f313942dd53f78db607bc3da51afa35e4fd604b80950845341668287b8a7e719bc35e53df959e19bc56653bd8c9e18629ddc63727dd46be04b8337277646bc1da93df0cfe1a8438586f327794f7e9dd858d003a4f7c389848f0a62192430a53f1a7864fb634c8741153e081c54553dfa77646bc1d487e107fa1b749ef93ed0c6e157c41193efa7aa3b249f453eda776163430a850927d94f8e9ea93e327d14fb600e91f7091d4fae9028a9ea7d32bd49f3cae727cb1d0457d53e3a7861eec4c5898919122f8c34c93e10fd54f669e193d927c22f6c876d0ed15e94f86572875715c54f7e2c6801d0c9e4eb4284855d091e4f6e27285d4a7774eec9ed53dd95fa3a3456a53db803a0fdc9d693c0a7a34f4455253d98fd626bc3658c770d324f5e3dc8ae6a7ab3e7c57f53ad8c9e1ddc9d653d397b62baa9e8cafd15222bac9e7c20717b54f3618d93cb901e1e829e4c2391d814f1e1bf8362a78b2ba45788a8f1546225618f8894a7873a24572866f15c54f0604b93bf812a10a29dec25103ed4eee33f93b9866e3b529dbc6850f694ed61b1836906fa03f29d9c66917b54ec630c83a90fc14ebe18f8b2ea75b18542c68493092214d42688568a757137c9d4c53509194e9e0ab8187077d4e969a7808900262d7c44e896711a624a401986df0f72262c4c88989187a2d945f187d718d63d74948874b05a22d029d1c0750a221cda927d267249d4e860d981ad07814e7e1828428a73b188c77d4baf8dbe2ebc48f4b838b322e0a4d5c41113554e6e3d786790bb2175c2b18de2837f06fc32e81a102454e6611b93978eb61af29a7c015269d4e562398c8917e61d0c59acb97169616a459a85a09b470cc46d15393863a0c9c1b483e9156d4e462c691af1d0e186a9c7d32906d143e62df80cf21f14e363b6876f1b154e2e3d0879b05ee0b4c385831aa713057469d538785521cf2197c32f11054e163bd8804a7071ed4199833500854e06067813aa6ff1ec41b3537d84421be4352537b8b16178c93853798bc64dcc07b85bb0a723be48cf9377843a0daa9bac5d50bae12cc0878d8aa6e703dc3ef5371821a17729b7c6790df21b4a7fdc1411ff54cce2559332a6db4d5c36852558dfa49529b5c80926354da60ae8088a6cf120c33e86a2a3ef177c8fb536591524a4a9b1c1c907b64a4a9b0c5bd162603ea9afc1f921ad4d76569935b9e722b2a9acc017095a4cba04cc77101314d5e2588042a6ab0f6c21c535394b61b5a9a8c4b10db54d3e009801713054d3659d846701c94d2e25081dc9727070c5c953498b2e16544c153478efe1df46c553458ee61dd46c55343861a1e829a0c88910714cfe3a08ae2a67b146495e533b896212cc0098042a6734bac04386c70f5e177263ac3cb18ea43fa99bc6850d0600fa642c7411581048602387c1190a048299ac04717614cce38286d8a663088c355532f9f8216542ee532d8ede0c5c3cf532b9942197a994c3350666260a8ffc75f23fd4c9e3cb82dea64b15fc706488b9116185a991c58d1a76222e30a81570a2201d2121c3db001e10dc1a285cf04ae090c445820ca64316642cd8972992f325c1a2531f8bc23a527b2c3eb1ec94c762f58713129d4c6e3ee87db0c52467a98cc3a3073e0cb419783d507a62cca760c7571d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e48a485930856192c9ed442b8c3208b4a2681b70c0a3bfc215544d8b2608b429c914927b74f6c2c98539092a39cc31185b116ad3bf61848efc8c3318642124b578bb637ec30e4619845a18643108b570c9e50ec32787fb0ff206dc77e941f96be3ee600b801500263ee2a03c6650db64f0a5abc6190b1a08b45ab801b277711545134b578c321634947822d0a72123c5ab8422a51f02540d78cbb9d0e18725abc22d0c32188c2c6809701263a1c30e81610dfa032a30cc22d0a720fdc68a928f0036166430786190c3a10942cc801d00361fe43ee919f1ced18661168539092a3454a0983f707fa1b7430c8b570e264eea5abc22d1a2a16641fb801b144f183c30e46198036183c2cc861d036e1fe43fd864f1dfa005a307c17f035e0582116c3fd0dba08b465d8a2716ae1a6c603860f0906507ca26861928b60244a03544d8b1a18643fd873907621ed230cc58d1a760ecc670460f99762d5c34d8c07144e08b41fe86dd0c1e18640db945b289a1c3423e9460a89b18640db8a2719762d5c34d8c070c1e08b41fe86dd28a2519c2b38017280f1c1ca34461999762d5c5138619280b1c24a28460f96ae1a6c5138cbb280a1feca3387390c1e0ec46705405944e32ec1168b8316b2500e01f93d180862f525f4d26706d12d5e9e89405283e289c5ab8be928b632ec11683fd0dba500c23d87131306024431b945ca807507ca2d858d07fa39cca338567002e5134a3453d18c962d5a5f4cb570c6e50142c68a27197608b41fe84650612107c1808c07208a501ca3386650f62057c2888e73077e139493385bb01de01d41f587130dba1c5c9e28be915fa2a8476d8a8c97d31eec4c48be30fda4f425abd405283e16345138cbb045a0ff42328b8316b24c8c69d8615011e259c04882ab075239cc27284e128da2fa439c86650e262274a01946b16ae35225f4c983011e02441fe86dd0eaa1c4c5f4889ca8db08b465d8a2716b22e0c0478091283e34ec1d4804326460aac020858d0c2a119436e92150112199ca31872f0ffa51ac5ab89910f7631c44c2546b8dba1a640fc9326a8c71dac39c5405944e32ec11683fd07ee50149438619280e519c3fd8567002e18dc36e84910e26518aa33c7370e761ebc1da861aa80f0c2458a808e8c33185430c87af076a1cf2513ca27280e507c65d869b180e519c215546980265182a33d407283e32ec513869b180e08b4a3389550ff21fec39c943b056a0b4c3d05467980e34ec7bf816100de4acc39c876b0855501e65d8a270d36301c11686dd280e06dc4aa80171cba1c340db8013002e18dc1fe864b28c5501e65d8a270d3608b45c187091cb93dfe2cd8f7f00254ec60d7808d0b36185a72ed45127621232513d407045a32ec513941f1cba10aaa2ecec9113939761168cbb144e507ca03858d164e005c009896700ce010c90a80890cce0ff423294590ff61fe4a1d8e5d09ca500c3898984a807005c00986dd17b61ee44ca88290f421c5c1868941040e42049388daf12f1397672e9403091d51662c686150c2e39cca1593f8a80f08b465d8a27283e16341848eff1cba139427085bb285634eca038424944f0fdca028eff144e50dc30a89550ace4a3ca01c0732569289e1fb8a27002e186c24987af276301cc95e4eff86123f1495a4cbb845a32ec35094031dfe5174a2c87db0fc20fac1f680750a624ec43fc8428a8b332ec77f869b28b21634a209390a8c3260c31b9460a8b332ec3839458a8cb38544e45459845a32ec3508eff28ba5162a31c9851d92260aa30c7ed1a3a2612a2fcb59284a1852a2cc6dd0d1a1a84a2c94030851517604b830105f6506474392870c36023c1d4815709024702a2dc0130abe4a1e2cd9286a8b3192c20f940307fa11945ac94252872185430c801716be22742be87b30752007c4c087b9131626244ca8d05191a2cac41480cf06d2420418f83db247e25f4121c0110485515e77d85e1017a1762409c3351025515657b8af11d3a2a3aa29c5dd0baa17a4052526d955e49b453f54518a6211542464eff9dfe10928e0c2df00e9270e8608a789097212c4e14effa3821feca01864f28761fe477f54218afa16642cd801f1d1a2612a01c0951d0e5012882d105131537fe1908dfea77b000c55b4c39987235125e2cbc5139d470611691c10b32166ca0c808d0845470630b8615035e47047434cbba77a1634a01822d2722057ca1286150c6e0ea43f08157076a507c1fe846528a210a4910939f05f6023c229847f08b201d416f94210db607e436e871527aa4f0c3f68cbb2821514620f9439289f005ca19544d8bc23e8aa12ce8708aa0242a01d3bd283e1634a0193910fb650ac58084e51ce6509430a544ba4e216ec96380f126ae1762a24ce61152546ae8d58a9ca83b50746745447a67e2bb2a01d4030849511657b875715e150d6a1d87a10f86203aa01d3bd045a4e440d794030c9e1fec3fc943b1dfa50d2a1ec37d06c950ee27085350af5500e9de9391035e50ac2c686150a621154a0153bda77a0fdca1e93b10fb61fe4a1d94050851510e5758af90cd24f42a1ec22d277a50eca1e83f70e2612442cc84590c3651061d987b4a87b50f41fe86dd27760fdc5ac86150b3250fe7dc8986a87b0fdca029439286950ee9de83f7045a506430d815f076650a4047542d917635baa14c4590f69) (ReplayFast.packedGroup 6 0x530e049849300e64f32a2cc0cb29a21bf4a2c87550ede4bd43b680152206022444e896704722ebaa2cc0cb29a21bf4a51912909a2139411686dd29be12142dd945929a618dc28b94d529ae1a2439a94c32996093c03a83150615537e24983f700e2186c6fd85d8a9bb000c5598e55156d531e23286dd298e18dca6a94db80062acc5568a7f28922abc3dd8b6d96da4422a6bc73929aa0abca6b82a529b3532c5af54d780ea0ad4077808ea9ab03e40788075211e260c49a8fe11309534e30a86c90c355346739871b299f1da470554cd845a00aaa65c01322064aec44e908112ce0f2c5d454c99d9e1f044c5898919122cac4138aad14fe51248848aaea98f185ca2c8631017e5316847808ca947528c27284d11ee546d60e483cb07fe46d2a61c071092616ec07c80ef1d9e53064b98941126a2614a5cc3ff165d528e32594b09d9f0c7c76740cb8b26032a882c7892799032ea518cbb2972032c272910509260fdc30d80711f421bf46fe80c90f6952fe53089f3145a2bac55b8afd15e62a4456a832704721efc4c589911312322448c8b6516561a642c08da7123e0dcc0fe8d850a9e26aa882d39116021b260d8942a8197528c65d94b90c6e1b2436e8e73091e186c03887e1027a3e841e191050dfe032a882d10519d226bc4d68c77118a1f047768ab2a20b2bac55b8afd28120c9c1ff9104a9471b24a5e94a2a9774fa43dc898917c652dca5d87eca97b1b749ea863727de52bca5dc41527fd52e630a944d07ed52de55a8af120ca2bdaa5acaad156251243348698a967101455654a38d9252c437e871722521b741d289a11336384c63b8be327aa49b4a5193e1164952c6739848f0a721852a57c405156952b62028ab0a9570e2c1b246c98b261b22a54c20715451b263648dc31977188468a46c999761c5c11686c8a83f193c328941ea7af004c0b046c98d9244a436e93d6a2532ad41ff9128a7af0e944d08c7727ae528e3a08af51b622a2aa26c61528b2025474351d38d1607d400a81f10ef21ffc3cb830a9f333e641d04cbb845a1b24739848f092201c429c92bf23a6032c0b046c98dfa1dc4739848f09221ffc402807100e64afc3cb86510c9e058476c801900260aec18586c90f6910ae10393b2874b40843eb8741186108b665d8707085632eca54859908b208b4a5592e9289a4a3c2298455294610a438a82fb0f6a523c1d254a3883e5274a518b850ab6005aa55ccbb045a14e43898494a95332ec116853928e952662c6931f29321762a47c331291d51d63838713091d46bea5187f70ad132ee65d842b0b32513494791af0d4208b4a3a88f907d6529c6dc8428a94f0c0417d82dea8eb46bc1168539085632ec22a84530b325134947848328ea166420f949d002e1564a52c61d02fe18d2a26c45908aa166439e8c07162a0ed430e81b72899528e20f864f002d46be65d845908aa10ac11691af25d2528411691af0c4232ec22985b10b324a3c7b99475901e51d4214542399d62a6a8d7ccbb08b21154215822d284623e48d794a185561cf28d7d423085608b447c8539092a1c5c37e94131976114c22a859908ca4a3c1f5949d0dba10a41fe830105f60b7c0fc91af27a72b9c57e8af5151a3dc457751afa78646bc9e95423885632ec22a84590b32508ca20d4410c39527e2b48016a84710ac65d845508a6504ca4e8459036e508c6038b150eda005aa4ec41f0842005c32787770ad132ee11685391976526e3858717091d52663248d8aa51f06dc94754978f6a525619c948d866e3e8aa45caed275e2a2aa44c75f131d5216552831f281d32ee11694850c4210aca4586a10d365224974858d101e51d4214809502ba06dca468cbaa8eb025ca3a549392ce2f6c4c25491814a176aa45c22d0a72123c37e84e12912521497486210b6e163421584650dba203c77e948b085206cc0ae81b7251e4f6c3da948d291f0cdc11453db8f621a249ed548d85561ed439c878f0749522e974833124ce2fa40fc82d5042e0efc0af8967130a25cc3338bdaa9135224385842b045a2e64a42842129121a6c24480550c46072c2db85390d422fa41c3813b0b1a192c6cb8d310bad52261168b990a7245247b94f758c9e1e047ba5487802642040449103275e26127b9c64b1ee52fa61988be8a90b08b4a41d46b1a2952061da861ca8f306cc6c55253a4a623e21d2c3b1074a0b7a9ddc64b28f13df65978a8a92ab289c4aa81b7002d2e662d88b98885710949dd842b0d3608b47be947f8c0a1fec39b547d9566399c5504a278b32289aa3dc7b51f2e0cd40464f7da77610ac34d8c07045a164c3da8a2728f216c497485d70366031c7be803e944f006c28c8a26a8f334a45cc84d11ee551de56a8aa5199229eaa3ad43b1df94eee21293bb0c9e50ec3fc81b71dfa108aa36c333066a3e8a9ddc22d28da006c2cc93baa8e32b3ca388ad4a8e726844cd8c7717c61ee43f58afca8e32724566546f8312062c1b44be597ca37aaa36c22d08561a6ca3686a128dd5176a2e9128a8df4ba431086230b1a4a3c211809706020bec74382df0c3a0fd45178160a8db10ac116946b8e1234a2a2ec7d70c322682a26c567002d3df615480150d123df28aac3d11cce45541cd53db819a0232894cab515e22bec8948a8ea04331545564619917631dc3dd8ab3151a4084577442b845a)) (q (ReplayFast.packedGroup 6 0x8b423286110f692dfe17c81f68c231b742be94210056193c3088b7f29e154fe3b593a2aa7b0cc429883f724ce1a841dc8c6917d2057c31882ab054e5092a90d4b32821032e065952128d61c4ca3a8e730a721784a9b553b935e384c9365539a7c2539aa9bc58d29a616eaa9ad4b7135e26d4709882924da544c3a08415282154ce7108a7caa6352dc57f552f8b1a534c9c88e872a5b0254a15552b8d361ed2a94cae3151227ec54e552783c23152a92c7551ce1548e5959502aa43032ca358713092151ae38380caa7770da41b1838101f90b1e3d9861b224a3b62065c0cb058e4eec310946aaa23540c54153bb81961bcc9dd82c71732032c35086dd0e121c2c69485b72a222acc5778a8d15f6547e62a951d934222eca8155118b1a544400187b9156a54664c59517987a4e4aa88d46d06d20f0c3dd898b187a1f5c89454dd956634d669a8c54a8bb1d54a6e53bb81961b749dd8ab315f61c2c1e583ff28b9540e11c8d92a7770b1c06593bb0b6e1a8436e870b22521ee44c58c3d1bea4e4c1b4836b29830cd4a6054899ee63c8c2b284b4a7271f5c9a0c3cb07b62a4a163c0cb0de64d04a4480cb058e2bf481fcaf515de1d5c55986dd0e1640fc54642c7a682522406582c70fc21b749c9848b233e1c2c5ee53938e121a8436e9451091a1c2c70e951715e62a442c994d3232e4e4c597548981964d04163870b0fb61f8438483c30d421a6c36e878b1c6a1ce42989451052a0b5c8cf858d196e05f40c38617160218dca448ab315fa2a842028321294633a2a44c7c1132a20a40018ab70bc629a45f2c40b1b890b1e9a080cb08ca1b745f287090de61c2ca8882c72912546aa5bd4551c2a52daa44c465058e2f749bd9503155e2bc45768abf151229cc3dc8415064e262c4c88989187a231468b8be3165642f4888907f164a47ec635857129112f760018bdd0f81540e23282c72a2a1d5ca8142c794c227cc5168ab715fa2bfc5798a91158e000c9bd8239064e1ee453d8b2f1316264402393350826104461e8c511a2e253413484cb163642f41638571167d34ce6999514aa23032c38586f30e122f949a086a10dba5444a8c951b95662bd45468aef0eae40fe81f8e9caa335444a2895178b26358ca62d517155e53146745517a0625456558912b151554462328afd277a4ca4a88551395622bdc88c8a74aa232bfc56a87b913162fcc61e85a92a0a1f5aa87c405154d54366218af6aa171fb4a568757238154262eb95078ac612d2a82c3c3019e0da2a81c7b9132226245b28be3164a49b2a80c0c5007d2f765ee926c9843164c61051c1880a2aba72ec87b10892f968e080cb0d3639742c6803126821c2c384943b17c94706065869b1cba1634018848b26821a84a1d870b0de6024c128858d224a203ca80878f0e6647043268d3aa383056c8e0808d07ea0ccc0fb4be597ca203ca804be58eaa1dbc97a801525764d3c881889d12fe2f945925501a7161ce272ec0cb0e121a6ca288e5d0e6e1cf43b682af0b2644928e0d45902a21ccc8e0542da85a26baa7fc5e329fb02942ee40318a2e00c2a17c5930c2e50bc2ed54fb8c2e186c3278e86a9f30e841cd819b029153de029838905114d06a66934085db0e841ce82ed0541533632894cca9e7004c0aa94d900e92f0e5e189caa6834d043b5822d1e454d069a0822d0c9653caa7ac3870261530618e838706665302a79c58d29914d062c99340a9e3227400a8e8d003d53be0378155011e0ad29a0c0cb0d361c24a28848d0c3601c476c87b4943f4d04105424b810e092c50f5159a2b21eeaa76c0bd007d53ae1c58a06a9d31cdc181873ca9cf2c9455654e5935a33a2a71c73b012e0ad2a70c7831f89537e10881f6a9bb2ad45928afea9b7072c91c54d98f060a9439c54d782b60232a64c8051f321852a26c36504fe0da29eec333276d3e662b08e8699770b5c1b444e9a89a4e442dd86512855032e36e80cb09d232ec6e194c927ba526c38b80710a621244a58861b29a644943f08637027a3e8458083c325ea1cec14a85e31f3253545598a690f7207242058c72a9ab1054674844d073d3e6655b8afd0f720c9c7cc54c98f5e16343ed83f71c694f7606594d109a213942748cbb0fb61f843c593dd090a2c048cf818707e6423ca1a53dd9976537a274c0cb08ca1b7427487af0afa1ecc2c6849309220fdc03986fd0e2e1cdc39e92bd0ed6079c3aa94db27ba1f141b480cf298e2acc6828aa8a98f2c94a62c4150c3226baa51c44d073550d62ec80bd1f454e1e34482af0e7113a6a5180cb08ca1b7427485391a2a16dc974848f2936138437e9435298a1d549c3872f28f6536a9c3d387011a056c30e8637036a537419a80cca70f1a249c354c5a86a203ca2c87a105a60b6416d87390f624f6c1b48103000653245595435901e50d43b792f50eda00544c3893521ea2612a1ad08f0f420b4c16c831505b61ce439d87b10a2e0da4a6c44e9a946032c274949b0e2e01c40398531092252c430d94d3224a3e8400c92f50e760ad42dd8097062e50d2a61d1250a22024ca2c8d3b036a0334a6293cca8b305440ad94c500e913a6a5180cb29a213a427286dd28b2530c3aa912507ee1cbc2dd8c4b298e18dca3d94dca98f185c0bd80bf1bf6069409c947b01f5530ea2c80cb29a21bf427084e52946530c24294c70b75) (ReplayFast.packedGroup 6 0x32c309841d0152164c06587070e2639cc248861b075e1cec3b5878b1b1e0ab21dbc3b70e7910ae39e83b70f69107611680cb12f202a43f082ad0757202c3b587fe855b02a438380cb0e2639cc943871502420244047859329624494a5440a9845a032c1568b7b0c2618dc2c986dd083a02a4a4d8531250e186c4c283af0e761d543b593ee8153107411680cb055a2dec30980a90856164c09086dd0e3613841d546139046184c30843ab87860eac34d9287130a25eca0889408d371ec43098ede875711947d8853107ee4c3434d8fb10c2618dc1d583c105560ac43998075030e2db4a61945a883b2dec31b82ad019608b436e8979083a526c2989287130a1eec4c48be319d2192c4c14979866e3cba20ec0a916f60ab40658121045a119436e841d0cca1ec41dc83bb1ece1cd40af92f3130a25ec9e78966883b10ac0548b7b055a032c090822d0dba119420e869b9e222db220ec63708ca512c30983bb06722db2054c70b0d421a6c5bd82ad0856164c0658121045a1b7405487e10e12107419b82b31e8a07da20ec0310c9612d431b944b0c2651441dd83392552261401f803311a624a44b98941130625fc4c387c128c208e420e841b18ee39543b08841178225e482b8203266902a634d8b7b055a164c065822d0dba02a47d886130c2218dc67083ab86720eac4c28983275a1ce27d8c61b075e1cf2054c5930d3600c4065876b0ca23c4439c9387011e02a46704611866e1842788c6510672057c90f945a96f7164c30a853129363c4409082ad0196164c44582ab0c2e057430a8517085608b423286dd16f60ee47a9948f20792dee5ac8b7b05ba2db43448fad1f6200525b6c98512f6259c4b989410f82081c5b64f1181960ab42c9888b05561a6c39c86a11e2240f63c782de9e230ab4065859316f63382156d4d12a1a164c065822d2a861ca430d9125055a3c4438b84910fc240f41d7878b0f2e55148e9c24506153c4615695430856507ca8681210dba1f8431b84650786510c8e98aa115ea2a345738f1115dd474e3e0898b19124f0c72a91d323561a64103953d95121d5c54542ad8b26032caa18729224a534419b822d2a7a0ee415695458c920052a9ed545293601cc09080cb0b26550c394953d0c355516a0f950d0242550c21586dd27aa18dc23293e5a3a655149f255438856507c06594d1066e54342c98121045a119436e94b129e21c5c15383b907860facaa193d4aa8b1f044c58c892786474c9f6943f0d31550e7dc93c50e823cf2a0fc0cb0b265344a868121045a550c6e194fb02ae0cdca0f8779055a0ee41fd8315061607c43da55438b2608b4a64553d82ae0feaa86c0cb0b261a6c95194d0a9e3185430b853102ae01d2a68c42b0b26032c36e945f0c6e1ca4943898512e626043259031130510ae21586f30dfa1bfca6854cd86721ed2a54c63728b642049a78b5f1db6440aa25d2870e6e512c4c2442b8b26032c09086dd0de61bf437f8e73250e524c2154f3d95ea2b9454f8f3d151510ae232842aa9271a14951548395d62a4444a8aa49e23081c3ab918d1e2110ae4c2897b12ce25042158980a87f52a4547541192ce3cf61039216940735fc55f461185660f02090c0cb045a0cc430881210a7216dc97492671e7a2fa2090c6110b1a032c19881211406504427285b50f92123c1b387b500e607ac38a8226a823048437d86110b1a49c4065812114061c4c739848f29624afc32484b5014a17627dcc40b2821280e198952a8243032c66286110b1a0cc4232812109ca16d45018e73091e52c495f92870a6a520c5a8943f0b1a3ee2a41c63706621b7438d9483278653340fc82132925533638d86370dba0d9c142864b27964f543aa8e5527d1520e1988823130a010c01f896712e6199c5ed81f906d20ebc39d8bd528971d549f7ce5513054eb63aa8e5494071a844a6c48b17d10486308858d0b7603e411680cb198a04844a680f1140639cc892944b1f730cc49db4b7fa7aa102c9f74a03866212149338075077231a415382ab054605744c380911f712536350848b0df2312c93441218c2216342dd80f11f46032c308858d045a331493885bb01f203c40678121129a14c430a848500a61c6c892864916fd2536198926700ea0ee415382ab287d04862c683310dba1a6c350848909161c2c65b9267057a0ee415382ab130a25fc01988d31252261ca2f897912e625044c086370f8219bc02381211322264c63b8d1716ca320c82b894d2732280c0924b7f8662084c00a82ad048a0c5c1dc835d05111846a418b7f09221c4c5bf84910dfa2dfc249852301963314248822d2a7a4a1c19884650dba1c5ca7888230c22164c30a91250c6e192400a82ad07720f0c9ea91d3275a1d0457d903115e14eb6a868af4a3a72b9c9f08e548c232dfc11680cb2a7a1b742328cc5250e124c29184910e2e53c44118331275a533430891d31d3d53c64c2801f128225cc0478967006624a44c38091011a199c3dc94f113162f6c2c0858317e630f452785a902ea1f5aaa0d2911681358e5668a831ee22b3a5bfc7070d4241f4350869b019608b4a9e9287198a0cc423286dd0e121c2c246807100e614d4aa08d630b2618543248b7f0f123ec40474b7f901e4e2c9e687a116fe023a6b1d2872746208c3aa898513063954a108d62aa83533434d80cb250e))) (q (q (ReplayFast.packedGroup 6 0x262c61e84950fad52f63dc898917c652fc4e494bd07fa0ce40af8b592987464c97454bf953e102ca4554bd93122f8c4c88b650b1a25244e4849707fa52a4355899f297a53f42f18e94a97b34ec1de82dd25d152ee97286ab0446086c318850d1309290e5a58499148552d60fd8323046621caa4cc5130121389e0398e269e0f3c1c9c552318e121c2c05486dd0b2652645ac86150c2e02ac0ab9231220a1aaca54cb790bb94416111821b00ea1424286852f011e4412a4cc5930e161b7491883310f6a19f433f869d28de18d403994a502be2de402185dca46348c457e8aff1d722a92918d49915de2a3457d8af524623a72a52c61d0a66499ca4fcc69077e0c0415b4c5395de2b445468ac3154229dc18f823918a552663e0898917c631dc20587eb235652644e4920515e152669028af6a91f2654a46c8290f45504e5788a8f15f64ebc55153ad85ba0fea797c97b12e626149d78940892b102c24a4d4f85ba0ef25bcc67d0cfe00fa5abcceb154912566a787ea89272bbc4a48af487ef166400b815d0c3908b65a48b248243548457540cb87d636e2054c0cb275a0fdc054853909261664090948d0c4e08b48a4849509ca2d5a116c0cb275a0fdc054853909261664090948d0c3a057447c83eb092a504c8a4822d0e2e2de43ee489595de2a3444a8ae696f31e2c5bc8f2ea91b032c9d680a90a72124c2cc81211a3d51ae1ed8aa0a8c31ee44c58989118a2f8ca1d839d289710548cb543b95622adc6bf8aaea83f0154a7a5415a8de18d25f3c75717cd4f4e11c93f2a75b4eb4a3584550b320484054845327a54fb6a6e8afca7a718740bf8dfb0bb94eb635080cb024202a429c870928a212342cc84530c3a05fc0ae8075275a0fac3ee87950f162de499353ad819602a429c870928a204842468599294948c64a88b65187a26443e08ceb154146360ba8d5ca2f708e4541505799d62a7a7a2cbe906620b547a24fa187fe2ad27c7c76b162937be33786be819702a42d8858d024214e406591490ba92de6151949e819702a42d8858d09062de40654b7f808600fc2ed4b7b8fae0f2c55b4b799f1e0ce4a95433b96ce540a090c1210152181c30286030a7208b423286dd0e0e1c4c38a86fb28ea452493b849500aa006c00e85b10c4616dc974862116f21934a4c89f90f6a53a45bd833b0226469c6f74b7b85460cc49e283bd1f3e0f0c7dc87d70e822dec4d08a8b040e46325bcc80b246105ae5538a812a062afa090cfa122f608b40548607275a23e40908c8516f22dfc29c86dd02d6125437e871720ae4f4a7b8cae71ee22a3282bd3c30c6e119482b8ad51d1a160ca5f416b9f4245ec11680a90c0e4eb447c8121190a2de417082bd0c6e1b7423e86f327da27ac5128a5915ea2bf45778ac31f6219bc77289b31cea412c82d816b0cb94fb637993ad0e1604847d0822d0152181c47c8c8516f218dc36e94c522f61bcc9d6870b045a02a430388f9024232145bc86dd15222bcc55b93e58f724f3ea91898896f30fac5bc517b81524eb447c81210c9e1944404943b002e1de48bd53ad815214e45bf863503163e843038637045a119436e864b275a12549ea86fd0e2e52ec63493e4a75b1924a1d8fa10c96048464280a90a722dfc31a818b0c0e18dc11686dd0e161bcc9d6864b077a0bdc18193ca987f30fc9c94b7f815218842d8812109063e8422986370dba3dcc5bf4fa182421164054860529d232125ccd0f5156d0486054822d019614e40909415092504863038b990c064ba47d0812123253e8619b82a707813e3ea46952a82430ce47d140a98152166422a81210c2913a62748aa2990b1924326801689d32b145698a8f15d239a453c42c7990a2af2090c1211b2a02a422a845900623e3c09087130e2a1bec38386370b32007400d84650dba13a424a807100e61f141638fa1044e53ec9ea93bb1f62000c4d786cb296913a609085e109d148c632786510ffe1de400b44e9824202a42cc845508b200c47c786fb0e2a1c1c31b84650dba13a49ea93c32a4233a4a5b89af2a6a1b2c93893ec9f1f04846ca81210e0e02a42cc8455224a48c422c80310df61c5431b8f8ea463193c15680169f1f119436e87b506624f542058f8e824302a422a85990c2a02a422a8599003604849e7861b224a48c2a08caf515de4f2454653cf8c964f3a9f7c3ff15594f3e054812108aa116401894bd0c6e1b74379870b275b4eb455b8afd1d5a2bfa9d6d4c525f32acc88a8afaa0af34747d8d50b0fd1048609080a908b211542cc861b1f621f8281eca97040e2a0a090c64b02413cbe79793269f630eb43da4f45a4ce0ee2797d48f07713b7e00b824f0615353e8d5875707b62bc25bdca9b09c33bc4551441d8ab2159c3d04121815211542cc861b224a048431b80a908aa116401886dd16fd04860ab85990d42120403a8649002e0a8c18a82df075a54aa018c599224a00c4a748016815302a42c9841d0152365409042ad90163c6a090c2ad019604842c980a909c21ca430d81571f0251d2270c2ad0152164c065822d0fc21384a2f94f1066e4be2270c729250e4494270864f16f60cdc6a7801496f726044c3870728611386394863709c20cdc1dc8b6d83ea1ed2309cef11535138637d8715250e1b744c0898312e64f244a042ad8152164c156841d8c2a14c4a3a42ad845a) (ReplayFast.packedGroup 6 0xb7410c88ad113a494c301c3fd083e1084301489da93250e2301c089113a180c88152538c9600aa8bec239134222ec91f50858c9e45f2305d085077517460cf80a90d56174430583311da9353e15b94190f69182e385899f1a9e089497483371f06182c1df4d4f8e16267c16e82191c4e353c456858d07fa1fe420f84211e5e1ed400b83b30a2618722e8c0a90d561c2c0cf92d50ba2088c10d925324ce14dc7839281083e108418d94bd0eee1e82940d281033d4b5605486ab0e16067c36e85d10446086c92992670a6e14cc78387b913222d94940841f08420c6c3d08755170e1ddca4e8089002626049e98940a5030cc484283c0a4a70cc4a4f860b8c161ed22e8c70b033e267c2e8822525d23e0c19b83bf0772055c20f93e300ea0c6c3bb85750f411746385899f033e0b6416e82191c4e22b46a783fd083e108479780170eee144c3d085570ba1353e6a790858c0e00aa301d3af2101067e054819f0c0619ec35594411dbe3e9633d870b0f16421276fd2530fb5290e2cd87b48c07067c36e870b0e12290c33287b10cfa19fc34e8edf13063e9457e8ac70f8226445b289891306057c3018aa515222be45799399130602b451689f314c20f0414a94b5290a08e4957840927e6153c24c8b1c9dbf290c34e867f0cfa067c384870b0dba3b7c97295211f4b33146d1862129da03a42f9939a9dbf290c34e87b1033e1c2438586dd1dbe33141f48da306c61f044c48be31f4a18dc3038c5b07fa1fb27d2c67f0cfa3e9404880e907153b7e521819f0e121c2c36e8d770cfe19f43d88edf1f4a2d6496a898112e654344bd4fa59bc61ebc3128e7b29513b7e04a80970122057c5ac88f90852464a521c19f01521b7435581f92882290c5528afd1dbe086447c92809dbf067c38580a90d5651044cf822505ba1f7445687950f16260c2cc8edf1f4a542a76fc99f044a0b7445689830c063b7a521c19f01521aaca20870b0dba290ca90caef15ea2a34550950d84723a74a45c31f16ce478a521c70b0152067c3559441133e1b74521821903ca23e43ed87e10f2a1e2c3cb83ed00ea14ec284948b07fa0ea478486371d91522e19b83c10616057400a4a438e16067c05486ab2882267c36e822505ba22b46bb8a42915b0ce44565441998a088c47c4a438152067c35587090e161b7411282dd0fc21f7431087950f161f044c589911312264c5f98b6517c639d452185992881290e4c0897f12e624a4469894112f6007c4a48db31392103c0ec8a42a8831f044c48be3044a0b744cf81f92a163b7c1fe9471288218341df831d0f8226245958be3131632345f987eb18d646aca458b4b1c4a1d5c5288a1d23f63f7a76fc22505b2267c6a7815d1dbd542e28984ad0ad153ee63b8db4a9eb4ba42df54a58662057ca528b58a9bb128c23154bfa9da16f29d0c6170c2a055c2868074a477057c5ac919307761874974818b18a714cc31a44958b1a4ba42df923b0b71067e054870b033e125433d8cf114464d3c9d0867b19e2288c9a7815d0c0618449d3460387fa521224ac19f0cf6288c678870b0152314c24a94bd02ba06dc30894bf066231a48c98602a97f06dc9d3c6ab1a9f267c6a782248c070f9c93393a30a221e3429d86030f69314e0cf867b144633c4384870b01521b7424a94bd18a64e8619886ab043652fa629c67b19e2288ca5e86ab02ba19ec0fc899f16721cf4a6e8511044a01d4a7a83370c224e9c99193a10352507c62954f5933e53741128075066e062c1df54dd85ba08641df8339130952f6009889c892b067ca5e8494a97f33842cc859b011952f62c98eae892b12540cf54bb8eaa423a511c76f144550466038f4e892b1b7438580a9092948c67c183bc892b1ee44c48be30929397605585dc93c3005c6c589e099e3145c3b68736892b19ec355899f1dde1ce20cfc4950e122b1c3858af9033e2bcc36e8a910cde2bf43dc899116ca4e644c98e75131630f457f8a2d13e6298431b87d70cba1d240e0924c892b1b743858709033e18dca0887b9131626244c98c77187a2f8c73a87e90fda125417a875d0eae2bc455f8ee9209619743a481c1131d12563f687e905ea3fd451089e715ee33c4560419f8e121c2c05486dd246212545798a9115f219bc57e87b913222d949cc89891656262c563858d0b3a17d411c92af092e126c24c819f26e6534453d94a9161a4cd20cfcaf3152208e45168a61154a521418f8d0f12fa067c05c8e5c92af1d8c4204495a462163438480a9092a5344a5e94bf1a7618542df895729755346198858d0032057c5ac80f1294a187ca62c22317d152fe2c694bd1a7618542df80ab29521aac111821b0c6214344b954bd8662163430f92e924ce088c1b486ab0b6652fa4abc709246202a424a93730dba1c2c3e0895715822a2c53a8239266a07e4355867d0cfe26045ac80f1220b187c5f4495793122f8c4c88b65092a0cc4918858d0dba25244e4849707fa255c00c815f16b2464ca524957a46202a42c6870b29521aac11192e91a7618540ab9104892b1c24918859d0e161b742fa8495144a29645778a8d15862bd4550866f063e08e474e8ec112a2255c4ac863f0c82246447d88c11a1e0dcc05c841b108a216c43d8109088e11c224ad2310e1602a436e94bd092a2bb2a5fcb790bad125636e87c113222d94a2a898917c6)) (q (ReplayFast.packedGroup 6 0x12dc36e903f14a228744f18a89159a2bc43dc898b132226244c98bf3187a31445f18e750c7e19043eb874b0e9a05ccaa29547a1621fac17382f104c955160fe86970b523a340ba8da882e72874528884102e6263a81fcc5d0dba40fcaa1c9c7140228d454787b92a6b262c4c88989187a1d2c5b28be325221d34a8a503f8dba1ee462e819f207e1c6a0b9c90902e6548e2b98662a07f1b744c88c51096e548c52e8ad3207e081416591b6aa47264c73a951b131632243a6874b0dba26445b282370cce52e45e889931cea30f425b863f0c822c6c4208b3f121215cc3eb81730cc5548636e84b7207d26ee34389baa07f26445b282370cce52e44c58c8917a22fcc31f864127ca40fc422551b8146027c33155158c7e190458d8f89167d08de11b8763123d542e11c8268a9eb0aac03a54c7931630f47c454b9807600e435f4c5d8c6e067c752871b0dba2b8c54387b913122cac62e8593296a540c55654b5a50a0aac1f58b39115a259ca4ec689066e25e46788a23077e06bc00a528591f2222a62ec6dd0f7226245f18ae91596286452689df13162fcc61e8c5d0f4e37b431f86410fae16842d18b1b05a214b49424c5d93222d944c58c3d1596286452689df0e3a12dc36e863f0c821f5c1688c5d0ec602144228b1b12d623b43a794390a5a4312a4cc5110a75351e1888d46a07f23b4a1c4ea58dba40fc752543b9c0636d2843cb3f086a421a990c2d5102d01a67c48068a07f4c845458aed033e2b944f38a2114aa4f0c38d84b70dba1ee44c88989132626546288b6517c640fc6008829290a50ec56754858c4202a4865543b8c8218fc6c187eb0ec6211447694390f4603526c1c6410c7e1f9c206867327ca211410282cb05a220c41358d83009540fe36e87b9131626245f18af715161b7481f863713222d94545943b15161b742ef945b93122cac4c88b6504721afc1bc84970206176aa1dc6dd0fce38829f2c64101a940fe567899116ca4a444c48b2b0e9a2fcc4f38a2114aa40fc63593e4a8730024119849f0d7d4f9611c927306f2068406a503f959e279c5108a550fce40fa990c19f0e364c845448ae327ca102c3f689af18ee36c29f2cae3143a294425b86dd0f7226244c98be31cea102c3f58c6b0ebe1d0c32091ff121215cc3a2898f038e198a225c54d0896127a9e8c3d908710d3606f83d906994c8636e87c113122f8c6bf512b8e8a0baa888c2eb0e5940fe3dd898917c626445b2898b17e6395435d86730fd615340d180d49fc338845434fa58206048a780c747167d356e557875715612dae5b58d648c3303c48f6419f8c322bf40cf8f009a67356c6994f0195e61c2c5488ab70dba4f926adc2dd0cf6086c8cf8511257934ce11188f90fc12f765928aa8969f2c945494a1b8dba3474592943a8c33286c054819f17ba186433d86ab0446086c47c92bd0fc214448cf46198c32067c81f46199436067c38586dd1ab610546998a51143a278c5448aed064e1eec7f094c70c32262c4c486370c8218fc3af89af17e62cac2c99273169e1f8430b83c3027a51825a7c8f90c420af4a388b4f215d356e9368e1528752f7650d819f0e1602a436e8bdd0cf61aac7d287db0fba0b7447c4bdd97ba356a64cc5ed160716345814a438bba13642eb4a1b833e02a4888867b14363264355822304364af428c93291486260a64ccaff156e19ec0548aa506420f443558afd154a1b740fc8f009437444433d819f0152286c355822304364af428c912b19322612895c0a91436444433d86ab0446067c10d870b257a14649e89321225632644a05321a64238e44b953d38b1a03e4a7a53d1926a32662cd8e389437067c888870b0dba286c57d8aa115660c841e8867b082a186446389af073632643f54a1b833e444438580a90dba286a96ac1a125a92c361e883210735286e3e0898917c6286c5868aae943719ec50d8b24961b3b3c3e0898b191a2f0c4c48b2b13222d9433d8a09147a29fc5498239165e0ddc20d8b0d14371d5450d4b0d9caa1af433986c1106a19c46c280af161a0d2296ac197024544460cf870b22224b5455b53b983862d0296acaf315222bf48abc327297144460cf870b0dba52dc0cf870b0dba44421c7c3d307aa0e3c8369004a223546c3dc8991131231dc5b28be324da4ee49e88aed064e10548ab898917c60c9c595898b118a105488883d525a94f4674e9514a7732a248328a8aa5ab294450e89e315da1d1c19391fb164a47fc6ae4d5b9d9e2bbc57a8a8d15663a7411c84151ab54a062058afca2e74ba469d47998cfe19f43d787090e161b743cc83fd0c06193c8b946038842107c0098602a2e702440af861d282602ac8b9517da2fa33aa8b9cbd5020645cc6a08aa0a2e71efc75c8989153a29f4595823906f11e66015864f0ca219f43d8879902be464c1dd83fb00e2062c6a7c51d250d1e6633f867d011e4eba2e8c5d1033e02a4355928104361e6420f84211a9e3c1ea2d8b589a9f22749d7479981521aac940821b04460cc42e8819f25aa499c78387950a761e646a783c08f33499c284821b02be05741d787989e0f067c8b983c1056e3c1ca0c852f0c3545ce0af815d075e22743ccc70b049e4ebc3bc808f061614343cc9172a75f005c972cd8b27a14b561988d4f07714a0605486ab0ba21c2c94093b904494a06385899f033e) (q (ReplayFast.packedGroup 6 0x222aa10d16f0a221cf28f9c6870a3233c451183f6850b0cc436e81730e2e1ee44c88b650cce52e44c58c8917a218dc5f98c3d204647cc3c7827b050a55a492780710a224e8c3d78363075e1872927c07524ce06241b54eb1866245bc1dc851107fa3ac439d51f38dba05cc38b87b913222d9433394b9131632245e8863717e630f481195690566493c2cd91f3003d493e15882b3101e1b740b987170f7226445b286672972262c6448bd10c6e2fcc61e90232842144429b861d0f421db4927542180ea55b40ab861ca3e7166c8f99420aadb145c399956b8af64f2aab4c63722de559e28888230e761cf43b6876f249e1ebc30e524f82be05745af89292a6945be198924f00e9408e713854117062d648118abf159a2bc454e84730b421f5c2d483432081408e1558f710d120cdc84794df0eaa45ba7b8c97b19d6261a752c68904220cdc84781f70eaa08bc5d748ed809214ac265489585be22b40fc82111baa25fa2a0c3e506320aac10e82de873f416c32d8b3f0a82242ca424173833e05cc577839f1ee22bd21cfc39f015205cc546819f15ce2bbc38d954b11da225431087e1279a47b455081871f9e01d41f58ab2912b05cc0cf871b15de0e7c4768a8d204605cc1cf819f0e3602a4aa58ea515422bbc47684b7151a2b9c5688aef14b227ac940889504720c7c4ee923f08ea1d8445c88bf191a39d444392d69d4b467c9e687dd11f21e2c155908f16723a92476c0a911da188486548ed95ce2b4431b85930152523c320863f151a296451284b70dba559c55986670472540c4ee8327117222f43b1891916ca21142c08caf11da127aab3d28507d60aac456898512f20cdc84783bf02ba48821cfc173033e2b9c57d839f1f5d559618f88e0aac73eb44c294818d0e1b3aa0ed4810e750e7e1cf941caac3164c0af83392476313c1e0864d0562004a7d6c6891f5950760cf81732839557619c923aa83b2a345738aa1040e2beca358a36a3b31034034439f82e62bec0cf80a915ce2bbc546871b073e326453b91d915665574a0e555fa05633a2aaec58d0c6e177ca4790cb28da16f497480f116fe1a241548217211e07dc3b78250a50737cc53b51d9aa8655543aa89dc873f05cc0cf8ae715de0e7c38d4c5da50626ba1cfca8d073e3174811d023156531765468afb0e9a12dc36e83310e9655744e380730a2215e462e87550eda1dbc3f494bd135a057461e91d898bb203c62e555d94b228944f583fd0fda26bc4d689b31c2630f473a82371f12018459f8913290a1d844ee5485963615cc0e0865e9d4b22b44c2439f95f602a431b8ea50a22164ca47861d027a475455984050796315469a899b0eaa230c39d8295073d4756411815f13093a9631b8afb0e9a02a452c8a2513d61b7431f86410b26523c3a594851d4a252e4e391d5129552163a689af135a384c61e82372a29475652c8a2513d61d543b18b1b167e05a403a8635211e2d644c24ea5aa3e2aca0b9d485033e1c6c75281732a86475431093cd261e554a991d2e9264547560cf86dd290a475454d94dd8f76262c61e8ceb15d1523e343851929b9475636e819f290a3a940b980a90e3632643dc8995105226245f1898b187a31dc5388ae92a86446455689c707fa47543f65485833e1c6c0b99485291d4fe6974858d27a603e49fc548fa91e50eaaadd3d300e955367b08b40a91f067c38d8ea502e6550ca478af12a9a555e87a8aaeaa9b067c38d8ea502e6550ca478af10dba1ee44c58c3d0e9a26245f18c7713c6287452891d5081a555aaa1c5110af2121430f853aaa432774547548f8dba550c36e8d1d0dba1ee4054819f0e363a940b986dd2a9a102c4ca882918ee523caac952100064fec9028a92aa431c7464c9520aab3027c050843ca7fb34ec5c1861923da51649fe552193222d9411b86672972262c6448bd12ab229e4aa29520aab330f4aabc74b2a2955364c58c3d18ee102c8eac0a9033e1c6c75281730c6e1fac3aa95552a9a2e0c8ea9323211e25ec9028986aa9b4ba415587390f6255341e187d728255556933833121965536aa692e8aaa7000c55655518026440aaa6c2ab2a9a1ceaaa7c5410d75553630683beaa9714442bc86250a75552628885790a754f368cf87e0a6d342f480250b18f2a13ba6c1c0bf06d131769e687a105ee1cea0b9c1732875271e9338331040b0eec1dc815729e905ce0cf8ea50e3612dc36e863718ba05cc4e38a89159a1ee42c98991131226546288be310523a84557864113c62874528871d08162c946c18d3f040a42c2750d28505560fac59c88ad12e61a2419b8cf128224da41df4d838c8234fc3f5830f21620bcc8d48daf03fa09a4025882d105e41e47508b3e938f18dc36e8d83138e280451a8a830f7226242c98be32a9229fc08c840b164a1d8c3dc899510521e8c9f2c6410c7e2c6c4278995105226245f1898b17e6516c9f2805f000a551407090a8aa934a1415583eb167222b44a08689066e33c4a0883bf02ba440aa2dc7eb0ec62c6c4208b3f11420c4c8d44d838dba1eec36e8d83148a1f5438e840b291e548433386372a8a29b42f3945aaa8b264c73a81c91c655486320899116ca08dc33394b90c7e2c6c81fc91b0ea1360e4c98e752a361b7425b952113163224333899116ca52e45e88995105231445f98d830f4505ce62e819f0e36) (ReplayFast.packedGroup 6 0x1d2c85e86410c7e296451289eb12ae35744d788411c261d8c120891ea38b150499148ed81aa2bec0cf8ae715de05cc38b8ac30dba2b4447691c515421d344f58a2514b22acc190866723aa2684365881111c21d2c5cb85830b02080440c883901be3b428eace671565471606a85f50dba05cc12a819f13d6289452c8aef15ce1c5c5618afb15a223b4559833d201311cc333874b0e9a47144ab89a113361b2c4088e13118640228e2c4730cce26bc4d686cb1022384c4629009972e40242d0512b9bf63972862c7551a6d40268e7858103a6075448f87e70aa24c640ce90da91db03545688afb02e61c5c561819f15ce2bbc52c8a2513d61b744768aa1166b11cc333863f0c821d2c804874d13421b2c4088b34a013199c3a68f611aba21043b18f3912a226b49464f3988e632245f98b349b5316a42d080df1b5123b619881730e2e0354561819f15ce2b442398afb15de199c36e874b0e9a23b44d789ad0d96204461e8b970b521f5c0fc950492af18fc32090bd26d235744ab87ea92970aac45693a5130923b631b91f30c7e19042c9894b0a220e3e8ea861c81ab067c0b987170dba17d406a93c3071e03540cf93c302e61c5c36e85f511da29745788af7158a51143dc89e9931626444c4884316ca2f8c6d9894913920bc42a68835093222644808d7b082a44aa476c8ed01aa05cc6da80a90dba27a43a0874d0dba26245f1899116ca262c61e8a551442279c5768ab10e964a4431f8641217a2d024f4c98917c626445b2898b187a1d0452a8a2113ce2bb43a592911e724ba44f48a9f0e9a40224f4c25523da033c07b874d13d13ce63a08f39057a26245f1899116ca262c61e8a551442279c5768a9f0e964a44804c63f0c82553279cc073057a095410e8be9019e03dc3a089e9932a20a44c98c8313122f8c52a8a2113ce2bb42058a750e9631aca2d81a1238923b606a819f278605cc38b86dd0bea23b41c7c9df149a286457193e1157a2b9457487b9131626444c48c3d10862d945f18db312922724178854d093220d444c89010fae1d243a3838f0a064442476c0d5033e4f0c0b987170dba36d44c8898913d22d945f189ef145229745788af7158a2b4c6d989491392375423988ec93d3262c79c8bf30e82333c52a8a212a6a2bb2476c2f103a6431441a4285843a4ed206ac28501aa067c36e89e8850b0a1405480d50e3a18dc0b9871704aa1b74a2e900915e22b1456986671baa0b3caa0833d11d955065698ac515e2199c6ea87b913160b3c4c88b65118a11cc55a8a5d145227bc2fa863f0c823a3486dc7ab0b06473c0e981d5123e1f9c3b183a3073620ec0b790daa8bb163497491730c2a144431891eca0131b743dc80d50dba439c8044d738d1233c46b9801484ff0624a37827f06c946ce0fc91b2a67b0074343933ca013273c5048a3d2a6a2aba6b9c76f270d0a1606a819f0dba0a144f4cae90f72262c61e9020850b0af405480d502e61c5c36e95690b1a0a145788ac50cce18fc32087b9131626444c48995191a345c5b28be3165620a46ee89e9154651744c380ad156a0c8452e8a2913de52bc59283731fbe1d8c6b986b9163e2c6c2349009167d51768478755295e1faa4f4c21d26e629e4a2e8987066a03c41b494af13d1377634385191bba118aa2ed45d211d0a1606a9569057a05cc36e95670f72262c4c88989187a2d945f187d70e9618fc32082851cce0f5454e8a3913962814aa04285939e2a4c5048a3d050a2abaab3c6dd043a1ee44c58c3d1bea204c2c6831901521b74ab386870a32118c39b84970eaa2f7c820556980de035431b81730e2e1b7471387b9131626245f18b2b2ad228a452e8af115a62ad4333863f0c82164c30b86151bf602ac2ed85f3295e04541938b2502363f7aab4c6dd0f72262c61e8e27170605cc18c80730e2e559c2cd86170c2a056c28b92f52ad5559e6fa8ea5274b084415482de91db27bc5148af1158a2b4c551866708e637543dc8e8d0402262c4c885830b02206483c8bf31a2e25a441685a90ea20374476523b8092132a820cc55155d408e62a8aa89ee331545534d83866a360a752cc55126903560cf80d515d205cc36e87b91316262461e8be31d4a508a758c51110453a96574863723e615043eb85930786222c75882b30562259c0af861d189e40b45ecc511031201d206ac63702e61c5c36e80d5264615045ec8af11d722a725ecc63726460aac75286372646150418c82ab00e60af42c691f317b2057c19c923b115a187416e8517101e15ec77e902d01d6094ca7b4bd992f600cc4698929130e18fc32087b9131626444c48c3d0e962d945f182859ec2550206ac1730e2e1b743dc898b19122fcc61e80d5157e2b3457884730fae16842d483c3019e41040fc834317b22a7206ac6dd02e61c5c0cf86370f72262c6448bf3187a26445b29023050a55a43dc899116ca199ca5c898b19122f444c48be3187a2fcc31b91f3274a0acc15885931ee218d4288861d02be25ec00f897f1252261c31f86411baa4a443a6820101a93dc60c481570c3a145c7b8902d867248ec8168012a74b1ee44c88b650cce52e44c58c8917a218dc8f993a52ace18d29d2c16902ae062c91e83bf115a0ff43d8833719e2288c04693a4850b1b740b987170c6e1ee44c58c8917e630f44c88b65204647cc14295698b26))))) (q (q (q (ReplayFast.packedGroup 6 0x238483c896520961d42234c62108d22b42228c0a9129611442889499250e1e34ab1445192964c3a1a1c1730e2e130c561819f15ce0354034845115a20d0c559846919d226b446285930c2e185409e8511279a2a842028dfe88d311cc52c89eb0e3a1f5447c82bd19d226bc4d988111cea16a4825865d02e241aa1a1d1f308d223e49428b590f5e0d0c4c2494b91f2181430388ec923f144429d87950fb51f8e98687e291db0fac15594a10f620efa261c0d528750d0e3ed82b30f161ce206ac19f01aa2b9c57780690c6e05cc38b859306862e0c30b86150a2202ac3ed878b28b235cc4c280c50bb90d0e38b8ac30c6e1144568847314b228944f582550dba17d447c82bd0c7e19042348ab30986105433387eb135e26b436588111c26231434c85a90b42247c05a87ab0b02436c0e9881b0686037c43890be898718dc47c845115a21c5c56186410c7e0af4312866708e6296451289eb0e3a1f5412a86dd0eaa1f9c3b1908f1076207c0428b1b10e2214c4b6889f11520c4c26188c711961b2c4088e750d3216a42d08751016a434c02f8e33040222560e480e0898711a455982bd0e2e2b0c2288ad108e628944f5871d0dba17d42618aa106420f142c4839b11ae0a8400283c51bfe10ec0e381488b13322448c8ee30d31130e2348ab30b2617d48cf8ce5043a4c9c14a82a5064e0e8c1cd813d0792313c30e8149297a1464056808c88d30c648f983eb129503560cf80690c6e11440b986dd01aa2b2c57186370b2652d455687b913122f8ca7386410c7e1f9c5958a19149a277c19391e325de461c8574451815216343108d3b0c2a1f845c187db23da14443c5863128b20faca1540d58dba1c5c05480d4823b213c48d811c81ab18dc2c980d50c4234ec30a85b923da14442f193cd142d035606a8abf159a11cc22887a71d19114632084730b2618dc7508aaf0f7226245f1898b118a2fcc6ea8cfb143a29442c986370e3a1d543f38d3f05c20bbc2288b830c2e1854288851728b20222228c1f90b2623e474685a9211e1eac06783a3073604f41e18343189e187454e80890a32023419a836881ab18dc2c9866701aa1ee44c88b652972262c6448bd113122f8c68b845108d2130c31b86150a224f343dc84510cce03544c88b652972262c68b88c50e3a1f543f385510ec619042c484731baa4594167883b103e2c6c429896d0239162630b813d155237fc54b44698f72114431b866701aa26445b294b9131632245e8898917c6345c6ee846909871fac35d891f03460bc42a68bdd08e637548b28e8d03a6480a234c8f90f72264c73a871d0eaa1f9c2a88763211e1904a8d88f9057a199c3dc899116ca52e44c58c8917a2345c4c487d50bea20ec40f8b1b10a625b408e8aa9003e02b444a8a970642220c2c484690932130c2b88750912b23e415e8625132a20a44c48be304aa467c10e833506c60df4a2d954514d9047633387b913222d94a5c898b19122f444c98e751a2e2fcc2398dd51d1a16a43a8858321a6017c2b88e330402132c08e80e088a318dc33380d513222d94a5c898b118a262438e8a4115722a9c31f864108a2185428893cd152a0c8444188950fce105c35d881f11e2112a44ac617027a37fa228caa713122f8c47c8b25057a190431f8a410cce26445b294b9131632245e889890faa1d8c40f8b1b11e225b42288a950642220c22590d3195e074c34c852d0ea111463b187e7057a290412a833d27c903568f9928507d60c6415593a5112a22b400f4069833e01a447693e880d323b403480d525f101a636e806911da2bbc0cf8ae70cce4a344d78e130152114492d95612632261292dc173033e01a44768afb251a26b461e86dd15de2b9c33389af1c2602a4228936924b61db43b794bd036e4e2292dc3fd02e6067c03488ed15f64a344d68c3d0dba2bbc5738667135e384c054845126d21c5c7d6898502be2d6492d9287189e51a4288857b062e4f2a9b4d2e90fae0c641e1894aa51b23b406a928ca63318440ae8d728a0f15ec77e44518b1a3772034c71d01aa067c0b987170dba17d447689eb144a29645778ae715862bec56886671dca01a455094e508e6199c6448c3d172e1d2c3a68f610402357441c88ff20f2141c48c832510321264228406995f62b440349115156501a657d8069135a4a363f487ed0eaa0ff4ab0956280d31b7438b8ac30cce3b942398c8917e630f45cb874b03f20b3c03489b31cea1f5c32e85a90786033c1b581c906fa29da034ca59144a27ac3f487ed0ec601a28eac20105d947167b082011aba41e4441900586821692586c74d26d123b6a1d80d5833e03545738afb1f5e035457d863702e623b42c691c523aa2c34974917317061854288807502a205546b98984961b2acc550819f15ce1b74a3e874b1336230c4d088af0c8218fc15e871d15de296451289eb200a0c841e884151a6e3bb4586876302da02141a5889f058147565508afb0c6e1c5c9918319015247cc4a583c305ba0c7c9409205115e22ec1a3923f019e08bc3ef94f6a38b23b42c6863702e61c5c0cf91c525d22e0c30a94b10a22556a8e2c0d502e618dc47691c515662bec0cf8ae715de296451289eb0dba0af418c80a90c7e19049b98a7723aa269473a874b200a071494686630eaa15ac9e5528d882a51ca802cd5d200a21043b19472a3ab) (ReplayFast.packedGroup 6 0x68e36e806915aa067c5758afd0f72262c5f987d50662068c63483bf07fa0b545f480cf0b4616a43d58473158e1c5ca0741a380d22bcc0cf8aeb071a2b5415e8afd0dba1ee44c58bf313222d944c98e750e860cf462983310cce04f40af81a3050a1c6a0d1c33d0dba1ee44ca8829132639d44c88b65057a0e3451689f314c212dc38b8a9127320e7c0d181c7108e10e406783fd1e89068e6ae8b3f210e210448581a329090e7e3ac86bb0a9a0e7a629c667145a27cc53086dd086a416c0ba81c70b4616a433184730a8615cc56389090e2e23a483c94391521252e62988f912962ea63c587dc85db01a457f8be7134237d41764a518fae2bfa3c7cdf515fd0bb65f389a111b2231c0348aff033e2bac57e89f314c21b745288cb5156e0f2c3a08f9f0e961d34669859d1a7604f485e8d5d10722cfc44b885111461e3c5528ba9064245649b190ef05d91e3e2c686150a2234ec5c180a927fa1e3c39991ed0c3218c4a13898299a7067c0348aeb15fe2f9c4d08ab70e9a1d2c1e588c715e6199c57e8a2d13e6298436e85f515aa3e246ae883910d62224669871b158e09542398dd50f72262c4c48bf319c647141054ce3800a0cb40ea94f899a71c5c54893cf281132d60cf806917ce26845288aff1f3e314e5ac8b8313060acca4e4a5195fe2bf436e93d518aa294455b4be780d253ec57e4a51a3e629446b98a1b1306145ca1b8cd294a305745289173055622b41df8337130529460ae8aff0f72262c75a8aa5066231a41df81b30566260c2cd80cd0c3a06246294a1b9ae64d3c4c182b1115927a619b83be92970aac8f9908f115a260a44cc2f70f411e3634c8bed1c99124e18083ba88a32564460837886870a8c1dc417391720dca08ecc89191a413c48c40d5803203f2034c6dd02e61c5c03480d5023a2bbc5618af50686188422886371e6626bc4d988631c2639d424980a90c6e16342dc91ed0bc6033c53b81c90cc212f409244c38c42163405487e1198a16e48f683ed0bc603ec234cdfd2999114603483430c42163406a811d15ea2bbc0b98717033e34ec30a813d1ce61f841e1846915664bf422844698c4234ec8f6858d0b7233142f18a1686871b740cf81730e2e035408e8ac315ce2b4457a8aef14b228944f593c304aa0d0c5598451135e26b43658e130e862e5c2498db303a61d1424c8f390416473c4428e85123111468328ab286871b740cf81730e2e01a406a811d15a22b0c2288ae708e62bd45778a59144a27ac12a8cc515424a049ec8209068511465688af515862b9c5778a59144a27ac12a88f9057a4a041a1c473278627249ec89af135a204470987430b4236cc79c81d3239d047608e86dd1aed047606a81730e2e067c36e811d06864f843dc898917c6539a1a1c6dd071a1ee45728abd27c22b8c52693c30bea262c4c8898910862d945f18db312923ccc4e482f10a9a126441a8899120235ec16282ea823b1b740cf81730e2e01a406a811d068611445578aed0f72262c4c488c517c611a409e8f0888d3102c3f087eb0786338a228c0d5068611443ab8a1a88a311a406a83430dba067c0b9871700d2047455884511a7604f46da898b0fc2231465a4451a78609545678dd50f7226245f182cf19d217d4228446982e61c5c06a8ac10686543c5f38db486871b740cf81730e2e01a406a811d27860d0c5768abf16b21b7423489e3143a294456687b913161d0c3a28cc51e722a721a1c0690dba067c0b9871701aa04745ac834309861e342c68d3b0c2a1f6c0ae878b0f2e1f841f5930d075e0ea43dc93a10a1226245f18f331302474c00a478da0624f0c52a8a2113ce2b3c6ea87b91316264c73a82cf198a2a7c8258f3889871b748188ac0868701a436e819f02e61c5c06a811d16b24f0c1a184698b1a34ec30a81571ce616e48f68cc51d790d0e38b82550dba17d41a187b91322345c234875713d22914239916488d32b3c6ea82cf09850d0e50687b9132226245b28be3068504769e182550bea189447c8621057a1ee44c48be3129654e44c98e7513122cac5f1899116ca262c3ea82550bea11a4a5c84511fea3ccc3f68ccd15822b3c558811d1ba511a612a8a51143a278c55f8aed159a1d0c2398dd51e723a348e787ab03a6478a228c98917c626445b294b906861e344c88b651a2e262c2398dd522ca3a3423487ab297232245e888c51562114431f8641067a436a4a5c7b913122f8c4c88b651316210c9e1838d1296293457193e1157a2b943f593f30d763ccc31f82f1093220d444c8901130b0bac6bd494b932639d44c48be313222d944c58bf3191226145e894b909863fd47998ac1159e412c2398dd51e7216a40fc894b153d26165f98a51143a278c55f8aed159a1d0c2398dd51e7216a40fc8a9d1297033c5f444c393222d944c48be329720d0c261878d959e291423444c393222d94a5c898b19122f4468b8bf308e637548b285a91d1a07e406787ab1b461144234c75713d111465f984730b522a7c79c80dd0b12112e2b8882f24750d0e5208ac1157227244a48db30c7e1904178881f11e2127c225846d1d19035603487d502e61c5c0cf86dd0e3a02a406a84c315de2b9c561866706861144559846919d226bc4d988af1cea247c55083210f1a402c568478d8d961e345cb491f8152247c9e6478d859e28944f583210402)) (q (ReplayFast.packedGroup 6 0xb5c16a8b7b8a322dec6c1cea5130d2dee2cd8d830026194430b481780d21c6c3d786871b9d0bb67fa92d684ff04c4034876b066209fc038806f02ae271c8b7921f0842519c1598f070a32500a13fc331026201a4140854107ca2dec13f80fd29550a06054876b00ea1444a4c94670f2a1ffa13fc13101521c6caa4807500d21c6c3b5908f05561ce459c87af1b9d04c6034813104f720241cf41319c4e01a43b582ed0e3604c42f9827b267a0a040c588170e723a84199827e9d7b3dc45624ea183160ad4047833504fd205e0c587b104fd0a06713876b0c6a144495a8f2284f70cc413d818b04fd09ee713876b0dba54fc31a87af0d12144439d82b104f6108497b8dd30c3a421431b8e31248109eea9f8687291104c6713837d04f64cf440b8189031606141b58213050204c4742c10d007d205e713933d06fa1daca9f863507f21ec4344851106c650f439d8ebd014d09ee198827b0312062ca1e427b86620df4713876b2a7e18d43d786890a2214dc39d827b06c60e9c791427b84f63b8c3d042ed9c4e01a43b587171d0a0bb4750818903163c9439c881707160daa750ce2700d218d479c8511256d0bb638b8e2700d20bb47508f3900e20e2c9274f399c4e01a43b5953f0c6a1ebc34485110e763b8e6e98f229d0b1c5c0348e851c4e4cf43b58ee30312062c7c68f250e72205ca6083689e4b1ec4344822728dd3b8e713933d0ed654fc31a83f90f621a2428882270e760da415a8ebd81d2023a742c6dd00d21c5c3dc898b1c4e0bb47428ea1866251bc713876b0c6a15e478d92269d0b30f438b8e2705da0cc4034876b28de54fc31a87af0d12144439d82b11ba600bc015860b0ca237f61e187d716bd374e3fc92f70c39373e32585e716fe04345214d9ba8b20ed42114a4781ae291a6bbd4d323d9338e6cd89c899a71eac7e44b7b855622b24dcc2ff03da094a4a5c15f0121247e2f685b8898718943ed44958a224c321cfd2b10fb50a1610e807483ef0acc0fb42459e4a51b20d1ca6918aa29e20cfcc89172e082479c406980d212540cf8afd123e163431087e10786363c3ca80a903462a9487c8321156e4c34a4c84c28347125448f86210fc2363c05491ed0f2e16341cf8717050a01a40d183610c324f3407b835d29a619243268053051214349a782450081247e034839f0e2e2b1c12a82850c6e067c5758af30cce2bf451689f314c21b7456a84731baa1ee44c889931a2e39d482d904b059e357441c8831123e2a9410090791a0a035c06e89b8923f067c0348aeb15e6199c1cf8717158e2bf456a86dd050a12543dc898b0c6e264c73a904b1baa0b3c4f98a6120b620e44448d5d10d6231412a85f5067a068c1058ab71296373c671439f80d2067c57e8285092a1c6c31b86dd0f76264c73a80a9073e163431085b90bda112e6f98a7a873f067c0348aeb15e62bf424a871b08962adc9de894b123e2be43a1839e9297252c24a444b80d2067c57e86dd0f762b540d1844b1549068e24a828507d2331447c86050c0e23b40d1449580d21b7457f8afd0f72262c61e849516f532d605a80e2892b01a40cf8aeb050a125438b8aff101e1d0457c86490c9a4d3c18b876f0562314e3d091130e752f9e2c180e0943719243268a1a96532d946d34495833e1c6c25b806915fe0a145758af315fa1b745f39409127a26445b2874d0c6e199c4f98a610e96416c32d8b3f121615cc2a2954e88972bac548820715e6199c4c5831f02390fb62f69270875f3574197d079065e2cea1a6c497195d0bb611381eb03ce5082142c069033e2bac579866705da0d3414283af156e0f0c57e86dd07da2a9419087bb22b2262c0678c8d01520d3c8f6844a87db01a40cf8aeb15e6199c176834d050a0ebc1e18afd0dba02a41f691ed01ee29ec3dc81c9132a20a48cb843887db0d34176919f00d2067c5758af30cce0a141d780a90fb61e5429d83f107de4b449948523123e2be455b83c315fa1b7456a839f0e362b1c05584731baa07e42c9942f0c2e17cc09e9043019e34143d59460873f2bac3338745073d0ebe57e86210c4a23e48cf82bd08950a161a682ed00d2067c579828505da0d341f683eb25a201a447c8b5913064c3405483e9033e163469d84950c2a1f6c1d783a902ba1c6c284878b0f2e474c9a74285a61a0fb41f592d111f22d644c18eb107d20a121a6c2ed069a1f844a5c069033e2bac579866715fa188447c82bd1652112a1cfc6dd0f72265441489931cea26445b28a2d13e6298425b871715224e641cf8589038e0f24331894b087116266ae8b3f1082242c0e0952288971b7456a87b91322345c4c58c8d17e62adc51689f314c22a949de83c506422d2c4fd8d651f9a1c5c8ad8a4704022b1c2c4844b1b512ca636e8afd15aa1ee44c48b2b057a2adc5758af30cce28b44f9833d16521c6c563825508e637547469197239e074c7e34b298dba1ee44c48b2b0e2e540c548494b88062ca21a6c2ed00d2252c0d187e0850b2b5457e8af90dba1eec4c58aeb0e862a943a289931cea26445b28c8d17e6199c51689f314c24e545a58284834701a457c819f15d62bcc3338afd145a27cc53086dd0c42189447c862715aa0af43dc898b1322264c6468b651cea1d0c0d18aa521364e54142cac70e2e2a44a218207273211b41cf834d0cce357447494391675) (q (ReplayFast.packedGroup 6 0x1c5c8944c4195a62ad45748af1145227bc19e86dd0e363af412a8473172e1d142d485a103f2033c3d591cf03a60a7435f839b092e0f0c2ee85d51ae20daa03fc13100d220240cf8db5131630f41d28ab525d20af405487e50bea00ac1fe8a5d13de265441489931cea320c9b98a791bee0724aa28439087a198c1e48543103a2cfc49988a31216191c2b9807f141f4b540238312833f01a440480a90f2e04c49e186dd1b6a262c61e8c8d141e31041d289ef145229745748ab515462bdc56989fb0e86067c5478717158931062c683a5156a2a8c1e2832121f130fe5218e5c941f23146468c3d07ea1b741d289ef145229745748ab515462bdc1e289fb1aca0c843a28a8f03f21c5c75e939515a64ba416f8295262d222e7d6808e8c131634102c617285616fa098c0690ed6205c034864b0c121e54102858d015201a43b581311706185ca4c8a0e82631b74304888b026201a43dc899116ca262c6468c3d0e36095440483f50f2a08142c680a90ed617d4974861f057a423c6208d75187e2bc45748ab51546199c1e283211aca37740fc8d83264e02b414a802b031e265441489891656262c46283fd086e10e41cc8f51038e405a61fc6dd0262182461f4d758f72262c61e858d0ed636ec7ba851719e2117439d861d1b3600ba620c20525d21b74304813100d21ee44c58c8d10120fd462081f92a2e2ad46b28aa298830a949934a0fa8b250ac8f6488b80d2202409886090e2e1b746e7460980d2202410286090e2e192c2c6876b26464994155873b1cfa145c21089e08c1308142c6813100d21b743e08a0f13164ba44458c8d1e2200c43288d7312f6259c4a0898707b635d2102c0690ed6081440b42818ed61ff2102c069040a494a018c6870a3200c2102c6dd0262081438b8069050220243fc8609170631046b98095036612d45ea4c4180d21fe436e8131040a1c5c14088090c122e0c3dc898b187a31046c18097283212d430b81551bf62f525cfcb9f1b1918261fe87b913122cac4c58c3d0ed6389c3048a271b064ad4959859b0a22183439c80750f62062406681031d9e0dd2140c0690502182e404860a850304c403482810c171dac40b42818ed61b743dc898b0c163c1c7d68ea10502055c77182b10056193c3288f11002e35dc5af4ea18ed63eb47c18f53056200ac3278651002e004c7504f07883e10843fc8d7323e63c247838ea09e133e0c750859b06723bce6e987b49d4335dc4c34dd38f5e057c77988ac9aef3ad44bd460b8ed60aac39c873b0a2e09ec20f842121023ad45af4205826201a436e87c1131630f46468d77040a23e46e146098d121ce439b81f30c11081609886dd0f82262c61e82050c15373e3e087e3931630f4305d3932251081609886dd0f82262c61e8c8d1aee1c6c0548069040a2024aa588f90fc5081609886dd0f82262c61e8c8d1aee01a43b582050502055c7508dcf0c9e182c0348ea11b9e3c44328864f0ed6374c3fc83c31dc60ac400b9081220635d44b34ee38e721ec41e04ea19ae610843084dd380d21dac6e7864f0ca21fe47a982b1253e2d7a102c0690ed63e0c10290850c17180c3ff420580d21dac10280710a223ac4a9f873b0f5e1ec46e9860a840b01a403a8157040a00ac6e784211ae508163fc8605040a1ec471a4dcf80d200ac3018517286e18726bbc0690ed6423c5078d77101242143fe87ff0ca2373c3028dc29b9f3bfc840801700264aec97989fb12cd35de0348a0f0ed6423c11483f51aee42143fe87ff0ca2529c6ddc0171b9d35de0348e27141e0fd43b5908f04524c9c1528c410c9e19445af8017299531065c1802b1b064ec47bf4a0f80d21dac84782ab16721ce439d851704f60ff420f8421290d09ee34d802a826304c436e80a9141e1ee413d8b7b80de4f4a13dc71701521634034827b00e6144430f82811aed09ee3b580750a8209ec32593fc84f70c642a0876b211e2624595898b187a163413d8b7b07860b5c59c87390e76360c3d886050c1a03c40668e7d02060ff46208dbb15692dee10e908f05be0a941298b7b06d20cd473885191b052dee07b80f100a6360c14483531f25283e098871b2a86283c9fc8074941f01a413d81310e3602a46da898b187a550c3b5908f2aaa2dec50787ff0ffa4214a3f86511d412dee64c95430b1a1dac2df861927fa534c31b851923ad283e034876b211e02a413d8b7b005e00ac3288a0f1d43181434394e11b9f004c6c14b7b8e36326403487f9144e360c1c58a0a937726245958378902f192c3fe427f8b3226ea098c81700de01a43b58dcf0e7209fc99e807102622dec6b9865128b23c225bdc06f056a53bca0c8b7a9b9f09fc40b806f267a04c4034827b0dba1ebc34487b9131630f46c1815516f5205e13f8131015201a440b80750a2252643ca92b6902f1b7403488170f72262c61e827f0262373c3d78ea1164e1c5c6f185f31ee5373e3b5908f04f6373a750c0690ed6423c36e827b0f72262c13f81310f5e1ec43438c3d1b060e2c50380bf16f7192c30b481784fe04c4034827b0dba205c3dc898b187a2deca9f807507f21ebc3d8851129a650f25bdc27b0ed6423c10e8ea119e21ce439b94d905ae2dea750c37d0d0e4dfc0748d82902f01a43b580a902621c6caa48075211e09fc13d86dd0f72262c61e88171b9f33c439c873729b2) (ReplayFast.packedGroup 6 0x5474810412180d21c1c8438069214a1c5436e95310dba01a438987070e2a4294673812127864c7c24b8741237e2b02673c0690e0e421c0348707214a1c5436e93d5296e01a438390a50e264f549ae93c30dba0e944d0899b0d96384c5f18ce7297247b49018ac12a1e2722901c7411562295461894ad075d47b657294b31391475e02384151cbd474e05485b8a38b0f1470851bf95622d9c54551878036044a8adc4151551440e2ea80ab209d43be8d58aa4a1b72b043ab8ac6a17f4f8457550af959e1d5c56a50a580d2202c3cb508795da4cfc578506596e252f2827c6152596187281dc3ff2181291e06f8a46a063226c160501784321aaa805c5610a39316662c87e09fc72bb4a818a8a9f5f072453a4da587fe3692783c23f239d3b7604a801b0a26058430e42e3886e10e4171819121492e865d081489d9b2a6c3338a9c8f33159496745d189464b4a062c0c51d9a18742998616871f2e0c713933c833f4e1ca79808e827306a40d981388197110c35d407f8a225162034c069033e3c1c03f8edd083e494a03fc06900fe3c1c065819f071e1744065867b0ed61e621c7c07f033e01a41c78f068f3349948f98739297a0acc7b9438f81960e3c3cc4f0780d23c1c0cf8afb156601fc3858f75951a31544d08f3d91763ce6a818aee9dc720246c74b67aa062d9c957419f80d2067c065864b00fe067c03487091e7a3b8c2e8c0690ba219f433f92531ee6107c00993ae9dc701a403f8709033e3cf43cccf3900d217443d7867d0cfe1e6477180909e7b1dac9328dbf1e793dce210808d1ee3166caae4f3d8b262d844f04f3980d2032c0348f390ba219fc3cc92531e7a534420f8421275d3cf60348f390cfa19fc3cc94d101213ce633d876b1e4b1ce415593229b7f19ec678419f80d2192c03f8709015201a40cf88090502370c6dc8d9b11f2189431382db05ba15ec35587a10f5e19f43bc802b1aea14748df419f80d2067c0154179834a05e49eb4db58a6618726c1caa922f63f1a61fd08107a24aea307c76b04f5067e03f870b225201fc38483fd1b6a183c0cf80970dba1ee44c58c3d0fae0f0c36e87b913122cac4c58c3d0b2618546c18c3f0f6a040c18e83748c1f1b7403f87091b6a1ee44c58c3d0fae067c04b83c30dba1ee44c48b2b131630f41fe85931b061ed418e83350c1e0dd430e8103187d360e3d8867d0cfe1a746f18d831b7e0da20cfc0690b26067c2114db5aa3236d2620cd3b23da06bca15427b8cf6301c39c80a70d5501fe0348c41019601fc0348c411e4a3b749f482b10ef2107c511827b0e753c96034802b00d201fc620841f084252f457d8ae71f5e0e3e67887af0a2e47cc1c74c4180d23104783c8090f2d0a064048280988301fc5778ae700d231043cb878b1e461b7457d8ad115660f2c3eb89a11176296451289eb07fa0ebc56187171e0d0ebe33387d713421b2c3a5899b118620442398b970b4216a43a687ab0b020e741cd816d03aa0eba620c07f15f62b9c3a08c409e230f2c6eec8c51b953106034864b00fe2bec57a8c411bb93c1ea818a8c9bbb235c05480690ed6163403f8ab31e460ff46ee8aa126e643fc53b4ddd91ae22e4899832114ee178c81d4c419566424457d4a0b802a005c4b348178e8a2cfa03fc07f0f2e01a2065cdc3019623e23cbc64b102e310203fc0690c9601fa098c607298501fe03488090f1601fc09887971bba282c2c98b611e46290c20f8d8b094e4b4c00c8ee396b23a8671394a494171c5c3c580a90b1a32641c58a0b16c2044c5214ddd8f2e1c5c034807f0f1604c42c98b611e46180c253846925a537361ed8f3c8f2f01fc3c587970e3637346ee436f8d7e0dbc4414ddd80d22d642c98b611e46185c30a841f076602ac61f89e10f6a1754089889d025e04b40f581f10511373638d825500d220243c5807f02624f0c36e8dcd1b6a389c4c5898917e630f46ee833d1d422cac61e8bf319123c8c1fe8ee313be293450c8ae3157a2ba456587d71f12046c16887471aba20e44288f070f5641e4784c23f06e53c1e4418e0d0b420ca49a64ee38e8227bc5148ad3158a2e5c23987451d1a1eac7f191ce9d430cc419e8ae515ee295451089e7159e2b043a6874b1f1211cc3eb8d5d10723a342d483c320f221442c98b610b06074407092c5294a527c4c08115014a4d626eed3c31cee377457b8eb5153d39de5748eb5153537763a089ef145229745698ac515461d149ca4dcd81521e5c3c58069101201fc098861f25d2188c38d806916c23c8c1fe841f1b9a4dcc10e8be90b664b226e6c58d13c214f415e871b0dba1eec4c58989132a30f459588291b9a37743a094229bbb01a42c68aa3063e0dd491f8103045e30fc2eb85dd26b218742f1815f29ee08440214dcd95ca2bb457b8a9f14aa28844f393550e9648fc1208d8080ff01a43258dcd00d201fc40b4dcf93f62a0a40bc593102e290c842802b0ef251e26e6c06900fe31026cdc095012e1ddc21188029aef006c00e84611ced35d69eb80171b9931062c9864b102e42140158779033e27825bdc98b187a0e920cfc64b036606bc61f861c80ff01a4325813100d22024620807f033e02a42c68b7b1a7618546fd8c3e9ae3540c543407f826201a4404807f188336d44c58c3d074a2bdc644899116ca23145f9819f2786164c01583fd1882)))) (q (q (ReplayFast.packedGroup 6 0xdfc69092b185260a3c18b8252a0d319ec35186a528a241a23e9c3830fa5489e33d86a30d4a5144111821b2579468633d86a30d4a514410f8215257941c633d9070a28719ec60c50c18442410a838c6a50d46514481dd4e9014e1cf272ece5d18a921f61c0887ca0134fd44024ffd831a06a40e64e69870621f2730cab5154640ec5694e5d934e20a46314ddf955e2b3454e92f314e509fe13f880b100242145c287790242270c4a74ce7864e466ca8149c38b2617944f081af0366397430e427f99ce09fc4abc59315e22bcc8e0904117a230f42f483811d9e431a13fcce704fe255c55a8ad315d22bfca5789c315464fec6acd0c1070629e24e1c667156a164c1bf8a8f0dc6540c11c88bd16ca185c35f849728a5255e2c98ce704fe35644ab9393134220444e18aa5277a01ac1c18a7a93874e4c4d088bb0b26270c2eb81031cc2404c549495792ae2b526acc5930702497430b85e5014a175a68ac8e12409335e7348aa493874e4c4d088110bca17a466790711386281451c8a93152a101478349579552275c5228a1115962a5c19084050c2e04f466b88c5119a1d2c3a689ad134e255c6744ce784fe04843e885e524b92e867fe8ce8973f02fc0bd80fc84ff09fc228c12115e241044d08811159a11449588d59166b17a46b3445188a21f441c08bd088a317a45e8427f8b26048413f85d70baa1f440818497166a2adc55684511cc22a4a228c37f14fe1b8c205823908a232ba59ac12104fe1f442c985d7020617d45d08003166a39841c18aa51d9a2e7a5d0c12104fe1f442c985d51c4e4b640318f8d048a128c68a91a10a6e18d40c4946f1bbe47aa13fce2717424b643e385e50bd209fc55a8aad0e822ac467389c31525339e99e85931f2e24d419a83650f6a53b472e922684ff17a42f285f504fe41c44e18ce700062a545528aa31396281451c82550dc2402488a427f8bca4bdc13f8aff13e628b45308aeb232e2b1c783c3cb075d09fe2f4841504fe2ba4810914314e109fe5d085e50bd24bdc19e866725f227bc5148a5d158a29e423986e1064e4a7c13f8255262e1b2c45d8b9723c60b3c78353178392105446c893d135e371c21e81d90cc6106459283c707920ba42b88b4084ff17943e3827f296d4be65d08e2725b21f1c2f2841525ee164c1e58c551a6a26844cd87571022230c6678b63073a04f497c8f970c3a02ac28c85dd29da00fc19a91eaa5f3436c5108a55075f1b841d74b63863a1eac5b18364a5ef17a42f28ba10f8e2b4c5228a1115aa4d7453683cb18aa44542028d3504fe07244d385510c821d8c12a8829108210ec45082cb85960c4a979c321241539a69058a7a9cc317d459a8e69156a4e4c1ed89a1102222bc0358a6907063b3c73083449cd32cd4001838320e2199c5cf8aff232e350259acaa91cd20e0c67349c393862aa455a8a69272632cc03549c399ce2cd457f94af13852cd6190939313422044667920b13fa29ac51886e114f62cd488a4ba182421f2c2f48ba117a32abc5788af3238229cc8a1904097431f3463f87cb0bd2164c71385f517422aa455b8ab5155a29a43a08ab1267a2f441bf92d79d9e482c5494bd1955a389c53f838513ba3e5c3aa8227126a1e6c19a853728292e865e8837f20e2199c6738b9f232e29ec8608aa4973f10545cf8a7921822a8a5cfc4151d9e4e4c1e589a11336269c45788e117c6230c4148583139210643f5839b073a36345cf876305823f345d04ce795a62b545368a972726008489a4bd1a5ae2f4457f89f3145a29845759197158e0f2c4e983ae97a32f445748a8f158a29e44e98cb897a32f446738a8697a3105433389d3079631544d089a70d9622ec709882917a205aca5c9559075d4b5e5698ad507fe29b46c18c7922314b463338473253d474e29b87a49cd3000c55447c38dd22a1a090c069024239a42c68d8f0c421f0c8e952cf9a2e132a734c12100d20ae4734528d8036166c805861c9cd301a438380690e2a01a43898069251a1b747c685e91cd24ac2838caad15362bac565907114e14b2e5a48ed0a56f430453552b180062aba734ce692aa54a7e8a685a09cd3199c0018fc3155229fc553944914d211cc73487ab17f53f763338fdca51b01a4090839f901a0e7a932c20105c549762c986170c2a02aca29525b860a094a8f6cbe323d9494e55a8ad315fe493e53c8aa3247752bc86052278d12164c82785dd1bc61594a71520784a20c1c39c4f958cfe3e52901c08d0122023c6ba51eda9ce2baa8ebc21b24b91fd619987f4a20753b45034a0b88e62b1a19dc33b1c410fe60098a0a824301a4389910307f22bc409080690e0e1c5454e8aaf240e54a2090c12100d21c54383871323ad0fe6034871322060fe403487070e262ad40908c710e2a000c8ebcf8d0f9209fa1fcc0690e26440c1fc51bf98f2540a8d9ce1706f1440e2f08f8ca14b25449574cb988e6475a4a2c47319720c744418945123a2e5c8d985a4997311cc1b28363019e07e465c4bd783ca01021fcd0a500d21c1c0908c710e2a1c4c36e8f8d0f9217a413f8003139e28f45048aa715265124534939322ee268213fc5931f2e09fc055861d0c2a05fc71383f9044e2f5c95e4f8d8b26440c2eb427f8b263e5c68f85dd28a609fc827861729da1444713863503163e32852c0690e0e1c545438aad19cf) (ReplayFast.packedGroup 6 0x185a66bc31f19ad3e967d285dc966313cc22c8b30aa5f2bb44ee8a8a9b3b03746ce52f988164be2a91c7e10a1a4c32a90c6a30fc21204986551d92ba23e2a8cc4530d45544e2c985d50bae116ca87c0a50c39541615888ad24ce144439d54fb8b2617540558614a9f3396467454f38bca1c643e554ef8fb24c342889286a9cf38643f554e58c2a1874a71c1570c694f1e11093c691bb102c7ae8ce91636545459f89a7038e0f7c46e4fb7902223842d0832b06523edaa70c40b0fd631ac7ae8ce90ec6545458d8085134e2cfc4548829038e0f7c927544f802a513aa69caff288a534aa6dc80b16ed536619588189d630cc434482b314461ce43b6801502ba0efc7589266a987057c3d78dd329861872a69caf115d2548457f54d199e2004aa66c3c31cb1532e990822705ba22b2a61c51124cd3dce3288f7283ef19ec198821b03ed530611186a4a96f499c03a815727ad52d62438f0aa88319eca2094ad8d5602a435254ab853e41b2a54d193056d527e6758afea93b20b46ae804b040609aaa4cc7071dcd523e328948988422002a43c31f1a8952168bd8cbe838b071432e547f9022218c45790d4a8f31084a3c488b91160ce40af921ea8f3057430880930ca251cc7b94d678be21c646b354738a320fda445c7830562222c34394378a321cfaa0ec64f005e145c3c08b8d286e507276fc80d1dbd51b628b876d1c9e2e34048546986723d9c8c98c9d0199519e18f840b28ba3d741ba87eb18d602e47ef54618fd21d547d64e4f8d0e393a523ca470689517667595651341516e049815d0c2e18742998f831c4e18d41df8189205a515c28e801d056d515e28c82b30119512e11092f72561510e0e481c701c150ee40885a29c2f385c674543997e630f448c8df516c543c60e490f0a85f0e0479fc7131e7d314e17d830118a5509eab289aea8473514538540f8026005ca07542190161de43ff54198026005c00a897ea82b0e0c78e540f802a007a800ce4d068e080480054038cf6301a9fecb4f0fb54fe61e283211a8a27ec53253f79c2a33a21c7c80d0e0e0e3c3e553e5901a46f29f0c7130be2253a9edc56b061a1e92201c4031bfd4f6606f85a285db009417648378ebe20da8d7c513235d4ebe02794da82cf00640b353358de24cd29bcc687275d4bee1be9378a38715fc30050399b1e40e2043c77b0d02470c65487fd0caa301c04351e18dc64782633c55118cd49367fa924c9cbf1b8472f4a1b8c96286a816c15f205946be21091aea49302849245155864245520b3d2fb02cd32ae3718caaa39f009c8e753d78662527a9e9c68527ed4ce66c59338a5c708e497153cf8dbe4a42238c6e908e1366e4048d9a846f1b8c11b53cb8c4e1f6a7a2c0731e894ec62db952e92ab1a1c4aa53af8f5e4f6a9ccc66f27314de62c59378a587007496152cd8c964b32413c31f104d09163d9824491171e0c44553a18b32523a9cac7af29514e262c89456944f289c5c153698b1647da95fc58d257d46162f19184a69b0e34a2550178cfe405a955c097255549ae2db926a975719e45d552a986624aa291bc455246d4cfe04f80a1087d4c9e0e0865ca5e710343b187f0a35b199c8d68db6a56f1d6c12093f2a49f0c4c21d522795a6355454b50ffa3624e4a834caa31bbf54643de4d95aa1e4adc54a444d880a2c942268dfe9a6b26bc4088b6289871014671438f901a1f741c787db0cfa23e416e82db1e164eac3d2406b80d6203409084c31b2a2d3c2f887ca969f189447c87dd12af0b6c22844c380d60e7c406812118fe1f343ed83850c4a23e418c84518f4a3de42bd438f898633f213fc86b029101ae5a789570f8e01ac031827f0242202c1c79369024209fc5a789570f8e0e3c40585930bae040c035837f070234d4228438f871e4c6269acd35156e2ac453f840b047246cc4e44d359ab24d34010cc55004244624abc27f02421f2c2f28b4f00d60dfc91389c312ae2bc456295310dd22a3a4abc12104fe01ac5a780630f96179491389c3267e0dfc1c089571a6a356653d9197152246fc87f406ba5e62d3c13f812120d201ac3e3880b1ab101ae090827f25e641a43e585e913863f8c0358ab5249e2b4a035cfe31bbe01ac554932714d9270e3fe8801210a1de44e152f38b2609fc09085e50bae175425384a3209e4bcc0628e871deb2de43514d599dea2ad45698aa315fe4feca578d58a633164c2eb92f38cf61ed435280c703d22dfa77acb4f0b26175c0818ef507064ef47038fc29deb01ac5548ef5152d3f8e9798ad4969f4c645a7827f02421f442f48f8700a6489c7f19369956a2bfca228b25135e22ec57892d926c7540c5474fe3824209fc3e885e91f0e014c5a79319244e3f8c99fcaa715622adc55792d914fe102c374953b13913f8e09087d10bd24c645e8812104fe1f442f48f87169e489c99f8d3580a64b6469a8fe318f2544a9acc6e91c414d3653a8d358eae34d299fc1210fa217a498c933d9cba29ea993cacf0796101497cc1c919c52d3e13f81210fa217a47c392f9263241a4979806b249e2ad2035cddf25e64e4c4d0899b134e20445f188292a261d5c5a78d3500d629a2979caa515fe2adc9798a7aa633048440587cca5f32b4c55481210fa217a45368c632a2e235a97bc21b1a4146863378882a0d346848344e658472399471052d98442)) (q (ReplayFast.packedGroup 6 0x49413387d7019e07e422ec3c3271d07d676f88ef09d203f4215859306621ed443381f50c6e33a44d789b31c2639d44bd85c883eb164c23483310f6a3b7c92e950f1c4e117434581eb03ea37048b787c70f9214dc4e9c7a50f360bf418d445d88c21174a2945c98b922af2433c67d0cfe303431b8ce9135e26cc7098e7510ce25ee4bd865d03923ebc4e98a72981b19fc33e8ea100864e52433c97f10ce18dc7504bef95e22a3c562944515ee1ba47108a6388165192477c4e901fa10ac2c983310f6a19948978e4f17de18dc324864d11de260c531934e91df3034536940f003e07242058ce9056226d447788ac981b219c606840b14e64a543f64c0d92f633a411c89af1366204445d8e131cea478c95787ab11ea1682531d2f52a0925ee5a18a6490cf2d0c53544e981fa10ac2c983310f6a199476f85e907021f4436e870709d2534c9ea8fb91ac63ee4a0d8fb90e961d043a689e714422954545952f04721d843b188dd135e26b445d88672871172655f90db13ba2a02274c3310b2644bc7278a0701d23e8a215cedf01fa13a45488aa515fe0f6c5798ac70dd2298451689f315aa08e418f8c0d15d610ac57c866f0fae48244d080d701be204445788bb1c263934443923f273238840fd84090eb24342274cedf01fa13a44bd85c91ba603f42058a63153a29f454a90ef153e08e437487eb1c2a36ca531d20d14e629ac5328a6314e9374e5668acf15062ae454b8a638dd254324bdc0fd1dbe13a42e4897b0c6e33a44d789ad1c2630f482b8ceb153a29f454a89d38dd23a724bdc0fd1dbe13a42e485e90b2649742ea85d71c4e125c0558103021a18740ab80750a7225ecaaa93db13362a7453e92e3152925ee3838ef48b932bc45478ac50dd254e2274c0fd08563b7c2e484e912f62b344eb8a4514222b2c5368ab9152e40f44e99177240925ee2158edf09d2164c78e863724ba3e0caae8a6323e625ea531c31f241a0f6c5318a73181a29aa274cad314f213a45518ae9151e2b143d5910c8b933b7c2158593225e03f42e48dd30c6e3c745418edb152d3c762058ce9135e26b44da86cb1c2630f44148ceb1f1255645028a9d14fa2a6c7668a9513a61d2c08d92af172e12645274dd38bd2164c92e85d50bae389c055810d021e4e3401f861d0d0e055c9d145c995a62ba45628473278903f607e85c915aa1c542f28bf1166a31fc4068cd715fd17262e4871501fa17945f88b3518fe2034aa745c99e3a1c5407e85e517e212dc12a8593166a44bc63f880d1ba6172431b86490c9a2dfc796d5610672057c00983fd06020efca6687ec96ff3e8c0898f2c8b93544c5bf8b591f0617226e9cad313de29e45518ae914520c7c205947f212a24f41e185c9143718dc6f945c98b26175ca898b7f022255846e994d1060222b207ecf1d0e2a164c9fe80fd27aa55341988bf106fe3e5c59a8bef1c9e1724029898314364ac40af83610199553638a93fd01fa2bfc56a81e1966a335a07ec71527fa3c742c981e106620dfc59a87b52a9a11a46e0821d042652dc345807108c2117407e83650786556ca29863729f1514e2c994530c39556e5788a7925f22bdaaa6cbef0c6e1924326946d99d226cc73a946ca9c31b845cb546d8cb619742b581c9265a49025f7c3311c9e164c7cb87b5298651b4047808d13c1078678e871527fa2fbc59a81e0a7b70c7c1ed8ef3881630ec86341e1a7b607845678a6d15a62a5c1ed92f883c3095477981e128cf26b4965cc3d2aa93bce53c8aa315d22b14a2280dd08164b2c3f54bef8e2a4ff459a93db0e2a4ff459a8ef313ae29145088acb14da2ae45698a9708161b845f7920518d61fac8bb876304121d2c46e4ef38e2a2cd49fe871d04aa3bcc31b955b2a9a0782779c71d0b2649747c1955b03c226b461e91f319d625ee89792a91de625ea897c337225d0786aae866703c21d2c3a6920d147228144e594e083c3299c51889fd19d60784a33555d94e2483454d555b93de29e45518ae9158a297406e831f08e607242058c9b212a15c41eb83d920d54ff640693fcaaab33ac77b9056aaa729d43a08a709e3b1c541c78b351e3a2b5457f8cd717e24b642f2805299af335c5524f1d8e2a2cd41c785931e3a179463794952a9f54c431b8ce92a9b26cc73a954f13592fbe5368ad317de2a5aa98c5930baa175ca8984a72a6152562f2949919c211f4a4a4f1d8e2a2cd41c7805325b23c749edcacd14e62a749068af09e3b1c5459a838f00a64b6478e954d135a26cc4da8c3d1cea20a49ed86372a9f30f4aaa53db871e543c3e395530816198c9ed843caa1f164ca87554d8856553aa87c5d50bae02aca87442b8b2619eca4c9451144610ac30e861b190a34a278ec38f1e3a1c5459a805325b2553c4d689b3136a30f473a88292a9a497431b9554aa9b556c3ab954caab73e0c0299553081610f41868291052608bc0f294e704a60c7417f83050771555632e95538392299c6758a78aa9f0e3c20594710fd627248779445241a29d2aa6d05728893c7678e8715166a014c2c9867b29323384a288a23066e1cdc12987930521552e53f89dd155955261c0913e9b07456c6c15541830e1f82a9fc70f25b136566ca8aa6aa7735bc54b44c383920f142614ea18b263a8492e553995ee2a8c578950d151d54d615b83bcaa63029474cc61d1d32) (q (ReplayFast.packedGroup 6 0x252e1ed8c848c9f163432787810a2e3dec30e8687129548660098017007906160e58181030a16ea8f9c3ff25752c669fa842300ce2c628e3c0eb0b792c0e2f78381160602a43e8510d8bd631ba7c1cecf1342269c45788291f06363286dd2191b1942be739873a9aef0c7c6bb5095802a50ca3cbc7971fad35de1ba8c7926a91fee21187fb035e18746bb8e98a08354a45574f8387b60d12583c6fb160d3dce35286a3044a01cc2464f2d8b3214647164edd8c3a18540bf8edc9dbf092c76f880b291d117e0ae84210ca2024c04a8f731cf61664198861708be389ca9a4edf849601ac37d880b055a4214583c77125d51b3e20f92a4849701ac12586cf0d061a143408b0702ba06dc7cf4d4f86361e7a583cedf00d61bec36786810d0a1a0c3d887af04963cb40af9041012e1dd42498d4f1f061b640338b069f07174c2e380cd06ba1f426a7cf811f06353a82bc8f91f0541062148e7a960f0bfc5834f9f8126023419c8e7a9ee334b400a4a5b9cb21fa23bfd321077d1b3e125806b0df63f0c3678d2d0c9a0052367c06b04961bec7e18edf1e823a7c52d8769124249149d181570efe3dc436780408eff2e1c3bf92ea94b701ac37d8f411d3e3b7c1258f9f012605747b8804114b6116c8928e271f060adc8e84a5b80d6092c7cf815d036e3b7c37d8f411d3e3dc47e186370da21b5c52d8755045e186c3948fd527aa1fa44d789ad117630f4aaa8fe3997e2a8a7cfc6fb1f862e1c7cf8041002614245834f9f8df63f0c00d8f9e9f87158c2b386d09f3f4d5c7504f71836a06dca344e7ba9520f023bfc77f05621cfc5838519008536d617e82f90da5142617f83030da5092e0358edf04961ebc34286811e5a057c5ac84af0c3a389c04b85091cf512be0af8db516b1092e03586fb049612bc69693bf00d61bec25783371dbe092c5c385931ee1117e7c1845f1f0301c47c04f858ed23eb2257c06b0df63d047c287731c9e1b4430e84af12953e1676f824b00d61bec5c381b302ba3dc430e8339011a116c6104e7b8c6a0adc0c588ac854f0a9c1df4db59b6a39ea7b8ce9f28b53d062cc859b00812e1e7508067170e1b4a125c06b0df63b7c7b885931e0e344ca49824a9e5b1a0c3428679011650c44c343f78eea1e72125cedf1ee201ac37d824b008216647968a5b08b60fdc30e877502ae1b4c31a82f90a6e1e7a020c04100861b5a796c6150c2e0574750845b0085296e76f8e2700d61bec36b86d100821dd452d8599056e057474f9230964312bc5904f1d802e00540b54f078d061a140b54ef5863e2a6a125cf71181a411400b801500864d4c1254edb894a4b0a750c6d714b61b42727c5610aba1b42660c61d02be0ecc66087b49c2f436c55f4e158aba13b26e9c23929cd330633e867f01212c1e19c8cc08f872c1c3e18abc86170a5418547c38f862b8a6e0c67b1445360e17e82f70e71321618f9208981b2f440ae8f710c2202325e8c093012a51ca4e1c22306d125fe1c18f8480d701ac325880b0f2e270c3e54973a15e2b324a0c98312fe25044c089730dd24f22215c9e7144229545a0438f93be28645268b4082d7010c01f85dc81fb1234351406b81fa01ac31b838f073e10ac0b5870717a123be57f8e17166105ae5e8871300aa23bc67489af135a22ec61e816b1ac630342f483811909358e8208af0990b33a44d98e75135a30f44d788bb10222cc46c190210cba11cc0dd93810b512f46aa48bd1190a30346accd59156d321657f8c0d99d226cc73a89ad187a2d3e6f981a296634d8c55a442b871e0e7c19e80fd00d61934324863704aa1c545f8868b06fe1794029944b11de33a4a3689af135a4f0c3658e13187a0e9475e8ad315e22ad4514944515d2556c2158ba10dc20f1c79b91ce91df2adc8cb8af315aa27cc5168a61158e2bfc7838aea88572bc4574866729c10e3e07e806b0c9218dc215838f101a31fc3ed862511f22d3c2bd87150fba0b6c3d08755277a000caa58aae885710ac34593fb277a000c7e18edb14fd1a2e38a8b3488573f8c92981f599d2545c4d640fd83ea1c4c2f280fd0b263b7c3e8842b0662018c1c087b511de2cc425384a316f254c423494d30d1618dc326801503d630341e194f91f3d303619893bb02ae124a5bcc59306621ed4897804302be530c32685d3002603341ae849291df0e0419885e50b2619ec7ca867d2a623e8c324864d02be004c249926706b652d2215c1f50bca1c4c3e88edf01fa0e1421588ef29a63e7c5bc863728ce33a25bcc5e50e261f4476f85931a3e175c2ea812b094e128c84c85790a3a5392477cedf0e2617942c987c90c921934477897b1e823e8a4bdc67f254523be2c9833902be043400980cd01ce124c7c193ad250e3a1c785449389260efa433caf115464a9c54747c98bae175408684a316f24a8c7d1442b83ea179438987d101fa0e1476f8593292a44bc27486370c9219343e48fa30672057c08687b50bb203343328497019e10ac5798a91154a471c575442b8e3a3cb421547c98d0e1464642876f244917261e18c3a89d3164c68f85d727423a12215cad315e227bc5518a8f14ba4f14574831f047211d48f188b9191a3f24443906a83eb03f42c98edf08560cc43da84e911de07d45798a91158e2bfc53d93d50dd20724023867d181a08e431b865d127a24ec4318891187a) (ReplayFast.packedGroup 6 0x247e2c6891f192139c635186ab0dba07e46014dbb884205748c94cbb8cf21ed2620c33102612e1e294865a931b2bdc3348ae88eb71a0c342808e833f1d6c3b58b870c964bb4090819f0cf636fc82687390d4a1e7c17b80a6833f19440cf875b0c960a0457d876b25da2acc5c381210b1a2b9c620809500fe2634974861f154251f42bd89a10f3e22bc18c89fb15193106328819f0eb6192c1408afb0ed64bb45598b8702423104974861f1b76145c65d873b15420a5401783fd22a936ee91894bc98831d6c32592ed170e04842c68b2718811826a3c94bc833f192c3ad8b870ca21dac03492ed26c62634304867b1b7e3b9ca608f690d4a1ce47c79173033e029a4c6c58d012a01fc974861f211e15ec3cf82d305b60b6459c8813011918269b192ed0eb61dac325860925d2263465dd08f0b1a025c28b8edd01221cec73880f1014e32ea4c6d2ed0ca22e1c0348dbb264626841fc898d01114d8e9768b870ca201a43ad876b0c964d8c7918a27277e12d462081b317a94efe3b5858d164e145c97492cd0aae283a620c75b0c961dac7918b870b1a31044f0407f970601fa9b1c67b1b7e413435287390f3e029c18b899e9b774bb45c3865100d21d6c32582810ed61824974908f1b764c8e3ad876b0c96310440246098b1a2e0ca5886089883163451382fb2962310430f9084a5db2e1c32880690eb6192c3b593230c9e01cc922857b0f3e1ec416d82d90632201497f8602971b088c841464f8f02145c5c6864e9923163464852cb9bc63344351407f8c2a01fc30b51858f560e728a2d3190dca1b9c33d8c1915013e3600a8d518f7a262c61e8dba941f1cec169879e926f0874146475b8ca21d6c7718afb1586192c5c389371f1a04842f18a77141e4ba42d882bd1aa24fa411186ac9aa3072455983cb14b228944f58aa128fa0c844d289a7241239d441480d90cc644cc7ad856f0ae24512507cb871f1a178c2c686150c2e02aca7e49378ca21d6c7718b870c9601a48c292e90c3e35449f4487b884653223adcb870c9624dc7c685e326c6048443d92e9057a18842c693bf15e227bc52e8a29158a2bdc55a8a790cde1b943e081c91c6226444c9899516ca320c73a88290cc6150c2b88fa50d761d543ad8f2307fa10e421e83c9167e228c5078b1a9f4b125c25e8fa4926f21ec1988d9726c6187c93392e90c962e1c32880691aa249dc9b9950f0b662fa41b2821d071521ee9b1862125d20af43258b870fca17d443d8f8d0bc6377c57889ef14ba2b145518ab514f21b941e28321191607246fb91591326265406c8e751052198c7ad85430ae224dc323487b8ca24d8c30f92e90c962e1c034887b259635462c6897b251a4d9c0b5487b8c964d8c9748b870c4219445788ac515ee2a8c37287bf131626444c48c8d18a22d945958d5110f607e45748e4d043e504c54791b7885a46da43dcaa3158a2e1c57886e50f7e2624595899116ca262c6468c890cde29744f782bd0b3a17d418f8d5103f20d244df92ed123202d443d4d51970e2bc456286e515461944034858d278a0ff4a09923f1ade0c6411781031aa253da9e2cb8715e219bc328858d1e4620043aa87930d764fcc7108497045e2a3c2ee85d529ee04bc14553bf9aa64efa149c319043a0a4a9dfc61f25d2188c2c683a50fae5304111867f0cfa0f0c4099202a51b057c257928d0c3a15543cf82d305b622b2965c7bd2596262a9b1c64b230b2e1c2c686150c2e02ac8c24b7b96f61ef298cc6df0dca2af2900c0750fc20b743525185a9fe53ea7bdc779083e2012690c2191a412e1e3259201270a3dec5139185170e1bcc30785b12631461690086810b1a33c43258281270a3dec51383fd0ef619445c392e90c3e15ec39c908f180e0b4c0b593390f3e28bc0d486dd0dfe0e1c8c2936315ce2bec5468ab30d8a2a829b1c7b924bb262c4ca8c3d1052068c9c99229956a44cc5514b87a70a1a042c68b270c2e31040d780a9170d3dee3bd86810c961b3c7bd8b6126714806325858d240219e43b886f31e46344c9438b86a403192c2c687711e4648a404992870dfe4802914c64b26c61dc479193bf0c3e497499c857b278a48a292ec64b24b94f1630f93c50d061b1c28e92cca78b3c8c03386230c96163436d84b11d323b646cb53bfa6c61dc4791864b0b1a18547398c40a6c71dc479183fd0ca23b8c325858d0d9e2d8499c84b30bba175408185e3132e029496381130c2e45cc00c861f26c64a9436e86ff27d21f044c58989187a2cac9b78dcd1ade2a8a9ddc15b1d314a1e04a9286a72b1a0c342808ca40302540d78e990c3a0074341845b240140962b89024a71b323461e83a5282e2ba29c0c7c113122cac6c94ef19bfe2ad26e6d3f11b9a3bc29b7c7d715d22a8ca1f921696431a0c5908016a6a719e4241897b26a61ed26e6c7411b994d8e048815f0c3a15542ae86d9049a4d5618c879ea6a70ce402052f58dd61bb45405231862a42162bd879e9e3309249b74797a09e147474c80711bf519463cb8f1910161bec3b8894f0ffa1ffc3288423060a48c278cc7971016421437d8771291e3c62953c1c708713c6678c92eaa54b0cc45f483e505aa0efa951c1c914e14a1e40281af1d32187422d8f90a4bb1e148044fff90163ffa7eac6791fa948c62e386d8a44b1dc45c24c85839229a23cbc80b0f2d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c6b984e89117164c30e841f15660c141848093012e3a6476e897117aa17540908f39025a04bc58c8a8c8ba3006c2e8487b959a36dc56542598f7a2624595864b1ef609643c185931e460ff4148812105f6025c43d8eff0f3e444c83d84d490f7264c73a864b0f063c8c148812105f6164c04980971ae63bfc3cf8f25222615ac26a8663021a3212148c681180d09663de8f7b0c9609640908779018a200c79182fb0bea0ff443d82e10c063da44c58c3d060a3bc44c48b2b18aa04842c98093012e44a4193837502062f542eb888b096a136c2f38291051a08841c44f69932639d44c48b2b1316210c61e89cf141228f455a8ab11f1219bc08d87470e921e7c40e883d1aba15ac42e889f0cc6196c0e081c9108204243ac854922220de2778c7bd018a192c04b8ef1278617d443d86030b26024c4c58991131230f45b28b2b074a29744f78af715d20c9c36f8919248e0dd40818bd50bae125c44584b50bce1aec53c8759020e4bba778cb7b156921ee4eb8a4515a62aa456783cb0f7a0c9c4c58989298e231459587470e92442c1ce4259818a192c7bd88030ef23c8c18283fd012e164c04989710f2e3a645ea813d092e12ac797887b04b2354c1d28ebd0dd62ba212cd4010f72262c4c88989132a30f44628d17165620a41d28ebd14522ba4778898d08e60c9c1cc8dd51232131c92381d304b2473a797c67925393cb610e83689e4b024c796808e9e230c4c6d7488b8036222a771c04f289536ee87a8aac9aeb25d43b34d518ef2201264cc6a5043e01d243dcad315521ef4193935d13161a0478848038c9621ec3bc806910123c0c3bc880910050e661e38437057e0e62507c3c7167d25c600d86830db6222e2cc845b1c5921ee3258eca8ff71bd433c8ea08ca33c4446b464f903225c2301cd531ac5116698c8abf06171bac571425d8cd23f9a102c67d2a41067e186830a82f31c1412e416188b21242062c17925d203143b5908f2902192c0cf95430b1a08140b0808d28b20cd407880cd036620120b0c64f033e03143b58651279205e4974860302c23b8c7c694bc8c9f08140cf80c50ed619449e4817925d2188c301908f29020584aa18ee328f248c443d9219008616dc2d984f2840b05e497480c50ed6423ca40864b033e1634102808d0bbe04442eb4205818a19440cf93c90c9605840bc82051dc61dac9748603211e3544a5e46038aee145c5074205a5d21dac311908f1dc619443278f2528f20aac97587b100ca486439d88050c1a180c1df8319275a0a320bcc58d018a192c3b5807f02c23dfc593801517064b920b0c64b0ca2067c9e480c50ed61634049816125d2520418a8d730f3e177c2ea85d7099a52fa0b0c19f02f216343258617018a2e0c3b5888b012650acaa1858d0b76503c0aa816082f3031444580930b1a192c10241619ae6023a062c64b282e192c06287fb0c464ba430f819f02c211ec2db887b0b1a32647cc87790eee187482781792472134c9664d19a5e21eea64cc64b018a1fec31192e90c3e067c0b0847b0b6e21ec804864b018a1fec31192e90c3e067c0b0847b0b6e21ec32893c90b1a326494788049933163423d87970b6e187c9748623039635d491c8315278921ee0cf86510662499c5f492a51b760d9410e821702be072c1c5803d007e48e20b0c19f018a32640b047fb8c96163430a87fb1d0e025404b887b0ca21634062819f0c9618543fd8e870aee3e6424293c90662517ca789267042e4d5497f47fba196067a10cc31905bd03160cf80c50912192c77186510b1a1fec9d882190ee23e643bc87770c3a413c0bc8d1902c2385602792388433058406282190c461fec9d8819f08f6192c328858d100a4a3c2c693f50f2e4d8a3fdc19f018a11ec244864b1dc616343fd8f990ef21ddc30e84af02ba42523fdc19f018a194432582190c4616dca19941b033e1634791841f23ee362a10cc64b033e03142c6861523ee3a1a062c0c502c3192ca0b40c59ed2187c97486230432192c328819f279216340628d210d46471c33e9202818b067c2f68219018a192c32893c91dc616340b087710eee346402784f70f221fec4004161833e3da430f862304320314325865127923b8c2c68161250e34648ba8f23035e247e76e861c82c3067c2f6858d1aea05848e38e2c8433192c70a8651033e4f242c6891f14261ab458292e90c3e0b5410f82dd04321ec433e928d07720ff47974e158c96505c3258651033e4f242c685ed289e38540ae8421286618744008edd0f2213b2a27c4af02be058430e4e158c96067c0628ee30b1a3852a19c421100938568fb944e82c315dc70a40c58ca2192c0cf858d012e024c7b486231ef6058400d80c51d3250aca0dd363282f067c2ef9530a6c7072c2f6936282c33dec7b4861f0126025c3258651033e4f242c68e2d0a3a11843518651033e4f243bc80971ed2187c049864b0b1a3dec716851d0c46058476e8f911dc634648ba811317a945d62f691749a3334649f44f7b8c963dea7b4c64b1ed1503e03a83151f754ff6027828ca7f713343cf53c98dfa01a29e2c4e30f3d4efe3b886fd0db14d8e9d78387026934669c692f11a314c8e5748cb115e14bb60fc8be8a463193ca3c8012a38f17b48e3515587120a2a7b4c91f033d1a9e38886a69dbb157422d8e98992301c4286808d02c1) (ReplayFast.packedGroup 6 0x136c66a88af0d962e5c36e8d01152216843d5857f15c21e5c2f48e2514f533563d385a099831bac3dd4c9195e608e46874c1d844601d25fec8af290e2b525f8c3d71af239325efc49909362c7233ad11f0ce92f568c583230e9e2d1633b8918965b0f6c9044b278e061f32515c43708720c3c9dc4a0b9e6a01d24c1c7b10f66118a2e0c6530ba9100618784011b5d060e05981751665044607c81110bd612244498b1304362c82088c0f9158e060c53d8a0b144e28ac1b493c704362a4402385c102fe07245908b1309061a7c3508983019a040c091885f10c624f432e86630c6e15ac2ea8111092e4b8c5799345267636d43cf4b218b1e2c822e0c5c10b76120c590c591130528ae07c818b1df5289e2ce8b44941716743d9932909062d145894183a532015409dc0f9070217bc0c1813a93030c6c17b82fb07710bf64c286a3012e0bf44c0879a930b1a8c7bc87a51303137c82649558afe2b8244ec20717f62ff406b80df1da51e66086933726ae1b6a3cbc79723de01aa3cbcbf107061f2c552831f14f62b54905880d15fd192e0f98cd48c171ecc86f460987b6102c67592052436269a301c33d272515d60178aaa8acb22ec90245138cf61aac111821b257a14cc03a41958c4218ec5554193832a064a26dcad514162baa148c29115a1117e515879c87530c9c6d2417392fa05ca145c7470e9220e212cc017002600544c0416b9136240c4c2415b923233e41b9412f8f0e1ff2062c29d073501fe384857a805f00bc062806b0c9601fc75441218e06372203fc80b005d01b60098e991c5a004c648851c805f056c0b5825900da04bc01794bd00fe2f540d9876b1e4500be2c980c5005e1e04090407f84b201b4a5e828b02d6056c57d812f1566164c325876b00fe39f44aa8c55096a269c2788829051f318c53b428b82d601b40ad8afb025e2acc32593850ef61a041fe8c5507960c9c4cd88c31b9507c680a80e082d704bc325816b04b201b4a5e815b15f604bc55981f117aa043c72e8a7683e301b40978ab3064e192c0ad8afb0b2631541e583ff1336230c1ce813d123d056e305812f0c9605ac036864b04b252f478e911c825f01b412c815b051604bc6df8608825f0a2c0ad812f03e10a2e0ad806d04b20a2ca0e8608851701b40ad93e883e301b42c982590c96031422f94bc82b701b412c864b10123b72094c15d1d31048628b8b2680db192c036816b00da04a46df8129024201b4097c12f0eee3c8a097c5930c9633044bd8513051504b633c86f30da104a6036941d00da1ddc325859302b617545ea806d012a136c2348113025204bc09692d302423c8c3fe83fd00d20ea419b87b503d607c41478367210e1ef498c898b187a504c6e6936e87530314048889d0a2646bc30e857529c5056e26d80c5024201b429e859304b2192c24b84a70aca157425685571e46185430e83fd00d2389c0ab815f07660ea414586350a461e7c186831b27861ed40f593b50f7a262c4c88995210e30f46468b6510524c640ad94b90d7e10f4aac91a905e6070458d955513de2ba45518b3f063e0d3a26dc0c50b2604843258d1f00da025412c84b30f0a2c849e9828b84b2192c062809116b2389c15b94a520ae22b20b5c79927ea3c8a090c64b16e201b603681210cf61e5c32582590b2612bc0b594791cfa0ff451381b317aa12d49c184f124ba1ef2090c06d0ed603140b585930c960964257806d1cfa06bc30b861d0a2218d40b49479144e1e5c0d98bd5096a13c43de8603096e125c0908aad17be1b7c14541218c96164c12c84af00da05ac73e81b30bae51e4513879717aa12d427880c50f7a06bc30b898b187a068c30e85110c6a06244ca882907fa136c7138121183a31548948b2d042648a2596c99510522cb40e48f8d845e48d421e4c1d835e06cc9bc92b30e712f7e4c98c831096262c61e81a31cea282451e8aad156a2d3caa28de50e9a154417985888f2f01b432582590b2612bc0b59479018a4e143bd868107fa289c0d981a9035e43642eb861d0c2e17cc2888635031251ec3cb47e3848e02623cbcc1d283e08bc04c44f1821e43f2145caad17be2aba140c37d051505ae325828100d9056e98c8be080db192c12c8593095e3c74791880100da1e440b581211f1a03140ad92cd184217547cc8103021e17cc3de84f11316264c0228c3d19063f640d1415b8c9609642c984af1e3a3e34791806d02d604843aa849720ca41ec25187971d32175c0ad84cf00861ab43de8f95042a1f8a83dc4972596419630193c317c21b7c827cdbb15d101b62c9864b04b212bc0368f1d8b2606cc0d7891f17a912be0098f1c82d7164c12c864b018a12bc0b58f8d1e3a117e0ae845f003a3a620b5c42127c6005c0b54f8d8c964472523cbf3191a291c2d04b27964e389c95a4f7f864e46b260ececf18393dee0f6824c9ed32a5c8998a6c96d72dac3de4f258cca2462503c685140d3bc616a82b69dbb523c8324d7384420df41b14d5186fa512a682c67926f925c61ff8ab09117086ca56480388e61bac6ea8d0503f213a60678da2875f11cc6824291958611cc5734259818a096403587870c962e1212cc259018a200c5688afb0c96354420f8ab318aa269c414899b1186268445d83cb07fa296451289eb01260c9c1ce8c63027a29dc445829128062bbc57383af1586)) (q (ReplayFast.packedGroup 6 0x309e55a83c306ca033c11685a8941f1bec7ff8da11e4e1fbc0e48ab5295e0c741cf8d4316490b2e53c81c9156a52bc5628a2913de297431f86410ebe47fc58d88a1102e326c2d48571124e21a44148dbd04aa0b2c21d88cb8792283a40bc86d14f2072455a94af145227bc52e85f501a6036c0a48c270f56434c14e83a3119639d43318571102d406e04d8da11e4e1bec3f79111074a266c5f189a110223ffc87185c92a92179486f901b14d22a9c55681c91da2033c8748cfaa223164c37d8e38a1d31d543f389ed07860d943d88333066a4db280dcda10fde1bec04d90e31ffe3c9c2e4863f0c8255242f290df0bea315420283cb1342266c4d2881117c6230c73a951b1b1227f45388a6b08e616842d48b250f56160c1ce901b0735362637d8c55134e20a44d28e7513362f8c1e584050392198c21d856b061a362459250dfa1be2b4a3f7c5c91e4e36847ff90e301363b7c87487eea0ff2bfc31d8ade8fdf4f5431d90868b93026c6d08f270df6438c2e48ad32a9229b40e4865d127630f462a935b21d22aa22e4c6fb0136438c7ff8da11e4e41fc2e495490bca29ec26d81c90cba24f449d8811187a168462a857f156e3b7c57045c98df636842e48bf3102224ec4d0865d0cb614ac3f79549169d1fbe37d809b21c63ffc6d08f2720fe20444d087d705a22fcc49d8ff5123a237c5f18edf2a9243a48438faf0afe17ec27f87410e4228644ef91d90fdd43a637d89210d02171474f4ebd92421da495687368b931bec04d90e31ffe3684793907f2a9217942e485a919d2033c4d68c3d0fae0f0c1b2833106660cd41d293571241172675e83311dbe43a42398a710b922b5a874ca6b157617260e489c50cba033c49d85c906c93af6874847314d643c475e50e994e243c4810507f95fe55245a18a789e4f1784871475b8d0a4e543ad809125d536f653c8a8f1b7a2b1271cc921096238e26a1c9af136a22ec41492471e4e10f269bd02510bd250e3418942811750c4045494388a647321cfc8fb1a86179404d9095073e1becaa4894314f629b45388a6f14d62086893857f1041250e0e48d3712862b5269bd08f1a6e2b8450a89db15ae29245558a8515760c9c98b86ef08e6204445d88f70b423f1c93991f520fe434c11a90e89a6f15fc0e4908f193e34da812cbe3224d34de4f98a2d14c22a4455b8d01158e136c02385a11246249c5f98c511a2e21a4414893b20fe2e4c200934b037e409247dc6fb2a92014404d8d3721fa23ec56a8a7b15c207242bf8ea318aa2adc9ea86810ed23a7c39c82b326913a8e56a89a1134a204473a85a10cc6136c2b58e2a91f7026c37d954911f629b45388a6f0c76449c2bf89ad0e82245c7518a7491f71becaa4809b0392014447d8943993e2b2247dc40b0392395c8938ce918d61fac50a89db15ae292454288fb0cc6250c414874d087a1d2c17488dc91f718dc52489db142a07242b58e2b1576011c37784730ae223ec4d288db0e9a5454885c30f087923ee6008c8311f61684263857d1f49395e4d789ad136626d44088c3d1cea20a46678f890cba198ca8d843d0a5638dc31d863f0c82357450a8e57150943f653c8aff15be428e0e48c9f8c76327c8934d378df6026caa489990b263b7c71c8d37134226bc0d183a514ba27bc5148aff156a33a431b931716463af269bc8bb11ee34dc52e89ef145229e45478ad315fe2ba455a898d24e60c9c470901320ae47d48698103045e08d45d18b1b158a41942b780470dde132a69bc8bb1022423c86f8d37074a2ab44e78ab7141228f453f8a6924e6428a71cc6fb12421a047cb8e390085428e0e4899b134e2f8c4148f5d18d636bc21c8d47061e0f7c46e90d10b063f4a69bd33d1176423c1e58c55004234dc4cd8327202627f45188be3118644540d08c6b2145437e5368ad500422aa2751c5fb0d021da47514821904226ba84ac80d183d1dfe0bf877ea1270efc1dc81af2441423e2059196a10f2b5c56f907b8e822b6a832cac508e62ba204dc09b1e6b086c83e409b8cf21bec79a809b2a32403a04dc09b1e69415e9a68fc6a02b025c18d47fb825a1dcc3fd4f358df619e402086790b2e38e251fca3f0249026e33c86fb0d461dd460c8453013533466e68cd1012a4b1a754c31f1d5132768c98c9d07753c8e933848526e538b6674840b2859386e0fa86371722040c9c98e2d134103ee57f8a7915462ad476e9134817b17842c580bd0b7616f429c848f0036114c4fc8113036a175205ec5e10b16386c31b931f172202f49b080fb08a601c42474e1b9c3622cc73a88ab17c633a42254e1b9a36033c7918f1d1e6a014c6f483db14f2072418f840b069210f40fc830d051a08bc70d4f359686299a791c0cf11b222bcaaf8f1d954a465457f4edd91aa2f8c46c88bb19d23a2c96e4ed3935e22ec8f14d1f8b1617642ea81b51a3d36966d292c698f335a463c88269c5b22ec7164ea9878a424c6b44e99892610a2716cecf25b9372e2f08dcb19f10a9e19b82a69b97372c6e6c5e10b1645a45c84dcb8bc2162c68f8da5812a06d4668931e9a3f4b1c08985bb003618a42474d1b8e2a20347eb4cf98b1616f49b080bd00362e44a8385d899ab2bac66a8d1b15f9335625b84db15aa2bac4088cd5040e2a4438a85a115aa15fc57087970bd229ec06e8ed099ab20445758ad5096e) (ReplayFast.packedGroup 6 0x7e472148ef802e19943518d290fb522b600a80170026007c02187fb00d63fbc2bf80890e0e0f6ca2e86650cde1a9412c81f9293239342328bf68eb717842c58fa28dab1d0412c4469802e005400986d486a723ec116c37f04590d3655a80fb99d2308c72440c1818243f4035824b24a6498c06090fd0496494c47d806a8183162c07d834d0df6438c06083530b7503ee61484690b1629e40e48aff081629744f78aa301f60c7c1c687070fa20e1412a8daf15e21d6c45d8fe31ade08fc1208103172218dc4338af7288a556c674866f218e0f5c1ec89b5108620a421e83131142228c44b94ab167d219e3839499215637323adcaf114f2102c46c89af1b8a449c4e483c315be2bdc47788ac88d311a457891ef070636ba234c4690c170e0c27dc7150fa111a657486670d5e2a8c57f840b14f207242c580fb071a1d6c117823f048213ec5f78af72ab611a44e483c326c226d43058453015220a44338987096a10f419b84d3061a1ed40f5828c89f70c7c57f840b14ba28a44f78adf20fe449c86389191c5a2e3c48b80b920a2041c1eb83d910de211441c814709f617fa5f7c58b225e1abc551831f081623bc45683c31f0208ac21c88d9115e22ec1a38d6f019e040c2de939d0bb2373405484d300ea0b6c14648ef884e193460648ad8b16182c433912f16be0ac4456936116fe044c6e648678ac6129ca87475b81f6162c53c8aff08163f8c45d88d9135e371489389c907862b7c57b8715225e02f430584a3130e22b4ab082b1084e10a2305c5d50bb2193432480a51b1634c4249434d95e2178453c8aff151e08e41a68aa3070a219c3e888bd0dba1c4c3838c51158a2ba40239116869b17842c5834d0eb619ec67092330c16120c589475b95e217842c58aff15ee19bc38388ef17dd0d3657885e10b162ba4a69834d066244bc7c9875b130e03c4584c5bd0a723bea477cb050cfa19fc2448b09130d0d3654786e3047223bc5988637117a4c7c5b2834c8eb717842c59267225e1d6c4c340c18bc21f442c58a7915fe36bc0608051070a26642de809b0a72123c66c8e2b0c6e15ac7178d6a9b5f1bec1bf8aa30b161784060894f0b7a2bfc07d8daf26a602f26d7cbbf19b2040c31b8e2c81831bec1a9837f1b5e17844a780fb0bc2162c3da94970182492c9b08483017903ee551831f01f536be1a9837f0d061a1433c94ed0bc22efc4a780bc86a70d4c078838486a736bc1a94dbd8bc2253a6d7c6830d0a261a1a9c38506a6365a6d0d247064e2ad230cc79d0c321e6a01fc10f021a3dc401f4d958da21ebc9b88f0687ef36d41fb45d38ba606d47504d89958e2a542ce8a6b1b2a092c55d857f0c763322676c0db0b4504ee2f083810276310607b81a6984f19e48e5900e97ab42ec86c810f2689283e29c836928de16dc31746759f0e018c84c433f949200bc5304007987a2fcc2bf87d70b420b440ba852d1aba2074030885311ce25b45ea800701c20cfc50786751231001e00380b31cc52f565f9857f0b4214b448b847308ce1d3c50780e1016602c448c87252385283e5f985a10a5a2d2c5ea8b3a9303001c05891c322c2205e2a485049027162c77d85bd091618ca305c58b145e3e543da8e9f1f46120c289860a810f14e43194041810e18dc91280408c3315ec039831a80831864043863700821f54116837f01361bec47d8aeb1522162c0e489990bc2336474a8b91158e340424b8103008e048c4308865187a345c62a8741098e2adc57c84650d0246442de408780821f54116837f0136186404388fb15d6162c0e4865d127630f462a8741156e1fbc57c4087813600bc405881315ae021c83d48138df6026c116861921e21dc4405837f0f3a1e6c2b5865b1276245c409857f010e3f5c9ad48138fae0f0c2fd85fd09f204f470583a506620efc16989808c3308b41c0804114f61bec4a7809b14e21d0453a8c710b8e2482020c7d5045a0dfc3f288fb0082186431b8cd88eb70cc400c80f10b221d6c2de85bb23d614e43c8c06f0c651866116837f0faa1f9447d80410bd630d403183810df6162c7158cd909562efc92585770f221b640da938900ce195c6208ced102d022e31b8e0080831bec04d822d06fe1f543f288fb059618641c0808b00821a1494b408b8b22022c3f7c6811d3d022e04587d5210e18ec67489b31cea1d047d7865c811729c48518ad680831bec04d822d06fe1f543f288fb011601042c7809b05963a7c045c68301151866198858d1d3e4edc3418619135a30f43eb83c301161d6ea6588128c33163474f8331276e102c341858d0fda1fac31b875529621d6c07894cb220a1862165c22d06fe1f543f288fb0702423c165858d102e266c4d289a70fde2f8c73a882914d22a9c51e8a09139e29fc0e48daf1a8e198c6b687eb05d215c446e481781361bec71c83a48fdf1f948478c3d064e178486342cb845a0e041658a6f14d2172631d911485972d0c31d8021155508b604d86fb21c63ffc6d08f270b921fbc116907f2a92179402990df059618ec5378d8915550b2e5708a7b156e15fc0e48ea318a908b604d8fff1b4244449ea91110df63ffc6d08f2701361fbc87185c92a92179402990df0c8218fc80d8ae914f22b14832898d15ee2ad41658a0f184e08b455a94af1452297476885a1164a205c3d589ad163623146a1c29b0735))) (q (q (ReplayFast.packedGroup 6 0x12bc03694bd007a2d7c3de88ad269e00bc7f794c70026005400b8d55132a20a44c48b2b13222d944c58255008624a4469803300ca1d2c3d187411072357412c921508d202240b883291e1105c6333896f1112245c105905117b624641958b3b0886111435f86bb0bf609042a88766807b005400b8013009a007c456934f00da52f434684af007a0194404931b0fba42041e1822b063e05c477c862905b60a343de86dd293626548ac8829019e37143ef924082e322b46e1934e809b005c0098015009a24d419388ad269e00bc7f7806d297a05c42bf84af1252234c01987bd131626245f9891712322cac2d085fd0bf6199424684491f8e13e4292808903be19bc7fd8259057a4af2026c06d297a05c4456934f005e3fbc2bf8255002e005400988d300660e340cb831f06560ca470687bd019e262c4c98bf3187a245c64185a1128217f42fd896702da11142398a5310362cec4378853105a051c070804d037a06640914197802e065c03694bd115a4d3c0178fef0afe00540098e0d0f7a033c4c58c3d1282259c2bf91dc9283005c95490810442368c6fe8368832f01b4a5e81971aaa2d7a0cbc06d297a22b49a7802f1fde15fc4a088ad269e01b4a5e8171005e3fbc2578017002a004c4698033032e0964404876b005e1ffc6958db9160f0e9c39d41978afe19bc47087ad120e4a7c48c892d118230044c585fb247e2d2c3df8db709fa111411f86e51fd105c600a8017002622b49a7802f1fde15fc03694bd095e24a44698e0d0f7a262c4c48bf3165616840b889351c920c9c7e381a1015e24642468449011218e458f417180da52f43de899510522624595898b191a22b49a7802f1fde15fc70680cf002a005c0098b07130e12bc1c68bf7087210dc0b8819717f21284726908125520fa45fd4bf9915a4d3c0178fef0afe2fcc2d08917095e005c00a80131252234c0198c2317f2357441c886b108245fc7a8844514a5308e456934f005e18e47f74bf7871a01b4a5e87bd132a20a4456934f005e3fbc2bf8e0d019e308c456934f005e3fbc2bf806d297a38340ba87bd131626245958b07095e005c00a80131252234c0198bf70c722fe2611c3c3095e005c1eb82c921024aa421e8bfba87a07249204bf98afe2fcc2d0891708d61494300917f01620674437886d10322c6c529823b06e52fde70681750f7a262c5f985a113122cac49488d3006610d46ae831f247e426c48c81df08922cea583c8ad269e00bc7f7857f00da52f400b8015002624a446980330f7a262c5f98c3d122e27142d08f8918aa1f5c168852d1aba20e443588ff22fe11142a48a530a0a1c9448c44af915a4d3c0178fef00da52f400b8015002624a4469803307fa2c1c5af87bd13162fcc61e8917095e007c2bf87d71f12355475285a107860f74840852d18d235742038409027a21048b08549238512be03694bd002a005c00980431b1612ba583c06d297a005400b80130086362c583801f095f162c5e084af17df49045d1c6371bed2c1e03694bd115a4d3c1fe87bd132639d4583842f24261972583c8ad269e00bc7f7857f00da52f48f983fd160e1ef44c58bf30b4211942d18c8d002e0054009831f125200cc1a28a4703f20fe479286aa960f42040098c5b02c605fc6624941811212347f5492f8a4e1802456c06d297a22b43de48fb85a60a32456c017002a004c70186370c7624bc2c984ae8eb715fc5fc448d8cca005400b80130086019490a86d704b21be4334896686b719e436b42cb99e6521a036c017002a004c3ad806d28321c4c00a80170026010c6c580651746179403585db129e195a036c013002a005c3ad806c83af26bc893406d802e005400988d30066007c1ad896708e601b436e86fb0e2a022403595510cce3fbc2bf82cb091a2fec2d092d10e821d2c0eb891d065609645cd88df18e24abc31b849b09323f442fd448d8596005c00a80130572261a165c015002e004c00f806d0df601ac7f7835b12ce20849a7406d802a005c009801f06b6259c23984b700860194036880d10162d7c9a78261125e01ac12586d9059624d461f90c484c315fc707912680db12340368b77210101b6246806d1fde005c00a801306b6259c00f847304c20224333857f063e4a7a130c57f002a005c009804300ca1b5c5bb866521021f3418f83831106490448e826080db005400b8013003e010c032802f00d6092c9a786d912421b5c49a91f316ee1d543d7832721021f3403683c5070618dc9208c390fe5123600b801500260d6c4b3801f00865544246892f005e01ac125839f239a24d48408ecf0cca4712246c017002a004c1ad89672aa21bbc00f8473096e15fc30c87550b4224745f18b9b224e4d3c5838e2301110d6e00a80170026007c25b8043007a1fec383808900d63fbc2bf88ad21024b641ad8b5f091a526412c88fb0cde554437484b7002e0054009892911a600cc30c87551c4225445f98c3d023624642d08f890652119c40c828a91f7005c00a801310164d3c31d8940891b005400b8013003e010c3fd806b1fde22b48408707007a4b642bf8465091a14d42d08073123a274c5f1880b224e4d3a1adc707101a0d6c246853511df01cc4e9435b8d5a1f341ad87dc915b005400b8013003e010c3fd806b1fde15fc38388ad130e2034477831f0f5a4a7c45a84650d5a) (ReplayFast.packedGroup 6 0x3b7c316880d059530e678b805297f70efc1dc81af08510b2e76f862d212a0b2c8de82b917f62b245368ad518474a548934bfb857246f4a798d8917f6102c67489af136626d44088863115e22ec73a88291096416c8258ff50cba07240e08a67063e35bc5a585cf1d06042260bc57f1991304654c8cc914dd2fee570857f28ed2fe6210841f00252fde32a801285973b7c31682cb159218ec15c8ad4859718dc76f862d05961ff4400830908422dc40094bef897616a2165cedf0c5a42545f78ae1154a46f453d919d124e22d41658a7a97df3b7c31690950c762a64205831f27ca406453740ef81de02325f6c31f1c492e0e58183e5066202943da861d077e1cd448f4b5997062d640464b5f95e62a44a818ab694a7120c35449d98afe27142d08f4901b6034c4ec45998b32305a4f4c2b313d1292e33d8dbf1b82491439b873900264e8ca2b859b16b24a140c4902c882f1d8c20b87ea93ef19c483048fb8b22163c04687af0d4f12243534211842223eca6f49e188f613b24e6d3ed15f5261e2ec85d30ba9259e35286a30446122c03a49418cf21bdc49acfc31d41030e3d980c2925318ec56348ad95d618ec56b46518b36166404640918bba175c25585f2811f06dc761408d811a02440478012829b162c2df404380861bfc3b486810f361e74186814d15fe194449488ac8ca32adc84783270ca23ef2456c7690dfe010c3ce831900ea053457f8afd062e0c343cd86810e6e15548038013029e1ef44c58995105224d445683bb07ce3ad455248ad8d021da439b87390672515c456493587fa06cc0d48437087a0f6c0e48aa514f60df40798f46829b1da437f80430f3a0c643cd86810e6e14bc03a86d127964ab2021c6ff0ed21a0439c87370c9e1b44123845b00860534039810106724d243da414d8dfe203c34087690e721cdc32786d1048e24ac7278013029a08bc57e8075248a2adc1938bc91821053622d80430d0201c4037814d255a04047a0862729de185c19c8f66925314bc39b48d382a2186a456c6811d791d3e06e8207063e38945f689cc8dab1dd43b980128c9f1a048b545af8dfe09320bcc6530caa12ac0bc80128b134ff48aa45498eaa1b5c11794e68a4b1d5452544af92fa262a246c77121b111a60f2824c889314e40c5863288270804002910f068a05d47fc44119b0a434c22185a487f3237c4cd43918f4e40d2019c6550ca600ca17ac0370072343a044c7e905ea1fb2032c33d078a0d1403293f920790196a118aca807b3be42d79312803f175c2f28de2802f11cc535401586620fa49888f2a802722b49a7802f1fde005400b8013008600cc0448065007a554403694bd277e1dc4a0c812d0de2259c3df898b17e632341c8898710120fe4840931b16aa007a1fcc8091c8d0e4603288ad269e005400b8013008600cc0448771025a259c90a86d4809b2e1c2d0403380da52f401e95510dce01349a787c113122cac5f1899116ca262c5f98015002e004c021892911a600cc6c58239081649cc1bc91e30f521eac1958ce904161fac35f863703421d8c58d85db1b0a126422194190bbe168400f4259847240ca105cccd0ec2153436041978f561e9c3738e210fce2cba026cd8b005e3fbc03694bd007a55443738017002a004c3df898b009a15fc00f8043176a1abc2be8196809b01b4a5e8d49002e0054009806d297a01344b3866704162d7c48c8c890fca00f4aa888d3006631445b282590e82442433386e7047238841958329239232bc2a784430c9e1d9a12cc017002a004c036804d12ce199c1058b5f12320c7c840831d007a30f45f981f9102a007c6fa92fe8417323400b8015002601344b3806d297a00f4aa886e70416420418f87bf040e0d144c8898918a22cac11c923f085a0992105c017002a004c0268967007a554403694bd1b622624595820b00da52f401e95510026005c00a9503126a0fa41988da325fe033c706801e84170054026803d044e0fbc6dc404d802e0054009820b130e0e447408015002e004c026801f005e3fbc2bf803d2aa201b4a5e86e71d1a11943dc898b21020c7c4be82590cf60fe4355851b00e608921fcc67b21410e4600b8013002a24d403694bd007a455caa8420b80da52f401e95510dce005400b8013009a007c3dc89891656262c48b8c3d17e600bc7f7857f1252234c01989c50fae3a340ba82d10a5a2cfc105893504723f1c1c889ab238615242fe420b802a005c009804d003e00bc7f7806d297a00f4aa886e70f72262c61e87d717e627140ba82d111a624a42bf8e8d0a5a20f44b58d5d10d620e448b868d00660e348bf844514a625f43a7404d809a2d7c105803d00da005c1fc83c308220f6c0fc908125524bfa208c3df007a554411c806d297a1ef44c88c510dce27dc4c98e7516ca005c00a80131252234c019826504ce0c3c2168433165e1ea471086bf0cc6153c71984bd0b110fe601e955100da52f41adc6e71885082e00b8013002a24d403694bd0f7a264c73a89891656262c61e86af007a554402188d30066362c11c8fc7082610442c58bb513c2506431b87d707a64932026c03d2aa201b4a5e86e7002e005400987c113122caca819305126900f600a80170026010c032803d07f205c403694bd002a005c009804d003e010c6c5858b176a065e4f08bc117dd05c637c835a807b)) (q (ReplayFast.packedGroup 6 0x36244f24dcb9cc229e26c7c3db146d362632a942100250abe2cb82af260d35c63c0878300252e564058b95070a1f3c2e19224972b165c3818b951715137e26f8ace988b362455c4b7f8b2a007400d85e5094617542ec81b516fd30e63878d2296fb1c3c59a953f06fe30e2406c63b1e65137e53a8adb233a2a7a261c6390bf50cd619a935723990b2e27f930a85732b9454d8aad14e2130c57541d790c6048a093c127188a2df40eb82cb0e261c5436e84df101a2b2c55c8a83057238ec56a8a971f2a5212622c1d705961bec566812796fa162c0934b7d83ae0b2c37d880d16fa311498d8acc988b2df4622880d263531165be909503ae393c165871509be2b2c554917b0cce36dc15c8fc296fb075c72782cb0e261bec38a86dd1ae2363c6228ab915062b345368a97207a45ec3338047063e2df26c7c1d705961c4c37d84df1b1e372c5664d8f9d9e35c40eb8e4f05961c4c38a86dd0cce3d1c55c8a8314da40f48bd8d8e9e8f0b2c37d871309be372a6c7c04716f935c60eb82cb0e261bec26f8dcb159532e69688a9483af0ae40eb4abd87fe36da0ebcd8f05961c4c0eb8abb158e2af4535892918452af6165871303ae1bec26f87151c9e203465c9095157932e671d8f7683af20347a381d71c76363c84a82cb0df61c542ce871309be203465c41d79e8e42548478d7103ae11cc16586fb0e2a20347d78a9115e62adc7a88a7a9f5f3d1c41081d69ae33d1c4068e3a83af42546c782cb0df61c5426f8aeb15c62ab456b81d71ae13d1e26f82cb0dba1c5437d8d8f1e8e3ebc7e7863b15e53f3e26f82cb0dba1c5437d8d8f1e8e3ebc4568fcf0c762a927e7c2cb0e2a11cc36e84df1f9e18ec5484fcf863e08e47ca91e329053d1e56b8a8515b22b8454c831f04723d1a727cd8f05961c4c37d87150dba137c40687ab1f9e0ae44aa8fd11fba3f8c7f782391c9e38ec7a08f479f2a478a727ce4f0afe0b2c3898d8f1f9e0ae437d871509be20347a390951971393e16586fb1b1e3f3c7f782b90e2a2b244aa87ab03ae393a7f9c63b15913fbe56c857f15993f8e55d857f15713f7656b857f15953f46542857f15053f3e2be8fcf024f17bc16584df101a38ec3e78faf0c6e2e4474a81270b7616f431491489f9f203416587130df6137c98d8dca9a3f17542ec8d1f036a4b1c2de4fc3a2b62b527d7cd8f05961bec38a84df05723ebc54d8a8715ae2b8c57582390816075c91f4faf901a137c16587150df61c4c15c8abd1f5e2a745448af31f863f3c5574fc385961bec6c78ad9188a20845664faf85723ebc7e1866705961c5437d82b90e26137c7e88b5f188a136ca414fd1863e0ae42058b531b1e0b2c38a8a850006362c53f857f188a2a0a7e1c80d09be0b2c38a86fb0e262af46c78aa514fa2a64a818a93188a208454b4faf8572363c45d89af1f5e2a948938a989f5f203426f82cb0e2a1bec38982b9157a22ec4d782b91b1e0b2c38a86dd1f2a2a147d1d12715213e5645e8b6518a222e4644866704724abc10391170976442255ecabd152a2a0455f8ac7063e081c11c91e31fe622e27bbcabd152a2a9c5408fdd157d363e16586fb101a363c0354c45901a31143ee4f51808e397a65cc7c315c22b5c55d8a8514de2aac5648cb915b13d1e56b8abb150a2a64537874f15913d0654c857f152d3c9e53f86ef154d0336066808c9e4b1ffc0db87fc96ef2adc1908aa492ab255456a498586fe0d92165c80d0fb61f740c587cb059601d416d85e508a10b2e406818b00e618a429b89d305962ddc1f944df901a1c1c26f87cd0fb61f740c582db00ea14e429b8f0b04ee274a26fc707101a1e943e587db0fba474c0c5845100ea137c16e8f0a85b3261416c86a49e2f179438084ab1646159c4c34e3d8e1238f2783ca8b0e822a1a00bc01714d93b46079909c86ab0d5424086aa9d871c3c6e442fd847231445b282691eee388216cc2fd05b20c6a75ec333066a02320ebc8bb03ad3a9650787e092db25b43a94ea3808a0492750c02f0c5d144e60f87db0fba00340c5851281db03b40464e839a5e274a731c4cd2751393e8bd91e29c8f165c74f4e438cf6407271cc70316690ce619c808c9c5f0e0c7634e2b867a000a590caeb1c56163459082b30cf61a8c5dd9237104538ae33d912f19c21a8c19c84830119388e9a986a29c071c4c3e84bd78246049405780e48d9b007400c8bd70d9a1a92700c76d0ede004a6fec5971975162638b85889b830cc41df4db7864e466c7e34daf8afe3f5c5694bbb8f5e2de639c85610e791f1e3be8bba803f0cc43e3801f0d021ed42c5859713d20acc5cf8db706c91f1e19880970562124c1dc8309014a1f1c1b48365260e44bc3da8b79044e1a1c2f080731f8a3b7c28d4b79812e0cc489787b50bb2089c3438b7900e6146c7e247c78662124c05f8b9f0b1617847c9912f1f45007e198801f06c60d9499083b9077e06bc6d78012803f0cc46db932105660da42cb87b50d0e0234a7680bf07761f1c00981b7003e023a3e3c0950852194c5de87c70bad36de1dc83bf17f606bc05280130ca61e045de87c70bae176c3d7855d0e7d36be05f817b173e058c2f086492591362ea138ce88b2f165c2ca808c9ad71ff43ff8f1b036e004a1aed26706ba16ec29c85bc9a9303d40c585ba988b4c344068c44987f12cc7e1931e8597) (q (ReplayFast.packedGroup 6 0x2d3c53f51a9956a01ac555890f27252d3e55686e30afe199c4e78a3d14120e04534823913aa24f44d091a1169d275640888911f6e3f4c2d189d501b620e28cdcaad00d62aac5548127156a202c55384730afe16843a0891d1562237c638876b0c6e1ffc2fd84f91dfe466a0c8c1911569469e2f787d0970f17bc27d46b78f521adc1bb4b33954e268463b8cc1156622ec3468b8716662aaa5c3c703005e09cc55b864f1d9e4792599c9a118ee33045598703134a39d44088b55155238bc53481c90cba18ec6de8ab691cf08048a5918a8aeb18fc31c8575156d238e2a882e9108111e675e83688323273c2bf85a30fae05d42d0852d147a0b446ae886b0bfa02c40a381910cba24f463b84790f7a2aca23cd34105db15fc2d08465024e2ad40208aaf05da2a9c2398aad0e0e5264558866f2a9229a40e4865d127a24ec49c8e13122e2f8c2fd8f330e422adca6d935914fd0bb62bf8127156a12dc4e78a3d00822abc176891d17e6204446f893b13423ba42fd865b0fae149c29f82d121850bb6093857f0b421c4c25b82ed11ce266c4d288df1cea17ec32d8b87088a14fc23c88e30ae5239e5568ab50afe168423289c5096e273c51e8a090fae0b440ba852d00c21a8c473867f0cfa11e443e80ad00122d3c89e8b3285db049c55a857f0b4227142ce84b7139e28f47e9846d121e1d047c4874d1aba21ac47f8981122e24ec4d68b4f05da4f843218ab6930315fc2fe85fb1302051c0408504921f2aa42bf89a11336269440888df1cea27142d0847308ea2a9c8d085fd0bf602c40b693270cb6051c29f890ea34318ec55b880b18fd466e32986552575465e984821b01e1465606780cca3233e243a38d5d23b247fc3f5516b8e964f3c5a051698c8200b432e515b8c8237628abc1750b51001e5f980071389455619280d70691452e3d387ab0239445e341868529d9350e19388191b0a21144d58d42a22306d49a35105892e18dc74a5103897216827e6c0f10f6928fe51f85a2966700945994c679f9a319a5c1cb831dbd170e06d85c2830700940c14f958dde3e524a1c01d128541ee75e91029f8316547e04797805e1e5a2e8c5950ba13e7e0ac8f9e9c17165ca1a45918b1a41ea1cfc22d073d03fe3bd8e0a81e3163c07f408d81e202320a9c153011905660ac808c81cf039c04640eb81d60232074c0e90119057e0af808c8193032404640c7818e023207fc591011902fe05f808c815b02b4046401b803603fa0b1c01b02c5006600c81628227006408950f1951e4cd456250e98bb6176432a8653055d437e19c8ce0a1b71c3c85550d7819e2712862c40b15fd3f067e085d4a14b00cca44806ca143072453c509d95a62aa463a8a6c945f28bc7c9808c82ab05540465099a5ee03b41b249c38b6e270c9744339866e0ce200ac1891df2188407882d500293d2673689a101be035c40888e11e9219c487050818cde25f4852507b81ea188c2dd506180aa04ea825d4a125d140f618f86670dc6419a81ac2390dc6445a816c8a52525407633382390fae26844d38e1310521d347108caf087210dc2a781c72295406e2b2923ea033024c5fd4f2386623c8c8d24b338bfa17ec0b684451665403e2f787ce90570f6c18f882a9ff31c0485d8f83021b043499b4ff5a40a0f6c7b54fef8962261a7f1c01d0962309a2a4c701095615246524fd18e0e1f427e7c58d25d216e42dd9391090a18c27e1c5eb1c053d1e2f0868b19f23c5e2f08c2884e7092c2f082728b371b5436c44a588162a92139c273094a1dd43b98f46894b092c2528fce895316342cd861d284a4d82252c24b04e6163478b4273849647bc3818fd11fc609cc7a386d30da2091c13884a527f602342c691e70b7909ce25486d904e615dc27a4f479e8e3f0c0094fe39fa209249994fd184963f3e9318e2f0e0600bc05e4e39870647ba125c06b1c72092a6fcc5930bd2043c6fc4f839e2e3292125c06b0b263f3c1258b232666193436a424b805e092c7d7908f024e3e0c1869253074a269c41490da9f07014c7e7802f04963ebc0358703024e0a340fc92531f060e927e7c02f04963ebc8478ecf024e08bc92983a5134222ec1b94fc38c9a166e2cd801b012a4eea7d7c22d00d53dde3d8833586660cd27a8c5d7234e04ca7a3c6830d0a0232730c4b11f21329e0c382dd06c20fca593c383164d04be4008ca7025e393e21080129967201c6084c45877e124c15b4c11a6061f6a5cac30504a12e2e1598bba93cb1c1c4a74861863e18222e2c597171617148f744df89be162c2cb85930f6615f43d781d1024e21844f28a6d15aa3fcc56990f119d527960e8812710c22d344f28a7920fe33225a6ca7b293e32cc6a549e583a2049c43089e50c76483453749e5824e31140e888611822279400b919d169616849ec8ccf19d61c1c35289fd08ce266c4d281f91032237c73a90d710de17f432e81c1028d279648e881111be26842fd85fd27261f5c27c813d0786208c1df955503ce4072430ca39140a272c5338a99152e2a545528aa30c7637cc49e893b102230f44ec83dd0fad005e6a585a1002e29c22e1cb93169a218226fc1270afa165c2c9858b172a279440591db27c648442e18c711b96137c5398ad9159a2a745198aae9b130f744ec49e59b12194c4f244df9d9e372c9c989a1133620448d084de9b13) (ReplayFast.packedGroup 6 0x1eac4e04e2b8f120b84249919b027a14fc2ff4d458faa3514aa9810f012a1ef44c48be318024f542008ce9210e18dc2c98c21096204a26a2c7d5031e1ef44ca8829132639d44c48be30f12318c0e493ff18024f542058c95298e10f43f582e9233530063b88b609467001c9ad44018c7626244c98c7717c639d477481d9080122ce36a8e6102be1a146898f7088031e247ae8400915b15fc74747898e961d1c57246d18c6e1f54009865328151006044919a869b1b5403386d886174c6418542b98c9a1924009424b8f3a3de43c440658bd2253a00bc24b1e0e0c841e88e6d040e1f5c4d088af0802019419e801706990196190833d071a410404382b91b7a0192200c24b1e0e0c841e8838d0faa39b41038ae50e8e293450c87d7134222bc19e938d1276235c01386fb010e554c0e49133127e100487d88b7229d0d36715824b8faa0e3436893d5069a421c70d824a8da31f540179087069b1c543ea838d0d16554c519935b0bc2253c70d93d485f34bc4621401790161bec00b87710f361e7436886d305f2155c3b8848d0c31005e093801715d22a8ca1f8321024e2a3c57487af0cca22b456286ef069a4714569434d8642049c574838d0df63f5c2f08e45101622e44d6834d27a922b63d781271fee17947fc880b0181005e783861306420f4400b880b0005005e33286fb186a3f5c63f85e926b60b1caa98d451c2222cc4568c01002d22b65a28fdc9103037451f41fb9022238419489d8810f1edc08a8a4d13be28643ea85e9010e0e0c8dd8ec710164d6c03593d5210e220489340879e0e1f549f48ae3201e08e41c080870c2607ec9f093d483f7102c80d40878faa4fa42f48ae3149a277c50c8ae5115a3234725838307024fc478387c30c263bd41ac83471f7225f40fd80cf27aa15f401790871fba414414585bd0b7605a40434e4b915a1f549f485e915c62b94763806b1fba25f48078c291de922b63ea93e91c9626b43ea93e90bd22b8c5728ec700d6403c8dd880b27aa22b47994e4b92a222e457193c307060e043e18fe10c261d5485f923f1016392a807c7d527d2403c9ea880b0bd21f3a807c7d527d23ee436e913e9d8f3b1c3ea900f234e202c36e87151f724f525a2c02f00d60e7c76f824b1623000c176493586522d12086cb110bb21754087810d12692c463d78b110b2d00fe25884b3007d466e8bb8ae50e9a10aa8bbc7490e820e3a87fc7410e9a29548b58aec9f9718ec7024f279342266c63b8be30f7a1fb431d8adc9b3f367c0d680189b3f54040d681629b03196c32e852b1b0102d605a9146999b14e4247482d999a1d84916404988e61bac3d38bdb040e08241009079105a357429585a9099603740244b4f8df201a25a1c31f23f52cce3b08bd293ff191420787ec8c0707e473642ed85da1bec0938ab513fe2ccc04d8a93129e180c55b8a6912fe218453f4b33824e2ad41768b3300822a4a599c2ed0c0629a455689ff024e2ad44158e3914fd27fe2f48a690c07049c55a860315520bb402092d68c07049c17689ff0dea2d3c5348b4315262ad49a08603134e20a46e285e1129e423a4ffcb431b3e2ad49a089ff15262d3c53482ed0c06269c4148dc516664c748474b3396662ab26cfcd1b13ff2ab45a78b4305da51241c289ff024e2d3c5348b4315262ad46cf89a1139e28f45048aa71e4e45da6cfcb431526180c55a4d89819e39b4449c1f911252d3e1768e2f14fe2d0c5498ecf024e2ad441593411cda3f2c5564b4385da049c0208ab493473e5c046490f83ca0892433c7010b263e0a17ecebd0f690bb6176886700d62aac55489cf147a282409391a1156a0bf408a93e1156e33a4440c00713590bf64338a6900d62aac48782ed23421c342f2894f16862ada176c867155201ac555857f121e2abc1768a931d9e049c55a934121fe2d3c73642ed9b3e2adc5538867155201ac5558aaf0afe243c4e78a3d1412049c383880b29b62ad467a8a7f14d21ba4023919b05da18dc6388ab10cde0bf44d188810fae0ca46c4519b90161c1c4a7892305fa199416c4d9f90ce2aa40358aab0c76449c4d7881105d92d3e33781f91c862ac2433c90f0e0e36f48cd8a7f235e2a4c8478ab7121e1c1c557823910ce17ac4db848900c652642798ab1092e2d3c63e4867a33629fc8d78a93211e2adc5578239121e2a9c83086e914d2011c0e48b4f24da219c0818d9f06f146be0938ab5155e466c53f8239211e406a8cdc90f0e1e346c2f08ab5129e386c55b4e8b8cfa0232487d19b1d16243c40591ad8e2a3f5a8cdca7f1d16243c556812710162ad48cd85ef19ee20ac549519b9d16049c55a890f263a2a9c53f8a690392011c2c585e1233618dc32e893d10c6048c0928103019e46a66e685bca33731c45c883a50206075e0eb89a09d172ab40938ab5156e243c5578e1b14fe1b8c7454e1b8bc230a470d4e8b921e2abc55682391d1618dc98f8b91092e040c65789591182423c1bc4e8b955e08e448785e10b162adc5568e8b0206176424b93f7195d3a2e5578239156e423c60ad1b319d12d3e4ac8b65118226c41bc8e8b19d1243e557806b15562d3c55b8aad155215fc33389cf147a28240938ab5121e3e243a6874b10722cfc7db89af0c8633a467d864518292d3e8cd8b4f10161c4c3e64b4f824e466c0358aab15522ab455791a906fe))))) (q (q (q (ReplayFast.packedGroup 6 0x30f400383a51e464d6a58cc7d50f1a4f546aa861317ee554c1be8bff03860b1c02781390e2e2c6420f80130aee129c27a4c158faa1e349ea802f210e35543098bf72aa60df40e182c70f7a262c61e89170fae0e941e18f2318d24d6c09e916097ff2fdc5ff955297ef1f543c693d5005e421c6fb863d17ed2ffe0e185e7058d2fde3ea878d27aa00bc8438b9d038632b43c481c91bee1ef431c8993132a466c73a882900f2198c71b90c2973b0f7c6234a5586fa31023c6c6d10f7a26245f18ded131630f43c4927b1eba1e324f0c3df188507ee25189e0838707ec3ea93d5096e005c0e193e906161ee44c48be31eba1b443ea81c327d207ec9ea898917c637b425b801706164f0c4c88b651666262c61e87890f1b3e248cd41fb8faa00bc84381fb096e005c0e193e906161b449e18cad162e1ee46aa831d131626444c98613187a2d9473a87d72972546c1ef878d2aa6001c9ad8a4da6f64dcc6cb89718a7249da3c6c7d503864fa425b801706161ee44c98e75190626445b2898b17e607ec36893c30f12072449f8e310ade18dc31e919b11623e94881858b26b507ee25b80170faa070c9f4830b0da24f0c3c4857d03f61ee44c58991132630f45b28c831cea1e349ea802f210e15fc9ad85e32aa624fc718863903921f5c31b863d07be3e948cd88b18d7e0bcc35d478d8faa070c9f484b7002e0c2c3dd8995105226245958be313222d943d586d127861e242058b331afe47ec76b94c70f4610aa0fdc7ab096e005c3ea81c327d20c2c36893c3195a1eec4c8898918862d945f18b2b07be52e40fd9087005e4f546bf882d23f643fc57241fb8faa070c9f484b7002e0c2c62183db0c261eec4c58c3d074a0cc43d5857f26b607ec1ed861307861f540e193e9096e005c18587bb1322314436891a501ee0df41b48f0703f246dc59741fb802e4f0c36887d503864fa425b830b0f7626445b294b918860f7c16889931cea26245958cad0f12554c3d5857d03921974a8d86370c7235742eb8103231d070e25b87d517ee421c3c681c30c26137c1ed831f03f615fc9ad85e124223bcc40593d483f7184c18f8017278634520e1c7d517ee421c00b93c3038617849ad81fb0afe0dfca6d943927aa19164d6912683871f545fb90870da230a478381fb0b16070c3d58a4d07be3bcc9ea849b05da540c1ff8141220d070e3ea878d0da23c1c11c9553002e4f0c32288b107be070c4b8849b27aa102c4f64a4d8f1a554c7838047002e12dc3e187d517ee421c36887ab0b0a161c52693d5093639741764a4d8da23c1c11c80170f123ee48f18741117a288452a8c51149e099a322c7d50da23c1c11c878d2aa62fdc843801727861e244588ae50e9a25c424d93d513ba102c3b18761085619140838c1492e30bb44b88db6916307ec00b84b70f863c1c3ea8bf7210e1b449e18cad0e8228645268fb927aa126c17693ef2a060f2c1938b671176441481b449b90160ab48ed90a483f71e34aa98f07008e1f543688bf7210e005c9e18cad0f124d6c2bf85c311622b9450c8a4d0e920a2c6ae882108ce07ec8c0895083f71f545fb908726b61b44656857f0f1a554c3c48f07008e170c4588a4d002e4f0c50c8ae50e9207ec49684b70f864abc710939909361c848cd85fb033a1802410c821253d22c63a0874d08e64b445108a551aba20862d083290656248c59d8d1708e11e363ea8bf7210e12dc00b80870bd21e343098c2919ee4184405935b10424f523c6c6d1002e021c37085e9096e4f0c3c6846508e61a5c9ad83590b163d1c2de88b11e0e033c6288b9d097640d23c6c3db0da2005c04386e127861e34103868b1e0d2fde3ea802f27aa1b445ff927b195a1e242058bf713921fac46c8a2114aa1d8c3d188dc97ff26bc5fbc01700d600bc25b80bd0faa00bc9ea840b1c2622ec368801700d617842c993c31e0e08e49578bff06f102f638a8f170d1602f25a2c4a308f645d2519c65317ed27063a48f33139246244a446d1a88e005e3ea80170ee24f543aa840b0fd626b461e95550faa08d402093e8802f1f5411a93e9002e4f544e09087224e26b461e8ceb0da127063ea823527d21bec4e08a330bc21f441398041070928ce3ea823527d2270400b93d508161bec71791a71e0e0e043098003243a0bb489387ed210e18dc2c58e61263e524c0af891e93831f5411a93e9002e4f541cf8b452aaa421c412d02513351b460208612802f1f5411a93e90df6202c3cd812f05da005c3098cf51cba554a097c80b025e15646b54401862610f211ac7d50f121ef44c48be316562dec6a2823527aa102c2008f5d19d2531c3f58c6b210e18dc8cd859305c20bcc00983790966390211ac7d5005e1ef44c58c3d210e1f5c1ef8b7b1a8a1b544ca8829132639d43c486d10c6e18e431e880523360ff411a81c9087a198c186830f0ad61e7c37f8f06846b1e243ea802f210e1b4431e87bd131630f43eb83df0c72466c03e8b7b1a8a1b541e18d550c260cc431b92c5267212cc40283fd0ffa264c73a951b13122cacaa98d950dfe1bf43ca8f071ec608d4739837926e6209451946d196f61f5401790871aaa184c19887bd131630f43eb83df0786351436a89931cea26245958be3122e1e2432d865d1bee15ac0e0842f2aa638ac00986d10a7a12cc2b4919b1b2a13e437f85fb1e0e) (ReplayFast.packedGroup 6 0x162c2f08ddb16524c7c2ec81b5258e2c22594cddb152234045758a7b0b1617845638047092e3b1c92c85bd0c52033c57f81c910560494552886500822ca2763c497158e29ec2328539098e3bec47e80cf10d2331a6edcddb0f1b162c2f0931f0bb206d43c64ddb9bb60e142f090e3186e452467c4ddb824e2bfc575804115e63564933801f28192086410874b1bb53a9607585ba9d1f120c86f4e8b85ae1cea727c1af003138be39c873d0ac2146a2f8c5f10e1a253c71783db0e1a1f5c73689a103f2454c4704d8987b636244a54e4b9eae3732720c12715fd38be43e8aa49c5702341b24a078f621a14341808d140d35162c585e11df625c42de4cf782f23362656d137224d1b1e34186850119173625885cd0d8e0bf262cc5ef030a03ac0994c33966e3ac41fe8c3316b1310637a8fe2866b1a0476a8ebd066a146425880a9130530563b4873897ff11b434c4bf781da03325d1c68d0f6e3ecc36f804315e52d6e5ad84930c2e186c2af801296b705745ad4b9d93fe21048ff916296e7285c64e47cf8f9e0d9a59bc58d138e3ac4288861f0c3600c40af4b0b867232ea515c67d161522ce459856d9df20fbc2b648b3945622cc62c8a7d8cfe3a2a515d197128316fc459c48b279915b677c82230ada0da43e7c7b116163af22b6cef9044616dc2b647c78662331477c862104463a941b4856d8d56405c74545458c7215b432d41ef895619e437b86d7239a07bc5b94529a176179c08789410ba90c1665d86f3048f266419c423594ce1f3c5508305153215141238aa314fa1f3c5508235153a1b9c29487550f7e262459595031526202435bc7fd0ffe107c51945298dce08e45338a39139628143df899113122d945958e210d823cdc3d486710d6e0dcc08284071b0a20d46fb4305846a2a743e78aa114fa00bc55284a50dce08e43dd8b2f132226243d48b6517c62cac67486bf06f218dc24b81030b261772123ca7d0f9e2a8411a8a9d0dce08e45338a39139628143dd8991131226545b28be3165620a4a818a93060a2a640178aa5094a091c1058ded2356531c6a383790eaa33a408386372516292c54d430595422e8c18244c999d22a92182caa113222d944c48b2b060a041c0828103132a20a44c58bf30dce08e451c89cb140a1324a6383730f520ca435f8e21092e153c2948a970b161772294cd47138a434408b910a89930ff425288050eaa4fcc73e8a9e860b1b9c11c837906ee0ff425287a917463cec71042358f9e2a8418287bd13122f8c11a9127154908d63e78aa10a522a8c3de89951052363453387cf15420c142948aa314fa13243de8ba3132a20a44c58bf30f8e040c11a47c78d9e299c53e8a39139628145158a9f0ef61a049c28b6107fa004c4cb8d470f8e0ce41268d97116528ae3678a7d1472272c5028771100a2d841fe80131a8e12cc51585dd049a1ebc2c588b383a2436454b89d9152908d65508ba31326320c459823494571e1425986db0cf23bda459c6cf0ef61a049c28b6107fa004c1bc822f0f8d08d611a84ab152a011c7ec42358ee22a84551812d046914a618287cf1542299c53e85290a8b3aac552452994ce3b2c3b888091952312431b865500ce3cbc7d38a9a89931f3c5e48aa0860b1f3c5508a7d153200bc55282470eaa129453383050d023b5426490d91529132618e87551472272c50280470de21f044c88989132a314468b8b2b1052478c7af91f5269608bc36d84970962132426383390a8a14a45498b1b119628aa182c75515422a640178aa50d5e29f451c89cb140a2a7c3af875d060a2a5402386f10f8226444c48993132a314468b8be3190620a43f6934b25aa47fc40f88f103923efc09284390ae24632182c02f21b212ac9e487b10d0a1b64001824d1526024c17f830511660f023e7c3850f9e3ffc59b8a99070a438c2f080031dbe0bb259bc3850f9e3ffc55284a514ce17d409390e31546178454b81c917391f3e53387cf152e2cdc0358a99070a0724093870715461f344058aa5094a2e7672b9126966f1f3c0358f4115322a5c53e8a9d04722a6c59b8a9508e609842d08aa5123a249c24d8b2b1052049c6c68da0966f0e1458cc5e51c051f3e1c28fc314fa0e1454e82390bc233e46e687d10f9e040c40580a9154a129454c91b3224d091e3f284a51799084612382108f1b4b1c8c3848f0b791e268628d6e8da31a04a4b4613830e0ef219dcaf1151e199c19d42f9802e2ba2163ca6f01ba2b220e1c32705d9021e3bb807d9c9e200200bc7d500fa4fa400b82f92aa6021c0e182c70da2184c4158d671e0d1b463ea807d27d20be4aa981c3285e0b1a17cc7d500fa4fa40e182c705f24d6c98e93d5022a0724368863b210e18dc2f595308da3070c16387d500fa4fa498e8b3727a90be63ea807d27d20be49ea80170b3a01ac851908685f31f5403e93e91016070c63f82c680fb2fdc5ce8789002e4f0c368807d25e21f5468c899116ca52e44c5878d27aa00bc8438cad2aa6001c17c935a8f131e2403b807900f6466a1d2d343087d0be63ea801700fa34644c58c3d0f1a4f5401781c3058e33ac17c83a50b16184c1e1833116324dec9b984930a7205fc3194b1994664da4278801280fb1f543c693d5005e421c5ce81c3058e32b43c48d550c262fdcaa9837d1632305431e86390f7a466c4c5807900fa)) (q (ReplayFast.packedGroup 6 0x3052216cf8f091d0cbe22390ac803700bc0318715003601ac1cf87970bd200bc552812715fe3b7c5bb8ad514f603743e8401b805e188c2c6812715fe018c00d85eb03c60e0c1bf8a7b154a07241ed820f065e423c4f6432f87b60ce414983fd13d90a4e9748131232602945c8420f88f64a242de41e3805e018c2f584fa817b1c5458180530525006e0178063003602f20e5c15f077d006e01787fb15e6083c0f18aff0c4223e400d9017039630b40358223043e1ec433e8afd154a2a4418f8b2f277a0ff40af9192841f00bc034848100c5078e3fd802f085a19fc0f1806300d64ba430f9299043e0c64785848900a60a341298097060e42120f1c02f15fa1ef44c48b2b13222d944c58c3d005e1fec579842d0cf62be43ea8afd0f62199434689f3145a17d419f87d70e921d1c1e189c325d22b54594888b156e0c9c1ea89190516357459f858111120cbc14e823f03c60dcc10789ab0dce2ff63ac8e20938730f43ea802f085a1f5c1e187b100e601bc31a8b570446270c3564b5b88ca36aa216c02f0ff62bcc5ad8afd17fa2a94a6092e915aa1ef44c5899117e6314460994ad0d462a440fc84650dce08e41328c430b421eac2168b2e96b700bc0318b5b00d52ff6017833d0faa1fec1ed8bfd00d6307457e4cd18dce2a425fec02f0ff62bcc74d8b5b0d4a2b1c0318a9103f22bf437492168ff700bc33c86f3185a2bfc5fe87fa985b006c3514c1d957a2bfa5fec6790de6530497494ad0d464df410d8999239a12ac6944b8386720efa5adc95d25d12ca60178aff15fa43dc5948ab689031c3c03441cb8d5a006e29c8465005e188456a801b0f6219e434f806b15fa0c140e58aa4860b467c1b480cf1a0d072e0178621003619e40358afd15aa1194683801b015223e4690802f0c422b5406780dd060a29ea00dc0a911f2348401794ad2a3a530416e82d500c62a445528afd277a0c7c00d83bf03960ef2182c6510f6219f46948e850bce033430385d683970ff419c8b2f08a64b0c579401b82be120c0178edf15fa52b40ab848100ea088c552821f15222b5423e8ac70de21efc4c48b2b13162fcc00d815d08ca19440e585a901ba0c1453d941f02063242445c02f16522a949ea8b5b0cfe222a5adcedf170600bc407865117fa19f40af8b5b1c4e4f5a5fecc132982274c69794b697071bcc0344b29805e3b7c57e8d5515fd2c3e3d98df10b2d13be2f384ef09ee12ac034435381e2177c9b990cb0b7a2c4c028808d00ea128c1a94abd9aaa2a924eacbf316ea1ab24e0c63d264d254e24f85470a9a17ea469c7b1063a2c3a44ec6510316061c469851901991dbe07585bc8ceb00743448e2e8be31d1c4e044b985ba061c03a44958ca2057c30d849516b5121e3b78739054a4e8a11bc2370ec610344a9413b8e1a30b2088c67b19b640ec3519237090e11f404b80a71c5d018e09d84b90e1a17c455286750bd612244db811100c613dc7858579183919d625c85f1154a04ec43e813b097217c4552809b00d62554570812715fe2b54579870d096e014453d8d590bca22742d185a1019e1194773867509e615e4251926717d2088c10d807502a64f5a44ec1c915fe29844f98bf3102224ec4d0865d0cc63e243eb863907ba38cc86145f1824e2bfc25c813b07b6227467589a117fa29ec18f85f10afa25540f7806a913b049c57f831f1b1112e60938aff09722a94575882b1521208619c87b4897312e4093804115fd1b4676d8ebc89732bcc09d942f0972356472044b9897204eca1785e5212a2bfc701801706bb162c1ae801e897304ec5758af30cce2a4411c942f14f61b8c53089f3145a2b540358955157a0bb484a8aff13aa26843a087d715f20f0c00f43538a6e13ba19ac6fb0c9d04ee720805509720cd456a813b277a0d4c25c833515aa162c2f486d10cf23104a4b41ab819e06ac09946d18bd22bac37d89990e821b4457c435380aa12e419a8ad502762a445798239154a0c7c4a58ceb019e26843ef88bb1c950cd625c8ac7152229844f98a2d0b3a049c57f833506a63b7c4aa882115e6227455287072a9122764a58ceb07b60c7c7a44821824e12e419a8aff0dea19e4aa487fb8d4a2a940fc8d8e86a712e4093833515fe0bb462a89a111762d7c37a86792a921a949af8aa4866b2a446808aeb0b3a049c57f8ac709720cd4579806b0cce2b844aa8f0f16aa2a94408838113421f5c1e18944866b2a44680859d024e136c9ea8aeb15fe2b1c53089f3145a0cd44aa8353154a1d2c3a6889c866b3b7c19a82ed154a399c66a89a08fa30bb41e8920889731f44548812715fe29ec0e48ad5158e011c53089f3145a335c1cf8af300d625546ac85c3147e0cc406987fb0e0e4bdc2cb8ce115f219bc410846708de12e461e897d0fae0ca41ee8182897324ec4a8893f09724aba410c66f0dd2011c2d0929f123a249c5f98329173621a449d92af256e06fc5ef47fb95aa2b1c53089f3145a2bac26d866710411f462c585e116522e0c3e885bd19f229f483a47d197061fec3e88cd11df52e0e59485e11a7a026c1c247d19652122c24187fb0b161784935812728ea2bfc3e883850136044457984b51b9a204c03a8d590ac62e0a3fdcb290b1617842ec931f036a4b1c2de848b1df6044c8c380c7024e51d43fd8aff0fa22bcc1c28d590222499c4e188129653) (q (ReplayFast.packedGroup 6 0x156e0938a290cce1abc01c803b0d862d944d88b250fd61fa417683fd0c7628540358741166e28820ebc8810ab6075c3f2803900761c1c00182ed111e31f45108ee71c86267c33d87390e7a1db422a92370b26437a447ca0512b2230417a455b8ab622260938a288ab7156c440c80b1459201e59592e12971156e357855b142a164c0358b0313fa00e401b803b08160de445e88bb16ca236463e911914423abc176455b8e0e00d401b954913fa34dc7ec41d78e1e2cd44fe812714521abc01a803703922df450281d719d514a6110800d0d5914265f5821f1df113b602b87d70bf617f4168852702de490a265c479160913163d784798cfe19f43b741e58dee19e42558ca50dae13b463281e50ab6165c4c3446986525362215c65102aa03320a7c2b3055605640a7850f00e90cfe0938adc848f403439b422994664dd204fc057004600d45a0409d87062e1a02bc09f048e296402b8a35067e0dfc1c18a39146208a452e8d1b00d60274524422980ae28d41238a5904520cfe1238a5900ae28d419f836d8e2a30da19fc09f048e296402b8a35148a01ac524951b127a24ec0938811187a29744e28c550fae33ac0678a3d078628e41988984813f091c52c8057146a027c1168a38813f0cfc1b68a5d013e102c1ed89ec86db091c1b6433f80ae28d41238a590e06298419f842b14ba201c5938dc9146228e47eb809c885729841238a591ffe091c52c8057146a08a61bf8229147109a62cb8263895614a2123c7bd048e264a091c5df091223ec58940a38f5e40bc2cb40a18ada16fc2458483233e11e203dca7d0b7d01e6388822106c61ec46938ebc80ef054c03a405b991e048a02cd275042603c202bc26314b201dc03c805900f6015c02d80a3131e1b9c3dc899118a201dc03c805900f6015c02d80a3131e098c52c86e70141098e13188f8813b027404f8a450afe2202131c07700f2016403d805700b6028c4c78263267e55641e58a3d0816126c530426391b6091e73a951a8143028404e950a84530f6c915933e814701ec03c807700b6015c02c84cb0856028c18e8263147208a452c812714ba0f6c99f850911b207e47b54229845241f41318a3901460c740fc824714ba0f6c64b933e848f098c12a80a303d2089416e82290de636e40018247147908a61318a39014609544e181e90451098e0518331147a09a452e812714b2098c050809f07fe320421e438f88f616e2134c0a30996016403d805b00f2015c03b842b04aa3ddc379917684c7028c12a86dd0de21b4452040a38146098c52c826903f2016402d807700f201ec02b8945071d098e265805900b601dc03c807b00ae028c1c7805900f6016c03c805700ee10ac3a088f88147222452c826903f2026c51c8469111e1bd4520867901420274131822f0dae125c04d8a39024e297437a8679013a028c35183db08ca4cfc46c88f70989223e0938a5d1d6a223a444c46914821bc413481f9111111a6255825504d219e437b86d71f521dd4234488b82060332134c2691472222c52c89c380b201ec02d807900ae01dc83e838f040e251637688889117222c47cc12714b9222e02c807b00b601e402b8077099610ac284c07b00f201dc02d80571cd645da1b6c12714b109a61348a59024e1422134c88b019e016403d805b00f2015c03b84cb0856028404e809f11f20e3c37686691b6226444c9899518a2320c4148269024a28c407b8a452ab20db42059251067d23e633c87bd1322345c35586a508ca1b7437b916491171ef44ca882923464cfa284c04114b9132e22384cb0d02095432785091ef522263dd8bcf216d044666d888929821a8c81d81110a62514477c93cc9113510469947978d021e3e3b4845f8e721e7422f82f70635132e26586fb14b1132e265899118a21e3a265c05900b601dc03c807b00ae132c6d8838e8f1f1b74050809d04d208bc3df89911a2e1b74340809d01461da437e86db1fb6290234dc47b0b7919ce34084b10db6175488885d889971bd437b8a410dba2964340809d01461efc4c88c511a2e42dc7f684ca8c17142c39d43f58cf65302119c673046632bc2a7849e83c71a048ef41e193ea197205ec7d707be1d2c41e40639c3e262200dc1e100c6049c38a801b15aa1e5c4aa83f5169a30a4552401b80c6078430580631e2e2a940318a7b063e049c57f83db0392006c57c825513e629840f18a5113da39b406c89a7080e20a421f8d7906263c04451401b80c6049c57f871504aa27cc516801b15c20fd453d80bd03c6072455280d107b633ac4f6899b134e423c203831f105239b421f8d7906262c8445088a50402447c8288e1e87eb018c0f0860a83c7049c57f80bd12962a9205ecf1700c5006e03181e1003616342dd80cf0d362adca9b85110a320fd453d81c91d522a9407c807506fe078c05e43f5824e2c0c2c880eb07ea01d418c93a48d370784031869b0c1629ea34dc01b03c216342dd806303c20454067801b024e2bfc614912f154a285c5ac83db0c363c7428c8c8d1042235c6a6869a83c3289c2f2878f03c22684093949e83c32b1c0318cd503c239023c7c5e9154a2b1c03180531f5e018c552837f15aa2b844aa81270e2a0e7c579944b15d62d543708667102225144d0878e83c32b5419e870f03c11feea8085dc8fa328944f58b1c890319eca3144478d02) (ReplayFast.packedGroup 6 0x2d0630f92a5044649a462585b714fa2d3c3544b3f84ea220a59dd05501992cde3a48747106d2ca674285d684ff071c0e0827f106d2c9e3a68f89106d2c8681e88b8963f07040844b1d87b24a9a58dcf5515992c365cd8b2b1cc92c0e45e88368edb210441b44698eda2b8a05ed41117f500d601a846880af015c05e47d180ae1f42530c0572485012601a8057009117c602b85f094bb00d402b8d8094b300d402b8b9c94a300d402b8d428597015c01a82ca91c7015c01a88e2949f015c01a916a9493015c01a901c800f00d402b8006948f00d402b9190882300d420848cb80ae232a209c0570825291602b803521c1290601a805717bd276601a805713b1060e01a8057030528f601a80572371287e02b8a1e9473015c01a8a468517015c1454a35806a4002518c0351fd128b602b906a9453015ca4e48dd806a015c46e4a27806a3eda512c057006a2c32510c03521a9287601a91ce943300d402b91d8942b015c01a95149423015c01a8da8941b015c01a8d3e9357015c01a89aa941300d402b8ffa940b00d488f4a01806a015c8ff413f80ae00d409f49fd80ae4bba2a5c03500ae152a21ac057086927d602b80351ba1275601a9050938700d492449b1806a015c527498580ae00d48f048b7806a22da41ac057106925c602b918892b300d48694945806a41e247ec057006a319a47dc03500ae429a47cc057006a42a247bc03500ae4342468c03500ae3f7a005c0350015206e01a881a918300d46c24819806a206245ec0351675222601a80571635211601a80571089210602b80351081207e01a8057103d20ee01a80571075021601a80570109207602b881c907b015c41e406180ae018241cc057107121a602b8b3e906f015c6ae481580ae00d441b47d380ae2c7a3e5ca9b1dea2a1c3048ae88edb2a74544882b15e11c1697a9029150d1b363668ae68db7208c29986748d9b2bbc333836a86770cec574436b95de2acc6738a8c84eb0c9c559426f9d7a1b6c73088d104ea09bc1b5469b99d22bca2b2c6830d0a41522adc0711c5d0bd66cf85d8858703a474281348323179c5ea84ab133217643428e848277015c01a88c5064e2c94674841520263b5c8fd85511fbe021405c80b7113e246477683a305864162090caab03222aa202dc39b074605bc86e40399d7a1ecc2f680f70d3500de75e9098806b00d40908a250ab60bd45028039006e0ddc02d89fd01ee0de42058a2d063a04ec50e858b0ee24dec3ef8cbb1b2e49544b8455b82422f2451240358ab600d45168039006e26245958d868ab7048488041e58d9a1b5a01dcd1d184900d65088121144a04ec50e8039006a00bc50a857f007628042ad81e51419156e09d8a1d0ab6286433c848c8ab728440908a25007628040178a150afe00e401a8db10dda262c5d884c797e620520f2cdeb0de2262c5d88bf303f21684232847323fa28620ebc4650bce079201dca110276287401c8035006e00ec50281d7141a043446089fc83af075c01d8a05027628740908a250ee21bac50c86791e3204b43f18a3326762dbc5b08a2921ee28220ebc121144a00ec2ad8a04807704ec50e803b02422894086805b13f9043638284ab0bce043201dca11005e28542bf813b143a04845128035007628340eb85a11246345c26386dd0dd6306c50c41d78276287423284731d262862090c13b143a00d401b803b03ae28642b28ff7141a1db44fe812114021bbc3e58a1108e6131c47e88691fb11f2e09d8a1d0aca178461a41218eda27f409d8a1d0aca00e401a803702421c0c5028fd7118228423b6c13b143a15947fb8a0d03ae286401c8035006e17a471d8a05063e1f2c3b68a008f971c0c3e9476d8dde081c6434565824e28a409d8a1d006e202c0208a2d1c0e28120ebc88903ae28142b282f483af04ec04d8a1c82771db40eb88bd0276286437086e3141a53cc500413b8eda075c45e86dd1fae284401c8035006e04ec3e58a0d0bd21ba44fe8a011d862814460c31f1b3922f63b681d7007200ec46086650cde199c5108a19117a1b043aa87071c861e743e687cb04ee0b62460d4b9117b2564460876d007200dc1bb8379064e0bb4205849b14591db645e89fd144a00e401d8de514321ef44c48b2b0d5e00e401b876d0dba1b943738d0f141a2804502804f1aa122f6512805b806a00dc0e4805a900f1ff43ff8c0714651db601c8037100d0dee53e86aa83af075c51280390076379450c837b1422075c512876d140a00e401b803b11f21b7437388f7140228b42058379117a2d9463e9143144123e60eb8a25007200dc3dd8807932226245b2880691ef00bc50a857f03ae28943b68a050dba1b9c50082210f7a27544c5437b83ae28943b68a05007200dc01d858b1bca28641bd899113122d945958e4906ee28243d486bf1d3e1b9453e8a0d111f177c8a04881891229f42de455b8ab61eea3b6c37b0ab7262459582f486f744040ebc37b1016075c50c8127145228b401c803b0ab6522c657455b806e1b843718a0d1402359c4fe81c9081635da1bdc80b145a075c50c8039007628142ad875714420dec65786e10dc6283450086c38bca31ba1bdca2d007200dc4ac8b65118226c4361837b14111b0e36185970b26518431d8a148d870cc4357912f0f6a1a1c361912714291b0e0358c3302be023430f92a525d1)))) (q (q (ReplayFast.packedGroup 6 0x8dc56487b7067e2b7c37a8b2715b608b452485eb1f860e041ae4a498f6e0cfc56f8b2714922b6a593c6f50e822b5a524c3310dea08dc5648f930b1620847cb808d1a8908de3db833f046d23767ae902b1af908de00d8adf0b3a1bd456b822d150a276c205886115320e7c56c86670dc61d3411b89dd0e961d5c3b08a4915b623741e183cb07be26bc4d682ed1072204445d811b003e21445a99273147a045407087ab0b4d224e0e888bc8b8b49646528efa845b08b456491ad0b8a2a641168ac9024e1c544058adf00360f6c67589a7105237845f28a6e8b8b08b478b8ac8847b0f7c434422d847a29bc11691bc8707043455d422d99f22b7c405801b11262b641168a99047a29bc1c185e90b8a4f6a449c71519f22b7c11e8a6f0dea2b5c4ed866711262aec370874d0e962c9caa48a98964f11cc67589a10d9620445cb82011421224e11e8d6714dd08f611e8cf915bd1f36674801a847b1f3454c823d0d862aea11ec7cd15321bd456b89db29b608b400d8ad90cce1b843a5874d047a24f449d89391c2630f45f1882d164e28647ae87eb0ec6210211ec74d0dc21d2c0e4847322b637cc6b688930b52168406980db0b0220dc45e8841081a1d8c11e8a53a5821faa449c91d10222f8c4d08a151432379a3e6c7b7241a0cfc56f46f58dea0b1c405801a86a330e444942c799f22b7c1638a8508160d4404d8a99243a406c3f584df845e1d5479743518e0e0d441638a8519f22b7c56c954914a50d4667c8adf0f9a0d4404d8a1309be2a621a8c7cd19f20b1c5428adf15b20d44529ca9913cf102c8be435195b21c1c205858b0bc230dc4f387b11d7a0d4452949e7858e2a1411c89e71176384c1bc810319c2176456d849718f9279e4d78d068f9b29bc67c87e515922b7c9068a99073e2b6438392f70f99252e9cc85f08f9b33e456f920d15320b1c01082ed066207242058e571392165c68042c78f9a30e41638a991127224c02982210e1e0dfc68292b091271c3c59a42c78e1e2cd44498cf915be0b1c4a548938f9a4a640298cf915be137c4f38a9889bf102c19e831f09be17848668cea8f9b33e456f8d670f9a2a6418f894b1fea033c44982c68f9b1c3c1bf8e288deb1edc19f87070f9a335c00d8bad15be33d454c837f0dea2b64537840b1fae2b2497b80210b2e07241768e570662341e4e48d0199c22b6a67ac94b1fae0b1a37ac7b7067e1bd47eb8ac9175a29bc56f920d00822a625d6ccf5175a2b6267ad415150a335c00d840b047233e456f901b15321c1c67a4cf98f6e0cfa101c203106d335e66b812715be019453781c9010e0f2c1ff89ec855b210459b408785da0ab404387fc80cb1c1c0324bad8bd22eb266bc70714661de4781942099ab22f459b4caf8ed6201a5c5cb8b0b2d260e4c183388ee706241f883648ba7436466c8bbf0dfa1dcc2e94ca59b4a3732129c095012612d400e8252992f162c2f0878d0936176403987c502264b1c69891ea875708e45a991e307fa0eac00d4c8f9e7e41825e7cbcf0a0923fe47f8836990f3a2c95a4c81a3a2195a4abc6291df21f644ab45098e221422639c7110a124482637c0f71df21f646104c6781e216fa01ec03d01e131963299368989708e45c34c338b164222616c0970eee353a3c8c0730f2130861be9376983b02342dd4c1b91960e7260ac385186d0b7e3f082df1df1042e08580cc97bf1ebc68480f08687529c1a147b389060ce209bc0f706fa17b402783ed25ce04da02cc7b300b12f5631b863b1bae2b725e7c90111112f2607b837d04421f3a5cec9d308a240542bd45cb8b9603324f3c9e72a7d2e1e769912696db087c5f5427d891214dc13e8bea969f253c0604b41a2ce1e7a4f3c22124c60dfc74985b50f9d25b611091f0926f03e453e933100e9247e65386aa836b06d4698489d80c225b23c4c1c918e61f02397ca991e562aaa286c67d0cfe03a2254c0b9021104e64f989e30eae279a098c6dd126e1c12034c58d01260574034801d026204e41988e7b036e06cc69d9173123e187c95285b30bb504e6034858d02721884a919124827304c40ae809302720ae62c682b9123e4c7a09cc13102720574049858d0572247c0178c21020612a43de89891656005c3c48aa289532bec55092811a8104c6034858d0a321a1c825912482532bf45758baf15e501a60ae81311a76188419c9173005e12a440781290556406416d858d0c3a1ed4340872f00d21e72254c15d026245cc19c8427232504c609483390b1a06dc0da8131113a4492094c58d0672025409481b702ba0f045b68f9e8273163425481390a1a2d3244ec15d0776464c2888611113a01d2286c50d167200c415592e88a1b120c33e801d095204e40ae80931cf60cc43518b4f274d12a60ae80930b1a25ec25492e922e644940db8b410b7e2d34286851900ea0adc0c391d0969b25ec86f8f9e9683163424190df272112a60ae858d0952120c19c90df251e464a254c58d12f6057425491930f620cc4351870f274d12a62c681b70e0e2d3209cc1b70b1a04e45a08b4d00d216340d984a8968305740db91730366163405484830672348406644a9984232ec2588338827305740db8d3b22e62d042c685b30b6e2d3403486f709522d3c02a8387027112a62c6815d1a7616cc31192a12512437c2544b4d812a1a8c773867d0251) (ReplayFast.packedGroup 6 0x167c139832718c6164c8648a708b3f3b7c84782ed00360c9c6318593219229aa139c01b00f20cfc11b82c7134a39d44cd88c3134220442ce8edf211e0bb4139847303b233ec20c85a10b521eac2c183cb073a0e6c0b682ef0292132e4368888867f073c139c9ad187a0b1c139822c858f16743eb806b1dbe0e7c9a04273803626b461e80170e3a1f5c16889170afe18ec2fd85fd0a4e05bc163911504e60bb2163c9df14c109ce2ce801b135a30f431d85f50fae0f0c4d98e75135e20445aa83db1be62a54535868b02f70e040bd407980f2006c2ce806b045a18ec67481e5935e26b44d988111cea2edc32e81c9000d01e603c82730cf21c042558bb903ca309a139c7010956248400b41cfa24e006a03cc59d00f23b7c11682c7039e006a03cc2c700f2006c2ce82ed21e626b43e6863b04e608da163c0790b3a0b1c139c06b04e61a0443342c7845a359c00d86c30c76308c53340798036167416384cb045a39a431d9127135a26cc61e8e750fae37cc1e18a6706fe01e2163c01b0b3a132c11681cf904a33aa0e1c105078e0f2447b41818302073a060c12701370cfc53c80c101361c0c16381c30c6e41fc2c98b2281831c0c163857d1ff1026e0e18aff01821c0c1cf8aa3058e026c0f1898d1b150cfe0e180c10e060e7c5518ad30b3e0cfc83f8c168e07030403581c320fe2b4c19f857f01362ba4578866715fe1c0c47089af218a1fb2381c31f058e1c4c55195490e29170e4d68917135e20442d1816d0bf911c64ff808911110cd65aa8ad2858f070c16390fd01820b1c23881c31dbe0e7c6e542c78bd20b1c23883351c722a3a19ac1c315fe026c0608ad320ca0cd476f8261067d0cd62e1847105da026c574831f158a070c57f80c115a60f144fd8e11115626345959033045e0cd22e1c4710182070c3a7447183860304035833f01362b4c832826115fd0b1e04d80c115a641945628ae9038629e43818af100d6199c370833f0afe200419582c7008e08e465584710b8626c42d089230a564b3a238c471093223cc5cd92ae858f026c0608ad320ca29e438182c7154630a45474801813603045698ac5038601ac19f857f15d24b4457842c781822b4c06e831f058d1c0e0e180c10e061d3e1cf8aa28e0729e456280c115a6026c574874f151e1c0c5a742c783860304569809b15d22bc40358667067e15fc8a840c1858e17840e180c08ddf280441b4549a7ba0232243c06112250b1e04e8487058e152438990608a932a3c578823903862bfc04d8ae9154632fc3898f951589121e37d82c7951e17bc04d8ae903862bfc8d390c507022a8ca1f831f0b1606ac5788ff9158a1bbc8638c8d1c8a27ec3328ab5104230fc7f741ab863e2c845a9409b890e026c0d58a7915461c1c2a482c70b3f070c57f859f15a515260e181ab14f2121c04d8aa3067e41fc2a48c1715a515260d58707058f17845a741ab890e026c55182c70a92015438381c315fe17a4688831f08ca200419f907f224e2e1c71689af045e040c4578f2f0daa41f413081f915a60d240d58b90900331042f487070cf2344c04d80550b2637e44c38f71007e31647b944878a922a3c38382c7158a070c57f8af10dd220042f4954915460c7ca868c4b15ee2b7c33d8dbf00d616446fc84870025200638387148a931c1c34585490e2b070c5a785e100d643f22a4c1c30e0e1a2c04d8b4f0bc2372c76f90fc89971c342c9806b0cf23e0a163c70d038617948628b4f058e162c24484ca858f21f4551831f1ace2a3c0e18aff15a6000c55a8edf058e41fc625857f1b162bc433285488b3f3b7c91d82ec8677146c39d41c38386179419d894e86a30bfc7bd433b8e26070e405834d0b3e1d543bb8779002628cc400842105da070c36e87150e0e0cea0e1c2ed069a2bc42cf876b15ee19bc405802f045a3f5c6d78ad319ce2a3c1a8906503864a7a2cfc34d15e2202c5628b850ffe1adc32a8a3307fa0bb417d879d0e2a1c1c5478b3115d222fc7ca866719062a8c5b38e3b092e29e48508c97008e04946738ad30b3e397a1a6c80b0df61dc461a88b5170a476c32a85c7069922d64058c488eb700bc20f82b1247a1cec29986328e1f162c9a8949686a31c3c1a88aa28e1f1c3c59a8a79116a19e4017822d19ea2b4c18f90270eb522d63878b3514f233d4569802f045a2bc45be8aa3233a249c45a849b05da0f14a434cf58e1e36f266bc67d0b2a3a7a652c67d08aa1a8a647c3331be130e62b5853a986f035c06f8b02980715549aa4be595fa2b1c5798a7b152208e499a44ad895a3c523b7c2d51df10a9e315876f02cf18a477c8621261a059c1534bad8912131474d4b278c523be431082a90ce929563d785ba94931c5c2bc84f68deb03c42dd46c5809e0df47688a54875720f4454435d8dda081c601422d8dea049c843822d150a0d7454c86f515ae081c0938adf067e202c3b58c710d8a0bb46b585590f360c7c1ac86fb11562b6459583aa86bb2c9c176835d15b2049c56f833f101608b45428a491c7629ba593c33f010f202c1c68f1b1466021a524d1bf18c50d76093804115bd05ee198836506c64c846e09019173e05ec00c816301d10cfe116835d05da000c11b8ac9045a0cfc5378381191d0cfe00d87b7067e2b7c1ae802105d90d763db833f15be0d7454c86f515ae08b44158a8486bb)) (q (ReplayFast.packedGroup 6 0x1a241168add06c22aac08b8a990f7a26246098b2b2a062a121b0c3610ed63eb21b0c689003a08b456e837b15560acc4bc8611078605f445a86db00e6122c1b08cb71dce2a640fc86dd242d0dee570837b15be261c591cb2704364f34245908286f7192c56c822d15ba0dec4c587bb0dba1b94591437b845a2b743258ad90d1243cc54c837b0f7626245958c1304b22a121bdc64b15b208b456e86dd10ce1b7c8a28a8506f62b5a591d0ab15752c8659089790c2206c40be801896432aac2c5877b9f2e261a325cb210b161dec3258b508a4b1a2400e858b10421492590cf850a4b2aac29286890b16192c3da4525845a2b742928ae094d719044c48be3165626ee76b8a0c935306f4083811e930f045c54c494f8e8a1d0c41b401187fe0f1418f898b131232344628b2b1f92209c6c9834700220e7406b819902922464437858110310d86933848b0d56086c1b08c66871f011c5eb427b81e20e3c13d47118e222db2497c0f1071e07ca491c6e70f7523ce1178cbe833f0c9c1e58d931f7a0e6c117819e91a708b47648adc917f2a6408b8aaa84870f6c80d831f048522d6a7a8e2e914f404c8fa81050fa5220618f8ed6829f08b43dd8adc80ef0ac4155814f0026142c955807690cf08b456e86f10dce1bb455d8ad914262b5a423c74b10d11bd60788c4d03e5084e10983610de91b16333882d149d04de2f686c5026d2096110865918ad1f36204888884af0df43888ee2822f0f14190882507fe1e0c4c58989132a1c0c6468b2b105235941a38d931c92173c21b800f04ae02bc08b87cc904b08b456e87bd24462652400c8a106251f360848313114e21723d9c9db059e20dc1168add0d2e1ef44c58bf3128a16823c1c22d1fc9131e1168add1aa608b456e84c71aaa2a62263c22d15ba315455583310f7a262c5f984c715c21d2c3a38ad70a5a2b6c2d0867b182615f43d58a8519762b642058b2e898f08b456e87bd13162fcc3f284c7066215f43a587471a021a9a263c52d0b410b363a5822d15ba1ef44c48b2b07be0b3434689db106e215c26387ab0b0625140e9837306ee478c1fe840915c2042400b8df70c6e39f2263c22d15ba1ef4263898a8d4f2b5c0178aea8b6b12ac2cb85dc8b132b4c6aa8ad0892b285c25c83be86f719fc353427b81e216e42dd848501de01d20f9c0f1183900c6310803106721252050d197014216d41bd41bf837e0ab2063cd97100a1ce41d8858b0e721cdc13d81f30156120c06385dc89d73af451744618f66234a20ec0510e1a26dc2f5848909e60e142c584a311024e0a018c62100610e260f1801686d70f6442341ab8bda2eb2019c1ab00650a2620e8d9a806731245778f590ef200cc88e425398563ce20d5cef905ba0b5c16d931b0f06387401793f503561dac643873908c234aa0d5caf507fa2acc9fa81ab0026396c0db8ecb04a62bbc3378ab31b6e0dac117858929ee178c2c585d684a715f42ee85d70bc6177c2d8838908a2014c6f182530d560a2438d41ab87fa2a843bc8efd0f3a15ec38b87090dfa13ac5468ae722722bbc0d5857d19cd1e0e9808dc28e9f108420f80130eee2dc42af873b074e1f7238cc4ab277d1c56496892e8e272e9c4ea47078482101c1b94703932a20a44c48b2b0812064c21c470193122f8c2058c6b1bda1b0c59788450656216c08446c38dce08e44dd87ba8047008c013826a8cb314349bf459f9d0a1772276c5710cb2232c21c44e3863e262c6468347132a20a44c48b2b0b9e35bc6e28839015e44c213ec7831465089613e822517d5135e18f91788893143435243939d622d621c8c9931cea26245f19168860f006c1ed8065060e162c19f430780360c1c31b85d70206381a19fc06b14da3fcc93e422b8026195c2eb92c7014a16ec2de84490925072e5bf833921b644bc19f925b2782109c0098e01062e0ac40e5871904560a343cf84d709c6382c2de41cb8396124c64095010bad0cfe2c58b730b7616f414985390c6605fc5ae43079352006a16cc9ff0c862102163c0af06e9094639c8fab0f41093e18f920e846f093c12883071f59073e33d8e470566481c0fb406580f2202c63f807910160194638816f8ed62ef45198c530ffd019600b8079010e0bb440580651c7605bc0e78e5d14e5073e03c806529b6202c71d808705da00bc116857f046e199467381ce846f1c1c032807913ca202ca6d82d8839f3974532406582de01e4017822d0afe16740e78065153a202c4f28707010e31fc2f48ecf20e22a7c4be88d71b19019603281cf00f2279438385e9240a0c7c03c802f045a15fc40888af11c246741ac866f03f2336c53a4065839e05bc03c831f2416019453941f590b218e431e8889021245e20e7c07902de073c11b831f03e901f678d91db146601f211bc80b0cca32bc9e141f580f200bc11681eb8afe34520e7c16f00f200bc116857f153a2a6c405849b18fe3b3c65c416f869a01e62ce8079046e3b7c176806b00360e7c00181f527264d0420a89a11336269c875868b115e230c41488fd1b1901e60e789b31cea26bc40889ad0afe01e42d08707003630f431d857f122e17ec29387d705a217f40b7868d0052119441b84ed1e161a8c435839103d619f447080ad0726051c6ec800684e702c40b6814680f301e400d859d067e08dc76f82c705da423c4d38c3d1052) (q (ReplayFast.packedGroup 6 0x23420a7c22d15ba012c205833d13b62b7c0a78ac90f7a3c9c26383911312531c16187d717c60f7463583c6829f08b456e804b08162b7c08a82cd15560cc44ed858b01ee4dec9b9853924ce2fa459081f9150a219c0a788d31886262c4c889890c820f7461e8c5117c61c04aa38ad9142a1d1c3f78ada878f291c53042c395be0b0c3eb4333880a270c219886d10d20afc88d42cd845a2b7402587bd13122f8c6748b25132a20a44c98e75072210144ed82cd0392371c21e83c70792238c7198836859b012c1168add0f7a26245f18405164a2cac1c8898b022f31ac193813b000a2342025c04b10620ccc56f82cd15ae045c54c822d15ba46d45378bc9150a219c756404b822e2a64418858b1556012c74f483180960ccc56f822d15ba045c54c82cd15ae276c56487bd13162fcc61e8f8918aa1f5c55583c307ba0cc441880cf191e0d941b482210716045473785a10a5a20e442880e119ae02b2418c22d15ba39bc706404b86662b7c1168add059a2b5c08b8a9913b619943d886790cf619fc33e8ad915b602b43c1898b132226245f98c3d18a22d9459588bf15923e2462a87d715560f0c1458b371062214402580cf0a1a2e7c4ce8e0d18d225141fe8f08809708b456e8a9906ca0da40fc8221150a0e2c3738239022a1afc13380e117de012a45fc67915b21e0c4c88b65131630f433e867f0f6219941168a7d117e1f5c1e18e78929b29f434f894c926707246fb86630c6e3e9245fcbc9150a219c11c86bf092e1bb67428bc08667045c54c822d15ba276c1998aab117e0f0c8cf85230dd901ee3d7856d091601ea376c7bd07070c9c1ff898b131226544628b2b105239241cd839d087210dc15f80b704fd0d563d883551d790cce57081171d022a62166c6ed06662b241168add070629bc3de89951052264c73a898b187a2fcc64481c9022e2a6457089db15be3e2471b87d71266018448981e1059a11cc37590b292f3150c32346ed845a2b741c18a6f0f7a265441481c9022e2a6445f83c307d210e41ff8aaa870708b456e83830dd61b7c3768abb15b20434542438395c2045c54c8933045a2b741998ac90f72262c1c187a70f524772499c5230e962b7c8cf8db887072b841998ac9126608b456e87b9131630f44c98e75132a20a44bc89870b02160c3d589891656045408b8a9913b60e0c21c87a30382427c41c438393122cac08a822d15ba276c38183ff15562cc441c885b103204241bb823f0462074c56c8a851baa0e0a4c3cf89038e416c56f84390c6e48ba4bcc333045a2b7456487b9132a20a44c98e75131624cc08b8a9915c2276c48c832702360ca45558987080e2cc44bc81c720b63a34331846d118222da598c74d1d022b7a4c3c4390f46071c4bcca3d1d1924ce199811705862b7c1e188bf9b722b823d9cbf30b4216a42c180e110a60b4440e42c3822a08b456e8ac913b61ef41ee83df13162fcc3a5883910a20b0c2d0838f97ce16a2161ca99022a08b456e87bd13160e3c542837d07ba276c1ef874b00c2244c41b89931cea1194239846d15760784027871703761ecc0e885e70586128c27947b38e9625148ee81831c190e3e1ee89db07be1d2c0308913107220c41168add0f7a264c73a899118a2262c5f98c890dda09ac0fe87b284d742d40f0804b086609aa199c22d15ba1a3408b8a990b1622fc56f833312f22a146d8898b19120e3c07b898707860f2c555833112660da456c81f9044e44243c88dac930f08b456e88bf15be25e454286ed18850e3e1168add117e2b7c4bc8a850dda29bc62188bf15be08b456e8979150a045c2ce89db07be36c44ca8829039238dc4c98e7519063e9caa28663107201842a1885112260e3c2b94979917e2b7c2ce822d15ba045c54c89db12f22b6436f8667029e262c4c88993187a2d946418e75130e2aac19887410fae1d343a583c307be20e441b806110a225bc4898b2114de07247188bd70cc607842a184bd11621d9c6584b2181ee50f24c3d0e7029d25e645f8adf045a2b7408b89791982262c61e893318aa2aaa499c58b117e2b7c08b8a990d1a24ca4bcc58b153208b456e868d157604dc53787bd132a20a46318aab12671fbc00b47e38d0a1f8a199c68d117e0ccc84348bf95c2045c9b58a988db71f841e190f8822f1b6c56f8ae1022e2aac3fdc80900f91e063f08f5305563be23a7c76b10121d3c3ff477b864a206236dc22d1aaa2b72323c647107624ca325c6890d0e1cd42af855d0ff63702308c6870e6d01de03b87368a4b280459243a9843647f21bdc10707521f021b0c75b1465059e315816686670ccc344801d10421dec55543338a4a0d84199837b15310cce199936b0a490dee08b837b15550cce1168add0f7a0ccc56f437b85662eec9f1433393161a241bd8aab21e62a641998d9686f714941b0868905664f8c3c0873886c32c8473e836115ae192c56c837b15be2b843088a990b163e5a308c22d15ba1b7c3dd898917c649ec4c88b65131630f44ed874d21e63d845558a4f0c8251821bdc37b0b161844570822d15ba192c56c836115ae1b7c344822d15ba102c593873d0e721f842b09237078616e42f1878914dd18461bd864b15b208b456e836115ae1b7c14a82b315560aa477c8ae10fc20f0c202822d15ba1eec4c588c526290dee4048c11263622fa1b0c64b15b2) (ReplayFast.packedGroup 6 0x38fc410422b8b1644bc036807510ae01a43aa8f930d0e11fc287833124b2260c2568b4729d24a2477c8497094612c4009810f172218dc13e801b0fd21a2c4d787c31c261f2c6588468839702fc7c986870a1e0eda036c58b225e178401882ab00da16e477d81cb0f620ce422a94a080db00c42c585e104560fac155807300da464c19c8b390c6501b6018858b0bc208ac1f582ab00e644bc1d6806d0c6508ae15583b9077a1ec419c94a11672116c17a40699f5a03c403482ab04561ec419c85e106771cdc58a850f162601d213dc5b91a4a14cc39b422b9f5a3f34340822b1f261e6403482ab0bc209ec2e2422b80623eb403482ab1df208ac1dd818b00ea03c47c9886713463272115c0691f5a03c47c982ab02a602fc42b807480d300c47d6806900da1ec4a1b833880db3e4c0af83c080d300c47d6806900da072e7c980bf078101b6036806900623eb407887b106620ce439f84550b7217bc9448a170c2501b60348031035e3eb47a9873924ce4c343d88687017e3272034c06d00d206be299873a80d300c4036923d00d101b67d680f10b7616fc2f58e8f215d01a639c803100ea3eb407887b10cf63d94319822a806300c41d983b5035e3e4c03480f102be02fc7e68ce1039608ac0368cb30c524f0419d406d80620ed403480f107663e4c05f8fcd19c206bc0e5822b02a6057c036860b0c6508ae52a85bf0bd642ba036c031076a0ecc7c9806901e2057c05f81af03961cec28d92370a6616fa034c03107663e4c1da912f0d1216342ad8e4e806300c4034806d056627a433a81271f0101b6018822b1f261a1c1d8842703961cfc22d8515263e195c210841f00d908ae078806900620ce441087310e6a0efc093822b1f02146c2af8c708e6321fc405887f0e621ada43fc731045623b477c8b070fc108ae9e080f1067201a4018887f0bc2109c115487f867203c40758799019a1e440d983fb1d311cc6078882106720ff43aa873103960efc21083c30036049c875809a90cf03c442bc5e1161101a62c583311f2644bc74f8eaf134603340d9806903961cec15583a723d5072e6b8922080d31cd46e092670a6614c42df4031805e01a42148031060237049338511257d00c62c6912f00d200bc214922110ae186c28c88210f321a042c6912f006200bc2e285e10395215e017858d225e00c4974948110421a047e286050bc22e442ea8e850156072e0e583851f8520c609387ef802e026a1fdc18b07f51e6607885ef1d491e0e43588368e5f0bb4559470f80362bf227ec50109fa2c0a380c7431071131e001833d1326320c4c48b2b13162a442fa83271c92418c48c81030afa15fc2c389551182206c5df885910a62b1c02a84c7008e07243c483c917ad131e0818a7b021203dc2f18133031e0612238c7bd132a20a44c98e7513122f8c4c588c5004e082410082071f4611c48478c25156e010c1e28dff15f23d6c0a2906314a21514504447193122f8c23888830cce2bcc8e08c2488e32654414898917c6262c646857f13aa16142c388a51182206c4298471156e0f1494983470392071c07144718c7630943f491c10ec211c2218c3eb055608620d2cb45067203ac7428e15019a06940c242a786720a9a1f1c86924fd0b366cc8838841b19ec39c8e9b029f1cdc803938a8097012c0a78a990f0626245958cbf00961e0c4c48be3041a33a2116c52d145908361168add059a2b6410686df0096053c54c878313122f8c7ae8ded24f622244c583e3000a00248c588e710fd0f8e025822d15ba0b3456c820d0dbe199c0a78a990f0626245f18f5d1bda49ec4448841132a20a4595899116ca262c64689db07c610c458e87eb106e1ae4aa2831f1ade0dbc05cc0b911a110c6205804a87c71b7c333834f0f46082419287e717b623042218cb0841b012c3c1898917c633ec02583e3029e2a643c1898917c63d741668ad91bda49ec422885b10822284442899510522cac4c58c8d0fce0c7c65f8d6f16a6173c11f8313041a10f41a481c921190f8e3c1898917c633a402542cd8096102c1664203881a3d7432e81d908622104101826485d32c7408a81c91262371421e810307ae0ba404888fb03a2165a166c22d0096053c54c878313122f8c3f6863718d626544148b1d1eba264c73a8b2b131632345f989db063e22046b785cf1082040c41b82cd14de07241f18ac9012215f46a543e399b2394455d42cd809608b456e814f15321e0c4c48b2b197e08bc4ca88291316323418f85cf1ade2f8c44087eb0eaa31ac58e8f5d059a2aac4ed811511a2001405c88fb12322b2433285e30e1d053e1168add178e012c5f1840b00963d740a78a6f059a1fb43f58c6b098e0f8c56f44c7839208b456e804b13b61ef46238f27132626541ee8e75105210f41748e3314290f8e0e4822d15ba0cf43ea87bd132626546418e75105210f421c82e911c60b2445088cf12120f8c02f81750cc630bc2b9414f859a2aac198833d00961f941168add022a102c0a783e9098e162c3e38b2125fe2b5c9908a851b621cbc849901913124f049cf8be319023d743808ad90bc64f743cc85d6898f08b456e804b15920b0e3de8989132a2f8c59588291eba1fac63582c31c1a10ce219884d058e03840ba92a6858f02cc163443390ae210484682f306f10b0e3d582c2878f38344ce82c38b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b9a0d1d0070f3e1b743dc898b187a38c40d1424f98aa29a2020c01b0cf61dac39b8481008229dc40381c9049e0a1c3cf86f30e162a34176863714661974158893d1e7a2aca176c01b0ed6010453b81c90cf6201c39b824f050e1e7c38486f30156201406394510be6183c2ea842117160aba15cc3db052727b48458e52850f006c3b5867b100e202457d848105ee0b4c519831b100a304c1fe946b13d9093e017852f0aaa1e5412740418cf61dac39b84810082013e384802f009e14bc2aa824f994a146a027c5e70f3e0bdc169831b009e13d427b84a7246d010600d867b0ed61cdc8038481052a201c4048afb008228cc1588d8305fe2acc13a879f1e5e0ffc1e5839b0e16231c79e8a8c808319ec3b58737100a0104a01872f08423eb40098597048b14542ae859e8083006c3b58805071a2dbc57d83cb064e0ff4017804b158604544f587d71342266c40888c307360a54983848115ce42bc5aa8ad10bc64dcc2eb8aa10206396c020882b15de2a34340892a845711ec23141e780364fa20e5c02f00964584569407780ee1ce2073c0e7019906de3b381b5903e25da0b7c651036e06cc30e8bd9019905666278cf10d0e057a0a2c5a10b46036c51e4135803627ac5598af5028a050427e412787ca0a8c6e0409ba6e614e4590927525f6499c96d4087810e49743de801b14ee31d457d408795262ad46aa872e80cb2bfc53d870f13e601945758087154a0c7c04e898b191a0d3c04d80cf06ba0d248878347152207e41e183d919be1f840258ef908622be4334891913aa1c0204dc09b013b1ef4387409b95fe29ec6198ef9057a1f7c2f18b01010e2a944f9898913262cac73a809b067227e42298103021e3a5426b86370cae14f452e409b94f61f7c2c5942915fe29ec61981670fbe11943158629010e01942c58e85091e03345df815915e64ebca41408780ca2bac387833126f64dcc1f48b2101ee18843148ef90c5611945078fb328124c849528f4503f2262c8499019278232240b192370d32123c39d866521b23a22032c06500d70fa43e340658e1e178c2c58aa5063e1ef44c58c8d00d6033c89d806480d7006c0d585e30b1630cc3ef86290c56120c19c81671d0a4e6c0668159030a04d4099941f050e3262032c0cf0fc216dc23c8e708083199c1e283ff1ade31e445c81c7191a24644fb85871469007e50485fe803701ac1a6801f05da0104001801b024e026c032801f05da01040438a9721e6101446b83cd1ed2012c2c985e9049d021e00d801f024e386c04d406b803e049c04d804100d6021c00d816f013a3b3c2f08edd060e36320b7c087008205ba043c06b0bc2049c04d806b263a2794043406b824e026c0328041003e0bb43db8a9700d6315402589a1115e172438781e70bd2202c093809b00ca007c17689e52376373c565417b805e012a020c17b0082049c0f34041808217ac886801f05da162c19381270396026c00d908f2122431a054cebd048a128c0da8bb480830104115836d015108ae020837f015105ee0bd83810bd213ea0bdc381008205ea0f3c09b00ca007c17683ff2139073e36387b48083049c02041cba63a0d34054417b963202a20b7c01f162102a6093809b00ca007c17680a91506547c56640a9815205ba043c087002d05be00d801f05da0c9c2c585e1082a431c61e81270136007c62a82ec8183557c6e340a9810e178409389e50fdd021e638880b02dd01e60f38ef080db00d441c401f803e20c4060817b01523b7c036801f024e021c04d801b00f23fcc5678acd15062ae48bd86e91d81030606080a900da1edc0938b7d013601945668a9707b60cfc0e5417b818202a403685e502f6049c5be809b00ca2b3454b849b060d05ee7c380c101523b7c025806d003e0e1484a809b00ca275c5678acd1506126c00d89731fe62034625874914b626b43d5832906560f7c48b84fd0bf503060e7817b01810896742939a839f02a42f4897f00da1edc43e8127013601945668a83152e0c7c30481cb89361c3a0bdc5e912fe0194054806d159a45ec5418ab900da019456686e9003e2b3c76f849b00363fcc76040a9815219f424190748153162c4bd817b067217842c5801f039653b42dd80a900de062c62240a98b16072ca76885700ea53142c581cb29da215c03a80a90bc216f47428339039e54ac60a41cf8bc2346c40940a983963a142c594ed111e014c2f085bb0b7a215c0bd833900da007c0548fd105260ae47e692a524b60bec34f828d0709072e0bd83390bc2162c036801f172217640668563011a03bc07584b5136e1c3409381cb1f9e1c4420e41cba1ca1e44112863282f717842c5806d02f602fca80888f235105ee2c5897a80db05ec33c806d1faa120c19c8d9682f7007c418412f80aa069a020c041013501b60368065018101b6060806d0df61dc4405812f0f3501b676f804b0036449c4d68c3d073e33ac54b401f810e007a018d2b90211007e093809b00ca00c476f801b1fe633a44d68c3d19d62a5c3eb83c3136639d4020806d003e1a2c6f98a6c803f00c476f817b003d01b619893c7039d01a6410824d26a100c603480310b1644bc03681cb02a609f20e5c58b0bc22c4c038868708f6120c22a84530f1a53a42ec85d50b223f0408785670cad01b62c5912f00d200c4036807510ae072c115827d8672) (ReplayFast.packedGroup 6 0x30f46b186df1986264c73a87d70e9a1d2c62a83df10d2242c0728aa90afe3a4400381c903c10396020827b013201b4017804b209e1ef44c58c89187a358c36f8cc30e961f5c1ef874d103a214c434890b18aa199c4c98e75190626445b2833d0b3a029c5348e3103922f5c2ba863d03c2198c25e88b11111029e027804126f604dc9b98539085901b600d804f04aa026413d8041005e012c57d8ae700da51ac61d88d7003651ac3eb89a1115e2a84577866713d60c7c72688e10402082416b89d5038e40b2036c01b005e09ec57d804115ce013c04c876b009601b45598c55079626844cd89a71022230c41480a715862d54568827507fe318c1cd8a77052a42bc9b940a780362bec5598c55134e20a40538137051d029e00d8ab318aa266c577866715a215fc59f406d8036013c13d876b005e3eb45b085410b2e039431b880517f201b456184a726d215dc2e881a90bba18b42b481cd29da5404285807524ce0632036c01b0ed6039431b80991f5a201492d83fd067a00bc13d8afb15de010457389eb009e095402580a707be0f740368ad10afe1d2c109406d803609ec57d802f009601040278ae70ed63eb42cb80e50c6e20141fe809924b6029c1ee83df07862bbc3708bf9066227ac5178f9313462c841b4864b289a0d9453b81f904ee1cec3cf83b50ad6033449f8103127a1b2c45d874b137e01b41ba40a7814e1f5a072c01b0ed609ec0208afb005e01f4198808701323eb4402925b17f20ff42cb833d15de2b9c4f5804f04aa012c0f687d70e9a0f0c1ef874b10722144157859d145e3e4c4d18b210266192c0568a77127a1cec07281c910c60ed4445811e855f006c4f588390a7a199c568857f04260f8c32d8a271279084e33386e125a23c341948a1e83db006c198802f009626844d288111cea029c1e1813315a22d546f98ac314ee06a625385e70ba904ce00d8b212505029e00d89a710522684408833113da10dc0e4830d14ee0df452f8ac316aa2b4493a809b24ae178c1094087805e012c51982870562487c1e1873b027a1f5c27c83f90bfd013e00d809904f601043b5802f0096013c04388050c6e029c1588f530e721cec1e187b109f2487c09e85ff125a245463b89a51a321f5c57d40a78ed6021c4028637009e026413d8041014d030e00d8afb156a2ba48018a8e814f006c1709129012e4bc47568d19139e2ab45578a7f13261d3411c8e751bca2ebc2a78a5c812f006c7ba8ab2810f006c02780970ed6024c9c382af013209ec020802f07fa107c60382fb1dfe1ec4343851b0f8a14bc77e879f0ff21c6c5218e8529da0e2c1b28086809f006c04c827b00821dac519880507fa013c0538bf9002606cc0d4912903da1b7438d84d909ba290c2be858b260e4c840618133019e0bd400d86cc85eb3ab47068aa88187006c1c580c3010d07b63b58a33100a013c0538013036600bc0f692ad00e614bc6a741ed8ed620145fc80990e6e1cec95a87af1bc60b4c26a879e814f006c04c80410ed6129c2ae85570e361cec3cf82d31859013e00d876b146620141fe809904f6010402781ed1f5a2fe42cb85dd0206029c3d8868729da3a14a7582351a82504a053c76b0e6e491405341ed809e1dac519880504f601042118e5b27ea023c99793070f5e165c99082a90e6e0c6c0f691130f3d029e2aa8c2c809f006c3b58a330ffa026413d80410f2a1c6c027801d0d123eb439c8737014e07b6519880507fa00bc2118e5b27ea023c874851b0bce01c43e28a57010d013e00d871b0dba28cc40283fd005e165c52185d5011e040c2f385df039a004c31685690a2a5404a76842303da013c57886c3151d013e28a850b1aaa310c027823483db006c28a850b15f62b9c5468a77039220ac4f68aa1009f0f0c325804e81331dac04c8fad208a2d8499d82f50dfe093490a40ff8f06051a04cc0ff0ed61a0439c802f0132040417f81ed00e64ab42d789208133006c07f868104f60104017804b174a485404c864f08b61b741838afb15ce2acc5618a8d18aa268440888af16aa27ec568830115410c1e18387b9131630f49c98ebd1b2e31548108aa9154e39bc7484307805e012c55a8ae9158a2a3c660898b17e6323419a89fb15460c0675e8d9685eb1a0417a42f7923227dc5a98587117a33fa17ad04505db344c00942d7803616142c3857f0f5627aca358aa110560d6451a8201041207244ea902c850f28cc3fc8f4e84f736e440487db04f61d3c3b5802f03160fcc16d82d705121ce43438d2b0e7509ee404874f0ed633943ee87db233e1ffc29992b4848b13e42ff41a381364dea090caf11efe2ba2063c6370ff9013e0c688b48083010433d876b0e6e13e4240802f100e2024063804f200e068c122809701260c046c19237055e20143cf86370dba04842f1827a824300bc02587b913162fcc61e8917024217ec2bf8c5515a509163b584810cf61cdc0d1802f1466201412292370c1d09163b58805090219ec39b93f503472d847d682b10026165c5198244818f1dac33d880710121cdc240802f03462014a0180c708423eb41da83a70762004c0e685971b2e14542ae850b0bba18b445a92c70319031e3b581a3100a500c33d87370902029c35286ab20fa1c24063945083471dac33d88071012010439b8481005e18dc51986530562360c91b81a30e12)) (q (ReplayFast.packedGroup 6 0x11c6312804a88d31934025445b8a2e012a22ac649009510c628c804a885b1444025442b8ca2012a209c59300950cee2c6804a8047008c51442338b1e0cea004c009046509be3d8826e80030004209436f97360dba213ca392305107e2f387c8824304840ce441d8e962892054c039015110062bf85c2851320241444191821a0642107c58f041d0fee878819c87f31ef407243f390f605821f5c34d1b4d039e2cb80e6879b1c2c64c43b78ada25021dac025186d0ece2ca8672876314dc4774027804e29121d6c02914790e9e0138a1e873f01cc9524393805228c21c5d4090e1d044633d8110870f1a0c9a841fb8bbe07ea1c2c679140d0e0636e914486ff162c447437986fa20921b6c7711e5d0cde314917082cf0cdc0b3436197461c3a021c02f00850d66930819c869b3ecc38743499816074219fc4531cc50b8e30e804a83b7076c171431b833e1e6a073ce8501cd0c2e1e294a28037006c23842e980360ba2183c01b21d9094e00d82528067006c019430180361622094c01b02510bfe00d8bd485f7006c9f342f5803653aa16bc01b17c909d600d82748123006c04842af80361f42148c01b1399010e00d8042851f006c148428780363ce2141c01b283d09ee00d941284ef006c940422d803651aa109c01b225107d600d92fe83e7006c69c41ed80360e2a0f2c01b1519074600d89ea8397006c57a41a980360e1a0cfc01b101d067600d8afa82df006c561416180362b420acc01b154103c600d8a7681db006c57740e580362b9a065c01b0e3502ee00d8afb005e1c3c40780bb0c6e18ec025859301961d5470089cd181a05741fe861d0c2e43ac28887331c4e45bca3540cb803600bc4078afb15a202ec387863b0096164c320863f0c6e27ac06589a11336269c40888af1176230c41480e51566273420283cb01e2056409e861d0c2e03b42888e2703a201d40b4816111120bbc13a839a82c321b44ac81490162168a0acc01b156609d41ce40ed80361c3c55984050b262bec627861d0b32185c2888ebd1c4e01d4076842b20aa004c212819e81e3006c57d8ab3079600bc38784050c7623f455040e582b23eb45ac80f101ca389c1fd859906720eea072cb5901e2389c1fd8599067203920acc59306620e4c7588e2701e2187428889c724ce0392078d48102bd039662784930b3205bc00940cb803600bc387863b009618dc57d89eb19d631543eb8aa10e5e0f7419883931d62292c7138ae70e9628541708159002630340ae8bd102dd02ee017870f19d2006c568802f0e1e4454397804f13d61c744d789ad136607943658811112230f473a804b19d61f5c6f9865d0cb62a841ee8a77037615ac2958eb110d229843d9882f12161a3434b84650d260a4413593c92742179c2778a8d0f4a03a41418f6c814f3d7404488408133001c60240878bf618040ce80ba80db14143004057897a22c2027c3df038e394a020c0f1011a07ca017c09904f601043b5804f00da03947d6859703520cc401780a703da015c7c989a314e62afc57887bd03920c2c6218993078639d4a26836506d2198c13b8f20805f06a43b580e51f5a165c03e806d04f6021c01786871f1e12b2043c33116c22fe40098805243e18dc09e808703963a5c496402f80361dac0728fad0b2e194c01785770aae17542ee8e850be500be3b580e50352013c017827b0c5a194c7d685970082032c2e085d7094e1574a7684910a760582065c653005e09ec316804f01ca06a42a0876b1f5a165c0208821019601d40768161a4ce0cc45f48365289a09dc3cf40cb8a1614ec2b484cf02c1015e07281a906621dac7d6859716c209ec0208f93134607b40f980570b7e123c73990af0a6a0ac451980130196201202bc0e500821dac7d6859703520cc47c989a304f607b40f9806d2632026405387bb131632246618a2f0cca013c2a08b610fca1c741b0875b100a004c1fe853d00ae14cc29b81af019715a41da85ca80af1eec4ca8829132639d44c48b2b13222d944c58c3d191202b4198926700ea2fa41b2944d02d2054c0fc8277019a1e7c081856b06f208fc12081f50d32015c3d1822c80af1f5c1ee874b00ae20e44ba88190ece032a0fad2a30cc507ce0f98ccd0b7907b65b08fad0bbe3194497875b002506a63b580e500fa0e34036804f04aa026413d8041005e012c38e81a9180a30f40f68ceb153907b661e87d7187a3224017804b0fca1c741e183db27e20f7c1ee89cb1d9a1d2c36f8057107225d40f6831d065200d41438a1f100a1a644df8bf908da2a546328a9683db1b7c3dd8989165626445b289190e0e27540e6c23f1e6e37942a78766835327bc5748af115461b7c333831f0f76262c4c489951912323448b891913ee2cac414834f0b0e1c1c0c683d9145a5514293852d0d3208044ea88c110de22940fa83130bfe35f40a3418d8b0e15fc18f9217040227544529293038e072451a40e580da026413d8041005e012c38e80e51d9e377c4f78ab515d22bc47d08aa3078a1b7c33387bb242e262c4c48201118a246459589d507361c1c81840e581ca010413d8099009e01b4017804b209e1ef44c58c89187a358c36f8cc30cce265441489891656095455a8fa1064e0dcc48c8707047e15fc4ea8ad3114a029c85081338f461002072c04104f60264036802f0096413c3de898b1912) (ReplayFast.packedGroup 6 0xabc4348201203d1156387863f0c8218ec09a81cb0cd20744202845501da0c1c4e489af135a238484b88c51086160c2a4829b053a0aba2a4c39b1af60f2447f44558e1e101431d84130c7e190431b86690d1a4f7422a8ebd0962177408185490eaa1fac4d788bb1c91152625884410cd23e441c386ff045e09340f28db705c23e2c2c182ae88ab104c9ee84050b3a07443da868308aa024485d85dd01d20a3c066813d09aa4cec17088891082148446588a11dda4a7c46388c512b222ec46b9273249d115620987b50d064f747429501222e135c17a849b08e2467c7968074827f072c063801f026a04fa185c46908aa004a13fc0df102222bc2d38697203d04fe09f870e82cb10541858ce8827f1d143a18669027e0a745d08005082a07442bf8ce9135a26cc4628e75074609fc32e413f882a05943ae875f0e462e840e885830b02251440c8837027e0f24a6a416583a23e743f98945136620dc73a905a826b0e3413a40c1919a0e8a040c1b102c9007e34681e702c2072c063870f0e8a1d0c00f833b08f21f841e180810e5e101406085490b7e16ec29881348a931c3c3978405039603b44e489b510520f0c19d85630aba16e42f18566818311e43f0833b0d1a156c0c385630aba16e406084d71bf6178c2ee8a1709621522060c72f07861c3c31b85e3018203c22b3cdc701e1158e26c86c9009515763948e872a5a135a2adc70f08f21f841e1833b0b7e16ec298872f080a04d2298c7290a6239cc7cc84d7279a3eec0be8f04826b11e419d804b05fe04f497e87ec810311e43f083c3039633149868081026a03c22aacc5f09c337a40ac422b8bda31ea09ac47906761c3c334868d03a2178c19b8c330b7205bc739847f09b20bfc075845508d2004c17080ff01da3ccc37089b51dca09dc4148521087103fe3429496810309dc08a847906761c3c6e288d517c61fb431b82ff09ae14c450b814c803f1a340f381cb018e1c3c3a287430c76007c09a8081081a1fc44d98e7501fe37cc17080130e1e18ec20687f102c226d441489af115e1cbc0e5866901e2000466283e90662343477c82d5203103fe387863b081a1fc44da8829136639d44d788af0e5e19a46f980f102c21c3c9e08001198a0fa41988d0d0ede3caa000c63b03a205646c58001163a275441c4081826a1a340f38161003e031c38781cb0e8a1d0c33484e1039618ec3f489ad122e13fc040872f03a217ec2ff822b0b0e071c07f422b839613fc29e863b0fd24cac4d6856f122e210c0b785fb0bfe1cb42be813d052a0cdc98684f5077e1ec419c84a30455138609a84e08a43071c0e0876c89c3031c387863b03961d140e88ca114b904d60e580c70e1e1d7c3ae874504ee1c3c31d81d10fda26cc73a8a5c803f031c3878645018e1c3c202838d0c76072c3a287430cd20744462891709c2007c39385210269007e063870f0c7607440e587430e8a138442189170cd2007a270c9170c76138209ac5fd026a3e72290c7ab0bf20e8a00fc72d0bf60a742c2801e89c31d743af87210bfe050c0a0876c865b245c462912d02824612063c68d03ce2024063816100671f740198dc2818f05ec346857f0396079c40487450e8619a40e880c70eaa1de43b8877701da004c32a807d223a1cbc13a83fd12324a7c3d688e125a22544349846d119a24b46588f3712a6282460d88ea818f2024063817b0afe20243a287430cd2074435b87ff1e4a1cbc21184e11dfa24ec82e41358e5e0cb409a44e1922e138428085fa89c3245c48c9161065a2822250c0d307590bde3ec8b6285db1e1409685571a0a1bcca608c2c85130fec53c4083805e05641448771010618dc7658aa30f7a262ca8b801716c21b3c379867905d9020e0ac808305121dc40bd802f02b2272c32d865d0ad6072417b8aa30f7a262c0039517002e2a5c37986791b2e398419c42f785123b2c4048c491dfa28ca144c02f05110a5e1b9823f09420bda144c289153613840bd828910122a7c0ac8a9d15361b7c4e587bb131626444c48995118a2d9459588290a421eac2bf8a97260a1f7454983c3001e0ffca818d93047e0e6c21b89d5052e2294189452182b22a741448a9b0dbe1eec4c58a9f12fa2024290807d152514861c68ece85132a742908288801f19bc00793968a7719bc3ac8bd28a6f087c10c428982b200bc54f866f02f614dc4048db91b8638740c587bd00ea1414782899105ba0a245b2916d152a255c2bd86e50e161e843aa95328a6f41a40ac4521953a00bc54f8159139605ec1c687fb15461d1c3a487bd131626244c98c3d165639d43eb83df166e0a2c434886b0a421eac4ea8707047e0dcc204842f111218e432e4521922e24d44be832b09fa021a262c4c50d45147e2bf91b10fad146e37e859703211466124859a8a2f00bc00b43af8dd60eba288c58b1a3d08ce343823280131b8c004400186460002043c7ab010d02a62ef80a880ef3eb403b43b7a32e0eda285c5f50c6514162fa862e803317d400c41638bea058a27dc5f50c5913d62fa851e89df17d428d44dd8bea14820b2c5f502c9012e30d804a89b3185402544d78c2e012a26ad4d70095057e0af804a82ab055402544cf8c0a012a256c61f0095129e311804a8937189c02544918c1a012a0a8c15100951206303804a82af055c025415d82ba012a23cc6210095))) (q (q (ReplayFast.packedGroup 6 0x3c43d5800b01ca072c0e880710e921d1c385818302c248340ac8d05044203b435684650b4224745f9881117c624ec4d081d9143227220c1c00b01ca1c2c13a814b01ab0884609894d0d5901c600580e5033a060c0a581610016067400c87ab01ca072c682822101da09d43878da3019e09dc2d18b4913910066043831d0016039413a831f02b200641108071033a01ac66283e91b4651bc7508b9f01aa01cc9eb4071863e056400580e5003208841958329064e09d40bd87ab039607443858c130d5a11944a6816100e2168200cc00b063e056413a832b06520c9c043817b01e20c7407281cb03ca07b414c819d00320db4076823905d6365c1348a7d02de1f3c1b280470dd207e41e1826719de1f5a175c7470e9203c40e487ab0f5207440b08071287227144ec893b01b6121c0f0429980d60fa413fc36506c62e7c15742698b16177c24490cb23ae2c4c2b6835300e6142a0c1c27500d6052a043c08702c20c7400580e504ea0c7c051815882ef4dcc2458be90d42031e1118b9c814703dc6cb894d0fbd021e00580a3033a021c387831d01ca072c0bb80c704ee060c48e8be313921fb4076863b03cf104c65d41838f5616842328d5701da2724a4689b482ef1eac3d4831d001603940e585230a56149c29685a1123a2fcc5f1895b1276196c31d8413197603b418389c9164a1cb41fe872f052a4c341dc40c78e1e09dc3d581d10ea622744b2896b12d2071c11d8911135e26cc4088e750b4207842338034803f1c3c3d581d106420c9400f889d135e20449ec40a3810e1c3c3d5800b039607443ea87490e8e028c1c680c706460c9467589a1133626944088be31cea4f647ae801f03b2103447b40c78faa067c387831d01ca072c0ac817701da0c1c13b80c721d607941e18d72818f1c3c13b83290472031c4e441779a0a19e4379907d2982344c10d89d304d24132051c19f0e1e0394148875520e60c1a043c275001605dc18f815902f604540e881cb000e254449d859d0faa13ec3d587a9063a03941c68329065601c44e285a1019e119486091d719ae3a142cb80cd02a61ed403e81e500320db407680870ff2177420f8497255e05ba043d1d70b2e335c742817b1e8a01d404386370ca6196c26e8c38810f20142ee841f0eee378a038c749123a204446f89a11f122cdc27e886b010d006603e817b25be0d4474f85970146475c38486f30f16115c5ca8b6100e200641e04177833a052c740827482970c7c0ac413f94560232063c7ab135e26b44088e13187a168c2d08c7d0fae110c0c1400b827e0c7c005401f867a07443f58f5d18d61fb411d835f0ebe148431d883710da09fc06f83d9029605dc46b400b83961d0c3a2868d03ce031c00f800b027e09dc397870f02b2331414c82eb1b46033c3d5859d287626bc4e49127024e03b21afc7eb0ebe0a3a175c72f02b20fa418e81cb0cd20d7c0b582af074605fc09e870f05d601d4238863b24be449a175c70f1e8a087421482e105d50e8e0bf8019042e11c403a42eb86560ca40f2817f03f21a342ce81d1044e01cc282815f088200d4460890d10720a3c0e389af13661b2c73a907703c10a66005872f0d1a079c66283e9018e007c09f82770b3a0c741b183650ee605ac1578b9f053201d42388163003203a2157cdc1092601e214cc32b06520c741b283630e1e074416a821717f603a41708441118234d4147cf5d18d622220b5c09300f2406204fc40f081a332404f863b0c7e132c0a5409f81ba0724207840d1992352c51f863f124e027c1ec8848827f031c13b801f051e031c387813f060e03b400581cb0e8a1d0c0b5863f0fe626bc4d688bb10860dcc387863f0b02160c18380ed0396074411f8945103220dc44d82eb170214fc0e3932a82d716042c1866903361d140e882990c821fcc4d68843055e08fc40c816a855f190470c87f28533066c0e889fd28ca16043a1866918fa36cc3708695093e23ac478890112b2207c2818299170221d44b1428f818e1c3c09f80ed039619a447089af04ee27220cdc63b0afe404209fc00b003e072c063813f0afe19a48a6857f0e1e18ec3a287430cd207442d188e1125a45840b6881d10e215fc470892d135e17ec8b087210162051c0cd87f2827f1a340f3800b0e5e007c2ce80c7024e09dc09f41278826331419893dd0f6a126c238868300ea057c1cf812701d2445c1858090827f007c063870f03961d143a18159027e23644d7827f82b207443f58c6b04761d7c29093d1106d08ee7ae8a010fd504fe20987450e86074440888af027e03c406e8fc91c4a443c41b8697128a169209fc70f03221a342ce828f02de045445d88110d9607445a58a110b52080406f90b5103a20f442e88a9027e0c4c6b788dd0211064637e8190827f19a414c8201047621da060c1031261002e346801f0396031c38781e70e8a1d0c33481d1026a04fc31b863b0c8218fc22a8159080a0e8c45782af04fe222414d88e10cd2160c2c0800b00c2207448288711af605240608962801716042c18669079e407c1cd82011192002c4b089051af509fe457886904fe407c1008958855f22bc334875f11c2425c2c182ae8747056420981cb03a2231c4af854907360e8c1e786ee8a9305640e581d105360a74444895910d2037c1e7918287470e8c396813d09f20b8a157c1d11112) (ReplayFast.packedGroup 6 0x1e7c136890e81bb002c072801f0e1e01e668286790de641f41b687710d46086c126812d05da36d43cf8027899a413200fc00b01ca037400f815900f23cd401340798016037400f815901ca01e475e81358cf21bcc4a186a2804f002c06e8dfd01c9007e06e800b01ca1bcc33c81cb0032007c03c81350e5e009c2be8999104103f631b84690cb61b542b5831a804f03943798679004e18ec4cc84131041009e0b08149123a24e44468171135e26b484b88e1122e19dc39280e50de6079433c81611a9617ec078841304c626640b780fd27b216845a585a30cb6130401383b5097e07720b8c149111a24e448e80e50de6079433c816103a21fa43f687550e3e2ee473086d302de03f411793d9253e196c25f820282932f8c441871f0fd104d603c811881fb039429180fc80f3037400580e50df219e403c81350da609b483e4135861a039468281590d5e1f943aa879304ee1fac4d789b5115e20a4121843719e6067203cc00b01ca007c06e8135003205243aa907d03f201e40728d0502b21f9413b87eb29ce26bc11788af068a0f0c1e2872f17f60ce4258817082931be433c879f0d460cfc09641358df219e43ba8249062e1b643cf833f0d45037600f87e50032002c07281cb03a203b418380dd026a05240cd819d033e1d243a3870b040a0b8418b87a5034e15ac1e18a5b0fae18fc4d285211cfd08163f28307039603b407281350336067414d870b033e092c18c82b7040a0f0c10a429b81ca1c2c69142058fca081410ac27721d50816116833117f5069e38587a504961e741848303077a0ee40ab87b11a5e0f320cdc4130cde021c3858d2302d218dc1858f33062e26b442181830336126c23887d900ea087c151821883371f84025930d09f23294297872d06721e7c14a83090781060e240820502bd05a63858d230296055c0af867d194a1a8c1e6853909b1052e38584d705c6126c2388ca50a3a402c60180748293002c00c801f01ba04d418380ed02c2072c39782550cde1f9407281d105222c943ea89af135a26d484b88e1118a210c414814907860f1416883c90fc2056424d8471044201d410c889d052a41b20a4c4150b060e6c1ce829b058a0a744a288191142259443783130ea610ec02f81c1029104d60e580ed0336058206ec30701da006404fc1e50fca09dc6e940878fb61f74238930c80d719e437c895c803f002c0e58019003e021c04f80ed060e35fc4da8829136626b442188c5135e22ec03580f0818f162c829406b81ca1f940e8827700d61cbca8181e517920564226923f1ade2c741e287070f463d6c05b823f086e0e6c39381ab113a0c4c0b7852b11422904420863f0aa501ae3f282770cde067407281d100d6056458e87a316a622740f2852320da4c3414a87e10a6e3be204fc08701e2007c0ce800b01ca19e404f8bab0de64c3435187e10b5a4d4a04fc09f142619e406386290c561bcc1e686a300aa16dc2d881a9034d031e04f87e11c3a41f425c8c32813f03dc1db4087803e067400580e50032072c08a809f02b201ac397808701da19e46828bab0de6467c3518967090607b401b4087880a072467189c9079226cc0438e751c65027e3f28135013e09dc6e2409f803e0674063872f0396002c07281c903a203740c1852b013e11e42be863b26560c1c33c86f31c4504d6063872f0396002c072801f0392074446c88db115e39d420581351c66037209ac1c919c603b42c584611975031e0e5800b01ca007c0ce81c9003244d420283c511ae235467188c517c603b42c5839b0cf22eac37987230d46344c3f884830a3a0bfa043c1d1010e0b4444e4087880a074444e8dc7058a448a038c40d1081007e0e587470e92002c072859d0032074400f80f100e205641168ceb1342266c4578be310c207943858d7f01da19e45d5907d079a1a8c0fc821502d2120c1a580ad226220e2038c1ab02de1f943ea819f03962f2403881e501da0c1c374827716d1007e3f287d5033e072c3a38749001603942ce801903a2072400f833d00e203b4183808707860f7c1488061122604d406381e501ab1c2c06a41358662072c0b781e109123a6c8b6893923ae19f41578be3101a057a063c7490e8e20e442880470dd22f5c432885f16ca2f8c4a540878fca1f540cf807125f203b2038ca131a0a031a00fc1c903a205641168e5313da4824320863f081a03643b640198016072c04380f100321c3c03881e5003e052c205833d0b3a07243d580e503a204d4397806b013e06743a489ed07be20e441b806110a208ec48989af1366218c73a8bd70533011c0f040c7a0fa2eac37980c683070f0c1ed87e1033903761eb83d91139027e291852b0a4e1d1c0ce930d0fc211e431d865f227a17ea00fc08701e201c400c81c90016072c0b0818302b2000c06e809f003e14ac2968c9a813f0b3c1688cbd1c6d007e387920d064a1eac04f801e8307002c072818304360a6418e8dfc8533021c0b080f100e2079400c870f03921eac00581cb03a203b414c8ce313920b444d789ad136626d44088c3d1cea20a4719843d061e0bac676889c85d728546f94299803209da0c1c00b01ca021c078807103ca006438781c90f560c740e5907d01da060c384816f008e09dc67189c9078626bc93c8368830703b40b0870f0d5a119413b8e0f139101c600c870f010e)) (q (ReplayFast.packedGroup 6 0x10dc21c81c70665015656386eb15d5011619d80950b7500e61ab81ce802b4dac022805500722c8400a80f7076e0da499080a105be1f8423c8ef90c5618a4108844725e21f044c48be3165630945af40458fc215b477c8055008a02a410e4045a6d600543f0931b164e02342d985b7019e15b423c80550142043c1d184a3211e0d0c19f826f008a42c4279434398c22baa19fc3610dbe3aac539426fa11e1eec4c4899317c6320c6128cc714f500569b58014807b05ec27a855f0ac2402200ac0550142005407b85ed00722c8468688b3264207e43f08479007a16f423282df18c209ba16fc3fd1e56423a00ac055002a22cc3f08ef9007a177c2de847b1d7a0872137caf915d60d349d941fb8c761fa20b5c6df15d504c6025872909ad005602a88b30fc211e408793c301420054847813113e62be453d8ab715e602746fb83271316262431e86391232418c59585870fa60dca098c10f17960f3a087c6c70ba5005607c833700ea177c1988167002a0d0c0fa808d0e2e128c0fd857700263d9c74a40958676158c2ae85b880ab4dac3f08ef9012a15b401e86290c5604c407b833f00aa4dcc2f1848f02d6043c7a8421186623d94155839f20324f040b184ef069504c63f08095026215b477c84790142084410e908f063a3af40b58093031e09bc3de8989132626545f18b2b190639d44148c2510962b1c5758a7b15e62adc3758e31127e1c1c31c84ed111109be75e8769096209ba098c7e1012a3be4593808d088216cc067856d08f202841d18131211e1ef44c4899317c639d420f8c25089505ae3438e010e6e1ce428a82a5002502569b5809481bb10840b140958fc215b4314862b1df211e4050809501ee0cfc382937308ca123c06e87bb211e1c144c48be3165630944f98af915d62adc5af866920ae131c0e993b281bb0cc45f4816b073d02563f0856d0c5202542d8848f08a6144204ac7e10ada18a477c847901420374108821d1d7a02541bd421d86d2085c10e4095803a13d404a855f132d08462b686291df2059c20d40dd81421f8423c856d1df216cc06e837b0263014c363851109623af4046821703ea1bfc10840dd819e1f8405084790ada014c77c833102ce037400a8407011a0b7c3de8441137226240988be3083e33a47188a7a883f1ef44c98c83109639d431d863d0c7224a45758a7b15e6072449f811f024a041425e87d31bc9087610e836888370cc45f4821d843a0bd2203c3310d8e00f43da43cf8c763ec21e0c2e50e022754118874307560c4a1cad08f18c10dee3de898b132226244c98b6517c62cac641884b072a2bac53d8ac7156e2be45798d930dd60c9c1bd92b70a7608fc4be89d510890e568478c2480f7467c1f49197091601ec122c91f0b7d028600c931b01424dac387839501ee4dec23c8ef90fb231bc893863b03ca26bc4d688bb122e091439782870d021da439c873705aa07d41e086fd0da10f067399372848b0cc4155839f212604f4122873a872b4dac13b870f003203c40e48395193e11e21d1cb2726361f6477c83310a8207d400a82f4872b162c66293cd0fc209d439783c31b8e235c46a88c517c60e74893813d085a012a050c56d00321f841db8b2307d2467c65380a10de90d4e01d8a7a8697380439d416b82d6058a19fc3ef1841038e16380e28637297418ac63d11110c4620387cc861b26544148b1d09c50c2603a8ef92a8216ea181c7ab072a17f217fc45b09b1099e11c86e9255e4e641338265097a0c44176c5210cc50bae681819c85a719940f98738859f1ec434486871c550b2e216873c858b012c26c81b11db10ae614e8fad02bd0a8e0178018853b10c4308429b88361d8c1208a528487104c12142938d0a3aea124c4b30491098e3d8868702be0efa126cf37049a19c440c424d9e6e1af435d82411481092e4f88f60849315646ca41a78d021df40d34205840a1cda121cfad042a1a1c59442158e6e4914102c42d00e905460a884d684071e1c78c41eb8bce3db20eecd230855069e22d8736833719e46894173885a13620b8c15f09ad039e19f8d56803b007434184b10b2e118a06ec2d3062a2fea03ec0b10b4d009e3f0801f994e16fa00cc01f0e1e002c0158019004e01f204bd37309063af42c585e326e649c429c850b28de05fc10d80e680fb162c0728033033a01f40d585e301ba025c38593671a463a14a8486ec81bb178c2c5897b01ba0ce4742939b1b2d01f6019819d01e23974397807d01bb335c5158159045a180a03ec0f11cba1cbc2c5897b00fa072419c80dd05720564046814907860a4a0a4c36506d208840f640dd8ef21ddc3fb8b4d002500ce40480328057072c01380ed0cde007c387817b001603940b0857f005606744048dc31b72062c282807d0e5e387467381e50e1614a2015c00b0032007c3878027039603740bd81610afe03b433780e502921c2c384802b03ca05bc31b908111064a7c49c88f4829305640e5801f0e1e05ec0138019001603943a481610afe03b433781d1120e246428f891511720f7c59b814904421ab4232929e829305842bf81d103ca08e40b987070812210416584c2805705ec0b0857f01da072c38581e5047205cc1fe802a81bb05ec0b081cb01da19bc0f540278016039433c801f0e1e0374379907d06da1dc4351812d0292155c01341499682) (q (ReplayFast.packedGroup 6 0x264c73a8ac70faa019437289f3132a20a46418989165626445b2898b0c7a19bc0e48055191a0c7c38389f712fa21042c387d3127e1afc2b884bd024a03645f8883682031ef44c48be3224e01ea055c3230ef501ee00f800108f20cec3f0930d0916053200fc015154a3f2c03d8001002a011423c833b0fc20f0c0558489003e45b2055c33b154a2a4c2028a9d152a1b943e087891312299c5f184c90c6e135c26c85e3186650ac0d680ab0bb501ee0008015154a011403d863b02022a5474d81ab0cf642e48778ca282032a9454e86e51d4d01ee00a8045153a0cec03490ef020201ec54a4101954a1b943e0898917c602d625287ea808b000483e81f9008a02540358b6b01533f2c55b409580021bcc9b38bab261a0ce43f081671bf901160008d5717560054552804515261014630806b8de641f45d5867908f20cec3f0920105ba00e40be8309088e1da426b85c702021b62022c0011426005498687e11df218ac2d885b700d608d40d4812e8063050c201400180020a8c000802f0002167400a817b010600c404a804527862ab457189df27de02a44c583f881530f141908c8d118a27dc48c8d65068e37fc1cd85870bee05040ea8df71036214c65a4095800200bc01880151d9e01140008083012a1ef44c58c8d178a32340bd85850b0e16744ca882901520f146b283470402206c4298d69015f071c05a40a9932a20a4646834f155e1b7c0bd858510121f741e19217040e063204ad3c31fd5019e1e287bd131626244c98703061a3234462893520c62cac73a8545068e35bc0578a50808b00c400a8001101231243b887dd19523c942118e1d00ce1c642834031a60a000200dc409020e35ba000c015000202540188aa50e1e2ddc55b8aeb013a262c6468d65008a006c19d4045802a2ddc5528ab7078a02744c58c8d068e033c3878d650bbe16ec00d84788063162c04a80150b3a02a401880010bbe00540548159012a1cbc1e2840508f216ec06780450c6e1552022c479219611ec2ef85bb008a0cdc26b813d017e18c4a5d844c81532f2c8938e090151031e0f18a9c8153000423c85df0b76025400a84d7285613c450b40958b16000400a87d5012a2a94387809d066e177c032930d022a01ec0d28ef90c5637dc1078637018e0ce457c82ab0152406470041a580020cdc98740c78392177c4ca8829131632343878aeb13e618dc31e863919b22bcc36f95450e8a09bc18f903d0622418c4be818d07b221a204ac001002a025407283370bbe4c3406380690c76078c07683090fc20aac0b38211135e26b44da88bb10520af4333863b0bbe05640e88277063e32fc6c58707207a086411f81e50dba27540d288a51e2203c2108c7ed0fd20ff43aa8780818f006404acbcb224e0252054c2ab066e491439d868726d213ba04ac00100f7005423c80690152177c865807b0b7501a623c87e100964c32000c58b002a00040348aa50e1e2ddc55b8aeb013a262c4c98c8d1cea359400d8479018e025450d8a7a80d30004034821d0b3a0054018c63b0e5e10140ac83c519d2084465689af135a26d471688bb065a20a405780e31eb600c210ecfcb00d1031e23c8c33018e39cc2b14069802a11e404a863700023b3c847821d02b21cbc1e28ce9171e26bc07888af1e9630ca000c0150faa08ac0008aa500ca08cc57c870f158e07243de89931cea01544c48b2b13163234575831f069e01a457987072a8a197431e903f111101a63b48681008641147d68068846700043ea8065045600541198aa484df27cc21e8b1d106e238c42082e5025108ce38787bd0392264c73a865d0e1e2bac33487bd13120c7c4418ac70e8a07244c98e7500aa27cc2fb893f0ae20284188886901b20daa050c66913120c7c4418745132a20a4595843d163a0f0491f4001802a08ac15d826f01ca0b142f1811502b205bc13b9127063e2e1c4d6822f0002148c98683090fc20aac16980a1054e0ecc10c86e101d908668338e4503ca07e410c400182b2449c4da8829163a0c7c4d788af0b9e07442ce8001106e19940f98a05248a3eb411980ac858b428c07842bb84de006207fc5d50bae12c407f8e8484df09bc70242b99c6e20da137c63b045700543ea8479012a18dc115870f1bee0192115c01508f20254234830b0456087400c422b88f20ac41a5842d261d087600a84791c1202520a6c31f0db5025604a84d709b2178c50b8e730299084627090251155012e216804b03f70ae40ae8e00836340944c4418783f61f9c674410f8b7e39cc02540a984564c3a050ce7324ee1cf204ac33b208e136203dca17026100e619d818702fa04c42df4015802a467c314937b007101562b786390cc100e69b58039002a0fa4847919f0c5201ec1e180a100aa0e545758a7b06c21e2202ac039002a467c1f4908f0c5201ec1f883c301420cec2168563058a136402585bf0c6e06c409e853506963ed4185829505ea4cb436e87bd132a20a405494d5190a10e201cc015233e0cdc00a83e9211e467c314807b0786028401c8095072a015204ac78906a500e6050801507d2467c314807b0b16109429183f107de0f0c022809527ba0aec01c85bf0a6204c423f82c509b2135417a830b0daa0c5c59e409588b21ef44c98c8310962654414898917c6262c462908f012a02a63c48a7a812b33a43f586411ab6) (ReplayFast.packedGroup 6 0x32345f9800115aa2be433489f3013e2a9447381010e8a253c06dc94512320c941d685a506824eca04fc0d915f203040008ad515d61d0c4c48b2b13e6027c2c1817d156e036c724838303420424465885881b7036457c80c10002027c0be8ab70f562b545758af30dbe1d0c4ca8829132639d4641899116ca31dc33489f303921d140d48a91273206b41e48b9301b6198c21f8439107e096c12f88b7072e21d44ac41ad8b0616044c88b651316322441b89b111d225145cb80088353000406c8af915d6030457986df0392027c0be874304aa2adc4ca882913222d944f9908f256e0e0c09988cb114505f63d58aeb15e626445b2898b0cd2000456a89f302fa29ec0d283eb15221534597823906220b7c4ac829503fa21e20d2c33107d20df4a1e8cc506c603cc238828482fb0e3419e8ad50faa2bac57986df03921d143a18995105226445b2899313e64adc0be812b10d20954597883507d505f60e48e751906036c33189a912f104ae21a883d26c9027e04f8ad515f22bac334898b12322bcc36f87430c6e264c73a899116ca2fcc4f9811b126a4adc1938ab710062b1c0d28a7b02fa179c1f584970a9a1d142ed8521198a3a3417b866308ca04ac78f41a593161d145f98144818318dc4c98c831322345c4c58c8d17e6000406c8ad515d62be433489f30236104c0ca8919034a2a940808049158e12ac0c885dd018229ea0d2c4130c6e265441489891656264468b800115aa27cc09393dd156e423c72481030342177404885b5092e0454563929b021213b442c4195863e0c9c5528127156d05f61be82f71989059e27f857301c221544894143922e168c1399160825f1d141f140d99c0a18ec06c411f863e3faa06cc11f0002059c0a187bd13122f8c06c8ae51afe2b8a06cceeb015a1ef44ca8829131643bc0978aed0dbe03620b3c11f00021f540a181671dd505ce0428521115204ca0b3c33d027242fc3f386410c7e04bc57687bd0ec6262c4c4899517e62cac4148167022a05c621983c682cf1ef44ca88290f4618fc320808512d629d4aa28750825f1f9c320863f0ebe2804097414395962b344b986df1d7d047e32086370002047c57281430f7a26245f18cfb15961ef44ca88291326320c54d89df0c8218fc31b87e70ebe0ba43de898b17e62a6c6468101132a20a44c48b2b13be3bd42e788d1000a23ea0a1c0010826049c55694b30f7a26240a091ec823f3bac35784130c8218fc31b80010fce050c0b387bd13122f8c595811f0062220454f411f8fce190431f875f14021ef44ca8829132639d44c58bf3015a047a0b3cacf0cd21d7c41d885d0f7a05364c48b2b13162a5ca9d8103063e024448c81150951050e2098001024e05340a18ab0829b1d7c5008001082605343de81410f7a265441489931cea262c5f989cf023d053655481438f7a05064c5898917c62cac809811702060454048412f8f7a262c4c9899517e639d4414811f92121d0c3a2883705da14842b9843908e6455a082c47102e5040666993d881b31d8c3b086410fce239c58e87a311f5034639c8737133e514484140ad8692272a04fc7dd0fb611c48cf409586420f148ae8d64811f251441b407b97c62cac0358cfb18d627fc6f692dd06e6211411f86b90d6a1acc389836e80d72f8c59589ff137501a63de908f131626245f1947119f615fc7f38d5a80cf1ef44c48be3165633ec26f837280cb1bfc128401f956e044400f8cda807332245f98919200a2e5a019c57f1fa500c60da8764803f4124552401b844613a200ac42b02e1000600d80330002005400f867b1d35005600d870f002a0564000801f207219ec018872f06420f142028039224e26b4462839b052a1cf439c8b790f164d9c351848b09dd00e600a801b02b200c439783c50642000400f867b0e1e11e419d806b0fc238741228483007207940768405050e027c022c8b90eaa377201cc67b0e160f3466d8d2302aa40ec26b9007265a0c2a018c001003e19ec00d870f002a056404a80ed00620c7c62581e50e16336c351821f09163be49874031867601a200fc0190037006c000801f1b8636e477c82dd22d9007e00d801f0002162c4048dc31b72476c77c862905ba0b6c2bd8a2b0f4212d43bc8a330026023c88e402787fe0f143de80671316264c381830d0b0e16144628e750a8a0314528401f800219e400d880917561bcc67e401b8002005400d801f09123a6c0d5916d0f5e009c28493bd000606546fb8a68803f006c00f8001008a00542ce80391f9627cc5638ab7277a2ddc57986e5078a09543858d23191645649b380ad131626444ca8c8d118a27dc5b288291aca00c40fc8cdb15f225f4007853b108a02144288819115202bc0ff91988073006c00f8001008a0054346847906761f841e18e1d0f7a262c4c8899500ca32344628b6510522b1c55b93bd16ee2bcc3728d651eb6095438586db03f2336c01c813115f201d409e800f0a760af41d0884503aa20ca032c045003611e43f0898917c62ecc19d84d709b205f4895401b8002005400d8e9b035645b43d8837f066e31cc4cf8494803701ec00f80450faa1ef44c8898913262d945958c831cea04044f98ac715e6019437281c900aa036418f870701a2006c42280851aea0932068c0d1020a047a06cc1010faa01946fb804502022bcc00f807b0f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x240fe8dd481c3190431f8ded108222843de8b2f131226541898b2b105210f40e4811681b71ad4358938081b32ab44e787bd0dbe199c4c5898905363b245f98b2b0c7e190442280c9162e27f48f140c98f562fd401a40b3955e1ef41938a6b1c09027e56683f30816262c4c4899517c62cac4148aa917ba33a4a8184170832154408b8841013d023e0fd83e9198a370424d847129e900ae00287690d02069c39b829d0e7210b475e919f279a126c2678491040a085415482d5054a10941b4801301d253b40c081b8800b0004002802a803715fc5f98142800b0014047800100363f2c56a8af9156e15fc3de8327131625f45f980d915e5006e00287bd13122f8c00d912715f1006e04787bd132639d44c88b6518a2262c48b8bf3000a1a3400080b313e62b542bf801b126a2bcc2d08e0d0cde25f423280cf02360c7418f8aa507d233144b68da3055e05fc54881f9027a141430085230a0213fc133839281673f2c002401b8afe03640474005800a2be420587bd131626244ca8be3165620a400d8ab119f631ac7ae83271ebe045c4208031165e027e0e48087914204ca00dc00515f2000420587bd13163234047801b15da027c54f831f010e3df204fc00500022b3c20980e102960c2a00dc1e7024e0ce454f808702690016002866f0f521e9c047801b211e027c57987bd0de603244c5898908d22cac36a815a813f006c002866f013e023c05987bd131626244628be319f633a4395863701922a747cd83c5155d032620986f31aae079c0cd8e87019102ce84786770cde1ea43328c130f7a262c4c48bf3118a2f8c5958cfb18d61d7c39580b313c63e6c5578f5d0276070c96e40b38de602ca00dc0050cde027c04787bd13162fcc00d80db15e5006e047809f000a1e9c00d87bd132a20a44c48b2b17c6262c6468bf3015a19dc33787a901b633a454e840b1eba18fc76b8b1d0b9e23ea06dc7a701b32dd46ab401b998a126c2388e0d003601d2002c09f011e036c4f987bd13162fcc64680d9025e2a94080800500222ada002caf30f7a2624595831f0e0e26445b2898b191a27cc0a6808715221b9c6488b2f110e38842048759108a23ec42d8df7000a0422043c087082605a43858d230616060c0b387e10926126c23887b10799059e1e187d91c9a04c47a6414d95e618dc0a68a910dce324471081a10aa2191a0a6c1690e160772097c0d90f7a2624595808f082604bc209830b02962adc5af8d931c921c2c110896d062e08bc081828d0502014c27384d30bb1052e19883e9198a1204249412f8f7a2624595898b118a023c0708ab716be423c193870b18260884691814b0cfa04f405f845d07390386047833107d233140b4849b08e201d41118da306c60c140f684650a1a1aaa06cc7bd131632345f9808f000241f437986791aae07e423280d9154a39341e187e1093611c42d083cd0afa07bc4cc8d2881b7036c07087bd13122f8c67486410c7e02b404f87bd132a20a44c48b2b17c6262c6468bf30816046c6bf87eb153a1d7c18f923f163a173c46888f703a62fb2070c7bd13122f8c67487bd01b6027c4ca882913122cac4c586410c7e102c6bf811b0fd608ec1af89e30ebe228407087ab12b2234493981c9026503863af89e31316046c4ca8829132639d45f986410c7e24d448c88c1064e356c662849b08e238342d0846b00ea119c06082bd131d036e04786f31aae1ef44c48be30826079c0cd8e871766032683e81e90cf21364171849b08e203241e6813481b33414059cf7703cd027e047800115aa027c20587a900ce4f7a04fc00115aa023c20587bd13122f8ca388ce91eba1fac63586f30c6e1d543af883b0826079c730885d1d7a0532047c001011e00aa048c6fd09561b62047c7bd0002036456a8aeb15f219a44c58991132626545f9891718a22d9473a8829011e15fc5aa8033123216842d1846d01220c7c5524091816627042bf833d0122416c6f985fb02ce196a048c33d01662bac31c809f15e6033c56389f3018226140488a910376072453d837d03d5027e0598aeb013e03060e3817503c210fc21c890905ce210204fcac713e602440e48a7b01c2146c449884c812304bc331408f932639d44c5800101b22b545758af913e6027c82d808f154a024457986df129e1d145f9866911ce036a048c0d9011e2a940008ad5013e262c57584130182264c73a905b1322345c4c58bf313e6012456381910895023e00080d915aa264c73a809f20b62654414898916562bac57c89f301222bcc3a1817d156e065484790570f4608fc047419584ba262a0becad515d61b7c3a1833d132639d482d8995105226445b2866913e61f541c6817d0a76200c3a281ad086a04ac007852082fb0e344c58aeb0dbe1d0c4c98e7520b626445b288430cd227cc0be81c1039229ec0d28a910e8a4e6441b8841112e23a43ac800917c20a7c2a38b8082fb0e3457586df0e860cf44c98e7520b62654414899116ca19a44f987d50cc21d140958bfd07c5024604f89891656000406c8aeb02fa1b741a686eb158e104c09384ab021a2adc7249057020608bc04884690b3505f619e8ad5132639d482d898b17e62bac57c89f30e86104c9ee817d14f6146c26d8745103a214c1c78e8c82fb264c73a8df281832be45758669032a246204fc0d915d6030457986df1316) (ReplayFast.packedGroup 6 0x56002802f002900ce348857f17e6168423685a3176e00cc48b8919064e0324437890304e601b200ac00502f600044048c1f002a4fbc5568acb0afe0c9c3de898b1312246459593c31b261dc4765822f02b61734a034015800a202460f817b000200545678ab10f7a15fc748832713162b0448c8665091a4f0a00ac33d011600140bd857f0cd2005486787bc802b15fc7488669139e1ef44c58993002a3832045c00502f619a4404800113ae1ef44c58995118a20a40268aa907fe0c9c06d89190e8a1d0c3ee8839078603144ea404d9d02001200fcced094100565f989350236246473a80330b420324236890d103607844299442802318ec2bf898b1312264c1c88bf3122e2f8c2a58e75009a16842fd80890c8611145e740058022000400f800503a21c3c0b081590c76449c2bf831f199238b46c589ad170e077c48b85fb22c2113c05b8199103621740844005803e001400a867b002200040458ad5154a15fc3de898b17e632342d0846521063b9c0fc87090e16393406883c31751007e00280150cf60044000833d19ba027c387816104ee079431d91270afe26bc4d689b31176245c73a85fb1be613e439b87691c020a1c00f409f800a005466e80110e3a00040458ad5152215fc3de898b1322264c5f98c5116ca39d42d089c108ca420c6ab8ee703f22bcc36e870904722b1c5d882650976130418786c101c2196a045cfcb002100ae444844311810056008800500021f540158015013e1c3c0b080e50c76449c2bf8ba1011626b204fcfcb15aa2bac2bf8361064e3a4458b8ac70cce078c579402b80561c3c0b080e502b2449c31d857f135a362c045c9170cca07cc762402b8e3a3f2c4f98ad515d62a9404e857f264a0d8418f898b01be109c74683d708ea28b200ac01100020cf400a870f02c209dc397863b0afe449c1f48331135a26cc48b8e750bfa37cc09e8c5b092610a400fc18f135e22ec40889ad0afe10042d1801b058e07c200ac01101520044002800107d233141988015003e2b542bf8df71c1a29ec0678da3287a4c841df909302fe06bc282401f9c0a0056002833107d2004438e80010faa00544f98ad515d615fc31c863d06c21ef47468e0d1d22264c4ca8475019e39d44148da306ca030451687a31c6e0b7c0e4932106fa29ea00ac63b00230014008867b000202cc00a801f02b21c3c39783c502321c2c691907119b61a8c2158e3d03f2087c23e83cd1b220554455808b013d007e0008005002202cc00a802b00061c2c66d8d230856087c838867b0d4611f471e83cd02aa027c31b8e051812007a015cecf211e00140008ab7139e2aa43de898917c62cac8f18375045e00ac5578b2f0e0e33a4047c7bd132a20a431f864113fa050a015c7691e5d005633d851302221c2471a842d28a24f345c6801480230044072800102c21c3c002871d04ee00ac0ac831f011e02cc39783c50fda05944d789ad136a0a5445788c510520b4c7268fc90b9e3bb408d926481670014059800503f64c344f4842b025e041463682b104c6301a082d30d077a0aac00a87e0811f00440158159063e09dc072800102c21c3c0e880050c6e18fc320808f082604140768667025e1cbc12983c50276231c46c89af073610dc59282ef057e238c400412f83f64c3404f82e3055610c45c14105800a1da4340812f03c61ce439b872f200e000c37f892b05261e7c18c82b4811f18dc2098104805700443878005011e1cbc072802b01da199c13a8277000205840e8871d02961fb45d089af135a26cc4da85810b0622ec4628e751052415c809870720b608fc40c886f1136016c86e83990541052e008870f000a023c39780e5005603b43338275067a09dc000816103a218dc31f8641082604149e6849b00ea0af409d88d9127a26bc06d84170cce2104426883708ea4a7c2c189fd206622e45f988f9112a38ca09dc8bb11c227f482b40e18aa206da06cc6670dbe1ef44c48be313222d944c58c89105a239c0a5884511f602ac1048bfe816711c4216804b104610aa04fc10509ae005624d80748023001438e80010faa00544f98ad515d60d843de898b131226545f98b2b1052027c57986670166423c55b87a320ae540c11f80db002203647e98a2c81b7071c1e4843881b3199c4a28a1d12ca2f6c23a87508167199c3de89931cea262c6468bf306c227cc38e87d5011e2a9418f8101069e239c58b80b312b228b429583110cb615342a88be081670c7c3de898916560dcc11f8b5306ea262c646834f17e6040433389931cea320c4c88d1702362c5c4ac8049145a38cc42c8a21163d027e0028043005604bc9de4015800a1c7400080e102760054847809f1d9e1ef44c48b2b17c6262c0568cfb1eba31ac05980d901b624644fe83728297199c36f87bd13122f8c4c5927b11ce2c5c4ac8888828718fc320883b010a21744548133039242347064015800a1ef44c48be308161fac3f687550c6e0a747d68015093611c403a8215261a0aac131413b81c21ef44c48b2b17c6001438e86af025e423c767813599f63d747af8a0c825f00143b486810e6e10b414e81fb208a3eb410a8339261a0eec636849b0029049e31f864102e503863de898b13122f8c674800100560014047809f211e1c7405980d919f6036c31b8327123215f408293cd093601d415e80e08013)) (q (ReplayFast.packedGroup 6 0x3ad4578405d8002003401186df0f76262c6448c3d198601745ab8afe80bb000436f87bb13122f8c4c88b6500ba2a8c02fc74d1eba02ba02ec0df01721b7c3dd898917c626445b292910cce20b47ae88411142222448d8845132a20a44c58c8d1912017402f83d9038e4a4c1039109068a1d440558443129102e636f87bb13122f8c4c88b652522199c4168f5d1112213c4ca8829131632342ce80b9069e3c4c19291471c6d02e636f87bb13122f8c4c88b652522199c4168f5d111221a4aa286df0f7626245f1899116ca199c4168b2b13163fc43d5840b0fd602e46b74089800252bc4e4808881bf037c36f813a81bf1b7c3dd874d13122cac5f1899116ca046206ccf5f048204a2025c4ad009502c6000851715e100b636f87bb13122f8c4c88b6525221d2c3a68995105202c4016840f298e030e1d5813281631b7c057c9e10d89028636f87bb13122f8c4c88b6501420f5462140a18e9a1b7c333882d149e10544e840958f7626245f182d913c220da02ac9d511490036006802f00020be402a851700190156000800d0106008c017898d012a00043b8859d00aa1bac67b8ac480ab00040178af70e8a1d0c12a89ef02f61eec4c58993132a32246468e7510520c7c8318919031a0f6440e883910d2214c47289d50402443c34c80af08ee028402a8310812b00040068083287e0d6404a83d9242d02560008359010600bc4c6943f151e36c44c58c890d3232344c48af70e8a1d0c4f7817b0046167440e883910a6239418f8ccb20c6220c65a847713aa08c499a408980022ad4a57809480932cac5f180fa801b00040068aff0162000400680df15fd0036000800d01b20004044804900461bfc07e819f0186005c3408769048d03f600080890dfe0124006802301862b146608989165603f4479864e81fb0004660898917c626544148b2b15ee1d1400089ef04aa1d0c8628ce91102049a044c08900022ba406fc19f018d0226000819f0112031e00b86810ed21ce439b845f0dfa401c44c82508113012400083590f76265441489931cea26245958be3131632346448003156a50fc54789ef004600340448ac5137e031c57b8743218a332c44082c7051e2c744fa40c78d021da48228215094e02a2061c6ff0ba633642558bbf0aca1464185408980021bf407e8cd880930004024808915fe02c6021801681131ef40448eb7001902263de800113122f8c8628c2480930034024800115d2005c044812e80930034024800115fe2a4475b8db0806327fc0184049801a012400b8eb90113078c3824049800200344f78359287e1eec061898b1312264c4ca838d1912323448b8be31cea20a404480b10092071c2d540b1800243143d1408980be14b4293869924de1e9c336866b22fe180443780b11031012600089ff13de28b441b803194023dbc52c400d954a2a6c01884a5001a1bac54a8001009100360008a9b13962a8c3dd8989298e2f8c3a68ce90fd631ac0064031953600c40008a9b0dd62a54024c3891545003631b875500460cec5958be30d5e005c3a0874b0d0220dc4b7876505c23b5c7678215094e0032018caa50d5e00c201cc63b1dd100c600087bb13122f8c7ae89931cea2a8c31d8f31184a1d046218089006210bc64940238002008c05d801880470004913800100462ba46aa8a9a8047008c06387bd131630f467580010f7a264468b898b191a2fcc4f78ac520ca1bac08088e700920ebc7e980390f5219ac1a783b4818f00040418aa313962a9454a87bd0dd611cc748898b1312264c1c8874d0e96310c3d58bf317c62cac73a85a903b205d44348ed71111008e00092270002031c01180d99aaa2ba2011c001018e1ef44c5802302f600bc2bf8017131a3fc2011c7bd131630f4063802319d600043de898917c6262c6468bf313de2bfc5788ded1eba040406c40238f7a262c61e80c719d600043de89931906262c6468bf3018e12dc4f7831f004609540868a2114f1008e00087bd131632345e1899118a22fcc1ac8a8f287e239c1ae8345023a38948a5915501be19ac7e98a0500460b241da40c78002020c55189cb15362a943de8391002e1d344c589911312264c61e8b6517c639d43eb81d907be293c063413b87c2310a097c00129b90466333882d1686293a088c1050f710426000882b03390416003898a81c31bac55c40d1907226fc40c40c580024f52060c63f0eba395205bc0110f7102ce23785a88153104c185800c814b162c0e7409f88620b8a006c2ff09ae0574009400593122f8c7028b25082a18dc0a04001800a36e46e1818b001a05ec00085050ff63872045c6e51571020631e81930cb901b618f89c117e646745db857f20c624d4460881910b221bc084882722f2006e01e801a809b06443d7848c807b18e418a401d866207b413f4015814a53b41cf93d6801b00140178019000a00bc3de804d003a00140bd800d0afe00544c58bf30b42168c23280cf23ae165c4048db91b86476c4b683f1233e0d541d887b50e121a7433e84b506ce07b474280cd0102177200ec00d002a303c036800502f615fc2d0846523ae37f475e801d007a14cc1aa87e0801b001400a80010f7a2624595808b159a2024026800d155225b4a88408b800a00040368aa91b2608bc1b6406d8cf2001400083e906621ed46628dfd161e06248eb85391d41) (q (ReplayFast.packedGroup 6 0x1dc473086791a2604b4a8b8c010672004c6cb8db5013d00fe0118003010600bc0bd80e702521ef44c5898913262cac73a803f01fa4c9406b806c807f00340018771025a1bcc01f8e610cf212342c585e30452024c1018d2d030a03ac14140238006020c017817b001a008c073812f025205a407d81010cde1ef40318991132615f43d5857f0b0e16145b28c8301fa02d405c86e50a761b943de89931cea320c4c48b2b13222d9404089330fa61afa05ac37f014e033c75140a78e12177c1bf84892242062427b85790315008e0018083005e05ec01180e7025203ec055831f0cde1b9c11c892300c626444c4857f16ca2cac07e80a71bdd009e337851f06b62a0a011c003010600bc0bd800d01ce04a407d866f004603f42bf811e80470c7c0178129025e1c2c0bd859d0b1606ac2f180230916120c0b9802700de03d46a4805d18660ce40bf80b481cf000c6aa8082816b25ec62240ada56e14ec02381be814f0ddc24b8103178100c60188b36813f1bcc073879e811f14b41ee8a6081132abc3728aa680e32abc4918a7e80ab1b9c3728a80800701540ac8119001a000c37986791475015604f8fcb013e000c3de898917c601540068071023a1bcc33c8d13082607bc0b383f70fd61d5430c407180061ef44c58055001a545c4c48be3023a1bcc33c8d13082607bc1fb861900e21d5405a4071815a31dc032807080ab027c001811d00aa022408687bd13122f8c7ae80fd025e2654414899319062cac006867912560c2c0b38c6b0fd60c7c84d82e911a102263de898b001a1bcc33c9517132639d44c48be3131630f4689892b0026063c05687d703b20b446aa8a47014e2a7a038c07127d50156001800d175619e41e684a706761bcc02a40058826001202acd1312560c2c0a880128007000c077809f0006023c02a808902ce056a047c003011e03be05d8018811f023c04fcabd01bd023e0018055011203ec12a87bd13122f8c6f6810d025e2cac0b387ed063e0dcc0478d6e81131ef44c98e7513122f8c4c58c3d17e600343468ccf07221f5c0ec82d11d6e2a747c48ded148e2104530884d0a5a38cc2d085a903922f9a02ac175152d000e00680030232056438780ed00aa279c0f240558e1e0154044872e80ab046487989ad00a90226077801880e3262c4c48c3d17c63d8403840038112000c57980df154a2a441ed835a800702240018153001a1ef42c5811d13122f8c04f8191024603ec6bf8128824726245f1898b187a31dc67480ad27d6280c0c981231539064e4c58c3d0e8e26245f1899116ca19bc3ab89c90dca1aec25293f31ec21d2417889708323162c24487090bbe0dfc0118b1322be47a204fc20d0eaa251c3f586370c760ff40fd809f04f9054e02e9341155e0d6c53f4131894e01d2091cf6115da01c63a4874700e220da077c70b03224d9c19c4089823a0034385812301122a545528a9d1916262c4c48c3d17c604c40778d7f1dce2a7a098d39302190226006811d02461c2c6aa80df01f602e4645898b131232344628be324f637b47ae8085113e02240b3819301df048c245848301de162c3858451063201d47e5813081df0ce42c5870b0cf6091c1e68d231c02054c0778b3a82471c2c24485df2242048c3888beb00ea292413c91d283273b9c0948bcb139106463858bdf19c104c60ab84a7026105ce38583cd1a460892084c4a7095a01d2011c5e30989003600682a3001a03940118119045a056408c8695146d008e08e800d02b2008c0b989ad021105ce08c90f302e61cbc05381ca8213003408e80230e1e056402a872f01c70064053c1e300cb1da434090450e6e091c803806480ab3d7408c832121e62c942028ce91172235c2a89133165a0b1c4684023801a1c3c072802301da015400c8119045a05640e8859d014e26bc4d689b5115e22ec61e88290e9a1d2c7b0881d10a609dc2708dc501c5029e2c5870f023207443a6874b014e18dc31d804b03f6135c17184a7086233ac03a83391342269c8c98e1310520ff49488109024d029e3a5874d1eba49ec9798947014e14844448755106e064412589a70ad620a41d241918e9a1d2c7b0886880ab04643a0805480e33d7440a89470fd618fc038400180020baa04bc001012d063600082888317000428540bb800202ea0c1c0011ac506060008fa082430004090417d80020cd20bac001060105ce00082fa82db00041fd4169800242820b3c00121890596000829082c300044c6415d80024c8a0adc00104f505560009444829b0004a2a414b8002084a0a1c001295d050600087c4827b00041ac413b80023682097c00113dd04a60008af6823b00040cf411980020672086c001154504060008a7881fb000456940fb80022bc206fc00115fd02e60008ac48163000431a40af80022ba2055c001151d01760008ab480ab00043338159033a074439790f312a226b4416929108320214444889f07a20c843a6800f1ec2266c9048e6d118605b48ea400f8e9a211a006cc05000239dc006805d0162000402e802f0cce1b7c041817b001a1eec4c58991132a32246468b651052330c00b8af700c61d143d580ab07b2071c0078345087e081c1008055062502ae000817b0dbe1eec333802f00c61eac57b874513222d944c4874310722754100823f1e6e1c8c439405d801a017454e8c050002) (ReplayFast.packedGroup 6 0x3af4046827104da0d9a04ac00d0d5e2b5404a8aa8816b1da4001858b0d024f7439c84eb06a20e1a058c11d018d027e001800d08261da4340829d05f9025619384150269022600184130ed21a047cb84eb070e398421886ff06a22e2203ecd05000501c60018679298101a63de898b17e630f42d090228093000c0068049005e01e400b405383da0e12024c00d0dfa12ac0f18b7b0cf22ee436b8755045e1ef44c48be3165633ec82b8ab6804f03f403887be801b0034013814a801b000c01380fb001a01240b4806904421c2c03e80b900a61b943e08989132a2cac41481811f1a04ea03ec70b005e04a402e817b064e020c07e87bd00e315fc2574069804e01240b4810104aa0034017812901f602bc3de86df13222654aa2874516ca20a402e812f03024adc06d80c28093000c01380fb001a00bc094866f02f60df402482210e162f2432c844920861aa407e831d08ca2492024c003007e009c07d800d005e04a4337805d025e05ec05786df0f76262c4c4899517e62cac4148049017205f49bd93730136119418e93b303020a5a024c003026e03f42bf8120804f012401390f50111009e006802f012a012436e806902f6020c03e802700e101f604187bd13162fcc61e807d049d02560248069001a00bc0bd87bd131630f40c1809518aa022204ac00306f206ac01340719aa6060a013c6e714fe2a2c1e58327004d01260248069001a00bc3dd898b132630f4641818300e2212c006817b0f76262c61e81831d5a1eec4c98e7513222d944c58c3d15622a9c95b87470e921f5c29d823d063501c63dd89931906262c61e8bf3005e05ec3848083109601c403e8c550f76262c61e899116ca2ac453f8f891bee1d1c3a4939910d200f203ec00302f625b423291b51ac22aa203dc00304421c2c1be86590d4901260348003001a05ec3dd898b187a045404b8c55009101c60888a6c8093273c02440698a2e0032024c11115510036001804901be00340a58cdd02aa3baa024c003009200340348af3156e0f2c8478327165e2a4466e8af90cde147c56a8bc9267901a6aab908f009201c4034807b21ce1eec04f899b18a901ee1e5871d064e1f5c03d899a80d3000c006804900e201f466e8ab10cde01a2038d0f5001a01c46ad80951d7e1c2c041808880e3000c4e7908f0092003433d8cdd1d3601c453f8055154e262459786c3161a2f8c3d487ab06520cac1b7876313fe290204ac049139e2ac40388a7f13221b9c5b287490e8e4e6404a407d8092273c554807114fe15fc4c5898918ee1b9c6218bf317c60f741ef864313fe37b404a883b0e2a14b4438807d028d0286001867b053a1cdc75e87b50856086c8eb94050d49027e5f18b2b19f61acc6c98d5a80932e6404f955708260284373804921ea29fa024c11d001a1ef44c48be3009233ea050c00d023a555c84787bb13122f8c67d89c90eaa02846218c310cf6053c39c404980061d5466e870b183225b46ad879b0cfa4eac02440a1801a0474aab87bb13122f8c67d8755211e272438480a1188630c433d845e8143000caab800d19ba095c3dd898b187a264c641898917c626445b2884b1d5a2ac46f68f890be1027e001800d013e2bcc55b908f064e46d45978a7b17922a4204fc00d211e027c36e80830006555c37283811c2e2f3204fd08f023a00343dd898917c61fac3aa820d1d5a356a042c0fd01be02dc3ab8f308107000c5828a7d06fd015602a8abf0de22a22031c003082601d405883f5171a135c26884e52921016e13480028073000c244837f010224da006c05b1b76016c8478039001a2bcc56a8ab70cce1b7c1e583270a3e1eec4c58989132a531c462811b165620a43a6874107360e740ed8fc6801b016c01c8063001a3ab44f18082801b016c03186df0f76262c4c8898919122d945f18cc30019018e8478aaf139e1b7c03187bb0e9a1b0c4c88989298e2d945f191f90d89020e3de89931cea26245f1898b187a2fcc4ca86df155e2b343a690bd083207643a58869106e1a4c34a868f111210742d087eb0f56251417782f310e9017e0b58af28073016c04f8d1925e2262c4c8898918ee32245b28be31986017c0418aaf156e2ab4321874d1eba00e4527405fa5e234644c58c8919862624595899116ca30f402f808515e61a9c54883eb0cce0c9c3a590bd0e9a38845a988690a9e26aa042d2f11a32262c6448cc313122cac5f1899116ca02145718259150d021661e874d001a1a6c3a590bd08320c9c76b863f0ed900363a6800c80bf4bc468c898b1912330c4c48be313222d945578ab700be2ab202dc12f01f6017406f80af02861b7c333832705361eec4c58989118a2f8c5958c250fd631ac4e484192066404c042883b022e229c44f8871065e016c1608bda813f09540318ead0006116409b80a10dbe027c57940a1a36a29c204fc02114e5020e3dd898917c6020c8938aea81071eec4c58c89198626245958be313222d9462183d307aa020c5798667064e1d2c3a080d9123220e441e89d512ea0732041c0a10c761a6a040c4ad22e101b650a865c80c72abc4e78ab7005a2ab201fc33d0005008e40b8980801b30f485e84190d89000e00682a300050036006800300460db411786f30ee2020c0bd8e61007e1ef44c5898917e62cac0318101233a03f42c58b0b0275018e00686f30006)))) (q (q (ReplayFast.packedGroup 6 0x27cc08a80e1000e025c56a40e1816627cc579804f158e0014009807b00661eec5488239132639d44c48b2b13222d944c58c3d1f12310c1e182d1017a2be43a393990a760a2c6f7886914ba222424c8835034200d41b840bd8006104c08e83310cf607ec5118049017a0c2c39982e28167004c03d804f0166015406dc6790dba0336038809481673a9c001804f002601ec05986790de6530404a40b7800602442158eae816700fc009807b0f762654414898916562f8c4c58c3d17e6013c3468115023a02dc2058c6b0fd61d5406689732a7a04e470b8f891eba351c5238a61086602ca066c67b009102de001800500f603dc0bb409995061b9c566404f802600140d581150076013c4f9809915a9013e00280131f9600ee001811d06f20cc401d867b012207ec0068049085603a40858e008077000c198803b0f5e19f433f850d02be3a14066403b80061c2471e94c124ce01d40ab80f3191e4f5a009c03f009e00ec07e80af002602ac6d88995105226245958be313162fcc06f81151eba059c05b403b8006013c0578013015636c44c48be313222d9406f813d000a059c01d87eb0fda0cec3aa863726f6178c07f84a704860532065c0df02ce3092037cacd13fe03aa027c013022a001408e806f0e0a036c0658067002e013c56a40cb80de047400280cb00ca005a065c003002601bc38287b913222d9407b811d019603845758a9115e6199c71080170eaa30cc9b98247076249da070c01300de036c3828ea681b7004c0378705023a03843dc898b1322264c6448bf3187a314473a80db022a2bac0738a9081c3000c00280f7013e000c25384ad002e01d40fd839e813f4dec001406f8026045400280e115d60d34548838b131626444c98c8917e630f46288e7501ce01bc04f40e78e9627cc56a874d18863e240078837105e242c135869703fa251474640e1823a004c07080e70dfa1e5c00b40eb87be1b12073cd1913122f8c0c38c6080df000c07b8c3326e6121400b926703162fa4037817f13d2089a070c11d0026036e06380d9a5e2005c062c005012202d204fc00301ee0cec2f683ed0b7a129c256847b00ea2fa410b815f073d004e00980c4813b262c01280068027000c009837d022a0014198809d013e2bac56386eb1886019c1e191a515a9027e04e801301b2036c02cc09f00b1036e04e801301b2047408a8005002e019c027c065009d0366001837d000a0cc48d280d78786311a04ec0030026045409b8fcb13e62b54082809c80cf15fc0334013802603160578003007e037c08a80050662031405c8cc1131626244ca8bf317c62cac4148f5d02ce1fac635843300820f1c07e40c5800600fc06f8115026e03f40b382c2816f1fac635817080b303845654013822a02dc02c80c315d62b1c04e86eb13160314621804307be004a061c017023a001404880b500ca1162048c00303f6024205ac0030f7226245f1800503f60cc42158eb31b82124c63483fd18da10a43f582e303661d5405a405980060df4002833100b24694933804b002d013e22c87b913163224661898917c626445b28c3d15962ae458d8acd0e9a1d2c5998f5d2522293c50a804e816f000c0028115096e04dc05b89f315d62b5404e898b1312264c5f98c3d165639d47c4874d0fae005c3a5800f10720f0c0fd88591216032463481e123ba0ff40e0858320dd02de38b811d002e0226001800503f60244001800503f60cc421580891b82124c6348c6d08520b8c0d98733016b1cd421880530429024615989e90d120b2c9334089800600141e192670af200140fd842d0f360b8c3aa863714b501fe09f800280cf3a34014811080b7016c040405d80061bfc73082931d7a03a402e81412879017637f879b049215ea029cbf70005012639b873908be10b422d807f271501060d18002802700fc6448cc317e62bcc57584db15aa199c3a6811b0b521d2c166400d8e123ca2002c00d00260014020805301720db4117807d015601246f54053801a010433c80130dee12ac36b87bd045e01264c48b2b02750106009805d001a001419380af02f604bc017812902c2012405c86eb0f76262c4c4899512322cac414804101561d1409d81810462275406d87008083000c0bd802f02c20174193898b123215fc07e89951052262459581290ee202bc09786ff0fc6398409d804103021d142f180db078205a421e4049805e05847f580030ee205ec2bf80fd24aa33dc02990d8800b004c02e800d01be0014193814300cd0016006801300ba02bc04880b90dd6012407e80df0f7626245f180b51eba0012024c01300ba037c057809101721bac3dd898917c626544148143001a037c67480af025e18ec7ae80db011204a43a287430091024600980df00ba00343de898917c62cac5928755012208bc09d40b58afe02bc31d87bd179600444c58c250cd2245c1818918813f15fc31d87bd1dc20042024c525106d004e0068049002601e603c80028093000c0098049001a1bcc03886791a0a025608e8e83173901a608e8b9c80672a443788ac68027005c04f804900261c143dd898b187a02d462a8aa7155222b45564013816a0034017809f0d021c7437f80431256423c6898013031e1ef44c58989187a2f8c595809518d615fc0348033204102d600680b5000600bc3b486ff0c9e0a4c730811d0f3a) (ReplayFast.packedGroup 6 0x474777820c80070b5c0fc8a2b00fe03da000c013000e040400180fd001200bc3df817b0afe04a44c5893517e602bc0008745003e3582004c00701be000c07e801302021ef44c48be3001204a400a80af0e86265441489931cea320c09781691eba03043a2800f002202aa00ac40d20bd00464208909106e0a645c9400f81be04bc12a81670fd61fb43af81268013001438e8007000603f400987bd132a20a44c48be301be05a40088f5d03f6002407d800f07fa0384074842d299d003e3f58d0b1419002600380df000603f400981010f7a264c73a898917c605a464a8f5d132a20a44c88b6513162fcc057812f0cce4a44420881f11122284478800f015600244ac8ced1fa60ae2007c25502ce04ca001c00700260014042801b002a003c3b881690f76264c4ca8e751052162c6cb8c0102861a0c32e86370d9e201499d83fd0bba10e41e18002801f001c00780df000e004c3dd89931cea05a42d5400f802a006c0074015800e006c0b08129015e004c00280fb0066162c3de80150e8a264405581ed16ca08e47108de50eaa1d6424b8b61007a18dc2ee8113230e043201ec9931cea004c00381012a8a04bc002838d038a21a407583110f1100560038005003600f401980fb0252004c08087bb13222d9495b89951052264c73a8c8304aa02bc097838d02d255142c58745002a071431b863d0c7221044508909026607841fe8933100a1d540ae4033800e00ca01ec007003605ec019c0df02aa3afa00dc0070f7626245f1802f019600a2003c517000d003e19d8005002600cc0a1801b177e020434180e90005001e00b800f0162001a007c013000e00f43dc8993190626244c58c890e3a1abc12a80431096012c0078acb08161d34a63806b03c60ca41958ab90e96047c068404b800e0314021403d800a001c3408769248a00f400981ed000a021439b8fad0282089c046850f01cd00fe34086fd0f1d00f601480071d4e010a014c005007e00a2019c58b010a006c05281430d06057c01940078a2e001c00b402d9c6601b2003c02d0e3a001c68c898b132226246448b6517c6330c01e8c4305a2003c56a806f159500f600380131a32262c6448cc3132639d461e802d007a2b545488aeb15e629ec3a686671f4e0724aa28f89035a198c748854307c500f600380d88053021419d804b03f603a40148120805b001c00981ed000a021462183c302ae50445fd8029a64203e2011c58b010a012c0fd80e90926048405482ab0261001e0038016801f15fc002838d0f72310c746898b07be0f740148bf3122e27142968061103a2414438917f088a008a003c02f002e1c740078255007a1eec4c58c8917e630f4661802d0afe1f5c1688007138a35847c480d30a5a29840a2832923b900b656a8acb005a2b3201ec005001e0954009808503f602443dc898b131226546448bf3187a2cac4148cc3016a2b545758af314f61d343a58f891886072441c883d0786032445483bb0e0e0ff4099400f802e00bc3dd898b1912330c4c48be300f6003c8938af2801f1eec4c98e75190626445b2859d002606c45758a7b0e9a1d2c3338c4307be003c41c885112160724718812d03c2198c02b803c80f7005c01fc33b000a004c042810b009607ec0748075077603342538ffc8067045c084833b021d006e042833b0f69004e0198005010a006c03d80ab002600bc094817b014603f42bf87bd131626444c98bf3126a2d9473a8d611382119401580fb02a237f2015c12f0dce009c33792b70472388419586bf0eb200aa019c013003601e4002801b00260214051807b02f6045401980990f7a02749924015807e04aa001c015000502960528002803b0074001416b855e000a0add1d70005035606a800282b325b400140a38146000a0abc2cf000505260a480028137026c001415399ba000a0a8c3a90005053e75780028297335c0014143a7ba000a0a0c2f5000504fe6478002826f04dc0014037806e000a09dc3f5000504e653e8002826b1f3c001408d811a000a096c03f17ad048e4b3800282433704001411f807e0e9a08bc39f000504460fb8002821b41ec001410b8a82000a082d3d7000503fe5f4800281f307d400140f7a71e000a07ad373000503ce3fa800281d700fc21a40e9a4ce000a073d269000503866348002819b03e400140b381ee000a04bc369000502561b28002810b0cc4001406787ca000a027c3e70005013611180028093086c001403b8442000a019c003002605ec002801b0662028c017807b022a1eec621899113260b445b28e7500ce275c54193df159e0f7c3a38869159a4e6471087590635006e0018033002600bc0b08005025202bc0bd8331003603ec02680b91982262c5f98a4d02f9006e0978005071a1b7c3dd898b1322264c6448bf316ca39d495b803b01fa15fc08d8e8d162e24d44e0846d01922304437801a8077000c002833101ee010461987df0156119429c92ed221100ce28b80138066004c03d80ab0076012407d86790de601c404a8033002601ec055803b009203ec06f81ab01fa075c130404980061b9c04b808480770014009807b007602cc002801300f600cc055803b01721bc43e0898917c626445b2811d01be059c0a687eb0cf61d540244033802601ec0278033016719e437980cc8067000c02780b3002601ec01987bb1316)) (q (ReplayFast.packedGroup 6 0x1c078870f2146000407780010016008c00c40078002002c04280e5001a001c05d80b3013e03d4020853901d2062c3bf80fe801b000400580e50e1e003400880bb000d004600081e501da008c18389dc801b00040058085008203ba005c001000a02ec0058001001a1cba007c9af11760a1a006c00100060794a93828680170004387800b0002000c07880210e5d002e0008137013e03d404d8e732a4a0592004cc5d128d001e000800a800b000400c400382320006001800700f2001400380030ee2000436e813d015e1ef414986eb131202e4595871902f216d411788050206357a003c013000a040406f8eab000600c40018005000204f405786eb0172059c12a80df002605a40f187bd025226244ca8be3105208ec00a8086800b00240018079000e000c0048011001a002400186791c7a0014074800f000e004c00e400d8012001c006401181b60002007c009000e000c00086dd00260014042802c8013145c00b800700021c14001811d007d001e001807d0a2e005c0048003000e000402181e300b1002600b800300021b7402180c3023a0222003c007002e000c7e58042800f00a400b400380020014001800701f61b9c37280ab0172035400880fc800f00140038013001e00bc00480d7003900260008013000a000c36e80850012035c0a4400f800e05ec007857f00060014009808500690046003817b0afe000c002803b010a00ac7a18096801f0014003802f00060354009803b00021b7404280330056025c5cf80e117f21ddc2bb8d230f3e0c6462240078006000400380fb01be1b9c055815302aa059c5e64007801e000c34680010036015404c80110afe003400f87bd1c1a311c4c58989004a0f7c5f98c3d17c6001a00fc0270001003600086dd0026001433d813b1c7a0034074807503da00da008c01b001e000c01c80050002026402a8003010a1ef44c58bf3187a1f5c1e18011003e000436e8013000a02140678b9f0b5205ac4de4039816e001201ac7bd1c1a262c0678c3d1bea0522019c00101162b32015c0010dba0014033804f1415006e007800302a600ec00086dd000a02143de898b13122fcc61e8be300361f5c1e1809716b61ab2013ccd115e5007e09f809702be013408240118cfa0032007c00300021b7400280d501060152004c0cd0011000e00185170006005c00780010006116436e811d1f960222007c05f0001000e00080af0dbe03ea000c003001e01e4000400f802600cc080801101fa000c01787bf132a20a44c98c8313222d944c58bf3025203ec0bd8027065200040078d6108ca00ac0ac80aa802300cc002801101f6000400980d50156007c0f6823901d2122c0ad801302020004002814b00b602340b681f9026900ce009800500060044019817b000202143df898b1322264c4ca8bf316ca320c414884b1d6605240678b9f138a03845668a6d159e2fe495b89e1001e14f415640338022001400080d51d66007e00280010006004c0f6801f02f602140a480f9019a0124019816b01ba02fa019c17b010a0ee41dd82b7017e024c0b14011805e000e00187bf13122f8c06f912700020044018c005010a079a008c0130006040400880fd0f7e26544148993190626245958be313222d944c58bf301f6037c0978001000a02140b38ded1afe33a400787eb18d6211444481290eaa19ec0a980771f5a02ac9398b2f0d86065c3d4832b006a040c1b784110882165c8ca4011800200cc00180fb01be0004009800501aa07b400880fb000a03540558239002619ec11b8e9b022206340fc807f026900460948a630299001e0188007159d000e0018001002200cc0098001000a01f4759801c8067004c00280850de60354016cbab00e207b40748075019a0252008c001000619e43798153023a1e3a004c1390245001e3eb808f1ac1000e00187bb132a20a44c98c8313222d944c58c3d0002004c003800913e62bcc53d8af90cde3e2495b811b001e0ab43ac8be11e6e127466a400f8026001404281bd081226a4008843880131eec4ca8829132639d4641898917c6262c61e80130012212c007801503921d24016400f8026212c004800f15d900461e180cf029100260098a731afe29d2003c98b187a2fcc0098005010a054c11b81110b2e001c3eb83c321ae0522003c67b1446054c0fd80bd01520c2c171853301d1000e00187bb132639d4641898917c626445b280010026001400d80d50022014405380091096001a00fc073009a039a004c00500020354004401b95aa102ca3840118f76264c64180010026001401c80d503da002453d8a91158e0b5c0e4804703f2049406781348013004c3dd89931906212c4ca88291cea26245f1898b187a0024539840b15122bb40e48d47002a00b2004c0130f76264c641884b132a20a473a898917c626445b2898b187a0024007cded039238dc016400994ea3a74532400795e629ec5488af9158e27840564003800219ec0a987bb132a20a44c98c8313122cac5f1899116ca31dc0098005010a0e344258003159a2b545368a831bda07b48bd840b01e649cc67491e304161faca638d470d86165c31b81970f520cac3aa8103020e0dbc03b883b108a22245208871006a21a455c81470882148c38a805300c5000e000867b02a61eec4c48be30026001474d82370222001c7598002800f) (q (ReplayFast.packedGroup 3 0xc000872f000e3974078400780020a8c0018007023a031c00240078002001409b811d000e019400c40078002000c09b872f07963964000870f023a0014777805c800b0004151800101de000400c800101da002c00380d503ca19ec74d816f0dd2001438780110c76312c3aa87a90011001600080ef0002006400380050676053a002c001000e1c3c397800502a607940068755001e2c92006c013001a0012009c0010e1e1cbc0098b25135a30f462a80028027000438780070eaa0c1c008c11d0419003605080068017000400c800300021c3c39784050796001c076867b02a6079413a828704720114a7340078002) (ReplayFast.packedGroup 1 0x101de001400180790006001437980711756284c03e80688007000415180010006001408e80e28007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454613 : (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) p2454613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h54 h58 h59 h61 h64 h91 h107 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3260 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3945,Z854,Z854⟩,(R u32 Z1536 32),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u7 Z296 7),Z3483,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z4036,Z993,Z993⟩,Z1725,(R u121 Z2525 121)⟩,⟨⟨Z473,Z3663,Z473,Z473⟩,(R u71 Z1150 71),Z1869,Z2681⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R u57 Z2072 57),Z2846⟩⟩,⟨⟨⟨Z35,Z3331,Z35,Z35⟩,⟨Z886,Z3969,Z886,Z886⟩,Z1576,Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1027 u5 5),Z4060,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1772 u43 43),Z2583⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3710,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1223 57),(R Z1904 u69 69),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u61 61),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),Z3991,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1640,(R u48 Z2392 48)⟩,⟨⟨(R u65 Z402 65),Z3579,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z4108,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1812,(R Z2619 u59 59)⟩,⟨⟨Z590,Z3763,Z590,Z590⟩,Z1277,(R u7 Z1965 7),(R u54 Z2758 54)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3902,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1480 u125 125),(R Z2169 u122 122),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3433,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z4013,Z964,Z964⟩,(R u65 Z1685 65),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z442,Z3623,Z442,Z442⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,Z1837,Z2650⟩,⟨⟨(R Z627 u69 69),Z3806,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1312,(R u71 Z2000 71),Z2823⟩,⟨⟨(R u1 Z811 1),Z3926,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R u107 Z2252 107),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3292 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3951,Z863,Z863⟩,(R u32 (R u27 Z1540 27) 32),Z2307⟩,⟨⟨(R u71 Z302 71),Z3491,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4042,Z998,Z998⟩,Z1733,(R u121 Z2532 121)⟩,⟨⟨(R Z496 u43 43),Z3689,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1156 71),Z1880,(R u120 Z2685 120)⟩,⟨⟨(R u70 Z677 70),Z3858,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1424 u91 91) u96 96),(R Z2086 u43 43),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3339,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z3975,Z895,Z895⟩,(R (R Z1585 u91 91) u96 96),Z2372⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z4079,Z1037,Z1037⟩,Z1778,(R Z2591 u122 122)⟩,⟨⟨Z557,Z3733,Z557,Z557⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1918 6),Z2712⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z162,Z3388,Z162,Z162⟩,⟨Z931,Z3997,Z931,Z931⟩,(R u1 Z1650 1),(R u107 Z2419 107)⟩,⟨⟨(R u65 Z411 65),Z3594,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4114,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1824 u44 44),Z2624⟩,⟨⟨(R Z602 u5 5),Z3778,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1973 7),(R u54 Z2762 54)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3906,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1484 32),(R u107 Z2203 107),Z3098⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3439,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u28 28),Z4018,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1696,(R u57 Z2493 57)⟩,⟨⟨Z450,Z3642,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4151,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,Z2657⟩,⟨⟨Z633,Z3813,Z633,Z633⟩,(R Z1320 u122 122),Z2005,(R u120 Z2833 120)⟩,⟨⟨(R u65 Z826 65),Z3930,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,(R u107 Z2259 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3957,Z872,Z872⟩,(R u27 Z1545 27),Z2315⟩,⟨⟨(R u71 Z310 71),Z3510,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4047,Z1002,Z1002⟩,Z1743,(R u54 Z2547 54)⟩,⟨⟨(R u107 Z513 107),Z3694,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u32 Z1174 32),Z1886,Z2689⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,(R u121 Z2100 121),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3353,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z900 27),Z3979,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 Z1595 32),(R Z2378 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z4085,Z1045,Z1045⟩,(R u107 Z1786 107),Z2595⟩,⟨⟨Z574,Z3752,Z574,Z574⟩,(R u121 Z1249 121),(R u70 Z1938 70),Z2739⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2154,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z188,Z3415,Z188,Z188⟩,⟨(R Z949 u91 91),Z4003,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1661,Z2424⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4120,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1828,(R Z2641 u123 123)⟩,⟨⟨Z610,Z3786,Z610,Z610⟩,Z1297,(R u7 Z1978 7),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,Z1488,(R u107 Z2211 107),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z4025,Z982,Z982⟩,Z1705,(R u57 Z2502 57)⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨(R u7 Z1127 7),Z4156,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,Z2667⟩,⟨⟨(R u6 Z644 6),Z3821,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1343 27) u28 28),(R u48 Z2022 48),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z834 65),Z3936,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1526,Z2269,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3965,Z878,Z878⟩,Z1550,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3519,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1017,Z4054,Z1017,Z1017⟩,Z1749,(R Z2565 u58 58)⟩,⟨⟨Z529,Z3701,Z529,Z529⟩,(R u120 Z1202 120),Z1895,Z2693⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1449,(R u121 Z2107 121),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z907 27),Z3983,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2384 48)⟩,⟨⟨(R u1 Z383 1),Z3574,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1054 u69 69),Z4102,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1800,Z2613⟩,⟨⟨Z578,Z3758,Z578,Z578⟩,(R u121 Z1261 121),(R u70 Z1949 70),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,(R Z1476 u125 125),(R Z2164 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3424,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z4009,Z954,Z954⟩,(R u65 Z1676 65),(R u48 Z2444 48)⟩,⟨⟨Z433,Z3616,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4134,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,(R Z2645 u123 123)⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,Z1303,(R u71 Z1993 71),Z2818⟩,⟨⟨(R u1 Z802 1),Z3918,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1493 32),(R (R u107 Z2220 107) u123 123),Z3200⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3458,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z4030,Z989,Z989⟩,Z1716,(R u121 Z2516 121)⟩,⟨⟨Z466,Z3656,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4161,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2677⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨Z845,Z3941,Z845,Z845⟩,(R Z1531 u96 96),Z2294,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3261 u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z856,Z3946,Z856,Z856⟩,(R u32 Z1537 32),Z2303⟩,⟨⟨(R u7 Z297 7),Z3486,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z4037,Z994,Z994⟩,Z1727,(R u121 Z2528 121)⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,(R u71 Z1152 71),(R Z1874 u5 5),Z2682⟩,⟨⟨(R u70 Z673 70),Z3840,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R u57 Z2074 57),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3333,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3970,Z889,Z889⟩,(R (R Z1581 u91 91) u96 96),Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z4061,Z1032,Z1032⟩,(R u107 Z1774 107),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3712,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1225 57),Z1905,(R u54 Z2704 54)⟩,⟨⟨(R u7 Z706 7),Z3877,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u61 61),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3992,Z921,Z921⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨(R u65 Z403 65),Z3589,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1065 6),Z4110,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1820 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z596,Z3764,Z596,Z596⟩,Z1286,(R u7 Z1967 7),(R u54 Z2759 54)⟩,⟨⟨(R u32 Z751 32),Z3903,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1481,(R u107 Z2197 107),Z3095⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u28 28),Z4014,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1687,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z443,Z3633,Z443,Z443⟩,⟨(R u7 Z1113 7),Z4147,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1838,Z2651⟩,⟨⟨(R Z628 u69 69),Z3809,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1317 u122 122),(R u71 Z2002 71),Z2824⟩,⟨⟨Z814,Z3927,Z814,Z814⟩,Z1506,(R u107 Z2253 107),(R (R Z3210 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z3295 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3952,Z866,Z866⟩,(R u32 (R u27 Z1541 27) 32),Z2309⟩,⟨⟨(R u71 Z303 71),Z3498,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4043,Z999,Z999⟩,Z1736,Z2537⟩,⟨⟨Z501,Z3690,Z501,Z501⟩,Z1158,Z1881,(R u120 Z2686 120)⟩,⟨⟨(R u70 Z679 70),Z3859,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1426 u91 91) u96 96),(R u121 (R u107 Z2093 107) 121),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3341,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z3976,Z896,Z896⟩,(R Z1586 u91 91),Z2374⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z4081,Z1039,Z1039⟩,(R u107 Z1780 107),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z561,Z3735,Z561,Z561⟩,(R u57 (R u27 Z1232 27) 57),(R u54 (R u6 Z1921 6) 54),Z2713⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,Z2144,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3390,Z163,Z163⟩,⟨Z937,Z3998,Z937,Z937⟩,(R u1 Z1655 1),(R u107 Z2420 107)⟩,⟨⟨(R u65 Z412 65),Z3595,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4116,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1825 u44 44),Z2626⟩,⟨⟨(R Z606 u5 5),Z3780,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1294 u58 58),(R u7 Z1974 7),(R u54 Z2770 54)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3907,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1485 32),(R u107 Z2205 107),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u28 28),Z4020,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1698,(R u57 Z2496 57)⟩,⟨⟨Z451,Z3644,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4152,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1842,Z2661⟩,⟨⟨(R u6 Z635 6),Z3816,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),Z2011,(R u120 Z2834 120)⟩,⟨⟨(R u65 Z828 65),Z3933,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2263,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3958,Z873,Z873⟩,(R u27 Z1546 27),Z2317⟩,⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4049,Z1003,Z1003⟩,Z1744,(R u54 Z2553 54)⟩,⟨⟨(R Z521 u91 91),Z3696,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1186 u56 56),Z1889,(R u120 Z2690 120)⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R u121 (R u107 Z2102 107) 121),(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z88,Z3355,Z88,Z88⟩,⟨Z902,Z3980,Z902,Z902⟩,(R u32 Z1601 32),(R Z2379 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3569,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z4087,Z1048,Z1048⟩,(R u107 Z1789 107),Z2601⟩,⟨⟨Z575,Z3754,Z575,Z575⟩,(R u121 Z1251 121),(R u70 Z1940 70),Z2742⟩,⟨⟨(R u71 Z729 71),Z3885,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2156,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z189,Z3417,Z189,Z189⟩,⟨(R Z950 u91 91),Z4004,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1670 65),(R u107 Z2425 107)⟩,⟨⟨Z425,Z3613,Z425,Z425⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1829,(R Z2642 u123 123)⟩,⟨⟨Z612,Z3787,Z612,Z612⟩,Z1298,Z1979,(R (R u54 Z2779 54) u56 56)⟩,⟨⟨(R u1 Z795 1),Z3915,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u107 Z2214 107),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3452,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z4026,Z985,Z985⟩,Z1707,(R u57 Z2503 57)⟩,⟨⟨Z459,Z3652,Z459,Z459⟩,⟨(R u7 Z1129 7),Z4157,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,(R u120 Z2674 120)⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2034 u56 56),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z835 65),Z3937,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1528 u96 96),(R Z2275 u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3966,Z880,Z880⟩,(R u27 Z1552 27),(R Z2327 u125 125)⟩,⟨⟨Z315,Z3521,Z315,Z315⟩,⟨Z1019,Z4056,Z1019,Z1019⟩,Z1752,Z2570⟩,⟨⟨Z532,Z3703,Z532,Z532⟩,(R Z1210 u96 96),(R Z1900 u69 69),Z2697⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),(R u121 Z2109 121),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z909 27),Z3984,(R u27 Z909 27),(R u27 Z909 27)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2385 48)⟩,⟨⟨(R u1 Z385 1),Z3575,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1055 u69 69),Z4104,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1803,(R Z2615 u59 59)⟩,⟨⟨Z579,Z3759,Z579,Z579⟩,(R Z1263 u91 91),(R Z1952 u118 118),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z739,Z3898,Z739,Z739⟩,(R Z1477 u125 125),(R Z2166 u122 122),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3425,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z4010,Z957,Z957⟩,(R u65 Z1679 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z434,Z3618,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4135,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1834,(R Z2646 u123 123)⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,Z1306,(R u71 Z1994 71),Z2819⟩,⟨⟨(R u1 Z804 1),Z3921,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1494 32),(R (R u107 Z2221 107) u123 123),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3477,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z4031,Z990,Z990⟩,Z1721,(R u121 Z2519 121)⟩,⟨⟨Z468,Z3658,Z468,Z468⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1854,(R u120 Z2678 120)⟩,⟨⟨(R u70 Z664 70),Z3833,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u27 Z1348 27) u59 59),(R Z2059 u112 112),Z2843⟩,⟨⟨Z847,Z3942,Z847,Z847⟩,(R Z1533 u96 96),(R (R Z2297 u46 46) u61 61),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3263 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3947,Z858,Z858⟩,(R u32 Z1538 32),Z2304⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3488,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4039,Z995,Z995⟩,Z1730,(R u121 Z2529 121)⟩,⟨⟨(R u27 Z477 27),Z3670,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1153 71),(R Z1875 u5 5),Z2683⟩,⟨⟨(R u70 Z674 70),Z3841,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1422 u91 91) u96 96),(R u57 Z2081 57),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3335,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3973,Z892,Z892⟩,(R (R Z1582 u91 91) u96 96),Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3547,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z4062,Z1034,Z1034⟩,Z1775,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3713,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1226 57),(R u6 Z1912 6),(R u54 Z2706 54)⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,(R (R Z2141 u44 44) u58 58),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨Z925,Z3993,Z925,Z925⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨(R u65 Z405 65),Z3591,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4111,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1821 u44 44),Z2621⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1968 7),(R u54 Z2760 54)⟩,⟨⟨(R u48 Z752 48),Z3904,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1482 32),(R u107 Z2198 107),Z3096⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3436,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u28 28),Z4015,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1693,Z2488⟩,⟨⟨Z446,Z3635,Z446,Z446⟩,⟨(R u7 Z1116 7),Z4148,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1839,Z2655⟩,⟨⟨(R Z630 u69 69),Z3810,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1318 u122 122),(R u71 Z2003 71),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z821 65),Z3928,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R u107 Z2257 107),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3301 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3955,Z868,Z868⟩,(R u32 Z1543 32),Z2311⟩,⟨⟨(R u71 Z308 71),Z3508,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4045,Z1000,Z1000⟩,Z1741,Z2541⟩,⟨⟨(R u107 Z504 107),Z3691,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1163,Z1883,Z2687⟩,⟨⟨Z682,Z3860,Z682,Z682⟩,Z1428,(R u121 Z2096 121),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3351,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,Z3977,Z897,Z897⟩,(R u32 Z1589 32),(R Z2376 u112 112)⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨Z1041,Z4083,Z1041,Z1041⟩,(R u107 Z1783 107),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z562,Z3737,Z562,Z562⟩,(R u57 Z1234 57),(R u54 (R u6 Z1924 6) 54),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,Z2148,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z164,Z3412,Z164,Z164⟩,⟨(R Z945 u91 91),Z4001,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1656 1),(R u107 Z2421 107)⟩,⟨⟨Z417,Z3596,Z417,Z417⟩,⟨(R u6 Z1074 6),Z4117,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2627⟩,⟨⟨Z607,Z3783,Z607,Z607⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1976 7),(R u54 Z2771 54)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3908,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1486,(R u107 Z2207 107),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z4021,Z978,Z978⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨Z453,Z3645,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4153,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1846,Z2662⟩,⟨⟨(R u6 Z638 6),Z3817,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1333 27),(R u48 Z2013 48),(R u120 Z2835 120)⟩,⟨⟨(R u65 Z830 65),Z3934,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2264,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3961,Z875,Z875⟩,(R u27 Z1547 27),(R Z2323 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3515,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4051,Z1004,Z1004⟩,Z1745,(R u54 Z2554 54)⟩,⟨⟨Z527,Z3697,Z527,Z527⟩,(R u120 Z1193 120),Z1890,(R u120 Z2691 120)⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,(R u121 (R u107 Z2104 107) 121),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z903 27),Z3981,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u32 (R Z1608 u28 28) 32),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3570,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z4088,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1795,Z2607⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,(R u121 Z1252 121),(R u70 Z1944 70),Z2745⟩,⟨⟨(R u71 Z730 71),Z3886,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2158,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3420,Z190,Z190⟩,⟨Z951,Z4005,Z951,Z951⟩,(R u65 Z1673 65),(R u107 Z2427 107)⟩,⟨⟨Z428,Z3614,Z428,Z428⟩,⟨(R u70 Z1089 70),Z4122,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1830,Z2643⟩,⟨⟨Z613,Z3789,Z613,Z613⟩,Z1300,(R u71 Z1988 71),Z2806⟩,⟨⟨(R u1 Z798 1),Z3916,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R (R u107 Z2217 107) u123 123),Z3158⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3454,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z4027,Z986,Z986⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨Z460,Z3653,Z460,Z460⟩,⟨(R u7 Z1130 7),Z4159,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,Z2675⟩,⟨⟨(R u6 Z650 6),Z3824,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u120 Z2040 120),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z837 65),Z3938,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1529 u96 96),Z2276,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3327,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3967,Z882,Z882⟩,(R u27 Z1553 27),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3522,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1022,Z4057,Z1022,Z1022⟩,Z1758,Z2571⟩,⟨⟨Z538,Z3707,Z538,Z538⟩,Z1216,(R Z1901 u69 69),Z2700⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),Z2117,(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3987,Z911,Z911⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u48 Z2386 48)⟩,⟨⟨(R u65 Z396 65),Z3577,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4106,Z1057,Z1057⟩,Z1806,(R Z2616 u59 59)⟩,⟨⟨Z580,Z3760,Z580,Z580⟩,Z1269,Z1958,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u32 Z745 32),Z3900,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1478 u125 125),(R Z2167 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3427,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,Z4011,Z958,Z958⟩,(R u65 Z1682 65),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4137,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1835,Z2647⟩,⟨⟨Z622,Z3803,Z622,Z622⟩,Z1307,(R u71 Z1997 71),Z2820⟩,⟨⟨(R u1 Z806 1),Z3922,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1496 32),(R (R u107 Z2222 107) u123 123),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3479,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z991,Z4032,Z991,Z991⟩,Z1722,(R u121 Z2522 121)⟩,⟨⟨Z469,Z3660,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,(R u120 Z2679 120)⟩,⟨⟨(R u70 Z667 70),Z3835,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2064,Z2844⟩,⟨⟨Z849,Z3943,Z849,Z849⟩,Z1534,(R (R Z2299 u46 46) u61 61),(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3948,Z860,Z860⟩,(R u32 (R u27 Z1539 27) 32),Z2306⟩,⟨⟨(R u71 Z301 71),Z3489,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z997,Z4041,Z997,Z997⟩,Z1731,(R u121 Z2531 121)⟩,⟨⟨(R u27 Z480 27),Z3686,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1155 71),(R Z1876 u5 5),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1423 u91 91) u96 96),(R u57 Z2083 57),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3337,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3974,Z894,Z894⟩,(R (R Z1583 u91 91) u96 96),Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3548,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z4078,Z1035,Z1035⟩,(R u107 Z1777 107),(R Z2590 u118 118)⟩,⟨⟨Z556,Z3715,Z556,Z556⟩,(R u57 (R u27 Z1229 27) 57),(R u54 (R u6 Z1915 6) 54),(R u54 Z2710 54)⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R (R Z2142 u46 46) u58 58),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨Z928,Z3994,Z928,Z928⟩,(R u1 Z1649 1),(R Z2408 u43 43)⟩,⟨⟨(R u65 Z408 65),Z3593,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z4112,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1823 u44 44),Z2623⟩,⟨⟨(R Z601 u5 5),Z3776,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1971 7),(R u54 Z2761 54)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3905,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1483 32),(R u107 Z2201 107),Z3097⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3437,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u28 28),Z4016,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1695,(R u57 Z2490 57)⟩,⟨⟨Z448,Z3641,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4150,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1840,Z2656⟩,⟨⟨(R Z631 u69 69),Z3811,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1319 u122 122),(R u71 Z2004 71),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z824 65),Z3929,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,(R u107 Z2258 107),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3313 u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,Z3956,Z871,Z871⟩,(R u32 Z1544 32),Z2313⟩,⟨⟨(R u71 Z309 71),Z3509,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4046,Z1001,Z1001⟩,Z1742,(R u54 Z2542 54)⟩,⟨⟨(R u107 Z507 107),Z3692,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u32 Z1168 32),Z1884,Z2688⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1430,(R u121 Z2098 121),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3352,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3978,Z898,Z898⟩,(R u32 Z1590 32),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z4084,Z1043,Z1043⟩,Z1784,Z2594⟩,⟨⟨Z563,Z3739,Z563,Z563⟩,(R u57 Z1235 57),(R u70 Z1935 70),Z2738⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2150,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z187,Z3413,Z187,Z187⟩,⟨(R Z948 u91 91),Z4002,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨Z421,Z3598,Z421,Z421⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4118,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1827,Z2632⟩,⟨⟨Z609,Z3784,Z609,Z609⟩,Z1296,(R u7 Z1977 7),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3911,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1487,(R u107 Z2209 107),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4023,Z981,Z981⟩,Z1704,(R u57 Z2499 57)⟩,⟨⟨Z454,Z3647,Z454,Z454⟩,⟨(R u7 Z1126 7),Z4155,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1847,Z2663⟩,⟨⟨(R u6 Z641 6),Z3818,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1336 27),(R u48 Z2016 48),(R u120 Z2836 120)⟩,⟨⟨(R u65 Z832 65),Z3935,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,Z2265,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3962,Z876,Z876⟩,Z1549,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z4052,Z1013,Z1013⟩,Z1746,(R u54 Z2560 54)⟩,⟨⟨Z528,Z3699,Z528,Z528⟩,(R u120 Z1196 120),Z1892,(R u120 Z2692 120)⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1442,(R u121 (R u107 Z2106 107) 121),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3982,Z905,Z905⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2382⟩,⟨⟨(R u1 Z379 1),Z3572,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z4089,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2610⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,(R u121 Z1260 121),(R u70 Z1946 70),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2161,Z3052⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3422,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z4006,Z952,Z952⟩,(R u65 Z1675 65),(R Z2432 u112 112)⟩,⟨⟨Z431,Z3615,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4133,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1832,(R Z2644 u123 123)⟩,⟨⟨Z616,Z3791,Z616,Z616⟩,Z1301,(R u71 Z1991 71),Z2817⟩,⟨⟨(R u1 Z800 1),Z3917,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1492 32),(R (R u107 Z2219 107) u123 123),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3456,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z4029,Z988,Z988⟩,Z1715,(R u57 Z2506 57)⟩,⟨⟨Z463,Z3654,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4160,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2676⟩,⟨⟨(R Z656 u46 46),Z3825,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u120 Z2043 120),(R u120 Z2840 120)⟩,⟨⟨Z840,Z3940,Z840,Z840⟩,(R Z1530 u96 96),Z2289,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3328,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3968,Z884,Z884⟩,Z1575,Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1025 u5 5),Z4058,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1768 u43 43),Z2577⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3708,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 (R u27 Z1220 27) 57),(R Z1902 u69 69),(R u54 Z2701 54)⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),Z2126,(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z3988,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 Z2390 48)⟩,⟨⟨(R u65 Z399 65),Z3578,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4107,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1811,(R Z2618 u59 59)⟩,⟨⟨Z583,Z3762,Z583,Z583⟩,Z1275,(R u7 Z1962 7),(R Z2752 u125 125)⟩,⟨⟨(R u48 Z746 48),Z3901,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1479 u125 125),(R Z2168 u122 122),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3432,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z963,Z4012,Z963,Z963⟩,(R u65 Z1684 65),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R Z1105 u118 118),Z4138,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1836,Z2649⟩,⟨⟨Z625,Z3805,Z625,Z625⟩,Z1309,(R u71 Z1999 71),Z2821⟩,⟨⟨(R u1 Z808 1),Z3925,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1497 32),(R u107 Z2251 107),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3481,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z4034,Z992,Z992⟩,Z1724,(R u121 Z2523 121)⟩,⟨⟨Z472,Z3661,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R u120 Z2680 120)⟩,⟨⟨(R u70 Z668 70),Z3837,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R u57 Z2070 57),Z2845⟩,⟨⟨Z850,Z3944,Z850,Z850⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2300 u46 46) u61 61),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
