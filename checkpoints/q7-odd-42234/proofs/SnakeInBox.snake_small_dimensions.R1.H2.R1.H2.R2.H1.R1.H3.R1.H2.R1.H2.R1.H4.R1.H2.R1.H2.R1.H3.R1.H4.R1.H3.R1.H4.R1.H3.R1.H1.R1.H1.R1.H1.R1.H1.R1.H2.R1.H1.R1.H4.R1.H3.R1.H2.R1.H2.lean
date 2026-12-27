import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2462270 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17181941996) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 116560447045686) (lf 6644097059) (lf 6644097059)) (lf 105015911276699) (lf 16577519767)) (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (lf 6789194545579406164104) (lf 12819341497) (lf 68725718556701)) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 44535120453641) (lf 15906709731)) (node (node (lf 981886983818403986) (lf 16912539772) (lf 981886983818403986) (lf 981886983818403986)) (lf 279253966913945638) (lf 6375989323) (lf 909419))) (node (node (node (lf 1335443) (lf 140204310388927) (lf 1335443) (lf 1335443)) (node (lf 10773096719422698307588) (lf 119860189937736) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11658617006051033448476) (lf 16711884953)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 1153025970829459632) (lf 15101321423)) (node (node (lf 6715326495144419672198) (lf 12080685108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466419) (lf 128107132035209) (lf 6644359207)) (node (node (lf 12684861595) (lf 14228267092) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 8781650092566125297862) (lf 140203773485263))) (node (node (node (lf 319495) (lf 17249050849) (lf 319495) (lf 319495)) (node (lf 3154436131) (lf 139652607492186) (lf 3154436131) (lf 3154436131)) (lf 139100905971885) (lf 51133398278219)) (node (node (lf 5570224147) (lf 3211583) (lf 5570224147) (lf 5570224147)) (lf 7315267629) (lf 13624729795) (lf 53332689952801)) (node (node (lf 88520954929289) (lf 16644087928) (lf 88520954929289) (lf 88520954929289)) (lf 12282388627) (lf 129206375243971) (lf 58830516477995)) (node (node (lf 10805829787) (lf 102264782405656) (lf 10805829787) (lf 10805829787)) (lf 12416639129) (lf 1008921229322190992) (lf 6577340466))) (node (node (node (lf 630801) (lf 3178765) (lf 630801) (lf 630801)) (lf 26940786647049) (lf 12819325103) (lf 122060489179290)) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (lf 3288719403) (lf 13758963909) (lf 1013431976446263456)) (node (node (lf 50031738740763) (lf 12214919222) (lf 50031738740763) (lf 50031738740763)) (lf 99517816152213) (lf 7315529805) (lf 7315742797)) (node (node (lf 10625756950164884652048) (lf 128654135607336) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1531963) (lf 414377900465750036) (lf 141303956185273)))) (node (node (node (node (lf 286727) (lf 16980476092) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (lf 855787295844221082) (lf 135254427353238)) (node (node (lf 385055) (lf 3195163) (lf 385055) (lf 385055)) (lf 8560118009301034123400) (lf 17248542905) (lf 53332690034767)) (node (node (lf 30238247673875) (lf 1105925) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 43985364631560) (lf 15235326117)) (node (node (lf 1946378261) (lf 10201735192) (lf 1946378261) (lf 1946378261)) (lf 279253416822489110) (lf 7449862223) (lf 1040495))) (node (node (node (lf 1089541) (lf 1153061708850118846) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 138551887888456) (lf 11611185315) (lf 11611185315)) (lf 12685107357) (lf 136903762026697)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (lf 129205167055019) (lf 1153024871049330848) (lf 140202833862815)) (node (node (lf 31338296188951) (lf 12483338298) (lf 31338296188951) (lf 31338296188951)) (lf 3557187603) (lf 8560262138234951729288) (lf 7382548518)) (node (node (lf 846764701413228692) (lf 15033573472) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339772715033) (lf 5436465225) (lf 131407344681134))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 139653010145376) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 50033349713947)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 46734143692867) (lf 436900847076114464)) (node (node (lf 88520954912905) (lf 17046741118) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 129207314800843) (lf 486447590205374506)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 136901614297241) (lf 5704933443) (lf 16510632114))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 252227970163589128) (lf 12819292319) (lf 53332555816989)) (node (node (lf 83418980840616371454885892) (lf 3195219) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3154468903) (lf 1630279) (lf 1153045214162190496)) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571364) (lf 14027432139) (lf 8389501005)) (node (node (lf 15100813471) (lf 100067638165556) (lf 15100813471) (lf 15100813471)) (lf 33539064422427) (lf 14497259668) (lf 1153058410315186360)))) (node (node (node (node (lf 548899) (lf 8523726942) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 14564368585)) (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (lf 58827831894059) (lf 12685090977) (lf 69825498701855)) (node (node (lf 100615582834835) (lf 1187845) (lf 100615582834835) (lf 100615582834835)) (lf 3288719401) (lf 128106595147973) (lf 15906414757)) (node (node (lf 4093911069) (lf 12080783412) (lf 4093911069) (lf 4093911069)) (lf 105015642742935) (lf 14966989007) (lf 8523735087))) (node (node (node (lf 565253) (lf 141304359002361) (lf 565253) (lf 565253)) (node (lf 12148088997) (lf 128657088397396) (lf 12148088997) (lf 12148088997)) (lf 139100906021045) (lf 123709622395033)) (node (node (lf 1450129) (lf 3244337) (lf 1450129) (lf 1450129)) (lf 1053944579064430763) (lf 5570601027) (lf 140202699612367)) (node (node (lf 252219172996694036) (lf 14228168788) (lf 252219172996694036) (lf 252219172996694036)) (lf 3959840803) (lf 58829979623499) (lf 136904835670185)) (node (node (lf 4228128799) (lf 16644186232) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 6510223437) (lf 7382859856))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 783718705347707014) (lf 138555109113976) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216705567) (lf 414381199000682522)) (node (node (lf 12013756563) (lf 3342661) (lf 12013756563) (lf 12013756563)) (lf 11879686309) (lf 11953868503918561476612) (lf 123710025179297)) (node (node (lf 7969714099905612644488) (lf 1187975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524986916) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 14966579351) (lf 139648178307096) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 12470404363979179180050) (lf 2089207))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (lf 128104984289447) (lf 105015911309487) (lf 68725718605901)) (node (node (lf 99516339626131) (lf 3342685) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 113812943986883) (lf 811043)) (node (node (lf 120409073885339) (lf 14630838362) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 15906513101) (lf 15906726093)) (node (node (lf 8264866511433774596240) (lf 119858847760436) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 279256166205571098) (lf 14967054535) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 69826371108926) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 16711950553)) (node (node (lf 1695879) (lf 3195173) (lf 1695879) (lf 1695879)) (lf 10994736881380318609451) (lf 17248526497) (lf 15101321435)) (node (node (lf 12282175639) (lf 10201636888) (lf 12282175639) (lf 12282175639)) (lf 11879702701) (lf 128106595147913) (lf 127558517031076)) (node (node (lf 6241624093) (lf 12483436602) (lf 6241624093) (lf 6241624093)) (lf 9076653869361651925142) (lf 16040714443) (lf 69826438324303))) (node (node (node (lf 1613957) (lf 17249067257) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 123159932829786) (lf 30239321546787) (lf 30239321546787)) (lf 12685058205) (lf 1794139)) (node (node (lf 1812111379) (lf 3244349) (lf 1812111379) (lf 1812111379)) (lf 4094009387) (lf 6644359235) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 15033475168) (lf 88520954929301) (lf 88520954929301)) (lf 12148170915) (lf 113813212455107) (lf 59930565173323)) (node (node (lf 6375596059) (lf 17046839422) (lf 6375596059) (lf 6375596059)) (lf 101717107974313) (lf 123709085573325) (lf 7248412720))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 11732696719070832541726) (lf 122060489179290)) (node (node (lf 46730922074131) (lf 3342663) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 117111747289283) (lf 141302345441489)) (node (node (lf 7969822190145161560200) (lf 11275395112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524872212) (lf 6241755211) (lf 1062978719843958954)) (node (node (lf 53328528793629) (lf 109962437656616) (lf 53328528793629) (lf 53328528793629)) (lf 16711622825) (lf 51132995510293) (lf 141303956300009))) (node (node (node (lf 1679517) (lf 3195157) (lf 1679517) (lf 1679517)) (lf 128104984289445) (lf 140200551866527) (lf 53332555767837)) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 927851487757353094) (lf 1859779)) (node (node (lf 120409073868947) (lf 15704580202) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680295) (lf 5436465227) (lf 16980484301)) (node (node (lf 3422855203) (lf 138550545711156) (lf 3422855203) (lf 3422855203)) (lf 103916399648939) (lf 14564253847) (lf 8389361724))))) (node (node (node (node (node (lf 286725) (lf 140754468831420) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 119858981978166) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 135254830153926)) (node (node (lf 253959) (lf 3227927) (lf 253959) (lf 253959)) (lf 8560118009301034123428) (lf 12819341473) (lf 105180088500219139439820828)) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 43985364631620) (lf 15638225093)) (node (node (lf 981886983952621714) (lf 17046683655) (lf 981886983952621714) (lf 981886983952621714)) (lf 279253966913945622) (lf 7449731147) (lf 8523735147))) (node (node (node (lf 1597587) (lf 140204310257855) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 123158724870216) (lf 99517145063587) (lf 99517145063587)) (lf 11658900734477227884572) (lf 123709622493385)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 1153025970829459616) (lf 17114603743)) (node (node (lf 1253401) (lf 12214255621) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 8560262142083443769540) (lf 7382777926)) (node (node (lf 10805813397) (lf 14630469649) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 1712209) (lf 140203773485231))) (node (node (node (lf 581639) (lf 17249018081) (lf 581639) (lf 581639)) (node (lf 3691307043) (lf 128657893703776) (lf 3691307043) (lf 3691307043)) (lf 139100905971869) (lf 51133398278171)) (node (node (lf 5570256915) (lf 3244351) (lf 5570256915) (lf 5570256915)) (lf 4094009381) (lf 15235342531) (lf 53332555735073)) (node (node (lf 119307817394327) (lf 16912449541) (lf 119307817394327) (lf 119307817394327)) (lf 12550824099) (lf 129207314784459) (lf 495455339820105802)) (node (node (lf 10805829783) (lf 109961363914776) (lf 10805829783) (lf 10805829783)) (lf 16711622839) (lf 1008921229322158224) (lf 2023651))) (node (node (node (lf 237573) (lf 3195149) (lf 237573) (lf 237573)) (lf 2066251531580122365960) (lf 12819325087) (lf 53332555817045)) (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (lf 3288719399) (lf 14295834821) (lf 1153045214564909216)) (node (node (lf 50031738707987) (lf 12482723847) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447589) (lf 6241755205) (lf 7315742765)) (node (node (lf 10805829789) (lf 136350717116456) (lf 10805829789) (lf 10805829789)) (lf 34638710399019) (lf 50583239688212) (lf 141303956054201)))) (node (node (node (node (lf 548871) (lf 140754468831420) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 138550679928886) (lf 12013838499) (lf 12013838499)) (lf 855787295844155546) (lf 1108007568620961942)) (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (lf 8560118009301034107016) (lf 12819243169) (lf 69825498701915)) (node (node (lf 30238650343447) (lf 1089543) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 43985364615176) (lf 15906709701)) (node (node (lf 4093878299) (lf 11274616849) (lf 4093878299) (lf 4093878299)) (lf 101717107957911) (lf 4058707078566841499718) (lf 909391))) (node (node (node (lf 73733) (lf 1153061708849987774) (lf 73733) (lf 73733)) (node (lf 12148056227) (lf 139651399532616) (lf 12148056227) (lf 12148056227)) (lf 16980091067) (lf 119311307448473)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (lf 129205167022243) (lf 1597507) (lf 14967070927)) (node (node (lf 18143619751945) (lf 13422362629) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 8560262142083443769480) (lf 16712016073)) (node (node (lf 1302559) (lf 15704342545) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 6510223439) (lf 139654017433774))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 136355146301546) (lf 100616656707747) (lf 100616656707747)) (lf 34638576148511) (lf 423388948615282762)) (node (node (lf 12013707411) (lf 3178821) (lf 12013707411) (lf 12013707411)) (lf 11611234469) (lf 46734412128323) (lf 53332622835744)) (node (node (lf 119307817394325) (lf 139271) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834789) (lf 129207314768067) (lf 495454789460115498)) (node (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (lf 12416622761) (lf 5704933395) (lf 17114800375))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (lf 252227970163572744) (lf 17114325175) (lf 51133398294605)) (node (node (lf 86321931657363) (lf 3277139) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 4899528771) (lf 1859683)) (node (node (lf 120407194837147) (lf 14227767303) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571348) (lf 13758980293) (lf 8389500973)) (node (node (lf 10805813401) (lf 102266661453876) (lf 10805813401) (lf 10805813401)) (lf 34638576115739) (lf 118761551593620) (lf 1153058410315055288)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523726910) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 119859250413626) (lf 15235080355) (lf 15235080355)) (lf 33539064504365) (lf 16711885013)) (node (node (lf 1695889) (lf 3244321) (lf 1695889) (lf 1695889)) (lf 58827831861283) (lf 17248526521) (lf 69825364451407)) (node (node (lf 10268893331) (lf 1089553) (lf 10268893331) (lf 10268893331)) (lf 3288703017) (lf 119311039013063) (lf 129757943185604)) (node (node (lf 6241394717) (lf 12214255633) (lf 6241394717) (lf 6241394717)) (lf 135801968320663) (lf 16040730831) (lf 8523735147))) (node (node (node (lf 1122437) (lf 141304359002337) (lf 1122437) (lf 1122437)) (node (lf 12148121765) (lf 136353669906516) (lf 12148121765) (lf 12148121765)) (lf 139100906021037) (lf 136904298930329)) (node (node (lf 1712273) (lf 3309873) (lf 1712273) (lf 1712273)) (lf 1053944578930204834) (lf 6644342851) (lf 140202699612319)) (node (node (lf 252215324504653832) (lf 14630469637) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840787) (lf 58829979607107) (lf 136355079848104)) (node (node (lf 6375612447) (lf 16912449553) (lf 6375612447) (lf 6375612447)) (lf 66524279119897) (lf 6510223433) (lf 7382859824))) (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819747502366670982) (lf 139654620758136) (lf 819747502366670982) (lf 819747502366670982)) (lf 69823216672815) (lf 423388398255423514)) (node (node (lf 801725406134829203) (lf 3162439) (lf 801725406134829203) (lf 801725406134829203)) (lf 12685025453) (lf 112713432342723) (lf 141302345490641)) (node (node (lf 7969822190145161576596) (lf 10200743943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524986900) (lf 1679437) (lf 1071986469458690250)) (node (node (lf 14966841503) (lf 98967321215016) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 1744981) (lf 17114783927))) (node (node (node (lf 1417349) (lf 3260687) (lf 1417349) (lf 1417349)) (lf 128105521160359) (lf 105015911309471) (lf 68725718605853)) (node (node (lf 117108525670547) (lf 3162463) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 13490512067) (lf 7181459523)) (node (node (lf 102815008776339) (lf 15033171975) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 15906480325) (lf 15906726061)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 270248416591036442) (lf 16577716441) (lf 68726792364093)))) (node (node (node (node (lf 1204359) (lf 141304358887647) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 138550948364346) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 15101272217)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 17248493745) (lf 123710025195727)) (node (node (lf 10671546515) (lf 11274616837) (lf 10671546515) (lf 10671546515)) (lf 11879702697) (lf 128107132035269) (lf 129757540286628)) (node (node (lf 3394471143134332141588) (lf 13422362641) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 9076626847213796245654) (lf 14966972615) (lf 69826438324271))) (node (node (node (lf 1105927) (lf 17249067233) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 128657491050586) (lf 2751782947) (lf 2751782947)) (lf 16980091061) (lf 52233044189267)) (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 13356277955) (lf 1843297)) (node (node (lf 84122774184073) (lf 15704342533) (lf 84122774184073) (lf 84122774184073)) (lf 12148170899) (lf 120410416455883) (lf 59930565173291)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 101717107974297) (lf 123709085573321) (lf 811091))) (node (node (node (lf 7379382255801213173892) (lf 3178761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663461) (lf 11732696719070832476190) (lf 14899962010)) (node (node (lf 29139004465171) (lf 3162443) (lf 29139004465171) (lf 29139004465171)) (lf 15906349229) (lf 13758931139) (lf 123709622460577)) (node (node (lf 1269787) (lf 12080021511) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 7315497035) (lf 1071985919098699946)) (node (node (lf 53328528793625) (lf 116559507521576) (lf 53328528793625) (lf 53328528793625)) (lf 16711622809) (lf 50583239802948) (lf 141303956299961))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (lf 128105521160357) (lf 140200551833775) (lf 68725987057741)) (node (node (lf 117110136316053) (lf 3342687) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 1646665) (lf 1859747)) (node (node (lf 837756402579759250) (lf 16643981319) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307680279) (lf 5436465223) (lf 16980484269)) (node (node (lf 6644080675) (lf 139650057355316) (lf 6644080675) (lf 6644080675)) (lf 103916399648923) (lf 16577667223) (lf 68726725247036))))) (node (node (node (node (node (lf 548869) (lf 17181941948) (lf 548869) (lf 548869)) (node (lf 3615787041520735256611) (lf 123157516910646) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 102816351084699) (lf 122060287819926)) (node (node (lf 385031) (lf 3277079) (lf 385031) (lf 385031)) (lf 8560081976655523119240) (lf 17248542909) (lf 105181121517887267174711324)) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 360328107062231048) (lf 15638225061)) (node (node (lf 1286173) (lf 17046757502) (lf 1286173) (lf 1286173)) (lf 252231819058266134) (lf 6375989319) (lf 7449960527))) (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (node (lf 11342749859) (lf 128656283091016) (lf 11342749859) (lf 11342749859)) (lf 12685107381) (lf 136904298930389)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (lf 102816082649251) (lf 1153025970829394080) (lf 15101321375)) (node (node (lf 18143619768341) (lf 12214902838) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 7969930299079227113608) (lf 7382777894)) (node (node (lf 12684894365) (lf 14630920282) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 53331750412365) (lf 139654017663182))) (node (node (node (lf 1122439) (lf 1157564759124410592) (lf 1122439) (lf 1122439)) (node (lf 3691372583) (lf 136354475212896) (lf 3691372583) (lf 3691372583)) (lf 9298010295745849426076) (lf 51133398212635)) (node (node (lf 3025491222364862709779) (lf 3277119) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315234853) (lf 1017924579749298371) (lf 53332622934096)) (node (node (lf 119307280507017) (lf 16912523388) (lf 119307280507017) (lf 119307280507017)) (lf 12550824083) (lf 120410416439491) (lf 495455339820105770)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 101717107875993) (lf 1008921229187940496) (lf 2023603))) (node (node (node (lf 368645) (lf 3244301) (lf 368645) (lf 368645)) (lf 252227970163589156) (lf 17114325179) (lf 53332555817037)) (node (node (lf 46732801187861) (lf 3342673) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 14295867589) (lf 1153045214564843680)) (node (node (lf 10404224882845128286226) (lf 12483354682) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973625493) (lf 7315497029) (lf 68726792478797)) (node (node (lf 10805829785) (lf 138549740404776) (lf 10805829785) (lf 10805829785)) (lf 34638710399003) (lf 119311307415701) (lf 136904835801273)))) (node (node (node (node (lf 286739) (lf 2089087) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 139650191573046) (lf 15235063971) (lf 15235063971)) (lf 846779546229620890) (lf 135254830006422)) (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 17248542897) (lf 53332690034719)) (node (node (lf 10256524826167014998022) (lf 1106053) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1450033) (lf 114912455614661) (lf 15906709669)) (node (node (lf 6241361947) (lf 11275477032) (lf 6241361947) (lf 6241361947)) (lf 105015642841239) (lf 14027448523) (lf 909359))) (node (node (node (lf 172037) (lf 1153061708313116862) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 119860995244116) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 136903762026649)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (lf 837765199746654370) (lf 4765294659) (lf 17114587355)) (node (node (lf 31338296188949) (lf 13422862408) (lf 31338296188949) (lf 31338296188949)) (lf 3691405347) (lf 8560262142083443753096) (lf 16712016041)) (node (node (lf 2214846491) (lf 15704662122) (lf 2214846491) (lf 2214846491)) (lf 66524279136281) (lf 53331750395977) (lf 7449976913))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 138554169589866) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 423388948615282714)) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 46734412161093) (lf 53332488618016)) (node (node (lf 119309428007061) (lf 1187847) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 981897982156300482) (lf 131407546245323)) (node (node (lf 14966579355) (lf 136349643374616) (lf 14966579355) (lf 14966579355)) (lf 12416622745) (lf 6107586627) (lf 2040055))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (lf 128104447402149) (lf 17114325167) (lf 68725718605909)) (node (node (lf 99516071190675) (lf 3178845) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 5302198343) (lf 876643)) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (lf 828761849185206420) (lf 15906480331) (lf 13429788191944845393964)) (node (node (lf 15100813469) (lf 109963242962996) (lf 15100813469) (lf 15100813469)) (lf 279256166205636650) (lf 14295793812) (lf 1121531562716496056)))) (node (node (node (node (lf 1204357) (lf 8523595838) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 123157785346106) (lf 12013887651) (lf 12013887651)) (lf 33539064504349) (lf 14564368537)) (node (node (lf 1302663) (lf 3277089) (lf 1302663) (lf 1302663)) (lf 10994520702001000833058) (lf 12685025441) (lf 69825364451359)) (node (node (lf 100615985504407) (lf 1187973) (lf 100615985504407) (lf 100615985504407)) (lf 11215841098488869093392) (lf 114912455614601) (lf 129757943185572)) (node (node (lf 4093878293) (lf 12215001142) (lf 4093878293) (lf 4093878293)) (lf 7010591510958326464662) (lf 13893198023) (lf 7449960527))) (node (node (node (lf 1220741) (lf 17249067261) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 138552693194836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021021) (lf 136903761928345)) (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 5033746499) (lf 17114587343)) (node (node (lf 252219172996694024) (lf 14630821978) (lf 252219172996694024) (lf 252219172996694024)) (lf 12282405043) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 2080595991) (lf 16912621692) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 101553310987325458780586000) (lf 60480387940400))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800968704134) (lf 139654889193596) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216672799) (lf 122610245001371)) (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 117111478853827) (lf 123710025113761)) (node (node (lf 7969822186296669536392) (lf 10201653272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 252230719546621972) (lf 5436448843) (lf 1071986469458690218)) (node (node (lf 8191210140627843104918) (lf 100066832859176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 51132995625029) (lf 2023607))) (node (node (node (lf 1679493) (lf 3293455) (lf 1679493) (lf 1679493)) (lf 101716705222821) (lf 140200551866551) (lf 53332555767885)) (node (node (lf 117110136283283) (lf 3211615) (lf 117110136283283) (lf 117110136283283)) (lf 4058562945784431853606) (lf 13893181639) (lf 7181459491)) (node (node (lf 120407194820755) (lf 15033491552) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930791) (lf 1062963875027697860) (lf 139104127639757)) (node (node (lf 2617548835) (lf 128654940913716) (lf 2617548835) (lf 2617548835)) (lf 279255615845777434) (lf 14967054487) (lf 8389492828)))) (node (node (node (node (lf 1335431) (lf 141304358887615) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 139650460008506) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810925) (lf 16711885001)) (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (lf 129204361732267) (lf 17248428193) (lf 140202833862875)) (node (node (lf 12282159251) (lf 11275378728) (lf 12282159251) (lf 12282159251)) (lf 11879686313) (lf 128107668906181) (lf 129757942939812)) (node (node (lf 10805813403) (lf 13422960712) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651826838) (lf 16040714439) (lf 8523735119))) (node (node (node (lf 73735) (lf 141304224751841) (lf 73735) (lf 73735)) (node (lf 3154452519) (lf 136354072559706) (lf 3154452519) (lf 3154452519)) (lf 16980091053) (lf 52233044189259)) (node (node (lf 5570207763) (lf 3309885) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 13624713411) (lf 53332690051153)) (node (node (lf 101715094462613) (lf 15704563818) (lf 101715094462613) (lf 101715094462613)) (lf 12550856883) (lf 129206509478091) (lf 61030076801099)) (node (node (lf 6375596055) (lf 98966247473176) (lf 6375596055) (lf 6375596055)) (lf 136901614297269) (lf 123709085556937) (lf 811059))) (node (node (node (lf 7379454313395251101828) (lf 3211529) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 11732696719070564040734) (lf 122060489179290)) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486564) (lf 14295802051) (lf 141302345441441)) (node (node (lf 32437673631771) (lf 12080701492) (lf 32437673631771) (lf 32437673631771)) (lf 103915996995749) (lf 5436448837) (lf 1941613)) (node (node (lf 53328528777241) (lf 119858042454056) (lf 53328528777241) (lf 53328528777241)) (lf 136901614182553) (lf 50583239802900) (lf 136905775325369))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (lf 128104447385737) (lf 140200551833759) (lf 68725987057693)) (node (node (lf 117110136348821) (lf 3309933) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 44535120453701) (lf 15772442819)) (node (node (lf 981871590655615122) (lf 16644104312) (lf 981871590655615122) (lf 981871590655615122)) (lf 30239992635415) (lf 6376005711) (lf 1135037413930401964)) (node (node (lf 2886000675) (lf 102266795671606) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 14966907031) (lf 68726725247036))))) (node (node (node (node (node (lf 155655) (lf 140754468831420) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 128655075131446) (lf 11208532131) (lf 11208532131)) (lf 855787295844221098) (lf 135254830153878)) (node (node (lf 647175) (lf 3162395) (lf 647175) (lf 647175)) (lf 8560118005452542083208) (lf 12819308705) (lf 1826911)) (node (node (lf 1237015) (lf 57349) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 40136872591368) (lf 15906660549)) (node (node (lf 2214830107) (lf 10200743953) (lf 2214830107) (lf 2214830107)) (lf 279253966913847318) (lf 7449731143) (lf 7449960495))) (node (node (node (lf 873787397950718084) (lf 1153061708850118878) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 136352864600136) (lf 99517413499043) (lf 99517413499043)) (lf 12685107373) (lf 123709622493337)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (lf 129204361715875) (lf 1153025970560958624) (lf 140202833862863)) (node (node (lf 18143619768329) (lf 12482723845) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 8560226109437932765320) (lf 6577242150)) (node (node (lf 12684861589) (lf 15033171985) (lf 12684861589) (lf 12684861589)) (lf 66524279136309) (lf 53331750412361) (lf 139654017663150))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 138553498501216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564735) (lf 52232909905995)) (node (node (lf 10134659219) (lf 3309887) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 1613893) (lf 53332622934048)) (node (node (lf 119309428007063) (lf 17046683653) (lf 119309428007063) (lf 119309428007063)) (lf 6863008549520194945170) (lf 129206509461699) (lf 495455339819909162)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 136901614297257) (lf 6107603027) (lf 1859763))) (node (node (node (lf 630829) (lf 3260685) (lf 630829) (lf 630829)) (lf 252224121671548936) (lf 12819292335) (lf 68725987057755)) (node (node (lf 83418980732527781374738436) (lf 3162451) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 7822338331541218279556) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 13422362631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 7315628109) (lf 68726792478765)) (node (node (lf 123705863954585) (lf 139649252048936) (lf 123705863954585) (lf 123705863954585)) (lf 33539064487979) (lf 14497259716) (lf 1153058410315186392)))) (node (node (node (node (lf 548883) (lf 69826438225983) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 109963645616186) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 15101272277)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 17248542881) (lf 69825498701903)) (node (node (lf 10256632915856606773254) (lf 139269) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3288719405) (lf 119310502125765) (lf 15637979301)) (node (node (lf 2214830101) (lf 12080021521) (lf 2214830101) (lf 2214830101)) (lf 100617327796375) (lf 14027448519) (lf 8523735119))) (node (node (node (lf 303109) (lf 1148553160883421374) (lf 303109) (lf 303109)) (node (lf 11611218085) (lf 123159530176596) (lf 11611218085) (lf 11611218085)) (lf 103916399665309) (lf 136904298930377)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (lf 1053937981860438178) (lf 5033730115) (lf 14967070879)) (node (node (lf 31338296188937) (lf 14227767301) (lf 31338296188937) (lf 31338296188937)) (lf 3691405331) (lf 1663051) (lf 15638012073)) (node (node (lf 2214846487) (lf 16643981329) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 5436448841) (lf 7315529777))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 139653681234026) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 423388948615217178)) (node (node (lf 12013723795) (lf 3227973) (lf 12013723795) (lf 12013723795)) (lf 15906218155) (lf 11953832472922519257092) (lf 141302345490649)) (node (node (lf 6789122479188201341064) (lf 1105937) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 2213861519564692815892) (lf 1053955576194228418) (lf 131407546245291)) (node (node (lf 12819095703) (lf 138548666662936) (lf 12819095703) (lf 12819095703)) (lf 16711622837) (lf 6107586579) (lf 16712130743))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (lf 97318121824393) (lf 17114325151) (lf 51133398294557)) (node (node (lf 117108257235091) (lf 3277149) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 12027628456416746422278) (lf 811075)) (node (node (lf 120407060603027) (lf 14630469639) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 14027432133) (lf 16980484331)) (node (node (lf 15100813465) (lf 116560312827956) (lf 15100813465) (lf 15100813465)) (lf 279256166205636634) (lf 118761551593620) (lf 1153058409375531192)))) (node (node (node (node (lf 1335429) (lf 69826371108926) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 128655343566906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 15101272265)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 17248526513) (lf 12913153249393756454942)) (node (node (lf 10671562903) (lf 10200743941) (lf 10671562903) (lf 10671562903)) (lf 97318524526761) (lf 128107668906183) (lf 1062977070576468132)) (node (node (lf 6241361941) (lf 12482723857) (lf 6241361941) (lf 6241361941)) (lf 9076653869361651925158) (lf 14966972619) (lf 7449960495))) (node (node (node (lf 1351813) (lf 141304358969569) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 12685058221) (lf 9150593986187708924056)) (node (node (lf 1543675923) (lf 3195197) (lf 1543675923) (lf 1543675923)) (lf 3020251173) (lf 5570617411) (lf 17114587295)) (node (node (lf 252219172996677640) (lf 15033171973) (lf 252219172996677640) (lf 252219172996677640)) (lf 12550840499) (lf 12175328513094859710530) (lf 61030211084331)) (node (node (lf 4228112411) (lf 17046683665) (lf 4228112411) (lf 4228112411)) (lf 12416639157) (lf 114912858317001) (lf 7382630448))) (node (node (node (lf 110512261243017) (lf 3326211) (lf 110512261243017) (lf 110512261243017)) (lf 819750800901554310) (lf 11732412989545260630046) (lf 14899962058)) (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 13490495683) (lf 141302345490593)) (node (node (lf 7969822190145161576584) (lf 11274616839) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270245118056103956) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (lf 12416524441) (lf 51132995624981) (lf 2039929))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (lf 97318121808009) (lf 140200551866543) (lf 68725987057749)) (node (node (lf 99516339658901) (lf 3277151) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 13893165251) (lf 1925347)) (node (node (lf 120409073901723) (lf 15704342535) (lf 120409073901723) (lf 120409073901723)) (lf 34638441930775) (lf 1695823) (lf 139104127639725)) (node (node (lf 2885984291) (lf 136351522422836) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 16577667271) (lf 8389492796)))) (node (node (node (node (lf 1597575) (lf 141304358756543) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 116561655005256) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 14564270233)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (lf 102815948431523) (lf 855787295642878112) (lf 123710025195679)) (node (node (lf 12282224791) (lf 12080021509) (lf 12282224791) (lf 12282224791)) (lf 797232803100295312) (lf 128107668971721) (lf 7449894951)) (node (node (lf 10537361557) (lf 14227767313) (lf 10537361557) (lf 10537361557)) (lf 9076653868811560468630) (lf 16040845519) (lf 8523735087))) (node (node (node (lf 188423) (lf 17249050873) (lf 188423) (lf 188423)) (node (lf 3691323431) (lf 138553095848026) (lf 3691323431) (lf 3691323431)) (lf 16980091037) (lf 52233044189211)) (node (node (lf 1812127763) (lf 3162431) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 15235326147) (lf 53332690051105)) (node (node (lf 119307280507029) (lf 16643981317) (lf 119307280507029) (lf 119307280507029)) (lf 12282388643) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 6375858207) (lf 100065759117336) (lf 6375858207) (lf 6375858207)) (lf 12416639145) (lf 941365585509941392) (lf 679987))) (node (node (node (lf 237585) (lf 3227913) (lf 237585) (lf 237585)) (lf 26940786663433) (lf 12819325111) (lf 14698496154)) (node (node (lf 29139004497941) (lf 3260747) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 117111747322053) (lf 1153045214564909264)) (node (node (lf 50031738724379) (lf 12214255623) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995733) (lf 6241787981) (lf 8389501035)) (node (node (lf 10625473221738958618640) (lf 123156577386536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9150418326558640242840) (lf 46734747664404) (lf 141303956185305))) (node (node (node (lf 253969) (lf 3162391) (lf 253969) (lf 253969)) (lf 128105521225897) (lf 9371806279240076607646) (lf 68725718556749)) (node (node (lf 6641530511650192507012) (lf 3285391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 40136939708425) (lf 15772442787)) (node (node (lf 981886983952629915) (lf 16912449543) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307581975) (lf 7449747535) (lf 1957999)) (node (node (lf 3422871587) (lf 109963377180726) (lf 3422871587) (lf 3422871587)) (lf 105015911276715) (lf 16577716375) (lf 141304224653501))))))
set_option maxRecDepth 524288 in
private def p2462270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a42ac78f15b90dde001802d0056248c42a8377026d2d2e34786cb0aff15fc4084b49879e1faa5a3c68710212d1655e8933167f1a643034b338f9a1fac1ec8b3290ab2cfc001803100562cf41d083a9075a246c49f87cd0fd21fac398861910a92c6e017802b0f9a1fac1ec8b1a96870f643f64b3f8006041c016802b167e251c41c893f075a04da59fc031005a2cf41d6893f108620fc49b8943167e2d06094892e967f1f3459a8aa8967b00b4015813696771f345544b39966a181a59bc4df0bcd221e4818886966b1a1c40a4b33847e246a598c6b501412cbe482888896530cf45944b2d8a721312595c54b0cbd2ca62158408964f1e244084b2588760edc2514b2384c6246a590c43108112c7e19e8398963b0d9c38d4b1b84ce246a58cc6ed0e492c5e35585490cc12c5626c85e696231dec03e4af18fa22be2567c4e909e62ba21bdc3d90fd104a633b85e280072bc422380030252041c017802d15ee246c1bd89230faa0efc57e8399123e0c841aa437b8252000c57b891b020e06d41bd802f005a2b3c223815b07962c4458b8947089a2c5258bc44702b62c4c4998ae707ca2c56534892696271ab432d4ae78796075c45484a308762b9a588c44703ae056c488890900c6243c0008907126e0784447884910da221c0b2844d0892251c04686a3107615dc0ea84a706360282587c7cd0c322c3642187e69617184c3f64b0987861f344848029066a2ad457e830504a20084103836906da10e42428101160f184c3f54abd806200b455e4b05879e1fa2581c61d0fcd2bce2328a6895e3000c09481b5020e018c000890715e2248c087888111062134428888910e22bcc0b24b018d16205257fc6870c0d2bf619a83b707312be630786a30c0d2bce57c87d515fa0c84192891f07720e642358af3128d2bf63ea83bf15e6251c2358399066a2bee565891e95e32bc457cc91b15ef00bc015826695eb1abc3064af3921e241c40a88130b122b72578c38106420c8c195891f15df249c576c3cb084a2bae118836895d3141c4954adf90de2b763cf808c95b71ab44154acf86aa247a2c5c43d00f9000e2c5891b046e04a40da810700c6000448380031246043c3ea8881109a22240b28acf15b30cd41dc839a8007162c09481b5020e0df41bf800280cb00c4015806491af20fc3f54855869e24da001c123000520663ce88128007000c3e883e9128d15ee1e5823105050fa63c488128007246c031890f005e00b400089070006249c0b28889109a21bc1f48245011a0d542bd891f12560f2c212881887d3243c4838adf048a0232001c91b046e2444484802f005a00a400183e907da0d54208891f079608c440c805b050d2066484802904620da43e3833b06721c6426b802687d3246c031890f006200ac4838adf048a02344368849111e0784397834f925601962d9850a8007246c11b891112120194031890f00520014001890705d20fa41a7891f07962b7440c808d10da21bc4388849109a214444788a511ae078414b86ed04622154143805b09f61e04277872290ab1cbc49585b30f021eda40cc2e900ca018c48780030002215456d8849111e078456c881895c71ab43064ad98d1220544a388a9906a2b9a42ac34f123e0ba40328063121e000c0008adb1092223c0f08ad9103324cc0b3888d10aa22a414b86ed0f2a1c8c27485850c1a2064356894695b32b6449d8ae315cf250c572c6670ff12b8e21d8ac695c313b43914adf8af61cbc4954adb80ca018c0018001110e228c56d4add85d20194031890f000600044838315115a212443688871146023456dc167052e2b663ca86ed0e4613a4276892b15762aac4974ad7921200a41a0833f004d227e480889e95ab20fc569c3c30fd12b4641a88008b1706d408380630002241c11f810f10fe22044418849109a214444488710b16059a567c91f159b0c94565c02f005a0d52322c3c30fd5162e49187d5121e241c11e808d111e15ec4958063121e0784344878b0b561b1432286630b1624bc2748aba9593138c2964ac78ede200a562c8711587240446b4ac18dda1f0255fc4e90e452af62e385de957718443044ab99076185c35186e6869f00bc016834e8af700c4015857a956f10ec2544ab5866a1f3c1de839a8af7141c2bd850a95670c9420b835095631da43b58068955f13942f2836f08722ab621b807c9557171c3e04aa98c26181a553c8db1206232a552c7190e2a15cc2734aa38b3a0c240504aa182e205e40bb8aa1004e0a7c152807d0a760282550c17102ee14fc2a2807d0536028254fc56d10012a761fd865a953711e423b80a095331bec3e44a979392038c4f94a9581aa1772549c3511523086438d4a8f8fa211e435b882e951b03541aa4a8b82f2196a544c23f07012a1e38d87130e5a08d2542c4350ee92a0e1a18345004d2a063aa875b05b615b403e4a7f8f461e840504a7d90de29ee0348a79909a218a53bc7810e4929d6423801294e71bf42a5875894e31bf437f802694df004c0348847120621823bbc86d1206238a3bac7770eea01f2536c54914d71ac432b4a69866e10942044a67889a204a278c4f10a8a1312532c243048a298e009808d109624144374a6190de023252fc4bf097a1d4a52ec52b0a5215bc2e04a5b8232182252cc17b002a01f252bc0350192067c0bd808f00f9) (q (ReplayFast.packedGroup 6 0x1f443014c1d8dee1ea260dc7d1104d2fa63898be90e352ade05880af079e2ada438c87101193066046887311fe22540ef4c17866a1f2260ac44d1029304e223838298231f4c41a8b66981f1f444154c0d820e0e0a605c54b14e610143304c098fa2181a603c75d0e29301641c80b1015e11ac1e184a69807105c3fc4c018eba1fd2583c7cd160d2ffe07d815897fb117c4cc4bfb815e02b408c83c902ad2e1605880af106a2e125fcc78117ef1bb43914bf58f5a1b125f9c32306a12fc619e840697df1d744014bed87021c94223877f10512fae07a836e97d308c43994be782322d125f2c3290b9e1f025f1c75317c31dfc4084bdf96ae26e25eec7ab0ea52b162778ac501192f6e30e87ec97b308645ebc0e306a92f5611f872497a716cc3624bd1815e02b45e7c1190782055a5e6c06b122a046408e81009797111c40a4bc9878626525e3c41110112f163c087b0978701a429a88db10c12f063e887c8977f1e4c4084ae38fa22b8a5dec32b15112eee2d987b0977316cc3dc4bb7888e1134252842b13312ed63c9872497671a1c32b4bb184ba04ca5d7c9a9175b19dc3fa4bab8eba20225d4c5c90b9629ba5d3c3390676009a5d2c06b122a0da41b8833b02012e8e4a68911014603640708a6e974308fc1c24b9f920a212a53eca7d01192e76191838297371d2c3a2855b0a692e661e9828a972f037c1a94b9588d620a25c9c6870cb52e46430806897131a1c3458b88971f02c405783a1074e127c22f8994971b10443fc4b8b88ca12925c4c657134929d64098447080d21264248a74970f038c2ee4b8588d6129a5c1c0e306a52e063af87f491b7240c46d4b7f819e04822c5c43f0b152df61df839696f32de45bdc77910012de6588880096ef07b43714b75953e15325b9c827105611bc5514b7190021de43bd807d16df10fc4024b6d875e013c09b4b6b8c2628da289c6070a2618325b4c4f709892d9e235882a96cb0f5c0f7815696c310ec1b54b458c2a1822591c4d70e3115fe1d3857e96370c1c1444af984960e6a57bc6a109ea182a577c23707352bb60468457118b21cc47f88c495cf08dc3944aa98b461b9245bc905116d23ce37b87c890ab05e40694003820e2aa449f800310aa248c1d987d5005e00b45668355124e0c84428845f077e0e7c48d823715ed2156554893f076615fe017802d16bd141627b84db1659000e0018923020e247c3ea8afd08d6251c1a7c44707d1018e2be857e80072aa449f891f10aa0eb4016802b00061f444a3813703ae2aa449f83ad15de0fa2001c107155224fc48f88550006018c4a38b1b075a00b4015813703ae0d3c49b86a3006200ac2828af8869f00ac01683ad026e075c094892f15da0d3c48d84470796128c2088ae716c1018e48f8855005600b4554893f075a041c085813703ae018c4878aef102620542c48b45126e0784447884911e61a5c55e892f0c1e2ce2577c02f0056111c1bf844d124e109425284a3061a0f2c59148a9920623ca282c6171256183437284e90b46141242ac107006200b442a8943106a21044a389370f120fa41bf87250e52204403287bb09d21a1c49585df0c0a18444974855955224fc1d6891f020e2444484802d005604dc0eb8855128e1f4441d8937025224bc032892b0c222aec27a8607103e1ab435b893301422bb4454891b08220f2c567c31b093d0d3e018802b159e18441a74129806200b40944acf875a2424018802b00522bb448d83cb04622bbc57f892707de10441b4833b06721824567802695ff0cdc212836895df0eb4576891b06420cac5774aed847e2bda42acaa9127e0eb448f88550f8a0fa41bf844d15ee249c576891a95bb0f2c5754855805600b4554893f075a04dc085810700c6243c018890716ca24dc0f0888f109221b442a88131022114c0468aff0b0a15f430b8adc90ab243c483885496cb203455487f10d7621125a2c031005a00ac34386c10d7e178c49786070c1a18442748adc90b3023442c887695f31f4457c8b45125d2d0620b83ee966716cc3654ae98f8e1d52554c10715522ba41d087cd0fd22ccc48f83af0e5a246a599cb090c2624bc30c8937006200b42f1867716372d644a14b0987421f343f54ae995d218643098937125e00c40168b4095d30e843e68031005618243f684e915d2048c398891b07520ebc4918b09123d2aa65548b3316352d8e3df85de9667186449b8613125e00c401685e3005e00b433b8943100a104421d8359123d2c6e554837712462ccc58d4b6195b624ca5a0c83f0252250a554c107006200b4421883f126e250c5a08839128e1f345544b5f86460d525aec3bd0fd92d6e25d84f896b310ec4024aa995522d5e3438b2696ab1e744084b538d1e205a5a8c43b06d12c7e3ae87f695b3138c38948898fa611ac57e485188be2c7a426c33d08ea10221bbc7cf0c89000e00181b5020e0004483837706e61f54087888310a221c442688890faa2444484890f120e2cf41da83b31236247c56c824d15fa11ac2348947014215dc0468b4f8f3e204a56ec50512552226223888907420ecc1cc8335123d22260018b3c909b24fc03181b50002241c1bb8373021e2204426888902ce000c018802d167a0e8456e8b4f0c32184c49b892f0cc6178a5a7c7d50fd52d3618280a095bb210c41f8839126e250c4a3868b0cce) (ReplayFast.packedGroup 6 0x1074670c31514f301a453c88ae95d32ba420348cf9202233a3bbc55f0eed337e17282e307013376154840699b703541a948cd920a233266cca35100f10ac4034c07980e1eca66bc0c9033e041266ac057029d33462158844842308441078406999b1f1c37b86fb055e101a663c6670fe9328e3bf882e96370bfc2074a5d92da26841c281070c1a29745a38a3694bb206c598471794e2280412c896d133e24bc4b589a1126229743978cb517b627bc5198323074e1c5c58d8a37197a1284251830d063a1e243d987b70eba168c65189c5197e200c51a4cbf874e1e246618323102611542298cbe9987090c378872499471cbc30f805703d6328c2964cbd934224c4208842b0852109c1a88a3500fa086427087f719631d7438e4b1b8fa220a44158cc70d6a015c54d831b16351c5e3978bdb14e2280427d8cb1061a125c38b8a370f121ecc3db875d0ac220243bbca37133e25ac42286bb1022204c03185b5037e114c3bb4717893a0c6c397896d134224c43e88835198628d43ae875f14621bdc598881b14fe183430381d502e613cc2878027044a1c5a598c7d1166132c63978cb513de29c4500832317b628cc1d38ccd196228dc5ed896d134224c4668842b108232f424f87c70f8a2a0c65284d709e6131420587130c1a1d443438bbf1461334651b8789134224c4422861710221a1c66884290932109c03e8cd38b7a1b82668c49f03d232ee498896d0c2e32ec4d084070c0a13a427a872301421bb41548a30996327143978bdb146629c45008cb513de0e9c19183e112da267c4b589a11262203441a883b146a33442088429084e32c41a8807d046e086427083850702042c46287250dd61fdc3ae8716918b1e2c3c6808d118a116a668ccbd093e1f1c5418ca509ae13cc2058713098a0b3c3a88ccf8ada1df2666c61f00ae05540ab80d5093a0d5410c828a99970c345f787b2999332942044cc78fa220a4415859f0d6e1a8c54d831b0942129c21481f0998b1a2c5df47778eee0232661c7d1061a0c6c3d9877f16632a3c598882e99830aac2034cbb8f8a32ea65ec409194a127a65dca83196713cc3044c97866e101a52eca71140209644b6899f125e25ac4d08931020e1cbc65a89ef0646297451b8bdb146632ec1d38383070a115422982370486325c4e28cb3146a32f41868cbf8f121ecc3db876b00c6023443789051133218c44c8ab10442037c1aa4cbd89420a0c208821906a1325e39781170c3e015c0898289050e0c6c11280a1004e13d464b4cbb8e5e297451b8a71140232d44f78323020e32ec4e283a5070a08dc658896d12621e246578c33093e048418681c90f6610243ae87c719712f6e3e68bda997732d44f7872f0c3e015c65b8a33074e0c8c1c2823705120a1c24e8219151a056265bc7cd0fd92976397896d13421f4452e882910561adc35186b515360c6c18384a1094e0a24214814103e129765388a01196a27bc191872f020e25b44988839107620d45198a35074e0e1411b8a5d195e32dc6588c33093e0484186831b013a2a3c0e487b30f5210243ae86f719732a0c26b87129963104424b8cb0996f1f444b689a10efe1e04547882f146204845bf86b5019a103c15480a094bb1f444b689a1022e187c02b8a5d051220bc186877f14fe1ecc3af8a30996b08c457f4a5d8d6a17f452e4cb38856128c61981c3024132c61a88219050532be0e18499186930ce1a28c32995b1a1c3014cab89e6180a654c6ad105d329e392830d046e0a0264dc7cd193532960e0819d03e1328e270807c94e31f545384ca18e5a1fa264fc4110fed326e3988bda94e30efc19e8397046e214408f896d134209340508c9b146e29c439286ed11e628c264ec547098929c64b683bf067a214408e89310f2629c264dc96d13421ad4417877f14fe1c9464cc6ed1461325e26b8528992b13843894a81881e101c0d08a8099270e841d389ef1923109424f4c8f862a023463388ac91a7240c4694a7194e228c2646c32b089a0fba645c805073b196c32b82db03422a7c03e4395873a1f141ca4c518cfa31443fc4c89892612141cb4c878b6632163c0875f0f61320e1b68369034e0402640c469022a0e62552caa518ff00e438c4c7d844a1c5263dc5c7170d2d360248b4c98f3171c2ed4c77806a00e42f54c758dda2aaa639c325064627f2638c6130bd131b621588049537028454d8c6c98df11f4636c6b7105531ae4be80a098d3073c3064c67920621b2632c4bd0a9d318e01a80390bd93186232882e98bf0c941a84c5d88ea0e7a62cc83118b1316e11b8726824f049c3664c598f96209a5d3c91512a22e9a564c62915912fde3c98bf698af20e44154c5590721faa629c447181931460c886c6989f1bb43c98bd4989b1bac3914c37906a20aa0a3c447132a02c4057844d133210ac24f8147186d312e11882809893023c0358c4781a205ea622c0e30bc5310e19e87c89883013c4c64c3f922a25445d387c8987b0f5c24f4c3b893e30e62238812986f023c4a88c3582422dfc619c0cd08112f263c089ac94e329c43e44bb7816202bc2238bb71792129a5dbc0b1015e2eda618c7890e4530be0278266985b1dfc4094c2b866e23ca614c83b13712b263958ac8984f131c2ed4ac9816602b45644c258f12308260ec09101263072611c33b0f9130863458810983f))) (q (ReplayFast.packedGroup 6 0x734204460b81ae04c213ac275143e1c5c1eb89c5079627bc5388a01074229fc3058259133e24bc4b589a1126233944258a3508563324517886d146230d40f68ccb094921b64cf896b177e204c0df8bef06461ecc3d88cdf0b5202344368903115a0c5466cc2bf057a0d4261ac77510052ac6151840690970c8c42547178e2e28cc53f860b14e2280413a8a1f133e24bc4b58cb513de339461a830d0f6e1ecc2d4875d19b20e9c191881308a61154046886f120a218c6038ab0986b33945388a010e2e28cc65a89ef074e0c8c3058259133e24bc2508411085630d451a4c6798ce0232672c78914fd32fe3c487b695430b3c1574a7f946e182c65f8275143e28dc53f83d7079627bc5388a010742182c550825919930c8c4e2899f125e16cc3d887b70eba0b0466f8315115e24144318cd911322ac253fc60b14fe32fe5178cbd8fa21a8c4154a7f84ea287c3058cbd085628d435d8a7e997b1284251830d03ae16cc3db86cb0efe1a1c4164cbb893e075c3664caf858a0d42268c5090a1612b42684cad8cfa2fd620f87f896631fdc3fa841f083a19ec034486985e60bc41c0486188aa1b5e34888148c17182c38b8275143e1b5c1eb89c514e228041e589ef0646124c1d08259133e24bc4b58869108228d43c4884b9026114c22a884b0ed62264558886110c6240c482886d115e023418a85a90f6d226606f841f06a521a64068a2f10d22112305ca3704ea287c41d8a2f0b661b5c1eb87170c6e20d451a89c514e228041e589ef06460e8412c899f125e1f445fa8b310f6e1ec4160860b1986091444c4c07883e1fe453cc19706a51b5e13a8a1f180e28dc36b8a350856210451788698b661e245d587b08daf1b5c3e287c30e2e301c3f88845146e28cc5388a0104ea287c12c896d133e24bc4d08789196a27bc19183a71986204c40884530d0e212c3ae875f146221a42088cad14f121a63b587f906a20d4c1108197113a21a45584a79893e101c36e81ef03d20aa465780a10c0a16742ca875290971fdc3d8884b083e10742d78a78997301a4434c8f910d11b5e38b8c07146e1fc442287890dae32b6186849d0e2e28cc5388a0104b2267c497896b196a27bc65f89c50c361edc4088c938b461a1c37046d78e2e301c51b87f1108a1e245198a71140209644b6899f125e1b5c2088425093227bc6498323186b1fdc3fc835106a61dac0cb8ab110ca2404661889b04411b5e24f86d70dba07bc6578606980f20d441d8a7f14692fb63ae871a97cb1d7c3fb4a7f94e2280438b8a3304ea287c51785b304b225b44cf892f13421f44598882f0efe1ec43db875f0ed61da41868a3114fe32d44f78cc306460e9c5f2841106a20d4c110889d11f221a4034867d031e1b325f2c49f03ca070c31b860696631a1c3568bd31537199c516484b8f661fdc20e83148e2f1c5c1ec87cd19411dde31087ea8e2f1c5c1ec827514e220fc4218a35145e1ddc4254a83820e0e12425ca1f0b661f344b689a11262212c31087df00b61edc3d88c87061a1d74518828905161bdc10388f3045e2a1c12b8a83060e297a425c72d196d1dde1ec8cb48e2f1c5c3e6877f1052339238bc83919c909d659887c517ca09645388a0109f61c5c1d083d7079627bc3bb884b146e0c8c4d08cbd0e5e09d42528bed153509d63e1830d04ea301a5f6c96d03d220443438c3519752ece0f684a496632f9412c8a71140213ec38b83a107b228cc1eb89c5079627bc3bb884b146e0c8c4b6899f125e25ac4988cc3197a2cc430b8bed195a1c8c37786ed0e5e204c518837f19722ecc51a81d7197e0c342524b31909628dc1918cc9166132f63978cbc999327144258a37198625b44cf892f12d626844988b71146a32fc409830d06fe129454d81d7150612ac5d94cad89d232b44084bed968e182a5f2c25914e2280427d871707420f2c4f78777109633925d9c1350262015406b885d173f2e7c0094a9b99921292425c323154225b44cf892f12d626843e8882910561a8c35b86b50d5a28bc53f8a9b145a28c416f86ed17da090c5608be50e461734009884f1096240448288b111aa13bc2d587b10f6e0b0418a4aa18efe21de3e888288eef1c5c1d083d914e228041e589ef09260f5c4e284fb04b2339c43b87c50fa210242038a370eee25b44d08931108228bc6108a2d154229765d9881090ef1c5c1ec83d7138a29c450083cb13de126c1d0872f19ce096452e887699d71c8c671c4b70f8121de51b832309f625b44cf896b12621ddc4208a2f1662091465c8a31177e2b0437686910d1e1c8c04684b710ee13bc46488d899731bdc3b78cb911e52cc61c28729020e13a440886870c191dde51b8a3319860c8c4cf892f12d628d465f881305ca1ddc3b5889991320c5448288ae8eef28d43d887770fe9182e1c28729020e13a43054a5d906a20ec51a8a2f064625b44cf892f12d626846618a5d046e09145988ce30ed61d7c5188a7f03562264482886f115e023418a85ab0f6d22663b5889899c7267c4978ce2966325b44d08b31105e0c2c35682a9145a28c4674c66717012976661880d07c224bc4b583850e4a0e0439481bb02121bbc2748013109e240452e88c305be116a673cce719ca2fd63bf8835107620bc51a8a2f0d0e1ab4516866717ea1fd2673c7d119cb1e2451b4ce38f661ec43fb85b1083e) (q (ReplayFast.packedGroup 6 0x280c438884f0faa030405e860306aa185412e8133138d36866ca8947130626dc4f38a55148227ec6ba86890d1a366c5274d9f8de617343e04d9d83be1b326cdc3250dda1f042e785cd1b321c943cb8871109e0a4c10d82049b3308f411d8a629b2b35e45938a531492279c52a8a4113f635d41928a4f0dda1f042e785cd1b2a365e6c88a2a9b2b27ec4db83b10dda2f4c2d987810cca1edc39283131af5364e30a85e69b23138c6c7c6110bcd36363328d8b8b5a1b126c4c2190e29361e38c871305b208d26c2c5e7101613942c54d8382320e626c0c413043e0d426bcc6130f9a1fac6bc8a3f148e29543458d7f982a0f0c5054d7d8b9e17340b08a629af701041928acb0476096c4278c5f082a21926bcc6130f9a1f9c2f3870b100135de2d98a249aeb1dbc4004d738cc617726b8c32b158135be5608a429adb113454447ef87b61fba569c7cf15a535ae22683829ad32b044f04d6789c628aa6b2c4dd0989358e3c98a3a9ac30c443db4d5f88a235762278a7c9ab71f1c1cc43c98f9e18b41e487ea9ab3058c5374d578c5a352a6aac5b30a11354e05580a70d9535464d2801f003600744744d4f899e004c4684d4d864a1f026a5c3db0fd535263e5882a9a8f2004402843f0ee9351637888489a87220c4384d41867e094269fc1df10ae225246ec1df0a6e237444a4d3d92a6261c4e489c7030f171c33186c50d8e018c433889503be061c3264d3b8822317a5a5c6c7169619d453e4d399a720eac1d889e89a73274c1d389d49a6f0cac1c04d3589761822699ca450cce28f2698c6b50d6e007a697c5910b3614aa696cd1309861822695c2ab150134a649f8a4512f626bc4e686c70d8a07740ed8d278b6216ac53e4d2581fa10e41b54d239a4627541da89be9a470eb41d589ba9a4307340be426b876a013c1354d1f9492199c5204d1d838e07c268dca09143230545294d19813e165c68bc75b12ca0ab268ac59b0b2e1312689c04b008e1822688cc871385343e60a89be976b1bb45da4d0d9486199c51d4d0b813a166c09086089a133054683cbbf140d34165278d038f021d0a680c1cd02f531fe01b8c7e99ff167c35c8cfd81361eaa67dc037006a0db267cc6ff19ef0ce43e44cf58dfa1f22679c78114850176056805c99e305ec32f4cef802a005c1a34b79804a08542a6875a92bb25745bc87f499db00e426e898099cf04741cc4b798fee105c4f9866713e12ca618f82d505921d524c2c8e90cce25424c0c347008e01241ca497d80f205ea4bcc037006a0dc24baca09129e083c1cb49718f9217a42f383210196035426e835312020cfc4f44961841225824aec95d0fe925b62a584c492d31cac3f649658ea60b3c3ad4961859608d24aeca150cce284a4acc84116f1009e498802692ab24944ac4945928a25524a8c93912a1253e4a0894e921325244844905927a2412481c92d12052406490890091ff246447f48f9923a23e2475c92911d523a649a88e8921b117c59440a1922a0282473c91511cd237e48988de808b00cc022403b921600ea464c02911910176019805c80b300cc02c405b8066016a029c0a500a50146052805080ab029402a4053807a014a028c03d00a1015601e805481432434050401f803e028200ec01d0141006e00d80a0804f25b4013495992c2009a4aac981004d25464ba8026929f25f40134909930a009a482c979004d240e4b480269203257401348ff92aa009a47cc959004d23ae4b2802691d325c401348e792a2009a46fc94f004d025e04b8026812b0254013404b8096009a024c049004d01160228026807700ec01348c99212009a04cc099004d011e023802680d3232403440139192004a046c8f90119219e47f886690af23fc42b485391fe214a46ec8ff11bd213e480884e9137240444d48839202220a43dc90110f5217e480885e90e7241443948bf920a2372452c905114921e6482887890d7240c43548a3920622fa43fc903114521d6481887e8ba323ac2e8487391d21742435c8e70ba1023643a808c90cf21cc046406990d601a2432c86500d1215e43380688027215c009485390a6004a427c84f00252abe01c8aae918b1e244624a65808229925b9c04b16e5211e017884690971bdc425437b8e5a0dea640c3c119012c8619b8b2096ef21045bb410d807e04320efc0a703bd078605381e081cf00b407340e9805a03a218ac0a9062908860178220821f00fc08742478082091a277c04309dd133e01884ce8b6b02ac2da40538056014a028c02b00a10156015805497b71cac5ed4ce5879e2bfa65ac3cb19692ade41f8ab697f718845fd4b5b80962d6a5bfc04716fd170e05985c289f3012c27c405d808a01722e2c0b30b89170605985c08b7f02cc2df40ff806a03fa081c0350205040601a8100820b00d4082431f81620c7a02cc04500b1016e022805a83e302bc0f84aa380962a8a090c04702410956024825489cf00e427342538092094a12bc04904ad09460248250846b00dc11a4ca5815e329266bc03519ad31962b58c6499971cb43f648478dde1bc40098221108e240c44b4cc980ae055a61ac5490cad2fbe089863684eb09d4232834f146d2cc602b815894ff1d4432f4a71833a128a437c7cb1051218e6568799011a21bc482886316621d9c3b2806890db135c262484b8ee21d4c2b587128e2f) (ReplayFast.packedGroup 6 0x383c10f802f1c2b375456f4e139226028c5b84e0f9c0a383c2e485db1c2312cc3e04e0f90a6213c446887102ce382a706c98d123a2dc2705c2ed07e93826645881110261a44347844f1c0f319c4388a6117223754265884f1c0b172c06e85dc8997172426585da9c070c941a980dd12f626bc6a1c38310d2350c0864e018faa36826ffc5db0dd6131c38d4df7911e22446338dd51beb018c3624d5d9aba37dc1d783a31bea37f64ca8bfb131137d66f78df506ed37de3c48df69bf71dbc3c1893c9bf30f6c1e189be9bef0c944098a67176e37bc3e783c30fd620142088b831beb2dc431089189be71f345814df18c420dda6f7c92516e137ae3d987b10622349a6d7c6ff05421d526aec98d123a35e4408891d131a1e0c6d74c8b864a1054072835287d7061c1f58c8b1aba29526f2c01f003601226aecb2710e71a3c34886870f1221ca675c04f04d121ce4f28a51146a0ec46e78639128626cc4bf83251026299c2278a0b14c21f546d189cf10e60d441a9821b01ae037c6f28b9f0de633aa439ca6714161f5451a8da3139e26cc4bf8813089e29844f28a511b9e0ec44a183250c7210541f18a7b1bd60d5406b8d5d149a1bdc3e4833f068225142558b9f10e61bc43e04d5d9bd21bcc6ae4deb94ce282c3ea82191bd6293437b87c9067e0d044a28ded89ba152c6b2871909e61cca6f5c6ed1bd31d142ad874a9bcf2d545304de5965e229414b83f30172059a6f1c6f70ee61c6a6f0c04f0a15322e6458dc7929226e45b84c8b9916371a6efc1df0d9136b63438bbe9917201440082db18c60f846d686871916196c32b806f0126295c2f6876f18c936b64008c6316e21dbc5df89ac87d7061c1f58a3513ca29546d686870f9a184c59d81070fd6377c19283c31ad6282a6d6cdad1469377e1d183af14160f244e74ddd8d8e1b2c2af8ddb80d223c434243eb87d626e43cc8a3687d70fac6e34dcb8f9a0e841d787eb0c4227126e3c9a11262371c6bcc687073b20141ce880087d70c941f588048f33201440082db18c6322c3b7877900fa06840d3865f0bda1cf62cb8c6487d710443e6861318e21fac06a83a106a5061e6bc818713f627e44f789f313e2198c2e3868b0c9a192c40a881107d61f046ba873d13e9061e6bc8187148e372c3cc8a449b4f1dfc5a3479993be28e41d889a7126e25cc52483250f321a4c34a8ddb06a610445638da69bb728e451785c7134e24dc4b9832501ba1f046b78d751485370637786f114c535be34a86931b3e357637a8b9f1bb629823ccca2f1472277c1d885c7064a35bc5178a3913be1e646e789a7126e25cc52480e50b8e176c326864b102a20440b085570b0635723ccc9df1b9e269c49b8973149219ac3378a7b0f321a4c34a8dc114c2290c6edc44f0f36204a3ccc9a712e6292440a88111b8211442278a430f3229826e5cd79030e28bc51c89df148e29246df8b271ba6272407185c71b9617726ecc78314cd372e1928353082a1a54349866b0c7e269c49b8973064a0d541a9821f082229ec5638a611486113c14883f49b8326a449c8d469b7f1f341d083af0fd618844e44d6f86a610445638d6e9ac7131c2ef4187864a35e40c38947130626dc4f38a55146e29042e386631ac6294c1d887c1170e17742ed8dcf0dd6039406e84b31b7e1a243468dc118be10445638a4f0dea214c42488951bb22e426e0c4c7136e260c4a3821904361c6c424884f0eba1dbc5c88871149e15743c387b09b7f12cc32586c50aae15e45c888db10921bd429b4d63946e198c2e38d0f8f9a2e1c6e089d0830f35e46df8d0f030e1a2c348868f145a24cc4b789a3147e372c530887118ce223c6b18dcf1baa2e1c2ed85dd01ca29ec6ecc55d1b39375633c867514f5373e1d88d81864a36026b1ca2d134625bc49983b1064a17242e5884f04360d5462f80e501c6175c20981df14f623762d886cc830f373c4088187147e35d46b14187902a113c2288d5310220c942e386631b92061c3e0864b0bb61774363800b010e1cf42ab80e511b9373e6e38a349a1f343c51a8a3f14a21a2c3e68c151b92282c4e783c30eed343e687868b0d221a3c516893312de268c51e8dcb14c2319c6e989c71b9e37545c34dd78f12299a6eac0e3075e19e433a8b910826087c1ac4dcf8d1617242e58dce9ba71f346e04dcf92de24cc5cf821b1b9d372e22788130f36372a6e8c21b043e2ea26e7c3251b9b0ebc5eb4d0f9a1e2efc6e5cd751475343e40a844f08a2343c519897b135e37240c34d3d8c12181c27b86b901360942687c815089e11443e68dc71b92343c3108d3c9b93198c63d4dc79022268449887931a8e28c26e2c5c90b9621226e1c6751b1537063108d4a9a1f1fac1bb83db1a1d36fe19289e513b627742e38d751ad136f608c81529b770c945604db98f26204a6dbc5cf109d36d62268bbc9b67160c53e4db18c260dda6d7cd4713c1296e3ea8a5a9b5b184c6bfc7cd1afe1faa6d5c5b30f061ec26d4c6131b2b1f343f34d799b2a35e45248973148e24dc4d389df147227cc6ba86930d2a369e6cd8a429b4718546d0c1190c0d35e66ca86871af2368434586910d1e27744f88a3f147a35d451d8da30c221e4c376872314ce13a45018da58faa180a6d1cd7514760ec45108325134625bc49987930dda2ed43918a670f8208f411d84e909d6)))) (q (q (ReplayFast.packedGroup 6 0x260c4a38c5f1b020d4c10d88651972035443d88ab0bda131c2718a2b1b62039c723804f0a0e12e46714db1817202f41f987c105d61cea015cdbf0c72061c01589df145e36c474083a307620ebc73d8a049d03269c49b8e7f864a105c60187f70ace360466d818d07dd36c6517844d140a36c41d883af1cf729141e489c89b6311345028a2f11e236c45224e1d864a105c60187f70ace360444c8cdb8d06215c47748f1882e269c49b832518061fdc53c85670d0623c46e78068805736fc0c3802b19b6276c70e8e7b102939f600e88f89cf70e8473b8b0713c539de69c83b31cc626ea70ec8150d1e1a4465689571236262c6e5c41718061fdc33d832518be0fb440982c51c39336e6e58cdb07420e8c1d883af1cee2052635c9b11282368c71e86af0d56119c6354e79803a253a73bcb071ceb282473189cc99b7372c59e8325082e336c6384e57820e04d259ecb3d0c72395c736893f0aff15fc4914b3d8c72395c40a8c030d0e1afc7368b3d1b46245a6e5ce6f1b9639ce4b5899f125e32b440a8e718d1e1a44601867b1b0229ec5308813064a105c17683ec9cdf267c497863914660ec4736c325082e300c65683ef102a19ec3488e4e805736fc0c3844d0056276c4ea8e6d1b62278a6c5c67b1b1539b631c860b07420ecc226844713b639ae4ea89bb123a38f630a8e648c17255c48d898b089e114420b8e3d180632b43fb8c5f0cf60b143058de69cb31e3c5304e3d92ae246c4c58417180632b43fb8c5f0cf60b1472f402b9b7e061c0158e591cd611341d78e3c9cd7372c0154e5f94f6397c5304e678dee1c6a72cc1871b7e00ac1d8844d1412111c1d783b11cb2399a734c21f06ad399e1d88a33075e27344a083a11ccb1f5408c8399168a0e5419f83410bce12ec0244e638d0e368a015c737089a00ac4cf8db1132538f63098e3c9cbf1a3c6fa80630cf634fc3654e17912a077a39dc73b052d00ae31c8e5e800700b401580030265182e227844d08a20c9434786bf10ce298459e888d110a29ec15d83f302ce385c3054e61940236844e24e5f882e0c9456583531caa0354638896a9b471f546d14e5d8232055239bce570e6d396e2f48a329cb328cc30a89cc9caf0c9420b899f014a02ac1a980d50bda131c2718ad78a16266a39bc32515962b5c601867b082e1fdc656844f08a218e41928e57007e002401e8d811c9e04d465c83f30d7e22ac4088737052d395e31c8e549bcf29ec6f34e55980619ec656844f08a20c9420b8c5f1b02393c10d8a7b19720fcc53088ab0d1e0a5c431881095af300c33d8cad15ae254c48b8ced889e11446764e5389c6179a723cc5f1b02391610d8a6e99db360453d8a610d1e391256bc44d088e0f8456b8e4712d6257c1e086150faa04641cc833f068233b42f34ad7925e248c30a83c10faa04641cc8ad71ca313742f34e4f864a36041a988570172392e44681669c8f113419284171c9611442278cad180619ec7238e451c9b360453d4e4b94021854724ccdb0bd1174600680110ba139164488e4514c1391e3ea844f08a21a1c3478da314c228cc6e78a7a9c8b018c0ef86ca9b7f061c6df8e439c5e29226dfc1871b7e38bc6e34e41997222ac14b4e3f98ce300c33f86811b022e426e3c325082e1fdc1f688130eba1cdc146877f1b8e1d54521473f8e7e0a5a71cc0e506ad36863e786211b4136fe0c38e391c5e277c6df8325082e374c5c189c89c7b374c71dc377137d38e671c8e2f13bd38e622784510c7238bc4b98937134e291471bc3b1064a105c60187f71b9e317c64583530ace086c06e85d71722219442787c1110e21fc37981671c6b0a5c1f94e338faa04641ca860d1c6308dc27487289c5f19dc6014e2596de37d63478df496df319c7128a60830f061c5b74e2d9a4e1b12715cbbd13d138a63c189f496df2dbc4fc4e2798ce29846ea8e271c321772713c0e101b238965c884cb173d2dbe4c8892116e1061e0c38b6f148d371e37b826296df26a449c8b7087d706f41c142638f06290a0c3c18707d62dbc4f28a5504c6371c4e74e239baa386e5c38e198b92172c5cf4e17817e043a704c6f70e29371e07183af128626cc4bf83250c72322c6c08355043638625a5c20f0559098e4f2826307622d2a131c63904c627925a5cdd314a1098e0918943136625fc6fb8c5f128626cc6c0897f024637dc70f844f08a2322c5a5868f14c237546338b9110b6381c2268a0b0782111c19284111b8e1f042508201061a098c2ed84cd00a537de6c08c8b0436383c7048451089e203c5a54dc78f7636046458123128626cc4bf83251c3e111c228844d089e0f8c5a58a0b0d1e0f0408c8e07072a08dc1024b6f87d6061c5b78dc698b704643ea861f0c1213a42798d5d0f920e7c3758c5a9abb0cfc1a0890896df38346fb8d5d07622dba6bcc6bd0a052dbe6bc8811136225045b788010eea384e3c18a4a9af326c44a08d789bef0c947068e1b1596322c6c0835501c6384c70b8e1f08a2113c5a5868f1c452d2e6fb81df1695387e192835501c636046458acb10262054348868f1c3e388e6338a61111e2e446ea88dd83be2372710c15b0cb5387e17382f104c938761768a7c9c3718e4017821b043e322c7098e171c333824707880f08a2113c5aa8e069c2f242c4a68b709c1f205434786911026322c10d802f064a) (q (ReplayFast.packedGroup 6 0x1f5408c86070c3e37da46ec4470792242c4a983c10faa046432b83990c1a0cfc1a084c10095066e1f0819b11ba305468d89d51402264c6948ea491bb0c94348868f11ba262c48d895713c6276c4ea8d39089a299c7028d431a6e21a40718b8714c20d540fa8e1891bb1a3c3488639064a23741d78e2d133e25ac5198a011b9e11345338b97070634dc43481090472298459788a50f06059c758c29707e938b631c8e9d1c5a02163478691007a113c04248dd91ba28cc5008eab876236d246ece9d0c722374716cdd7141123761928e8911ba383e676803f008235861c4895e99db0ec45668d6091bb0ec4566868f0d221134227895f18ce33b444788dc83370c940cd8e0f102a11442278d291316246c4ab89e313b60ecc0718c8b06a61b142098d269a5320542278451075e34a4497899f12d628cc6e78b971c5934a61d78815089e11447558d81024634a2757c21b06a93aae74e8df50079383e1928e0f1316246c4ab89e313b60ecc07185e319160d4c2098eab07d13ab63b7871a9d571a3c348844f101e0f246338d2714f622b42b283150f69383e09183af1c1e28d45198dcf172e0fa44b5899f0d1e1a443438447089e203c6338eaa972f0c9420a8b969d571f544b5899f125e24c44d08d27172237ac36687b70aa61d840eb830d0b1628c424f86f70f920cfc1a0838b004e181c30684f30c6d383e74e8eab07d1021607183af0d1e1a44192803d010a383c1aa4eab875e322c348868f089e00f449f897b01c60ebc712c3251c0a36041aa821b1c4900f607183af064a373c56683550436389c01f803d0265066e0cd8b271376255c4c586870d221a3c3ea81190c0e183430f84e913b23aa440985b30f22319c42d80510a113aa634387d5023218342748447101e0f04753cae70729066e0cd8b269d4b205422883b11b9e3a2456686c70d8a36760ef88910b6229ea0cdc687033627143ea81190c0e187c02e8a1f078216cc36681d7029e335c32d419b8336204c74e8d9c8337066c74ec0ab014e1b32749ce011399367634383251b3a105474483ef139a056c3ea81190cc2387e303860d0982165430f84f89b3b18e46ce89cd122e254c6b04d9d8d1e1a4434386390faa0464303860d0c3e13a46fb897b144e1e442d98c671b3937de1d88acd1ac2259e01e8d5512cd35861d88df71c3d066e6b08e8903362732744c3b11915066e3ea80e5082a111c34381190c0e187c02e83c10faa0464303861f0c1a06141cc833f068204140a781d70d9a066c0ad8661098216cc4814d619ac21f543438dcf12f6273408c86070c3e113c347869118ce223c0ef86cd1b020ec42d98a269ac33584018802d0bc536764478d9c9ac3203c6b080431bcf01043944d61889e1a3c348818798ce223c09ec1df1a4e1b32015c187005627ec09e89f313e21a2c333898f12b6247c3fc841b12e1191620c87f705760fb21f8c7911ac10f26228844f14c104f6015818713f60f244f783f113e6379c09e8c150c8904f634386bf0f9a184c59d8c710fd6041c06a83a1027a04c44de4d6b865635aa6f3c3c913de263c4ad891f0ff21fd420c841b1d122054228844f0ed2379a744ce8914ce19163e686130c8a27a21f8c02b13ee061c4fd83c913de263c4ad891f13e63a741f8881518a2114422789710cf63a4c5308a7b1d471064750c76b0fed3a4e5aa89fa92e3205422784510ff21fd43628df50832158453e43f193a618e44c7895b123e1a443478e930cf619f44b888130f3e29845978a7b08321fdc15d83ed07e20ccc0b34971876a263c4ad891f089a113c4f48a610faa29ec20c87f70ece0b0416289f504d61bdc4f6861112e13a4e3478691131e256c48f87f90fea106420d8e930d1e1a444c7895b123e113c2654e9f8c56394a74ec9bd13ee0f244f789211d36305440a89e9088e0f0471e4e9b93a61a1c6d189e91a7236d2744c7f90fea106420d8e889d331a1c6d04e979322006c00f801d12010f261e489d29d1327cc3478691131e256c48f8e889d271da453d8b4f14c10f264f98677131e256c48f87f90fea37d420c841b0792204c40a86911d131e7c265ca610ed229ea1e4c677131e256c48f8451089e298453d84cb0ac2159436285db101e1eec2e58d990e4900ae0c3802b0792347c6014df18b3a1eaa1e4c02b030e3a4c74483af07620e8c1e48a05148a37c44e443c99d120ebc1d1802b030e39ec74b8dbf14060f244e34e979d120ec40c3802b1d2934f63ea8119072a0e6419f83411a7a260254dc67715353a566998c029d1300ac0c38e891d27277c748cdbf13b93a2601581871d123a367468a39082e0c9460183ef0c7e2052747c66d18053a366c08a39089e11444d3893712e60f844ae8c030ace19cc53d8a611d171a4c5aa4e898056061c7438dbf1cdb24cc4d18e6c9d0f36fc72a4e8587823a0e08c87d5073139564d1896f12663952009c53711c201a44a580129cf738bc5168dbf8cce300a015cdbf0056279c51b8e7b07460ec41d78a0d14a60f244e84e7b9b7e00ac4f38a490c72061c73d81ac9d0306d405f8166835b300c20b832506a603546c08a37195a26dc4a3867b0bda2194271887b07de28ac72780b9036a06b4073804f026939ee6df802b1492061c67189e684d30bbc17282689b6306dc7274ce3882e300c65687f70cf6105c51b8325136e) (ReplayFast.packedGroup 6 0x38da39bc5d3076218e4478460b80c2182c1d887371b9738bc4ed47378c160ec473b83b3074e0e8440a84471cd5182e03087371d22255c48d898b0c72182c40a88190d2232b46e5473780c238bc71687371b7e39bc51647379cf638bc39b4e2d80c238b43458b3d1caa39b259ec5d30e6e2cf2716c5d3102a1cdc7434e1f8e3625843ac4e158e36382e37587248bab37442ea85b10d89377e2f185df0cea37426cec3410f912f9e2d98de0977b1f545f34a798cd229e243ac6c70d8a06bc6ce410f8ace376a042c6150bd203bc07c85e718c6368c35587d50232182425d887500950186042806113be29141d88b270d0e043c4e48da30c2a28147078bbc9b6b16bc3b087b0821f29141d8810f1b6a2812087c6871bbe28e434a8693021e2912701c33f11071bfc3e4410f87620fa45cb8373134e25cc227887110ce220c44a81e1021e3644511410f809e2db409a80d7021d377e0918a4507620c9432b865b01b617b426384bd09c6288c027850709d2377c6b68a049bbf1f54306811d12a234f619f8a9894f3057c3264a578f2629324b3c04f0a0d254e0e6865e80c3018459348ed9a4e377a43cc3c10c2a34f243acd01067e197c3e486ff18c921ce08381328b5b193c2978752827b04f44a942ed849e0e5a06dc19f019203fa030c08500c2278c52883e9135e25ec3478691089a203c1e48e75075e36041d789af12f626c44a0893f172e29ec2a9858b10121d746f54061810a01843458a3f0ba621ca030c0db07662e5c566868f0d221a2c3438085064a0f84030898b12ae27740c3865b0c22056c4ec887510260fd41f782b905da1044530808d101229ec459875d0b5a0c543dc487592ae262c3478691089e203c046868591660e2e2d987b10f6e0b0418a406181b602141f48dcf07662e5c566868f0d221a2c34385d3088e113440780610d0a25bc49a89a514060f243ea8a7b0aa616c42c58e031bd61edc36685650ec20c340eb8a3b093e1bdc3e4838b0c0e183430884e90a062882342c3b3172e2b34343832507c221e40c340618766029c03080a51d3a04dc09a868501ae23b443a810e90f3203c227844d0d1e1a4430889670792349c6f5887914f615946f089fe92cf010c4b348798d0e196c631880f0d1e1a441e48deb14f61d742a98879101226742c548798faa048c02785ad0a12142c27484c70c1a17b408e819f01fd061e63185e70bd2196c32b80d5033e03240bd84bd0ad60d4c04e808f0822153c3ba880881b71a1c042832501b627944e783b11b4635b450540db81b61a2c3438325030e27744e38da3076235b450141878d0e0f8432d865702b621e40c389871b4618544c985e70bd232342b58a5708221dec40448798d0e196c0ad865718c60f844c689bb1b4618544ea85e70bd2323425e856b01f203bc208817b101202743ba854e830f1a1c19283b1030e0ec447b8acd1b9e1a1c32d815b0d7a1a3c34885d3064a380c40983f505da298443c88a50f060a5c006821b01ce0d5247bc32514f1036e345868701b627744e38da3076236d450140db8d0e036c4f289cf0762368c46ecdb51415036e74e86870cb6195c0ad868f0d221a1c19280db1236255c73b89bb1b4627545338869191a219c20a841311b9036e34383250762036c0c3c03f0082254c1c2813d9b46257a06dc3b1159a373c3478691064a036c40983ef07ea1054176818681b71a3c348844f101e0f244338895114a14bc6318325027a105462f835307e6086c06a80db052e17b45cf87350ad6319437980930e86162c5d54085810a291c5228b2713be0ec4517832511ee038c7448dcf06a60d542088e0b134e24dc4b98df71012290c3ae878310261ec42be8cec9c17269c49b89730bba178c6e885650aba35be3c487b091ef28bc4ef89a7126e25cc19288f714721a4c34a8e891b9e35bc335863f14f60f245308e0b1025383e2268e01140935be2e389df0762269c49b8973064a38143e085db0dd635bc2638a430ede1c6c10c896118be1d643aa852f0efe19441f2881299db0f24701855f14f523de1f486391392269c4b98447089a203c50283c111ee161408c8ea691ef113c228819b90ce23dc34b408583362c9c34586910d1e24cc4b789a313ba28b451e80851b9e3a24676844f0792219c6ea88dd912a04f20cdc19b11ba2c9a6fbc76f101129e620a8a7891bb0c9434386910d1e23744c5891b12ae278c4ed865b02b637dc4dd83b301c60d4c2098dd50792383a6fbc9571236262c34786911bee383e40983f507de0ae41768dd514c137de2268ea913a9237635e868f11ba0ebc6fb892f133e25ac5198dcf172e0fa4701c80f07921ec42b38a7a9bef0ebc35f80e31bee029409b4df7875e1a3c3488639010a24fc4bd8e0310261e446fb8a609c0702144bd893f075e1a3c1e48df79b02375246ec68f0d221a1c19288dd133e25ac51989c50762373c32b865b02b6266c500844d14ce34dc43483f50f0608e453088a5052d266e3ea81191c3d237631c88dd133626bc755899293371a3c348899b127e25ec504844d0746299c70184131c29266e34783250762373c5668dd51c1e11344af83c891bb1af43438df711ba02944c387d50232181c306861f09d214244cd4df7939a1f5408c8e1f0cad34a6260859509f1237634786870c720ec46e78acd1baa2374676804312a6))) (q (ReplayFast.packedGroup 6 0x1e1e3c286c50b622e446e288490de61f023c2c6750bae21943e086f3109d17564e889b71306251c2238c5b141a11242258deb0f0a23b212ece89076226dc4c18947064a0d546ef85d5158100f67448dcf076226dc4c18947064a038c71683550822377c2ea8b870cea37dc4328a4f119e20243e0875d0de6133c2d98b6d0f62076c3c287870079043e0308a55021e0974343806114a6279c1d8832510f227446d18a89141921e60308a5300c229244f383b11c9a048c34383250bda035406d8353082237dc527865b14821a24346887884bb01845298a5504ba01844f389d1076226e44a483251bba20243bc877b00fa39ce07c87389bbb10442c58d8d86a6139439d425d80c2292452989e707620c94726825d08221d061a9873b81aa17b212ec0611492279c52983b1172e373c12e8b97128e26dc2e9873b145639346c7473b8b6636340278865119e134212eca4914aa174c4db89471bee2024527875d04ba076c6ee425d93ce26dc4c189470e762922087c06114a6279c1d889b713062924192810f037e1d041a8835301aa17b426384e3145616cc28585031c9a098412e85850f6e0bcc0468867118e221422e83851cc302dc0864e4d898e138c5f38a2a8e830184529810f037e2954208841500c21d026edcde1098e1ccc3894a8d84322a3243cc9e7136e260c4a38d9a8e83279c5298dcf136e260c4a38a491bee2024527875d0e771e046f547398c2a17a2087c06113ce0ec44c1894714920c9439c835301aa043c5e98a2b09c61cec4e8862b0bd51cee6e783b1172e1b1c36281db025609a4748410f80c2279c1d883250e720d4410d83531b9e174c4db8947149223dc43c810f0cca219465c887b1156039c2e780b90f820fcc32982eb0e820a5a087c5d314aa26e44db89471292043c6ed85530abe162c39d87b090f3279c1d888f7064a0d4c06a8dcf136e260c4a38a4901ae21e43328e471b6317346b3c6ef0f8121e62e989b7128e376c2b1855f0bda37846b3473980c2292439c89d110f22f4c74f8a2a90f3018420889e71b9e174c52a89b7128e21e46d88e159bee293a6d8c3e307ca10541928e151b6219045604e15821e376c2ac874690f3018439c84150822279c6e7873b85e627442238a55136e260c4a38a4912920f846fb8a4f0f0a1cec31c866514f62984225887914191cee4e8844714aa174c4dc89b71306251c4a4810f1bb6154c2af88090f721dec186807d03d6127c1e08c6b0896283239cc41513ce0ec46e789b71306251c52487390d8e2f4c36281db14563a4417982ef05ca37ac132875d0432138c70a473994920f8c1f284150822279c6e78a55064a1ce439d4e0f8c2217a239cc9b7128e199443289831bee293c6cf87811b6219043e086f50e72213c6f580d7037603126d8c6530f761d2a39dc4151b9e174c4db89471bb6158c2af8de11b2d018603083e88407080c39d4737980604f6192863f07dd01860158061027a20fc52389df0e6e28bc6d886871b9627243108e0e9b97105c1928e2c9b6304f4030802b107e291c20b8a2f12e624dc4d38c030fee19fc3408db08c6b18d44b44b3d997222ac20b832516791cde0158061027a20fc52389df164e300c3438737139218b47074737934e24dc4b983af0e6e1a4c33986711c9a0f2239bc3af0ba6269c49b8e1c827b1cdc09e8dcb07d204f422689d51cc226ec738ce63164d398609e806102462c9c343868b12a627726fcc8b3062a1eda09ec73700c204f46fc8e2f1ce220543438e61074639ca746c7150e361cac2734e71882e0c9440a8e2d075e3a34656892f12d639c2716c3af170537e62268df90d0e38b460186771cc138b67468e2d1c5e25aa746c99f0cee3a72716cc030d1e19ec33b892f1d4937e6656841718061fdc33d8677125e267c4b58db18ed62d546af4b3d956636c4746413d80c21cdc20b8325164e1a1c345813d0c262cf44e38da30bd2280c06a83a306a52cf634589a312de24cc34783af195a3a64738413d967a0fa43098687089a37e409e8e2d18053ace189876b0f653aae016802f06ad3aa63b487b09c5b1134223867d0d0e3aa43478e2d07913aa64c38da313253a9e05487b69d4b39dc1e44e9987c2300c656895d0cf6199c3b589331346357a74ac66717a53a460558d269d1b0fcc10d82969c5b31dc33d85e91d1a03547168a7a9d1b248c71e891698d7354c60c86ca8e6f01840158737107e279239bc061005631ac41f873714693a1e3108cb69cf716cc6b74737964e1cdc4e78e991c4b375c505473787d21a3c3488943136625fc226844f101e0f2439b8bdb1c4a28a26eac8d509dd23b653088671baa22544764e698b661eda712c5b301c60ebc3db83131baa1b340ee8e2498d731ac7348c25147d39de1d78b971c9939d63758abe9cdf076c53e4e6d8b1e1702635cc6b07d139ae27484c49cd3018441f802a9cab104471bcbab0f6531ae0308c6b005538b619284131cd1371e3148e5298d711346358b270d0e20fc5058da1139d31ae5938b3d8d0e048c4a9cc7101b6196a478c9530cad1cde1e1860b907e282a030c0610c161cdc5198e2f14891cde30580611d2a182c03089e30e6e0e8c50483af139a0e846354737948a1cdc7178a328e6f29144f18b3d1b7e28f2305c0610c1625cc49b89a713be0ec474686390e6e28bc6e38451089e) (q (ReplayFast.packedGroup 6 0x105c755880f1b0a2e4459e887f0c7e38d2721c3af0c362732706c6710ce6357a6dec3c11b7926964f08dd913a925660c3808512b226925bbc58d0b7d25664ac8b769bdf210c6bfc1ef0dc52dde421861916ed35e607183af191607845b64b7786ee38924acc61911ba1a1c5bb884306ee24d46bc878314ce24944ac4d799bae281a676c6e30dd216442df4bb78f761c8a4d2c187010a269442186191afd26965db8843134a34225dbc843102a30545db8d47124a269630c837691bb210c6ba4187830e279404288411c190bc635286a11bc9061e0c3805d05e202144d28a5114522c9c1d88d79139e21e446e49a5810a2c9c02e86871c720c94676878314ce26945b88def100a24c443c84111c5a24626c2c0ab1d4d26962e98d850c1e26926c2c6871b0a38e605780b30dc938ce2278b4e9b0b183c6c28b7716231de45884ced99da24f45b84e2b977e292a6cdc1af03c133b66768bcf8dee1dbc01b80390e35269601a80390bde24c249ac0af01661ba243cc1ef0c362f3a0c3c2f1010a2c9c343818714a2185c5bb89b1128225620c3c08510f202140c383250d0e0f8449a85c70f821bac30b8d9b134a00dc01c871b0ede1bb449e49a5810a1a1c30b89a4926b185c49a89a51b3702bc05986e6926b2ddc00a89351c56196c0f4817a934b2ddc4ac418787620c94565868707c2061c349869519c626844988ced1462267c4b58d9a830f061c4d0893116e1061e311818716ee24d44d289589c571a643714e278ca6192c0b1815f0cd629ba70dc325082a38e2676cac7087e2562178c08519da0bc26efc4cd0cd6176a178c05d064a21044bf89b314a228a41d88d81164e35e44e781ef0c362f3c505844d070634dc5338239103206f41788783011a350c45580bf1d6135e61d88d81128626cc4bf804f172e37746bc83e89bbb018c2c285089af3203c6af85af0f6215946f04ced810a33b459341878c46061a676c84114a221e61f48687089a282c43c89cf0c62380243cc80f1b9e0ec44a189b312fe0c945cb877b10f20f2467686171ca6386c51a4ce38c46394a43cc0630b0a1edc394861704b6394c1aa80e314690216042803d13f6263c4ad891f13e621e4348868f19c62d3c6354ce38d1e1a444c7895b123e113c635cc6718b73a8c4768b91133719ec3b487f491db19f43ffc41b0ff10bb619f82ec8f0b16cc5e98d8b0d9619f4737425d98a2362c5c8402b810a1fc4422802a810b00f401589f9107e02120d6c78913f5021601e89fb010a09744fb89f313de274c4c7895b123e06b43438785137a0fa43438447089a203c4f483c11c651e164f985b309f6048c02786370a1213a430187d5133506b62d98dc317a620544088679035a1e3c6af831304d60b143dc425d807a27dc4e989fb13da097469c83b50f0e26f212ec03d13da274c4fd825d137a1e1422689e90f0f2c9c343861f1c011e1640a86870c3e3804715425d807a27cc04289ef13f627e4593868b13e21a3c348868713a6263c4ad891f0f12204c227877b1c4e097432b477b8de208ec392425d9322248418987b30eba1d8c40489f50a86162a042c03d13ee27cc4e9808504ba34e41da87871379097601e89f713a627cc04289fb131e256c1f085b30ef626f412e8bd31bea1e123bdc9f30b6627ec0918de1098e2c9c343868b0ef5021601e89f313f60f8447689bd0ffe1a2c4f880851337375c4f448ed824600f44f689f313f621e4343868b13e2196c30880db0bd121e601e87ff964e27ea3c3c5b304ba398c5e9425d807a26f44ad89f313f609740d647858d9a1a1c345869113e2021432d89e902b60cac5338869191a064460c477b93e2196c06d85ec8deb30944f8425d807a3a6c4fd41ad902a20443658451089e1e3c0c98c6a807b018401e89e7035a294c12e8e43146e0e8c50687cf07420ebc4e8862d0fda0e8c50685e709ba1c0c1f5cd5d0f910976524825d1c5e28da12ec9e7035a294c20b832506a603542e98b6b0bd106b66018a49076238bc3338ce3035900f6030802b14aa20fc01e410f8d8a06cc366403d80c22954087803d1492294c12e8a36852316c42b287b084bb29544f38e891b9e0ec44db8983128e0c9412e83eb149e1bd407180dd13a21dec56089e7136e260c4a383250b92202414884110ec2391a37acbc706a50fae1d889b9136e260c4a38949064a1bdc6fb84110b160d441a98553043203746e88e470e361f0425c84c709c2176c6bc8a2a84bb279c4db8983128e0c943ae876f149e097407180dd13a21dec14887c10dea1bcc5cf884f112221942d886cd0366077a148c687136e260c4a387bb0b8e290432b852f13361d243a18a0d05220a4c2c48b6f037e0faa3bdc5d70f0a175637a87c084bb293c4db8983128e0d546ef825d0bba1eec6e885571a09097635e8bc4807b01840158a4913ce294c51b803d1d12373c1d889b9136e260c4a38949064a1754331867504ba290420887ff0b160d441a9821b1ba203744db8983128e1e1c3e08a4f0dd6150c3ac865f051a056c1f945d593a226dc4c1894717a621d436386c51456075c2d8861f10ae22540ef81b1070628341e0811902a603541aa8dd10bb909766fb8a4f13a23a246e789b9136e260c4a38949064a20243ae87790ef601f40f5825d01aa03740d4815b0f0e1bd414987c107ea175c2ea8bd31455) (ReplayFast.packedGroup 6 0x23a224dc019002e00544a2849b1e4e24e224dc0150032005c4a28f0d11d60cf449283371202318c4988f111226242c01487f50fee066433f866d083a29ec4748f1312923ccc24d8687102220543c8878f08aa298224dc0150032005c78688eb1e22318c49887f50cda23a432d865702ee3cac0f785490142126c3188f2e8937005c00c801518fe253c7888f0d11d60cdc480833d124a0e9c79581ef16ee1fd463189310cda23a432d840508020c8401a803302b20544370849b020e168c1c287b1046e1dfc1854f338f8e01cc01c8075006e3cc63be871a9e5f01d42df8f2d8c361b82795c0150032005c78688eb067a318c4988f110fea19b4474865b0cae1f147954b77802a006400b8f0d11d60cf463189311e221fd433688e90cb6195c3e2807516ee3cae752860d0b2a3cac30b86069e57006427c4f29861a168c3dc4b7783de1b8c372863116ed3c4e3e2846510761a744154f0d9e1a3c9c49c83e11e22006400b80150f8a01c43fa87f7082e318c4908931066a19b449288e91e26252441d869d1056196c237817a9e1b3c441d087f70822105c7864f279e223c0c3fa4f259e06300a791cac112793c864a28f1f9082201278ec4170fed3c6e4aa803310f13c665c988e89e2f24b42d986cc9dc33b8432d4f15849a119c1ca4e5d9cba2462774c019002e00543978ee89e273c443fa8c63126219fc3fb81990642244c4858029089a191460a8e3310320e0c53d81bd14c13c463e38f0f807200dc5f64f0d92f22482785c5ed004d3c264348a609e0f114c43488129e0b0aa43aa4f038032005c00a86771e03318c0134eff83ba1b32677c46508d633ba77ec1ef094d3bee0e981cd08153bd630c8ef390862d22685c3dd0fd531fe00c8017002a31fc685872b1205342e27d8ef51de624e442187c500320ddc6e98d0b0c0e180c5bf809d09f1342e3e28019002a342c35284f916fe182277cc7c50d463ae277bc7890f653bce00c87c7006e01d476c8e8d0eba16cc3d88ef30f1220e44a44ef598fe18743ef8619125a24e42d98ef38f8e006401b80751db23a343ae87c50f621dfc3c48949104e3bc64148eef8d6e1ad423680a09cbb00d40198e5c98ff1f1c63f4eed87b61fb2775c6331c9939b601c803300ea14a4736852c9dd308fc47c4ee78f8a315e2328c569dcb0bcc53e4ee38cee1fe2770c5970cbd045601a803303ca04540a74edf806a00cc1ca814f060e07940504edd900a3b6e00b8015087610ac1a34ed98c2631da76bc4f90c193b5630785e89da71dcc3b8807c9da303ec1b544418882110c03e4ecf82e2197a766c409059a103a765c1bb11890ba617481fd05293b2611887149d8f1ef41a84ec588ea101a761c2310ee61dc41b4836d034e01f2760c9a9003a006c4a84ebf877a0e5a75dc0431d753af625684ee9d7729ec74d4eb996e6180a75bc7c107060e0437781090216299275ac41706a53ac61e68afe9d5720e46e94ea7907632f2752c1c902413a6e2c28e99837e2982749c38305de0e12744c0d706520d4a556cd25155939fe39780570a5129de3768a769cdf1c3438785749a2f1f1c68b4e6589be363a731c01d003e011a726c1ef02b138d63048e1d8b362d6a56bc62506ed029605580a515ad25662e3864c92af031c07f463f810a256409e863f07d124760fb82b7052d18fe22689d50c7e23be30c87368c7f278c31f88ef1c3a183c4ed8417064a0d4c071891c91df1a1c22689d511de0ecc70089ba91df1aec4778687089a2754228891b1316300c751867f0d0229ec44887d51c02181c0f089bb020e038c09848ef92ae246c4c584170d76300c3fb8ea30ed223dc71a463f93c6255c48d898b11de18fc70ec3b3123b186c4dd48ef93c623bc1d9891d137611344ea8c030cda277434c8e00967b07ec110491d93b6278c47783b313760e8422689d5088e247473248ef92ae246c4c5863f882e300c3fb8ea310221da43c788f71abd04f64ac80850c7e2c9c59e8619027a0e8c70e413d9c7e04f45668c030d023a8c33f8cb91156105c3fb875f064a23bc1f68e3300120a5a09ecacd027a38fe3c48d84827b1aec09e4b3d8c322cf26bcc0e302652cf65938b3d089a1a1c20b8c030fee19b43af88431afe210c37181e9108635e41bb8a070f9a2cfc37b8e3b96fe1f2270ec3af1c392cf659e8b269c3b38ec6f7c8431ba535e639b8a02967b113471f8e1d167a35e434384170d76300c3fb8ea30ed238d40c28dee9c87210c6ab4e3b908638ea71fc737140137be6388b3b018e37bc07f4e3599b61a4c6af413d882e300c09e8e7e89fb13f42ef4e1d8e6e264a6bcc73712452cf64af873790860dda341c2d3063d18fe4ac8085164e18fc34187371c862cf239bc63f1af21cda59ec63f167a35e66bc8e431c3935e62278451135e25ec35d869318ce223c30b861b0c1e289c4e68d791465387620b83251c3a186c71689cc9c3b26bc49f86bb1466189c70e89cc8d0718fc3438683075e0e8c4e68e0114111a0e3418e350e6f105c39b4e358c7e2cf64d7897b127e1aec73f88ef882e0c941f78e33103206e471f46838c7e1a1c2268a090d060ebc74946838c7e1aec6c0844d141226bc4bd893f0d0e105c1928c030fee23dc3b488571abe23bc34986831c5a3a4a31fc417064a0ec460187f71d460d4471987690ebe086c1f488f7064a))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac41f8804836b005c00a8019014225047268017002a006401b8e4f014225046728901036a2524492849d11fe0e9407186471272210c43b892d164e1a1c587872d11f2013c09981070c321f343034877807200dc395862f0e321f0c3f34647802e005400c80a11282127435d88770c8e240c395861d1cd921de05089410f9a06d44a481150032005c03a80150d0e1a2c474865711e6196c2a78ea50b2a1832323c67717a512760508941093a24e433b86210142250424e893907b600d4019815903ae2f6c78b449d8c66318a050ce4f022a00d401b80a1124210941b740a1924a06d44a48019002e005405088f9093a25141d38323122600e400c80170052005401b823f07022ed422989050dee1c6c3ae87f50fee107c20e87890f622044394855f1d751276191849d0fae191c3ae88768c8f21dc32387c090ef00e401b871d0e361bdc49e8ee90e65191e00c8017002a1dbc6fd893d0e86204429786470d0e2afa24ec039006e1bac3dd871b0ede3c8a240c455070606f440a42f581720592050c0a1093a22d424e81b51292028449284810c1e24940da8949014212747278481074e096419181151226006400b8029002a24c433f866d0d0223a430d88ff1dba2e0c0718699082210743f983550cae196c5c888650a5e05dc44d822103ea07ec0fb83810f821d2422382f5120a101c2bb8876890332c44968019002e005424088ff06460e9c76e88991226242c0148ea118ee24c433f8b8314f61fcc76d878f1e113a8620e8ea09dbb115408583829db7244c48580291022204c3d881bf08a616a42d78a7c996322d430b872f007200cc01b852d0b461e2465887b089030f5c24048b59e0624e224ec0a10072006400b8015006e2e043fa89050eba399a050c259124a393c0da89490032005c00a8945014223fc00a80170032251421583e11db624e478083a70646244c01480e317060d54161849d116a19e433a848a916b21841618df505ea216c45a8edd03ba108a76ec6cd026e16cc02a42f59226242c0148dc518ce07d40fb845319be21a417a4edb802a005c00c8f20893b038c4898029170e177c0cc85630917108c42b88ba8143005c1eb8e4f085624941d38323022a01cc01a80330142053c76d848b063612742038ac7055d3b6e00b8e4f0856249408a8033006e0a0411b8381088e101c17f825681430f5c727842b124a0e9c191811500e601c40198017002a00dc0838383070a111c11b8409080e0a040e482f702fa0abc05086ab1869393e49281b51252375c4a44e4d9db2009a690c7cd0f9133ee26685e298c70f6c240449b8cfe1fd2240c035006639320dac1b51dde005400b8019090225140da811500e2126c41d8cfb1202393c4758c631a4226145c6840898c71ab40da48778552028224dc49b10ed120624d81b5106a1f4477841b5893624943e88827002e005400c8481120220e44a78c63036a1f444174e4f9e4a24e20dac019002e005441a8945107624e41918913006600a401b844708ca12242468381070624a411b8417180623b414083ef0cf6199c47c81b51c9d120608a8035006e0db41b78cfb090220b275cc32b0709108642b88bb084133ee08a8035006e0db4249836e97db1fd45bbc6eb17d92afe32b88e892f3038c75a4915822a00d401b89788937126c3e8809b013a045447987a889371dfc4928cfb013e0c0c3d18915003224f437680750a9e2ddc55f849a96ef00e401a8019002e00547858019002e00542e38b7699f7249403980170142167c2ce85990f420abc24d8915927a24545604cef88ca31fe215840698c704541d083a714b333ec4904979879e0db248ac019002e0054195897908ca23aa24dc93d0032005c00a849b107620d44a289151701126e08a807300e200e403a8015006e126c0bd84651056101c3e1842b1e61126e3e8849a92f3045400c8017002a0cac19188eb124224662128406922b006400b80150cae261224dc9150032005c00a866111d2171c0138eb90c1a1854090418785fa0c7a08acc631232005400c801712f2255419a849b022a252408c818707823044677859f1dbd061e00a8019002e25e44aa833509361f1441a8cef1051045663189191db624e400c8017002a31fc4bc8955066a240419e892909361fc448a807300e201d44068187078a045452c878918423c644084c6398c624c476d89390032005c00a8c7f129e25e44aa833512020cf4494849b06420ecc0718b9706aa0d4c20882c31012201441a89491dba1b5e22886d69dbb005400c801712f2255419e89291db624e4719875d0936242c0148e911bf61ec276dc019002e005463f894f12f2255419a890109360c8463189311db620142088edd11fe3c461d98b829dbb005400c801712f23c6a76dc84109352dce2e385dc92f30c844bc8f11070624543e2849b1dba041c3068b731db625225b9c83516e52d4e3c78b529e5f337c3db4f2b8c3e181a788cedb1292126c76e87c5088e30da76dc49b06e63b6c40288411e2224e2793c78f0d1e2042788c49b10121d7400c8017002a1f1c01c80371bf61c646fb87b1127a16cc4818ee99dd22ed276ec49b06e6005c00c80151db61a1c76e8949177e37dc4824f0d87f20ab24bcc3730936006400b801518fe253c1d083a712423b6c4bc4edd9e1a0dcc76e849a9e1b20d424d4b778d5a) (q (ReplayFast.packedGroup 6 0x3a8c6704edb932a007400d801f12a93b663e68ef49da71be437d89549d870ce419d8c4a9d330cbc196884e91ff262400e801f003623fa731c1a701fd2ab63c089f4802b00545564441802a1102178c01505e1397600a8e62962300545884e4f802a3b4a71ec0151d850e7600a839c9c17005471e4de5802a37926a3c0151a8d34ae00a8d2a812f005404b4095802a0252023c015008d260600a89808133005404c4049802a0122689c0151a25012e00a804a9a5b00546964a81802a2a02641c01519052dc600a8b708b1700542c54a87802a2a1a03ec01500f91dd600a8774950b00545424b67802a1f14023804b1c162aec5b34e0b802a1f146894b6792062d9c3b789050eba382c3c087b11daa16cc4a84e0b802a2d9c3bc8e0b01321dbc2a788e7162202540cf81a70cbe201436788350d71382e00a80470f8a012c3064dcf8c5603fa6bdc68717a5312e00a87c518952d9e4008b671011329e2b5854c98ef0b347864c4b8c26344a5b3c01508761214249842b13012bbe0d0817a94eb00540248047189629d419a8aee94eb00545ac88350876025404b8a7508fe2d9c4044c4d85960ab25b3cc4b16b220d4484843b16ce0da400a8c4b16b220d4484843b012e239c5b382d906d608c4588831f0346127a53acb59106a242421d8809066e1dbc53a87831209312e00a8b59106a242421d8097076e12244aa8dd711d60cdc20388090ede2a825f9c1a309492f3e1d38bf2972b0f2c6254b778afa3a625b3c33711d60cd44aa844d0ede36e44824aef8faa0e6a56bc01515ad29d600a8097154229d256bc8411a8d296600a8049008e0c84191832512aa23ac3e98c5c929311ac4a0c3bf072924f601b83989273210c56b4807809e201a498c11f073d24b620f80df06b1245648a82509253047c1cc492188d63a9a48ac3071241244e2e3866d0bb5242e42284a2916b041c577480789d6141a2aac7bf170d13f623a882884b718540ac41158fa62d9a050c8390fd101d62088ee280e71bbc378884e80e3195c01cc59f0ea500d60d881b3102900ce0718e4480530f0400cc11910a1005e08c861b167d00560148941006602843e78015002e20fc3f44017805225041e180a0802b00a44a080a10786005c0148941006a1cb401b872b125a00cc05087cf022a0e6c41f80a10f9e24543f58621020e006400b801511f2240447f83af009e3b646bc8930806f0c1412840358066028401489410f9e04540388017078620fc1cb839919421fac128809b05f2129c0a1861903e100ce00b8015003200a44a08915120202843e7811500e600e403a80370066252412d872d11f21e2409e88eb0786117c1cb82371c161c6c479877c806700cc00b8029128200d405087cf022a0f0c41c839710520c1c128425b80e600e403a80370e3a1c6437b877c806b02843e783c710723282019c46b014100a600c8017002a31dc01c803700521e045ca89050dee2f3c38d89450eba22d2014c0a1127211ac00c8017002a13f447c8a59006a240463b87d7022a244c01c8033006e096c2d180291b9e0c9440386eb0dee1c8c39287c1127a13a411b84b7072e0e7c1e0810711fe15543ae8e4f0e3a25143998c110bea14922aac7b30e86097c2aa8133017a35ea403cc77022a1f22014c9390032005c00a84fd11f2296401a8901014211ac63b811511d6201c3d983130f921dec05081151216006400b8029002a1bac37b87230e4a24f411b825f0e8a1d0c1cb839f05d212d41e08107114e213c47f80d70265201e00c8017002a1d747278945106a201a12dc019002e005427e88f914b200d44808039006e1ec43db875d1c9e1c6c4a286eb106a1c94401825b082210ac62f89289273006400b801509fa23e401a890101420dcc489890b007200dc4a48789027a0fa440881bf16ee24e422b87b1118e1d74046871b0b0a31325bbc019002e005427e88f9007200dc17783110e4a2ddc3d94c77802e005400c8035120213f447c80a1007200dc3e187d30e3625243ae87890f6204f463b40358142045401a8037076e0db252cc11507420ec452c4c778f1224e418887b2927302841b989131216204c0318811037e2bb227ec0a1077e24e427e48b5916a1fd249ccee90e5e24b405081150faa31dc307893889fb02841df81150faa13f408c8399088e11ac1f4894889fb02843eb8019002a005c1df8edb12023ba43978931194e1f5449688ff0c6e038c27e4ca781420efc6538e5c9dbf07a43704ca781420efc76f892d022a1f547788939927216cc3e48033006e1bac37b893d0f02329c3db4ef1802e006400a8edb1202038c05083bf1dbe24b477484fd972a13f43ae8e4f128a3bbe420880089fb02841df8033006e3bbc14082370e4a1ec439487bb09f92e56050877f0f12252441d8b949ddf028408a830d04e21ecc5be878908d62522774c039006600dc38e871905161d7437b830d127a1e043d94edf807200cc01b872f0e3a0a2c296875d1e513b6e0508115006a00dc1dc836c9d5b1bdc756432f865e172c3e04e6d899229ba727c019002e00543af8f0f0dee2412726c66d0ff139162e3866d0bb937ee23b840697430c8c5d04cb19032350a631c865157f226c11049258b0a1c8a490c2ff0ea921de1548477081d191e10f8e44836b1a1c41340a19c9e005400b8019036a25140508941093b) (ReplayFast.packedGroup 6 0x20227c8c1ff135232b41d9894d014624443fb87f5082219ec7c68a7b132a0c8c76e8ba514c13e3e2d5878f0f613e3605880af077e117c24f4f8b864602c405780ad179e0d5420880d5093e314c0a74f89866a3e1e3ea87c89f0b10ec4044f839aae2d2407f4f81804603fa7bfc3af1bf93df605880af1872129a7bcc1ff1352024404780930d0e1a2c6a88f790cb53dee2b385610d993de62a58f669eeb0cd475f4f718cc61b1a7b3c08f00d63d9c01082ab02f53d9e048806d11ce05e41564f638f221eda7b0c257050138e63ae8a909b671f546214bdf8ce619c453d41ff97be20ec4dc80af016607fc4d0860f16ae1b82100c2ad1ed907fe10081ff016602bc048808f0126171c6a8861b1ec908060ff861b1ec208044dc81ff1c7226d405980af015a0244047809310f21b847b389950d0e354433685dd01aa05644a680a30122023c488809307420f3474b832309021fe4750864b10223d0420f8db29ec338e44da867f0fea38e43b489b49e8f1a043fc4f458cfe13342ed4ee5815e02b4035815902ae031c0824d41873235041ca4c298e261c6c13d873297d3192c3fa852f0eba1d4a5d2c79108a6204a49ac0e306b117663b587f70b070afc3d9455784560dba187c4c70e2507fe0ff89b110863d1a100c83b1e8907fe4c48e39136a253405980af014602440478911012607fc30b86e10d0e1a8c34c89b91aa219b42e385dd01c2176c72687f512b2192c40888150aae160a0ffc9890ba63dd45d28c29133a023c04880931dca07fc49a89b91c7226d41008e97061e1fdc3fc87690d021762187ce39136a3a84071808f0122024c6a8894d0146244420f84171332196c32b8179061e3dc43f9875f0ed217744d68b911b8a152c7b1430f8c9220445df877f135a1d542a58f60840338e44da808f0122024c6a887d70ba62fa43fb87f5033219fc10086bb1eb63dcc18742018c92080432d4935907624d2100c7c9066e31220ffce39136a171c33686490bba038c4c885db1c9a1fd426384cd09920b1c38d8ba3043208c44c6804f04ce08040ff87c09dcb38e44da894d01460244047891101261a1c35186991dca26e249ace39136a253405980af014602440478911012624d43728f450c2e1a1c34c89b9133a3b966a8866d0b8e177407085db1c9a1fd44ac864b102220542668583858e06dc2c18ee49eeb38e44da80b3015e0244047809308223dd42088c2913121f5c71c89b50ba602cc0578091011e024c7bc8f7b1c9a1fe46a886810cfe1a643708617133a17644c88be98c9201bc3af89ad0cae152c2738be88bb3253405189110bb22d8a7bdc4111c721fdc4da4f7993120e841d983b5075a26444c68995046212143ea833519ce320a7bac6e50d3239346a84c298eba38e44da80b3015e0244047809318521b9434c8f4d1aa130a63ae8c291ee93d6e3e88f5a9eef0d0c4734f7590763d6a5d2c98907420ecc1da8991131a08c45d24c2998523dc67b98e39136a1aec3fa86810cda19fc187cf71061d3dce2be85890f613dc60df83e8861f253405189110d2e23d447d8a7b10b20c3c3c887b29edf152c32b4f6d8f561d527b5c6ed0e893da639187290de2091a7b3c0b3015e3d9634c86e09ec707cc4734f618556239a5c1c36d018e320a5b1c3b31706038c5b14d738b8e35ca7aec1db0d8d130e26184f89ea3033432d4cef900212144044c1d873e09cc1cc4b898eba2b42324c6fb012201b437b82af135a3d444da87c70f861bac0478093183a1e047ae89a9171226e441a8b5919de306c400880510523a5c4cc86ad0eba10442238bfd1aa21d0c3e0864907dd3d767a889b51c7321045efce391e8a2f7a7adcb2713713d560bc840c9ea33d747a889a11eaa179c25f87c30126394c27c86029ea33d4406a8f550122023c049806f0dee1be42a786571eb53d463e18f551eba180c26186070bd22684048808f01261bec47380cd0cb63d446a84f5f816202bc05680910742053c088899504ae0eac1d3898d172a26427aec08f0122024c7aa806f0dee1be42a786571aa21bec473806d055e1f1c3e18f511342183c30889a909f2199c30687f9018e033420885ed081a1c244cc836f18063a5a7a8c66d1ea13ad61928eb49eb739146a84f59823a18327abc7c70f860efc1cc4f5597be3d447a9c091011e024c35686a31aa2199c4d44f5197021bdc4d64f4f9e9e26d25c4c6f7135a1e0403780930df2153c5c44f4f907e20027a6c66d0fe92e265c488109e9705e432f4f498cee2e025c5c0b1015e2e2a7a3c61912693d163518e389e87129c232844497fb0c8c1928bfd13293abe1938eae9e83114c3c888169e7f195c6a84f3d81f617a279dc7bd06a9324605880af19213ce63b884db0ea616742624f3788be3cd40cf8a689e6b0edc1b54f3393fa28746278a16927b24f41cd4f3180460402794c2ab0eb13c861b68369034e3c82792c33706d210b6216842f00f93c8e19c86fb06da0da438a8719034e15cc790c2db00f93c6e1a1834512a93c66154840706121d525a7c2e5169d3c5e3fa87f90ed2106c5c84f0f885205c40d445d9899217641ac8353058a07e41948a6e9e1b1bec38d4f0b8d5e3c260ba865a9e07184c2f34db78b9a36da780c5ed0e220dba77ac417083a115c4518b909b17362c36286c70b4e064453e4ef188de20aa774c8ed0cf6))) (q (ReplayFast.packedGroup 6 0x1d7c3b4876b1d9626b256fc43b1bee396212ec25d136a097c4dc8789136a097c4dc8261136a26e472c8f79102109860ff89a90eba3d4c6d589ac84bf2f34568425d93622b7c0da875d007a1924049806f0ebe26b412e877f0eaa1d4c52f854d1ece2c4a12ec1ff135216cc01e84c7036a140c285876b0ed2028c488825f17a61fcc33e867704ba32e442b8a7b0f6e2274459887d10ba3dfc18a83b11bc209841a883590652039a12fc1b50ed61da40ff89a90b661edc65681ff135216cc01e84c70a061614274850b129a028c048808f1222024c65c8b9114f62274459885d1efe319c74d83150d1a06f41d88de104be35441c38989132a04645714f7f86220b8c02883b3129a244427587250f7a1bc411088491efb035c1aa4adf83fe26a40da894d014624444dc8cad0b661da43b58f2715be2e443488c671ec72d3c7b14f798c92024404989b90f563d7e3aa8f790ea52f360ff8bcd135100f60ff89a90c9200f43898bcd8b662f327a9c75d0ede3d4a3c2c46b0f0a32463e9833d08ea0e5a624c3350faa04641dd839a97f71f5408c83c11a812ade324806d00d61c6c2f385ed046a185412dc02101fd00f6048808f012631244d8872d1e0626344d08ab71d2e3d7c01e80930122023c74b832303fe26a42d9825b179b1d740da89b50ede2f144d6425b812602440478e971342192438d821917ae096a01ec7cd00792ade781898d0f9a024455b8995066a0ef45fd8dfd0456094449e8bcd06d60ef419a8c05191226e43c48f7c956f192411f8c9113120ea40278ab7136a06d43ae8f778e363d8610c826699230f5475589b90f12204c5338c909bfb0cd46418b83004224f2648c4471922266201ec98d012602440478e971ebe07fc4ca8dfd01c6013c0998107180a0f0c428803d13313d7e1d18f7e9ea706d44da4c4998921d7460989b50ebe26b43b5876903fe26a42d984fb182626d432480b1015e0244036871b1d9626e43e88f530eaa0824156846511e60fe419b849f04f625827a9c6490e3608643eb80b1015e0244047806d00d6024c3998c2904623a5c7a1881d093e10442228bcf1b662652765c1ff13521924048808f0126203456f86870d16354432b8f791ed92b7e0ff89a91e4e2534051891118a21b2c4088a7b006a2b7a609c09101262b4472c87ab1825396656889b903fe26a4048808f00d6024c03789ad177e1a2c3438d510cb6195c404854f0856008c0bd4c4983fe26a42d981b50f6226d43bf8bc918271924048806d0ede1d546fb871b041210ac1564bfd8c3e14b25d7c83508562e2a12dc25b13112e6620b87fa90ab038c1d28352836b06d45d789a084b70f6c12d4785888a127a12dc6211dc906d612d89b118e2096c4d881b510aa1cb43c248558126024404781b504b626c45cc8e9700d603fc0118f7710a92e6639680b1015a2e6242ac25b13620d6e3248d2084b707fc4d48091011e01ac0498c491d2e096c6638d5106b603fc06d80cb0fee3c74208899915161024343844708ca20544dc435b86b607fc4d4825b1312024c048808f18923a5c1d98cad036a02c405780a312221fd43fb8f1d0cf6104420e899914f6127c7c6844717fa11944ca83831372042c72c881286b706d41df81ff04b6024c048808f18923a5c4c489a9198e35442f684e316b60d6c0da899510aa048457189b91eee3d4c3fb8999083a3c9c7c84855811e0244049825b1312312474b83b30646023c048809303fe26a46638d510fee3c742088999068a21540838c131865096e0da83d706b606d412d822511ce03bc7af8219012602440478c491d2e02bc056814f02223e2c4ca425b812602440478c491d2e0d6c0ff89a9036a253405880ad0146096c06a80ef11ce0f5c14582810e5e08dc125899d132a16cc19183a70f620d4c1c28381082e3b2a12dc1b507ae02bc056825a989306d4118835b174e1fdc2088c4886b707fc4d481b50c9202c4056809100d6008c01284dd0bce17b46c78615133a03fc11885b30f621e244dc87d10f92305c1ad8f609eef3c744cc83451eed2e661188b989ea706d43fb8f1d08222b744c84c4987960da23c2c62d07ba32da0dac98d03fe26a40518911036a26c46248995047e0eac3c28f530e4e1ca43fb87f50f7a37b433d867d070a0e0453d81bb1cb21f444dc4f5383fe26a46248995075608fc4a680a312221f444dc87f510c21fdc33d867d1bda29ec72c88111026114c74d4e59929a028c3cf8e589bdb0b0c15f82648f0b06d44d881ff135226346248995075608fc3248091011e024c3fb87f50f92199c1908d510702111c3c289ad0dda2ed439289b90efe3d4c41747858c921f243c2864900da0d141a1833711ce08d46f64c498faa19243e48091011e024c19e833513323c7474b47859332312420b865f1f4226420dac98d159226747da898903fe26a42d98bb90f620c44189877f03fe26a44a680a312221e243c589b90f0a1f2c41c81b49f6f1f2c41c87e69f6b2b244ce81ff135216cc7d98d6f13713ece3e588391aad3ec623583969a2f130468b4faf886220227d6c46519213eae08c88889f530aac3aa4fa7993e12a27a1c0b1015e01b40358f4309513e9612583969f4700840824fa18c92152c61f4f9f88ca20a25d7c1ff175d3e7619287409f3710ec7ccc83510093e5e19183849f2b11ac5be4f938856) (q (ReplayFast.packedGroup 6 0xb0c2528cb9106a22f432b89b908461a1c68441478126024404780b31d2e2654191803d133a174c057835506a22f5c06a8411131220146fb83d71dca20d44d68cd513721e0c0a3881282a301b44da808f0122024c01e899d0e5e02cc74b80b1015a05421adc4111bed01ae01e899d0e5e01b44da80930122023c0598e97016202b4035899502a30efc5c2828b051226e410c82370f122ed439289ad1d8e3d4c5e3406b807a267439780930122023c0598e970c9202c4056806b04320a2c38c83d7098e31144c4406b8126024404780b31d2e0c8c01e899d016202bc035835506a2262406a841107ae3354629849e80db07fc4d4803d133a1cbc0498091011e02cc74b80b1015e02b40da86770eba01b40a8899506460d6c4c483d705160a2410c823706aa03545418cd486b7024c048808f01663a5c0718bd70bc60864263871c82a3024c048808f01663a5c6018999171a3e32036c1ff135219dc0498091011e02cc74b8c0313322e345c7406b8126024404780b31d2e15545eb4067843234ea015c0930122023c0598e97076209643eb81ff13522534051891100ce26e43d5802b0f12266403589b5085630fc6fb8809134226b43ae835b0dda2efc5da87b11f1e1d0c188869100da0c4c693406d8126024404780b31d2e07fc4d4894d01462444072867918ee38142578d9880d719240da89910eba26b47af881080cf019c01e899d0126024404780b31d2e0ec412c87d7016202bc056806b132a0f7c11f8323070a0e04083844700da26d441a84a508220d4c06a861f02a101b601e80930122023c0598e97076207fc4d4806700d62654191823f070a0e040dd880d129a028c48881b50ed601b43b488c517aa1ca43778cad00d229ec46c88c109de022c22d406b807a26740498091011e02cc74b83b103fe26a412c8649014601ac488846b0fa60f044c48785136a06d44c8876b195a01b43ae8769135a2664432833d156e124c4268407055609441cf8c3311ce05f427984d712d92ade01e899d0126024404780b31d2e0ec412c894d12222e2c41484110efe3a243bd884f0dde1c8c2568b631342138c55b47858fa611ac0488093106a20044148f530f5101b60498091011e02cc74b8325007a26740ff89a9082e38bc1a989a101aa383a033c259016602c4057809100da01ac0338251176e304c4ca8b850f09304e5db80930122023c0598e970762253405880af015a028c036806b122208fc19183850702041c22381bb093e129c208883506a60d444da844501aa02dc10f821b036a0f840a78769118a26245ea88990dde29ba5dbc0b303fe09643eb89b900561e244cc8c3903fe02c4057849f19a2129a033c1f31882019c265cc3f1341019e0ff89a9131200f40498091011e02cc74b83b1129a028c48880e318ee132c2568bb700ce0a44711878b1ba92ede0498091011e02cc74b80e3007a07fc4d4894d0146244426788cb11a237144248b87065219e41aa821f00d1132e0498091011e02cc74b83b103fe26a40718c77098e2fe44d68f53182626d433b84cb176e2e1a63bc0930122023c0598e9703fe26a44a680a31222177c2f187bf0cea19e46e88354988302cc01e899d187e2f4630f8ee4816702cc5e8898c816702cc1d0803d133a02c405682310e5e0a2a5e8cc41136202cc01e899d07560ed44ca89890c3e2f42620c0b3175f0e845d1c03d17b626722fbc3cf17b502ce01e899d015e02b4059872f131a17dc61f89a11f3626d45d78995047e2e8c4c4861f079a055c7d681071d7226625d1c1b50ed61da40ff89a90cee132c3bd8bd50f761bbc5d185dc899706d43b581ff135219dc4a680a312221e2c3c687ad0d8a1b340d981dd09952ebe0ff89a9016202bc1db846b170a127c03a89b4974f0edc7d845f7807a2674397898d13721e242fb8bd50e4a265411b8335076e1f5461c83968bef26e43c486ed102226b47a98f78816700f44ce86490166135c5d387c90faa1f444ca89b90bee3b244c6823f176a26b43e88bae8bef07fc4d48091011e024c7a989ad18ca1e245df8c210d0e3cfa059c03d133a192405980ad0bed30fe01e8d91133930162268d36979b047449e4bc981aa0daa2fbc52d0a4e17dc2798c3e975f3de47ad435b8eba3d4c5e487b284c300841158c8284bf1eec5ea425d81aa178a037c3430f9100f601e84fb00da01bc12e826109ce097c7a9870b0efa20fc6d4425f84ba097c4d689911e9d097e130825f0c92024403680930f560d6c3aa821511ce0d14156435b86b60972130cbcd007a097c12e80910126098441f89b5036a1d7c4d687ab14bd09860ff89a904ba16cc01e84c70a161f346e9837b1882262212fc25d007a19243e5825f0046009425e87c910723014036806f04c231dc7a9877d1f362ebc1a34c778c922b443ac89b5135a26463af81b484c3024403682ad18ee2e2a12fc25d0f9620e401e84fb00d601bc273825f04c226443858ad11e861f942f480cb1f05264601e806f09f636a427342618c922f0212fc8390f960f3c5a48ba70fd21794387836c84bb00f4324825d1322098412f84dd174e2f0212fc1ff1352097c4da8261007a131c27d8091011e024c03789a109ce19dc25e85db0b8e354456fc6ad0cad097e12f82619372098456f89b896271a2c33386c495bf07fc4d4825d132216cc56f89b5036a) (ReplayFast.packedGroup 6 0x19667fd809d013e29ac23f86ab0cb140362c58808a0173c84804c3b706d10ac619f802509ce3a941584659813a009401087d50cb205ec03c84e7200f147428886028563085c03d82b0a00b0f34768500186de3ac40804ffb8d5640047fd86570b2a3be2688cd111395400e12a8216a0031c3c7fd8ee109c6139420183f702e201f416e831d0e653fee3558ffa9fff19dc2ed4ffd828e1e942d04ffb8e1e1bec1a1809f004a36cc32b865b0a76100c27382170e5e09527fcc31d05b93fde4ff8a07190e28127fac9f313f227d47a489ee9fe70afc66d4eb782e2069c2064dc19d6e1f042298dc09d9f0a8c7f98ecf00f93fce3e185430ee21d4a5e3c42d178d3fc60e781c9081d3fbe03c807b08893fb60ac8ccb00b93fae224844b14c13fa611883cb06e13f9e20b8a1c9fcb1824303859b09853f8e11e87970e493f8635286a11f4300747d04fdf9dc2319432f4fdd89a6149c2b484c4990301f47908c809fb715bc2df4fd9813602743d44fd786661f027eac7c906720cec0254fd38f8e0db27e8c22515493f3e30a8f3c9f9b08b41b84fcb822e2ada6acc8ad0629117604688c708b9057e0af8d589f931adc35a803c9f8f32b47508dea9f833f042074fc582323f0e1e083949f830bfc1cf4fbf882e2f925d7c611175d3ef602d82809a6304646d183c51a623eee12683949f730c6c1404fb5803e13dc7a1493188fa24c27d8c45f08113eb62df86e89f43006c00f89089f230c741584f8f88d201b419a83b708ce2adc1cd4f8d913621927c5c7a1105d3e0e19a83b913693dfe03e84e50bcd3de603c81a30b7e1b827b3c3b5009e04ca617c3b5185d3d7e168831e9eb7189c2f44f5384560db27a7c23300561c6a7a1cd310c193cfe27a86049e7311d44174c138d3e304a794c33b06722422792c2f9063d360e1e08850990303dc1b54af78c620cd43ea8c490232360c6408af700d93c8e33686509e4310e421b807c9e2b196c32b81710a8601f277cc7cd0c26180a77ac43315613b9616682b09d97089438c4ec784460da2706c71f0f812f7e7198bdf1d1611447518e0d18ce3c5a5efce331d46205440c869518ce29845ef8f169d8b01642924eb9854e0072752c24b0e653a6e58888089d33118400e4e7d8852109c03e4e7986462b0221ac809086a10cc03e4cfd813a33f272ec45f072d396614f8406805700ac7904e4f80563c9271ec02b1e452b5e0158ad6802b00ac00a444180561102178c02b05e12c460158b109c5300ac7274e2780563be2711c02b1c790e76015839c8f3300ac3cc4d2b805634aa00ec02b0039006e015801a803f00ac00f4d31805634c2540c02b15012dc60158b708b1700ac2c54aaf80562aba02cc02b00b1016e015805a80fb00ac03e477580561dd2542c02b1509379616384209bab17242e58a649ba30f146c14dab8056007c73c4da981ae0d4a607c687181d36664148989073d35962b985ec9a8f00ac1188ec90e3215cc7904d3b847e2812216c02b085934b616d82d906e1349e301860d0c3e048268cc02b00fa339e29f865699ab00ac00f8e7c99a3166432b4c83818e048238bc1d30e2d169e27685a70a1131de3ac875306060ab262ac02b003a006c00f88ea98a70c041564c4d805620fc6a34c4187b2332a61fc7cb18a9154604f82a90aa130ce2ca84c10a9930660128547055d304e015854300fa05ac32d4bd9823a0e7a564c1c915912f463af89f4978f05c42064bb785461d525d7c4f50c052e8e1d689e8971f16ac3d84b8b8dda1d0a17ac2e910fe2e420dcc6510c9606e417a4b858b7e1b7a5bcc08513d52dde1268b7c96c718746944b4d8c32180a5a5ce2913f52c0e4f5832b13d12b26066817a932300ac4158991104d2ade015801b1cb92a6e54d8a2f0cda28e2551c113020a0562541c657137316342b485c0936b09341cb49b183a226224d6c47b133926a635a89a18f42209a4cec7a31051266618487a8932b00ac00e801f003625124c8c1cf1545263602b828a93130c1c01e4979823e181a01ec02b0079253601586b71a62007400d8edb0092011c1cf491195361fd231fc3490c7d04f612c813c8c932034324406186920182265c6fd0995239e3e18d2c82a30d040a847a78056067c03e47a58f4a027c3d348bd8b8e389a43acd5310e921363de8e988f0b107c77a463f84b218fa09ec80d027919261a4863e8aab00bc6e84061901a018229cc0411b31132e29c8f3885770c944bc40a7814e3062101c7c716f107fe2cf8d18836b02ac5bb41518faa339a0a3c6ff1e51005e3ea801681670efc78a40b1867a3b12057c2bb040502b637c8d6481470bfc5a5409384123132048c0cd1d49023e294858f0a5901b60158b4c807b00746f2402b805626c45d780930122023c0598e97007a267401589b115922684395864901460f0c1ed899513120c8c03689b5036a1d745ec871480db00ac4d8806d007a2674395883f18da266405687cb160502b605981ff0109028e0158ba3136101b601e899d005626c4035c3d917b500ae265803d133a024c048808f01663a5c2e9802b07420ecc5e88988805707fc4d4803d133a00ac4c6872f00da26d40498091011e02cc74b8649016202bc05680a3122201ac33186750cf235440a889950646051c10c828b050a1c5438c83d7046e3d4c2638c6513120e045b184470822)))) (q (q (ReplayFast.packedGroup 6 0x2402865c5490d36195a85dc8231d720b3485d48238eaa262441187aa8d63196c32f86b118c943261f990c787da06dc0b350c389d62992160c7b705821ec285bc3f307de0bac14b50a3a1461acc32d81c9013a42dc27184f915c5428e3e890b72146138c2728703002a1f2435690c29c973a8c3fb87f907e60fb42b3844b10ae392a862cc1706820efc4c050c394da196c4178e9901a226243d18733003a2adc8058941068d428e00a87d1214529c60d08a7084e309c424f50a38d5a428a7ffc01d1d8226547ff8026a1832c6452650bf94ee290a5f9c1a717e542f60789056a177025c15650b9894212941eb8ca4a16f1ab43e88657200e417a85ac32b141142ce2a1900c818f031c023417b82f63ae42cf865ca1631d4c1818758a15f0e9c1d989be8403007410050ad8492085a855ca552153423c1f4417581361eac0ba50a3905e428c32b5091a122285a853c22d06d1429634c8602a147166463250a1943a29544fd909f882e0fca84ec609018e344a6d7c6ff1d721d520bac16b02ea36bc03e50938faa424c3e4811d0dfe011a84dc657212a197a6d7cdaf012931ce74c836e960731cc581509987320e5c023824f156d425e2268a00a12b073474c50938faa1822848c44d140d423e50d844d1415423650d8a4d1bb2282a322c32b089a32345338d6b0902191440c841b10d200fc53e508b803605ea844cca50949421e1e7836aa10b1f3c3e4508385461d62840c0910c0941fe3568c1ea0770cdc81d507d8ebe281a83dc7cb10722d2283cca19180627da83bc3ab151141d63e48cf906760252839c83f16e141c650f8bd3145d412e829904b0fe941be355801ca0ab1f1419c833b1a25414e601903d970227d2813c3b92071402e7908fe8904b0cd48054823842e025a410ca11146e19244f74659906a2dc2201c1cf039602541a080d2880320fc1bb43f7907e374a0ffc6ab003d0056223865907ee0054381902103fe13748138401080640c404c904e880710048108a8b1e2a02641518f6c8803100441288230eaa0ffc3e444019e2a196c15184010eaa208447941ff87ee1c0c81080150cb2111c201903d03a640c40ff84d719dd07fe81e81d3002a0fdc381902108061964223905f03fd40f620183f7002a19642238f6f15160fa4484503b885a0dba0ffc1ff0b3e007c827440388ca00520ffc7570806197a00ad03d09ba196481383f70e06408438784e5002a07fc223903b209f006c677503ba07a409c1fb87030cb21c3c26e84e50d5a005681084470cb6195c81d815b02f6152447581a110122514827847f002a405c74b504fa076011c0258ae2a07b0fdc38190210cb2413c0ff81d30036007c34384470d5a40f2827c3f70e06408432c8f6f203a14742889025207640fe0238604a07730d400d501da0be139c03d8c7699df2cd44844aad92aa241480788f887ef19643878aad07ee40742238cef207540f640a8908a07740f45f543f7813e0c0417d8c651e96197c04b83f702e2136c82950318036165c7a54cef8d5a2fae545903b0cad2ab6677904f09ca137482a901d0e1e1964223903f08fe025c5f590310d0e2ab2831ca19149629447df89f6a063196482a901d206240fe80e90630e061f5481f4beb9e420cec5f55031a06211fa831c7d520c5005619a83b7002a0da2836ca4d1416313c4f2506b8ff219dc5f28a30a0d3293c52a8a2b190e2922833c60d0c061884048504fa0aa4074827847f013e319422390670cad416e50e905b14a9419e3438699102a41868308a54a0cb0dc474c865ea0c3293c51b8f4914913cce79989d6a09f1f5482a901d0cb2418c8304aad955a3f9e5268bbf14a92ab6827905d155a20547f3501f9432294c80f89e2a0c71a1c23384470d56007c00d8c55132a3e3c4808417209d41863818659207d417e2b584bd09cd41764098a1d20b7293c7df89faa0ab196438187d120a941665218a05201e277a82bcf2106dd4156356903ea0a70b7403e50519436295432489f8a09f1fdc40a9048a09b0cd45c1839a8007000c48b504b8ebe285a824c75f149d407604e8c652039411e80a904120861924822ca17141e321c50a504393da27cc64389f4a083021450e4acd959a249a81fc7c90cb6195c068903aa07b1a1c35588151f4140ee63284bd013140e619a836ca06f28341d389faa06b1aac3ea801f0036344a819ce991fbd40c604f8c650cad310e3e78c42a05f1f643e4502d866a2d827fdc1a115913a660648ffa99e303340488ffb02b119666788659204e3a62814c22705b933c632c9027003a0c0418486fb0e1e1d546328fdf0cae33c40ad81a1101201b400e83010df6085c19c8321088e1ab4343902920570fa452a5029902a28745a089faa04f074c812c1cb0cb5408e1528216a0430c241808754a03f04f44fb4cf199e240760e981cb0cb933c60108cf0a0370cfc80580fd044e01f27fdc19f02f519667fd8659013a027c23f86fb20330cfc7c34f91867e1ccc7528f91077e0e6c02d813b028a17a280ac08514353e4619f87331d4a0efc10b8f910501196632c8ffb013a008435886571dc216540bd819f2029405e1928b40a02b1bec2f48ae31782185419f8b7e8cb33fec04f809d004a196429d85950b2e139c28e8c1f1b4a11fa809c75f0f65404652689e51416403e3c08d3b8dda2f52535cd3b13bd) (q (ReplayFast.packedGroup 6 0x109c78a50cf84960e5c13d8216a0df101c152906ea003037c86780150e060d0c38790e121be43b439e88f121de1aac80050ef84921aac01e50ed8cae196c2b5817100f9437e1a190dea1c30d0c39984e121da1cf4870865ea1db0d0c870865aa19f037c5f586870e7a3d2c48286ad219d43ae3e490e9868a439a219c0df1e2a10cc40450e7964e242214fc29f042d439673c8a0c978709b418546f397ca2e043af81990f661d143a382bf0de62f0a871c42900f943860b8807d21bf109c72c50dd8556103a86dc0910c11436619b84252009435e272903aa19f2efc48450a5a0c2195a811c67714614006811801c9d870cdc21290009d1b32d43994da98ea642c43d54adb818e24f2322c7890e51037e74684e501be1cac396870315b63b0c32286131fbe17a2322c6130bd201c46d4865b0d0e13e43e690cf214a191484e50d5a0da29527efd09b1fbe3194868c09d1d313b0e74684e501be1c3c1e78f211d860da25eed0b100e22f72746c0df0e1e1c0c8688e8ca1a711347fb50d180f21cac82f8703188e348256dc0df002a1f2c41c8ada988f197c4788c46a19b041c30250bd9806428e4fd81758f1205d2845c7d120fe32a4819c59d09f105ee19d894e81bf428c0bd80df101240cc845904514a6292c82f8dad0cad422e85180df1002202482290330e06417c27380790876124c24c908b14bb1e2452e508b8822287451b89fb064a3c4432f909b0cae23c44e88ac921aa054c830c5f30f9105ee85180df101240cc381817b208b13942c545398a721c9a819c4e10b15146e50b89e1038e281a158c09f04a109fe3138f3c840300f455b839481bf080406f90a3002a0ac428d9061206609fc82d901d8f1242344098ff7089a411213fd033108a1394790873304fe40747ef5033a0663b52830c51b20be424c830908b21771a1c63950938d32195a845d05f0cad31ce6848bbf142d146e3978fbd0f12146c5a38c73010a3cca28dc51b0a22147434c86e10c0a07b4803cac90cb531ce288851d0e1e401c3e2865b1ff631ca7deca4f13ce3e468078a0c8563037c851870f0e0600543ea8fbd0e660ac41df81511c960bb47c84ff39e3a27ea158c7330faa0efc0a88e4b05da0ac27dec7d50e1e1cbc27090070d0e1a644128ee9964e410275cc75f139536be3af8be517021e0c3d987b10332157c7f94cef942e19244fa40cd819a011a57dca1b142a19dc508420181be027463288f082eb192475c40dfa146080406f8703002a131c0ba873302f60964272807109f2433c7de884504fe422c3e483212126196c3438cef0676033c00d8b4505be0c6c0f884a1030a0e8431c8ee90efe1d5457d80a50f120a3450e8a5513f6105c6f34cef8d0e096467783471b5e00743bf82df1dd142865338a089dd320444db8947143a295452489fb14563ba46015093833a311a845d01d0cb617cc2f481a300fa347418e83d70941407674c8739194909fe485827f09493ef68678fbd0d32196a677ccf919de3ca27dece991da93b8620b8eb994ce27a2411c0f90bd117fe07c8f5a82eb1c0c0ba80718a9201c20bac0150e061c3c85180df04021cbc75c884509c205d4288851d10461a1c2ff87c50c122dfc0898047067219166d78be1208117fe3e485ff0c8a006c858865501a60a7403e90bd01d6068c1ef890a853b0a746b6c31905b91916322890911d6253c47c8955038f0cac1d58d6c82eb027404d81750f562ca425281c70cb53ae634c8eb899df23ac4aa844d19dd3ae68658823a146138486785110a3a1c3c381865b200e18143e280cd008e191675c88228403037c851870f0e060054322873302f60efc2728fbd108a242c250831b063a01f453881e31dc208027dec733219643447de8e4b067e3a9475c82169c97011c02489408073152401c4da982ea3a6268dc33507720da2322d0a30e1e1474288872f09c220946ae9092859b0b4c22240dfa176428c3878703098e4334399817b09ca407432286871a361a1c79084110c72029486985e901be1d5414682cd00fa06146d48789128e40dc6f3cb03143a29544fd8a0d2142392c05c83529b53422c581881115f6379c50e8a55141a428405c8e4a81bf1a1c58187350c721dfc2cf90cf0c2a1eac4c4805b05be0c6c14083a110222bec6f38a1d14aa29244fd8a0d13a2316c06f8ab31b5221fc48e8e4aa1a72c0c20880d5034e111416687550efe379c845c811206d379e408835313f5191679082590822195c32d854902b605d40d08e99211611142f482df06360ad416687550c2a1dfc4c4805b05020e845818afb014a379c3fc8645102228745248a2b1dd33ba47344de79436295484783ee8c8b1fdc3fc856721a6204c0df86450cfa1a3c5c88ebb1bce319a322ca150c8a2812869ca1d14923ba435e87b6a03b432c27c86990c1e3fea0bdd05f09ce40743a98759216201e4010817b013a1eaa866d0a30a3a144486990cca1ab068462350d38d323fee32d8ffb0c09433e04e81750d5e196a85dd0a30e06005485d90cd0e66434c7c350cd8822138c39784e11e42208404290511dc6285285dd0a30e1e1c0c00a90cd0e66433c7f790cb21a23ef485d90d38f8a431619f90c49f7b0efc00d824d01660c6c0888fbca1a3432c34f81750cb5433e79090270ad6426a866c51d0a221a646d24d5d9aba0cfc1a088eb0c92) (ReplayFast.packedGroup 6 0xb44231846104aa0a7c55684f1003d297674680fe86c742942f340ff80721c2c38080ff0e5e36cc1b14909884e0b3c20343638f4a3ef41a7878906c61df42b68a5c86c701ec21382d5059e101c06f834302ee42e207fc0390e0236cc1b180fe8afb1a1c7158a5286c71a1c7f383e116ae0d8a07fc03901fe1df42b6865681ff109c01c82cf05a20b5403b87330e1615f42f685e701fe0f5c313814b108a12a22bec73300721d7413a8909128626cc52a8a4d13f2282c3c483230f6220441f48ac10afa06fc6ea8a76921300e416782d507c20d8c39984270f12195c32d8d2902ee30e42038bc30f8a1834301861b16fd0d8e1b189fa8e970cf47d84655943e19dc51143f98a5e1d2a01ccf9300710b461a28f5480730b4437b8909007236a42a583f9088e40840e9801d209d0fe601c8da90a9619542a18fff07f24382484c01505a2399c37b8a8b121208a478a4909802a0bd404c80970f561d541518f1485eb152c26287530b3a36a2168c2d114aa0bd437c86fb1212293c37690491a0a14bc7a542f587c20d8c4fd80150e3608c44f38a4f0f021bb48248947136e2e045f28d050e8a3acc39281990ab20bd21b1ca4f0f021bb48248947136e2e045f28ea11a0a1d140cc8559197222ac1748a7685a32da45ab82d1002a1c6c3c48c3904621ccc1158337151613c411987890cb6195c0b8817700fa14fc47c8905012e1bb41578bd5080e25541b1820099cf13cc26242d185a22da65ab8a8b129f1bec37c87c32062012c30642d18f122d5c61c82d10e5e00544a7871b045e09e4136865b068a0d0c3e287a502e205dc202807d0616339c877494f85a200547698b690e360894545894f1e27196c32b81710a7e01f2769c2d116d243b410c82251da6103c203817902e2104403e8ce7120324047258f129da72a2c769865aa1e313a45fc50ef81323b5a769c17100fa0abc67380969b9f2fe45264b6985a20054117871a8e8f26544a2854516d116de3af87470a5e195a168c789069e0b4428f8b571515147e37d86f90f8e1f0c3759031009223e41cf8bd51da50b465ab834f002a0b440bb871b12c240ec1a1840e85a343b400a873305a208d41a1802112c2101c20781a100fa373c2088235040e258439987a50b6e00741858497092a147c8774dcf8bda373c2f350efa1de36cc80850efa0d62f9452142d192c21e243d282d105ae08a485ccc39080e0d1419e8253061613c400f8cd521723b6a278c4f1013143b600a871aa1d7109c108829e9ffb1b7c24c86e08b6f16dc29d84f51ff9147e372851f0dc540ee4b0903b046943a61e68c809b57006c6d54f1b867a3c6a873c60d022e18da871cd290c193b5e00f8ab71dad3f0e22f8fc2a1bf10743fc50dd8faa3d6483250b9989e2412102c21b064e08ec102506f8a8a007a832c7c32062183281fd0310f9140ee16b840aa0631be437d8046a05f007c0bb8660a04728ac7348a489ff31f343064e5997ca281a680ca2f0b66287a5a6c7cd16992fae4ed823f14011ac681d833705962faa25fce7d080d09ce025903e83ff12943f0849e81bf39f4205401581be008c25e84bf04e607fc00a865687f718b479e41ff9012200432f88f1205e0fec577401581be12f425f843304e600540ff90230d661ac40118d0100f212f43e580250e1e3fe4818883907863962818d065068d408e0ff80df097a12fc2198273002a400c04d9023097a1c3c26b84db206241961e78f2120c940c63969046a047400c25e802309ae136c04f85bf0cbe210c6808e59033a1f9437450038d561abc00f4f758f9e3dd254ec3370f9107fe06f84bd0cbe05c44788a9d03fd4006502867714013db68118a429dcf101c17b84a0953b1c3c26d8e7d153a01f272cca711a0135b63e2840684e7037c25e82730cad09c61df827116f934865939068862f0eac50042738d5a037c25e8317097e10cc00a8025004612f432f8d0100ee0acc0ce88f115de135c3d287330d56007c18d849f04e60c2a18bc6ad062d2fae21684069787211485c4a9d853635b218bc0df097a12fc21987a50cbe05c4478801509ae136c39986ab00fa007c18b8e7d05362f0c16e443391e201c4858801e81bf10cc06f8ee71cb2348432b865b17d643b454e8c6507fa0b5c04f87030e5a3db27fcc7030f91348606f84331cb23b9c39e865f07f61c0c6904f6d9886400a72ccee70866037c00a8f6d17d643b41a18e589edb1ab439e88f11ff21cf47a589051e962424381872d1ed93fe61a1906e9edb23e46218c4f12a93b9e77380df0e0643742b58e7c9dcf10cc06f801519823db45458f15012e0264151840715d23b9c3d54f6d8d5a005406f8cc108661c0c3958bdd20be1954204834518953c4e5e7895499830d0c66044338866400406f80150e061c3c03890df21ba15ac7fc43f9a1ba19547ff80710d0e0fe420782a3055201f40d390e71e2640c21fcc34507f2025c7b650dfa1be1ab4870c6871b5219548748408a1bf0d0c1558211042d437632f83fd0eb13fe603886ad1b5219547fc8fff868643727fcc68721d61f1420782a321c53c4e0e880d28867400406f8f1505461c3c21990df1ff110ce06f90011e2a0a8c38187550efe1c3c219865b02ee195c2a48a8b002a131c870840705ba0d0c19e82fd11f225543d5873317aa138c78987bb1ffd438680080df21bf))) (q (q (ReplayFast.packedGroup 6 0x36a379c72f09e2335c32b8d291ff6183431b87c3029e09f438d463f8f1218fc1f145b78a5e1d0a138c0ff00722c440b88270889727845ea8a0684e31e245c9881081ff13c41388a55089616dc07f8231066a0ee468d836308222f9452740ff81fe09c482d89fb089629543ea86f7143a13c478e875d05ea0faa2dbc44b04e203fc39986f30b6e279c52a8a1d14a6260c4a389b713f6021419283b1082e0d4c671882101ca03743fb8c030ed2175c6b38e468de72954527904920b61e0419a83b717ca10441b586ed0e8614bc84d444b84e2295407f8a1d09e2112c37986f712c608c41e5871b06c61dc4794900b0a96426a4b1ca5313f640dc39d46f394aa293c82487810dda416c11883cb0e8614bc5f284110afb426c1b8444b81fe09c450e8a0d0656294c52a8983128e26dc31c873313ce3ef41d587351512112c2248ea30afa1bcc3c58c6718b63c5c5248ce3146e1e16340867f17211bce11f83ab143a0cac1c28bd519861ca437784e9020e28744c18947136e1bcc5248c5b109204244e883cd0f091bce34c86170c0915f650e8a55141a279c1d58ea306562a242248947136e27ec85e84171e3a2acc47b8769043639046f34271958a258c1df89630faa2b142be86f706e609c43c480ff10262044223868702a23dbc8628975219e392a2bec96304e21e2407f857d0de6418a562c27112c603fc50c8649178627da4b1c2710f1203fc8508a188f0b13c430f87850c121f14015436384621bdc711871a84e309c44b18362822304440234997866a1c6c1b687c30df21bec56d49638f122c9c34386f39f1239d486e45b78dee3e221b1c27101fe13c41b184fb0e5e16dc379402b8e1a1dc401547858dee1c6c3c282330456152463b490181ee0dc23c2c6f705ea1c6c6d490550466150c64045b78b6e38943c48a67102620444ea895f1246264c2278eb30ef61e143fb87f50f623dcc20d855f1abd1e164c9892312be1bdc3ae876905ea1c6c119822b18ee25542a180b500fa06144328ebb109e1d1e37787228de7275c4fe851b0f122f543de87468b6f1e2483683e30f122c9c1f48a67140e257c491899320fa1bb45f28f731a090f8e4eb8a171a7627f21b1c27101fe13c439983630462378c37b871b0ee21e24408868716d2402a1b1c63906c60f8c846878914ce41f21f1d08d0c720d8c3c4901d0d321fdc1f48a6707c616dc5034363942e286c3af89fd141e265c4938789203a1aec5c08be51b6a36bc3d98bf7164e0fa45d28681057e3aea138c0ff04e21bdc1b184fb0e5e1e143798d5d01091bce397878910221a1c37945178c1a145c30346f389f61e1437b86f28f0b2c0c69c81750e8f258c4cb89d713fa1e245ea823f174a120440886ef0e521614562436381fe09c4399836309e21bdc3ea87c907d2111c862854b098a195c2fe80b320051cee78e8e3915651bce3ea85af8f920cfc1a08f6f11d50d8e399827101fe13c41b186f707d2111c847844d13d21e2420b8f1d10221d7434382f50e36195c32d8219044a08bc2a1890102de01f21b1c0ff160627f407f89eb074e1e24408868704e21bdc2788363142216bc38d8de30ee2196c36ec7a70bd916be10c873b06a90d8e07f878913d60e9c40984470902286c5d28811132e258c138863906c61d747b98bad03350d8e1d387330dee03fc27882f518521c6c10c822504fa09e45e7835517ae23ac20880d51382044c250849f02aa1b74422427181fe1e941b1872f0f0a16bc37982590f1209c44bf89b3145227e41d989cf002e291c2d982c10f6e38cc36b8f27191d09c607f87a506c61cbc3c285af0de60e843ea872f0f121e94278905d088e414c59381510d0e253c32b865b0e8e09c4694815b0eba1fcc190833f130218341f9871b0a8a0e3c08f828d04f20c2c76b4271888e307408f811d0cb62b24577819d04e139667a88f568de71e24409844710221a1c3978ee10de61d743a38e5914513b863ea87c7129e047460e4e599026114422788110d0e18e43a3897f13661ec47b985b303351d1e78e87f713ea0f8c2db46f38faa1f241a0833f0e5e13c438d8c29043208bc136827913020acc1ca830b023e1d1c76b8ab30a8a424c82145af8f1218e44938963132e286c5078a170ebe20443d8905d0b6616bc2d481bf0de60bac0cd47858c721e143c4908d1dc2299c72c4ed393da0e9c4ff4da593de0e9c50047858f12258c4cb8a1b141e285c4fe875f0f62204482e85b30b521154229819a86c71ccc8288cef06c60dcc3c280850c2e1a648788da49abb185c3ea86991b4a1f242798d5c8f0b33bc3af8789124e265c4eb89eb0dda1ec4408905d037e2f945c08fe30abe1e12100c095012e0edc1004ec3865641da746c0fd0bd9399e20b832507d938ae1d883b5137918fe53389d50c7e27a26f4ca9106a9341620c841b07c637a46af4bc3876e2ab25b4c7a70cb52ab619a87d514bb305c37c86fb0e0a2b6c7e949098faa437460b451b93ae0eac4fe44f18e1600521b1cf3306c627d44f48c4f13a50d8e28d879314ce18fc4ea42cf980627ea14fce7d0e9503fe01c80ff1c521dcc3b881711cfa3c5432f87510a92152c06f840d1df6111c2308343209d03fe01c870d01fe0a7c1db8afe853f03fc01c870d0e161c0452e872f066e0a7c3be80790ada3d2c1b18ec2853f109419b82cf1212) (ReplayFast.packedGroup 6 0x2ec60d0807c968320d46ba451f864a38845a044c38072147c5d884c319a226647534bef907604525d8c0390fa22ec24a7c83b1de1147e01c87d100720ab43d184c30a3e30d42788bef0dee1f244a787731bc60b2c1058a731e1202525f7cc550036335441d811510563b6c2238ec2976300e4261883b104d29be3b48a6e8a3f1cbc26186f709e200e46ac8f6f219613e428f494f9826195a28fcf6f0fa2424c306907f18261f2406780470c360cfc09044c3a1e632a487390ed0f52026c4cc84c30e661dfc27880390fa2145c0838f510a3e1f24190894f146a2794526901116323e2408c89f91c56273c5eb80e31761253e4a78f6d12eb195c3af9028929f438c4a787f5008e1d74279871b1a4e3e2411a494f8fea1d7438d822b2095130e8738ca90efe13c401c872f21da26643d4830705fa43cc3e884c30f92253c5238a29149a2fe42d984e90f6241fc306875d0c6e051406781190e362e541128346929f25d482e44c38fa21be44a784c321162fbc30650f39952439c87687a9013613c480e50ed99a232a2873c0390fa2439c65480390f461e84278811b8dee2f0c28b87c9156e072408d80470cc2082c3a6871aa1cf00e427887330dba32a43d187a1217700e43e88ed7209e3dbc27c90e721151b7636e8d59845e378a654c03921c232a41568d590e5e40426accca9055a29343c086ed143600e48708a0b0656291c4bf89430e6628a412c85b321da28d43e085c905821edc53b8cc31d8a0b8c6ac50298a5e340a654d0bb007243848148ca887c70f8c3c08a16a1df1f1c3828368a05302743e8851709ea3d446934ca9a17600e4870809f055a43b43e88c1b1952123424489750e6613c4814905c92eb3db432b875f0f0225d282ec7f50eba1c6c118904aa0531ccc01c86fb0e0a253c12b828100b6044c8148656855b00e415690ba92cb1bdc82e436387960d8a156c6f7013e15244b2875b055a08545e050eda1da42ee85d80389a071bb468150bb8fa232a485d904f08da145c76b50ed89e2027480e50e38fea1d7438d8233209525962a48964a1c31f4c235882e838b07140e78156a19f12cc2568722a19b11b42378994a18b0c7424f50bd8392196a85dc46d209e2ada85cc0910cb542ce3e88baea14b2a2c04a50a19d2e105c62a50218dee408482ec75501261c6a82dc6870d8941563e88ca886fb1c9c1be87c09edb3db45264f398fa63ce2829c47b1051413e35681cf03961984814c7d10a2e438a811c4771852025a4d6c7d31359407632d8e990bd910ce37e854b08653fee3e2836a9faf044c023410f8f1a1eb40878a609f7b426c2f64fb988260af462f4a85950a20127d8c9b90b82164c3a94fa593d60ecc4e04f558f7e17727a7c775101108b6116807c9e97168c3db4f4784923ee25cec3a717393cf615582169df7068c0d2836a99571f1465590549dc318ac79e4ec59b8a3f5c4244ec18686103273ac3010811396614d84069c831b440f78ec49c73007c7604e2580420402711c3450f91379e3ea83bf1b5f35740a88e4a9acf285419289f29abb0cfc7d240198faa0062695c33d08be346673e8b509753178c2ed80e5175134164fa8417142d339e04c854e8dbb196c32b85430db92546013867712a1323e5e385430eb12f1e19b8bc700f932060bc834515162c5c20786af0552006a614c6ff068634aa60ec7d5072d0a86150902897871bf42a58ce697271f540144b8b80363352220c44110111ffe34087fe96d33c842514b518812101c0b886f295b71fe40c886cc958b0edc19a87d509ea13cc7c78151213125b637e896c8de70a8c03e463f8086010439345b7883e3d1a138c4e9219907662c284b709dd0576279804a81ff01ec7a7403984e203fc2788b711082057437b876f00721c6c2db8b512081057613880ff16e2210452484f1149e1e040ae843b03b21cbc1e5823114560da42d987c70c7e1c6a0ecc27101fe05743798fbc82bb09c407f8a4f0f022dc44208a491306251c4db89fb158a2874820832504b21cbc51585b31b6a408c1608bf914ee13b41718315115a22bc6338a7b082a05740ec83ef037e1b2a562c27101fe293c3c08b711082292401c875d162205c44868fbd0e5e1ec42d98a2a8b6f2b146fb427189e203fc2db876f0dee1c6c1388adb16a3089411790b318ed2b6e27880ff0b6e1dbc37b871b15b62bbe21d8df695b71dbc37b896121661d62562c2d70ede1bdc11584410a8631da31fc75d0f6116de31f80ff0b6e1bce19a83b708760da438688088b6f18fc13880ff0b6e2dc4420872f0f120fa459384470d0e1bcc3ae865712eb14bc4b1cb8b1283290c6bb87b08de71cbc2788809087e10f468c86f304da3a9438d8e591c951bce80389408b6f18fc13880ff0de61d7459386870f1216dc67746f396e221041f48b27088e1a1c404843f087a124c68c8789010a054428f901911d518fe13880ff09e218fc379896316221de4805819f2176196a4b1c2310e361f1c1e58b508de718fc13880ff1f0a1d743c483e30f1231cc5338687140e16de37685b70cad18fe13880ff09e218fc39786f30eba2c443bc858b16e2210463983e90d0e111c4b185ed033e196a4b1c7890cb6195c0ce8d290f660c3424f83d70c6e4202379c0ff04e218fc40088090932210421f84932176202432d84f115921bcc2f385ed0c2a)) (q (ReplayFast.packedGroup 6 0x400c4ca895109ce300287dc3d9193643e683390f788be0f0c0a887cd10a240c462150f58a8a195a62ac08518a943ce26b8d8680df1bec0374e759cea1032876c11f156d32ce68981211965220e1a18882a1d717242f190d580d2234426750b78a5614a42b785c087bb0f7474350a58e5a0f4c1a3509f878e328272bce570c19423685c86069c831aac357801d1c8126d619e847113692be608c8af88e631cc43f34bdd8dee2f74846865ea12f39e4505508d82e238a231ac3db0c69422e80789e6a0eb01e403b877c9e7b1bdc19b822b1e7941be37b87710a862f72835c337085a393c1b5823301ee01f25e3c771178d40be38d80150e29317601e801f156e3b6c78d8c5c9d9b3b341574c0198021c4a7a9c6790d670774363447988f21aca43bcf53068a05e443b46b382ee3ffc04d86b3214a152c8174f538f460aa47a986fd0a961d6a825c4a905f6128a81fc62f12d105ee118872f0e3238f46a384d702f540d61958a04a05b43b43e0502384a240561188b829f770f147dd499d88da2672481c01b003e00744814fed8f0228c27f2c31d045e26320f3c63103ce1b8a7f1c4e100f93c8e07286790bb9218e07285dc8f371e6c4314f179d463c5a380c7cf0e01390635790349aa71aec030494d8fa225325ecc5c71e4526a63e889a896b30d045ec442f885e2d625bdc8411e3e2dec2c549719aa625c26c5cd531b1537ae6c28dea999f1be466743eb876e0faa6ccc7d31b311b5636a8e409fc30edc8454ee788c23b9a7dac34321d533c60e48cf09f2b18d47f6494d8d6a253209ec3490279090637882408403026410046b180f61ac27acc6ed1fc52bde1dd8af69ea71e8c811494f8d52253a102c6f104093d0e192909e9e6f1f447a14ebf8fa23ed2757c7c31fc924c63e889309c4f1f4c7ca4dd18faa37425ecc7d517b138261d88eae96b30cd479b448f891e2d626d0c83b1c4d329e1db902c98331a8c7f04bcd86723d4a5b1c09f18312ad625e8ca6931b0f5c4c64a918522133a4bac76f1c1109063c682410e4924263c58a608f2f1e5c1228b188cbb02e485b438d8dee1dbc3898ebf0e290346068883f07190e763e6860716c63fe21c6c39d01a3046c58780d0833f047481f40d18f9a03441e183cf07b2067c1c6860309d24104042878913fa275c11f8728871b03441e1861d20cd067e3e6811b10721f9c3e68c1b098635244d487a312e903463e6811b196e2f6c3f4862100b6034471e8a910cba0e345268909066a0fac55a8da1179a17e402382332062067c667c713199e1312484c34721a90e361c6865d8f9a03445ed904f20cd0e3654887cd02361fa40688e3d196e18845ed805b071a0cd41f5893d0bf224220cfd05f09b63c8403e836b033e19721f5c2311a36125c145438d996e18845ed805b20ea0d1e71e823104170a2c143831b04ad034608d8bdb01420344834878904164054526908d196e18845ed805b0f9a2fe458c84e9046e43747ac8ff9050e0a243e4838d0cae047c112831b20de2602105cbdb01a241ac821904b142a3efc52140d18f9a046c3f480a1196e18845ed805b0dee3dbc3e48aa5041603441a390971302123414483ea81a303440678b1709f23fe2825c677209541ae08d87cd17b6284451789ef082e41ac37b8f6f0f922a9410580270682419a876cb8d0b5d439e1188d1aa09f1bdc60b4e3d845638f2050c7cb0141411e366878d014d40a61158aa49d7f417c5bcd0b101261d621eac3d50c692a561ee86348fdf210c31987ee95231f2c41c811b0fd125d63e5861d1dae072c0e78ebf0cc10406064819f020116be19087bf152a0daa08dc5af20e6046a4b2cbbb1491153e2a78079200d1c0639683bd0e02305a2d7c11b0e56413c08d872b12ea046c396896520a2046c39590290b5e2594581811b0f9a1cb439584f1208e02145bc88210dee275c4fe8afb19520e8c31087f513821d745488bd68b5f259408d87cd0e5a1cac81483eb96f20fac03090470dee16ba1f5d0690dee3dbc1f550a3a14627aa827c11b0f96413a833c7cd0cb6195c6949066a1c71e2452a4ebf9a523fe24b2c11b12ca1cac4ba4cf78df633da696c2331fa634b438d49978f121e0452747018e0a1c044cb4aad866a1f3c04d846904a23afa4b2caad02361cac4b2811b0f9632a43ef84c2955b046c396896521c62954556906ca1c7259408d872d0e562ab483ad0751db241a283aced920ea289432a8b80a0eb1e2483a8c8720b141d650b8a67140d2ab608d872d077a2ab255acab51fab08dc53b496582361cac87186f70f9a32a47b790750f9218847ea8b7f1ff1098619c826085eb1bdc38d82f5046608ac63b854912ca308c04b49658f562592871c6f721771f3c60b4da18f9a0ef46d0504f99521f7c6a484c31836413c4d483091dad42660c2807ca12f081c024508b866a3e3c84c497592ea3be26d0cda11bf941fe0118120a0bb425c50850298f9a1864654c60312eb34a432b44c38fa2306c261882a8dbb0e8c4fb44c399a2266208dc4c30236292c654897514a10ab611782dc823700e415686dd0e661e8c3d084f10fa2046a36ec03909860ab43d087a31b5611bc01c84f10dba1cbc75390ba9e1311b42378daa9de308cc38d4ec38b32153a58ecb1d1011388611890268987130c01c8d59906a0e7266ac7d308f620ba654c6590071) (ReplayFast.packedGroup 6 0x150c3a6860700fa143c114871c95eb42f457a4cf98fa2407431b8ca8999f1f448728c55822e3caa3d4c6ad02421f445ac90250f512d6600d8cf88f531ea482a47859d461e1478b4a7d931a081c12b4a6f82ce0fca4c4c0ed1c4125f641a8c6c92c70b2c157487784620f441b4454f82e22c4225ac76306261eca127c4cd14f9048680e8cb30d5a40740908a450fa228cc1278a5108da20bc3d18f491495093e3e886ad08da30da094c02322250486356910b0d5a027c0908d590fa2026c87f811b1332262417e81291f8a2d6432b8c65096a027c2a7824f012d12d680e8a830fa2444430186370a4e01641df8fd9199d04a680e81211ab21ab415287d121fe1dfc16f8639096a361443b8963016a3d4457184e91b9e1ca4391812918b601043778d4492c71ab404f812101361f4487f877f0cae315463289630cb625f476149638d5a195c297811b0fa2444c6ce896290ef361449b8a47140a290c7518be51702404c807841b222912d6497899f145e28d4518875f18b61fd468187b117f2236c33d84b50af214d2152ca11142a286c7a48a16824311dc04d809f0d5a1f4482a882b13120c0c8469117054a1ab423b901d10ee1f4482a82fd013e026c4c4877f151644646c28c5502423db45268a9d140e40f46618a4d203a3db44bb893b0d5a0e9c1918e051a161bbc2db87f51d4229ba685c93b0fa24074391872509d22b8c69381071a1628941c18585037e430a090d01d20aa1dfc88c87d115163d245fc901109d232d45718603024205141eb81430502127c10c841121f9446664c8a0104ea2f544ed5117854a407443b82df145e24dc4d38a47140a290c67986ed17aa277c65a89f3170216dc7509013222b19fc670511389e6349a152c6ad08ee20d4215882b0f8a0a92888c4c10cad443e25084a71cfa3c8416d81a50889342e7b68d0aa0a71f4c8294dc38b9617246e28e19109e23546e184ef0b561b14160867510c9370e2d98dc305822e42127c7d308f6093c19f839e850b0c74142510d87be127a885c7a30fa243fe236882e9c4f09347134ecb8e5e3b2a5d1d0af174626f280ed01d09c643fa884c7c312da195a87fcd8f20393f6611782829e1b3f640e5882e99930f5c6644e5984563c326fdc4771cb10a961528dfaa1fb27e45e78a0aa1f7076c74845638ac61574362509b88da1e8c4164de38466378a80ed01d213543e66018a0ea1cb3dbc32d84f903922b8a80ed01d0f4611b482a50c9851a432262ecc5d0fa63b6a6bfc6271afd35663568d589caf13a42808e56a03b407484dc6ad0cae34a432d87d11952183430a81c9156e02442cc90e085af2c4403e880905ae1c5280ec6ad0cae34a432d809f0136319423687d11952183430a9055105602444c48303203a423619e8c89016141ce3e9839ea0df2f4c514504f884e0c6424f4c3d83ca30f2685ca4317a628922a7c54f0cad1cc63168d0a8c5318a43984f13803a20e43e5837b1e25400e3098c3e9e272e2c00f8edb201e2412774caa51b0e08d403d84e69d9b20f43f34d9d8eba1c4a690cecd081d33e600f801d1901098e1318a48996703443e686990c32210c6e987372119315e17b840685a339d41688343012d315637c86fb012d2f763e287c305522a02152ca8b054a0a6c789809696531bdc1518e290eb125b616c87130ada01f242aca4f21ca27ea31ac32310a90b6638c82d90e2503463e682f50d5a315c06845f188ca20aa17ac2f50c6a034434385f085eb18d417a80d10d0e41cc690484b8df2305a17ac63501a21a1c17a85f197b60f3c1ec8ee88afb2c9c52a42f58f9a1bdc3e48bdd0c6a034435786ab0d0e315477483cf19f20cec2be84f105ea38a4386843906e2426c2a5809708fe2ca22bec63501a21a1c6268bdd0f9a1bdc3e48c551dd20cec67c83cf0d561fb42f8884b012e152c4b68da909b61c44790857c90971bdc355884a98ab313437b863501a21f341ec8ccb0e5a188402d90a518aa0c6c14482ff060e1d543ae90ab0fee32cc20b89ef175a27ca659cafb0fe9315635786ab08fe400c00e801b13012f761e1863501a21abc35587cd209e1bdc3e48d9d067e2f7483784f118aa025c233854b12da17f4659506f97ba1f3437b87c9067e3674626904f078618d406886ab0fda361c2fa905f1b521dc487e846719670e5417f83070eb52f763e686f70f920cfc6ce8c4d078618d406886ab19961cb42fa80b310971eac42590fc8c6b41bc35786ab17ba43dc30e87cd17b601bc31a872b19661f9c1a281790036124c73a506f97ba187487b87cd0c6a42325eec49d17ba43e43438d20a0cf24ec4bb89ab14f9320602580470c192f765ee906719021abc30e90f70f9a220c31a8cb2a0cf18743e6860309e6220c545827299031abc3558c8108c2006a5eed0f70f9a23cc83386af20de0f6c5bf90fb21fe1f943048d2917b941be87b90670d5e1aac837844708c2441e1f48fa0a0df43dc3e6806f20de23cc1a290670d5e1aac73e86f721f643fc59480970a962f72594c7ab003e2ca468987df094143fe47983370dee01bc6c3905f17b943ee24e83d9193643ec34390ff1a4144164fc8a0b064627e450589cf22070e945eb5101977628a287fc7cd11060f6464d849d21ee23cc665872d0dee0d14310906f00b639f4105822f00fa05c487e84610552102a87ec6af0d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe466318c1912062adc0908d5104e638e400e801f0036012c0228d2711fe1f4455d80270cc637242e38e970bba0f2c06a83909a4f2adc689c61f1991318e60c8903156e00f44a4827303ae04846a88e39003a007c00d804b156e1f446938abb0d0e3dc40134c19824235441398e39003a007c00d804b156e1f4460c88ff168a009c3318d7b16b1306613987d109f623e400f801d0036048c60c86371a253066091812104e638e43e8801f003a006c5ac868717a626144a28a75106a2b44402858b1cc63592139c01f003a006c1398fa118321f44640427391f236ac3c48259003e007400d88df11922c9c4098687088e09cc725861b0c1e3b6c47f8027075a330c53388eb16f6265424d8cb51d2e0c8c44c8bd71d42318a607c687164e306247ccf13003a006c00f8c0f0e5a23e2607cff50c3a240c30c8e39003a007c00d8fe7004e32cc6a8866317a6007c7fa8619003a006c7f387cd1c72407476d8cb31aa230947d0862111fe0ea411f8f130fbe1a1c60785f1088e34dc4754f139e263fd430c8e39003a007c00d8fe7196635440509065984a3e82789cff50fca407430c861d0036007400f8fe700960f641e78ee919661bdc8328f130d7141561e1902588d60e5280ecab7007a3fd430c801d003e006c7f387cd07860e545ac846b19661ae27fac01f0f9a006c00e8d129fcf1f343098d129fc7403c2874fdd803a007c00d82731a261a1c3e88b271f412ede3e18773176d34663e287c3088e2a041518d1900fa150c71487529a331f1422380791a313f6600f801d0036205434387d519013f363ea8fe09efb28dc33b8a549edb0cd46a34f5181c217727a3c4111c993cfe3df83b306a53cae3e287c30796351a780c7c501fa3c02785c3ab076a28344e8833521d13b0e06a80fb0bba28da71aca410bd23f7c2f34dc389ba17b26cec9a3024226da6cbc00f01722f644ac8d858b0214da6acca0d0242280a5adc6130f9a3c0c2f4862916b6320c35786029a8b30945064d0b8c4a17a2683ca550d1628fa67ccd1f14a9339e8008a0a99a31a8c36f4b5b8c522d6c04e8c828b0f161c16044ed847e13b43c587288ab71fd43fc855b03163792667ca050d16280a65ec6130f9a2d0a64ac68b17a52e8664a8c82878f20fc1e34731a14e01f2314c6130f9a32f21e3c6130f9a18a43f58731078e179c5d08cbd9c6a2cea5d0c6131742325604e81d116b63be25d0cc830bd12bd66598a4094fb2e84506498d846601f2473c4eb09da298a359c6690d651a763d887230b5616cc75e4529953628fc5238663146908b67f28fe2841701f45888c948093187c024415d8f8e1312089c3d700ae29f4144404982260f5c02b8155199203b40f2804902ba08b430284f304e5057602481131e7d012602b80490e5e34ba024c1131992079402b83d702aa03b4116815d00ae0f5c0898cc903ca08b45b2815501da14a41058048845b088c7a3801c8093015c1eb811302aa03b40248c490d39082e012801f11ce02cc30487d10f9a1ae401c820b1fba08b2089c72f022514a61eb80f704af07ac5984143824200e2089c1170c3e095c57a811309ea2ada089c61f15ea050c18d898d0446044c27985fd1901095e30f83d700ae03dc09c8e3d018e095c279852884af031c2698f2100fa0c7412b4c359e42431403e43919c421a7212bcb3f0512127c1c88256967f027c04d831b051201b424f4af587ae015c598852b0a5207ac2b78f211f9a01f20a1c3d700ae3fec0a18289092a0e4e30f8b3082872bd41eb87c506da088c02b81ef0286187c0aa414380ae050c1c98257013e180485b4af587ae015c0a785fb16612b8e1d983291ef92b7e40085710dd11b9e2c9859f0dcd29b62e38a40920b10ec41f880291e328dc5b587cd10573c0c27887ec903b174c659481b8242284a3d4ca131e3a27c2101c81b103a0752023cc1f0c121ad435b80cf008e2adc3d182028e9b284c3458a148af7048401c84f11e0632ca0e5cd8f145504fe09f86870242072c5bd8fe68397072c2bd469d8e5e0d1a2bdc687024215ec6838a0c8af72d5c34e8121149e1d3401c86ed17aa1c944f382370af61abc355831b1f411d3609089968d3b2d5c3438121128e260c4db8a4f149228dc81b89fb0646265c376872519861c8c3cb874d0d8a1b1c2d584c30d3a37545c3474d8cf2370c560469d8646130c05380e503220d4a261c1b1035e0e0a0e5cb570d0e04845248121149e28343cb8121141a293c376899717aa26dc4a38d9717a616cc7348db50d960b040c98ce0827f292c0908dad14a5048626181210d3a30d409f81ca839f08cc38a41cb82421a743e88cbd028a2d640e781cb167e2b8c33086171a511ab63d18cd4852b22ac14a44c382421a7409f84c28a77270431a89ea8a3f1f4c23a882a8a1f007c00d801d1209126e3b4849a828b32f41848c1a827f20ec090d01d19661ab40908cd120aa11ac0908a6d0d5a1f443a68ae30c0604fc30f90b8827f40746ac86ad0242143c6688c1b054a046c3a68adf0a8a14ec3e8860315c641542468489088e33e40a28113027e339c5e68ff50a3e0894145451f8a3e40423a6c1210d5a165432b450f82421ab42328cd120a911e651a8b811461048635681210fa22d6457a86ad02421f445ac87a908f211bc82a8ccf19f2046c2798f0b0cb623c402581c902d6) (q (ReplayFast.packedGroup 6 0x23e46d5801f003a006c01388eb092a071c7e68954804f160400e801f00360a1401388f91b5600e45c5804b1f42237c464803b0402204c40a88190f3e00f41d5823f20ee0e1c19787bd109a0df40de84ad10b2176c47d866d106508060258fa1164e160400e801f00360a1401388f91b5600e45c5804b1f42237c464803b101e06fc3bd8201007a0eac11f832f17aa1e6c3de86ef10b20e1442788fb016e39142ee88338cee1a5a01ec01f003a006c55b803d11d1080647c8dab00722e2c0258fa10ef6111c2c088cf003a007c00d8285004e232401d8ab7007a08f4229872512aa1eec37782011f86213c74b88ff1c56037470282690bbe19fc02784ce8b03007400f801b050a009c47c8dab00722e2c0258fa111be232401d8ab7007a20cc74b83b10b6e12541f08581120620440df88c3047a114c172872512aa09943dd8fc3043e23fc432867f170d230e461887108ae254611f879a9207012c7d0801d003e006c41984950b02237c01d8ab7007a1e743cf887108aa23a64aa87d50721125674b80391716007c00e801b092920ce2c0804b1f4200e45c5801f003a006c46f803b088e080476d823f08a611543cd88708b03012c88342858b020a1401c8b8b00963e843de871f8f122f52142c8f91b5600e45c5804b1f42160411f879b07560a1400f801d0036237c464803b0f8241dc24086f10dde114c438871f109d1e6e5aa879d0b0a1ca238fc039171623e46d5823f07560e1408488ff0c2a3f722c0c01f003a006c4aa87d5003e006c00e895500722e2c0258fa1156e00f47f08e970722125609e88ea8723117c78d839e850b0a140258fa1164e23e46d580391716012c7d0801f003a006c19787d512a90cbe3df87bb17aa203c83b429795fa0212142c04b1f4208d600e801f00362d5c640404b803e007400d8285128a29d400e801f0036012c01381211aa2171c01c82971c72198c2ed84c7050a251474b8a591582143c3b786f7065e1c6c2a6807b04690cbe3b786f71c3d0a5e14b8c5d003a007c00d8285128a00e45c58833008a3f8a14bc01d003e006c14289450096009c14b89550242354455b801f003a00f400d8a7516f6409474b8e390782372447f42978242354400f801b003a23ac14289450096009c2e3832b0f8220d437586ed16ea143c3b78ac7087a31da142c8f91b5600e45c5801d003e006c0258027024235442e388df119200ec55b803d0cda391472687f50bb60654163856514f60cbc4758297050a3b6c11f8d3707ca3fac5ec85810c990cbe00e801f0036012c01381211aa200e45c58e4d1c8a065433687f5058e232446f85c70bb615945c888db110e2194467803b07c231740dc84af109a133c56084ed0a6d0a5e00f801b003a23ac55b8c0311123a5a025c297132a048400e801f0036012c55b87d115e22aec76b8e39130a35ec4814297803e006c00e8b6700722e2c55b88351682143c3c086ed17aa25542358d98850b0e841d5902512a909ce6ff87c0808b2a14400403984e638e41c88fa10036007c00e80390e3e3b6c1e58045050a23ac2268dd91602359428788e906c613c41a34285996a00e647c8dab003e007400d8e9700720e9c38f895480733a5c1398e3907223e8400f801d0036237c464803b1a4e23a438f8edb06460cbc76e829711d600e4213842b1cfa10444ca855306a21fdc656875d058a2e44142850f0f36204c40884530d1e319a142c5431e2a197c34383fd10221dfc3ab4039803e006c00e83911f423a5c693871f1db60cbc14b88eb11d22d1401c850f07223e8440983911f4220441c8868716b21eac68c40399d2e0cbc5a2801f003600741c88fa11a4e23e438f8edb052e23ac4748045007a1cd44098811088e1a1c5ac87c5080e00e415782cb05090a5e1918edd003e007400d88df0076299c6b5844d172e34dc434881914c22cbc4528e811b72090c1fa8c8d05720a5a197ce970e3e3b6c191801b003a007c0228ab7007a23fc19783d708220d441a9821901aa0a0424a814e8e3f0e447d0801f003a006c72584471fb10cbe00e801f00360cbc4a2895111fe0f5c74b83911f42011401e871f168a299c475840717c237dc1574b4587221e247d0471f84e638e41c88fa110c20e4422383231f420e041c1801f003a006c46f803b102620646a180c11c190cbe47f82731c720e447d08e97003a007c00d804b11be00ec55b8b45088e204c40a88191fb21a1c3488edb0c0a0c8c1c08d430c2a1c7c1978026968b0e447d08e97003e007400d88df0076392c76d832309022d1447590a116a2299c2268353017232c25a2c95111fe0f5c00f801d0036011401e8407168a0abc5f0c31d05960a025a8c01f003a006c47590a119192d1600e801f0036254469388e907223e842038b510a861bdc1518f150f921a1c5f08ece92a323fc1eb801b003a007c74b8d2711d209cc71c83911f420c843e28e631c9626045a28edb02e2254447c801f003a006c4a28f4f027e2d62731c3911f42111c6b2c7c5003e007400d88150d0e32025a2c7c5064223fc1eb801b003a007c74b8d2711d209cc71c88f907223e8472589811db635944ca8951995a12045ac88ff1c72007400f801b009600ec55b8687102220545a282f312a2318a6b2c40b0fe2196c09f8a7f1011349e1398e3907224192631cdf5014e1b1a60cc66721bd) (ReplayFast.packedGroup 6 0x1bdc84986992196304c3a8865b003a1e9c0d0819d151614543e28ed5154a2c7c595822b162e168c370861714fd2cae10b9057060a3c948864b1f844a42b2552d0e90c361b842d185bf162e0f5c59845158d32196c012812119ee2a94048861b1952180c37085a30a2a33c41eb8b17a0a235bc7f98a1c954b181c306861709f12a2e37b901894ff00945528e6d1e3608647ee901f10422c0c69c8bd721451c5e2a584dd1f79122e3b9848b004231a4659448b9c52122c65980fd1a15122e7148cb30bfe342c71481a321961dc40818dc70c4a16fc42186e885a30b4438b8cb285a32a2c245869f0d3638a40b8801b0cbe152c3b88e7d05a1122e38b848b02421dbc54586871c521d7458f8a7f102a29247be87fc94ff05c42088a7f03a62c5c00d8b2b05a12c7e7148171088e2c7c53fc41114fe102a58fcb1f09151c5e5458e2902e22f1a245c7170ede2a2c71481710ee2291c528848b146a2f1e32f854b0ea20d1475b88f30be617a2245c97f024229544fc89430d0e06146478f0f14160e9c7a0909f0cea26cc4a183e1030a2f1c161848a978f27e450583a7064644145e38354a13f0c8c36386c5098616ac74882c318a6029a787c171053d323e0b88c8f053e282a647c323074e3c444e78353178f03547874a8b9c5205c43b88a8b1cfa2d6238bce2902e21dcc5e387510cc238a40b88771085a0cdc73a8717162e006a5e3c6f7178e323a1a2c343068942361e6906aa0cb07bc31886e0a0bb1a2c4ac50298fa60e5c17c8e80902f114c434881684271f0c3e3839b042624f217dc2fb1ebd3c3e0f58f0e9a971f346a55025820e3e5a80ec439093d20ae4158cb28f3332cc41f87989feb20f46364fef958227d2182c30504a93f9e6438a3a992b1aec0429041141e32545094fe38d46306a127c311049e37827f0ca49146e29046e489d09f5b07a435286e289233fbc2488fac9fbb26f44e8864913813f664e78b87146939e65028e7914853f4664389ca9f9b1e843d1801a9b7736ec5214cb1996228da7e1ca4313e639e45024fa18c9228527cfcac113953dc65608a3099ff198c64a45978c0618240e88cff0d72165c3a94f1b8df63f42640c7cd1c950f4e39683dd214a0f4c6404f15942628444e08dc913d5296652c8a2c9e2728842e38a1e9dbf27742e389da9dbb417451b40d381a6025229dc9fd0a762842767c46f09493b2e50e832513f529b65368a369b071f2c41c8f9e970b01e45c24b25866a0e6459281c303e1350622f8e8299ab1fe4326841102b6102a4c0c1430e250df61be83a11a72274c1d989bb1302048476780851d9526064e98ecf13be277408c87d51d0605447e28d83067e26044eb80851a820c1c66a88290d0e20d44f2866717a6276476dc4f31daf187c52d437d93a60ecc4dd8d3907420df441d8ecf13ce1924765cecb13ad0b2619e849f18ae0b242034c57867a315c18f437d937607bc4e98ecf094e128c1868ecf05a60c7c0c38f251dae0df44f34ed79d9e19244eb833d08560e5c4f28bdd0f12404c4f04ecf88d6117c4f3864913ad3b2e19e8e829d031f4c08a894f1d013b060f786310dd1387e19c8e1e92030f444804e978d8e43ec3624e87887621044054e818d4e006a637c9a9135a31bc00d4e6d804a1bec8144e638e26136c03e433b86720cec04a40f181e20252354c6a70d51392e41f837a9c731f3454e4e1f866e0cec63b84bd012938360d18dff894612a417d831e8d531aa400d47578aea170c04f859301261d5a168c2d11cea08541a2c345012936ae42180849af71f341ec86131995359667c87f49aa31bdc44188f31b0e0d1426e809481d304d409b80b701d1349e19b840c9a3f0efc4284d1987b63a1a478c8f11a3d32c63318a409903326c02d4c6b8f9e427a634c6251efe17a47288c5d81e60252629c32322052f863488c6a95173dbc5458094971728dc5178a2d1a022c4a380c6210fca184c3e68dfd0e1e1c025bacf25094d07c677d81f096cf171c72285db1e8a038406c8e6c96b30aac7604b5188de11b400d4b4589c63b2a569c6a51dbd2b1e38a871304662ade272807c950b03f42f44a758fea295252cc68b145d2686511868b145526563e28368930b118c203495598a60c044a2c4630035240e21c80f71fd123fe13c84a891f727441d68a0c91d7280c3318a048e63074c6344097907e2c1204ac095012d02661e58d251e421cc204bc099012e006a474c1ef0c62332246fca370cda2902464ca330cda28f2461c2f10c192136420858b09450b3625184a714e20b32419c83915a51e7e164831e8b030eec7414573824215cc3aa875318a601ec619457382421dc43b98c3318a61d6a287c6b70d6a006a179c81105e6205224ac72d014110c63978ad8870f1f2c4a78837133a006c35389a086fb1f4c414428588fa006a11ac3cf11ad08062b985e6838f0ef41b541bd8bce17a42b987a6828b20fc01e404b9a5e42da01ec431100900ee3e68839133a26a447c846f0d6e352201cc6a30289009e3b287f4803f0d541a88195058e122a00dc04b1f420fa40258fa1046a00e400e801f0036009c4a2803b11d6012c7d08ad71c721eac3c48d191842354201cc01f0036007401d88eb00722e2c0258fa10a1e313c01e403b80722e2c00d801f003a009c4a28a751d2e012c09e8fa0804f012c7d080391716))) (q (ReplayFast.packedGroup 6 0x3f64343868d0fce27e44f285af0f660c4c6f543118ede007451f85c714a2291c2ee80d512fe250c71481850ee21d7438b8b870fce27e44f28f210352056c3f287b306260c446f5868d1d2d1f963b88f210ede007451f85af0d0e25622d7c77f0fa22944651846b1836122450585af20ed1c5e2e385dd01aa25fc0c2875d139e1c5c5148bd30b662eec2c4868d208d1c5e30f8dbd14161c5c4fc8b9d0646041c83b8cc913c91c5e4818f21079a16bc83b89e48abb1dbc1668a511c521c5c41d902b0ede438c52a801d1c5207b451a8a3f136625fc4a181850eba111c3f289cf164e1a5434987b10f660c345a78a610aba29ec18982bd057e279447c89f9076624d247cc3cb20391f9e5c385dd13f20354805455d8b8e19ac2ae85da8fcb1dbc87187e48fc7186c3f147e594aa186c71481ed0eba1f8e4088c930f611f6e2d186e08e2f07b438b8a5521c61d7459386870fb32aa43d847179d4e26a486642f5907626b474042cd8e2e168439682cd003a1dbc1ee87d905ea1f6a0f1c1e314810b4616889d08fb727e451f8a35148e37244e7457d9a0e15f217ac75d0ede007438b82f50fb316843e7c72d161d1d3e1a288f28e9b441451a47179af616822e2c9f10c92284a2d0c0df0f9e06741e186130bce1c2c3f6419d81be1dbc01d82cd0ee638a43b885a120a20f0c22f829f1cfa067462b849e8b430074166875d0b4227c47a689ee8b43037c00e803b059a1dcc71487710eba16844108a2d198e28bc1e1884303da39f46ff45a181be1dbc00e875d05ea16847a689c70c661cda2d0c75d003a037c16686f701c63d344ee83af18861c5a0f1c1e314710b464e189c905a22f4a2c8c0d51c8907fe06f876f003a00ec3ae81ff146e29047a68a5483ff07fc38585e70923174c5b541ff8ba61f3c1e18b6b0fd9037e06f8dc7059a00ec06f872b0f9a18745ed87e70912254a081c72b161d037e06f803b0ede007471487710eba040c609902b07d229047a68a368207037c01d876f205600ec3b780df003a0b343ae8085131e0bd4081881483c739ec5104103803a1f3430985e70e1635443a640df80761dbc00e82cd0ee638a43b886f7088e25744b487d903fe1f945988e7d198216446c38ee920be008c25d810301be124424f81a90fc61f6c86d40df8b8a14a43ae819d03c6037c154874f11f2168434387f514522f4c523498f9aca29523f2c1ff161d12463b987710dee39f466084a51b0e0c7c0c382f720be1d6a0ffc7d912d22574223803b059a00743b98e290ee21dbc3ae86f70e16124473e81ff03da210c6ff87e5178507fe73e859103fe06740f1840901be0d14154875111f213dc0ae4591863e061c17b809f0136101c3ad86b916fe0e72248c4471846124459881ed1bfe07fc3f2831f013e2e1434390ab164e263a248cc230822069462584a70fca124429487f92155124624886e90b221b8a625c30d063e027c2df8c4b0c321ba23ecc96900ba2574223803b059a00743b98e290ee21dbc3ae81eb07b634643ec8c23221e128c18681a71dd6312e77b90409847210c598c529010a325450a47d987b639f424f8dff063e0bdc3ec87df08161e9c7ca49698c3a2574223803b059a1f344a9c72b0ede1d7437b89690fce124c421808512a6330447990f30689254e4a98a1492bb371c01d876f003a0b3471487710eba304c598904112ba42a2598c771088e1bdc73e8cc11661304e4218625178707b46764b318f9a388c30987c91ca2312a595c72b10651f7641c83768e2f27c475a8a12859b00ec16642178456085a17dcc2319ea0252166c6f71c7238a43b882cd01fa0f3c79083710e223c0a166c2cd066a1dbc85587711e420f3c3e6876f003a1dcc714875d0e2e1cb4386837103460bec6ff4717879e1fa417dc84305eb14a43fa42d193921a2c4e342cd8f9a1dbc00e875d0dee0f3c01587e9108614a485d87f5215505be25482fb09450076714812105a20074166816f05ea3a3407e87170e2217a43e287dd06d905be16686f71f121d74714801d0ede0b3459581430ee61dc45e187c518262d6c0b784e31d1905be09087f708222cc4343865b0f4e05bc1b7822b0129304e16681210ede0074714875d0fee10447808e6d16621a1c7b78bc78916196a5e1cb2b02420b343b7801d05a21d7437b8717184633dc04a8f6f0d0e2cc25adc4d717852cc63fa8b2714ff3df452447178dee1c5c6118a7e955f00740908a49059a0b44714876f1efa1c5c74680fd1e521c4455785e8965704843b782d121552c7e33b8b8692a7254c828498f943a28dc4e889e71b9627ea4a9cbad10410b363b7801d05a238a43ae82cd12a5256e1868ef6859b1f5c090884512b604848288a55164e40ac3438447059a423a4adc12112b6287450a87890f62204435e87f492b7048478e89fb13e6256c48f898f162f2c9c3478e3317c12a966bd806092a71dbc00e82d11c52254c7398aa492a7254c3b7801d05a22a966598a3314a228645228e2f13ed2a2e3ea8dae92a71dbc168875d154a254c54542cd8cb60efc0ce82cc92a7371c30989531c822d6a552c2d10e2e1dbc04f8aa51b8e13e43e6861318e22d6c701909c954b1d74545ca5114323c744fb4a7f99ee025228ac05b068d007671490930d32007432d854b091705bc04a401d8916050c3b982d1024238a43b8876f0eba) (q (ReplayFast.packedGroup 6 0x3c5c3468c669b7b1e045124c1b970a300638185ea969b1e045264b139c06306a553c6190f9a2d3430486a520fd15e620b863485a32814524826314cd03466de861301a228b45c082d114750346309861d0c3236f406885790aaa131c2d98c250d9a1fe43fa81d7078610443ae90490dee1c6c38987df02dd15e65158f130aaa2e042bc455598f22e2a168cdbd0c42186430e82d101a2277451085b31bc203446de86210c3218741688a210b661b340ee86f712de277474e84c7099a2a9c4f88c43170e0ebc2aa8ab30fdd2a9e37b8dbd0e0230022bcc68b0c962c4c5e98563095e15e42678aa70a6d034630c861301a218646e1875f14861bdc4ef86211392184c5178dcb13e62a5c62183af1d6a1fba6e5c6130c32370c3af8a430dee1da43b5875d12e624dc4d38a490c421f3419a83bd04c2310c3f78dcb127a37f408e82330e021c4c26d8e8b102601f40c28d5e9b971e2452440d181a228e26e1c7f51b7b184c30c80d11535071e20881c692d3189c18fc11912f2368c05986a100350b4e23583c103de25a425182d3063e061c8294daf887635ee0b7836895432a84205495d92ba0db258ec7b10f720af41738ce08cbb039c006865c838f0cd40e3495d9b860cea388cb1d08872c4407e84430bda1c4426e895c963b36bc6bd8b85163922d67b388b5185d2e1637d8b849b5f17b46bdc4e5088135263e3833b1333137438d45a58d1219942d286c4906f2bc44f74827866e1f3447946e7867e0bc2243c6a30dc50e1e3518387106e1f2c30c87eb104e35244cc84870dcd24263c689088dbf01f436f856f0bcd35be501866d14013596351882688ef20a441384770d51356e4f68a1f0576270a685ca31139627d46e589e096cf19b45b34ced938e038c5164cb78fa2143c8598c55003532be27a852a995319f43fc49798faa1a944bc4c95875a2fd61228d368bab19cc5fa432d865a1752649c46708d2006a647c7d51f1e0412634c6a91059318663081c90041318606681c902f92d563e18d5a961f07a4767492596aa1e744924b0d883a32bc3fb41e1806a078252dc61b14b52be61d3832309012aa619183a7180d263e3128b0c8fdf2aa43958b0f0fde263c6598a1515f20f3c78a4af997b62aa23f7caa90e561fbc57c8a149553283c4c78a111966284c2e387cd155228544218ed90c320dec6e989eb06ee275c4e083af01c62c0c0278dcd02662b0410c8107142e3abc3048607033a387438d4aa9931e28446598a1319fe287401d8a17131e28446438a1b1966284c67f8a1d15f23e6c78a498f931e24e41e18a150c261f745544c5781ea1f2260dc11d0c51263e60d8ed90c26306c1e78dc7141e28542d9907b143a1f3446b898f14362c4c5094c4b8b66308e30985e7098e378260dcdc71af6275c4fe89eb074608fc3098c138bce40943144c0b8e5a184c65b4bc39eda388471e8b858df202525a8c7cd1aad2be657c8cb316a23aac50e4b51984a284a57cc3db1f6618b4554ca1d0f12263c6108a12931f1f3441549898c5a1fb2390c7bd0e420e124b4c1ef0782129a40dc68f0d12206c50e495d86760dba4a9c54118ed0bc66248581049a0bc249ac1950bb923e63408f50919b1a4401a86c690df1a447ae4831865203741aa47fd9c522b1a3f3c7811ed51f9641d8ec08e2f189c34ec5e91ca203ba2d7cd030c7a1fd22c0c61b1c0115f6418886e8ae716cc523455d8cee1ff20e6c1cd1e190e461b98390867f0cfc57c42178672085a1a0cc0b0689041619a858081eb0cfc082409581ea02520b6c16d012905ce0b98094823b047404a40eb81d60252077c0ef012903b6076809482f305e404a40cb81960252067c0cf012903260648094820b0d0404a40b5816a0252011c02302090606011818082fb008c0be41838046060a010c02102f905467e889c880db0cd43ea855d00da0e640a89031182d11f64f28c2f145101b623e806c8abb027c7d58261066a408c444445d93ba19b44ed431193120252141c4f50c3e18120dec70f0a490696112828105061cbc02d41a38b8e377a079ced5034633b2023c76f0ee638a43b881a5008e183c76a8ce3150a39440de80f3034e2f0c04a883b16b229548159051211e111c3ea83bf1ab9011e0d285d30ede007451f89b312fe250c71481850eba1bdc523855d0efe438c3c6878b06222f043328321008e185430889cf145216cc3dc830d08ba1a1c35a86cb16a2075c0ed8a61119a29ec2688313057a0afc09789e506a223e44fc445d8ede438c3e8877f194611ac630846f08ba2dfc30640478dee2f043e8801d0ee2394c72880470e9e13e422e86b51f151576523855d0bce138c880455d948e184488043118ede1bdc3bf90e30fa22f041888687194611ac630846f08ba180c306861516fd117600e87710dee30cc2b982150eb50c4652383110bce138c8374311948e184483741a58ede0b3400e8a3f136625fc71481850ee21d7451a85c70aba291c29485db0afa20343e881a5088e0c443c6878b19461a1c5e986c70ac606c4462845d14c20cac4668db1099d0c462e385db136625fc4a187b10f6616ac17283110d8e06c40538e910fce0c4c4f243118f660b943d885ab17761a340da8871119a2b0c54886ef0d3906963b78a35148e00742948a3f0b8e25fc4a18e29030a1dc43ae831103ae06940f586c7139e) (ReplayFast.packedGroup 6 0x50c1a082e70e26178c5d484d701aa07cc0bc8fd701a504b65248a5300e228dc53f8a552092052c37b876b0ed226dc4a389830d8a1b1c3d681d703fe27ec16589d11ea63a5c43288cf05ce176c2f187bf024a04b47498f8914190b9e27d90cf15210b2e0388a552092052c53f86f70eba211402483cd0596131c389871b028605bc20885f6859728dc2ed85e30c3e29b406a815316b62f347eb41ff949228dc36384fb0dee26dc4a3834904d616dc16788751a7e06c45ce81fe84d7038c2ee85b721d506ce51b8a55148229b472286890372176c2578536829b215c0d98e168297294c5248a2b0b6621140388a552092052c263850b0a061dac3af87690eba26dc4a38983029a1fcc5e986cd0d0e16140d981911722219442b88db18ce226c44a81df009e04ac4f385e3146e137427281cb1482090427582211b6e212429b8ae30ca2058c21041ff9b6628320e5c6f703fe40ba0a6c07114aa412437b875d0bee40bc0a68a7f0ff1053610c8a5500e241245248a53145617dc422814b09e216cc263850b0dee1dac3b4875d136e251c26e84e504d627440e5814d10ba27ec6568a7a84d7086402789e71d9208bc11289fb00fa0ecc5598bcf0916287414f8a0c8397294c4e8805104b205344fd9041179e34ac506414d8dee0f3419d87fd08723b420a5c6f714aa1dac3b4875d0296260467c414b9492294c51585b30dee29544db894717a61b340eb81b30ff210440c8886510ae233c44a81df029a28dc4db894713061c4c38d82190296279c027826b0a121614127414d928e174c26887130e36013c4f3814b84f623fa038ca7514fe0b2c0e58a7f059633e42f385ed14aa292433d867d0cee21144db89470b662ee44b282e70efe2554038807b0fee104415f8ce110ca096446784d1009e27440a6814b1bfd01c65498aaf086601c2549c143150f1c4c16c877c859721145248a7519f229fc26e84e509c628ac4b282cb12ab1bdc4cb42cb8efe265c038ca5517720c34557902f0eaa01c410482cb12aa01f45f9848b0cb61a1c59981d7193e06a2478c3310f81237644e822091071f1c1908a928eaf215c432888d109e12bc0dc45f799f21fe452a45a18322065409b42cf859e2872247c0f5210907fe112822f178e01f20e3c5f7196607fc0e3848f146a28fc5ed85c707861682247c1ff0206210c29481c700562f6c1e188830eae27c424789f2910728c45168ce9145d1d5e3c488110eae28e42e38e788eaf1a2c5c08a3a8b4327e484b8a4c838f32cc17c86f70e560f3c71e85a10e2a1c4c11984e109ae387c79081c700f90be639582cd0dee0be239bca3b0cda28c22aac5bd09c214b217cc7150e26258427084d70b3107fe41f81038e5637ca049c6f712ea1dbc5bc8713156a138426b809f01261662015c145189a00ac6e38cb3020600ac0a28dc7146e1bdc39581ff0e2629fc2638a6d0bb507fe0ff814485770d143e440df898e3ab2015c1030056037c51b83fb208228dc31087cd028a0556728874e81bf040c01580df0ba601740a2819d0576209c2e98a7f07b618846598a6d05f2051437b87cd0bb63b0c2638f9502aa34b438d81eb1fae01f42a0875685f33b0c5e642bb805618842e98145033a1bdc08180df19661f34598874f1106165c69484bb21062a1a06fc3f7005700ac41f8d75028900ae15d8cb3148200ac0818a7f14aa28ac4e88555098e037a0e3c0f1210d037e0a286f713ce28341d4804f01be08fc7bb402b8576040c53f8a55149228ac3e683c3038e131c0a286f70e6e27ec19a8cb304c203445e987ed18861a1c0158dfd155a24f430181f1023a34a427b87570036324c7908f7505f2127a39bca551886300c3f741c78576040c53f8a55146e27442f180d501c6071c4fd42bb85761cdc77c86130ba60ddc1e1883f14aa040c5248a2b0b661a1c47886c48e6f274439b8a2a8577274451582bb0e6f13a44f3804f0206355452442bb8c26040c5248a2b13a21f344f38ef90c12074464185eb098e2f9a0e3c1c70ff1040e42182bb0c4a051408189e70f9a1fac1d08737141a08fc76c8c1313f51cde3e68f0309ba2c4a15dc6190e6e18643e687eb074205140ff8103145628dc31989d113ce013c46e8a550dee283476c89fb0646038c15d8dcd02661fbc10c81070e9e34d438d46338c66352a2ccc7550eb216642a64855880e11cc238801a891f27e45e88cc6878f210c1bd4145828a28dc1e38625149e24e44218a0d1b2a1cb484543c7828a28dc1e38dc71456293c52a875f14922c945dd44018ebe2eea1e3ca37149e0f1c4f38b6b08023e4211ac83f079e10ec250848f095105165278af5028a08d462c85d314da1f3441f8b0515aa215262cca491e92295211acaf51492293c7a48c58828b2bd452485d30e5641a46598a6d196205144fd883f1a1d05163958cb314da41a452781450fde35c450687cd0e5a1c0411a4af58ba62bd462c8a6d1db223bc42a4af5949e1d7c2e987f50cda2bd262cc1210f3229524c4c3db13112c963bf899718b22c945a64c598f02265c09083871b7a31643bf8d83014234143fc4dbd8f023432679c88d02ca1942050c3cf01413166679877f132e2c962be8c5908da143a234c335164a36bc23481f099e7265c090872b169a36f43bf87810f1a1e2c4cb8977127626ac51d83871b0633cc68687ef17a6)))) (q (q (ReplayFast.packedGroup 6 0x19cc0178c5f06ae00b406a8857197221f4455865d07660454699402f80e6105c0a28be51d421fe478e8567002e19cc0178cb911560bac0b18643113a215c43e800d0ba60c941a487c1167a096409e808513060b2c723835309720b9c06a865d0682259c5154073801a174c20b81450ff23c742b38ea1002e0d240408073005e022412c83b1010a23dc35d8cda8113020403984170ff23a845f2816681030f841a487f100be051478e875d082e1fe400685d30ace3a845f28017064a24fc51e9063203e10cc37b81430e2a1c4c040821909ca396c62f83570396065c42b8cb910fa22ac32e83a5141217cc62b400d802e017c006893f028a28cc3c2887f110e16dc529834d082e1fe478e8325027a030c1ab85d701ba02243e080af07dd00361a681451d42105c5f287f900e6003451b813d02cf030c0c68f4305d607dc55f88a6818700bc78e84170ff2159c7508be5002e0c9442b8cb9014a223444e88ab0f82088417580c302cd0036039802f1e3a105c3fc85671d422f9400b83250b6e1e1465c888710fe2274175808906a60ec4110800d02cf07dc86340898b6e105c3fc8f1d064a175c06e87c102ce06dc0444073882e05143fc8f1d0ace3a845f28017064a317c1ab83b3005a065c42b8cb910ca223443e88ab0cba175c06e87c1011202bc4c18072815f113c22880af14dd02267339017011202ba1a6c41700be05143fc8f1d0ace3a845f28017064a18e47268673119228dc497896b10ae32e4432887d115604f41a68c5f06ae0ecc32e434d882e1fe43398f1d0ace005c192834d0a190bae20b832507de3d0c175891c8a1b02943e044f190762674278414580be00e40a2841710760484351850714961d7c3fd88c90c1e307c66885e70a1a163c7ed45078d4620ec84d8506822b3b544644039828a00e4283811489e320ec27845798f42006a283c83b0fa213c64d4894f003504560a28417064a3efc08a835301aa04843fc8ed50e6d00e60a2883b0071045641d834907420ec41d9837d022a1aa4236831b094e07bc4e589ad215d04561d3883b02420d2408a90af140635fc7268da489d7164c37244b192f624fc53140bd8ba61d0405e84c709c6039c510886b0022201c11043f38fa631ba1a6c6431b6e07dc7a14145882e051457289370ff23c742b38673002e0d3455982c510ca21ec65c88ab064a0d4c4b987f1024214a42e9875d17ca343432e86f71d121cec26384e509ba138c2cc8a23051a0fcc32187c1014a391c02784b90a0d0d3620b814515ca1fe4090805f1a661fc429483a1074e0ecc50289c908d6382a0a2c7f10242105c3fc85290ba6017c6998f1d0ace1d7400b8349126628e4656814507620ecc1be8be50ed628ec53d88650dee2174467843100a2288418fc5b309a105160908a39195a24cc3f884170ff214a42e98f1d0ace1d7400b832515660d4c1628cb910ca2e44455887b110e2f9451d865d0dee3a2439d84e509ba43242cc40a5858a3e3459e405f80be029418f8121028a0484659862d13a200ac3968417059a1bdc8178713069a086450683a518bd0c7e052805f082e1fc418f8a410bee39343128a36863f029420b831e869b1374247431f870e1fc43fc86130a51029620b832500be0294620802b187e0e841a980d5070e04843f887f90bd214a2052c05f082e1fc419287c30f9600ac3968d951e3a1fe43ae871504320d5c06a85e9108629fa02fc417064a017c05286251c92029402f862510862c22044c08902cd0296552805f9966105c192805f145a02944218def138e15e47168a0318d62772052c7f100ff14a4601405f882e0d241f08e8f101a1fc43fc88210f9e14a200bc01701aa01fa00bc017133e017c4d78417064a0d4c1ab83a1043202944c983a3074a262c4c3862d1e3a1cb4665875d0f861c52052c4171272269c5728f1d17ca268c3ae89ab0dee10cc247407f802e01fc4cf405f8fae005c4cf8417064a0f8402f89a31e3a1d740a1808100ff01fc2f6408181aa0d5c10c902f0e3a1bdc7ef405f882e2b944d3805f002e267c20b83250102035476a40818c1e0d4c79f83b1074e261c4c5831f1325017e19287c10dd6005c4cf8c030cce269c02f8017133e1cec03fc4c709c6029202fc3b1074e0ecc4c5899312d2261a00bcc030ba619b44d18017196626ba00bc66d134619dc4d38417064a3c444c3805f0bae0d4c00b83a71325017e19284170cda3c743ae87d71346017c06e83570432050c6b1871c80bf0c943e08f1d010201fc02f834d1116229c0b380af1e850d3619287c11296243c039434189c6188c2f542e78962384201bc335189200dc741425d898e0972167c121196601c2165c02b13ce0ec4529426b941a0eac4f341ff869a3d520d9c5ab0d121b120a6c7d51575052e0848384825b0cd48044071829636440a58a5500e241243b5876914a629244db8947130628dc53f812d029a06cc0a18a4114da17dc722868d0bb606544328a7b119e242417341b3869228dc37b875d136e251c4c187130e2a3b2426384e109ae08ac11989e70bb6178c19d8f0b00fa1eec3df8a6d0b921fe43e480d5030a122c6f287d51722034c7628a0d020e08ec1c2414d94aa1d7453f8687149228dc27d86f70ed61d7c3b489b7128e260c4fd82cf04d6300c2db89d1172221940a6888711b6233c36681b30f5a) (q (ReplayFast.packedGroup 6 0x32aa2adc43b0cb904fe3f88aef027d14867c28f9b0c3e14843e387c5067632ac2798609022e1ae426b8d148a430f345b080f71621083610686f901d91176076836a85ef0bdc3cf438981521fe424d842086bb001c1798c5118c50b4e0128c7681072104041418d88c2021e64b82f7093d010604380410d32021c2f580870c6232aa020ca03071202a404386310082282c0c687f908220d7450085c712460d2434382d30c96193450685ab0ab50e2650180070152021c31881ef0082282c1e689230dc6419441d85bd141a2f7c83589fc86bb0e24802418d8082282c0c68a030cda3b84500418d810e18c434c8cab0bd5021e02080871dc2339a043c007140a0104505892309f61fe4208818d066e0cec0b389fd0956280420d80870b8e280c30f835d1955063650283cd0082282c3eb900514023d2431f8a071406050c2904083887601241e681ef08b9010621d83cd0082280c0c68b61200a03545008d73010628120c6c04102ce0d7c0c68a0486bf10ec78f418d940628042e3833713fa10ec0918663031a3e64506418d800e1aec5018ccf0dae37d436382f314f2029a020c43b009227540908f1f141a2814020833702ce27f40c68a00808310ec352401d80820eac1af801d009217cc2fb8643140604841e687d70d4a21146bd46a5879a2d8432ec0f71d35191611380ec8c8701041d5835f140a00748028a01079a198c2e385dd0c7e282c06a8b608bef01041d585f30bee282c0f58e9a8bef01041d5801d0be6401450083cd0fae18fc50181430bed18fe5e48e448bef01041d5801d200a0d7c5028a011e92281c1e685219c7a14822f9cee100820eac21d8a0b06be104467387f886bf0d7c00e85eb83de18c46698f210a7318c40f783cd06d208cc66990e88a430dac5ad80ec86bf01041d5835f16ae283228ccbcb09450d7e31881ef10761b8c169c83b079a07bc354846d09463c842de87e4803b001c02083ab02ce2804024833b09560cdc28d892309f60b4c00e8a052002021c2e38a030c3e32ac476835d82421a1c4b88a0c803b012419b851b05a601041d58007015200740f7833b0f8e248c02483cd0fae135c38d871306ba05bc0a1883b14062f7c506401d8c6207bc19d87c7079a0074790835d06be134c2b68159098a146438c401d83de1fc419d833700920f343eb82d51076283419f801d14050cfe00380a912462f7a169c0410756059c5008049079a282c21d82d3140a07bc2904167867618ac0b342d380820eac5058049066e146c7cd8a0d031b02a400386d70d760cec2558321124613ec3eb8e331e4e216446c82d3031a050c6678b2685a702a43e085cb09de14e20c6c3370f8e1bb40c68a068083187c0204087815219dc19f404181520124020808713be0cec255833713ae275448d84fb0712276c16989e70242277476f86631f36279419fc5db11da3a8c24d90d485a70124169408780922754043833e8a43210422ec80305ab12a416a8dfe87130cec0b3c0fb02cd0cfe024863105a61f944f342d3866e275c60a86871955007600e80790a7e311a00ec4d70039021e1e681ef0c620b4c3eb85bd16f60cec26b801d0092021c4f242d38676135c3e3871b0e260d842908158810f1d74729845d0fe900763e381430e260074543400983de0f3437180091d821a842de801b1e42412a041c1ef00920f344208dae808301240208ee113b60f343eb836906d608ac11980d501ee03b487480430a36020c0a1870d13ba39147d789e48107135c37c871312da38a44f08e6b17f1010e4ea80431bae279a021c9d506560f840908edf1ad21be43b8854116f101067708f21009210ec4f2841113b61fe433b845d13be07bc2de86311ec900fe41d82d2800f17ac4c187d1000e010401f804317f21c9c39489770f7a1dfc637882912be111c1c440138fa2109419b85f11dce143a005c7d5078a0cfa004c6a503cd001e003883b0be5001e0548007008200fc483804312e617ac31f872917f2260c37587bb0f7a1dfc4bb8121106a25bc4bf8667198e1fe43ae87690ea614bc328864b03161a1c6f290e107ca3582003c0a90bd6260c090896f106a25fc41d89730cce021c00580090106001c4838145198e30646748cad0c7e1da400988570f7633ca2f9c9830bd7010402186448b570f9440a45679422286c7268a128a1b0aac151817302d2150403e44879076121a25cc72f04620da43e38b2306751246204816d82da01f2219c62707df3d6c07c8f7e8597166c64941cf87721cbc5e140a9815226cc5b88835039d02ae11882ea815302a44d382cb1c7e3672054ce3f136e02a40558b7b13661ee43af850713550fae68b80f486af1cbc7b6434d8faa1b9a1a3c1af01e90d0619e8e5c85d70cd421d9008859f1f4c19a8ba68597199c74e41cf9c7e26da0e5cdc7038d06de0718b6c835f13542f3418d92ea1dbc3898b790ad611020b3c4d50bd504f65a78314822b1bdc0e740c3866a3cd2057c33b0131022609981af026d02061e58afe805f2cdc03e402b805e210c015872d005e18646ca4073863a01f2017c0730f9a00bc5a1802a80e71cb4015402f89221874310802b0f9a392c3e6805b00560f6452a872d005e32844fd805f87d60d1a017c7f10e5a0f741678fe0802f1bdc621400d80be005c20b83251e3a1fe45f28ea10ace00342e980730c72) (ReplayFast.packedGroup 6 0x277450189f1074600ac4e38ced009e04cc0838bd30d0e3fe41ce84e9033a2fdc51d419d8f9a1bdc0ce874f12d713dc6d4496993ba28f46ba8a3b0afa403c501457d88d630441bb857d0a1e17d4183905492cf127451e4919866e24624b2c227113e091a4afc58b1bed1b6e36c86db02dd12561b184e5013111a61ec8494846b0ef4175883f046a09e4234495598e22e84314494f9586089a4a5c06911a123f607a811d12791db60a988fd0ed9247607a839e921f0b8c3e5490b8d6a42ca109c6f90222084a3fec6f70ff924261119026920f02542f4482390461dd247fc4dd0689239e07d83d10462257223dc98d10490a1623d828491931ccc38e48c5846e0b3a45ec0fd170a3bc403e463d8dee2de438d41d183a22dfa15cc337066a423a002c0050f123dcc4084005977e22f41f481bf031a238418c87891a063dac3fb87f503320ae42ac863d0282001429a48bd8f121ecc1718bb491571e24453cb4f0f6522565928e1291171be437d80ec90eb027c1df8c93159d21c610f841d179d0206111808090d706642c44867949627d41d38a068ca7194c32786a50cd2052236ecd3913c61b74504486584563ac242cc1750fdd215e1f2813e90a7074c09f484f861a39f425044b189ca39f2054c0a90961029605480a48eaf02a469f4007800e02a43ab484981522c72423c0070152242241ac00701522c5a127c0a9000e093a403c00701522bb2401c0071d2d1fee00380a917c1191e05480070c8d1f9600380a911cd1f3e00380a916cd007e054801e8f0b02a43c247cb815233823d0c0071d89043e00380a9021d10860548420833702a4003819a8f3f02a40038fea82bf001c054815e8e7f001c0548fc68e77001c0548dc08dcf02a40038bde8d7302a46f246b781523752352c0071b6d1a860548f168cbb001c6c541b5800e06d2325c0a918b5191600380a91179190e0548eba8c7f001c70c45fd800e37122fbc0a91ced17ce0038dea8b83001c0548e068793001c05483c88b5702a40038d5e8b1302a466d4567800e02a472f40a7800e029a29cc00701522dba291c0071d21148600389708a33001c42944d3800e2e7a25cc007015235f222ec007109d0f9600388488633001c0548a60844f001c054887083a702a40038c66831b001c05488588307001c0548866811b001c054808c82bb02a442b4153815232e2034c0a900d105260548864828302a453d413f81522e4209dc007108d04e600380a91189020e0548a64809710944c24043a16a2862020ca011422296460a401d879612e2004c01d03de187c004869919a63c840214009803a020c1e68041084a002441d81ef1dc2187c024804b0b7a2b4c37086870d42006c2308b57093e290452a8a6d11be0bdc66a404b879a41ac020c01d02723c84020804b0085002630f80088097187c36980088087187c655853880830104770801d010607bc55c8043009204ec025868720c904ee02187f90ace375c46f4139803a020c0f78ee10c3e010402485bd1572010c370868700961fe459388de80972c9c4f38a41143a29b446f864d06560f9483b40439436375c52a401d9dc2010400e804909f604fc0c6804308223c842128553000e14a43fc8a3f128628d45238a1b1ae6171c1958db10f82176c02586f1016e353a025c7f9070a08fc4f24043879a010c02584f30281012e1e68043132a0dc4025861f0c1204ec09c814186760da209cc4d30a4a15a40ae83688087012c09f8ee10c3e010400e8049079a1f5c11584e1025213cc37c84c50ad2150429281391ff60dac3048a9d0642041c1528385047e010a09cc149027605bc30487d1108904a619d845c81ff079408b81528097063430f83cd01fe012c09481390306079435c8d2f028205247fd86088273187c1e685188253063407f804b027e187c1e687d709e613d409481d303d601f409c86071ff619144ca413982723f5c113837083a70f342fb4129879a1ae40f281d31215012e1e687d10252143c35b831903d601f402584f30bfa0cec6fd817f0a420cec1b8822701a5012e30f86090282012a18cc50f08da1ad430f83cd093e0c642e0807d01ee054c2fe85231c7a135c2f541298fa2187c1e68c550252181c71e8fd681ff060c0f5807d079a16242798511067603fa2c4c3cd0c3e08cc2c440ffa1de03fa2c4c371132a04e4304455b98c218220c1c18d027e187c1e681830a3332ac1b4823321d1060e1e686870a321f4428786b708da127c18c807d01ee06a48468cf7030617aa28cc7d700e2211428c418d8fae050c30f818d0b5632aa0c6c3cd0ab61624790861f0be618fc32185eb0c96006c0c685ab0c7e3c841e6836b1d32196a325c6ab21e9190e1e68e3c8c7f045c35786048be7187c1e687d70be517de71e85ea8b13156c09f87d70242187c02483cd00f621142d58dff084a16242f9c4f30bd6050c71e45eb81da3f5c0a9458980f2401c30240c18152001c1958a67182a11346b58f07090216246a1808d018202fc45587c1191a0fd415c873e8ab71f5c2d58a830ab6187c3028143028214aa2adc3cd0fae156c2d5861f195607ac2798143179a0dac7eb8f210c0e138488445ab8d0e04fc3eb8121164e01c22adc7d70c3e0f340a48139028616ac2ad804a8b57050c30f86050ab713cc290ce3d01d904fe290861f079a1f5c2ad8b61027e))) (q (q (ReplayFast.packedGroup 6 0x61c23480130ba6061c0a888330a3e1f7438087ef1a16321c82189d9075e356a0b2c84b11f905460a889c281a332cc1de83350f9a034452e8b5c817302e40c48164830f004c01585d31966309409940138ba61f340098187038e2a54317418788d2048409985c7030e004c39582f910663f0a17cc12105f1061e00987cd07aa18ba009c0130ba63aac659802b0b2e04ca009c5d30c42061c4f985c70b2e292400987ef0076290c1c48d711409061e1a4839d030d147e6c188390f9a0f0c28f834110a2167c4d84187830e00aa310ccb30265165e3198187101a171c31c87cd1a321cb404286210fde00a47e186f7059a1d3c31285968c6718bc1e7862114461f343f685d3196604cc54d85c70bba1cb44ef87890ef63acc2e98cb302662a6c49b85c71e8a176c3fc8b81099206540a4813f08ba236c6cb462f830e2924234809d0739170e41c810288df104400e41878ba632cc0c381328713174c6598a39030e29241c4839c813b174c0908a9b107202721cec1211472171c2e98a9b152e17721c4c3bd00db01b4167418793921e242e3866d126e3d3474588130ed6177424d866d01c603842d58388813b004c3f7803b1ba61f341e787e916921c042e98cb302661cac7fb8e4d1702104452183cf0f9a1fa41308187210e0da430e870f02de08cc07880c703e2347403e809d073a170c3868574830f0f3c65981330f9a0dcc19d861d06e208cc317802b030e11b4237907f1d7d061e4148187094118be3458c148c3b3cc403b8e0c8c3300547fa80150c3a20f43e686190fd60f641d087ef1db223bc581879902662b5c31786330e062b045034703870e00ac2268ac115122782319c5c7146228048078ede8c5f18bc0ce428f8f821d0c3a283310a6614c414788568c5f20f4319461d802a1f34317872b1d99123e0b98408839716d403488e481431d745dd4015839628a400a848f148e028465985291a0e2f4a247c6190f9a310430c87cd1de6072c6f789cf145227940278015146a27e41d780e310e61f3430c860909d2279405090e30e5208fc4778a0a802b072c3e68613002a263c49c8def10863c0c7d687031c7618a200ac0a10c261f346208a55002a2c2c1e183cf091e1f2430e8e5106891876050885914a9123e37b906c802b184c0e580150df21bec75780c718010056050861303961f3424782cd1e06137427280150ff6165a247c6130f9a31040508a5520da394424741558c2605520e5c0a10c3a1f3462081ca90f3388449e40a1814218747db872b01411f7e103825081433aac05046838d06128a050c469024204cc41c87df13f2028400983cf20f61fbc01d8b070e02293451a8a0b0b8e35c23efc3871452273c23489e50ae6308c1c38a47024204cc6e48a348e0b1be43e88a9c897b1be425e87128aaf0ce42ab411b8f9a046c6728705153916be3af85ae8deb068463040e581ba039442b41438ede3e1441187df15ae050c43c86f513e521e66268ad70fbe050c1368a45184a28f2437cfb90279209e4e38a1307662e5a3efc7df10471dbc7c943dd8282043a0a1cc4d02860f72136cd75189a1bdc3b783dd1bee1ccc208843f090a124c2c584e51d5a08645bc822504da15042f680d501de255c1ca8ba306b11f7e5a08c4d14a63b2c4fd87df13a20ecc6fb84111b1a162a3fdcc3309f216743a947df8c2a208c40490450bcd171627b8c9c880303e40e443dd8dee1dbc389825789ca257a0e4c3d704ad070611b90be82af07040e481568747017443c4013879e20e4009437b8f1e0c620cec9551e0504ce1d183d9193610041d18cb513e21cb4099883f10860dec2948a2d147228fc41c802b12660f744e3819d0dee310c50187f9083e1074437849b1bea04fc5d281d2833b04cc4218a39144220fc0ce43a388020dec099883f147e210c51c8839038e28846438a3b0dee14a43fa875d0b8a1f3441383a30e9e189431085968c4b13044b545c5826620e41bd81c7144210044218a39107e28fc64380171475100609984010b8a017e1e78bdb0e5a0f7402d805e8b8b04cc4218a39107200ac2e2868f08020f3c5ed8a210b661fbc41f8a3f126627741f887fa8b8b0dec0998843147210041e78bdb144220fc2948bd2880304cc41f8a3f0fde210c1bd8529180627c21bdc133107200ac200872d0fbe0dec0aa87ef0b8a19244f841558f9a05521bdc133108620fc6e38a3f06f628822e2c133107210043ef8c1b00561f343f78dd7182e280a200c6130266210c41f88391b8e28843e68a3f005631043f683cf0b8a0dec3e68d5084271bec109437b947628e45928400826704cc01d8a3b06f628fc0818a2102660e1c6438a3886f704cc3e6837b0fae25a2099c7cd06f61f5c0e581330c4a0f3c58346258f9a1f5c1bd81cb0266355c4b387cd0fae0dec0e581331aae27c43e6837b13ba271c1d7896d140608fc3eb81330c4a304a4b6c7cd0fae0f0c49c903f0265259e3eb87cd06f628e44ee89c7020628846258133944228f401587cd06f6374c0998b0516923b643808a0312ce375c3f74967947228f43e68967066e23cc0cecfe7147d04ce51e87cd06f604cc2e2802a826728f451089c70f9a0dec4ee804f13e20ebc676802b12da23bc30c8a03047e04cc08386091a522ed40ce8a3a92db28f43e6837b1472259c2948a3f074603441bb43a39442) (ReplayFast.packedGroup 6 0xd3207dc3b713ba10447908425142603ec4e38ed501aa183c2f384df1442154c35d85d3010224cc02781371d461fe40c9858881f73c840f780fb0c4e2ffc2f784df00b902060998a3d0c42097418a8a2d010227741da81a48103188412e8315145a04cc51e808114060eb40d2c27f138d0206319862104ba0c5451683a1066a09fc04c834d01022424111824b06d212545c281a5042e0c6c77246338c42097418a8a2d074204cc51e8627138e0eb450183350c661fdc2088aea8c67188418a8a2d0ebe18b624a8a3a895b1f546ae434d962a241a18ac315026628f41a68a030936284c75183ab04ba24cc6eb8a410a0e28ec5c087970ebe1e0434083638f961eca1a6c5d304ba18841d08133147a0cd41a68123076a27741188369170610444448a410f122f942568a3b098e0d8a1a6c25d0c420e844e3862d069a0e8a316c62115ee097218ac25d0c4232d40998a3d13ba0ed41d589c7078e280a12ec133147a09744ee83b5138e28e4310831508223c847718a2d01f613942f643158c4204cc51e825d13ba0eac5018335076a271c1d08369045600da12ec1330c420e8451e87f10c5a28b42948231062a280c1d689c707121fe43fa84110eba3fa412e871a862b1884118862d0fe214a418a462d8266188451e862d14060eb4317cfcf138d18b63168a210c4228e419a84951fcd18b60998a3d0c4201244e383ad039e280a310c9f1026628f41d989c7074e280c1d080190c3b0034509460b95ee002229cc9330f121fd43d8855f10d512be0ca842085331bc422e420586462c340998a3d14820c8c7838af90b6e174c49982990486081418c84af1c0a14e2102c933026628f4520820506463c1c2db879d00c6126c2f0c7cb0f6d0a664998133147a29041918f0715f216dc7cb879b0ba6074c18c8183027e12bc44287f51c0a1594622810c840b0c8c7838af90b6e00342e98871047e313c3cd8319114a12bc14c8e05040a14e22efc0d90bbd15e66348b0f0af1165e0908a130a6b1194753452196f628fa1ffc3d701d6053a1edc01300290e761e5839c86bb1bec5a240f380f2183c07943338552006a147c8cd06b904be308860f025d08563e08333051d04be4ff812f140e28140908a0319d2282c3c08b89177506761608140825f18540ce89bf0c1e18444ff86f7140a04845018bc1025e3a541ed40cf97821f44417875507fe1d543a99021042a34a426e80cf0c1904be190812114061a3434487350ba6248c2d98b411416199c6d88cc70ff21b343b5876903ba054c0348149027e227446888e103a6134429b8241025e04ac352845d04420d5432881630d710f6e5a08a0a85af23fc441419d8242280c16b875d0ede282c663819c85af183c30889ff01f21bdc12c8a050b6618546ed89be833b183c50240f981f20b5c6e3819c81f30f6c29081c701f227fa290ca010026282c16b89bf0c3232cc4758a030b8e3e6c5c389e88a3f0bdc20543fb89ca39f466043db87b2302c50080131902282a16bc51f0e5a0b5c1fd89e91f66283432487ef02aa0f6c28f87e105ae1f3431688d71c8628145058a07105633a409943fb87f60b5a28fc2d70c5a1f3477643db96a20b5e3e683db0eee2804009860a81f3283450080130c32281465988eb199e2f4a077ce510bd2179c07780f909ca1bec16b44ff98a21b143fa87f90a42158435c44b398ea28ca000c00f00020c3a257c4af0ce219b44978140895f24cc516867f028112b611883b91c4203542ef87bb0e4a1f541a6823720990d2e51686810cfe24cc3e080a50fed07e655f814883ef04cc51e8a2d01c6177c1d985dd0d0219fc49981f717ae314c1ac84ff0f7a35bc3f984ad095e1fc429487231a061e2439b82f511bd07de0998a3d145a038c2ee89330bbe1fc429481f7095a0b9c259834b06462f946b7873705ea30c452041f781c61774340867f07663a840a488cf11360504448813f03ee0d4c74481f907c907de07185dd0d0219fc58f85df06961f040fd84cf03ee088227fc3b301c62f5c5718359064e0f9420e813e83ef2db46cd8f66811328b40718133147a0ecc3df83551e7e107444c85cb0b921eec499849b03ee05040a4845d03ea1c9c39284ff0112211a0fbc133147a0ecc51680e31266177c2f187bb0f7e17242e58f3f0cfe1a041aa87f3083a191c0a4845d03ee28b433f8681126601a44708141115e1fc429488490b5214d43a487370a0e290409e8ef68a2b186c0f7848688d31dac6f687f687ab074c09f8ded0756201a1e9c3b519d50f1e0f783bb084a117c16443bd801a1b9c4f8439d84623db46a387190676135c28a438991163f4a18acb8d1a350c163d1850e859b1f146b242bb86463a4a11cc3150313023445940c1980a08e406040278cf6009a00bc017031109561b883690c3a0cea0c3c0b70705004e0c38ed90025008e0118fd684a715942ed418780261f341e380131bde061c40e81330cda0e1c015885903122c9c34a86931c9a1fd481e83e9058e107c83e845309362e0483341898f9a0e1c37b82cd05761894553418791de004a04ec25304aa0c141838c288027004c0c483d3013a061a0a8c031005a1782081c9ff1ae22892009c1870b86004c0c3803b2085004e0c381210266004c41c8eab0076040c6e48150861f252c26742f9861e176a0c4c1871d56061c59581870076)) (q (ReplayFast.packedGroup 6 0xc545778a3a862b0d2c1a0835f1bb2284c65a8314869700e451c8341147e2f94208900f190e277400e8a2086870cd41db87d5020a2bf424f811f03e10d067ea833994061f541678a41069e09b2187ca030faa36e4223826d13e20c3c0998a3d138e00e451c8db9088e09b44f883b3177e1a44793893304b20efc1a08a13104e38cc0e988ad10de1ecc3db87630a450c3e01c8a39177e1a447938db913ba354c7ac880684db0edc19a8396828b02c479c82a90a1d00861368b41147e09b437f80211426051419c402184da1194010426d8b42008637f802104da284c187833993e20ce45e0430f9682003451f426d80421bfc0128133147a0d0c61482ab19823ffc3d18fcd082206847f88e2906961394187871b13e2086411287df179e41cc501402184da284c6148cc11ffe068467e802084db290423b8a3f008e09b4115844109ca3ab2136ca4108ee28fc1f08039026628f44f8808506ba09b223bc039147224cc41a442d834200821dec5a90f161ec21cac5c908b90c3e21684e50e360d9c2f642d78c1e3dfa0d7c1af120d0b3615486f71501085e19e885503db1bd42074039842e290401c8da703da290410bc21713e22dec51f800d0b2d07de3b48f7283db085c0f682d7147e0b343b58769077a07dc18780390efe085c4f8893307d220443fc81bf083e050409f88af1726280c22981b503a61edc3cd823f02790c3e0f682d7147e0b340fb82170ebe28ec37b83bd0ed21dac35d8933061e174c31385891ca206141a5807b1efd0d2e3798598861f07b416b8a3f059a07dc0f7821700721dfc1de834f07c21dac4068a2d0d02204c40881bf06960c3c73e849f05fa191c2c987aa86970b5c51f82cd03da07dc040880d042e27c41e08394861f1da43b58933145a1a0409f87f3042e27c401c80810efe204c40881bf061e0d4c2eb8a2d042e27c4040835301ba0d4449987c10696086c37783e4861f00e43bf881312661dac3b481411182085c3af8a3b0dee0ef41f0880d13e20c8c22b82df0c8e164c2b48da883ef04cc51e821713e202043af8a3b0dee0ef43b4876b0d7624cc4e38477082239f43fc830f145a3c443df81f6861f174c27285890e3608644964089938e24cc5168ced0bba172404485e30b6e0c3a23bc133147a085c4f880810ebe28ec1de834f0ed21dac49989c708ee28b467681f70a9a16dc2e48f3f00d21fcc46884cf0bc511de10b89f10dee330423b84f109ba16641a282a3092113c638d85ed0432035406d83550642102223bc07909ca17b47c080db019610221dec933077a284a16bceef03db1d741668a3f05ae07b45884189831204f216bc75d059a28fc42080390efe1f62166c0390efe085c4f886bb0fea3a843fb841f08ed08161918f0683d30bbc0cd41979eb21bb44928c4f1b722efc0df88068073148410b89f112660b3401c8a41077a284c0cb8ea103d1065e0408185083e1fe43fb85b7032e1d74516835905ae086437b88f30e362edc55b4039859a18840998a3d042e27c441d8c6909e22f7401c8a1283d30b341028621042e27c449983bd142630a429c875d0dee1d4c3aa82a90aa2191c3fc841102da10241a284bd0a8e297c00d871b03d240ec13d8279093d05b615482a30a1a006c29e8b6302d9191e4998769027e22a445181410d761fcc2c4864701161a5c1794647842e27c418c85771032006c22b8ad30c6a186c4e3455185520a8c0998a3d03562be400d8a030a7a2d8c0b6829e8a731aec3fb87f50f1211de4998811102611dc453855088ef19fc29c42cd88ee0b322a8c141036a1ec2166ca3b0ebe188410b8a4110760b345f287a90822101c14687e688ef28ec002c75f0009081610b89f116f628fc23b8a4112660ef450986470db208122a6c08903ed081652080810b461e243d8875d0ebe28ec37b87530eaa16342b4854d0546154473e8e5100fa006c5168169040a1d2c501464788ee29045bd8a3f042e24cc1de8a130b4618843c487b10f6e1d743af830d14761bdc3a987550ad20a8c73e8bb300f911de0998a3d16f628fc2d18621042e27c441d8c690072284c23b8bdd190a28ea039c8410b16213425081ed00e5188631085a08c6715c4405462f88c22512310c83b1fc5168622383e914810e561028a0284bb3dcc0cd4217872a290435d83e90b42280c19a83b704ba284c22787d5042d097612e8425196a030c1e380fb0bdf04043a545a1872a29041f48789102206fc35d8ba51bae284c65a89dd047e13563cd819a872b165c2838a3b0dda0e5412e850714761d7c41d8335076e11ac8148c9f09410e562838a3b04ba24cc501875f178a1e043fa8bd50abe1fdc75187b30f2e06643e5435f9f36290218ad00f13b909761af8a3e849716140cd421787d21e24223845110220e5c0cd81c3846e1e6a09bcafd085e318453440fb8c5e0edc19a8d2508f604cc51e80fb147227740e18a21026e08641db84e5066a17b406a87d51169081e2d08ca8826f013c0998a3d01020edc19a83692072104406a87f70ff23d9c09b875d020e1b0c35f88891bc229042638815088e2d5438d41c38386399441241c38386030c7328f2083870edc19a81c3040e0b3c5208c1d088e324c40a86870faa2eba0e1c09509aa363a0d2c3b7066a324c24f81f10386026c3ef839481f70edc19a8d2501f60da423d860f0456) (ReplayFast.packedGroup 6 0x184c00b87ef0f9a20340ba815506ee31046d54175901a005c3f787cd13121cb40424155802e1fbc07c844d0c26359c4f9806109f627242f383a5181a18a2081c10300d6005c3f78619001a27ba081c3870056210c00b87ef160e24e41ec817480d7004c30c801500d6005c4f9883f0032171c3f78d751b7501ae009801500d620fc6ba80190b8e005c2be8b031fde198c7558b871f3d01ae00c866300561a2c5e9806180c201ac50f8013002a1864081802b0f3200644d08b26820700ec0358061143e004c00b87ef02aa0dcc00a87991e26040a0aac06100d6287c009801501f220fc2be406b8b86018403581c680c3371c309806102371f740aa80f880c31f340158315144601841e78b0b0f122044343868b02360062030c0170fde27b4030883f001a0052030c0170fde27b418a8b0707b2018218ac0170fde186476c800d13d90c3e090801883a30cec65584f303a22aea104c6530cca193a0aac03b02aa184c1c38121003230fc1ec865913c2277c674801482ab00ec0aa86590029055630980170fde055483d800d13e905565928d3a808b08244b14017808a005c13a8c8107b5005e00b8013093a005200bc045002e43dc07c80c79462403c4ed40458c2639443e6806f0c26011406385e8808b184c3e68b3b0c12166c6e384f8802f01146f78016808b00ec0158789008a00540098155196629644084045907e011217dc2a3080e102c3e38345210629cc260855a852b19640fe868b048f0064343842b1012153c32d42178fde28620fec02b14a5078e299853110ad076610c8eac830f1e2c5c741438dfe3ea2099cbb5048e07f40088b9a817702ec0c34127970a1c2486b410f8df61f0c4458111077621e207dc4f50035024e37c899880a70ca422e40398a461d5c365401f85ee127a00cc019147e00e451c801f145a024c1f0805313e224cc07d8a3b0dda1e0458c897d14822efc1f48f270d220bbc40383230d6e1f0207dc019147e208c049401f803228fc00f80e59b22050a014c7250e521bbc277401f803228fc049897d14821e2451d801f14061f540148a77046e0c3a00fc133147a014c4f88019147e024c4be8a3b0dda29043c483e1007228e44998323074e2f5440883e90d221a3c2298d91011a330c51081e3113a36d43b18221003d024e00c8a3f0cb2024a05ec13f0ec217ca049c019147e014c4f88a13064a00e451c8a41010a02f4510872f012628ec3c986ed0f821c8c5df8e330dae3c9c4a781d8817b014c01c8a13010a09645208a391c661b5c793808d0f121a1200cc05313e2006430e40a585de201a040c67b004f029c366402188aa205200cc021145a126c01c8a3900a627c40108a2d01121fc42948027126600644ee89110b6e04fc0a0807501021dec2fe4089883a1dac2ae4019807228e402989f1004228b43f88529004e16dc499891109363a840a0813f01120f5c03a80810bfa00646618a0281031f042ee86f10dde039203ac78b021d009e0ff87f88043014c4f8807500421dfc3c48a41004e0c841918a03077e389c6488fc91e71009e02989f1010200e403a8259004203ec51c89331d42009c1a987f90fee0d4433d80a5029204fc3e0887b113602f2013c05313e200e475080fb0f1a1e2c51c8933004e1da43f983dc804f014c4f8808100723a8412c8027147224cc3fa867b0f961bdc5dc8a210e5e138c7078a8d0e3103ee01c8cad1471008603a8259004e014c4f88039147203ec0828ea1195a0082082c5b11d5100860108081126605243e582e304820b9439288130f7a1bbc520838108ba280c05a833d0fa633d207dc03914721ecc734875d14421bdc218402780a627c401c8a39126628ec53b8781004e404c7508cad121d01d602989f100720f8451c893313ba03ec11d823d00ea28ec3c080270ebe12d47b58cad02a60a5203ac0fb046e0f844ee807514060cf422f80210faa0e7c67a811c81f70f844ee8075140629dc51d80fb0e4a1bac6d940fb94060cf422f877f0f12290479c80fb129a1ad4154821681f7117c3e9882910a2124c0a24075826628f402989f1010200e451c89330646403c11f887107020e1451d81bb00421bdc09c8cc317aa1bbc554873f0eba1da40a4845d016a02dc26e8de880a700e451c8133147a24cc1a08a3f010203ec501805300ea041486c89c7024e277411f87d1148221847938789164e2f54394832f04cb1ef4390813782121cea093c10500a61f1418a862c820b01d41f08053068203ec5018039145a14a465a89dd0fa208fc51f8133147a00e451c8933148221847938ba507d22c9c3fc849b07aa0cbc49a407581f6280c50980531bae1f44520405392660d0451f8133010203ec0828a131d4600e451c88ed062a28ec09b8769028221743ae86f714061f2419d82fb145a14a403a80530e361c5426384d70bc61ccc06a8fe880a71d7437b8a13065600e451c813304322de411884bd13ba1ccc11f826504ce13ec1c287af024e014a17dc33b062a28ec37b84dd0e360d842f641378dee00e451c891100420bec19d84dd0bda0d8407e8e290e35041618a8c2b147503ee1a08a3f06e60c5451d8039147224cc3ea8339069629042358889020a04dc08f89c714263f344768ea321c21a1c28782df049a200c07d852886971f541a08a3f007228e4499883507d2284c22381368683))))) (q (q (q (ReplayFast.packedGroup 6 0x13740bc86fb1b65153e29783088a9b1d747c98217064a3e1407c40459a4e39d4022454b813601144c24549989e071a2a2c11b0c05150e271848f00350ebe1d780d08a7f19e47a8453d8612425400c45398e7a319486884fc8a6718ac59b45318d4a052223ac475139d14a63af820e8a4313bc46a88d909a609040c6451b8b662ccc31d86cc87eb1bb43ca8ae085c31cbc38e41618cda171c5f4406b8f3e41da02fc65913f20b844f9830f198e1da403587f9058e017c4f4891f0366058434683f50a3605043ab88d506321b343d685b3048a00a228dc3f5137a0584343865913f20b844f9830f00d61fe481e87d111da06444f586cd08ca16cc41789ed18aa3f321fac1610d0e19644fc82e113e603e4187806b0ff2331c3ae903d0dee1f4402f89e9075a0fd40ca81911c8a1b3409889ef0b66041c4f6851715b10fd617089f3061e0584346865900d606cc4fc8cc70ed21fe4163805f13d2247c35c81410f3e2fd418c4161861e0b8432c806b13e603e40d989f9198e1da43fc82c70eba40f437b805f13d2247c62886c70d72050409f879f02c2074c64a875682c30c3c0d581611f9a16b202fc05f05c31a8c5f780f90a2a2e8c75386a310761f442f88b0313d2111c28389f5061e19644fc83831702041c3368836829b0ce441d846d0636146a02fc9f3061e19644fc806b207a1bdc02f88ed13d60cf45e0405f8cb227e44f9830f00d640f43fc8cc7058e247c02f8119023e26f47e690e10d0e143c16f880280bf247c32c89f913e60c3c663876900d61fe4163813f11b6234c35c814119d20b844f687d308d606cc03a8029046e0e7c4a4805f0642274c0a6860d1b621dec4f786870a6e1912170c9f30fa611ac48f830f0b6619644fc806b0d9a331c74a87f9207a06cc0eb82c70ed21a1c34681910d5a20bc7c5813f0d72006c3bf81d3023e39a417182e503aa0b84392815b0f7a0fd228dc3a11dfa2e8a28cc50f023e047460f851389ee006a1e1c34907660f0c00689ce86271ecc2b087b68593303c2c0424f8626093a012c025006d059e22f82c8828718440b340178286005a087c6f9021d143603b8b28830318e40c0417d8c7205f20bfc63902fd006632f801889fb196c00c417982f20062245c48b003113e62a2801882d705ac00c417182e200620bbc177003113c629f801889c71abc00c44c18d3e0062259c69b0031127634c80188923152400c448f8d56006223ec54b003100b62a18018800f00b40034205874e081223bc6fd0c490b261e082c883a319b46cb416782ce074223ac47d02a900be311802e88cf1f5447e4037877600da116c72f045910b61e58c3488170c3c71a440188ce2dda087c33b021d0fde37e85c487bf18ac200435787720d5a025c33700950f7619e885485e3002c17843db8f8e387a1ecc3b91ed90f563978fe4879f1184827416d855605b21e2c57f044504563b9811487873e9410b439b9da604821cbcda502050e1e28d821686fb40dc0fe437786fa09521afc4d71cfd00d65e98b330cfa19ec75082f3006a159a184c657003106762d981df1122224c42f80510b4e142c05385630f1a0672180c6610031093608c858114b6303c1268fbb06be0c0418487c701ea13043ad43618c1a163c28984f886bf1f5408c83c507350d7637c86fb02390d2e08c8fba8027004c25943418026219a19cc0130db90c5600988c880e3004c03840438026010a054c013015105ee009817a8607004c78442ff8026418a158c01320f10a5e009901e850b004c75242558026278a11ac0131489088e009893e841f004c52541ed80260f7a0e3c013141105d6009884482ab004c52841218026289a08dc0130c6d040e0098a3281f3004c4fb40d180262732066c0130e6502c611190ac812f02cc233829680d727e433389f280c31464442405f8fa213d4279828512390106287881f19b900ee3e88a8f02860aa400d850f0a8e16547eb860c802b11d419e87d3002a0e7c020821101620bfc12880150075010619e84750fa600541cf8041041e0bfc1fe8d2080831f4c00a8d1f067a11d420787d3002a0e7c090806100820ac402f40618fa6073202fc7d3067a11d41cc84931b3100ee3e98d1e802b11d419e8121002a07b420340158fa60cf409084750076017c181801505fe0184644840880c30cf401d87d3019a1be43e4405f9a420abc03b8c608083101c216840e80770cf437d8bc080570d1424740178eaa05b43a940158fa613f2009c06b0026005c3f780150056184c60d8dd71f1203e2015c06b00260f3c3eb900303f900563e6806b00260f3c58540138076040c035801707ee00540098061107200ac02f8cb301a20102030cdd3007701ac1e787cd0076004c00a883f012e10ec64082550e1a241201dc103145e01ac3eb806103fa048400c803b146233a47cd801480c3040c03580170f9a018400a8799012e08d402040618206203403084fb19662e2a081ced900d501fe34184a680d701ac2bd806b024200ac65980170f9a2c2c65e83c310b101ae0358103023627bc03f8155002a20fc6408c4d038e15f40ba41c780d6046c00b882082eb276c5928bd501f105564f78017001a1fba03fc6bb002e1fbc64c8c4d00fe005208dc1030c261f3435d811b002e1fbc62080848237184c08d410380d61f5c0818a2f0c26055408d81fc82ab) (q (ReplayFast.packedGroup 6 0xc3a040cb11087e3e62003c75d00020ce41be814d000e03e41d280d1010204843978e9f072e06ac3b78895013f015c04f84f50c3e044c295830d0b461ed20d5c75d175a0552040c14d06fa020459386870d160586248830881030534003800101f20e941be83a1068222540408c8702a902062d980d1162207ac40987790eba020418687b4800f05343ae800107422e8c1d3816103d6001c1cd81ab0ede2d2c5dd41ab8b661aec4fc81750f720c347d3400782c200041d38ba3029a1d7419c83df072e001c3b78bad13f1001e5d1816103d60df43ae9075087e256c003416180020e9c1be8b111c5206ac4fc414d86fa00040a68ba3074e27cc5bd89f902c217fc71481ab800a0d020b0c339000205341d389f316f627e41be891f0eba09641cb8161068238a40c28789035506c602b872f0b7618c469786e083571fdc24d81ab0f6505861cb8001029a0e9c19c89f316f627e45d181ef06fa247c12c87350f0641d40b0807d0aa62e043408be5202606ae5d282bf0f9505861be878306720e8418e82db187505361be800106720e8407c8235074a03440f7814d1c520d0444a8dad02c201f42dc8f2c82c301ec18e80811025053611a875d00f201dc5bd877d046a2dec0aa800101f20e94068861b09c60fbc7a683968103111c226849f1cfa085a01accc7046900060b081ab06fa20544f481c7076600041cd8161029a28140d5837d006a282c6dc834116021a1c6fb8309005a162a01acb530b66248c01a8cad1d42204c34887910102159a0d5c1c700020e6c4f4814d140a16cc1d98923061e196450586671d2a32b47508cc70d9a1a343b48756829b071c5d181ef13d20e840d58a0d029a2dec50586a9107600344fe84650946129c634830d04161dfc7a541ab82c20fa20cec07d032705c427e416182c22dec0b080010736071c4f483b312460ce412c8a050b6606ac5e98b33032606c40ce41ab940a111c3438189141a1f4461b416180020e6c0e389e90766248c19c82591416058450285b3001a32b47508035037e06245068459061e23046638769028100d64918e95006a35620b0c1c71416111c4f48ba306720e840f78249001a27f423684a3218a127c41d831b06fa2efc666881105e60d043bf878f100e06ac00d84e302c210cc50044e3892212ce259830888db071c5058ba3082239f43fb875d20fa1bdc1c983971c9a0c3c0168be306f90e4e313828e844b089438d428f884e10a47bf4249837e071c5d181ef1416111c4f489230742003475089fd0492283422c830f107623042ea84a30282154c73e4249941627a4750800d037e0ce412c8249169e04f422b88a31159092640786870f6e168c0e38ba303de3cb2105c4970dc90626348868f101e1edc1608b4f031107163458667051d055e0168308802310fc10540018022071c5d18249140a00041be878918422e8c19c80570742187c0ab8089034e07220abc11703ca07140ab84e303a90d7e3c487230f822c9c2e485cb0b0a1a442904011838e2e8c000837d002207940f58789011104be2a1830881132e8c30f833900ae0e84397822d1cfe023c274801b06362b9c14440239f46008a008c1c717460ce4000837d00ae0e843978b3f02261e2418687b70b46187c664852b022e03ea003c3a106722e8c02b872f167e044a000c1c717460924502830f0cb2282c1af81eb067213ec49189e907aa04bc03e83970aa6171c33380890b6e176c034800111a2003426785dd0022001a1afc249140a0c3c1af80d5072635cc1cb439387260ce41d08cb71cca0c6c236858b093d0e4e124835f025e28141878a0b0cce03545b9839686bf0ce41d083928493071c1af85bb0672015c3188b650742092408b801b0636175a124c339038e0d7c2dd80570c622d941248fca86bf2e8c19c80570c622d941d0852d0aaa09261248fd709e60d7a2aacc0f20c914b6318805703de05642eb831d0e5e155429582870a5a01f411284bb01d5182642086e88baf1cbc14445c582e200621d8c34907620dda2e1c00d142d04be0978e528b5b033438945a984620ee482645a782f213f22d0c8f10f41166e11581648b3300340aa45898b12085a2cbce9909f916560be80c88b2705dc26084fc8ac7158c12a455d874a0342054c0a90a522dec0aa454d841e0ffe62782548777003410b40a9815207f4294865902a90e7e6e480f8833f0eec71e80368197135c10581eb07fd02a63ae80a91f261534065819f073e083c08180a9196a03e411a81550aba071c19e845f077e1f541cc89b51aba047c08e8543003613e4184455d8eca1d9c11185b7028236e4793886108a60c62054c2170a9a032c1cf820f112a040c11a8ac10b9617245df8db90d1e1a44376844f079202a445f829317350e7e009820e833f157410b820f0b26117c19e8bb50faa08dc0cf839e8b2709542a4820e8abb09541078549101a02141db83350faa2a640b240cb819615722c7c35d1ead162600680f88aff1bec63e425b8df2137438940cb8eba3e4c10b880d0eba15ec40088090876162c21f8485010a13942f685e70a7a13c40658d9301a1032e1078793042e048c06d895704b613f406590611eae15f653381c68af7309411a4569820201122b1cc4f03f913fe34584fe8ac338942ab454d8a9a1576294815482cb1f540b2455b970a3e222a8c0db0bda) (ReplayFast.packedGroup 6 0xe5c3368515046a03ac71787f5042e02a437b8fcd0eaa00ec3a940eb83ca053204fcd910001023e04d808f112a02a41a0803502aa01cc19c8001074236441cb872f1e9208d40f78023813e008a047c09b006a055403983390002015c00383a1164e1a1c047872f0dee2b641cb86770cda08d413881ef0c6223a467884fc811f2c9c01a80010136001c03983390dee1cbc56c83d502aa203402b80f907421e2460182171026111c075823502ea1a2c30f814703d608b403e808f005a36a20a3c4a30852051a075c6f70e5e2b640f780ea806b001c01a900c852b299c10b4035806a01cc19c8001000e0e8403c8e65028e126440441478c3e015c5518d12806b001c4004001828e0df4000809b000e00d47c98216844b062440941df9126077a101c7890e6a02a45dd41738cf219d4211815d117505ae33a82910bc505a66eb8216828f00040038ad0800300040b5846501360554090800700e60ce40a38341190e3a9c11a41478dee0c0c14a84650fa2143c2f8882f1f9a079408b820302d201f40a382f30a8208940b942f38dee0bca0a3c56b09b6051c0b9430385521e8c3aa42ff8a1e0c1478242f38eb210145e042dd99860b74377845c85bb330c3928723048a1f920b5c09b01ff16240aa400186fa1e2407f816b0136055407c8ea106fa01cc0f7809b02aa088c003800106720e845d288111026299c3438447042e0bcc16e85a3035a1b840a086270d020e5a16ec44705e6088c12c82dd0bc10bce0f785530cfe39f408190c508650b7633987b104e202a20d6cba5102206d440940ff82d606b41be88110b4601cc0f780fe835b026c00080f902aa0df4039816b000e0ce41d08c03042e09643fa80a904e22e9440886950d2606b2156c0bf0ca10a5618e842705460ab2138c6f703de138c3178271084e4312138c1ef04e200b473e801900f909c6858801b09820c220d6c7f50ed602346fc41a781161a5a0b5c37d0136000407c8073046a05ac0d386910d1e06b4124cba5063106c61388728835b026c0aa837d046a1e2409085b3044606b433e867b02821dac3d841ad813603e40aa823504461fd43b4876b195a05020d3c121046a16cc0aa8223195a1b2433d81a71d4205020d3c23503432e94430837b102105ae11a8155195a08d4091816b0d221a3c5d280a682d708d40918ba510c220443c780a6813700041d3805f13f61e2404d841100e60e840d3816b00fa07ac0d081ad1026111c251843302e906b600083a7034227e40d3816b00fa061402f89fb0f12026c48f83970936375c35c8583084106860d0834106b6026a0b5c001074e017c4fd8789035a05ac1a041ad8dee00041d3805f13f61e2404d8411123e330c6eb8ba5102627ac223837508aa330439287290f36089c37784e908ba02d426d85410989069e19c8001074e017c4fd878901361044003831d045e0b740d083410546299c4f541a180020e9c02f89fb0f1205ae58c83751025026e04d8001074e05aa04dc09b00e6068431381ef00020e9c02f89fb0742299c4f5881110261a1c22386e10b461edc1868393093d068600083a700be27ec0038a6713d606847c989f8834300041d3833900be27ec4f982590ff2204c40886bd031105ae02f81ac813700041d3809b13f2017c4fd8073074205ac4f981ef10821e244098a67088e27ac21584a282d7000419c83a700be27ec5d282591e4e2184113808d158622cc3c4881307160dd4014409b872e1fe4336807300020e9c04d89f303de186c24e86e10b460e5c3fc86810cfe0ce400083a700be27ec48f82590fee2e943b587cb197d03ae0d8802281373b8c1cb408988a611542b3407380022e8c2ae80f8806b375c000401982e22d640d480eb08fa0062003c001006a0e9c02f89fb0f12001c1cb80731b220e6a003c33900e60e6c397800680e7000401a83a700be27ec5d1875d177627cc0f787e2800f00d419c85d31746001c1d0802303ca07ac04440238c3e015c689814d02b2006c01181a7167d00d601a800101f20e9406880070eba0ce41d08073013605d40b581e503d6006c714831b02aa1fdc17f84110c5e12820b5c073006a026c0ba823502aa0df400080f9000e1d7419c83a103420c6c00d8249094605ac2268217085239f4714856d06822efc6638687061105ae11a8db9102a083c343868b1c5205ac27e42498eba18bc78e8216834308d425484a705b6111c3178815088a1a1c34581a109f9026e0398155000203e41d280d1000e1d7419c83a103de026c00d831b001a1fdc10b841108c2127a04dc07302aa1d7464f83390002001c07c83a501a200d41be807302aa09240f783a1218a026c714807d068215c45df80ff8d0e3cb204dc3a1000203e41d280d103de0ce4003809b0c36303c0a68f7901fd092631783ba80e71dbc01a8073088e0df444a881281032eec0904073806a0df43b78341000222543bc8339074201cc0408234829b045c68940819bb2204414a8216806b02040aa800706060c3c00080f9074a03443ae83390742053401a420b8f4620ba0f3c1e5187a045c16d8bb103a906ae02b872f17f905360f7883b094e0c6c00d86a903ce1b942b885be800f1d740008007061e017c1d383a501a202040aa814d0d4e07bc41d8d7f072e19b40d5882d08ca2e6410b41ab8d4e13aa0a6c00100be0e9c0aa8113806a))) (q (ReplayFast.packedGroup 6 0x3a2c58c86951a9a0292073cb7b04ae02443b786f7052605b402d8377010a20844f58a151382038c1178df70822162c27080e6845f275c4f580e3124e1bdc39a87f10932283c3bf81b70b662eec0b581dd05821db202dc16d0dee0efc02d872f12ea08bc008405b8ede200437b805b014737dc2c5843d092e00ec01680a316f20a02149c76f16f60b2c04882638dee36cc3ea83bf0ede35d46fb858b087a12145458d5d12a5095e388809104ae1e245a3825f89fa036c2f684dd0ad603d43838f8683d3290c51183e9102206fc85f83f503d1095e61280e501222dec521826313e6095c3248811142a1a1c6d990f121b9095e1318a4306e609641df8e8b10221bb41f481bf088e42fc5fc8a8b05de259427480ad100e0a4c1fc40bd84ae3ab2050c35b0c6902465bd80911a46097c00180a105ca110422184b718e6136479386910f120f8c1f48e33134a0f2453381d3137e281c3bd84b50c7e14fc05e44b7887600f42b48337091210240b88b111f25110e52182d1048f091c5df4441984a4162172caef014311045bd825f0122021417284430d0e02842f883e2892b031c5004443977e160c518444185ca2dec048905881430284172c09104be2dec04282e51bee1574208853a85cb1dbc0488b7b059702146128b7b1f26285212fc71101ca02446918b7b0f12097c6c882cb20b22efc34385f11e66354c299425f81ca02860488b7b0f1212546128a0513be097c73c409196f6024421d852d04623fa465a801d06761e241728f3100f211042aa80a10bfd0b962218092802300446fb40918122167425b8c250b3e1a1c2f885190122167425b859f0d0e0004612878905ca08642f88b0309b22f5c4df8a6713810b96048859d096e167c3438001184a0f143c482590be22c0c26c83e9031216c42d985ff0e5e0b9438a86eb06bd15ae18488090ad6162a172c75d16221ecc0c282e519b21f2a2ffc9ff1bae283a2f8c42b07be13f22f2c11b0ae112de04887890b3a000412c8b7b1b220f141f482cb177e3c9c34881890b661b044f689ff1386035c5fc83230a4212dc39d42cb93ea0b2c4a0459f98e634242c182748b3b024405ccb7b140a24dc521826313e60c8c40886ed07d22b040df84531986249411386a5033502462f280e50172024410c859c817327a44f7878914ce02e22cec0010b3a2c0c1918d450ab916761ad83508123039437b876f16f63ab44ba872f0236417c6d487530efe167c2ce8c210122181205cc0b90aba27aa2f2cb7b0ede3e4c2aa45cb88be31fa07dc1191dae03ac05980fa86f31e241bc881082db10ac22f890d067a330477a8c7f055205b42e545e18766272a2ebc3bf0856117c4868ca5093e0c3471b45cb82ee05c40bc801b0eea01f437e87530b3e055a2e4c9c5076627ba2e2c691100d16fe30a83588b7716cc0c445a18e3e274a2c4c54302c102e634580b8834330942ae40b98cc621840d08b2f0171160e1e280010fe22efc50389cb13ea0c8c40b8f1117ae3d4c1618173100515d65008dd7142105860b084fd02ee006a2b4c43b066e2bfc2b48b60812302441804571861213f469490808abb10ac4048f4f0b8a11f42488751068a18bc63f4555940a375c50a453998e61a2c168c2d114290dde71583768a6737644f4452d88762b72062c32b0b8e058c08480d9018914ae113831908ba05043358e048a3327d44f48dd913d513ae3f880dd10620d4c161842289b328c476e8db8899b31d451744c18de212ce269810c8953043415dc68d09861b1a086c8810632043415d42999b620a643e041478d12051a05cc5c7017111c63ea8d3d067a36cc37c835d02f2169c2a184711f810db619d80ed06d902e62ee80b912b10de6348868f10260d7c1bc82ef064a201a24cc76f0eaa1d4c4b0905f1d590f161e2891e892b27d466289f2886b133426484348927171c337886288db0cf46e88471059111663ea849d1b660d7430344338b7a1384219424d93ae09344e04445837e029221fc49d0c0510d62d0813e83970c4c0e54433805a15d20e5c1cb0f6d101611880cc85570aac01544038cde3d421f5c49d06110f7e0b88e9a8327064c58843a7864a10540c78352874b0c845e0432785d204c643f813e81af035c084813080a70c9c029439f8dee36ca1cdc51918110e5e7e68c1f09e600aa1c9c6691dfd0df60ca835086f7380c1f587c886eb1bf42a08752863b1f4430786a3063903be2f380ef09ca1c2c21a43598bd214f429c85e6869b22b41c5434189f212ca18ecc091322307a18dc7d5066a0e647c1811f0036357416dc34d012a17942fc8b2c82ff01e419a89090bda136408e8a8b01a6100c0bf42cb8eba20247c984110b16285c2728f9c81cf1c6c10c8358817702ec07341478d1a0c6204fc147013e07bc165861b0c110b2e42085710c663a1c21580f9042e0c940f7861b0dc6004c24e409f846a2efc345830f03fa2efc1f48687088e0c2404f856d09e23e4c40482170876124c6ec80851516071a0a3c7350152051c3c082350a6602020a6cda31c160b2c5de41478c4e21040f78ade813f200440282db061213f454f8bb081370e7c068408f9ae6291a039c33b1d8e025201dc02d0eb100d61188d490929005e1b487c706761c6c29e84d720bd001e00b8a688003026c07c800700e60ce4000803502aa023c0fe830f013e) (q (ReplayFast.packedGroup 6 0x9640558add003a3fa465a83cb141a0cec51580d5143a12ac6b980a3149e265c376879719861e841a640918e22016e0088b7b0122016c82081e900b602440088b7b20820cf42e5896113f610ac5248097146e171c3318dc90bb6274426383c10426059c38d81eb1621025e02d809100222dec820833d0b962584146842b017a293c4cb8bab1ed5016e048801113f62dec0508097014a03ec0088b7b012202844fd8a49012e28dc0f48ecb143a251c4e8805b0766038c5eb8f11149e265c6458ac102d60b0c53b813f03ea17f2052ca3704b229244a38a2b04c616cc527899708e20b043db8a771b6a287417180c10f9607d470d4097877e0394238814d06b21f5450e825f0bea025c2a140a180222dec52489fb012202845158d91146e171c3318b8701f62742050c01116f629244fd8091128e16cc05089d117263b2c0528a370b8e198c2498e0517a61b3414c868d03bd02960728bbd21e2293a050c5b304b2251c6e48393146e0394527899714ee0b043db8db5121d02460088a0d0122293c84580a1002202445278a0d13f62dec524894704b20f5c0528a37132e1e5c53b8cc3046e0304515872f00ae0a1c1448219061a39545e740c18b6639a46da838b058222b43e585fd1e45029605080c10122004405286150815030605081230022024452789fb141a00045bd80c1064629244a38a370b8e35cc33180dd1b3e0cb426981b3095103060088091149e27ec506832300022dec52489471b2228ac4cb8ac10f2e2fe4661851b0b9e130c3f240a1802202445278a0d21162dec0088a4913f627440488a0d128e09640508a370c6a038c62982c3132e330c0b58221112e22742fe8f2302a5028612c8b7b002229244fd89d10122293c0008a0d128e364451585b3132e1e5c5e28e69058236d43ae87cb1f262e5c50e409180222dec3b780911f264102048c09102461bdc3b7801113f62834191800116f6292407283d7146e02840ec80a38ede20042ae8b7b0022039437b8a491456028c1c640a18646251c24985c71ae6198c2ed80dd03660aec26387130e5e28ac2d984c90d9a12cc12080a68123004450689fb13a202840728a36804b041c74940118122004406080ab194e0bac115802501d90306048801116f6002406080df0876032c3c485ff17562eea06fc3cd20d61de47c940cb88860f3421d853910ca0cdc758906b008a2d842a580790b29030657780108173281451789df0b8e0eac2ee80d506d60cdc0608a14802300440488787017200441b9816d01962dec0c9808503d2283c4eb85b307e2037c50b8bbf1b723c9c2e2419382da2dec05c801101960964131878903d22044140881282e7089459340b996f602e45218db9088e00440e0809081732dec00880cb0122157450a8e330f122c9c409844708a2066c0e18fc480232dec0e4808500220f8c21580b902da2dec0e480850022000406580910fe23e4c5888193030a07ac0b8893b140e27d44f08a3103520c8c06a835306aa382410f8173084638142ee839511710726008816d019602445bd81fb042231cc343861f09fa0c2466b89b9039208b40d54211819602440fd80570e5e0f5c0088001085631b47c98b1103d605c459f81a901aa064c50389f516be08641458287091a084455041fb8172096400881fb045f31cc2ff85bb07d107ee0b6827508560f8400083c50172096400880cb01221fc47c9875d1622064c0c281eb02e2281c4fa8a251aee06a41918bbb0f7203541a98791057e1f2c0b98cfa8173004405c4193977e1a1c0c9401181961574581800102da02445bd8011010a27ac06f81d99bee10442c5835109c2076206fc55d019a0e32008c6f707ae037c1ea872f0021037e2ae876f10021bdc1c685ff0aaa028e2d980a3009a09f406f850a836f3e844f9416d8196039404880a50b7d032e065816d184a2dec042809101df2e4c50a40cb81de02445bd80cb036e30941eb8a43145e171c56083211a82359a0e0c1c11f8906de61280cb01de2dec5028a4313e60c8c26640cb8ede05b404886f701962e4c0db40cb87aa1cbc02b857f0e26032c26b8110836f2c9c3ea81190d0e02cc306837b08ee40ca0b6cc2516f627cc502832301de28bc49b80011d162e942408319044e22dc2aa84930b8e0c8c1f084eb053103be0488e7101ca2dec29c8091014b185407740918122029405580e785d60edc2cd40a596f6095c04880e702da021405281b709f607a467789eb142a1e0c14941b7814a2dec12b816d06ee000c04280e7012207a4677882113d628544e089d7141e1e0c5df8f27036e16cc34881dd049e1eda0f4c42b07be24320b6c0e716f6095c048837304b21e2405281e909f605b41258183123e27bc4fa89eb0dda2c9c1af86910d1e0cc458c8e3312c9060e1498325030608bc1d98f1107d2104c20a8451089e2f5c5668f270b8207ec1af422f922e08bc4e542cb876635e20c1c32514620fa47b88b2708a2113c3478183163217444b24293942e249c50886ed06f22c62125ca43142a1bb459383e908a2113c125872283d3029404880e70f1209645bd825703d2175c1f48b27050306242d98d771a0224ac4f68a0f064a08be376835e814b02440738b7b04ae02920b6c3bf0856117c486833d0b96329443a90c5095a0aba052c78906e6308452189f3145e2efc6dc85c70dda) (ReplayFast.packedGroup 6 0x70c1918db1004a01bc0d68274804b064c18783231b62072c0918167004a06840d6c5c70cc638143e081b305761302012c1930646072c1878259024618546c8816d045a06b45e981b30d9a0aec34383a71812009405341ad8c2a0c8c47b86650e721a7406a81f306a62d7c20981f8821b015c02f830f01f6000408681ad126e28140748323180e3a840a481cd04ea01be3e8806e839b19b470280e280df1854037869c835b04341f0805700be0c3c07d800104b2048c33383c50baa331c60c87f919d206cc3b4806902ba05240a0813f11a22364470888d10be01440dc81ad04e906e62e38d7303fe176c0dc82e70a6d06b60d985d31b220c7c03a81ab93fe00a419182bb048a074a099c6670cba1a240a380a71ef60502086c05700be03ec091828701d72c0c02f830f0002199c1e282bf001a175460c8ce913fa0aec0d987691b6201a40a088e10632043429b8e930b9e0ab202bc0fb04b2048c038813300ae072c0fd81c103260ccc0e183e902da0c8c22a845310221a3c74f83190312330c13a86bd1c0a0d7c37784d280af048c07d813307c201c412c8057123e1e244f9881107d204140c485bb0b461af44f681ab0fea1fe46c884c70d7206542f189ee80af048c07d813302ea01c400083d704b2015c49b8789140a0fa41918453088e301c75080890aa6213c189408982821f2c0d687b680af048c07d813300e20f1412c812300ae32b4750878907d22c9c08285bb011227fa02bccad078a048c39780570c3e364407582750cee1fe4466841d0936159c3ab82df0d9a006c2d18cae826701c40a781330303078c1f4414f93d2375c4f54133850e2c0c038800105720f143c483e9180e0414750808881f704cc23587d3061e0f5c07d811917263f141a58de71d7e143c6988f37097607940ea81cd1a52335c0c0863d029e01e413781e6826701c41a3813313e6247c5c9883513d50d1e12c833301f605b2199c19300e208b41238189164d04ce038834717260dcc12c8333032607240b386ed07d2113c2288132868f01c41a38b9306650d1e03881fb008e0fa440884470d0e379c3ea811908ee1832199c25901f6003450a8a0f07d216ec59343319c560ebc07c432d846a05545c98dbf042d0ac633382b086171f5418286110c06150c1a38400860b13cc27a8c931bcd0bae041872685cb199c51742d983d2284463d89c0859313cc43642bf9e3a331c50a42b993fa00344f442b388e624a2019c03301a10abe1f08275032d0a96376854f0e85065e4ed819714610a6e00689d7032e285a149c49d0ae10a3673e807d05360f72145c19713750a261df845f011e0a7c2658a8a850f003450a42819726117c19e87d51b6634f437c835d0b4e15441c88b1b0a8509f66dc8bbf088a2ed2073c0e708be023c27b8de684ef117c5f8426388be0cf45c9874b080e329417b84a4811f0cf43ea8d1f080243b2008c011011d097e008847484af00441e1424f80220ae2038c01100e1092e0088b4c848f0044815422d802215ca112c0110e99087e0088dce84230044860420980220a92101c01108f107ee00890e283eb004483641e980222bea0f1c011211d077e008905083b3004480841cb8022250a0e4c011149905d60088174838700445054155802205520e0c01113f106a600889ce8343004451a41938022291a0c6c01114a905b60088a2882d700444f241678022286a07fc01101fd0586660861112160584182839682c32a3c1998ae882b30c240b0847d005a0aa40ac40df82922d3c1778ac301bd056e5c989d0826700444928227113e06344708a4d14ae33140994159868a12fa0a6cac1113214c2073c60f0faa0cf420080e681df0c8c1be8b5e81d31da433887f481cf303c30140e5809e05040a4889110f6078407440e38b8e0a6206fce69005102ce0458b4f039502960088598812303bc4e440458eae1b3201ec11901660b22011c49d0c0d00465bd80230e22008c21d8df70022008c7cd81fd014a071c10780c10022040c11a8023007a25f40fe804502b6024406f84b68123198c82e4045866e10ec590804509122bfa011c659012200440fe80a5038e008c2a640cb8f3e2a2205ec5cd0b9e134c25c81e3028e0822055c6ed0ef6078c3a140a58046039c32c80a481532e1c06840a5802208d40fe8091041e3314008802308e20a5a051c5e113e902862e38b870cde19ac6298635058607e2011c011004610ec7cc81fd015632d4040409f83fa020610b87890af9008e5bd8659002207f40488895015208d407c80230146040c04f80fb0101027e008820f0f4a0efc3ea81fd112a02a411a80d1014237245dd81210e5e1f5469e8bbf10261a1c2238a8b0df213cc26b87c90c1a1c6426282d9023e0e3c4dc84f90566149c00d82770615008e00881fd0122225410780a9046a03e405180a502421cbc05e83d7013e0f5403e81eb004502f600881c703fa02f4060cdd9042d02f6008823503fa040c0688dc9048d02960088203041d028e00881fd0122225405482351b220202050c3bf0856117c486833d136a357463f8ca5218a0aba048c011012207f411a81a1052d0246131801103fa08d40e38789184215740b4405b98f21252008c65900b6024407380110122279c02d843b141a403c70a4097879a07ac07b8158812300440488a3700b610ec5bd8a49128e)))) (q (q (ReplayFast.packedGroup 6 0x211c3bd85f30d4a2b043b6403b80820dcc01c819300e205d40fd81df010a2c9c7938c2104fa1a1c13181c91cfa1bdc023802d00760ff418040418072070401281a90766064c020830f1b9206841df846b0fa60964545809109ba059c1928b9700ce02fc209874080cf0c3c2d886650d8a1b3434381d719460c4c3d8830d0eba127c0338092817f064c0d48dc9034201bc0e5814102a622bc44e884703520ecc0c98d910bda05b406a838b06aa0904110406f8d1a076c59980519b2205b2020c25906e600e40e08025032601c40fd824706663084223816d1bce009c18586f9059211f40c14039804a00e45d1804100a227cc49b8a0513be29ac4e48323001a21c483b8c07070a042c084813917aa330c377845d02921da43fa855f0f610146020802500722e8c028891f00be27a44de89fb13a62c9c2d0823f0d221a3c3dd87bd02961cea028c02500720104028830f0cce20345d180e90fea1fe43ae876b0ebe104420f8417078a06cc034815d02920504470888d00ea06e4086846502c20c8c6618db105761a9405f845c80a32e8c038808500de1e2459383e9078a0c8c348868f08a6301c18c8ea1020a0502020c02500722e8c12c8041061e017c0288937140a272407483231b62301c750812b82a605240a0889d01d603ee1108ae308b903ae1218cc3070a042c423405180720f14020830f0cce017c12c8025174603a43fa87f90ed61d7c20f84170366050409f815300d2217445788d500ea221c46d889d11a206e407582751b2206ac2d98e6907160c7c36682e304820144392822102563cea075c02500722e8c020830f0cce1fd402f87f9083e1dac07483c5028201d40a481b3082e2c0c07589fd1b620aec661831908ba0424749404184b2009401c8ba300e201043c489f313d226f440883e908aa114c34781d3044e216c56185bb0312015401486c100c30dfc09a404180e2096401280391746010449b8789140a20441f48323037e114c6038ea101121da4074825c808301c412c803900820f841e28cad1d421e241f48061020a114c044404180e209641e282b90f122e946568ea1020a022201cc0250072017c235804101f6003406f8a1481f70c3c33387f50ff21d7420880fb002a0cf437b8cc1028a24544988fcc81f70c3c33387f9082e107c3fa876b0ebe1d7407487d305b2270449389d70b86050409f88f300ea0c8407a877b1b62024c1f2821915c5037e00a833d016f1bdc5e040418072010402f80250122095a020c03900be01040068a1501231f4c1df89b5002a11ac047850f1f15010601c846b1bce0c3c33387d30ff210440488015067a023c1f980411f15024602f830f0cce1fe420b841f0fea1dac3ae80e90df2009416c89c1124e174c6c8809300d2283c1d2821911a216cc268835502561b3201cc02500e205d401c891f0f1227cc6108005164e20d44fa868713d6009c13181571cf900e601c8085004a05d40388373012224dc3c481b713be2724408800507d21a1c0df8a431d42098c73e81571d1617544038b4f05de0f4c059409180720094042807106e601be1bb878907d22044348868f1d4232b4082800301be201a030cf270f122c9c08286910b76050440388d505de00a201cc071077e05d401287d5007200141f48a43088e00346f38a15067a009c14482b314e205f201cc02504b200143c483e918422044223800d004e16ec6f385c3141e11f437c82c8804f117c3ea808f1bce123c27c86f909ee0b240568544804b02440e0806f03860c8c01283b101f60c3c6d8816b201e0724023823f070a41dc0dd81930396048c01383e1005604e42088cc306a602dc0308e60804f0c3c0dd81c103860c8c0e5812302ce3604013866901de10540d9821b06a602dc25940278892072c29180390cca169401340398892072c3b6814100723dcc3cf40fb83820ec40b5900f0392011c37b8323047e0e1408390770376064c0e5807103f63c9c5d2881119862f5439483190d0e1bbc27484d30c0a02dc30f8b5f019a3622037c025012201bc3e9846b0782084c5fd8fc505da08dc53b81c9008e2452048c0250246024419c80fb101a0c3c02f81ad126e28144ef8a6b01d221c41919077001a301c6d8815300d20e1446388d9037604e422d87290116337c13484ef022f14043db402b8dee0c0c2328cc10fa2143c4178fcd03ca045c62a802b03aa3cdc69482f2835b00940488339024603ec02f830f0cce1fe420b841f08221fd43b5875f0eba03a4406810d08ca0f140d9806902ba05240a088e1111a01d40dc81610646330c6d882bb0d4a12cc05fc5370632194405f8e9282c31f445038a0102c203346a8410d86722c0c4fe892713ae36c40a98069047e41dc46388d9070a06ec09c845b0e52022c66f8e6909dd03ee19c807101f627cc49b8789140a277c535881107d20c8c43881bf08a6301c394879b0c8603a40cd40fb81f6247c3c489e913a620441f4823f0d221a3c229822706322b0c7598105005205042d9867d15b503ee3c483e910221a443478cad1d4204141e280df0acd0246037805f17260a1c012806f00be0c3c333846b0fa60f045fd8fc51d060c1c07a882f0d0e2f4c76d90f880df0094042812301222e4c0388025010a0dcc3c483e91022111c40d869117f60b7c4034025824603ec0008057061e017c08681cb0326) (q (ReplayFast.packedGroup 6 0x560068001004a0ecc03380150a6a056a00ac00d00ce00541d88005001a000422f80251726023c0738de7014613dc2a385c90df213142e3866d184d019e0068001004a0ec401e825680c30b0409e87b6802b00341d983b100020094187801500c211b44e84061801a000400a83b3004a00145c980bf1395014e24e8580802b00340008025093a160412b400d804a1aec0068015123e017c4fd8789000a0fa440881bf00a603a4745806113d22e946618319044e1a9445f85d9001e05045ea86730dde1fe429b818b0ca1003e5d281d311c622b418c88bf044e330c35280e9000a022409e86730f6e1fe42da818b05ba1944007853680c300141cf89f480a7005402f89fb0f12014c00640398dee111c1f08373067a019c40388ab0eba00e2029c3e9088e00144fa88110d0e056201cc4e31b52006c0168177053d0056012800d0a6a00e400a83e10d7603a475085d500a601844f38a7d128e283411f814106460e0446088d50376116c09c808b19be09a43948117005101862ea8ea101d21e2474588110d2a01841918ba51596214a030c92313aa0504460809080a7175475080e90a6a09640298947141a05241918db10166274403081cd146d018630d828f00c102ce191812a80c3183c2e98259024607bc0558487088e251c506815302ba0c8c44e887d070202ec121822116bd014e12c85d51d4203a41f0878907d23a2c40886870d2a014c40380611ec607bc30d87da80a73a840294061924626fc403824105de018437787248157183c0f783d7218a0fba028c4271982169a01cc025093a00341878015007201444f38a0d01560c8c83b844702b101461f086bb000a1e241f48811088e014407780b3007501461f48789102206fc750849b0b6e014419184531596066c4a8808881df06fc5f58a010f36114c0cd40b38c3612740ac83ef08961c5c11486eb1f6900e67508025093a0034187801504b200e44a38a0d06462aa405580190076274451b8c53093602140a980eb11b902ae187899720920a94527403984b23a841f086bb0f120fa44088039007609d424d85b700a2014e1918acb01110146491808500a500e600282591d420f5c30d80190072281c49d82af1552126c0444015801a2e4c012801506e60f8435d8ea100a202cc2ea80e901de279c4e8839f128e265c8248a4f0ef602ac194814c81df1e241f48e8b10221a54403824105de1c943de86ef159604fc451809100c226ea059c025001a01445c98015093a00ec05983090a5e02fc067d0491a06293a05fc49d09fa05c42c4815709c60a32059cb9306e60f8435d878907d2204402980b300060212059c3e1073e065a042cea1093616dc0a04053837e230447a81a708ad01467508b9308be379c07384ab04ea126c2db80030292014c0e68050801b0034037c02500be27ec00289f50dee1e24408891f13d61b9c1f4844f08a2053c35d87d5033615dc7b9875d1b5211f462b400d804a02140068ea1159a275c03785d501d205040598b0313fa0f8c11f90770a0e3e5c50e81bb1d160922059c0e9027e21fc0a088c10d760dcc0488a1d10760bd423586a3105a170c3bf875f14ee0ba47b540918f120fa4408869508ae3d8c11e80b304d21404394406f801a275c35d830f143a1e241f48811037e01bc4fe823f174a1352037c49d0faa0c3c0068a1d05361bdc3e4806f01e902160128259010a024458180e9180e00347508acd13fa022450e85070b861e5c3af878106c502263c48ba501110246042802504b203a40068ea10baa2b340488a1d10760bd423586a3105a170c3bf9013121e29da048cacd1d420504457800d04b200143c483e9027a170c40884470f6e09346f381b509560904030408584b2009435d808516060c3c603800d1d422b344fe8a1d174a2c9c57c8789033607dc0444085804a1274187800d143a00141f485c3088e379c037c47d0611019e1f082df059a201c616403b8c1e338c22c803a80ab01dc15187731ada0bea028c3bf08be2a2c1a0808e808320ec18e401585ea005201dc60f052500661eb81ef04e238a42148018807312740f783ef0b261b8418483cf0b1a006a012c0250072072c0e0819303520ecc01d81c3064601040b5823f201e3e5c0e48107021604240238051031a0c3c6e481a100ce059c6c0805480cf1f4437b83031aa2143c28b80cc80ab0c8c0e583b3047e3e5c085810900a206341878db120ee2e5c22480670a461694332879f0d9a134c0928e0880a32c9c793832f0e75010601c81c10076070c19180250352064c0e5825900820c3c6e48db103420154037816708ca021416085b300a102163e8824b19461bdc02382fe80df0c8c1d98413179e3a24162821d056e061c269879f07d9015618782590766072c02a86b307260774077868d0d1216cc06b813b0a420baa02ac30f04b20c8c1d981cb00de015466180610b4a0c4c66f823880c3054c0a4889d01f5015618781cb0efe092c43488470dee011c29181410862199482d80ce808307041d9819300e207ec1238333164e11542298f270312089c360885f158601540308028807700e40e080250352064c020816b007611ac1d980df02ce36041878dc903421f4c1d981cb172e01bc03385b10cca1b143438ca30be60a443b08de1039205b410586111c060e6a033c3b3172e0c940e585f70292) (ReplayFast.packedGroup 6 0x1b9a048c001076e023c6c880cd1c7a0592047c0010ab63882013c00d004d018e0158d9100c60236307849d006615c2031cd910056003c0018063019a022c41a85548117000419a87d5076e349471e847b08ce24f472884f10bf202b2031c015006a013686983e8806b00041e5823112ba03f47148034802b00041e5823112ba2e14412834f0635003e493800f142200543368e4d1e9a171c163825300d100fe000859101850056000800f002a1aec3c4800507d2204450b81bf0dee00fc507808513fa2e940cd80630f3613b46ee87b7046e275c026830d172902167c48000807f000435d805f007e27f47908ba5003a066c4a889d6802b00345088927142a07a45d687f9058e126c2108195032217747aa86cd0f7616cc1af400f8002249c00a8a150c1e2a147bf82b500f611ec4fe80851d1636445938789000a1a540078a1704b203343fe40898676025482b40858002183c5428f7f00f611ec0158ce3052500566c88a0f07d200ac4e089270b662c9c2dd807f07e21a440278207002901fe3c485d880df000431181ae80c311341958c151e0e20640304069801a39342578e4480c312040cd405f80021f5430b8979158a10fa019c60f006617a202ac0010772183c4bc87d5066a100404c8c0f003605fc30185b909ee3ff40394033893a25e42cb402b9f9e0002013c66709fd00361a4800180560004006892100650036006815500aa040c015800101f2017c01383ba80bf08d40aa8677065a171c0544027805600040068b930662009c12a4055801a00ac00080f902aa017c1dd402b806601540154057884e2ac202ac00d00aa03e2015c00d00660c3c0aa82350cce00ac0348154805700cc187800d00c2040c11a809b001a0554030810300ae00cc187823500de3d1c015406f8eba331a030c06100ad01a629487f480c3003411a8033061e05540308ce9041d018600680f900661f443a784dd00c235446c780cc80c31f443a784dd0dee037c0e3832308ca0c3c0aa82350cce364409085b3198e1d740498713043209e413d8351082232ea02bc00d02aa00cc18782b1046901560528535042d00fe3b884328067003402a810303fa00fc07c805700d201840818155038e2e4c0194069801a1e240aa849d00d2014624e806f0a1a11f4248862f00a101be24e8157033901a629482a5041d01860aa81fd044601843498695174a021418c4061964e07f202ac00d007e07f40aa860f00ae0a3c02a803b00d201fa02ac00d00c2095401f860f00ae0a3c0fe878917260fbc0e3823f1026111c02a8bb5041d018601f8057001a07f43c4815500c200ec037807f841e16bc5df406f8c1e0a3c034c60f1daa394406d834516b2103462e82a31efd0186307828f187202aa02bc00d01fd00fe006803f052e07f43c48175046a055402b8061020619dc034837303da1fe44098411088e128c2508ca50a3d01a611a81550cee05d40e38b8d04c5018602b800d007e0a5c0fe878902ea08d40aa805f03da204c2238d9102420334643820f0dee35443e2806100fe32947ff84090962361a030c7c517ba0aa417e840f194a129a02fc00d046a05541cf8529198e0a0202bc00d007e0a5c0fe8789046a03e411181551726071c409844700ae01840814057801a055474f8121190e083c30a8d9307f61a7201fc00d046a03e40aa803f020619dc02b80d11806085c02f81c71b92009a02fc00d02aa03e411a86770ff210742db81fd0446126c0a0805e80c3021402fc861174a3c9c18c403f801a08d46c881210b6609640fe878902e500e618f88cb11a2074c2c38068804b21a47974019998e1fd43368a2e802b3c9c18c899b02810036012803f0a6a003400c816b038200540d481cb03f606344088813037e017c01c81c280bf0ecc191823f065e1e6c09b8f96807300340c681fb102200fc1f0802506e600e4745827d073e072201cc18d03f6204c0df80bf00de00e201fc00d003207040b381df064a017a01cc18d07c20dcc01c827d0391006601f8259001a070400a81a90766072c01286bb0a6a07ec0c6881110261a1c0df801903860c8c1028cc300c200ec7458db10632074c269888f01ae3a240c881e080c3070c40981c1035220440df81cb0342089431a80a10586066c1108063113622c403040198a6a0634409844707c20dcc1df833d011e039c3ea839916fa15dc0d08107046e201c165872900323d8c280816c807f00340e08167064a00fc02fc30f001a00943e886a30a0e072410f8ac109d2171c301860f034100fe00681c1002a06a41d98167172e00940fd818d1022204c5338e3303c6204c0df868704b21aec3ea801902da00fc0e9808d111e22b445081e100c2395c7b4403f8396018c7b9858507ea140c16085650ed900663ea8617060a180a00ac025003214d400c800d038200541d8816b004a07ec0c688110d0e186c5c981c3047e06c47cb4019801a00540b5802503be00fc0e1900f0a0e072200ac025002a14d4006818d03f6005409181c10396009401e800103860fa44088323088e06fc2298cc300be068400c8db11d16124c259852b01ba20c4161835280331aec00c819b00df161410f405f8c360a3c0554015801a059c01281ef001a186c01e81c31bae121c0c6400d802a003402f89fb000a27d4037839f000101be00a806e80cf1a84326816307c9))) (q (q (ReplayFast.packedGroup 6 0xcac0e5824b03920b046618ac107ea02f201cc001066a0b3c479823704960842014c0a7001e0c3c01480030072019450a89c9144628bc751866d0b8e23e42ed84350de21f3a032c029001e0c3c01c80190eba029c08d866715ca035c16380db11da33a40d980e9012601940658bd30b661a1c3e8860309d234a42818509098e013c31e89e081270004014800f061e029c01c801915ca0b1c06d88ed0006199c06b80e9028210443ae8fe904622b7406a80cf06422f4c6b985b3028e00945004039814e00a4001800f061e00e450a89c914463a8c07480d3140a0cac6d887d101261fd41de867302821e7c1c181090105024e000875d0ebe290c039c03511e6033412d833a807300042e980a70052000c007830f198e2b943ae841100ea01cc066825b067602dc663876919d2199c50b8ff713c228946bb8d1111da0cac0278025057600e4284407380023fa411883cb012601ca03ac00121ce04b406180cd0456096c04a40298002029c007830f1b2200640018029142a27245178ea30f0a1da43af85c711f2393472288db0292104406a81d1018640d414c4029800213ec187866715ca1044163801d01b623b406b864b0ed2234c0a08149119e06cc03a802917d6171c2ed8ebd0e8e133a06bc001076e01b2069c001066a1f4c167823711e642fa053c00101a6064c0b38123001e0c3c01581a10cc600440d9805503860024195816d057608b43668025031e029a069c0d30246003c18780d7019a00ac00c875d00aa03a43b580db00ca416451786f70cda171c17c40658cce23b40d980cb00ca16cc74a80dd8d9a1a343ab40cb93fe24ac4ec832b0282032a06dc9271422126c03440d78002003c02a800881a7000405d83d10246003c187823111ce0e2400c875d0e36131c06987d308d622244128d5d09b60442069c00f061e02140698913145d034e000800f061e08c400c875d019e199c57288ed0822106456e8fe9064203546b9892f1402340415d80250265033e4ff8a1f0caa0cac2e38272817701240004083865634dc1c1810b0105022e63a81a0810b07a463c8a1080ab3eac0004053865627845128a31047e19b42e385dd018a3d140718c2f07a6038415e8148801f0004007818d00a607ec02a83e91842111c0f1824f03260edc3ea803d04da2bf413082371706084410c8231015a097a02ac00f031a059c02a8dd703850156007818d00a607ec0358001076e1f5402a8d3d02c901ae610819280a7003c0c6805307d2111c0f180a502ea0182029c00100a6003c0c68181002b00040ba818d015611ec00a8e6500cf033404540338dee0212007c00f128e287401980e91d4601ac39a80bb146e19b42e387851c9a1ffc46d8411029200fc506832b1b621f0407186f102c6019c6c28bd8817701ac0388035016700043078a850ffa3644066408d80020cd41db8d25016611ea035d049149e265c3fa87f71ed6340c37683e70c821f02019c00f143a00cc0468a370ffe251c751849b029205043c28a0d065601c405d8a2b017e279c276806a817f01c424e894704b202fc0ab9049149e265c3d987970f9502fe0008f2120162b7419d853d0a5e11f406740bb8002233c4a384fb0c16274407585fd0f821bbc26785df08b90236000807100a7338c13f808c8067003c50e8ea300e2251c0198a370ffe126c0a48001146e0edc19a89470faa017c0298a2b13a2098405a89e71bfa119c02782190956099c45a823b01b2117205ac001076e014c130849d00be1f5419a82311c4210042d48b830202230c6948300806700cc03840b389ca01ec37b8771005e0222051c00104620b82044c001158e101438d4063940a248c013402d8002139426e870f0111003e007802d00c6375c19f40638002003c031802d01460edc01e826107d202140b284470b1d02b600086f7007a0edc3ea861706ae25e402c8467158a135c16486030a4a0fdc2a086d50da6324c5b4403d80022bdc01e83a2814705d41f4844700c21134593868b1409018600083350faa0edc055847b00f609b47428afd023e2e0c0f8823116e900b60008063001e028c35d849d00c202945938923140238cc3c4800507d23a8c24d87850ffe281c0a085ab0dee06d42bb89251ee61edc37786f10eba0c341f28da908fa00b405a8f210aae0a843d384fc814b00041db805304c2029421c90e702c902960008053076e09843ea8335093a11ec1f484470732047456484f10601028e0008063001e05d40518b270d0e15d40548003015a1bdc052807900ee10e405d80bf0eba31dc23e833b15ba016405980a10b5902fe5d68554817700042ab810109f902ce00080790dee3ec403b8c7708fa124419d80f109161f2482b80d30bf618040de90b6814b02942f240ad906a0b42052c0011c5202b42708e59014902b6000807d022a378c27e85110a3a4202054c00102ea0f34004804d002e01dc21c80f703d63fa46ff4017802e38a404d4017802e01f43ae8773175a0b42051c0010faa0edc0518261015602a408d83e90f122c9c223868704da38c430140ab80020edc19a807708723bec8738dfe815300041db87d5066a11ec1f4844707320d7408e84f10591029603d86f71c5200b463b40a38002043c04240a1a0be0b4c273409b8dee00b4858812e802f0004790807d0466000400b837080c7003c031802b0006) (ReplayFast.packedGroup 6 0xf340048337084a0dac06a887720d60da4106886501da436400581a1031a003c00881ef078e005c0ec400b80020f340048337084a0dac06a887720d60da4106886501da4364007800b03de0f1c7228a37092a005e00080790012109419b83691c523c641ba8f5f0efe30ea005c001001e0024212833710ee43641e6812300e205d4029800b038a02e2007c001079a002419b842506d62194076800f03de164c1a0862f010e006a007c001079a002419b842506d62194076906b09e221dc03d8369041a136c26281751bfe3b9c0f28512801700041e6842508be128417b827680130004005800f074200740048d23059e005c41d8025019a38f4128830720a5009601780d6802f0004005801d001e002469182cf08d60cd405e830f074200fc00b8d2508f601ec7928ae508220d0a00bc001001e0e84005801d001201b46914009803a002c007800900aa031a004c001003a002c187800f074200ac00b8009004a171c3368039107607bc2ed87f9098e104416a816f062900e6000800f003a00ac00b802500120134005830f0cda171c1c381230116176c74a85b300321fe40d180310d1a1dac20d8044803b0004005830f001e0e8400e80390092031405385c70cda08c42ed84c717da40b2024c00100720074005830f0092018c0b381c302da0cac28a80010342171c11881930022198c06a900b04e61d743b8824b1775018e00585150002002c187803900a6012400783a104620e2409180190eba1da43b5871b098e02143fc841108363fa406a8e45125e28bc68080dd20e100e6000801d0016239c01a8d910052003c062806300160c3c0418065075a344200ec0010016003c1d083351112005c80a80010016003c1d0846b066a02647108b850635005e0008fab0017003c00580171a46007403380bd016e00e405240678002003c1d0800b003a005c691826102ea0004055847b00c2119c64986f90a0901364ec83ab13fd009618b89da802f000400580250012017400780c704d60e8403b80cd002e00de00081ef022a38f437b861b012e17ac7148e62802f002c012800f018e09ac1c3801d0116005c0548574804b00f4005800f074201c400083351d06312408c8c8f006e067c2238285166a0a0a00ec0010016003c1d0802b1a460cd4692847b003a01ec16b401d801e002c01580b7000200fc1d08d23066a349423d80bd1cca024c033400b84b2003c00e8025009a002c47d80a7164e018c3ff8e331bae1e2403f849b1246204c0a087cb036a1eda031c095001d002e007800b003a00941d0806300ee28745068a372092293c3fb8b8108361064336867f017d01de1f480052121018e000861b04620e240f7806300f61dc438d856f09b60f6c370836d181e0a9c0584063800208c47908add1202265419d8e2900fa10b423b829d0e6211fa026c0cf03190096005800f07420004118895d01fa183c7bf807b1ca202ba00ec001003a439c21c8e2104620cd4005800f07421f5417884011e622e0c6078a8b06c2121424186e4803b00048738f210872002c6c8860f0111005e0e283ad00c5002e0008071001e002c01280830742031400e8b270d1608c404880a7009a2eb400b86f70eba01e403b80a10e350246038800f0016009404183a1018a007412c8035045d007600082310e5e00741ce8f211fa61384051875d0ada331c29e4089800238845c284e504020222012c0010462002c012833502ea01c400783a10faa024408d80611706111c59c402580020cd40058071001e0e840e7872f04620f645c1834f16a9002e000800b009201c447380cf009a00944818e28804b0004024800b11ce01c40678025009a2c9c3438231001e0e841c4871b20be032c04d8cfd06023a6480540cf83c6091a065c0710ea6013602682088017000419a8071001e0e843ea8c8f1d0604640058447102a1a1c30684f70621031e0b583ab038503160e183ad035102f60b583b5035101be000862300de179c2f484df203502de4f383b513a1029e50083ad138902564e083ad13f9024e0e28027076a246a045c9df07562812041ca05075a272201fc9df076a272201cc0391c9a104401f402580722af4012407380023964389871b0bda179c04a88bd06ca0d9c2a086db1cdd00e6497803880a719b417240418ac2000201cca370dce2842012c071004e1b9c50a400f8072059c012800f00020c3c283824b03920104045832b03862314108403980720094007830f00e6024c001808301d20004751830f0a0e035c053866d1c8a39345c080d50822272c5038fe900a5029e5008a311fda080c8078797202619cc3e54093804a003c283800f007201cc06b830f012603a475180a70cda171c0a887ff170205244e58a070656031414c40a78002280451880c708de2f92049c039001e0c3c5088a170cda2e02041c039001e0c3c50880db0cda1dac3fa4073804a1454007402f800220ec055847b00f600ba014c001005220ec351860f15e203cc6d08fad0dbe320c119843706dd01964918a0720fa1e045f28b810dda340c20d8641042900e60078041004900a613f8000804b003c053802902ce06a40c981cb061e00940d085c70cc600440d980d90072070c1958db105320aec0418449044d00e63e88038804b064c1878d9102da08b41c987d10072070c195802500ca0004023807280cb)) (q (ReplayFast.packedGroup 6 0x142948113000d0016001800d0066001c18787d10a0e00440058005019a028447980a7001e02c437b84bd18ed00160058507000600041878103042e010c00c800500060c3c3e886f70ed61da455586f10dde057c47980a7059214bc5ec40118002001c3e886f70066071c0068255047e00ac5e080d1014e036c1d484dd024203340278f610e3100360008033000e01940218035002e0c3c283800c801f1d7400c400d8002000c0818019000619b42e3875d04e5001e00081fd002a071c003820f001a01941ff400d800203040e340078002001c0908011002a006c06680b1038e095411f805d03fa1e2400e8103001a33fc0178025046a003c61c804c801f003c01c80370201003e00081210742003c0688101009e3d8401f401d800203d42bd401b8002071c0fe806502d1005602a800700220054066801a802b0004001809901aa023c7228102802300040fe8011041e005412a8549000e00540668055003701b406e40158002000c00381210022083c643823503fa019410b80151bb2071a00ac0df003e03d405a401180660394006c001013d001e00a80070013000400185291b220032003c001000600546c881031e9a000c00080090c2e1bdc0088015003a071c0fe87890eba1dac3b4801b01c6008c02c88130042111c27085bd000e37c42924021800a00bc3c48ba51d16204c01084470632015c84c81408047009437b800f019602f405c8541059100460008011012900760018001002a002400e8529001a01540248067018e01ec07a401d8012023402a803d010a02b200ac0090002338c30b849d00be02440e38015041e007400b80bb0e5e004403f809b004500760008562802b000402f81c703fa01440b44009800207f43c482351842000411a8d91002a000c000852900110056000801503fa1e240728001052a071a00dc00101010056000817503fa1e2405580c71cca30e4030400d9e9a040a004c00100062eb408140058002088a001c15500030014001800900020194079816b0386403c0e4800b8dee1f4404b40058012000429a80050012000400180f300ca0c3c00583e10032014c24a8eb90ed21fe402d85c711f200c4041400580060024032800108ca030c17b802501c6001441d8578800b000418786f70012119400c875d000e3f34067804a80070024000802f1782036405785ec8003002c00181a9031a072c0048001038603140fd8b27048e1154032816b047e0cbc5ea879b04ca1ca2000c0f300060024032816b031a07ec002806b0002070c0068d3b0391003600480650dee011c04e807301ea024c01680b0800300242e98000800b000c0048065031a001407381f4800b00240328025002a015403c806f003601dc7bf80750da21b3c16a4003800a000c005800900ca03cc69140058006174c005800900ca348c000c45f0001000e001800d00120f844a39049149e265c3fa87f714ee3dac68185d903320ba42ac81308007003400483e107d2111c032802701e2000c002866d0b8e39347a680ef02a21da404140038012011400683e900ca111c0138c2520b2002c01783e10c1e03d405282b500f600746c88087019a02bc05180030eba1fd43fb86730ce2022a013c0090016009403280c3009a0bdc0b8802700760404020808902f201f427883ea804f05d4844400d801a0024022807100a203a4506894707c201944f380b3047e28dc2348068801b039c022800907c2019400680270cda171c72680e11e99009e4978a010f123a2c1f48ba508aa018a006c00900ca039c00585d3016636440668003004e02a407587891392288c0c285d901d20032031c22713b6280400589c517d62f5466187290dde117408487208037009403c80bf016e031c3a5801b019213c41844045808a174c07940458066002c00483e1000a01144a3904900e2293c4cb87f51ed600ec53b80e90bb219cc193404587d2111c000c0330faa002c004802f004a019402a8079017e018c06b804501da01dc06382d7015e3c9400d800101a503d630780a505ad01de03d801d00ed03ce0048025001617bc05f40f1801600241f089d10516272a077c5c7080503b600483e1032e28da025c0250096118c15540eb93ce009c4ef40e7801203962c480e388c20aa406140e18bb60b1c018856500d1008634a8020800b28dc0028a30801b0034072400185b60002003c0070001037e873800081bb059400040db8286000206cc1270001035e136800081a7069400040cf8e0a0002065c8650001031e23d80008187246400040bf8186000205ed06b000102e60948000816f04b4000404b80960002058c115000102be5c2800081531ff400040a786760002052ca850001028e5638000814339b4000409b9e56000204cce210001025e54e8000812b05ec00040939e7a0002048ccab0001022e006842081131ac40004087a0ae0002042c2610001020e00686b880ff2e0c0004079885e000203bce4f000101b671e800080cf34940004065996a0002031cafd000101561db8000809b29a40004049866a0002022c369000100fe1b7800080730dac000402f866e0002012c4250001007e21b8000803b08cc000401b8456000200bc231000100461e58000801f0f34000400b8002002419b8425079a41ac432887706d601e4076800b061e2bcc232817d1232079400f400b8002) (ReplayFast.packedGroup 1 0xc0008007000a083c00580090242321c11a85350002000c0218121190e08d4187802900250026004830e8017001c49080010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462270 : (runProg 6 (evenMask 217) (s2462270,get4 s2462270 0) p2462270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h52 h56 h58 h59 h61 h64 h96 h105 h107 h110 h114 h115 h120 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462270 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z4066,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1466,(R u107 Z2216 107)⟩,⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,Z998,(R u96 Z1614 96),Z2348⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,(R u71 Z1150 71),Z1806,(R u114 Z2568 114)⟩,⟨⟨(R Z631 u69 69),Z3976,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1973 7),(R u56 (R u51 Z2807 51) 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3255,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z868 u50 50),Z4104,(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1502 u32 32),(R u107 Z2259 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1037,(R u96 Z1635 96),(R u107 Z2413 107)⟩,⟨⟨Z521,Z3908,Z521,Z521⟩,Z1216,Z1844,(R u51 Z2610 51)⟩,⟨⟨(R u70 Z667 70),Z3994,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,Z2005,Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z3306 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z911 51),Z4139,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1525,Z2281⟩,⟨⟨(R u1 Z383 1),Z3608,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1073 6),(R u65 Z1679 65),Z2444⟩,⟨⟨Z558,Z3934,Z558,Z558⟩,(R u121 Z1258 121),Z1884,Z2719⟩,⟨⟨(R u71 Z714 71),Z4018,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1407 96),(R Z2061 u120 120),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3372,(R u6 Z257 6),(R u6 Z257 6)⟩,Z963,(R u96 Z1562 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z434,Z3670,Z434,Z434⟩,(R u7 Z1113 7),(R u114 Z1731 114),(R Z2483 u110 110)⟩,⟨⟨Z596,Z3950,Z596,Z596⟩,Z1303,(R u6 Z1921 6),(R u56 Z2756 56)⟩,⟨⟨(R Z763 u32 32),Z4043,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1428,(R (R Z2142 u58 58) u170 170),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z4074,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1477 u125 125),(R u107 (R Z2220 u105 105) 107)⟩,⟨⟨(R u7 Z295 7),Z3443,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1002,(R u96 Z1620 96),Z2384⟩,⟨⟨Z477,Z3896,Z477,Z477⟩,(R u71 Z1156 71),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u114 Z2577 114)⟩,⟨⟨(R u6 Z638 6),Z3980,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1978 7),(R u56 (R u51 Z2811 51) 56)⟩⟩,⟨⟨⟨Z35,(R Z3259 u125 125),Z35,Z35⟩,⟨(R u114 Z878 114),Z4111,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u96 Z1510 96),Z2263⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1045,(R u96 Z1639 96),Z2418⟩,⟨⟨Z533,Z3912,Z533,Z533⟩,(R u57 Z1226 57),Z1849,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z682 u110 110),Z4000,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1383,(R u56 Z2017 56),(R (R Z2855 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z4146,Z925,Z925⟩,Z1545,Z2294⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),Z1695,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z564,Z3938,Z564,Z564⟩,Z1269,Z1892,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1411,(R u57 Z2072 57),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z976 u52 52) u148 148),(R u96 Z1566 96),Z2333⟩,⟨⟨Z446,Z3699,Z446,Z446⟩,(R u7 Z1122 7),Z1746,(R Z2487 u110 110)⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,(R Z1317 u122 122),(R u70 Z1935 70),(R u56 Z2767 56)⟩,⟨⟨(R u96 Z775 96),Z4048,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1436,(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),Z4079,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,(R u107 Z2251 107)⟩,⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1019,(R u96 Z1625 96),Z2392⟩,⟨⟨Z503,Z3900,Z503,Z503⟩,(R u56 Z1170 56),Z1828,(R u114 Z2586 114)⟩,⟨⟨(R u6 Z647 6),Z3984,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1365,(R u71 Z1993 71),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3291,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u114 Z886 114),Z4118,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1514,Z2267⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3547,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1054 u69 69),(R u1 Z1649 1),Z2422⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3918,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1234 57),Z1860,Z2693⟩,⟨⟨(R u7 Z694 7),Z4010,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,(R u56 Z2025 56),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨Z162,Z3322,Z162,Z162⟩,⟨(R Z947 u115 115),Z4165,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1550,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u65 Z411 65),Z3641,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1095 70),(R Z1718 u50 50),Z2468⟩,⟨⟨Z575,Z3942,Z575,Z575⟩,(R (R Z1291 u58 58) u154 154),(R Z1902 u69 69),Z2736⟩,⟨⟨(R u71 Z730 71),Z4031,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R Z2086 u43 43),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,Z984,Z1571,Z2337⟩,⟨⟨Z453,Z3749,Z453,Z453⟩,(R u7 Z1129 7),Z1773,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z616,Z3962,Z616,Z616⟩,(R Z1321 u122 122),(R u70 Z1947 70),(R u114 Z2785 114)⟩,⟨⟨Z787,Z4054,Z787,Z787⟩,(R (R Z1452 u61 61) u157 157),(R u107 Z2201 107),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z4087,Z845,Z845⟩,Z1490,(R u107 Z2255 107)⟩,⟨⟨(R u71 Z310 71),Z3489,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1028 u5 5),(R u96 Z1629 96),(R u107 Z2409 107)⟩,⟨⟨(R u107 Z510 107),Z3904,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u96 Z1191 96),Z1835,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3988,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1371,(R u71 Z2000 71),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z3297 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z4132,Z900,Z900⟩,(R u96 Z1519 96),Z2276⟩,⟨⟨(R u1 Z373 1),Z3601,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1065 6),(R u1 Z1656 1),Z2432⟩,⟨⟨Z554,Z3924,Z554,Z554⟩,(R u121 Z1251 121),Z1879,Z2706⟩,⟨⟨(R u7 Z701 7),Z4014,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1403,Z2039,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨Z188,Z3328,Z188,Z188⟩,Z951,(R Z1557 u32 32),(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z425,Z3651,Z425,Z425⟩,(R u70 Z1102 70),Z1724,Z2478⟩,⟨⟨Z579,Z3946,Z579,Z579⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1914 6),(R Z2751 u125 125)⟩,⟨⟨Z743,Z4036,Z743,Z743⟩,(R u96 Z1419 96),Z2135,Z3083⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3413,(R u70 Z278 70),(R u70 Z278 70)⟩,Z990,Z1576,Z2342⟩,⟨⟨Z460,Z3756,Z460,Z460⟩,(R u71 Z1142 71),(R Z1795 u115 115),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z625,Z3970,Z625,Z625⟩,Z1333,(R u7 Z1962 7),(R u114 Z2796 114)⟩,⟨⟨(R u1 Z800 1),Z4061,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1459,(R u107 Z2205 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3206 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z4068,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,(R u107 (R Z2217 u105 105) 107)⟩,⟨⟨(R u7 Z292 7),Z3425,(R u7 Z292 7),(R u7 Z292 7)⟩,Z999,(R u96 Z1616 96),Z2351⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,(R u71 Z1152 71),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u114 Z2570 114)⟩,⟨⟨(R Z632 u69 69),Z3977,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1974 7),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4105,Z873,Z873⟩,(R Z1505 u32 32),Z2260⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,Z1039,(R u96 Z1636 96),(R u107 Z2414 107)⟩,⟨⟨Z527,Z3909,Z527,Z527⟩,(R u57 Z1220 57),Z1846,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3997,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,Z2011,Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z3309 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z913 51),Z4142,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1526,Z2283⟩,⟨⟨(R u1 Z386 1),Z3609,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1074 6),(R u65 Z1682 65),Z2450⟩,⟨⟨Z560,Z3935,Z560,Z560⟩,(R u121 Z1260 121),Z1886,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z717 71),Z4020,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1408 96),(R Z2062 u120 120),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3373,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z972 u148 148),(R u96 Z1563 96),Z2330⟩,⟨⟨Z437,Z3689,Z437,Z437⟩,(R u7 Z1116 7),(R u114 Z1733 114),(R Z2484 u110 110)⟩,⟨⟨Z599,Z3951,Z599,Z599⟩,Z1306,(R u6 Z1923 6),(R u56 Z2757 56)⟩,⟨⟨(R u96 Z768 96),Z4045,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1430,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3210 u110 110) u122 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z826 65),Z4075,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1478 u125 125),(R u107 Z2221 107)⟩,⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1003,(R u96 Z1621 96),Z2385⟩,⟨⟨Z480,Z3897,Z480,Z480⟩,Z1158,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u114 Z2579 114)⟩,⟨⟨(R u6 Z641 6),Z3981,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1351,(R Z1979 u167 167),(R u56 (R u51 Z2812 51) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3260 u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u114 Z880 114),Z4112,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u96 Z1511 96),Z2264⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1048,Z1640,(R u107 Z2419 107)⟩,⟨⟨Z538,Z3915,Z538,Z538⟩,(R u57 Z1229 57),Z1850,(R u114 Z2687 114)⟩,⟨⟨Z686,Z4005,Z686,Z686⟩,Z1384,(R u56 Z2019 56),(R (R Z2857 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z4159,Z926,Z926⟩,Z1546,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z402 65),Z3632,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1089 70),Z1698,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z566,Z3939,Z566,Z566⟩,Z1274,Z1895,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z726 71),Z4027,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1412 96),(R u57 Z2074 57),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z977 u52 52) u148 148),(R u96 Z1567 96),Z2334⟩,⟨⟨Z448,Z3703,Z448,Z448⟩,(R u7 Z1124 7),(R u51 Z1749 51),Z2488⟩,⟨⟨Z610,Z3957,Z610,Z610⟩,(R Z1318 u122 122),(R u70 Z1938 70),(R u56 Z2768 56)⟩,⟨⟨(R u96 Z777 96),Z4049,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1440,(R (R Z2167 u105 105) u122 122),(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z834 65),Z4081,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1486,(R u107 Z2252 107)⟩,⟨⟨(R u71 Z303 71),Z3471,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1022,(R u96 Z1626 96),Z2396⟩,⟨⟨(R u107 Z504 107),Z3901,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u56 Z1176 56),Z1830,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3985,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1368,(R u71 Z1994 71),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3293,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u114 Z889 114),Z4120,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1516,Z2268⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3550,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1055 u69 69),(R u1 Z1650 1),Z2424⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3921,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1235 57),Z1869,(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u7 Z695 7),Z4011,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1391,(R u56 Z2028 56),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨(R Z948 u115 115),Z4166,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1552,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z417 u105 105),Z3642,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1097 70),Z1720,Z2469⟩,⟨⟨Z576,Z3943,Z576,Z576⟩,(R (R Z1292 u58 58) u154 154),Z1905,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z732 71),Z4032,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,Z2117,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3386,(R u70 Z275 70),(R u70 Z275 70)⟩,Z986,Z1572,Z2339⟩,⟨⟨Z454,Z3750,Z454,Z454⟩,(R u7 Z1130 7),(R u107 Z1774 107),(R u57 Z2505 57)⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,Z1322,(R u70 Z1950 70),(R u114 Z2786 114)⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2202 107),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z4088,Z847,Z847⟩,Z1491,(R u107 Z2256 107)⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1032,(R u96 Z1631 96),Z2410⟩,⟨⟨(R u107 Z513 107),Z3905,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u96 Z1194 96),Z1837,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R Z656 u142 142),Z3991,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1372,(R u71 Z2002 71),Z2821⟩⟩,⟨⟨⟨Z88,(R u96 Z3300 96),Z88,Z88⟩,⟨(R u51 Z902 51),Z4135,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u96 Z1520 96),Z2277⟩,⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1067 6),(R u65 Z1670 65),Z2435⟩,⟨⟨Z555,Z3929,Z555,Z555⟩,(R u121 Z1252 121),Z1880,Z2707⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1404,Z2042,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z189,Z3351,Z189,Z189⟩,Z952,(R Z1558 u32 32),(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z427,Z3661,Z427,Z427⟩,(R u70 Z1103 70),(R u114 Z1725 114),Z2479⟩,⟨⟨Z580,Z3947,Z580,Z580⟩,Z1298,(R u6 Z1915 6),(R Z2752 u125 125)⟩,⟨⟨Z746,Z4037,Z746,Z746⟩,(R u96 Z1420 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3085⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,Z992,Z1578,Z2343⟩,⟨⟨Z463,Z3757,Z463,Z463⟩,(R u71 Z1144 71),Z1799,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R Z627 u69 69),Z3973,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1334,(R u7 Z1965 7),(R u114 Z2797 114)⟩,⟨⟨(R u1 Z802 1),Z4062,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1460,(R u107 Z2206 107),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z814 u145 145),Z4069,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1471,(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨(R u7 Z293 7),Z3427,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1000,(R u96 Z1617 96),Z2354⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,(R u71 Z1153 71),(R (R Z1821 u44 44) u164 164),(R u114 Z2571 114)⟩,⟨⟨Z633,Z3978,Z633,Z633⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1976 7),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z875 114),Z4108,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u96 Z1508 96),Z2261⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1041,(R u96 Z1637 96),(R u107 Z2415 107)⟩,⟨⟨Z528,Z3910,Z528,Z528⟩,(R u57 Z1223 57),Z1847,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3998,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,Z2013,(R (R Z2853 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3311 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z916 51),Z4144,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1532,Z2285⟩,⟨⟨(R Z391 u137 137),Z3610,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1076 6),(R Z1687 u105 105),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z562,Z3936,Z562,Z562⟩,(R u121 Z1261 121),Z1889,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1409,(R Z2063 u120 120),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3375,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R Z973 u52 52) u148 148),(R u96 Z1564 96),Z2331⟩,⟨⟨Z440,Z3696,Z440,Z440⟩,(R u7 Z1118 7),(R u114 Z1736 114),(R Z2485 u110 110)⟩,⟨⟨(R Z601 u5 5),Z3952,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1309,(R u6 Z1924 6),Z2761⟩,⟨⟨(R u96 Z771 96),Z4046,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1431,Z2158,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z828 65),Z4076,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1479 u125 125),(R u107 (R Z2222 u105 105) 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1004,(R u96 Z1622 96),Z2386⟩,⟨⟨(R Z496 u43 43),Z3898,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1163,Z1826,(R u114 Z2580 114)⟩,⟨⟨(R u6 Z642 6),Z3982,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1360,(R u71 Z1988 71),(R u56 (R u51 Z2813 51) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3261 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4114,Z882,Z882⟩,Z1512,Z2265⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1051 u69 69),(R u1 Z1644 1),(R u107 Z2420 107)⟩,⟨⟨Z539,Z3916,Z539,Z539⟩,(R u57 Z1231 57),Z1851,(R u114 Z2688 114)⟩,⟨⟨(R u7 Z688 7),Z4006,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1385,Z2022,(R u56 Z2862 56)⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z929,Z4160,Z929,Z929⟩,Z1547,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z405 65),Z3633,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),Z1704,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z569,Z3940,Z569,Z569⟩,Z1275,(R Z1900 u69 69),Z2729⟩,⟨⟨(R u71 Z727 71),Z4029,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1413 96),(R u57 Z2081 57),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,Z981,(R u96 Z1569 96),Z2335⟩,⟨⟨Z450,Z3742,Z450,Z450⟩,(R u7 Z1126 7),(R u51 Z1752 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z612,Z3958,Z612,Z612⟩,(R Z1319 u122 122),(R u70 Z1941 70),(R Z2778 u50 50)⟩,⟨⟨(R u96 Z781 96),Z4051,(R u96 Z781 96),(R u96 Z781 96)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z4082,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1487,(R u107 Z2253 107)⟩,⟨⟨(R u71 Z308 71),Z3472,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1025 u5 5),(R u96 Z1627 96),Z2398⟩,⟨⟨Z506,Z3902,Z506,Z506⟩,(R Z1184 u32 32),Z1832,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3986,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1369,(R u71 Z1997 71),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z3294 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4121,Z892,Z892⟩,Z1517,Z2269⟩,⟨⟨Z368,Z3598,Z368,Z368⟩,Z1057,(R u1 Z1653 1),(R u107 Z2425 107)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3922,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 Z1246 121),(R Z1874 u5 5),Z2700⟩,⟨⟨(R u7 Z697 7),Z4012,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,Z2033,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩,⟨⟨⟨Z164,Z3324,Z164,Z164⟩,⟨(R Z949 u115 115),Z4167,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1553,Z2317⟩,⟨⟨Z421,Z3644,Z421,Z421⟩,(R u70 Z1099 70),Z1721,Z2470⟩,⟨⟨Z577,Z3944,Z577,Z577⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1909 6),(R Z2748 u125 125)⟩,⟨⟨Z735,Z4033,Z735,Z735⟩,Z1417,Z2122,(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3388,(R u70 Z276 70),(R u70 Z276 70)⟩,Z988,Z1573,Z2340⟩,⟨⟨Z457,Z3752,Z457,Z457⟩,(R Z1132 u151 151),(R u107 Z1777 107),(R u57 Z2506 57)⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1327,(R Z1952 u110 110),Z2787⟩,⟨⟨(R u1 Z795 1),Z4058,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2203 107),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z850,Z4089,Z850,Z850⟩,Z1499,(R u107 Z2257 107)⟩,⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1034,(R u96 Z1633 96),Z2411⟩,⟨⟨(R u107 Z516 107),Z3906,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u96 Z1200 96),Z1839,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3992,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1373,(R u71 Z2003 71),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3302,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 Z905 51),Z4137,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u96 Z1522 96),Z2278⟩,⟨⟨(R u1 Z377 1),Z3603,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),(R u65 Z1673 65),Z2437⟩,⟨⟨Z556,Z3930,Z556,Z556⟩,(R u121 Z1255 121),Z1881,Z2712⟩,⟨⟨(R u7 Z704 7),Z4016,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1405,Z2048,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z190,Z3352,Z190,Z190⟩,Z954,(R Z1559 u32 32),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z431,Z3663,Z431,Z431⟩,Z1105,(R u114 Z1727 114),Z2480⟩,⟨⟨Z583,Z3948,Z583,Z583⟩,Z1300,(R u6 Z1918 6),Z2753⟩,⟨⟨Z752,Z4039,Z752,Z752⟩,Z1421,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3088⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z993,Z1579,Z2345⟩,⟨⟨Z466,Z3816,Z466,Z466⟩,(R u71 Z1146 71),Z1800,(R u121 Z2531 121)⟩,⟨⟨(R Z628 u69 69),Z3974,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1336,(R u7 Z1967 7),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z804 1),Z4063,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,(R u107 Z2214 107),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3208 u110 110) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z4072,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1476 u125 125),(R u107 (R Z2219 u105 105) 107)⟩,⟨⟨(R u7 Z294 7),Z3441,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1001,(R u96 Z1619 96),Z2382⟩,⟨⟨Z474,Z3895,Z474,Z474⟩,(R u71 Z1155 71),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u114 Z2573 114)⟩,⟨⟨(R u6 Z635 6),Z3979,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1977 7),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3258 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4110,Z876,Z876⟩,(R u96 Z1509 96),Z2262⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1043,(R u96 Z1638 96),Z2416⟩,⟨⟨Z532,Z3911,Z532,Z532⟩,(R u57 Z1225 57),Z1848,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z3999,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1379,Z2016,(R (R Z2854 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z4145,Z919,Z919⟩,Z1534,Z2287⟩,⟨⟨(R u65 Z396 65),Z3611,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),Z1693,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z563,Z3937,Z563,Z563⟩,Z1263,Z1890,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1410,(R u57 Z2070 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3376,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z975 u52 52) u148 148),(R u96 Z1565 96),Z2332⟩,⟨⟨Z443,Z3697,Z443,Z443⟩,(R u7 Z1120 7),Z1741,Z2486⟩,⟨⟨(R Z602 u5 5),Z3955,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u6 Z1925 6),Z2762⟩,⟨⟨Z772,Z4047,Z772,Z772⟩,Z1433,(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z4078,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),(R u107 Z2250 107)⟩,⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1013,(R u96 Z1623 96),Z2390⟩,⟨⟨(R Z500 u43 43),Z3899,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u56 Z1167 56),Z1827,(R u114 Z2583 114)⟩,⟨⟨(R u6 Z644 6),Z3983,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1362,(R u71 Z1991 71),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3263 u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u114 Z884 114),Z4115,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1513,Z2266⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1053 u69 69),(R u1 Z1647 1),(R u107 Z2421 107)⟩,⟨⟨Z544,Z3917,Z544,Z544⟩,(R u57 Z1232 57),Z1852,(R u114 Z2689 114)⟩,⟨⟨(R u7 Z691 7),Z4009,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R u56 Z2023 56),(R u56 Z2875 56)⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨Z935,Z4161,Z935,Z935⟩,Z1549,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u65 Z408 65),Z3635,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1093 70),(R Z1716 u50 50),Z2467⟩,⟨⟨Z574,Z3941,Z574,Z574⟩,(R Z1290 u154 154),(R Z1901 u69 69),Z2730⟩,⟨⟨(R u71 Z729 71),Z4030,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1414 96),(R u57 Z2083 57),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,Z983,(R u96 Z1570 96),Z2336⟩,⟨⟨Z451,Z3746,Z451,Z451⟩,(R u7 Z1127 7),(R Z1768 u43 43),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z613,Z3961,Z613,Z613⟩,(R Z1320 u122 122),(R u70 Z1944 70),(R u114 Z2784 114)⟩,⟨⟨(R u96 Z784 96),Z4052,(R u96 Z784 96),(R u96 Z784 96)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2169 u110 110) u122 122),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z4085,Z840,Z840⟩,Z1488,(R u107 Z2254 107)⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1027 u5 5),(R u96 Z1628 96),(R Z2404 u43 43)⟩,⟨⟨(R u107 Z507 107),Z3903,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1190,Z1833,(R u114 Z2590 114)⟩,⟨⟨(R u6 Z651 6),Z3987,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1370,(R u71 Z1999 71),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3296,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z4122,Z898,Z898⟩,(R u96 Z1518 96),Z2275⟩,⟨⟨(R u1 Z370 1),Z3599,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1063 6),(R u1 Z1655 1),(R u107 Z2427 107)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3923,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 Z1249 121),(R Z1875 u5 5),Z2704⟩,⟨⟨(R u7 Z700 7),Z4013,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1402 96),Z2038,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨Z187,Z3327,Z187,Z187⟩,(R Z950 u115 115),(R Z1555 u32 32),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z424,Z3645,Z424,Z424⟩,(R u70 Z1100 70),(R u114 Z1722 114),Z2471⟩,⟨⟨Z578,Z3945,Z578,Z578⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨Z739,Z4034,Z739,Z739⟩,(R u96 Z1418 96),Z2124,Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,Z989,Z1575,Z2341⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,(R u71 Z1139 71),(R u107 Z1783 107),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z622,Z3969,Z622,Z622⟩,Z1328,Z1958,Z2788⟩,⟨⟨(R u1 Z798 1),Z4060,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,(R u107 Z2204 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z4102,Z856,Z856⟩,Z1500,(R u107 Z2258 107)⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1035,(R u96 Z1634 96),Z2412⟩,⟨⟨(R u107 Z519 107),Z3907,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1212 u120 120),Z1842,(R u51 Z2607 51)⟩,⟨⟨(R u70 Z664 70),Z3993,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1374,(R u71 Z2004 71),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z3303 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z907 51),Z4138,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u96 Z1523 96),Z2280⟩,⟨⟨(R u1 Z379 1),Z3606,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),(R u65 Z1676 65),Z2439⟩,⟨⟨Z557,Z3933,Z557,Z557⟩,(R u121 Z1257 121),Z1883,Z2713⟩,⟨⟨(R u7 Z706 7),Z4017,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1406 96),(R Z2060 u120 120),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3353,(R u6 Z255 6),(R u6 Z255 6)⟩,Z957,(R u96 Z1561 96),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z433,Z3666,Z433,Z433⟩,Z1110,Z1730,(R Z2482 u110 110)⟩,⟨⟨Z590,Z3949,Z590,Z590⟩,Z1301,(R u6 Z1920 6),(R u56 Z2755 56)⟩,⟨⟨(R Z760 u32 32),Z4040,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1425,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3095⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3422,(R u7 Z285 7),(R u7 Z285 7)⟩,Z995,Z1586,Z2346⟩,⟨⟨Z468,Z3823,Z468,Z468⟩,(R u71 Z1148 71),Z1803,(R u121 Z2532 121)⟩,⟨⟨(R Z630 u69 69),Z3975,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1339,(R u7 Z1968 7),Z2806⟩,⟨⟨(R u1 Z806 1),Z4065,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1465,(R u107 Z2215 107),Z3199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462270 ok2462270)
