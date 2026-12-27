import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 141839281733636) (lf 16912539772) (lf 141839281733636) (lf 141839281733636)) (lf 102816082665643) (lf 113263389532354) (lf 208915598639164)) (node (node (lf 1187977) (lf 139650460008506) (lf 1187977) (lf 1187977)) (lf 837768498751226002) (lf 136904298930389) (lf 3326221)) (node (lf 1946378261) (lf 35738221977645) (lf 53332690051153) (lf 3547567)) (node (lf 12013887651) (lf 1441187618913386528) (lf 15906472108) (lf 3416479))) (node (node (node (lf 1122437) (lf 1786001) (lf 1122437) (lf 1122437)) (lf 12685025453) (lf 15906480325) (lf 1720444884026638398)) (node (node (lf 117108257235091) (lf 16644784248) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 999920078253801626) (lf 3244315)) (node (lf 14832607389) (lf 139100906021045) (lf 123710025113761) (lf 3342673)) (node (lf 810742502000967812) (lf 9445602264933595480224) (lf 69826438291503) (lf 1187973))) (node (node (node (lf 6198790635083801870468) (lf 14630977560) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 14027448519) (lf 141304358969537)) (node (lf 86871553228934) (lf 136901614182553) (lf 139103053766813) (lf 3162411)) (node (lf 14966841503) (lf 1564735) (lf 23891312676) (lf 3391845)) (node (lf 1035923583082487942) (lf 954875284410613892) (lf 1859763) (lf 15435874309))) (node (node (node (lf 9961593105864873607174) (lf 102266661453876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362477613) (lf 15101206733) (lf 3293443)) (node (lf 7969714099905612644488) (lf 102816351084699) (lf 69825498701855) (lf 3424567)) (node (lf 8264866511433774596240) (lf 106115691405471) (lf 9076870068535266394278) (lf 3441009)) (node (lf 128104984289445) (lf 14564237449) (lf 136905775325369) (lf 12080701492)))) (node (node (node (node (lf 1204359) (lf 10201735192) (lf 1204359) (lf 1204359)) (lf 102266125508770) (lf 6241755211) (lf 139104127525053)) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 169328347742228) (lf 136903762026649) (lf 3260687)) (node (lf 4093878293) (lf 68723839311901) (lf 1585320401457348688) (lf 3342661)) (node (lf 2751766563) (lf 106115691389105) (lf 909391) (lf 3539325))) (node (node (node (lf 1105927) (lf 15436226662) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 5436465227) (lf 141304358756543)) (node (node (lf 117110136316053) (lf 136354475212896) (lf 117110136316053) (lf 117110136316053)) (lf 20804059158) (lf 68725987057741) (lf 3457315)) (node (lf 2080595991) (lf 106115557138589) (lf 141302345375905) (lf 3473751)) (node (lf 3154452519) (lf 13624713411) (lf 139654017630382) (lf 11275378728))) (node (node (node (lf 9887797121271134814212) (lf 138548666662936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 14966972619) (lf 141304224555201)) (node (lf 10330320810210796666888) (lf 1531963) (lf 139103322218701) (lf 3178801)) (node (lf 53330676293663) (lf 4362592303) (lf 61029808136231) (lf 3359079)) (node (lf 22542605918217) (lf 13893165251) (lf 17114783975) (lf 16912449541))) (node (node (node (lf 1302663) (lf 123157382692916) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 121510330671253) (lf 3449251)) (node (lf 1269787) (lf 855787295844155546) (lf 140202833862875) (lf 3359035)) (node (lf 1335331) (lf 140200551866543) (lf 9076870067985174806694) (lf 3252619)) (node (lf 128104984289417) (lf 15638143113) (lf 136904835801273) (lf 12886007872)))) (node (node (node (node (lf 1597587) (lf 12080783412) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 14027432139) (lf 139104060407996)) (node (node (lf 12013723795) (lf 1786068) (lf 12013723795) (lf 12013723795)) (lf 99517816152213) (lf 16711884953) (lf 3195157)) (node (lf 10537361557) (lf 95509714830349899919622172) (lf 123710025212121) (lf 3162443)) (node (lf 3557138469) (lf 141300197744817) (lf 7449927727) (lf 3441023))) (node (node (node (lf 581639) (lf 16912621692) (lf 581639) (lf 581639)) (lf 3288719399) (lf 5302214727) (lf 1153061708850118846)) (node (node (lf 7822230220957683957892) (lf 138553901154406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703129) (lf 123709890978005) (lf 3326245)) (node (lf 10805829787) (lf 139100905971885) (lf 9445746397716005126304) (lf 3318163)) (node (lf 6912598055) (lf 15235375299) (lf 24696963152) (lf 12483338298))) (node (node (node (lf 1417373) (lf 105564391079976) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 16040845519) (lf 1157564758855778496)) (node (lf 1261025489527668744) (lf 1414164371881811994) (lf 8265136760400524181660) (lf 3375413)) (node (lf 53330676293657) (lf 4228341791) (lf 1612349146650951718) (lf 3539303)) (node (lf 1333091880732508168) (lf 1035941177349128326) (lf 3080313) (lf 1187847))) (node (node (node (lf 1695903) (lf 139650057355316) (lf 1695903) (lf 1695903)) (lf 864788446912544912) (lf 118761551593620) (lf 3383707)) (node (lf 120407194820755) (lf 35738222026805) (lf 140202699612367) (lf 3277117)) (node (lf 1306066984232058915) (lf 1144019871287689374) (lf 16712016041) (lf 3449251)) (node (lf 8560081976655523119240) (lf 1044953874094915720) (lf 1121531562716496056) (lf 1785991)))) (node (node (node (node (lf 73733) (lf 12886089792) (lf 73733) (lf 73733)) (lf 11611234469) (lf 14027432133) (lf 210015244632126)) (node (node (lf 29139004497941) (lf 16913170556) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 121510733373595) (lf 3408153)) (node (lf 12684894365) (lf 106115557187741) (lf 123710025179345) (lf 3342667)) (node (lf 99517413499043) (lf 141300197630113) (lf 7449927727) (lf 1105925))) (node (node (node (lf 1630343) (lf 98966247473176) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 7449731143) (lf 141304359002361)) (node (node (lf 204823) (lf 139654889193596) (lf 204823) (lf 204823)) (lf 136901614280857) (lf 121510733455565) (lf 3408169)) (node (lf 10671579287) (lf 9298023808194401697948) (lf 15504007331) (lf 3490145)) (node (lf 127005338443943) (lf 13758931139) (lf 202317522141232) (lf 1736837))) (node (node (node (lf 253969) (lf 126455112319016) (lf 253969) (lf 253969)) (lf 1450033) (lf 6510223439) (lf 3195139)) (node (lf 101715094446217) (lf 103916399648923) (lf 6510338127) (lf 3506485)) (node (lf 106113677893785) (lf 8523341871) (lf 131407143526599) (lf 3457387)) (node (lf 97318121824393) (lf 15638143175) (lf 141303956300009) (lf 10201653272))) (node (node (node (lf 139273) (lf 123157785346106) (lf 139273) (lf 139273)) (lf 12148170915) (lf 778263) (lf 3195149)) (node (lf 981871590655615122) (lf 33539064504349) (lf 1144037465621479582) (lf 3408193)) (node (lf 15235063971) (lf 35738356260913) (lf 199018987208746) (lf 3187075)) (node (lf 1400875) (lf 181424653697099) (lf 25502392412) (lf 15436144742))))) (node (node (node (node (node (lf 1204357) (lf 17046683655) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 1679437) (lf 208915598639164)) (node (node (lf 1319057) (lf 14228652096) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 123709622493337) (lf 3162383)) (node (lf 2214830101) (lf 35738221977629) (lf 53332690051105) (lf 3178821)) (node (lf 15235113123) (lf 106115691421881) (lf 1957999) (lf 3441021))) (node (node (node (lf 1220741) (lf 15033171985) (lf 1220741) (lf 1220741)) (lf 15906250925) (lf 15906611405) (lf 141304358953183)) (node (node (lf 117110136283283) (lf 16913219708) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 120960977551514) (lf 3277083)) (node (lf 1302559) (lf 139100906021037) (lf 141302345490593) (lf 3359063)) (node (lf 810742502202318980) (lf 9445602264933327044768) (lf 140203773452495) (lf 10200743941))) (node (node (node (lf 237585) (lf 123155503644696) (lf 237585) (lf 237585)) (lf 11879702699) (lf 14966989007) (lf 141304358772929)) (node (lf 1253401) (lf 864792845361676440) (lf 123709890928845) (lf 3195179)) (node (lf 8191210140627843104918) (lf 4362592315) (lf 23891312676) (lf 3424613)) (node (lf 1035923583015338118) (lf 1630279) (lf 16510632114) (lf 15436128358))) (node (node (node (lf 1302673) (lf 105565196386356) (lf 1302673) (lf 1302673)) (lf 4362477609) (lf 1008921229322190992) (lf 3326211)) (node (lf 7969822186296669536392) (lf 7010609527555859234970) (lf 8523604047) (lf 3473719)) (node (lf 8265006124671624773776) (lf 140200686117051) (lf 8781695141208057757862) (lf 3457393)) (node (lf 101716168319113) (lf 15637979273) (lf 141303956185305) (lf 12482723847)))) (node (node (node (node (lf 1335431) (lf 11274616849) (lf 1335431) (lf 1335431)) (lf 102266259726498) (lf 5436448837) (lf 140754468831452)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 1387141674136010772) (lf 16711950553) (lf 3293455)) (node (lf 6241361941) (lf 68723570810925) (lf 1585320401457348640) (lf 3162439)) (node (lf 3557072931) (lf 106115691389089) (lf 909359) (lf 3359103))) (node (node (node (lf 73735) (lf 16643981329) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 5436465223) (lf 140204310257855)) (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 170428463366166) (lf 68725987057693) (lf 3178789)) (node (lf 6375596059) (lf 139101174472885) (lf 9445746397716005191888) (lf 3490135)) (node (lf 56628003282983) (lf 15235326147) (lf 131407076245678) (lf 12080021509))) (node (node (node (lf 1286289) (lf 139648178307096) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 16040714443) (lf 141303956119745)) (node (lf 1261025489527685140) (lf 34638710399019) (lf 139103322218653) (lf 3211569)) (node (lf 35736342732825) (lf 4362592287) (lf 196819964190790) (lf 3408231)) (node (lf 26940786647049) (lf 15503777987) (lf 139654621749478) (lf 16912523388))) (node (node (node (lf 1433735) (lf 126455917625396) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 120960776315076) (lf 3482023)) (node (lf 32437673631771) (lf 846779546229620890) (lf 123710025195679) (lf 3391803)) (node (lf 2617548835) (lf 140200551866527) (lf 16712016103) (lf 3375481)) (node (lf 128105521160329) (lf 1044953874766020804) (lf 1153058410315186392) (lf 1736711)))) (node (node (node (node (lf 1597603) (lf 12482723857) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 13758980293) (lf 2089087)) (node (node (lf 12013756563) (lf 15034122336) (lf 12013756563) (lf 12013756563)) (lf 103916265447589) (lf 1117015867454554264) (lf 3227925)) (node (lf 12684861595) (lf 95509714816837451367415836) (lf 123710025212113) (lf 3195211)) (node (lf 88253503491431971867082756) (lf 106115557171361) (lf 8523735119) (lf 3473791))) (node (node (node (lf 1122439) (lf 17046683665) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 6375989323) (lf 1153061708849987774)) (node (node (lf 7822230220957885309060) (lf 139653412798566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136902151184565) (lf 123709890977997) (lf 3211559)) (node (lf 10805829783) (lf 139100905971869) (lf 9445746397715736690848) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 1017924579749298371) (lf 24696963120) (lf 12885426181))) (node (node (node (lf 1679517) (lf 14228455464) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 8781650092566125297862) (lf 1157563659344150720)) (node (lf 88520954912905) (lf 1414163272302936090) (lf 9298167940976811278492) (lf 3391797)) (node (lf 87046201075363972919820304) (lf 8523341883) (lf 131407277777123) (lf 3359083)) (node (lf 1333091880732491784) (lf 14564253893) (lf 3080313) (lf 1105937))) (node (node (node (lf 1695919) (lf 105565599039546) (lf 1695919) (lf 1695919)) (lf 864788446912512144) (lf 120960574849172) (lf 3178761)) (node (lf 120409073901723) (lf 35738222026797) (lf 140202699612319) (lf 3277119)) (node (lf 11208532131) (lf 1144019871287591070) (lf 136355080093864) (lf 3473785)) (node (lf 8560118005452542083208) (lf 1044953874766020744) (lf 9445854497302006923448) (lf 15033171975)))) (node (node (node (node (lf 172037) (lf 1736721) (lf 172037) (lf 172037)) (lf 12684992683) (lf 14832771277) (lf 210015244501054)) (node (node (lf 1243008891927830532) (lf 17047388286) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 846777897163571364) (lf 122610245001371) (lf 3424537)) (node (lf 14832378013) (lf 139101174472891) (lf 141302345490649) (lf 3490127)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 8523735119) (lf 1089543))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 7449862223) (lf 141304359002337)) (node (lf 253975) (lf 106115288604825) (lf 139103053766869) (lf 3424553)) (node (lf 12819095707) (lf 9298023808194401632412) (lf 126459072495778) (lf 3514795)) (node (lf 127005338427555) (lf 14295802051) (lf 24696717360) (lf 1785861))) (node (node (node (lf 385041) (lf 136350717116456) (lf 385041) (lf 385041)) (lf 3288719401) (lf 6510223437) (lf 3219847)) (node (lf 119309428007061) (lf 103916399583387) (lf 8523620447) (lf 3522869)) (node (lf 123708011454621) (lf 8523341855) (lf 127008828350631) (lf 3285391)) (node (lf 128104984289447) (lf 14564253833) (lf 141303956299993) (lf 11274616839))) (node (node (node (lf 270353) (lf 126456320278586) (lf 270353) (lf 270353)) (lf 12148170899) (lf 581655) (lf 3244301)) (node (lf 981886983952629915) (lf 68723570860085) (lf 1144037465621381278) (lf 3440961)) (node (lf 11476983971) (lf 1441187619047702576) (lf 24294015018) (lf 3219847)) (node (lf 3959808043) (lf 120410416455883) (lf 25502392380) (lf 16643981319))))) (node (node (node (node (node (lf 1335429) (lf 17046757502) (lf 1335429) (lf 1335429)) (lf 102816082649251) (lf 5436448843) (lf 141304224653533)) (node (node (lf 1450129) (lf 14631305280) (lf 1450129) (lf 1450129)) (lf 169328817643556) (lf 16711885013) (lf 3211535)) (node (lf 4093911069) (lf 68723839311925) (lf 53332689952801) (lf 3227973)) (node (lf 8338730055520019054755) (lf 106115691421857) (lf 909415) (lf 3473789))) (node (node (node (lf 1351813) (lf 15033573472) (lf 1351813) (lf 1351813)) (lf 12684992677) (lf 8707854109071898132676) (lf 141304358953151)) (node (node (lf 99516339658901) (lf 17047437438) (lf 99516339658901) (lf 99516339658901)) (lf 20804255782) (lf 122060489179290) (lf 3178785)) (node (lf 2214846491) (lf 139100906021021) (lf 141302345474265) (lf 3408215)) (node (lf 1368103) (lf 9445602263833815416992) (lf 140203773452463) (lf 10201636888))) (node (node (node (lf 368657) (lf 126454038577176) (lf 368657) (lf 368657)) (lf 11879702695) (lf 16040730831) (lf 141304224751841)) (node (lf 18143619768341) (lf 1116998273120764072) (lf 139103322218709) (lf 3309867)) (node (lf 1318945) (lf 35738356244511) (lf 23891312676) (lf 3457381)) (node (lf 1384489) (lf 6912860231) (lf 17114800375) (lf 16643981317))) (node (node (node (lf 1433745) (lf 14228553780) (lf 1433745) (lf 1433745)) (lf 91880723694654925561987088) (lf 121510599237829) (lf 3350935)) (node (lf 7969822190145161576584) (lf 855787295844221098) (lf 8523603999) (lf 3506487)) (node (lf 8265006124671624741008) (lf 140200686117039) (lf 9076843046387410583718) (lf 3482023)) (node (lf 101716705222793) (lf 15638143185) (lf 141303956185273) (lf 12483354682)))) (node (node (node (node (lf 1597575) (lf 11275477032) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 6241787981) (lf 140754468831420)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 101716973740181) (lf 15101272217) (lf 3326223)) (node (lf 6241624093) (lf 68723570810909) (lf 12986944728738600452128) (lf 3227975)) (node (lf 3020234789) (lf 141300197744825) (lf 8523735143) (lf 3383707))) (node (node (node (lf 188423) (lf 16644186232) (lf 188423) (lf 188423)) (lf 1433647) (lf 6376005711) (lf 140203773386943)) (node (node (lf 6641530511650192507012) (lf 139653010145376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 170428463366166) (lf 1567305453124812828) (lf 3227941)) (node (lf 4228112407) (lf 139101174472877) (lf 8302034753247350751392) (lf 3178845)) (node (lf 6912548903) (lf 13624729795) (lf 139654017433774) (lf 12080685108))) (node (node (node (lf 1417361) (lf 98967321215016) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 14966972615) (lf 1157564759124410592)) (node (lf 1261021641035644936) (lf 34638576050203) (lf 139103053717709) (lf 3244337)) (node (lf 53328528777241) (lf 8523358271) (lf 196819964190758) (lf 3424615)) (node (lf 1333091880732508196) (lf 15503843527) (lf 2039929) (lf 17046683653))) (node (node (node (lf 1695879) (lf 136351522422836) (lf 1695879) (lf 1695879)) (lf 106114751766697) (lf 990910679573102740) (lf 3514795)) (node (lf 155033153011739) (lf 855786745484361882) (lf 140202833862863) (lf 3522875)) (node (lf 2885984291) (lf 864796144299262110) (lf 136904835915945) (lf 3408249)) (node (lf 6789194545579406164104) (lf 972891882010476680) (lf 1153058410315186360) (lf 1736839)))) (node (node (node (node (lf 873787397950718084) (lf 12483436602) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 14832738507) (lf 69826438225983)) (node (node (lf 801725406134829203) (lf 15436775526) (lf 801725406134829203) (lf 801725406134829203)) (lf 103916265447573) (lf 122610379350219) (lf 3277077)) (node (lf 14832345243) (lf 106115557187765) (lf 141302345490653) (lf 3244363)) (node (lf 95119098552483) (lf 141300197728441) (lf 8523735087) (lf 3506559))) (node (node (node (lf 1237127) (lf 17046839422) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 7449731147) (lf 1153061708313116862)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 139103322218715) (lf 3227943)) (node (lf 12819112095) (lf 7084401006900703232156) (lf 9445746396616225063072) (lf 3408225)) (node (lf 96218610196643) (lf 1613893) (lf 202317522141232) (lf 12885991488))) (node (node (node (lf 1679533) (lf 14631108648) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 1712209) (lf 3162371)) (node (lf 101715631349909) (lf 1414164371814563866) (lf 9298167940976408625308) (lf 3424565)) (node (lf 106113677910169) (lf 69823216705583) (lf 128108608643239) (lf 3391851)) (node (lf 92919941079177) (lf 15637995717) (lf 3080313) (lf 1187975))) (node (node (node (lf 927837191354318982) (lf 14228602938) (lf 927837191354318982) (lf 927837191354318982)) (lf 864788446778294416) (lf 990910679573102740) (lf 3211529)) (node (lf 120409073868947) (lf 35738222026781) (lf 1144037465621479630) (lf 3350935)) (node (lf 11476967587) (lf 1144019321196232862) (lf 24294309962) (lf 3506553)) (node (lf 8560118009301034123400) (lf 1044953874766004360) (lf 1153058409375531192) (lf 15033491552)))) (node (node (node (node (lf 303109) (lf 1736849) (lf 303109) (lf 303109)) (lf 15906218155) (lf 15906513101) (lf 1720444884026638398)) (node (node (lf 1243022086335799300) (lf 15034171488) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 846777897163571348) (lf 122060556427466) (lf 3490073)) (node (lf 12684861589) (lf 103916399665325) (lf 123710025179297) (lf 3178833)) (node (lf 774711505958748292) (lf 9445602264933595545776) (lf 8523735087) (lf 1187845))) (node (node (node (lf 9740061023700435124228) (lf 105563317338136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243495) (lf 100949364644900102929465414) (lf 141304359002305)) (node (lf 83573018345606) (lf 136902151184553) (lf 121510733455517) (lf 3457321)) (node (lf 14966579355) (lf 9298010295745849426076) (lf 2916420) (lf 3539297)) (node (lf 783718705347707014) (lf 117111747289283) (lf 2023651) (lf 1785989))) (node (node (node (lf 647185) (lf 138549740404776) (lf 647185) (lf 647185)) (lf 4362477615) (lf 12396644407632502292496) (lf 3227907)) (node (lf 101715631349897) (lf 105015911276699) (lf 6510338079) (lf 3359031)) (node (lf 123708011454617) (lf 96114251527134608856825886) (lf 135805189808295) (lf 3375473)) (node (lf 101716168335497) (lf 15638077637) (lf 141303956299961) (lf 11275395112))) (node (node (node (lf 401425) (lf 136351925076026) (lf 401425) (lf 401425)) (lf 12550824099) (lf 188022797156374) (lf 3260685)) (node (lf 1286173) (lf 68723570860077) (lf 1144036915530023070) (lf 3473729)) (node (lf 12013854883) (lf 1441187619047702560) (lf 16913375436) (lf 3375485)) (node (lf 3959775267) (lf 120410282221763) (lf 208915598639164) (lf 16644104312))))) (node (node (node (node (node (lf 1597573) (lf 10200743953) (lf 1597573) (lf 1597573)) (lf 95669055742114) (lf 5167996997) (lf 141304224522429)) (node (node (lf 1712273) (lf 123158187999296) (lf 1712273) (lf 1712273)) (lf 169328817643540) (lf 14564368537) (lf 3244303)) (node (lf 6241394717) (lf 68723839311917) (lf 53332555735073) (lf 3293509)) (node (lf 1351717) (lf 141300197744829) (lf 1040495) (lf 3506557))) (node (node (node (lf 1613957) (lf 15435874321) (lf 1613957) (lf 1613957)) (lf 15906218149) (lf 1695823) (lf 141304358887647)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 20804255766) (lf 1810525) (lf 3277089)) (node (lf 4228128799) (lf 106115557138605) (lf 141302345441441) (lf 3424599)) (node (lf 2751782947) (lf 13356277955) (lf 139654017630414) (lf 11274616837))) (node (node (node (lf 630801) (lf 136349643374616) (lf 630801) (lf 630801)) (lf 12819243183) (lf 13893198023) (lf 141304224751809)) (node (lf 13745439023113) (lf 1116998273120665752) (lf 123709890928797) (lf 3326251)) (node (lf 53328528793625) (lf 69823350956091) (lf 1892455) (lf 3539301)) (node (lf 26940786663461) (lf 1468229558850871302) (lf 16712130791) (lf 16644087928))) (node (node (node (lf 1695889) (lf 14631206964) (lf 1695889) (lf 1695889)) (lf 97318524526761) (lf 121510599237781) (lf 3416479)) (node (lf 7969822190145161560200) (lf 855787295844221082) (lf 123710025195727) (lf 3522871)) (node (lf 8265006124671490523280) (lf 140200686117023) (lf 9076870068535266164902) (lf 3539313)) (node (lf 128105521225897) (lf 15638077577) (lf 141303956054201) (lf 12885426183)))) (node (node (node (node (lf 1335443) (lf 12080021521) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 6241755205) (lf 140754468700348)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 103915996995733) (lf 136904298930329) (lf 3178773)) (node (lf 10805813403) (lf 95507501207548606221221916) (lf 1585320401457250336) (lf 3342663)) (node (lf 3557105701) (lf 106115691323553) (lf 7449927759) (lf 3408255))) (node (node (node (lf 319495) (lf 16912449553) (lf 319495) (lf 319495)) (lf 3288719403) (lf 7449747535) (lf 1153061708850118878)) (node (node (lf 7822122132367603810436) (lf 136354877866086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288703145) (lf 1567320846287601692) (lf 3309861)) (node (lf 6375858207) (lf 139101174472861) (lf 9445746397716005191840) (lf 3277149)) (node (lf 6912532515) (lf 15235342531) (lf 7449747505) (lf 12482723845))) (node (node (node (lf 1679505) (lf 102265856147496) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 16040714439) (lf 1157564759124213952)) (node (lf 1261025489527685128) (lf 1414164371881812010) (lf 139103053717661) (lf 3309873)) (node (lf 53330676293661) (lf 4228341807) (lf 196819494158374) (lf 3457383)) (node (lf 1333088032240467976) (lf 127007486173379) (lf 3080313) (lf 17046741118))) (node (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 797232803100295312) (lf 120960776315028) (lf 3547567)) (node (lf 120409073885339) (lf 1548349) (lf 140202833862815) (lf 3178813)) (node (lf 2886000675) (lf 1144019871287689390) (lf 15638257833) (lf 3424633)) (node (lf 8560118009301034123428) (lf 1044949476048404616) (lf 1153058410315055288) (lf 1785863)))) (node (node (node (node (lf 1089541) (lf 12885426193) (lf 1089541) (lf 1089541)) (lf 97318390292645) (lf 15906480331) (lf 210015244632158)) (node (node (lf 1220629) (lf 16644735096) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 122610379350171) (lf 3375385)) (node (lf 10805813397) (lf 106115557187757) (lf 123710025212065) (lf 3293515)) (node (lf 99517145063587) (lf 141300197728433) (lf 8523735143) (lf 3539327))) (node (node (node (lf 1368199) (lf 92369177608216) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 6375989319) (lf 1148553160883421374)) (node (node (lf 2080579607) (lf 139654620758136) (lf 2080579607) (lf 2080579607)) (lf 136901614280873) (lf 123709890977949) (lf 3375401)) (node (lf 14966595743) (lf 9298023808194401697964) (lf 15504007363) (lf 3440993)) (node (lf 127004935774371) (lf 178125984538628) (lf 202317522141232) (lf 1736709))) (node (node (node (lf 918828892453732484) (lf 123156577386536) (lf 918828892453732484) (lf 918828892453732484)) (lf 8781505959783715651750) (lf 5436465229) (lf 3187075)) (node (lf 119307817394325) (lf 105016045559963) (lf 1826911) (lf 3473717)) (node (lf 123705863954585) (lf 69823216705567) (lf 135805324288167) (lf 3441003)) (node (lf 101716705222823) (lf 13356277897) (lf 3080313) (lf 10200743943))) (node (node (node (lf 1187857) (lf 14631256122) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 778311) (lf 3178765)) (node (lf 837756402579759250) (lf 68723839311931) (lf 1008928926708908190) (lf 3375425)) (node (lf 12013838499) (lf 1581121) (lf 24294309930) (lf 3539321)) (node (lf 8560118009301034107016) (lf 1663051) (lf 2072701) (lf 15435874311)))) (node (node (node (node (lf 565253) (lf 1785873) (lf 565253) (lf 565253)) (lf 11879686309) (lf 14832738501) (lf 1720444884026638398)) (node (node (lf 99516071190675) (lf 15436824678) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 122060556427418) (lf 3195163)) (node (lf 14832345237) (lf 103916399665309) (lf 141302345490641) (lf 3211601)) (node (lf 810740302977712260) (lf 9445602264933595545760) (lf 69826438291535) (lf 1089553))) (node (node (node (lf 11342651529) (lf 14228324376) (lf 11342651529) (lf 11342651529)) (lf 7449468967) (lf 14027448523) (lf 141304358969569)) (node (lf 86871620378758) (lf 136902151184537) (lf 139103053766861) (lf 3522857)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 2916388) (lf 3375461)) (node (lf 1035920284480454790) (lf 14295867589) (lf 2023603) (lf 15033475168))) (node (node (node (lf 647175) (lf 139649252048936) (lf 647175) (lf 647175)) (lf 3288703017) (lf 15101206735) (lf 3260675)) (node (lf 6789122479188201341064) (lf 105015911211163) (lf 69825498701903) (lf 3408183)) (node (lf 7084274890716363292816) (lf 106115691405487) (lf 9076870068535266394310) (lf 3408241)) (node (lf 128105521160359) (lf 15638143173) (lf 136905775456441) (lf 12080021511))) (node (node (node (lf 663569) (lf 138550948364346) (lf 663569) (lf 663569)) (lf 12550824083) (lf 15101272277) (lf 3293453)) (node (lf 2214830107) (lf 68723570860061) (lf 1843297) (lf 3522881)) (node (lf 15235080355) (lf 1441187619047604256) (lf 16913375404) (lf 3391869)) (node (lf 10994520702001000833058) (lf 120410416439491) (lf 208915598639164) (lf 16912449543))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d14536c2a514d71e44534c7710dc1299e3c88a658ee21d32531c56b0bd5298617882d094bf1cac39d86e494bb003c008853a813b027429f49118faa1e8429b8910932b05442e9850b132a1dba52dc3b514b3063c2a04a5784c6074252ac3b514a1294e0c7828894a30f0c1f64a4f8cce1d542bb4a4d84c616ca525c4db137929262748530948f20c4522c5810c15290e25d849c937b161c4de853e94831db451fc6670e8214fa51ec2b70bd919de02483f90e2219da51dca2f105928e625a860e946f16043084a3588021292519ca03146320b450c8a2f920e14fa37fc53b0b8519be33786fe945b1e2c338873f0a7d28ae2c28a009433027450c4a298a7a289632d85fa929b161c460c4db0c2d19b60e385b28cb723043a1409d929a027232bc34106a60e8418d8814813b207404e848710110276501882d0cb620342ea87750cda1a743b586710dba063c0c487d10f3a02e41548001144a072432a80cf0cae040c04e4a2789ae1272512c2a903920332511c0b914430d0c1534a1f85de17ea50ec3b508e5286e0d6854e92ab0d344aa46978dba1e3434b465b8cb62866501882c942f0d3450ac2a5142724a437049fb8172202232dc65b13f528460a580990195283e0a8838093f720a40c380850102283c0d289fa941f173c3b586710dba0aa405c8809090e20724dbc5830b5e26dc31b48e391c6018211dc23b0af50276347809c941b02e4154465b8b0a196a501c4851039196e3a081870a7a280c41685cf0ed61dbc33886690e921d842a685b302d6084432d4a03876a151c04380850102019c03287d50ae2280a32dc1c50fa21e742e7876b0ede19c433486dd0e921d842a6854b0b6216cc2158a0d0cb3196c32c8000941b08c43e880770d0a1b2c030826514170d2c05d82a6941305241a5837e940f02641434a0585e20df2501c1f107de070c00983d0940306b42a649ff85e20a124fec59713b527ee2b781f093f30f0c4f7c9ef0a7927de33b804892c325842e949f58ba6230c3b749f386c60e8211dc23b03fd236e32b88da93e30c142fe49ef876a0fba30ec3470c391c463bc871086730ea420983c0866f0ce4028833693db19c43c588ce92930cbc4a449eb837615924f4c62f0c660d9c48949e7883e0f024f2c32f0c1d0cb6305860d065a23a626088e893c70cac14e49e1879a157a4efc34d127d27761a989a093b70d3430c49d9857217ba4ebc2b90bd9275639f858d0ce21e2c31049d38bf2274649c877c8cd7007400d82890cd61b5a4e7c6710f1626824e6c7810d71272e26d8744851725041454745869a186a393c7710e4d19ae33587451351272624885f4938f1e3439149c5892217c24e1c225053d2706490873e8de71a243ad86f2937f0bdc2fd46ef885a1bba346c277062a0a6a332c0610cca1a324dec9af0c2d26ee338878b1373161c30b49b789ae143a4dac0f505d926ce195860e8d7f19bc35f49b18b3e185a35dc7710d7526be49c873e935b15c42f849ab89be187a4d4c01f003a15024d3c8c10da926962c6854a934716342a649a189b6186a4cfc9890d7126762d1862e933724e43994999931a1a624cbc25100e9265633487369327263437c46ef885e185a188c6ef0621264615985ee931f1dd42e9498d8f021b4a4c5c8d50c2d26263c08740930f1dd44c2c73b0d3924fe49f85ce925324a430c45518b2e15424c1c3bf08d5260636e878d0ded25fe2e7897d8cd21dba4bdc76f0ee21bea4bcc59b0c3125de03080ed0d0a1a7e3bd869e92eb165c30b49738b26185a4b8c32105cd25be36a866912db1e0c2fd496b8ee624042a6496985ee17f24b3c3bd08d525962b682bd0bd9085e1598277062a0e6c171829b042e090c0ba820692c7175c2fe89618eda257e3c0877e92bb192c2f5495b856617b24acc571128924c62b885ea8d7b24c435e49578ce225563c5861892a715c42f649518962127a36dc66f0db5253e369894d8cce252e3b685d292930cb402b49478c8e17ba4a2c2b70be1250e2a0894191ee1b5a49fc76b0ce21e2c493493d8bae186449dc76b12731e343c549378bae152c490876a926b1504483c9070ba924ce3b787710ec124c63b2877291ab23543c546b58ed21ad2374c6710dd124be31e860a925b007400d8288925712142f549298ee21e42386c7690e19249e2cb8618924b0f0c2a5492385f60a12490c78d0e91247e2e2863f091e17ba485c4151215247638887790e05244e22789129237169422780749233171c2e149178efa1d4e3c68752922b112c489c25500e9244629c8014921f105c10e8056921b1614453490b882e182a484c20105d1241e3a087810ed9241605d88fe92071b8c480c7650e9d23fe0d781b1118f231c00048fd85ce050424f48fb81ea127a47cc36105cd23de335874491eb02e415348f3835a0a92478c451093923be17385bf0c6123b627984f100e923ae33386d3050d23a625f805691cf09f413f801491cb171431c863291c71a14470c04911bf196c33c48dd8b0a153246dc6550001236600080490caa1de433b48d78f1a1b72469c8d30d052356338876b0b9d234e3bc871c91a309dc18a82e6919f0d4c30c48cd860a17ea465c3c911930ffc1d948c780c219643bd8684918b1a1403048c38bf223063348782917f065c14f48bd815211c245dc0230116044407b806300ad) (ReplayFast.packedGroup 6 0x1e4c3b887650e861d8c29e85b108160eda594c131021e0582593c03f02ba12340724b2583f215da591c53d0b620ed4590c45507d92c7e177831b152317ec44c474995221d2258ec315063202c258dc6310c66114409f8074963316cc2bfc5fb12be1d7a2bec57d00aa15fa58bc5b10b6614fc22c821104ca018457d86c88e171de43854b1586a60b42589c05300a21602588c4bb0c1e2c3e24f849d0452044c485805686e30f342b2436f86e201bc1b74b0d8f061cdc25585fd020a142a585c35b09ca186a494c9290e992c2642b88ad10f2098c1a3837a960f133c2668056899713242658056960b014c02a833496070a7c14d811d015d2c061a182a4932f00dc4cb4aff8046009c238499993320a1a57cc18f15f229e257ec7fd00e92bee3bc868295f325041424af78752100257ac485114127062a589c10a792bc6011802708e52bbe31b862f06c6194a334cac30cd2134e56184d294a318e42e2862e89a7134c414858514a12a8e13185ba94a3129c4188aef154629441da88c38a7a230c3a14aa389a620a42a5874b0f021dfc5514a51810e02045284aed8bf220c2565c771076a1d0c29e44d38ad62bc42e385eb0b8e2bc45618831104213f4253881d096220942f88af509a6190440a881905ee17fc3bf87810df22bb45654af5904a20c441a84db150925563c6858712a92bbe025804f15dd2bce3b8874295e3013c561804b15df122c24284d495872b0c410469b8ee21a6a576c341068618cc320881895d719042f74ae986fa2b9e4c082a695cb0544131837e9537269454d85f895c7165c5004ae18f062b7e53482a68dcf1c043734add80c6012c56dc09301ed2b6648889a510512b5e04782e695ab0d34569c58712792b4604380810faa019c1f983f507760f4249dc93b0c2d2b3e14085c2959b1dbc3b8879112e9195e04280830cad2b2e1be837b02a2098c40482c110192b26406857107e52b1e4d28a670c352b165338616958315ac2f8478b8f1a1e2c55cc5870c312ace3c985b914ab1d943b149cd868e18624cdc2a7120a0a92343c68700c11ce604b80b501bd1cd62f483a28ce3266c28546678e761ce2269c4a7009e012c418866709a618fc4e646678cce18fc334cab31059199e418873506c62064312834109fa129c3ea804f00961e8441284d50ce2170c473827705ba20442528305075217f43bf87830cce19a437c876d0daa0df41438151012e2024238848913f7174c41646718e6a0d8c025804f09aa20c432984fd094e019c0278a9d122220a42c28087010217e43be87830ce219a43a487430a96121452a473589fa013c0258735157218e42e286410c7e20c431b881909a6135456085c113f60b9a560c4a70faa1e842e188e704ee204418286030f0619a436a8287050a025c50c8abd877611c255cc735094e2ae42df85c905ca0b9c41481f9157a16145608831158712ec40e4ac18bf22afe48b8576957b0194031804d00962af255cc73509fa0194031804d009618dc55c82e505ce27ec55ec0f9001e081a4fdc0f513f6170a55cc82d04fe09f427e86370e6a0194031804d00962ae407c8abb840e0ba255cc27d0faa1e8447385c100ce019402685d30eda199c3a085ab040e0ba424c853d076a2ade1e583b2956720c4552c4a713e91cd6253804d0096181c418873504ee0cfc32089cd93ea20b239ac60705de273431f87351061273630384fd00ce013c02584d3139a171431b85c313f62a7600880f5146927ee0338065122216aa4e6c60710620bbc39ac7351059258e05c80ca8e6b129c4b144fd93f62074552882d153a13f426b84a700ce018c55985150c52209427b8497103220c44e68ab70e6a199c3bf89690bfa20541778a8e9513020c0408a88956f020c040850b02a22024544c48505722a224e6c8191062021c041808110220c144e685fd0efa1dfc3c186710cce19a439187350daa142c1438151012e202424283f301c20f0c05a847c956727ec40c84fd154a20b42e2881d153a20c426b84a700ce018c55985eb09121204404882509ee02e40a884970a161ccc39a86710cce1b743bf82a712d217f41a0881505de0c1454788109567129c54e8831154a20b44fd8819139a20442fc89fb103213f4552882d0b8a207426b84a70efe199c39a8ab3104a2ad625888209567142c0a88809090a276254cc5830b6527361828571101a098c2b58829035a063c30181cd139a1dfa52aca550a7927ee27e8aa5105a19042e28a9d106220742538a9906820d8c40a89fb154e17f440882ef15630acc55449fb8efa19c436e89fb155b12142f749fb857e27ec1534a9989fa2a944168641010a020c1d183a105660af41778811101a2a645564aaf831e0a12556c2ef153a20c425385fc95571e0c5504aa9810a020c1cd862907492a9e17d85fc954b258454e8aa390622a8625385f8953f199c3bf85f8953b207403380630976131427b44fd903a019c03184fb096213f254dc9210ef92a660c78a978f121b6c1424a958b622a4e3c58a918f1a1d72547c27705cd2a3617382e9151709f41034a898152039a543c5f913a2185a542c9d313712a0e2c2854a94fb025c53e4a818b66160c3184a7f87860fca163c2c501520b1a53ec3b508e129ee52e85c294f3063c29f4a778ba629d64dd876a94e715c4500880c94e315c44064a6f869a)) (q (ReplayFast.packedGroup 6 0x1dcc3b287630ade1a942e54527873a0e8c1778315028a149c432455d87320b8c2df80df0fda20743dc85c70b8a15c42fa88951136122c449855d04b21634598455d873a0e8c18a8319062e2ca40b082ed00de287c59a81ee87330b8c06f803f0a52225c1cc82590de6173c540876d0ee61e043b287410ec616ec22a853f030e07cc2ae89ee96370ed429e49f993f211f2540c895167e173a379c0df05c614a41cc826b04b2225c2b785cb0baa1dcc3b287630d4b16cc1f3c7ed103a160c1f386348c9b0c6c306439981be14a444b803f06ee0b2440d87eb073a0bbc18a839910c914a62b889c885c7037c17182590a52225c2ea87730eca1d8c540889b0be7161c2d9452981be254a171c2e3107e02e406f839d07460bbc18a814510ca254c44b85d50eda1dac3ba87810f1a1cec36986dd0d3a149e14282a9136e061c59642e381be0b8c12c826b0a4e225c2948b271126173c3b9876f0eca1dc43b1879115022cda294c0df0a4e00fc3f6881d0f722c6c44d8b3b091a05740738b1d073d149e2b884910be50b8e01f80df06ee0b2440d87eb073a0bbc18a886505c6225c1ccc5cf0eda1dcc3b587810eca1e34369874f0dba0a140c381f703da15bc0d28895072f0aa44d182a501761bcc2a642e38ae227120f4c5830c2a2cca06fc2e30b7e149c1cb82e5073209b412c8b2b112e07a42e787750e761a743b5878d0e461b743b987650ec616f41bb82c910361fac3dc8529053a219406f883f01720a9c154823d034a193444d85cb06b615bc50f81f3007626dc0668099167a13fc0a986a50ef216cc341859300c12cf644b85cf0ed61e343918893169e136c2c18b3388fa0f0c2b14a1f82ea0682326c37710361fac30985c9112a2b5c2d940df807e037a294c2e30b7e149c1cb82e505ce09b413587b901160444058868d032e081a293cb2b112e173c3ba873b0d3a1db43c0877f05c62ccc50f85cb0ade16fc40e864d0c9222642fd82ef073605142938529136e0fcc2ae81f48c9b2cf418d864c943f2ccc59588970b9e1db43c0877f05c616fc40e863d0c86226450f8b3c96672cac44b81e90b9e1dbc3b8879105c600fc5938893166e172459f889496570b8c0e285c70b8a2254595889a94ff115453f4ad78de61524097847c91a705f40bd82e485c70b8c135825910361fac59988970b9e1dcc3b787650ee21d8c3c88ad711362cec27f8649113227d42dd85b316161034377845d0b2a234a59dc587169d2cde4a6889a96670964320864b1136224c2c38b3191822a4c2d94b1f807e12440724ad78ee61d943b187ed103a16cc2c1863707cf23b444843e18ace2252171c2e307c20bbc18a831b10ca22641f388970b9e1db43b587810f1a1b4c36e8285166e061c0d281f7055200fc546c0b9107d0f9e4e2883f017217ec3c187710daa1b841f38284948306940f743e185c60e6c0a283e1112e173c3ba873b0d3a26dc0fb81871481239e4a6889287c30b8c0e287ed103a1ee4320864b138a226c4498b2b09b622545468b3d0b82239c2f883cb07c215942af83b30372112c2d64a8d83ee061c4de42e38ae2225c2e7876d0f021dfc58f8571112e173c3ba873b0d3a15bc44a839b028a26dc1718b3b11350b8e1cd81450c7a190c44c82e3112526de01d803f107e0fa605c80ce85c71db43c087410a7e061c29e876f0ee21cdc3b987650ec61fb440d87b7103a07b45988583136e18dc2dd84d708b6142c1db84ab0e0a22443b488ed0cf6092c02482e5032209dc432421793a217ea0f4c1e904d609b41cb87ed042e030409c8a8c842f003c13f808f040e0b8a0f4c1e907d2226c599889515ae171c10b4ad7912e1fb456b88990f7219345a980bf0266173c1cd876d05de2d563c0877f0bf52d4e01f848d02ba039c1cd8b1d81122c7256bc31b07362b5c09980c0842f02d43f687b90c8e22644e280bd017e003c0478133042e0e6c17783170bf606843c181ef0ee2069437082a8968708641724b338a8e07a40e287ed0b1a2cac44b8b33017a02fc007806f0b9e070c3b988f716852cce01f8b32965716341bb881b0f6e191c3258899112623043c8878f0f262cac3b887810eca1c143a1874d0efe1d8c3b4853f134617ec2d986cd0362085413243e983d202d432088970b9e1db43b587810f1a1d0436e853f07cf061c0f781a5055107a63f6856f0ae222541f3839703d22cec44d83e915ae16fc060813905cd2cee59d889687d3225c3f68ad70182173c09f8b310b0618da1f3c571112e15bc44a80b506ee0b240e287ed10361fac1f3889b0c86224c2e7876d0ee61dac3c087650f1a1d043b186dd0a7e061c15482a7034a06c40f6803f017e048c3798b1687cf15c444b856f112a1fb42c68b4f0c9222645a980bf027e04cc2e789f51662129c1f383e90a592d4e2b888970ade22545a8c03f16752d3e44b8893169b136c4c54b4b835e15325a4c89b10361fac32684ff0c2e1864377845d025e0d6446946f38b1e16441aec0610de60d725a3c18703ed2d1612c85b291a7234c0304b4383de2d060c3853e967f16145984b3d85ce2ca41cd4b3b8ba216345984b3785de0e5c59b4b3985de0e7259bc285030e07ba56bc27f15ad2cd60bd81c296671744598c76d0ee61e043b287410ec61d3c597c53f0b6615340c38259165b06940f64b2187862c82595c58d0f22) (ReplayFast.packedGroup 6 0x1c6e3d6873a8e2f1e9439847138f861caa380c7a90e351bd63d887168ddb1ef438940758f421c02019c79f0de90086010803280531e6c0144017802e1bb2012c02511d901060108040807b01e4015803c801b003403a400b801601d2004c00900e900563f680148ef71fa400a4779900200523b4c7f500291d963fe80148eb7201400a473b8fc20052398c7d900291cae3fc80148e371f7400a47178fca0052389c7f100291c063ea80148deb1f4c00a406b80d60052034c069002900e601c8014806f00dc00a403380660052014c02900291bb63cc801480db01b400a4035806a0052024c6f50091000637a80008d8f1bd436346b18dea1ac2030c73100c1198639886608dd71cc438b467d8eb619f2331c75b0cc5197e3ad865e8cbb1da432e46ad8ed21ab2349c7690d251b0e3bd87128d831dec36146918ef61a42354c7790d811a2e3c086ea8d131c04376443d8e7610f2340c73b0e5505c63b28170887b1c6c21e41718d5205c2030c68b00c119f6344806080931a04024467b8cf60122331c67d0091000633180008cc31984000465f8cbe000232ec65d00012416016890491ff00bc47f49718ba622a24b2c09314f524ee01c89e88a530b04294491b85822c7a48ac27712e1244e29c89ea91e300e448d409b8036026a132c07d04c9064e00e8192836700bc0d943c780620f1a1dbc01f076d117603f845c807b006401e48ed8432287a326c6470c99237e159868c8f1b009c4f343d180720f42231c08708c502b601180ac815f008c05740b1804602c2137c08504dd09ce042827284eb021413a415f8106057a0b2c08302c90106019804082cf020c0b34161810605823bfc039122502fe01a80be817b00d405e41c1806e07020dec0370379030601a80c08167008c0594271810a09c20d1c0250345058e0418162837f00dc0df41c3806e070a1e0c0270781068601281a0833b00940ce419f804a067a3b8c08316511dbe2098af68673009c19c476382a20df23a1c12109aa1b8602a833e81bf037c3a14527863628e206fc5270b8e225406f8363113616343f6881d06be0d8403a84270682206c3db87eb0c321e443b886e11335149e29387428e9b2a4c30c45278a4e0af44a945278a4e1d0e06f836311360d0456988968a4f192c44980df06c6226c1c686471132149c3f6881d06be0d8403a856d068226843c8878f0ee21e04370877f0bf2129c44885f1079a0d043f6881d092220fc05c82ad034a159c48a88f08a4f037c1b1889b06822254293893f112d149e44a80df06c6226c1a08377038a206c3db86471132163430c87910f1e1e4c3b887810eca1d0c3a6877f0ec616344d1853f036214f42fd82150a4d1d663b287588eab07541f7474f86b218623a0c03f01cd1c8e2e389648e0f136c53b46d58ee21b52382c2ef0d4d1bce3c087548dbb043c1cf46858b9218c233cc5c50c6119562cd80610d0a1dec33c86548d4f174c34ecb550ed91a0e57d80608cff0874103467589560c342fe46558bf617e4186830b095201222e5c241047e0a922bfc35b0733138430d435d81320c3414341eb92fe1d820ecc0490e6219fa0a9c0b90552297c23e41278afe16c206fc0df057a225c15d883f055e21940ec81c506ee049c44d80b90baa1dac3c686dd054e1fac3db881b0eea1cec34e835906b629dc26d84e300c21a24341875b0ef21a9c339803d019a033c04c8152824f0b2440d87b70fd6184c0f580b90baa1dcc3b587750eca1e3439d874f0dba1c8c34e82a9054e08f41cc85c9112a2d2c2a583c50b96049c1ae45cb819e00f432c86748a4f16cc2d8826508161b3c1db83e18e621c1a1ccc0b90fda206c3db87eb103a18c431984d708fa224447685a5112a2d2c1e2800111fe19540938779019e19cc01e41eb8b0618c431a85c909ae225405c85d50ed61e3436e87230552152423e41e98b2e226a0ecc0df057a225c2e8876b0f1a1c8c36e876f0ee21e443b987650ec60aec41f82c903d602e415482a703d2149c11e883f0172225c2e8876b0f1a1c8c3b987650e9e1d8c3b687810e820ddc0e2881b0fd6190c2e48893112a2c5c1cc812703b107a60d285bd07c2226c2e5856f03d10f861bb881b0fd6184c2e48ad7112907ae06f82bd112e0abc43285d10ed61e3439186dd0ede1dc43c887730eca1d8c3b687810efe1d0415d883f038a07ac05c82a9054e08f41f086f30a4f226c5a786490a4d1bce1bb881b0f6e18f43218899112616cc2d885fb08b60c34185861584ca012446f86ca87c3069405c85830de6226c30a847d078615241f046f390361edc31e86431132224c2fd85f90a7a0c3418586d389521a9602483b70cf615763b487048a4f225c44c85b113ea10345a443e7846608c415241eb81be0af444b85d10ed61e3439186dd0ee61d943a787630eda1e043a082bb107e0b242b781eb112a02e415482a70732226c4d2858d08ee24ea1ccc37710361fac309864315ae124c2a583c316450b8e037820683b317544c389b681bf1a9406f82e3073220fc05c855d112e17543b687810da61dac3c686dd0eea1cec34e852704d6096439187730eca1d8c3a085bd0b6616ec2c183e708aa226c2e586f308fa27e41e181d90ac51bce30a82a68d4b037c1718399107e02e42ae88970baa1db43c086d30ed61e3436e87750e761a74293826b04b2))) (q (q (ReplayFast.packedGroup 6 0x3fa12fc25f0b652eae03f8a7a81ff03fc5d4c7f5174f1e3c5d2c95f170103fe07f885309b603fc095897110ba191c42883470c3621543cb866f173a20dc24482f1068e1e3c34582d101d212ec5c7c4a3093e2dac23540ff92e204ac07f8b8f11312e8e15f8ac18b8e2b025c7c647171d1bde3c586f6971f25343cb866f1742220a560c491158125de1a38ab881ff03fc4518971025625dc3cb866f171e2e861a38b9f85e21a824bbcb9f068e25da5cfc12b12e22e3e323888496cb0d1c30d4a9f8882118a07fc97106a62a7c4d0879101fe29a444688f510920afc15281ad11621e062e38780953f0d4c4b8812b0c8e12ec2c386190f221e4c07f86d514d2295454f883d091211bc04b82a50cda0a2254fc2c9090a030c25d846f08d62a7c5c38a5396d6128a4e7cb8f093925c65298971139e22a24b8ca53173e2d944b84b9f91aa2772529cb6d14a6235444b4a5394a62e644504b9d868e2e6e1788762973323545b64a5396da1e444be8a53172f174c45a4a5396da1e4436a84bb11aa216c5ca8847090e11bc04b8a52972b2db43c88a6916e52e4e2cb88b097232e1c2514b8f827a128a5c6c76f09452e2e287840d0a152e1e088808b01592a9e34586f8953f12ec235846f093e1274503c111011603dc34ac3a9082601c420042f985f2281a095c12b0d2a21c440787df0f5621a44268aa70f221e3c534895f153e12a4255835316fe27dc15281a711b52dfe17e85fa86ab0d5c1aa88c496e70d4c47a4aa7825621c44ee886894b70bdc3b1497990220024006800b0e3525de540861a825304a4076412b8256217c34a8b7f1136217c4bb88b705f62a9c4bc86d711ee226c2428a5a96df04bc26c88c494b7129c52d846a92f3129c143809716dd25de17d8b7282571a545c3835310461fcc17d8b810f061df436a86e912720a1c16886190c3625e4080859d025625da256c4ad0cc61cba4b0c96117012e264a78286970f1a544e7c353139d2e1600587009707002c39849cf939e2e0617d85fa8037166c34140198036006405c80cc96ff1e0c36a879e939f273c3be4b6585f61a7234ac6950f7f1efc438432f8976182c307832f161d1efe434884d06a6136c30d879115e629a43c98a550f7d1ff62e385688f7f14fc2c38b650b651a5634a82c90ffa22b445587bf104a224c25d8b75161e22a45bec4d714ed074e03c807d03a508fe11a823f03992dee2c6888893cb13044f24b798f222dde5798a7893930afc4e44b498922298a12dc5b30b62096c53d4af785e205241be48bb817220da3fec6950ffa22ec57b88b896230034004803695ef136c57b88b4917722ec42f889b116e12ec30782ef16e522ee45d8b76955f116c2d848bb969212ec307860b04522bc41648aaf1372135c588849f093a013c03388bb0ede11ca5b9c18f129e0a12557c4bb0c1e0bbc3c886d5155d2d2642d88d516910cbe1978949121610842518b7308e52d2625d8af1101a2c3c26b89b88ffb1a543fe88b909b621743fa88990f2229a407f888d06a62d2415388b10b8e2cd405c884881ff1e5c337878f0d161e4436a834705e203fa3fec2c90ffa20d45ba889a8ffb1ff45bbc853137b136c4de4b0f8c1e2c3c30549bd831e26f23fec2c90ffa2dd25b5c4490edd1ff625d860f0c1608a417782c900961ff419a849f0cae03a44d08b6b05a12dd625d860f0c1608a45788b1116e2047402b890b09462dce045880096e312ec5b7c48508dd2db62c388ce96d71a243cb4b698b1a233a5b3c59d0c3125064a0828896cb071c1524b63904e1fdc4714b61831e2d7e4c4898d0a8229f41444b5d828e1a0c3814b5b8d42216a5acc5d1115d283e1318a0e96af0d4c1524b5393421d8c5a7c66f0f2d2d263fa8353035a29b2350c26306f51a4e15f85f481ff0a1c168876306fa03fc09280ed01361a4c3504b3f86a60a9a59ec18f145d2cee2e988b68d2b2a0445287bb0fde2154433818f0fea1e4436a8a6906a60a9415382850512069c05c82f90cbf026c32f869494c7171c5314b3794f2217a59ac48916392cce03f807b0a1d2cb6410800d0012002c3764b2b85e22ca61318778964f00043844b238dce0a9258fc5d311412c7615f85ee962f17143194afb8cba1a82387c03108620f1c000870e8e2b197438a4af791aa1fd256bc2f1155d2a0645284db1139110e221844d07e529ee22d845911c5287e2c28576943702ac194829c93f302e423e49ef826e05824f5c24f04a606124f4c1bb0ad1279e2268449076526de09f80be8a1b05442864987889a0f423fcc7f50ff123b645988058b0a15d2400c13d01ed1ff6033806309f51fe63a288728feb0d4c30d47f190be286c45947ed80de13ea27cc2790b8513d627c807109e91fa6036806909f51f961df83ec8fc30eec1f647dd8a6e157a3ecc2790b8605e414d47d5853a0a8c13c819c82e3069c0c481fd055205c437147d3817221023dec7bd10ed1f2e238811f08d51f0e13d85c28f7b17ec17d88668f37003c13d879a87b315841ec85688f6b0bec4b7879e8f63014c07b47ad807200dc2b447a5835a153c3d0c47b05511e7e0c789228f37028c3ccc29f053a08940ce4781890a2b023bdc34306f51de61a181ad0ed30a944c0837a831b063429f40158f7200523b2c7b50ef51d6e3e587788e771efc3b447318f8e1d92395c7cf0eb5) (ReplayFast.packedGroup 6 0x5bc0d94c6189b6142211fc63b0c1506ae0d5823f0a99317e0c5828898bb122c5314c5b860e17ea62cc63b0c65315e2cb89cc98ab06940f94c538ad60fba628c4810c7e17ba627c6470bd9313622584009897098c1828b1898930dec2fd8c4792be1be2622c5850b65310e0b5828498831ad43664c3f8e0a0a8261ec321054130ee1b482e498730c041428c3784220dea21bc4370a9530d6182834d0f221e5c36a8a690cde0a1415281c718670c141bd497b8ba625ec1be4a0586862812618c56d0be12ffe2b58bfe91d706b44754c2f8b0e15da616c1bd0ad130ae20785f886b70d6c05b82a6985312ec37646f18cc61bc2613c29f184b0e0c1504435886a0fe2373c6e70551308e1c2860e98430e2c2974c1f857e247a60ec5c512a517562ea876b11ae0aa2187c6630de20c3a60dc48701c12fee0378bfa983306b44b5c96b0b9d2bde19582a093570c5417247b9849209ba1ccc4d70c6d0d161a28af686af0d5c1cc41058b2626aa013c37f020a0dea011c63b0c5d000e0118002800f164c26f8616800b09742e585b28007000c00280070eb61ee43b6895f004e17e260bc1b9182b09ac12b4c1382ba12342974c118b7e0d8c3218c0f89d218ca606c19106020a12578c8c506b30d642e58618804f001c0028003094e2bc400a4023804e008c003800500061bb400a8c0b897611ca604c34d05491ee6003800500061ee42e98730980f192c4c84c05858217ba4b7c96f050d300e24585ea9803192c245899097ff19b43894aff831e098c54986fb06f504ce07380e30266058a54fc3f1153e0fd23dccaff0f712ff612a836d17f701c42d54aff890a2bfa5fcc3630c8218ca5fbc44909452fd613b86f497e70cac18d828095d302e45744bf1832214fa5f7c2b917db02a414e4bd9878a231a3e7c3310666015a368cbd90da2177444d88350f9e2f944524be786460c9458380570842182a5f2cb750976183c3058323064a108402b4be3812e11ba5eccbd911711fc61d383d089b313644fc46d18fe222e436882c1057e217c4478bdf860a2be2475c74b0a991fc647585e10bbe171c3f848eb8bba17842df82bd058223ac44747f19166217c0d6818f14f21cfc3a389210d7e1fc45f281ce91d70a0c41a87cf109602e45ef88eb11022f9c36f82a706822f8c44d4be797be0a0c41a87cf131a0a1c177860d0c1e226c2388b07170e087417548eb86860bc415388eb0dbd1b462f0884b17be02e414185c7116622e45f386d111ae226c15482a708e21f2c0d68341170e217c15e8be917d7223c1a1888097d316fc17382ed04360cfa5f3c289050e0c1444782bd031e217a5f2c3c300760fc25f1c47108d62e1c5838bdd85ce086c1764bd98b8e22cc2f0883310062f641cb885f057a223c1828bdd0a7a0ed45ef82870daa2f863c188cc97bf025c238889a97bb1d1c47b86db0f0a0a1c3018097094e11bc44d439794f22be40d6873f060a248446b839697b3171c4598bd910e20acc15b888f10be2f6e17b8b2897b30bec57c885f057a0b04447884b06862334570c0b915c107ae0f585b097af08dc0b781fe97ab2a3c175824d0cfd2f4e5db853c97a30d3457088cc9797098c3c7879312be29545e585ba979f161c29e8bcd949a1c7e4c4875e831b11740c6871e82970c240a58380977b0a9c5de834b0d052f2e2fd8307061217e45e4c40d09592ed62fd85f906120c1c2068bb495272bcc29f461d8c3a2a4c5264bc5898a182c3078229178a015c20e852b0a6a0e4c5e3c13702bd2f1608e8bba9537101c1db4721904a002c004873a8d970c2c2fd466d8b1a19b430b86cb0a96270454d874b14ca007c207898912be1d8429f85fb0b7216c4086821500921bbc280872108b91b2e2c6866d08ee185a336c58d0f221e3c3c98af314ca257c52a853f0a7a26a44d1866d0bf217ec2dc85b3042a05ac2078231021a23840ec86cb0d5e0994466819297871d242d94bc185621a325dfc12f11892ef6153823d05512ee6005800d00692ede1da846a974f131425888a292af255c3be47bf8c962cd23d4cba70f511a2634487888f5304ac3df8b7910ba1ea424584d70c8a0b245dc8bb710a92ee62c383530c321e4453482a70c8a135c05c8855106e12d40ae852e8f532ee43d4885105e20d1c30d87910daa0a1c04b8853177713142374bb98902214a3d4c2c90f52214a5dbc4b50a5e182c3078119176708a419a4b99896211ba5bccb7916d92e5e29e89af13711ea632487a9101a0cbc42a45b980fe01f42dc47c7831e074a27ecb970106021c27e85348f7f1efc5d982c917321f1c45a4b978106021c2994a7594ea2e5a3e3c7c7112d2ed622e80490e411f1e41687c7065e22825d9c12b17661efe1a985870c321e443cb897d0cde1efa5d9c649172e1dac5adc93916d91efe2e7888b05e22d6a095c12b0f7d2ec65bf8b0913ee2ebe25485f8961312ac17f85fc8cdb268c336853e943b05441bf418d831a2382095c0ff02561ed442f412b81fe217c09588b9143a191c44782f104c62c223bdc2630ef52c2656b898d0df21dea50ec0ff113603fc42f88b70ba21db44c689891172063c1448097114a12ec50e8a5892e312ec23746f786a2231207fc0ff025625c437b8ba711551bde1648647110e0d1c17886f716112e9e1a98ba715712eb64af86de934f269c14340ff89b6)) (q (ReplayFast.packedGroup 6 0xfcc1d383c0925317ec29f82ef030e0a6a3a6c34d035a24a42a645e18b0e1784406834d0e99297e2c3874d8e9a2932410c305152e23322f0c34d09fa20940438085010220842c3893d105a171c41484db0c3e1e4453289a513460f0c0d2857107e617840fa4821904220b42e8876b127213f44e58824904320741a684fd104a021c04084850ae20fcc2f883c30582202426d88f514be27e227ec087010601dc3ce84ff104220c440e8ab509fa11fc29684d715b220b431f864b106a206433688290b8e1d143c78bcb12be2034466895910212b6640e847f15b2020c55a8087103a11fc296806500c6019c2748b2c997731d41f64107820e0df227ec81d08fe13f255acab51039328e651882c8b2b16543a74cb7860e1a9a56ec55b093e170c13b8adc80eb024c56e827d00e92b5605782a0887710b421d85b090432084322882d0c762b52524c34d11e9208665b882d149220d4043808310422df42984a4990422924031806500ce2cb265cc263070132de24584fc95ab192440c8ad5106924f61a6893c904312d44104cb5875e0f42654c63b0c1d32861a08762948f0f0c541455b8cd2156a483c0f505d5156e2ad882d120e291c5e9881c8167036c0594ad9994620d2564c305050d291e2ad8a309223179c2f181f68ab7280c2698087010a02040328063009a019c40e846f012e291c29c89110ad6028c1f989790342156c65481f1101a29e40c7828a948f20a4269881d08d60ed452385bd14ba161456488350c8218e440c88310a7a23dc4c487850ebe2334526881112b22032564c58509a6291c0438081194219b44dc88310f221e4c3238a6514aa206456c8a4d07862b22623cc4706f919c60a8867099630eac1e04caf893a2cb2538c0f50945291e269804d009e291c53888350cda298c4144a718b7a17bc2f58a71102215ac4148585196529c66588caf106216f42f58a710f6a063c40a853f11ee1e144f988cd103127ce042808313e532c665788310b7a17bc2f587d100ee0194031804d0096019c65886310b06154c4148cb312f20cfc19e82bd05920e5c4064cb390520acc15b8819101a29343a48a72996316f42f784d3009a012c1c1833f052a11bc40e4caf89a62916026804f14891c964c48724995b0e8c1b1833c9953013429c8065040e19a448882ef009e32a451b883099570dcc1724ca98b820bbc032806300ce0bec40a82eb01ea2cb2653c8d303793296182896e8acf16f42b34ca38ba21dac49c866913723286043808309ae136c29688248113039407380890181327e054846e993b0fcc3f883f499370c8464cc27705c9325e5718880992b09dc14d8c93863a0c7c02b4b6784662d9a648c56d1289086e2df82e705da048410d8056991f0adc15c8040991b01041f74c8b84c632262e789330b65321e211812100ad321613b8bec99070d9c3194c818c7a16941b2863098ff19043914c7d879600e25fbcbf7093d1c5e404800b001a002438b4c77823a02b2614c2a5054e06b405c884497cb2134435886316522182524c63b1491000e0018be497cf000c5f347cf80061f3a5dcc00317712f160018bc4961f000c587432d80060cb2588c00316210cbe001832e80d7000c03547e980061fa2034c00300d101b6001806c806f000c01b4039800600e23d6c0030f592c1e0018b068997000c2654b0380062c0a4a4c003129123a600188e8921f000c48740578006015a524c087010629225f9c121022a0ba207fc95f0bf219d43694035800600e45f98035090a1cc407f802118ee173c3b6898916360fbc20e8c7e97e700d42428c2901fe2fcc00180350e6231f428d873b0b9e1dd44c28c290fd218f43b2848707be1c5c2398bf582a2253e04b8962806b000c61480ff00720084237846b076a1084640894f0c1e31fc1f980350a2f31cc3984035800616fc2e08069006a008432386390c8a15c42f2876502c61cac39d870101ca145c26d861d17ea02b2640c00301fe30a42358421076a11bc01c8021014e047438b860f18fe0fcc29e874711ee19bc3b985cf0e62191c31c86450ae21d94395873b0e02098c1a68a1c98ff000c03684630a3e31f60018c2901fe01b4376849d18f7105c2004c79890e02b263bcc2901fe2fce307894f8452160458983bf08d611cc243828f015903fe614860b0c222fcc4a786390c8a000c3958069006a01d4242846f08d6047414783bf00ae058c38d80ad0646246c07f86f4929f1844398894f08e631d61da8c738b9e1db4638c9890a79253e4a782ef012e0a3c143871a92f705444bd4c65822603da28bc00318c902de05b863d0e56191c28b40b7816e0cac4d9860d044631a621185808a2f31a439840b78656183c001832b016e0e9463880690c1a108c2c082270546145c05480148a2f058426280ae816f145c1a080290066005c15982af05621cc438087170ba21db43b9876b1312295446b853f054a0a9c0e38189035202dc2d9865d0b121a1a638c9e50dd9145e195839d07420acc15887310a2e046c3074517800601a4035806d02c231a439589b30a2e18d431985c90b5531be08b83a098db046c0b04c6b822a03e25dfc42d177d31a601480330b0e17440f5876d0ed6262437989390a7a15dc2ba89b90c321bbc2058239025e1994633c71907f131962c1858d0f5a1c4a631c29d05420adc0ce42d585aa) (ReplayFast.packedGroup 6 0x1343ea80a91039021604281a5105a013c2e8876b11ae1db44c480751012020c04082a9016a02740724313840e326a043c3210c2102160408085009e07b40c38a3a80ef2d040f6404f905a04a441a804b05aa18f440c85d10ed6235c3b6898d00ea2024041808100ca018c033804f102a0d0c15282a7016a01dc40682b512f20bc414380971462038203bc7770cde1dcc52a881909fa20943e880770f3a1dec13181a905e60bd45048a7b1545013e16a8ac3009a013c0438811064228da162c6f10625021e4168129106a012c16a863d0ba21dcc480876d1312021c0408283058a1784518835b0ade20a429e83b50b0a156e49283ec86b7021c040804f06b50b56025882d00ea202427e806500c6019c329855b12f21ad415d82d48d6b012c27e8653106204a441a808501061ad41b1839b05de1a744fd46b580ce0194031855b12f220c441689611029156e02584fd0ca620c44168075101204a441a806500c6019c15885cf0eda257c4fa85fb0ab6129c17785bf165a2aa456e469f890e11ba2d0c48708d9012e41680751012021404185071062012c2d082b10e0a0e922d0c8190bae1db44af89bf102a09dc3b6898900ea202429f81870d4e0bbc40e80a90541156e03a88090bf60bbc5f6881c809720c4032806300ce25e402588190a930c14353404b825220d4033806500c625e441880751012012c15d880d0a92252a025c085010601340258cad074915264c6895f025220d43cf86b50bf5141e5618a4483bf0ad424380a90e8101d62a480751062077c47b87730b9e20b4094883500ca018c033869f05de2cb42838979060a0bec2d088188a0f17142ad85c309a6141c56e8ab110311a7e03a8831144a077a03acac30a92077c47b87730e8e19bc27e88250b9e20b430782ef0d3e20640a8837d00ea0c841a1881480eb1524094883509fa20940ef88f70ee6173c41685c50e8e19bc34f881902a22b0c30782ef06fa0d0431984d7070208cc36d806500c6019c4bc828503be1cfc4e3807510521f4403b879d03160d2c5ec89f88d3f04a441a85491586183c177806500c6019c195897915f2203415e8c1c8a93077c47b8773025220d42a4863913f515260ef88f70f0a1dcc094883500ca018c03388310b9e20b432088190a9223344bc45498c8220642e2855b0a0e170a1ccc3410732142a283c4fd104a054413b881505ee0d0c62385fa83bf01d4414869f106214f41da853f030e13f409488350ab6021c04081df0a0e206432985c50b861524406871f0ae20fd238fc085010224422a4c18f04c6204413b881505ee1de2283c1df0d3e20c409488350c8220b42e7876d12be17e40ef8129106a19044168075105214f41da84a7103a11cc04b84fd104a173c3ba89850ed6271c46b80b90196140c283847d03d615243d045a193e620520efc1df0b4220b235ac81505de27ca0efc53d0a7e061c094883500ca018c03385c50e3e25e453c880d0d6a077c4a9471f825220d42e2807510521a7c418853d076a13f4412808701021c7c40c8a47101a098c54b81ad14060fd41f68cb30786160c2a786310ea20d043378a1c952f04a441a85c5140617ba523c129106a171450cc2b712a51c7e042808305660e8c1d2834105de2b842fd469f825220d456185a1105a18e438f86690d3e206238fc129106a0194031806712f229e429f853d101a061c60e81df0d6b0214040857103e1077e1da8075010e020403280670386077c00983d107dd1a7e27e882502a204a441a8ac30c72183c1778321102a0d0c57446698c7a26ca2d0c0870102168403a88290b9e1dcc4808a4680eb01d440e435b952e0fd203ac075105a0d6c05c85d480eb04a441a85c90ad61214043808107ea0eec334855b00ca018c033876f165a128c03a85c28caf05ac29f45a1813a32ea1adc1a5103a0d6c0c385a10bc320b42e8876d131219a450c45cb976e31ca2d0c55b025220d42e48087010a0204242856b0bd60fd42b081f10c820ed4406881904c614f438f8a9886b7156c09488350cd21724043808100ca018c033804f145e20b4242856b0bd60fd42b086270776100465743578e120eda094c657105a019c032806315da25e409482d5967a2032094c35b194604a43b5893916d104a627e882519461dac49c835b0b422b44404876d131a019c032806315da25e417c8357038a235c34587d100ee0d4c46782a7054a172c46286870d3e1ad409482d48b4313f441284df0fe90d6e568880909fa2094651876b138e24e440a835b09be185c21c89f886b7019c032806315da25e4568880919461db44af85e110621b2c3b588d712720d6a11ec5a10c3208f42a6435b89fa209433a87d100ee1e742fc84a911c20d6c57845e18bc22064026804f15860c6c51b4cbf88b2164c0f54ad1903a121c5684ca38cae27ea576c657105a252c40e8aed094e262432b882d143328bc29e8a19176d2bb64af8aed0bc22064561832b1946184265ec187145d328e026804f0b012f2e1db83e187c21b3a568c657194529ce59a899101591c9600880ac8caf20742f088190e4a20a4336858d1062191c32b8829090a13f44128ad109b629cc56cca670c3d1c9640e84850bc2206427e8825010e0204032806300ce1e042b582b3057a0afc1fa83f309b625e44068809076a0f0c4fc872514b12ad62b58c4e952f)))) (q (q (q (ReplayFast.packedGroup 6 0x330619c849c8c4b18941fd8cc08c4b128416b861083b7076c16b8bf683b713c4312899d0ae60f740ed83df0a5620620edc4f104fa2fdc1df82df01de127402b844b032a18bc11585bd03b6061267ec6df0eda173c574c8f5108d26762e4899c8c4b13c424e862506c6194c278827d00e20ed41fd843f06722fdc23f8b9905be170c2968ae90ace02a429c817904560964639886d115e22d444583050b0a2c6209cc8ff0549023e09c808f01810cf6029805506791bde1a786f699c3002c6704c3d84ee30f267dc6df0f4133e65fb8b8c948b065c5224cf78b820a7a67ac19b054533ce19c83ee84b71db43b9895f14aa19d4365825a979b2f3453c4cf185f62e04344c68905a133be1dd846a99db062c46d47cb88e21f2c0564ceb8a3614542354ce98ade328a011c4ed0045339e2b781ee9947168c6514ce5860a0df2671c9ef07413386004800d0e551ab6356867a99bf098c58c4cdd8232057a194c32902c119ce341803d8ce600f2138c11f015d07ce0fa81f3043e09c266dc21f04dd2fce24184c308dd2a2e211864715160e841ce811b057e015c10e82e905ca1dc4098827f096a03e2545c4230446015c08a8bf305ce090c545401b8b3a006a66cc07300ae09cc2be822a99af0ca4193805699ab0dec4c98284995313146544bc78a6a2f1c2954cd38c1a182c26687ce98d30cac2df829b0c1a26cc1138c68956b171c55a4cd194122eaa562c597158a268a667c1970535333632585ee999701041f64cc9898a08fa663c5a50c613316175813b01f1330e18c831700ad33063088cbb864a0c8c02b42c785360b1c1504abf957e17ea659c86b112a21640ef8844986f085461b4caf8f1e1a2c58a4cad84060b92643c0a10d3d012e0258c86991f012c647421b8096086a64ac04b192932360258c8c8007012c0014be780962f9a3e7c04b0f9d2f160258bc4961f012c5874b7580962dd2196c04b06590cbe025832e8017012c005400980960022006c04b00192c1e0258b068997012c265493b809624ea4a4c04b129123a602588e891e3012c478490f8096243a020c04b00811dfe025877e80af012c02b4c6b85d60b9409d8c6a99470f342b14c9380961784004800d001600e42b14c51809612f425c8056988f02a4618c11b08dd307629c85370e61305602587cf0c1a2f9611382a09707012c0068b8295fb012c27884f315f92f66210842308e52e160258c9295630894090833a947f08a411382a28873012c2b583ef07d6124402043119562174a0e6c04b001a2e120d5c11513c104b60d6818f0a821cfc3a3892111ae1afc36d854d0a9e0a9415481ab039a0a141448439025a084c1bc81090d060c4250ec5bf0b8215943ee82530379130e02584c3098e015a35cc263143a212415c837b05de1ffc3e481ad17b221fc13b829b030e073451f86b897b328241bd8027054a0bcc3718a55120215342c88bab0b752efe2c68ad995b2268a5dcc04b0016002400686f496ef0af4575887116c621ac2b885f50c8e2b725b1c5c718612bae2e28aea9683004c1034b118b8e15b42b04af184fe09f438d4aed8b4a18da4f0c13913c12ba608b815e95bb19b44374ad183fa1c52561c1ad035e064a083c7770cde1db44af8309020e180a558c76d1553257c4df4493807e124a54cc1f90455079602581e500812a5e160874095131e3c4674a7b86a60ab2523c9cd13a226fa522c1b703e528ee2c38870946f05cc60a81a29467165c3a64a31909e21ec40987e3072d28960c7884e9407218c43082f717c927ee252849d022a03da4f9c3ad07a127a602884d493c3023c07b499790c620e443089538686296a488c04b00122ee241ac58510d520c60c3882d834a09640f74829882a1002412c20505c9207620884a5093a045420d84d4882310fc208846290330ce4252849d022a107c26a4145828a246a40ac2550b552046245857107d52036025800b001a00243ad4809848e07d23eac03f03ed1ea612985e1809617822d4c6130f51159e025811100ad158e2b385628b4f169c03985a8831b01fc0c647d180622f623d4c2830f511e7e3e08b628f3b01fc5df477b8a7227a23bcc5c518a11b462e286d088830fc422083f48e73012c0058009001a1c4a38fc44d0ad6157a382c04b0016002400687648de32784373c04b0012003400587ac8d6b012c4cb45e180162c42283c31b0c1d13f6182828489a723845df435b85f625ba094c2f70ef501d605482b5053d019e157829a80cb17242e140638dce1d42026c5c50c822cd2025c06500c6019c03a8809009620745448979009a1e0c1ad804b025220d451985c500ea2024040c2c113590136033806500c601d4404804b103a2a244bc8129106a0204320804d10310d6e5bb880c8103019c0328063010225e42838831025220d402585c509a601d44048a33103a2cd42378819012e329216ac9f1010b063c041ca930f05020609488350096171403a8809009f12444ec404d8c722334418404b809e04a441a804b05aa18f440c804d010a02041a08343102a020c4088321193609dc14d809d82ea0672041c085101a2cf44164081810a2034416804f0ba21dac46b876d131a01d44048083010201940318067013a25e40c782a70e720a2204ec129106a012c16a863d103220b42e887770cde0214406826306f60bbc02780751012) (ReplayFast.packedGroup 6 0x2ca442e4d818b86360c3e180911b01360e03580c104f2360607082c29afb31cc57e4d7986ea35ec0ed84bb097a0ed46bc8d7d1afe17142b5836d0c8218bc22584a512ca03da6bfc4a7196135f66bd876f001235da6bdc07102761dbc2524d7983b60dd425d84bd0962129c1da807300de09541b2876f094a03dc6bc862f12ca15ac3294d798b8a32c663989d5918622d21bac1db083e0ce43c68cb1002235cc4ea84a51af205041ba84b5028235826bcc013002218a4315860d1abf1f3c56749d583b61e3419c83b51abe35e426b84a7068235ec2b8856b1a8e230c29e89d5116135ee26b83411a6d35e60ed878d067200446bbcd73094935d646188b90a7a1cfc4908ae29a2f345c3c14d5f802235cc252814109e200341b28d5f113135ce08a813b01ed35c65c282a09adf0024006801494b3296424f43858c960e126b6cb8910e135ae45b88b50cda22ba6a4c72b0e0235243894d6994ce249a6b3c8fb1aca12726a9c009089229c2684c87d116a2e044364ae391622b8c42e4c9790f6325c4274cf18b5a1b9a610c38d1841330643e8cf110d91e8e4538a2b10ad1cee168887c803300643d1438980e60db20edc1db06820e246a78cc119f203d46b2849d0e760d7c1b184d7076a34246b3473b871233040ed8cf901ea359416b861105ba353c1da873b1aa60dca39dc49d06820da469a84e90c56003440687050e7614f43a388f70cde1dcc3c288cd12f2170c29d85d715fa2fbc2b6871715ca0732684c4e71a1233826b3c3bb0fd135963b783a900d9358e1ef89709ac301cc27d4a25944a218268dcd1b10f1354e1dd806a9a9f01c46a94d4b8ee61e142e789bf111534fe1828afe99830e2467c813b14b33094699438987120d0469f8d4b14b23302616c56d0b8e30b252cc4d7076a29625ffc75b17fe1caa6a5cd3f06820ed46a58cc09a7f0ce469f83b51a6a002429e873f11ee24843b985cf170615ac2b881cd14561ce21c4c38906720d041b4849d076a352c2b58d4e9a97135c69b4d418bb2170a1c4c389067234fc1ba83391a6a1ec42514d3589e212723d8c00d00121ec41e04389871234d46a0832c870b0e1429a4d41870e184269ac339093a0e2469a836e9a6f34241c74d358c52182a1c4c33903b6128c24e84d706820ed46b08d63071229662b58d34871301bc1f183df09ae091c128807307ba0d041da84fb1a6e0e242b98d41030e07b21c4c06f0ade0ed467f8c2504a209541ea8341071215a42df8799071e186c3c8878f15e625f44af85d114b221b269bc38d1a9530960458d3687130d041da85c10a6e32c40358055011606741c48c250f310e2668483889ac70dbc6b0c36511320ed46afc8831abb14f447b88750f0a26fa6adc3b51aaf31cc44b4d4b871614d269ac5711a95151602980550675076e69a81db0a8a354c005836919f20b5c308876f093a135c077835f048e09341a083b51aae356c68488b89ab734246acc871111e14f432d88cc9aaf0efc02b8199045535562f285d90fb134d60ed8d531a6a002a6a9c1410276354a69ac06f0a8a003c69a8cf89aa71dbc2504d5184fa094469ec205030924d61b4836b0015151669e81db06820ed419c849d0282002c35a835f06d224d42a28d4f8ae2353626b8d4b9a12351a2a2c14100160da41a08c730a8924d610284d704fa15ac29c856f030a061c49a861b0f2225f42e7885b179e222a49ac935116d35264938a6715c5351e42f88b30a7a06b439f892111b9351644188951466214a69ec01307820ce40298d3c9a87217c45c88b311022f6c4474d41926a15162a288b69a7b34f469fc1410276128269ec00f01ee128a69dc07100e60dd2682cd051a7304ac440866d10f534de08880f69a0b04ac43f41db9a0a076c038800f17ee34d607b81111a670f7c2374a59970229644274d0f8b9215a40be85c2973f216443d8889173e21aa072c0e301ca045c0584d0583b601cc0388013001e0f0419c805301ee0dd427884a098270ac45f64545915e341c493438f98e622da1c4c8b710be2cf443841db84fa34146878d1f17ee0b5c30880ef05be076c164800f076a304c26b83df07c615c41df846f00ae0e240c381991a5a0e3c2a289b89a6306b45624d2f856e333a695c2b70535304e13e8d051a1e347c5fb82d70c2203bc16f81db059201cc038800f076a12741fb83fb00ae0f7c1f1857108de0e240bc81990b8602b42ec83731a5a304c6918d2a9a5b1ffc41788b110ba04b44374d2b871e26e43c786f31a53161c2ba4d27835a2b62691cd231a4b22e426d88aa9a470e3c3368d2189b6229a1c7c8331006217c459839710e10e260398071045609cc1c4838f11be02240564d1f8a72246268cc8b31112229c42c8845129a2d3c5724d0f9a0a076c00983b507820ce420c83d50ad634646874d1d91122f3c42c4d1b8a7a26bc4a645458f222bcc2a24d1989ae0d04684889a9a2f2bcc29e4d1583820612689c8b9158a22c2688c9b91135343e2d384529a1b21bc59e885c9a17136c45445578aae170a682c1db076a0d04682853c8be71e4c52a85f29a13186c683c9af0a79341639f88f712721dcc2e78ab9116d340e308860b06361942680c29b05420ad40574cff972e22e266ccc731151189653c885283b713c431281db0b8a0d8c13e8bf705be0b5c077849d0b860fec0bc857119b1)) (q (ReplayFast.packedGroup 6 0x33c26f2c34d111134f64668888968715540ed82771a7a379420f846918a22e145a18d709bcb0f7c6f2856b1a7a11bc2aa8de5010e076c05180ab04ee0efc6f88b8500ae171417285c3040614ea6f8c277077e2e1402b8cad1be537961ef8de49bdb09dc18a8c129bcb155469e81db08de02ac0518277076a0efc5c2805705ca080c28b4d3d8f1a34f206dc2a101b60a6a69ec55503b60ce45388087076a0f040298d5b0ae215ac00a8d3d05de0c546f1c53d11ee26243c2875f0bf621744588de3111934f613b82e502ea376a67bc0f309d612825accd3d00152b5613b831517822b52460c5fb0f0629944be88dd16b115562aa88c11b2e182c30885e30c8e33dc5828997078133de4608d970aaa184419987cf0826376430585e50ae235046da8de519ed23062aa856b118127b6095884f10c221cc2c38bcc8fdb01cc3f648c19bda0cf42aa85711a0a23044f683bf0aaa15c419e82b319ae1e6c6f8846918a20a8c0cc8df380d601b40348dd29be327b41ef8a0708dd37be458885d14662232460c33d1bda15542b88d43076a161c68388c09bdb15544f68481173235345034deb94ce29b451849ed867a0ed444d858710ea14f44f6873e992f1e0c3be8a65192d378644088b310be2ca44474a6d8b5221ac42681ad0b1a0d4c53688ce9b7b28044264a079b6a281c67c494380e2309219ec555128615ac19e49438aaa18e45ba878d0c150cf60ed85550b8a0ed419e83df0ae2250c5758641009a0acc31984d71b7a129c46188b110ba21bc6f08848946328c44304de990b21ed44354de1831e06b40a98b5f19f5250e0ed8555067a37a41da85711bc2250c43f4de18aaa076c19e8de9076a37842538d1716d12b5e42c888915ae21aa6f4cc0f0ae237a443f88ab116221744468dd7068629a437d86b89bd30ed46f08de7894e230a6f2c1790f31378e2c28a4c9bc30f7c6de454584e608aa19ec1db0aaa303c2e2878d07820ce4029805507be15c42a28641132218cc318833d09e61ee41ce83a1057e05826efc8c31131151643a8545112a37764298883165621924a1c85d111a21bc0c7894315ad15162a280531bb201546ee8db5054205e46314ddd8b8a170a66fc2f719bd36066c0888c9bb70a8414d82b9015d376625189cf15b5303e2e2863f181d375e0d68b0096d317f46bc886113e221ca5b2cd791a362182571cb6516f6185a533cae314ce2da262bc8a710f2315c4434dc38906327a033ccd700cd325e49c88cf192d36de68588b69b5b220445c89bf111d23066db89cd118221e2134c269045535fe26d88789ac7127c25184f10edd34de41f8853141e220a65cc8891972216268dc30510e5231e49687aa8dbb044c36e42d385a20b4c1a1834f06a207f43d987e7118d1dee3bd887498df04746374b339666208a3bdc2fb10c91ab635681928dcf1b9c3bd87ac8aab35fc6cb855500e21dbc4e747b18686220a2aacd7f1b2e0ed46d284d70aaa13a46d645559afe365c6d284d7076a15541ef8daf07820ce402984a30f620e3c68d8d368f6303dc305862312c915562aa8d7f1b2e0ed42b7860b0c2219441c7832b1b8515566bf8d971b4a076c278876f094636d46b183d50b920f043d8805300aa15bc64085a515b609d43bd820904ae15542e14dcd89d637326eac58d0fea21ea6e9c80d0e7219b46704dd1832a06126e7c26d030206540be822b072a07b26e6c4a10a5a04c407b4dcb8c6e371424e4dc992fe1d5c2ba4dc783360a6a6e0c26b073936fe5c088689a370d4c68d4d7f876a0f7c6df8dc11afe265e4cb8cf9027a11ba6e2c44b0edd37061da878d0672370424e4dc38256346a6e0c4d71b5b36b41c74dbf87be0ed46ad8d7f1b7b265c67c846f09e630926ddc34d10e536e617d82d29b6f223c46088869b6b127409e84a29b6730941504db189b62b126d7ccf912e204f609e8c249b5b31cc43e8d070fe936ae3c285fa9b53230c45c4da787be0f742954b6990fe2da44584da5893a265c19c4d9f831e21ba6cbc4bb0f1935d600480f69a9b12c43c64997893a1a5452c436f932e21a20edc36f1b4a35ec1d583a91b2e076c20f83b50ae215ac6cf8d4d094e35d4326832306e618341238d991a8135361a0805701de35342524d9f9b3e171425282dd0b8536960ed841f1b2e0dbc25383b5078211a425d8c510ae215ac6d28277170a35c414e81990bbe1bfa6d2c2c91b47230c6964d9984ee3662123c24d048e08aa6cbcd971b430eec6ad4d9f86d213c40064cd9876a0e3c66c83749b3b01ac1b94d9b86e635ee0a08d7a9b3309f40cf4d9783b632c46cb4d7184ee35c26cbc78d03b53656501886e9b270a6c151827b015d364609588809b1f12dc02b4d8d912e173c3b6895f0bf222626c5c11f02420a826c4c2790f59361e12a862e87170e2c1c685329b0b21d444d85a910c9309e13d8c269b030bc46c14d7985f60bdc4314d4999ae0a721bac8c319fd0dbe6bc81db06ea314425d84690962107c2538341076a36041dd85710ad636141b782b319ae1e6c15181991a91361609588c310fd36060ed8375196312ec25383b51961336626d8cd89af3076c1ba84bb18a2119423484bd0962129c1da8d79028218a431584f119623604461880c9b0317bc126824706ca058c1dd83b507c615c42b58d810a7605e411582ef1186360e43f888d1162) (ReplayFast.packedGroup 6 0x155447d4d2399b215d268ec49f093a03bc1fe805699b3129c1fb849c968703d447d8bdd05ce12946288b430242105426a4c9798a231e62398c7908d5232e465806c8a5f0c5c4698df887cb14c41f2852e970700245c14b438966363a59cc4b108d5299e5ee8c5093d30ffc03648e587fe00322d3c05513d115562528415170a0f0654782eb049a081a0edc225067d06fe4d288ae81630b642b580b1076a06fc25d8d56837f076c16c81bf0782172431b8dc50b462bb405884a70b4e15541dd8d8c8b4f107c1da8a9d094a03cc5a143d5801a03cc25243c181620f0425d8d5a8783356c05884b1094e336216cc1bf03b60f0469188e50782348c3dc82d90ae227b21e0c2d9037e076c69183c1181e20621e0c3c10162348c2b884a7076a36a45338587192e17e21e0c2d90162107c691857107820f7419c83d5037e129c0ed83b51032129425b80f300ae169c229800d040234743258ad5167134762d38da918e2161c68e874b0ebe15340d28b4504ad348e16c8d5a9a33222c182886c99630d4c5f549fd910221ec4fe887281b71f3c06d4545970a09dc6ed42e1835a214a16ccd231a3232c40df80b1083e348c0ed8b170c8212ec6288469094e0ed41648825077615c46af80f505b2350429d820305ca0bbc6968d170c050b666cc827d05b20b8403585449abf0b241048bdd15e209fc6968713005200cc6fd4d5d8daa13f26acc19b053d348e69183bb0aa9348e65880b1083e12c425d8c5108d2129c0ed83b5059220946d48c710ae21e3c69189b8904b35c413b8219104932c665880b0968731cc5c143759166217c44788811456240c6eb433d99860ba20dfc1bf0162107c1ba85c5168623a431c860d06460cf400880130756357a6a3c85311062f344324b438162129c1da8ddf037e15ac1ba80b118a206fc0ed8497168634661dd833c96870b245ee8277041209fc1dd857115e200a401987010eb60e5c3894375837e02c41ba84bb0ae215ac3dc89ed9a8a226a484c9ed1b211ee6323832c87530e842f2839a86eb02c426b84a7076a0dd20dfc1bf1ab509d61918908837f0eec05881db0aaa107c1e08497076a3144258820917ba09fc0df420984fa080c17641bf80d635f43f440b1816200441d483ab168608240df849c84d3122464f42098c22182c25189cf1a820b6463241bf81622d0c009801103b60ed41348d191ac613c4279880118ca0034028810f04120eec2b8856b0f7209d429e89890ebe06fc12b858311063574526885c8f73171432083a10f7218c268cc4d701620ed41dd8dfe9a0f066c0334c4588a216b2134c0b10752128c07789cf1686076c683826909e200341dd8571076a0ee42b580571bc6080429e82ef05ca26246cc875f0456225412c8c449a0f02c41d484a301de273c5a181db04d213c4320800d15aa15c459cc013033e341a134c26901620ea44e78b431ac22ce2683c3b91b412ce626b800d08a215c41d583a700260ed46168d47076a2e5a56ac277062a0acc56a426981620ea44e784e7001a076c5a18c0f094603bc1348571181e0eac1da84d71672171c2e182771a0e26e46ac88b89673351c68e86e78cda37ba134c4d7076a192c13482bd04d62ce437342699a3209a256ac2e504860e72134c013002209a413b831515aa0b9410c819c84d3135c009819f076a1b9c1dc82ef04d13686661826984d2015a68cc64b002212041de846f1a32080402b46dd8dba2002539cc6f14e534666618a730b7e0b92663cc651b6532b62e48cc697ff21940c78852968736840584825970a0b922cbc31704d308041344517869a222a096c5971bc902c628b855505922d0c1da882505de02c4460856b06462ffa058c8250a2e15545a184d716d629c425189cf01de32b4326860b0c72178c2f286450ad60c8c02b85f705920ed406083bf01620f8c2b880e31a322e5c0964cad8aaa209428b8b430ad60bbc16483b517ff15c45148d2c8dcf2e5c37348258a2e15545a181db0c2220946b388c104fa32b2412c3b516d629c425189cf01de2ffc60784f11c0209f4412800a9c031c6c3ad853d11ee1e1400a88cd0eca190402680ad0ee211bc2f4839e97ff2dac25180ef09ae0ed45ff827d05ca080c02b83bf1bff14f439f8d11927234425ffcb6b14e22ffa6fdc3970e0133fe0da82568dcf28a445c45178a2e1b9c2aa8dfb03b637fc5b584a301de33fc308855503b6145c6fd86e71bfe2dac25180ef19fe0c8c02b83bf1ab533fe26b827d076a33fc68b85fb05de0b941018e009bff09f41da88c104060b941918c731ad51b9e2aa8d6301de03cc6fd827d0a2e076c1da85730dce13c4005820505ca37fc1918e0180ae0efc6ab4dff84fa358c07986e709e2002c10282e505de0ed46398dfd945222d2373c27d076a372c46085bd040606546fc82e5034a0bbc1918c730dcd37ee2aa8d6716d629c463a87309183127424f841301de015a373c8c11169155e07982ec8a2f15540ed8d5b19f203cc07a85170aae1b9a2f9c5f31371155e29c827d19f203bc1df805704060b9411285571bf11b9e1da8d6709ae37ea28bc3b50b92372c27883d50a2e14e400585a50dcd2d6613e853916b206ec0054dfb972e1caa6fcc203030937de2df827d1be137d6527878e825b20cc401885f025a21c268cc8b31bca34626cfcd9f10b937c6035806d00d2))) (q (q (ReplayFast.packedGroup 6 0x125c5334e2b911a22ac6b788489c4b004400983b1159d28d66ba800d1469386e43a8d93937e220a6b7c15112c535b627484b702b614c2699c2bb074534b66bc85fa9247248c1b74d0b80a234b2680cd3300ad32fe2df829c98f70d9c279863496a30dac49a8d6e846b002400a40d781ae22dc11a889b09762d4465f8b131a0231cc1da8473170e02b45fb84a3002231ea680c4870b9532fe06b8b51046a226c25d88b70162184423982ef012e35b25a8c23501ae15cc5a8889b097622dc19582af0c222c4c65e85cf05361a343b68dd90de60fdc4764c57920229542c8854d046216ca5a8c0d716a222b445988b7100620cc44785850b9e31cc0f587730ed6116c22c8a5511ae16cc12e83b7165f2cbc3814bc186aa226a5a8c0d7116e389444d4b2f94161a0a513c3f71b911abe283832e86ab12ec307860b06421f3c21084171b6a11ca0dfca691491035e11a80d7037e0d54457858d0d5e209c44b8d0b172e25d41da878f08e61bcc5c3857507ee128a357c1bf01ae08d425a86af06aa225a4efc3f9139b1bac367493f8d861e7238ecb8708dd0d5611a80d7037e15cc1aa85870e391abe23f8b99167210b65c38cf886ab12ec47484b5041a10b42c388650d5e224c41f87eb10361edc06f85d310ea1db43b98cbf127e0d544c68a55155e0be4470471d8e3a173a357c9df110510b625d8894837f08d42b9803f037e0aec21686af115e36dc03b494f91d21814136839c80ef26e456285f30f22069412c8af300ed1abe2b98235037e10b43578d2114ed1c763b6876b0de624e42ba89b907ee289a357c573037e0aec5a8442d857600fc25a864902ba12341f284eb011106fe21681bf090e225a0dfc42d115e161c2b9803f037e145c493445d890e11aa216c587085a17443b589391bca1862216c42d0b9e1dac49c89df129a221a216c58709fe31cc2e881eb13161db4205842d0de611742ba871d0ab71c441fc41bf8f221e4c5798a6514aa06fa0f6c225044207b20dfc5b108aa163458d855a81af08d42b980d7115e16344e681bf06560abc62b89fd0c222c4c597868d129d06fe06b82830ae6071444588af0b1a145c49387910f1e1e4c3cb8af314ca1bcc52a866f0a7a14fc0df8b4b0aea16c42058c370856064c1fc86eb0d5d273606b88af0b1a08d42b982b5007e27341958d0113fa18445898b2f1782253e14d887d1bb2253c5b64b2f830e14fc39f89391b6e26e24e6c573007e0ad406b88af0b1a08d44458d931c360c8443e89cd0f221e4c5798a6514aa2cba70dc60f0ca2370c44b4d93846a209e25d889681af08d42b9882706560abc2c380d718ae18445898cbd0b9e1a3414d876d1b52376206bc32b13fa0abc01f8d010c222c4c65e8bc105360a8c13d8dd904f202a405b84110672105c1d6858107da09b470d80d7038609441cd4d01855e0cac474819b04da386c14d827903860944125839d0c0a08aa62bc2af065612ec47484c10336364a4fec6491471209e11a89fd0ca2173c3b58939104e183c1908c57137127f67128235096a15cc2e7876b1272161c680832113f934062c385cf0ed624e43088b13145e061c4fe82771a02003c07a8bd4959b0fec1fe83d0929f0fdc6c7878e904f161c25f88e90f9e183410e85d10ed624e455c89fd0682326a269c46307d908d611a8b3b046a22e426988ad0ae6209c4a788710f9a20cc3b689890a7a14fc0c880fe929f22b445c87cd106635ac15785cf145e1db40c3898912be1a3429e888116122dfc36989f4904f08d445c8d6b111e209c2a48870904f08d426988ad117235ac413884b02a2173c3b687751312261458d889b13ea129c4a78472904f08d46b585cf0eda262458d8ddf1135137e51f8c5089a735ac2e8823511721db44c4853f0a7a13fc3e6883312be17ec2fc8215021a103c25642359ad608d42e742d99c4602a46ef82d918a108d66b584d30ed624e426f866d046a26e226fc8b11a4a2b3211ac8b1114e137c27085cf13ea1db43b98501095212ac4af8a550b7616c42fd823504261e7a269ce2b1ad629dc2e888b10f821fdc413876d0ee61dac4af8a55127217e42fd8587021a16cc2d8861904262d9c20684d29c5735ac7138e259c4a17424b4c83b107a25a44244e29896611842954e278cda2262712c76d13122c6c59c4e23890e327a16cca3f05b137e613e8df8849b09341734ccb84020b9228ec51d02ba332a710c7530e7d37ee3a98dfa8e4300343904e1f99860d7c1d04e1d8546070c00780ae9c370abc0cd81ec9c33297470bc27f0b8538560748a609c270bc41bd465b97e2196c3654e11863a066c13b829a9c1f01b42004e0d857605741d24b4384fe2d0a705c59f078a152a699cc511a5a02ac6994e0980f601f41bf41cd80120732703c42b0a9538163e786109857257c4c48c2b0a79153e018802f0a9d2ce623f8b38813b086404e4e0388660fe2494c98912be24a2700c473090e2e1a691c6f312be348c2fc4dff814611ca4fec8cf13f937ee1fb85749bc71d643c94c5789b6315a6efc487117934b60558d2c9b8712c46e1412d8c3604b430b4db3862e08741724da987ee363e37985748a2f145c45b4d8d98a2127a155c1ad055534d62008a7093d327a469a4d6194d20a926afc2dd07fe12926adc32311d1241e13f890693a7274c30c4d2d98a211ca2aac27701ea) (ReplayFast.packedGroup 6 0x367c5af874b1455280e10f80d70ae223ac6ee8d05090a28c452c8a0315c334b46bc878315e62c6c238809712dd296606b85c50c82013458b862f068229642c184a71b7a0bec57c860115c220da6dec84d1b7a240c6144ddd9672360e2be80b09a9f02c42354a5994b2353c2354d819b0221fa6acc8650f6a214a6aacddd10e9350e63d8deb10be1ed44384bc38b1a22e210fc0d70ae2087a0f6c06900da01ac51a417f84f21f642e1817f03d91b9e2e28bc28bff37fc13d80a31ab2314210fc8eb01ae121410f85c50afa02c46858e091bbe11ac2388041094e12e405185d90bfe0bbc37383a91aaa2f0e58b8bfd0c5d1b9e721846307da32d41d685c3094a35cc56d8bfb0c6d17fe6c185ff0f061e145328a550eb21e8c4618a83100a16145578431153624741fc45d985662baa1d4c03900da134a10fc8eb01ae12142be80b11a1638246ef846b0972314437382b319ae0ea42df85d90536087c1ce83a5026a0582373c6e71a850ea647580d7090a15f40588471014611ac25c8ddf0082382468585ef0c9e335c3ec8df31c86118c1f683c3075a12943b88d73075209642c28bc30a9538262588e01890211aa5edc85717b6221a6d2c99b10e932ce05f809498f719b444048eb913221d406b857101ae19b444d899b0b8a1904317858310a6348c475499b90a62f6c44141e99132220c43a889b03d2291a41ac35310e9209e25983fb09391c5625d8b0e85a32fec63d41ab893a06ac25240d785a215cc06b8715104e18f41978896904f22bc45a83770b0a21f40e28d230ebe16cc12c8827094e127c24e83f70aea1d5c3ac8af30f0a14fc68485fb030e0abc17782a3184a0d9c098839a904f16142d985b1116a27542fc840b0f061e1457987590a7e20142bb821110691c5606b82d110fa222c38a8e3b196622a4457858510561fec3e28827093a0fdc40287570de629a43af85b108b2266a6abc6b1032532ce1a1888a904f0b4443e888b104e1c5645785850ff61f1445a89bf05ee1e146fe8abf14aa1d640fe85b1100a102c214871507f12bee1b2836717051a2617b89bf06861a221f2c25d0b222c62168c0d707ca38ec16849df909e293443948c780a61002302c4bb1c5d0b462b983e501ae0b44302863d161e18f41978377038a23a46ab820d0b0621d42e7877314aa1db43798e3c906b10a40fd89df04c918161688bfb0c0a12741fb8a5919650b462b983e501ae0b444638605093a0fdc2e7876d0eea1bcc4c28afb106932ce2e7876d0de620d257dc49d093e369414181c514b211cc098809707ee24362ba8805121a2a664448d6f196527fe43c88731ade20ea463c63d055e31a4317460587ca12ec3028d56906b201444a46058b9e1dac46b87731202007c54c88951c8e20d2168c3e501ae0b446d28b0f093e18f40748da70c0a21d443282f11105181643a85d10eda1a2c700432d96261842168c3e501ae12ec25f84c1065a181431a85cf1aae0d043b5887505a231ec1b28a35084e235c00f8835912a1fac40d899a85a3173c3bb866f0ed6235c6ab88651106384c1f3801f05e20b421c4c07107110cb61f280d7106a18f4196483587ca23a425d80d7106a08b444185d10eda263443a8865118e27fc17886071c5a0b462e887770cde0df4704877312021db434582cf05a207f409288950fa22a0a41ac3e50976035c7228883097617443b688750de612fc2608a35024623a44ff82ef0c0e18d409d84a507ee2bec41a857495f717443bb866f06820df43b6898d118e1a2c5c48103059e0b440fe80ed0fd62bea723c3c5150539161f288e90976035c038836d0c6a181c4ffc5d10eda21d43bb866f0d16263454c89fe9c8701c400883ff01ee129271dc4b50c762c3a700ca9905a1369e700846a9907103c29e4a998f6221d24ffc88310ca27fc1788e13030e0b3c12c8a9888db190c64144539c7e1db21f2ce4708a60f9471d8898846b0034005823487cb12c44a88da707ca04c423644539c76226471d887f08a6160c2e888b1115620bc3ff87c90eda1dcc3b5898914aa240446b8aaf0a9a152c1e281b11c860d444cd4e43905e1ffc34187031c830edc29e44539c7622c443f8e4701ae18d41a085cf0eda1dcc3b589890de6295448088d71636114c722888d11ea21242438ddf08e221bc04b82f11711114e2c28575150616c41fb83c308aa114a71dce511c8638ec2d589f500de390271dc0d71c8e18d42e8876d131227d458d8e3a9c8701c47214e479c8e394c44c49cd939a0992729ce471ca317443b688951c9f16146914e4d842a0c3a6a4c2af1a91391e2be80b11672391c45885850ffe1f242e8876d0ee6262437989010a7a15d45a58b271535391e7238e4b8b0639265528a270939391e329857d016215cc06b8e4306ce18dc2df85d10eda257c2fd85f905de129c24f847308d604c42438b87055e0e6c0f0829a9c8b0d941b3880c9c8727d4720c4a714b329647174e3f8de6201271ec5770b6615d40fd826507c22a6a71dc4a71c6111b6258895108fe30942364e398846127271bc36b168601a271ac415094938ce17082a49c63127c239813b184938be24f8c2508e5338e18a8ded19c510d64c4895f0de610d23d2c76b11ae1dcc48087a49c5b0d0431a44358bf214f42fd853f003e103c177810d042a0b944fb81f90e2215dc21a857a94cf)) (q (ReplayFast.packedGroup 6 0x182c307822905060cd408c811d106104fe09f85ea9063220c44d83470b1a18843c8879714d219bc5d08853152e272232ac2f9016a13a416c413f8da217d205ac89505f204fc05a444398f621fa09fc13f09ae226c2c686170f22299457982831b0a14fc4d185f30ae20af4418413f89e613c432085c510ea08d41b286310b06092409f89e50886058415f849115d5110e1d183a1057a0bbc57c8852827f1fac3db889905f62afc2fd81fd0f061e14579875911b6195440240b590ea02d417c4137892200fc2b8844309f604fc09b891a816b135c14188831656226c1a38ae3169e1e443cb866f01692cae68788991a8a18e4595465f850a0a1c0c5865e9657220c2948b2b10a5351614187b11a99343e43a87eb0f6e0a0c6bc85fb0f061e142c28af30eb2201455f81fd11b619563818a9b0a79167629489c881ff1df4466401d803a03fa0d0c59d0ca9009601281a08a4319142904bc584fe3512304c4bb1a1d04e6304864c81770a9c05d8138831b26a40c64bb580fe2ed24cbc99708d528de67b8dcc875300841d44025804a28da290c48117891476290851c9aa712ec6d34d458b8237da1e0c277078114be13e852e9a1f36bc5bd4a8b8a72343a304c6091515305602a8c1497ab09dc5ea4ad586be2b52412c0551049281e2348a06943b004c50e4d2f8c8635b2236c4ef08d932c66a988fa990309e46974aed8b922bb262ac2c919612f6e2748e3a96f712ec2354af1880e380a52cc40707f128162e48c80940709dc578404b8452012a2ccc2bb0fa90e0e03d807d0701052626e81490a150be603b8896828b16640d8854c81b722542c68a0280ef035c17c80db0c8a0e0c03b8491093a10445ed40b594d2220c4328e331442281405a8144870721d41c182f901b6191c44d85871407233c3c88a691393220c511883e8ce3105c2c0407785f2036c323838301ae23a430380770ce221d415c89c90b0e233c3c88a65112a35144d1819b007e31524e4c2b9092217c42df829b03360dd24a7c44707e519c606d82f90706129c32286471136224c441883f09b619c44a6407785f2036c32286470706253c44d8909058200fc44a889309b601da4a7c2f901b619143238d7681b70be406d84b514062dea06dc0db161e0be206dc2f9097e0e0c06b894f13920ae44eb8a330bea16fc06d49c9939214a4484494f85f212fc1c180d7129e28cc3e78a590dc627b252cc2b71a5616fc2f6494f87060be406b8d771b0a23a43dc8223044e12fc4a482bd129e29640f74d7787062d3c43a4d4d9126220c432883f0dcf2e6c4c088f487070be406b85c50c7217b458b8a510dce20543dc8383089638e43078dbd1aed2e762e286410bd9284e50988f4952f124454b4b4f9126220c44d8865107e0d1c5ce8b4f1341350e1c4863698070d0c41e4a5b8f62224c441883f14b62e7e4c08a2285f30be444c493b8b8a18fc60142f985f22e7c6a1893a8d27192c24786929277192c06b848b127617d445982b3057a37aa6a1c2f9173e192c06b848b0bea0acc15e8d431277192c24585f5057e0af402085c5181e24ec236836518420e2c1f8845f001a35326d2c2f70bf635663c18d5594d2288a693c5c50c7e17aa5edc33907d60eb422383d0973f0be406b8875112a389c441889b05ee171431f862f0bf6160c3c1878515e6299452a848b0a7a152c2d883b5078611541f542f991320be45cf82b3057a35645184b9f8bc60be42e2864101ae17b217cc2f9113127165ed887885f30be44e282b71b4a22524e2c8930bc6171406b85f1092227125b7c7890cde254a4e2c875110620fc17b85fb0f1219bc44187b114b50be617c889510ea224c44188651aaa233416087890f622e7c41f42f99126225406b85e30b8a21d43db881b0fd6220c4328d79119a0f943c187870f12271457986d50cce19bc41f853f0ec60be40a88191031619641a28bab16de143a300c8731af2180256bc8ab114e19b445645e3912a0b6644c866d1135087e0458111015d035e06b821f05b22dd425d85e308de281c23542d9843e0b6471d80d70ae22b5a5cfc66f17352b5e10f80d705b218e469386e693272e7c4c98ad69baf213c4308bcd10e536f64b28cd09a4f0b6410f80d70c722c5c52885c50f7224ec4f28367102a112c222849d11d218241118d270bd20afc02083ed1c861e32693c5ef074a12440b04cd1802231342524a33897e23a43e782270c190b6606b821f05b228cc32284b516f728e4305822916f62c142c04b7b947212d44a4890b093929661d28d3b026a1ad2519c0d70ae20b64475c89b11d604ac42789bd10f10b6606b857101ae087c16c887b116621641a986e314be222216cc0d7043e1b8c16c8a038c8a122c51c8e290f9d1b8e3dc86470566279419589b318d223a40278227147e296414d42d985b222044278a3310e50b6616c82f3915a215c519888685b30b644298a3304c61f344018de11bae0bcc17a86e314d2295462b86fb19a22a8a16cc88f10a22dec1a984db1a4d087e06b821f116221ec6de821f1162035c5018ddd114e384c43d85710b8a216424285d91112337c4df85830f1218bc31b866f0bca0d0457282d91089384e10f88b1116621ec2c38d23151137a61318cd49b7b15c46f44a59811a02ba501c21f112923ae0958860843f035c475821f090a15c4501885d10de) (q (ReplayFast.packedGroup 6 0x1dc1ea8b431a7a314e29b85391032207401c802118a534f603b85c70ad6094c1e58bc50b85094e2b2855f04a616b2689c5c70ada06e42b243d580ee0f5468985370a7234c425f8d9708c62a7401c84389a6301dc29c853711f612746b38039082210e2689c3d500ee171c2e18bc50ad627b61e58a1c923f16b461645578b0e22b20ddc561037605ec2ab8c9287ab01dc2b683d50a6e14e429384bf1b2e20b62318a9d007200841f7452791f612746b38039004210441f743d580ee15b42e385270b862f141e5882d0aca06e41ea452780ee15b42e3852683eb17c41ed81f48a4f170c24e849f0a4e2f12416c8e9075a12642af82750b59149e1d680f3096f15943d4855e816b112c223855e80ef02d408584e900ee303c1b585c50c7e18bc3bf858317f2272424585eb0bde15c416c845f0a5614cc2be84b70162057c06e83ec85b30dac1b4882d0e7214740e641e98572247a05ac10b0b9a149c05a81e905b22192293c10b13da192c29385e295ab2b544244d0f93b628e267bc8b9111a297c42e4ca187fa10924f6c10b1942178c08586450a5227b2650c5e30916191425a860f064a32ec2308bc6977f34f443549b584fe26d210bc2170c352e7610d849e83e301bc039824f0f520bb417281f101de076a368c6d110e12cbe47d8205040234740354add857a370219ac2bf02ba0cd256ac66d10892a5e3368de4947319b444449db8b0e276a4e4c645096a28e44e48507064a32ec20e890b0a6214ac67b848f02bd110e0388442946721ac56e887093cf22c442e81ad1a2502ce13f80f500120254126811d016504e632381388feb29ac3fc424d849a0baa20cc3f307e21064231461f9baa1fd46dd861e934f17840f949a5910e22ac466886890531294414849e91bf21bc4468bcd10b913062c3812d0f221e4c5328a550a96130444445459ad22692260ca4d10b10ab62d985b104c210a41fc87190d8e2f5c1564225911234c442841a3844a068a170c24903e907864d385fc8217042c2e680db0982237c18a82b305c219041b18b9d15aa0e740f08cda8983042c2e680db05c20bcc164889510361fac06f886511320e5c42942f386c6190409cc1390a0d0b86449810b0b9a036c44a80df11360b846d8410b82162254441839310a504de2c2888d0a3a2172085c10b056e173406d813705e6171413b88951126220c44c85850ae2256449484910d321d2c3af883f11ba16cc0a881a504b207d45468a9685e709dc19086390c1a183c58988e9146608744838dda826f178c09b85cd01b6042c13b83211902130417985448983003c26088e90332376a179c1370216173406d832119020bcc0078277010e2c4c6ed818702ea326c1a08a2d134104de09b85e28a8b2cbc45941378b9a036c08582770642279c52e81370a8a03bc6ed809d19360d041e0c8831136297c429413793ce14ec2e680db02160c8413b82b71a560a740cd88e90782347409b821e93cf173406d810b064209dc4f380f5120e170c1e08bd5043218342ee829a93cf042c4f389ec85e70bcc453454584ee0f04175805500a202742a249e78b9a036c19082771a56066c4748b410782021c210841701e612744f387e897430adc2b881f293cf279c27d4b5189e638da2aac2770aaa03d44db83c1052a02525a0cb8500ae03bc1e04b2f911e0e4c42f4b2b97ba081a1a4c34904ba0dfa571ca650d362d2c05c803d91b600f406749d789e60dac319428b846618540c88bf104260a2a085c10b112a224c44d88830fd6206c4eb4a978076033a4f2c34d0175275e2c684db129a17cc3c8879304ba2bcc5348a6514aa1b8c29e410b8216219230ec51d1099042e085861c933716142d8414984ba16ca085c6390b8a22543db87eb1126220c2c2899b1a8e1bec39b87610b6616c4130825d0a5220fc5468149094e183c177876306962eac0858999142105260a881490a162eac26b8303194218ca4e4c60b1ab618324cdca6514d2220c40d87b71506237447fc3c51063282c47f461d90ca187444c482d86d20dac382481189220202371c54b0cbe0f1459746dd86d22d4232fcaaf076d187644a8883060a1fac40d87b707ca23343c18af30a7e062c5328a6914161f4432e854b0b1e1a1a2cec6d50cbd110e03780f3093e129420a87430b4e0bac5a0840085b301dc27482d911290cd6247808883d307a4430887300ee13a4440887b09ae0cd425a86450c16183c2c687cf069a1474210841d158e213c1e18810866b110c43d41e9912a01dc27484d71106226c0f486450b1a26e430e879110a629a42ce41e980ee13a40f4432982a2288c34b896281b7225c19a80db112a219419482d98dc60b62194c07709e213cc32085d90b8a0acc11a83650c6209241d1839d09220ca206dc89501b621d232ac84f0727161428e43859456214206dc077066a21941c2888311360d1c26b8bbf01b604dc1704385912617141c288990c72161444183930a3a15c4429451d949a1d2450043938f62220c4eb85ed107e272415b8a6910a61bec572438591060bdc2fd87830f0a2bcc5328a550a7e061c4cd85850b66153415b857110590cd605a889685f30af42b885f4816b225443a82f9016a13a426b8655096a1914305860f04520cd44a4867108421074273848b0a6a0e141c985f50ae2147425183d100221b7219ac645096a) (ReplayFast.packedGroup 6 0xdc4049808d09e22fdc31784b919a102362e2864103ea0dc42e1809304fe2dd40468011009a0024414836509d218c4124841b92560ffe6c1847308e231b439a437183ea17141b884f100da0ffc5fc89fa86e30dc415e848515d5046615e86410b8a0d9456e826b0c660e8c08c89ee86e317140fa864106e201ac02683bb090a10562ec87ca86e3073439c85ab145618c40d6875106822c8a0fac64109e60d9c58b41bb8c8a17aa0b9c0b5075a12da090c5ad0ac502f603b85c701660484279836b01e6275c5fc8c0f0c722d0c0b9827d05ce105418f844d017905ce079836b09e601bc28f8277093e10542d38aba8243048405980770b8e19041b18bf9195a13c411a412180ee15ac059812109e2050c03b85c70376106c008827f01ea002412685a506d232b417789b517ba18e4121824b02e6158c0fa844d0aaa22641b889290df1113615c8ac083eb0adc0fa41bb8a7209f400589350b4a06ea20dc0b3024213c403b85c7046a07c62d2806b07961f72090c143016601dc1e781210ad607c2090c07701660f3c00780f511f6002425285a307f6294409043cf86d22bb20f8c07703e214e405985c70016168c37843719a6e224a0f8c143016601dc2e381f10a6e00e4010806d0a4e1e341f783178836118a0f8c8d303e21da4576800c83e3168c1e7855e828702cc607807709d218fc4ce86dc816701dc0a181f10a6e14e405980f3028214420b9c3170e8634d2059c0770ad602cc1b8807703e214e429b85c10286171c27d87ed0fd2113422880f51962158c28f81bd057a1c8c62783870b4e05ca059c0770ad607c40a184e706e2192c03b85390a6e171c34984a10bda17ac4ad80bf016600e21b8c0770ad60dc228ac90b14e10dc60a183710a2a113427d451580ee07c429c85370b82050c250807300da03d41b9851e8943145435a84a10ac5145628a8c930ac601ac12589b48a2b311412789b500d50dc603b85c7028607c428a837109ce14e429b85c1091617ac2f886450a32156401c8c9301ea29c41268b6b08020fd464783168a330fcc1f58021067229c2288c06f00d209fc28f41f1828614440a0807703e201bc03885ad0b8e09f428c451180ee15ac288471f89360ff419e451180ee0f5403b85c7028619fc28846e1869a223233fc44d08a2157a28cc56b037507c603b856b0a3207c40a180770b8e094c3f6807703e2050c2e38cf101e605041e58bc50a3f2cac176451980ee171c0f8814309d614463b484b719e214444da8c7c8a2b146428f85ea8a23092c127856086e3144428a85ea83e301dc2e3814308a21c7a0b9c207120d050e0a1807702e614e429b83710c961c8c0f8844309ab01ac03485ad0ad6324a0f8c07700da23ec3c681f086e301dc0b98143139214e429b8371088601ac034875b0e561d942d685871926348c2b6875f149a07321b8c143139201dc0b985390a6e01c4039806d06e62d0a149c8f5109505ce03b83d502e507c622f8d6882e705cc0f1c56b00ed05ce0a1807702e601cc2e38371016a129407a806d079e157c22281bd0b8e122c1f981dd0be106de526885e82e7050c03b817302f7192c62e417380ee15ac33f827d00ee171c0db817316b201bc07985ad05d605ec2b0417384fa05cc0ba856109420b920dbc0770b8e050c33f848b0be2003c4e481b7170a0c7c1498c8f096611845ac8a370ede0fd20dbc2ef0b8e09f40db81a316b201bc2d681bb0ac20d040d284d50bf635843c141b784fa06dc58885ad049227ac25081e303e119fe03b856b0cfd193632688b88cff01dc2e38253088631f2326c88d069a33da26ac85d10de22346cf8de8888703d441688fa882b1d0c24f431780a61b820a1c077028601cc22185370a7201b407a88fb094a105418b81218b4e13541038121120d0c5e0a1844300ee14e429b806d01ea129447d841500e601c418b8cbb120e19fc32683728887110c13e891900ed110e18b814300ee171c70b85c31abe01b20a1c1430886314c68980f5105b38d454e47fd911e1a8442f4443862e01dc2e3844306c20d7c678444380ee15ac0a1831700ee171c3b4825301e601dc6988443094a0eb45e24769896e1ad43bf8560828701dc2b58077028614e429b8d13097e1e34416414380ee15ac18b80770942171c2b086b506c203cc0a144a184aa16b20a1c077062e050c13e8341034a06dc0bd82eb05de32ec25f84a107ee059c447876910bd059e2c385751bc618620a1c5c71c2e050c2e182dd094a37c41d6891f04aa09443fe41438b8e234c2e182dd094a0eb412940bd817a059c0a148d3806e00e42b243d584fa347a18bc07707aa04e45a18c530b8e0c5c69e8d5b11a615ac1b848d380261e3446981b71986106c6b4c3cd0871356e62980770b8e37c440c88c9879e2322629cc5300ed34f669e827d1a8b347c03b4d3d80ee0f5409c8b430b8e37c42b585c70796094a698c2771231329e3238722862f0f5403b8d13062e127403985c7089602d41fd84470ada330c65387fc9a2701dc29b85391a6215b4293431787aa23ec03b85c7093a127c0798cf1062e2f1468f8df0862f2cbc50b8d1d075a0c5c68982e51b3215f42cb4a178c8e141a1eac07707aa285c2e085370a7201b407a8b4311f62f744744a1780ee0f542e3807300e215ac378858306e2069444d8a1711051da6131876887ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171431b813b105212940098537075a30b216bcb9f15c90ab62d18d428387053c5d541378a6e170a044c11701110466446885d10fe21bc131818f05e23352080c7f1083100f627884f3001900ee08c8639007600f404685c5090a22c42c2888d105e1f2470c81370a3202043e583b50a7a270439f83c51242235c418854c807b00ec08c863f011a171401e88871112205c3f387b3090a0b2470c810110c60e5c32d885101021f2c1da83bb1452230c3b2830d095205a446c4101890a14641c2817f0e9500f601d81190c7218fc04685c5090a0b2401e84df010204044358bbf010a2162080c5850a3a215c42682ad060a040201ece190afa121416481c30f960eec05885f10586071416b87c10fee21144538bbf0e26054405c878302d21a6c01e42d78f960ed429e88f70f0a2694156c53d13121d7c47b87850e7e235c3a989210b0a23345148a8311ba20142d98aaf0aee16e43d58379078a241415641c3890a09dc28c85c303861f043fb8845114e21640a8826302fe1be43af8cb9069228240a585bb060e2eaa0f9c7491499070e0208485038614ec1d783ab0fc20fc423584550bca12e44cd8c950ec2061c54941c3808205e41c98857106e054405c817f0d321d2c3af80cb1506266c04b83c308aa1f946b8417f9312257c5508bd282c700240068020822f058c08b8c30820329f44b740998b0a049a01dc03b0132035c2e284890be20b0408c808d0c72137c6ca8d81018628c408086e68077026408c86390c7e02342e281c310fe22c444688ab10920d0c0a88a2301720b743728a69130a1bec06786b9007621740bf81f2838702342e2848505c2070c28c887315c2218a0e1c1190c7e169c08c863f01321714242808d05c214640e183410c6e13f402a8bfb1b7a27ec6e287ca83870b5c0e144fd9b1a314438e42e1823218e431f808d09f907ce2e28637056e2fec31b80d703e6112c252896513f507ce4d387a905c1070e41d88610172054414b417f81ae0adc2ce806f027607cc6c6817f038516761c4836d0d6a202204cc1190c7202342e280990912137c36f859d10e6218c04086e78f6a214236fc4df091221bc0408d808b3b137c24480c301023654080ca3105ee0d0c4c98b290f4e1f6c17b8b8112de1a243c181010b39137e2448c9f01520ae426f8489057222f405885f08dbb36d423743718f06257c3938cfb13f10b5e24285a705ee0dc44228b29106e146416b45a790f23694421455f96aa1b7a04cc5c5011a046431f863909e2157c27984fd038a12142d388890f66205c439883d110e223443187051af216144b7822d024e2c6432d809908b618522d3c4fd038a16ac2d385e990fe0d0c16e45a78b4e211443d886b017205441a182968b5721e44218d591349169e16b87af0fc620ec430858502a22334571878285af26fc3c182d715e6025c58d84708abf13f428cc48512b113f609b84fd111220f442880b9070a06b40314137826e22c227ec51909fa271228cc84510b221ec5cf812889fb161428e884f106e0dc65b789be86b71e0c3c486d50cde13f41b742df98660dba16ec87f111a22ac42486e710dd07860f0887306b6218a0f0c1e105af1e0c3c486d50cde2b241b741e19a5a27c44304119811a17140f0807100e613c458b862f0efe1114225849d094a314408c82dd05ae0b7c2e185190aaa0dc42acc48918090dc65c383708aab0adc70845198e2a15f4139822b02f2067c29d804f008212143f0411983c213c42e2811883c317140f085ab0c5e18c427985190b8a1ce42c2808d090a17ac2b882d88a3302341b64297854e2604672425586da18b409d84a51c4a20a20f0c25503c10a5637d878306de27c430040ad88e636d405683b1118d09562588e0909d21dbc24e41e1811a171412a863106d22dd414a8489180a276428c8d95012e281c6c0846b094e07846bc8d1a852b0da45ba808d0b8a15f424285eb0bde14642b8899705860a5414b824718a10dc6242851884ab02342e2858304aa093c319837109121554001c00316f515562448519014e02842f780d9012e27642f58c050aaa170c2be88df016211ac25384b9092e118c1f683c3130e004c14082e905de180c3c186d514ca0a1c2a5886a8aab32d42be80b1192e0fb402a84628a3317ac4b88d8308e10dc62e283710a2214642e184850bd617bc2be80b10f960a34238451f98ee0ba228cc3710a2217142508cb5008215f4242841901620fb418b846a8a2312ec1aa860f000631dc23943718b8a023452e87c306e2128624289308837358c239437185862ab2046c641011a0dc420ac4f113390dc6320808d07fe31fc28881f5009a171400680090bc2002c38b880d039a00e405c84150f5a18c42b185c106820d8c2be8bb901621ed41b8871b054e17a449486de882b0024005800d082a15ac46944158aa624aa1ffc3651959046606b892a811b046452e808c823307d432085c5023213c45fc841a82330234288841503ea013432085c509420d9408c86310082092465a8485083229cc1ff44a180161282288c64105e60cba250c00d0a751056258848109d2303c610877886e3013420a408d83ea19042e285c3011a003c13e8371001613c420dc62f089627ea1b8c5c50c8207d404685c304fa2dd413c800f009a0d9460786310492106c049cc6f015902362e285c30c82) (ReplayFast.packedGroup 6 0x11cc6858db502c20fdc20880370b9e1db4379816506ca114c2b982af04d6017c31183a280bf0d9402f826b00d633fc13c81830b85059640283d680bf00ec1d883fd0b86015c1478291051a099c123839b0c0100de2e482df0b860f6413c828f05220914125803703e208ac1fe8d008033024c01284f306aa18243118019077633e41ef83d300d6244c19640198076024c1aa86231c4613cc012832f02ca18242398db51c4610441fb80970506135c2eb876d0ed61dd446b89c7130a199c00c89ff00be06ac0e2857308a70eb44c341ab8bae1dd44c284530dbd017e379898905be14f42bd81fd0a8e0f640d281ab0e360edc38188db00be1bc238dc40f08161422378c70b11b60f1c016847c8bd315bc0dc81f10a7215820c0c5cf0eea199c3b6895f18e60604207840b0bf21424455440391561bc422d8180815b17a44584093804a024c63a801109e2135c2398db50802100c20b80ad0303173c639876d0eea007c4af866716660edc381855d083217e42fd8181095619ec17e830b10c1106651787ff19da21ba056c32f160a1842049cc7509e20c942318025007611ac2398c79090e36d408e8b13015a0fdc20083ad0c22004c20c85cf0eda15cc14085c30c4618ac38d826b01251c6e71f83d68c03194c31845738ae6323220cc5c9159d0c9602983bf18f1009627984f109ae00943908a2f0b9e061c3b6876b0eea262446b89c7130a14f41da83251c4611cc38b80970172258c4fc80cd02a21e8438281c90d1a0abc0e64325876a262427984f10016002401e803312f22fc400e880d006a302c63c80530831009627984f106d2009413b8325170a0fc4172820116810c967118277064a18041b484d7077e37fc23980970836173c3b687750cce2ccc37388d10936109422a84350de322c42c281ea8dcf173c3ba89850eda10d4715441b80ca0b7e29b853900d50096192836905be0094311841b19861bc407a88ee8837014c02a83bf192e11cc07a809711de173c177876d12be263414386e6804b0b7c012841b1c321bc627884f319860fc403583bb06d231e407785cf09460cf43b683f703f21bcc2bd441b804a106a373c5fb10dd1ae605085a088370efc02a80531c32325a16fc03b064a0da432986310b7e0b7c35c841b17d11ae607a80ef072b31d463c42df80a601541df8be901ea325a012c32506d213cc278803b0b921a1432986b1004a100466186b8804b194c02a802516b201ac13f80f5136a0934125824305de0e5467382de8d630eec1e585370ad20ecc125871e864b180449780870c220bbc65d8323064a0efc64b8c0b190e025c2e9876d0eea26344c2828710d220e46b788628c030da401d857d162618041418e2304ee19a464d8321122a0d543b88201040a03d4311805700d6170c201853717b2025c51786b1030e071416346b18bae1dd44c286df0bae1dcc4808a550eda262429e8a2f076e1c24358858511ba16cc1088ac28dbf2a64453460186d213cc27886010c52100465d86b994e20fc40354629877e105c6a984a28c0300441dd8c971aa609d22f4c86b170221ea2d5c49f170e11ca1ebc3d710f5169e2fc88b08b3b1cec553876285b70b6c487861089fb18f438a44b781520a8a20dc41b083313c4077811d0946093401e840087e309f40058205126a0b921ebc889062222c21d4c60b0c1e0d541b7cb1317650cb64b28c65065a2002197c63d065d0d6e5f3860e85bf1a9c68642dd8a6e14e403442d78bf225a4511888c85a71274039806f0ede38ba14ac5c90b4a2bb431783650ca5078631d871483572c0444341819b7e21e2098ccc11169046605184fc822f14dc464800c81c30da42ce806a806b09f401a40d998a212e425d849704020cf432940bf9b922e0a048c5c9016a14e44f4408d8076172457785a30b060f3c32989d717063924406403b817e00ec04685c501220ab4048803b090a17142b585eb0c7202fc31f8781011a03641da83bb140e20a40d5846f094e314408c80f10012045c2d28aed06821ad42b183d701c204c428c8181118622320c0c8c31156217443f82d7109104c61a0857d066e0b7412385f9052a061c3c486d506b619bc4918872823312142b5878101b2281c2378c51094e0eec41480e903561dbc2be83a913f614e468f818102ee05f409882790aca0cdc1e183d70456038412c8119102e21cc443888d107a18046bc82950efa1c9c37484d905a504662d585e90bf21e24337836f05be0c141c08151180620ea048c03b090a17142b585eb0c7202fc31f8781011a13c42798627192603641dd809100d614e468f817d0ac10246242856b0f020364503846f092e045c242846f094e0ed42b587810122170404a89b7089a0204461888d10fe0d0c08c40919926170c25b85610f8602441eb81b918360b0a06cc48508d611c425384b9012e118c1fa8c8f01b207842f4888c817f1714242803b0ad617ac31f878107aa169c1e7841900e2168c1e68ca30de21f740de85c10a4e01b404081dd01ea02fc1f884690129106622183a987520eec010803908310ea623584b90752118c1e583ea8b4f00ec1ea85c5090a15ac2f584f109e618a43138c9303e209fc07a8a67171d06ae0d584011052014c4f0414f829e0df22cec27f14cd13f613b8d71063a086417543938c6e04ec41484a506930eb43ee42e180de)) (q (ReplayFast.packedGroup 6 0x1e143ac81790ae9038601d88b50b920f3c57785830b462e0c079849f094a129c1fb85f9122e15d205dc03b10561f1425d849f1aa6127447d832501de0ed41dd8d670ede371416d8cbb006a109c22382e515160d04457853d0e7e235c05d409386d603cc5ee408d811a024c06cc4bb094e27d43e488ab116216140f58c7308b60edc20c8702811b024c25389f5003200ec04984bb0b922bbc2d18583079e12e440685cf06d603cc3b6808d094a1bcc19e83f703f215e2056c1a30ae9024e00c849f01de23ec1ca402591621e9442e40198076006406c83b501c203645b583bf07760ed4012803b00322bf427984f109ae388c67c88470ee2024c43e8a070dba0f4c1ef8131116a051c457853d015a28a42c288f71312188c31582ef1a961d7c5a283a0828f22d4454882b0ff61f142d28563034a06e442d80b902e20dc446d8bb082633814589858115b600da06cc0250076006457e822d11521fec3e284d71bbe211c06c84a718a212ec10688b50bf21e1c33385090a1605340a38baa81b313cc0128d0b1bbe058400c803b108e2bf411688a910561f142788dff08d611cc04b8131115e16140b2887d1b6a0fdc2088453100a15cc3ac86f3038a1e143af8aaf0b66036445a89bf16122dfc30a40d9807621f419780d882cb00ec457858508e6025c6ef8dff108e342c57e882b06d209dc0b288b50afa10d43af85b108aa07c417682e5093610945c241f18402081402b8ca10e61059601d8afd06d2326c33481f9111605444b18a4f0d3104c604b85c90b4a30741ec85c30d6a091413b828d051e21f41cd80d98652222a012c03b003200941da80d901c3129c25d89d481b300945b583bf07760ed401d801911521fec3e2809310fa0364457853d0b0a270439f8989078a1d4c3af88050aee2abc56883f881b300ec00c8025076a0eec1df8b6b19f2024c43e80e910da22a457e85a501b222d468481310f061df41a08af30dd232b453c8db90ca6216c0fc8c1681b300ec43e8a0719f203a4436832f0d3e02fe445884705e20d0c2ce409389e613c4538873107e20bbc65d8dfc804b00ec00c886d11522bf427884d70126129c62884bb116a15f42fc87830f0a2bcc36a872714ca295453c885b004a21f417d8165017e2bec19b8285030e091a05fc5a50ade17240dc85630786099c31882570ca608642cc89f9108d009624a803b15fa0da40128a6701c2160c2d285c10766249445740938076006443688a915fa024c43e80bf116a34243c1878515e61c9c52a8a7910b605942d280d882cb0bec3fd87c5115e28a429f8585155e03f61db8ced0e05036601d8afd09ae03642b781b90d72158c42383c313f102fe01d887d09ae1824605832f090e025c6da888b108e0fdc1788151050e1b5c36c898d0eb2199c37c85750a1e16bc1c04093807600644548afd06d2024c45a81f1017e093c0b240bf80762bf41b488b503e222a405f88af0b0a08241bb803b115e2bf41b480fc841300ec45a81f11a322afc0fc816481fb16140f882c910da20ac3fd87c508d611cc63c8165090e025c07e81f9072e15dc379875f19fa16cc557828a817f00ec57e836909e613c42e48685017e1ac432941f1936a29c413f80f503f20fdc173857b05de068e3ac8daa817f1cc406c83f103462d62049c03b15fa0da44368b7b012a302c6a984870c7a025c2518275108e222c33881510c220bbc4cc8962803313cc278803b0032160c049872103d602fc6be81ab88b205e654d891d14b1024e63a8092815b259403582790b8605e46638b8507e1024e04980190b4a08b431380950b06135c6ef85cf0eda1dcc3ba895f14aa24043338b33015a129c2d385f918e200f42a788ab1092197c28583c516b902b604984d70032189c04a85cf0eea199c599876d1a16377c124862d0b0611cc04b80ad1b5236d2056c27719c61b9a049c0190b4a093c31380950c5a160c26b80ad03560eec04980e1892e314410480e08357025426b8093092a125c62884a7136a299c10482e90b8201ac17785d107661db43b983c312be240430181818a9622c2056c019049e169431380950c5a160c26b80ad136a024a056cc750032169431380950b06135c0c080938126173c639876d0ee6103c4af8901015a152c1db87030e22363c2188a5883030064127862d02cb11ac2398487170e147a04ac4bb06aa182c30786290452160200cc4f309e2006425384bb0306059400c8497030209ec0518095136e31d46ef418198ea006425d822d02ca31441068495094e135c6ef81810b9e1db43b987751312257c52a89010cce17e42d38b33145e1f2445588490a7a161446e850b0e3626542d9814d038e18520c0c5c905be017c6c485c282cb006425d84f109e6135c0b2800f00220024070818082cb006425d84a709e613c40b2818393ea20320b2c0190976009425384d7012600a406cc5c90bd1024e2e7876d12be17e4201405f85be2ada01ec77312022a0a014c5d30eda257c2fc8d0c804b125c25c803b06d2036410d8630803313cc27884d7004a006401e87210012002c5dc80170052173c3b6877513121bcc333853d076a1c6c1db870308e636d41fb857b03fa236a00cc093003231d46ff40379c0a1f3c5f24019804a024c27980190776281c67c806b18ca09e465e82a0803300642be803b0126388c01284f308d6) (ReplayFast.packedGroup 6 0x125c13a402981b21292012c04b17c9006600c84b109d211fc4a881e1093a15f4012876f016201c422f84470a5614b41f98643021e057c0698b98804b2ce400cc03b003200dc014802501260ed41df809100ce22bc45a8585118614f4253873f1bf61272049c03b004a02644578585006e006406b80291bbe211c43e88a9012622d469186f90e961d7c4a98a8311ba28ac2d885b3111610ac0d2885b04b2051c15784a703de127c718847305321dc41cd40938076377c423809311510266014803b003200942e48ddf108e342c01b887d1152026445a8295015a129c25c85f9017e1e142c185a30eb22e0c2ba83f701c102b601d88a910fa377c4238099116a172424f8dff1c6211cc3b88c1d0c6618dc2e186530b060a3c1468d2307361d7c5a240998076024e27e8c0b1116025c194402598ea0092048c03b077e019c14a85c90afa02c450383bb012212f42328093082212646e2876f0232036431b82ad194635941f98c2703aa06f2049c5c9094a024c07882dd09f201a2049c4a50b9227ec6ba8adb001e0ab46518d49037902462e4849d1b9637143b78d7b06da18bc0488cd7071a09ec14e4067940e12ec24f849d0d2a04c2012c037013200a46ef80ad0126129c25c80f70b7e173c3b6876b12be235c2fc887f145e009416b818700cd03de05680930972026401b80291a16006407b858317f636f451389fa81ef00ec31786370ca60e341c3836506ce1f6451a8e4300da14ec3e140938076026401b80291bbe006424e849f1bfe38bc718847307ee1044038809317f618d42df86530b9e1db44af86f3022e17ec17780f713e615ca07bc2af01ee0a6c0cb808c822f201445840f79a0e159a056c03b013200dc0148d0b0032172414a80ad097202fc2c185a3146a289c070c4a501e20b7455b85c304f207b205fc03b052a1724685862f0c6e194c1b3838d070e045c3ec81ed0bfe1e6a056c5c9013200dc0148ddf003200ec24f8dff1c5e38c4239877105ba18cc31b85c30ca6160c146828f0736096464440998052377c1418037003200ec25d849f09fa1814605849d1bfe0b4c3b8809707ee026404985bd0b7e175c3b687750de62614517857b030e07e448681c51a2a0b1c04687ce813312ec24e83f71c62172431b85831b9100a601d809900520ed401b80ad1a2e3422056c03b006e026443e886d115200a450380190976127c27e869f01d202fa04ccc75005300dc01d80ad094e12ec014886d116a21f468482fb0f0a1d6407088af0b0a201404c8429028d038601d8029003221b405684bb006e34243c18af314f2216c2b785c90efa1ba43c2875914aa29a443e88b51152314410680e101d2129406c83f708220fac2bd8487059a2ba2070c87d10da20ac3fd87c5198236e43448341069e0d440fe86370cba160c366868704ca11642db40d9888e0eb44144029805203640564029803203842528411007602b425d82950b9200dc2be84b918a2129c08c820b01ee004466884010c5e18dc223865300520e441c38ce90ade1d541154119802610046268447151503de00c80e1094a172401b80ad0972383c29b8ace81c300ec05684bb00320a542e480370afa3144070800f01e2002410585a3133a18dc3298391070e32f411540e1815a126400c85c9006e12ec2be8c51094e00ec4fd82dd1ae6170c31982810ca605dc0be80290ade09b46e785650b320f6c3e540ad80320192049cbfb027618da046c05307fa01a407b406588ba16aa01bc08d003200ec03280ad076a00dc2be88b51bce024a01bc3bf076a00ec4548277097613f471188c11116211c01b80971ade02ee6388698815b00ec03288a910561fec3e2808d003202ec45a80e1115e1614691874b0ebe16cc2d88aaf08b2051c25384ab093a0fdc40280ad11ba1d5c1098af30cf6195c32e40bb8076377c42388a904ee12ec24f84fd0642021c605849d1bfe0594079888b082e025c1fb88e5189a2e0c6b78731088e1a6454586f3100a22ba049c3bf170a0eec13b803b093a359c46081650802112c101819915de0b941158c950b7a0d8c0b4827280cb31d404682771bbe02ec2be814d18a212e4049817100ca03d408c417184ee0c740b882030332002c172822b192a35c41b1827303ca119c0f3844080cb023413b814d18a20c740b880930972129c01d80bb003201946ef8183119601b42de83af0b9e2bbc3b68775088a26142b9819b00ce35c404b846702fe38aa0b8c3691995053605d857d0076006404680651bbe09dc24e849f1bfe104407985cf0eda1bcc0a68055063a05944728e0f189a1004101819915de111c64a822b0b7a15cc0b4c1d71ba105965978c3a829b127c079849d08220fdc2398dff1bbe09dc01d856707f62b342b9814d126a002c1f881b5032e2cbc18a81850ca616f4319414d9a3a201438940bb8076006404680651bbe09dc14182c90976127c27e8321010e302c24e80f30ee219c410e8227012e0fdc2eb820d05ca0b1c3b687730eea0da40e286f3130a239436f80bb145e05a40c986ab0d52161462b81ff0af1019613b803b0b920f3c03285390a6e02ec5778b510b46154c4068aa50a4d02ee25d8087093a37fc20b8e0e811b006401d808d115202ec45a80e1115e1614691875f0b6211640a384a7093a127c47d83f701de15d43ab8af3163631e20a3c5f91186))) (q (q (ReplayFast.packedGroup 6 0x6407ec6a705ee21d2048c0f1020e03f421380270c86006427f87b7112a220c2c285cf0eda1dcc4af8a550121041e07e80f10b46009c27485c90c6e0d0432184ff00321edc40d88830ba6041c65b876d1312257c2fc8145990612b207ec0f1015a03f42e9876d12be03cc01384e90bf2129c24f4123804e13a41b580f313ae2e74259849e815b0064056889681b717dc06d40ad815a009c274812301e2006444a894b004e13a4727413190ea258443240f1803203c444c41238b92169431740f197b6009a01ec03d0ba102b600c80ad112d036e27f80be815b009c31d84ff0c86006405680bf8f6e226444a88830ba216143b6877303d6257c4808e47176902b600c80270c76190c27483cf0159019e0aa8d32806f35743c140298ada28f2013c027006e0064014881d1032036c03381f500e202f403b8123105203a407880691a3e220c13c85830b8a02fc40888df0d12375a091c56b07960fac24880be81b7009c033803701b5043e6c58dda81b71714038801900ee0b841c9406781b6009c00c80bd00ee019c01b899d01ef0034005808c81b7036c0138019017a019c320836c811b002441489fb0012023420040db804e171400c80bd00ee019c01b86370b4623c406d4029806e009c31c8b1701ee04ec0fa8029003201dc528899d0b8a02f40338d7b04aa12942088a19087103de0148019004e01dc01b8639133a02f403380db8012002c0b1856b026227ea014c019004e00dc31c8b1700ee2944478813b0051024e3d88893110621945cd883e80bf06b40e840278032225c00c802702d2017c0138019113200dc44985c900ce036c04980f700e2168c20a8637071a0e1c4fa8a2f094e061c1518c25093d03de00c8899006e1724033823506ce392c31b4093806e1724033801915de0c5413b85a3012608d206dc8650ba6258443a87eb10361edc2e4836301be18dc42985830b4608d4091825a80bf006402f889681b314e43cc409381e60dac173405f8032009c02f816881232ed42d8405f804e006402f814d0ba1017e0138653006e1724317806713ae024a013c019004e00dc02f809101b60ddc44a88930b9e1dcc480814501ed024631e8363063618cc30685bf1b6623a4283405f80be00642e987731202009c44a8883028a043a013c067006e1724013863d0c6626741b380fc804f006444b8019004e1edc3f5889310ea220c3d885d10ed6235c15384790121009e06c836b0032019c1a082c90bee225c3db881b112608d44418a2f0ba21dcc3b5877714aa235c3378c3702e20a0c0b2885304c61a84551802708b60b120b8cbff054a06946744165864209dc44b88931106173c5178775030e261461e829b012e0ad46b7883e81b3172401b86370b46110c2c1801900ce024c07982dd094a245441480d90b8605c40b28a1c82e315bc6a340d3831628ba049c5a30b062e0c38288f10016058c6398c8b01a607aa033c019012601dc2d2803715da171405e8a5106ca21d405f844d00cd059619c84110262124c1f540938032225c0498165003205a64498899112a206c3db85cf0b0a1db43b9895f0de629542fc85fb100a16cc2d884a90956084c214867682cb0064049803715da0f3c1b280ac829b1db44af8e1b1131051e46b88fe8233240c51540938126006411688971126225408c80f6826310446794119845a0064049810f912a161444b88930fd6206c2e787730ed631cc52a890111ae1b8a049c03715da0d0450283cf0032225c44988751106174c049876b11ae11e41534037803213c42798037046903f600c823481a711540e683b50ade0fba048c76b0eea199c46b876d131214f4048871b06ad00de00c803701a601dc32083fe81a7006444b80d3006e08b41bb80191126225407bc5850b9e28bc3b6877313122954480853d0b66237432f8211038e0f8413240d3806e28140698019112e224c43a88990ba6006440d87b709ae1db44be898912be2c345bf85f9095219ec070c55d1c81034e1648019006e28141bb84d7112e1edc40d889301be226442985cf0eda25f44c4895f161a17e42fd84a9145e29e472640bf90ea296c44c40ad910621d444c82f7112e1a9c44c4037803200dc05e807710ea02b444188930b8a1ec4226883f151a296c56f88990df618e45728a1910a502b62e280679106219417887b115fe35344088852806f017c0338019006e0a0c2e78773120229543b689891126220c44a8a2f0a7a161446e865f149a16cc32b870904c2355a033c019112e00dc033801909ae224c44188750127173c3ba86670ed6235c3b689890a7a1c6c1db80930e110266385876b138e1db4379847d11b60f1c0fe8589086215e2049c7eb0f6e02461a182a50cae0002033c5a50b920da413b86310ca6245407a841a806f00dc02fc019112d00de00c84d7006e08b42e787750cce2ccc3b588d70ee6240452a87eb1126220c44a8c730b0a1b8a01bc019112e00dc00c84d70b9e1ddc33787750cce1db44c4822d0f6e1fac449888310ca21d402f8bf1068a142c0e18508806f006444b83690b921694318865318e60da42e485a5006d017e2e7876d13121edc3f5886518e6320c07e8a2e806f0ed402f85cf0eda00dc3798369083626d453881f907ee15ea02fc5c104fe09f403583cb00be15a424d83fd049632ec174403b8c1e0dbc305403791d2) (ReplayFast.packedGroup 6 0x860058009001a092c39080630e0a091467080e512f20d340a1875b0c8a00842e3802914be0732010c00d001600240728979048a338403187050042178439c858d0e9a2e8438041438bee050c0e6824519c2018c382834d14bd050e0728979048a018c006800b0012008415b89a70ada37ca072c24519c2018c382824b0e4200340058009004224440728645101a050c6528091012e1c5c160848f01c5050e1228ce104961c840728645101a018c38281cd069a30d455c40e5965a0024005800d04961c8407280630e0a07341228ce10b0e095438b848f069a050c00182348287050c2d486f481cb091467080e50b8e1ce42c682550a521c5a072c283048a338412587210016002400680211222161c12a87170582156424780e484ab091467080630e0a0d345094063848a338412a824b0e42192c12b8587199a0af415f81cd0e2e02e45318739035a018c2a6425784961c840058009001a00842e383350e721c5c10581cd1ba606b405b897914f2063c06342558496122c390424b848a002c004800d19c2135439c858d0012002c00684d50e72338426d85470c2e1e44579800b001a002400a86ed090a374c58d8b7a848b006459642359a7e203210dc6930c962e1c15985f4842719a40838b1302c5084620f82a11b1611a4268415f8a5614cc08d815e8417192c24582f884130abc7084205903e00644194201884225220fdca9312d907d62408b9883e307ec16741e783ce21220f7c8871086288c43c41e783ce22320f6c53905ba0b7c0368c9283cb07944e541e7917234943a281e5837e1e420f0c2771232347c29b876483af051c44d41d586820b940e8cbeb18aa36ea0e7c34d11090726262835a806b32ec01a82e6838f233c6dd86188347223c456887111022fac51089810345070e1d78d408373371c02b41b595e62cda0d8c4810375068e44782f117361ff4408884a806b09fc01a40c78e7e1d1c46b86bf0db60aa40e780c70511064e306860b0646132a0c2c8f50d2e35ba0c1cbed193e012c669417f97de02a430387cf077e11d20bec89b106a0f0205ac0b5080105c629b8ab682d318f41b3839e82cb13dc00c84fa82c7108c268415982b21d020a6ccd719ea015a060c0110181051e00c8890826326245f8895f0bf217ec641830d0959048e305841d0a69045e22284510a65039e05582b90912311c07341078656191c30640cb8c8a183430584c90f9d02ee05d88b7004f226c2fb80268177223c0a884ff0172042c2428b7b12e20ed404b80bb0195035e440887105e20d0c06b40fd84ee0a7464a80ab044e015a07bc42101e3121423540eb82d608c410881b31882099206dc1b30cb21aca06bc293109629a437d8762817f0ddc1418b688133006443b4091949229a45f04027804e024204ac179022d024600c88b90b0e1ffc2e78dc903d61db43b5842913121bcc49c853d0aee26e430c8a59047224fa013c091004e12ec24e83f70b0e3722048c0270e2a12ec24f849d012a02b400c8803106622b42e88a2f0eda1dcc3ba898914aa261429e83b516f6302c04b80910876121c42584dd0172258c066850503d616ec2c581cb0ce5024600c80270e2a12ec24f849d012a02b405f8090812b006432884bb003211fc59c89710ede104c1dd8a070222022c0388073197600d416d8caa804f009c04a88b5013202b444b4099803222dc26b88a90b0e26e43c786f30aea1e4c52a85b108b205e45cb409589ae006404a8a771171025604a809916fa006445980bf8b0a22b440187cd0b9e1db43b9898914aa240429e8b4b164e197a04ac027012a02b632484b50d5d026604a84d7004e151c53b84d7012300642e7876d131214f41da8c0b012e1dac4e3876d131214f445687750cce1c6c4c288d70ee6295451788030f9a0ddc0488871076e02b405487031102212c05c8098815b061c6f6868d10960abc05c89f9019a1e840e4885e812314f438d8a2f17e229e40c580910b660f9c5e5826481231c6c3e68589076e1bc43814027804e135c00c80910f8a1fec41588b70a2e222c4578585025a151456c85f302ce1e3c3c981b104c210c434586f314aa15dc2d8840507f21c64363866500922f5c07582f51629024601384d7012223540964091803222cc3e68833111e173c2c289370ed6051c4b54027804e024204ac4d714ee006444d40918032135c44b85d11a221daa013c4d70032009c04880190c12025428d8650812b12ec1d44027804e135c00c8091096202541aa835b0c1e2dec6058cbb0906242c5c8409589d6139c258801919d6146c5b58cf9173229c41dd83bf178a32ec2b38611043a089c1728b591b39009e26b8019004e024653a88b8804f0064328809480330064013893b01210066048801903c5024600c8897015a03c404880bf01ee036c20a80fd004e13a420a80d7104e00642c281311832335c429845f055e34bc02b826d0336383470e81ee81fb006444a40db804e024407b841501e2006406d40f7817e041c056809101fa006407b82d1110503de01384e901ed041e07e8019004e02b42e4823508da220a07ec0f1003203f405fc0ad01e20244083802709d2048c27f8019046a02fc1b18c110c6a160c225849d094e12cc2fc8cc30f0a0b943ac8b24817f17dc05f41078246006420a82348123024400c80270c86220a048c09101e2)) (q (ReplayFast.packedGroup 6 0x15ac056c0ad069207b405a40ad889616b4626806f05be05ca031c063016e281c5b84063816e12ec50b8063015a19144438019111e2534565879080c7121403184bb08d60ed41a6853d135e2ae2031c06309760064438848508d633e407a803510be2f342c283bb11660f540344251928214f2056c019015a02f4001860f091232ec28a8510838309440e0426b94722232133cad51095096e24085210bdd033e34d80ce84af22141a3887684ab1f4c15341418c6205043174111856e0a7200bc277064230f4175808b0222005a125c1ff0d8a1bac57842458c660d9c00441158846012c08a41638c1e058c30641cd86660732120c86709b60064438423584f209ec034420d89da0832112c2b31569086631c81e1962e0784318421188a20592106c4ef0011081e13f8068834711fc0eb41858916193a080c58f1c0e16c205dc7d317a22212044c61913a234b2038c2bf128d00d62b8821110e2083444d8485027e191c01a8781017600fc0448071040e040423540bb913612142b880350f020844438813f0c8e0834456884b0176229201ac21110e2226c2b88485027e191c447820d115a0b04368884b0172068c4528b7b12e20efc1dd8097170e06141a08034842315c415b82110bea12140eb4211856e191444d87810a32121445985bf0026181c4c187ce841b1914245813e82770bac172813b06e5081e18b8c9c83c311445fd8164839b2c4c306411585ce36cc08a8056838711ac23783bf170e330c17341b9860a28e20bac0ab098e11ba0b0c78d0a260fb20a1c227033904862df829a823f0d84172411b8b8209e413d8df080d7191c4ad406980d201aa036c2af1436335c0dc406b80da01ac004410f884211ca07ec87b1112288c42240fb8c860ffa07bc0a901cb120c5dd409f98a2388a04ec88f00322212046c02d005e0aa201cc4c50c1d00ce30b82410c350086159864b0be9004e5f78547001a004c2e286390bb21464306860f0082108c5838c1508d2170c00a8463196a0fb200ac3890c621144319401397de151c00680150156004c0388161184a00ca009c547002a02ac046805501462fbc2318013004200e414d8dc7044e01043068c9d03861f8201cc547002a028c055808d00aa118c0098021191e00e464e83af0bbe170a009cbef002632040cc83d100820a6c1f683f308d2179430740338a8e0054055808d01462fbc006803300423204020819905360acc04f84bb08d22a042a3837509822c8404e409f8a8e183c5fb85e515020dd42608a7f013b151c30f85871529023658380570c22021e210846a8067003469d80730a8e2fbc1dd83c908d62c1c01c829b1b8e336c020839b006500e62a3800d05660adc64780338fc211542c28375152a071a00acbef001a0a74150897108de11c46478b07099e0eec60a81990bca0084080807101f632ca006c08d0c72018c00a8321001a00e41a080331149018e00a808d0c7202cc05688fb14e22dac6ff4039802a003c13b8321122a022c4128c628067224413b80a3053a0adc52f8854802b018c13b83210072021c00a8033053a2c4c0574033802a02f401c808704ee0c8415b80331626376a019c09d1626005a00ac09f0072021c2428581011a018c210841d16f6005402080330bca0fd205bc48516f50296235846f0842159a04fc039010e023431c86470c8a018c13b832100aa014410e855501fa326c1758017008217942f385dd01e62dec1b985c300e60b7c0804039811a18e4323864500c609dc19080ad18d6027c58384cf0aaa133410c820300820a6c10880210bce177401c85c300e20ebc269409f821e05d410c809f015e318a046c3210c1e02940468019015b12ec05940a586421834307842304ee003c04f805717aa022c60a409f80a2047c631408d86421834307842304ee31ac10e8b0700ae043c08f817518c5018e13b83210572321414d829d017a029404f80170432015c031860d0846183a031c27706420ae414e809f0536321405e80a5002e05d410c86470c720b8c01cc27701f209341b98a8e804301b403580690041005e13b8321002d0036323800d110900ce13b832105360a743cd809d0156005e6628c9a802b09dc19082b71902371c14e80a301562f5407c806f02760c4a006c3210c8e220c25d8087001a0adc07b80fc801b191c32288870c72223c44184db090a191c31c888f12e2028c0f08224801718e4159810706561764334800d0916002a006c6390b8a013a005c00b073e2c5c08d89ee80170d9c1b28c6d074a088c137400980c600845c185d30ed624e44ed80211706174c3b68989002a073453c80211706174c3b58939157200244bc800b001a0d04382808d062a280c1648021170600e440685d30eda257c4c48033002e0b9410385fb0bf208340868c83061d0236006800b00121bd41a9800d0012002c0108b830ba61dac49c861b09ae0234376403980721c1400a81cd00422e0c004800d001602dc59e8978807303944aa876a802b018c072876b12720054382834d007202b2072c0210ba62e0a00ac0e5002a1c841228ce100422d345c140e5848a161c67040ad924e1ce200ac01500c709146704015801a002c00480ad0eb6005437640398016003400486130072178403140ad8c26002c0068009007217842fb8df300c715bc0904015801a002c00480ad0029) (ReplayFast.packedGroup 6 0x191c0d4c48514c504160d4810510e621d425380c7090a1e04237846b0566025c1da8861144a09420d4c10510e621d40638195857a1e02082c61310f221d406385c706ee15ac24285eb0c9e081c063887506ee184c031844d109e21840e882630402065422c8593156604120cac0c710ea018c42782630bee1ebc40987e3032a0dfc1bd85030602238446281a914dd065637d8a69181206a40ca420194121bec5348a0a83bb123c4ec40f989c625ca063c21710e6031c10085c503ba09bc31c80f90a322182137c1dd0402171425080c6842f031c10085c503ba190425041db8c7e171412d40c7818e076c43d40c790f6213c10085c503ba1904026883b090a26444308a2514f206b4063420783ca20ea100c87b18f607de43f81ed806a21da0f1c645098a1204235860f0402182a0eec07710ed076e32a887280e3124403841b9891217c207cc87b10fe31ec18288cd17be17141f287830f0a1e244278af314ca295433781b910f2204418287af10261f8c41d87630696040407c88c48373171431f84a110e90656341872d095d061649c857e82fb085429f4173813222020a6cc2b047a238a07cc53f03161962051c6390cf101a605180688143028403440f581ea01a2045c08b00d1004600880f8801f003c07c41358dc222e201bc8671146221401b89f0816f02dc5a44133803209346cd412784fa081a08dc0a90cd20ac46698a3f160d02de5d1864e815f3144235846f19f20efc2b3408f815204ca00fc571003e023c16082b7015e00d40498019011e0adc51982c104ce0af400f8ad70c9e079c05c8485024e09ac09f408f803e024c0478035016e025400c8ad7090a17d43278135094e046c2fc413588d611bc1df8cf90776159c0458b8700d209b401f819503ed049e1828bd1024d02de00f80b7090a17d205bc0b7003200d400f808f0c9e146464085bf0bb632fc03680a30972259c034408f816e007c24081f51c1212c42fa85f10b7e281c67c808b011e371c6408b41077a01a2047c01f1c1212c467c808f03ea12045c38135093a148c48d4137952e06e410b41358ede10fc01f894e816f007c05b8e0903ea281c09a83bf170904d600f80b7090200d42be8e09016207d42588cf9043604745c381db067e0b0411087d4816f0bbc00c8093006a2b5c09a80b6811302242f841278bf61e143ac878315e6006445988ed0b0a14f40d58126826b17ec08dc7830f0a1df45798a6514aa1d6449c894d116623b429e810102f102de0498095806a006445c8d25116226e45cb87910f1e1e4c53286f314aa040404a4093803e121404940b390c60d3443840af83ea02b670484b10859024e2b685c70bd600d400c8b63057a193c049801f01ae018c0fa8e0909622e1c6e284a28127007c5b182bd006a15b42e385eb0032024c1e6856303ba0fcc22f864e8127035c031809303ea38242588b871719024e01a80190ada171c2f58b6301130af4327406389120b045b1401f80ee007c1608ac0803f007c00c80b3006a018c44c8883113621d42c383470111018e049864b003e0064059803500c62262049c72300ed018e3bd8092803f01dc2b685c70032035c15b801f02e6018c33f825307b60f2c522806880c7007c031811b0949018e03b856d0b8e0064056806300a602bc05b411b803e01dc2b685c70032087c05b8063003201dc00f821f016e04d40b9803510322ada05bc5c7023602dc034413580ee044624580d680c700641fe80ac803f01dc06b848b03ae0064059887500ee09ec03181870a8e0444579872716da1e3c3798353185e059c2a181fd1126007c387883f09b205e2088c79116d9024e0eb80931a4a17ec3be893909b6155c467887880c7018c03b85c70ada28f401a82b7003202cc695829f05de047419d864b1136024c26d8892812726e43c7895f1521018e15b807701ae171c2b68a3d003202cc01a80550336018c13d8d2b19ae0612031c19b00a2015400c8b03015e02b40a68dd90a4a193a01ac063006a23a40498135066204440cd82b71a560a8c13d82708223018c00c80b3022205f209ac01900c602cc43a8111006a12d4049801900c62d3a088c093006a12fc25a88e900c601dc00c80b30f72191c4a482230e4602d415988ea816b0e941ce813518d9024e01a84b5012500d603180770b8e00640598035016a191424785ef13b20afc01d40b5806a024e03180770b8e00640598ba3089a2044484403580c601dc2e38019016602d400881e30126046c0e88137006a07b4074808b04de0bbc08841ed8032018c05981e3026e00d425183f703d909be55c878f0d162c5443a41ed83a2059a09bc1e30032018c059817c81af171c6484093826e19140f180d7093a135c03180190166075c4dc87970cde024c43a40d783c604dc322801900c602cc1fb81d11126059c06b888e826f182c3078229161e078c03180770b8e0064059803b0ce2160401489cf0842107409b41e380c601dc00c87b90c8e183c58789491216108420e89cf0e4604de6b48c5d09f5044e3228c5c816b02d409b8b130c22044c25141738a6e14e40344137816a018c03b85c7003202cc6ec8173026e01a20b9c0b50032018c0598dd91a8902de15b88be816b006403180770b8e02dc05683fd00d202d430880b30f722c1408d8d1e816f018c0f140b580c601dc2e38019082e)))) (q (q (q (ReplayFast.packedGroup 6 0x22e4456889b10661f3408b85f9114a129c25584a9003e217c242846b076a14f439f89890ea61d7c2ba825f0b62012422c8c66824300d445241178b0e0354007889b0b0e035400785830242045c0ad8161111e067c43885c70902251442f81730df604a40418277001e229470481f512320eac68f806882e7003c2e384810be20ae44258a69141a06942b085390a6e01a40b9419f801e0c144b7809703ae05ce0fa88a482c3161c06a81170b8e04840ca81d681ab045c2c3815b0bee05840b98587022e035415e81b082c3045c0ad80d5036a0adc160801902c2161c0cf80190b8e160c42081bd094e22442428867060a2f8c4b741b5822e161c0d8c78103ad05860d8855681ab056c0b085f7022e171c2c381210b06070c00c888f03ae1e040af82b30afa28ec6c881b5155603520e1c161022e161c0cfc8a5110a19040d4889082c3161c0b081198232217a0b0c19f003205840ad8117089a2f7c4334161833e00640ad85870392070c2c5858902c107260d8819e82c3098c25584a9040a1eec3f788410fa605842fd830713ee1a0c1a58ae7141105863c1878914d219bc0b08307141d070e0ad81170b8e06c400c8583108206f605c81510bf21e0c3c38adf0cce0e620d8c0191139067e0ad83770bee045c2c381738c9e06a40eb415b8b0e056c00c80351171056e08b85c70b0e048445281d7090a056c451416181722ef44fb415f857e06e206cc5c10a7214dc03480d882b718e42f5413385661e02091c107123103160628ce4820f14dc29c806881ab06a43c0838d090a171c1ea819f015e165c0de85610b82070a05ac4810c8a17bc26281c90072035412d400b8b8a18e4007803500160adc1098669020e1564025cb070096088c05a40e78902301a047c2b90912039c04741218ad6045e2c38585020b22cc00c889e81e322b42ab88ce81df03bc126849f0946112400440ef81e623f204ec4db0139037607780dd0f2103be00c812d111d037600c888f00ee2224534872701ba382444384db01e2377c628883d017227e40778519056e15c40cd8555024221cc1108a4114f503be42881ad0f4103765798019111e01dc1da80dd094e11a425884bb110e223426d83bb046a04b43c7895f0bfa0bbc15081870a810376444807704d229a400c888f107a12141dd846f00d203745b9887281bb09dc00c83bf170a0374077813305cd037613b8b8500ae2fbc6408203107a21440ea80b90555028e05e80828047240c47940118cda2f7c42c400f8032045c433801102e6003c0f481f70145004631f85c5091617bc007802301ba083412785a50c5a13b42778019020a048c0f48c8f04ee0b941768b85063e337400884610a6a0f440b041238046037410685a5022e05cc007858310c618744354105822e003c01180dd041a093c316848b0246041431f848b1a4e07a413b82e5063a0c7c2618207178d045e245802301ba08342d285830032056c0c7889116be1d2c08b415b82e6046600c885480a70bbc17d82e50105003e60f800f0bee028a007c02301ba08342d2848b0c7e171460f82f9180e093c124862d09de0064309857d0362003c0938d990232014c0ad8e1e82331c946d083b908e2075a007c2e505da0c64008800f0dfd045e500889e81bb008c245863f0b8a03742f78a630c660e2c22f881481bb008c08c848b0c7e298c5fe80dd0c26048c0eb40dd891605cc31f8a630b8a17bc08c80230b06076c16482d906d6117c08b844f0a56057c06e84a703ba0fb41da8da283b718fc2458a6300462ff408cc63f162d028e00c889103b6228a011c0230c7e171424585ef056e349c0f48c0703da020c2b581f70402028c44688b110ba0d0c08c42018916008c693856b0032227c2e2863f0916349c2f782b70ad607a41a08200840f144c1ee846a8403006442a8119823230a20fbc019010607dc1a1888483ef22144df82f70f061e24534866f06f6098c47a8836804718fc2e281ed0c2607dc0518023028200241b2803b098a075a0fbc63f0b8a07b40d8c1730106006443381b110a907b6318862f06d208320d8c7b51145063622f838a8247131431f803903b6171424585ef0392035665d847501aa048a0b9c48b0ae2349a082c1051466052e00c8866820b15ac69381051c12219a082c8710b8e15ac0ca8863076a2f3c426801f10cd031e0588e08817f2dcc53589dc813304ac04140919362167c21b408390ea020c439818d1076052c43080c703da15b40b9887f01321204693809111010266041814b02e621fc5b28861031a20ec439810510f202fc3c4866f0ec602640e84173818e07b42b6808310e6063441d85c7036205ca0f6c18d0296020c06382c30f01020e063820101050656240895c8107031c0ca814b144a21fc08280830bf106360638063109e052c4308105174621cc0f682d510fd052e063844d0296085c0fb82b310e60adc42781db040e22020a5c21703ee0acc15b887f109e21cc13184ff107604142fc87830f0a1e245798a550cde277c551814b085e0634082840b1185085e0fb82b310e620ec0b9c87903ca05ca0fbc781018d0416082887503ee1914325887f10e6085c4308ca5012e07d443b4217818e21d4082848101ae213c0fb863f1102192c439820783a2297a0fbc0c718ba041643c80991102081c08284a903ed081e25581f68403) (ReplayFast.packedGroup 6 0x14c1c8822b030e0a2202ec5c50042171c01a807709b6121405780550b7e04fc13381e504d60acc66b8a87197e0a6c253819908d60eec03440138026121419887cf160e260a009c4850025016e2e285bf0b7a04ec6a88c98807b12c403b403180320cac31e8144805f00bc00c88910152121c02d8cd7077e11c2017c02f0062121c04f832700b500c601885d30ed624e447385cd004d00be0188a8111220ac42e68487015200bc4f18a77036100c6246803d112200bc018403d82ba0174246805f1b8600f466b89fd00de002422f852d0ba61db44af8aa1113101be66b806f04ee06d2037c5d30ed621d45ad889a80bf01740ae848d007a370c0eb82b119ae017c2e9876b16b621d202ec4d714ee017202fc35f1932090c1cd405d9b86226a02dc02f182500f623084b30a5900c60548c13064e2fca016c235090e00b2017c235005b02a455e402b80561fec017802d0ba900ae01588d7011900ae01e87f70ad6171c01587e7006206543f54031838e00ac3f387eb0fe6200c26d803d0fee15ac2e3802f0062057c0a987d6805700bc016802b0fe60aa43728681005a00c423e84db00b500ae35b803d0fee15ac2e3802f0056122c0dd87ff01fe1f7c4ac8a570fb5016e0e38802807b1fbc02d803d0ff5016e00c88030a8e016c001866d0ffd000e03b84810c8a000a02dc019100600bc018805b0e5224042a8405b8032200c3f984db005a00c423e40598152077c03a803f056a055c11a80c101c500f6018803c808f0904434404580de04ea021c0450086011c02c805b00ba017c3cf8079105e19b41024079835620ac01a881e80bf0814309805f1046080406489bb0e65017e0d5882b00be202c03c8111101d01e6102861300be202c0d5882b0ada171c03c807b00fa205c40d8063032a201c10080b9019e1cda03ec20500fa20bc0d5882b00be202c03d834d19ca0a5c37c80b9174a201c409806301a101f602f880b035620ac03e856d0b8e313c40b81d51046081403d807f0192143c39e866f033501f6102805f101606ac415807d00f60b0415e8807102e0d341bf81bf0df5066e03e807b069a0dfa08ac31b0b7e141c08a860c832716fc324831b0326045430740c989b6081203ac0a900ea066c5f9405f83ee085c3b086bb00b2016c022805d0086011c064879f00fa01e402f40c9842603240d582068193074c0648277102601f403f81f7022e16dc3ae81ed1272205c4678641106507de0d5882a83a7074c4158807131e261403c807b07d1074e03e807f022e074c40b85b503db032413b8813100e35543b041d38ad607da064c1d3105603240c381ec83a703240c3807d00fe074c35d8761022e16d20d5c07d00fe06aa064c0c90427203c3e3899f14f1034605e881e8193034441580c9053e0a8415982ef102e0e0c37e8a55042d0326068882b012e084c40382170ec21a6c03c807b0172032210bc1170b71084e0688207889a20aa068c207012e01e403d85cf0eea261406888070152206a103cc3f105e2bdc150881705de0e0c4bf86fa8403208c41984db166507de2e3895a83db173c35e81d283d32d9c13241e391722e4c0c041dd855e1a320edc0570986260a0eac6450bd9073639f877d0a7e17ec0c382ef1a5500a62e38028839318c431783650419071e00c87ee83870eec39284708053193c01441bd804222da0dbca531acd06d607988f8804f06c445b8027114906c645c88ad16761db44af8989116e20cc3e68a2f0a7a27d42fd84ab042a1b4a0d5c5cf126616ea000c001117222dc1c789f5111e174c3b6895f117222b425484ab10661f3462d86a48003229400086511781067e22c80258b1207aa000c00110e222dc44d8881111e0bc46398b89076a025c60588a4800322b432888b7000221c413b8321039a1834307842300ae089c012821d192a005c64d82eb06aa0d042e8821f0eee067c15a866f0ff9067e177819f1135000616487cd100600020cfc4bb0c1d000663985d10ee629543b686f3145e062c0c8866100021b1438483b7155e101c11d413590aa219c5bc8876814700842c385e3089a01ac01080a3033e04d4441419f839e186209ac79314aa293442940a38042028c05e8083038e1e3c4af8d928147223442481350c321e4453488a31446028a0bac66d004101ae035817b02e701dc4484161913e19b4451406b80d615ac03b85e30656191c0a2c1cd02c501ae010858700d6178c0a28891017a020c0b08d2502e62a220b0c0210b0e05843c7889902e70acc49441618c2e0082035c2b300d6191c634414593da08d209fc2b900ee027c05489c317d90486451888518962152001c00300ed02161a689571199008609f812110e20214010412180421e143ac8a550f062bcc08b81450242217c2ba81610a7a300445681ab0b610586526888e828b00843c18a650b8e22cc515813f90be048600f88a48043226c090848102c215f409f8175028a05cc01041758242082c44d8121090204fc0ba8161117236b42fc85fb0aaa129c17780571c0211bc64083bd00d105160b088b9111e17ec18385f9021a048427f88330f9a045c0db876115e6051209fc1610afa226c090848110e222e4466888f0c9604fc0b9c0c71149058644d812102c200ee262864503c638041ad803a82c3048444d80cb898a19147008039019610843e741218242)) (q (ReplayFast.packedGroup 6 0x37ba06bc0111022217424480871172004406b88b1035a268c3a588a309be2d8443740d78ad600440af80a5810e1932040c00b003200843368d210c262a0404084d70126029406b8083017a03640238a790e7e23dc3a987851a5233642fc40d98566036469840d78cda34843098a81012617dc09580a302660202053c6c10119020600580810bee00643274081810e0202052c0a510ad020601081170102020c523805c81030204008800b125602f2040c081014b021c26d8020810f0064005408180ba17dc2b58ad70ad6004426b862f0b0615c442b81f30f45019e1b3806680e30ac425b4037814e00da031c4c5023a08a40438056806f0aec0ac400b80e2228c01b885500162214035800f113a056c5e68867001a020c13185b30ece19bc3b08a6514560d0c44f8ae5089a2102005c03710aa01ac03888a30016219c0c78063010600440ad8a790e7e1d1c3a988d70db615dc040815310820a1416588f4810301ac03888a30c72003c04082ef0c1a2c4c0b14081806e01ac03888a30016219c57c885480e301ac007889d006e215408b807110ce0204442826319be293458c80830ec21d7c177827715e61a6c494853f0572061c4208bf505410206448806b00e2219c2ec85cd15e901c608b806b0bee00dc42a8011050629e4090873f11ee19043a987850aee1ef42fd88910bf207e41b182ef090a2cd4253871d05d101ae040889d0022029403580e700e102960528021006e04d2035c0a5004200dc09a80a5004200dc42a806b110a095c52f40d584c63122052c0a50102227400880d510ce035c44280fd81ce032a06bc0a51146020401b88550f76045c1318a4d16321d843af830715e6257c2fc8c8301f9035605288a3004200dc42a87bb0b0e29e432d873f11ee26243a987850ebe34a42fc85fb0b62102418684290ab6014a052c081113a004405a88908103224427f80210102228c336889f014a031632781a8814b02944338021006e26f442a40a580420204451866d113e04cc4484081912200442e680710c8e018c041808115ea2642040c4ff006e04aa038c0370042215444281cf14bd018e2e68070806f224403180110942004401b851910cd00de04080a5006e1eec0f280210c72228c25484ab104206440c580bb812a014a040c0c3113a003c24080210102191432588a30cda227c06b80bb10cd020600884a0806f004444884a1112200dc45186450c72191c44e8021110a0794031c8410582058201bc15d10ce22440088081113e018c2b688410bf21e243378037113a003c0ca8021110a073c65280c517a100de4488037014b221415e8160806f22440ae88670102227c2fc87890cde1e1c33387850eb21e0c36a8063108217dc3dd8377060a05443b1838104ba098408b8037157e15d44a9834b031607fc1ae80a50d8a14342198060810305744338891002217343dd866d0042003c320889d110a0c144f887830f0a1e245798a6514aa19bc29f80d503162bd404088410ec6027c1a581010119058600885cd15ea26b20aec8910022146209cc011102101c645082f3004204e41a08ab90f2229a4450801100e209520abc2771355054e3238b34829f00440f04023804628aa0a2c011090a013c016817e8283004400782190c72051440a8140829b01a4237405f80be218a0a4c2471995051600881650012361c58b413f89ae290c45041378d860232098c58d02621e4c3a741318b1a295448085b30462268a07ac0f5036d04560cb81dc81fb043406040d58b22052201dcdb70027006445040118026004445185c7113e17140ba40138022224408a85c5002200ec54080210b8e04b43c88a6901aa0034098801301f904c62df8130802700ec2df8012826312140bf82b90305035608a85c5002200ec54080210b8e04b43cb866f0f2a199c3c88a690daa219c44e87bb113e22140e78c09054e03542c681af08f630e40988459012a014c6308409087904c6181814e822b1714008803b150200842e38115022e18843c8878f15e629943798117113e14f42ba8e0b02f1045632385c500420d041a98115010500ee008803b1121032e10580a28077171401d85c7004200440b0403b819600ea07fc66d10b1010e0218bc88057010c015814c81b700ac06d40ef808604c2071c0430d59037602188fe81ab010c4f240d180860c3a00ec0430039033e021802b0ded006e015804300350326015879c818f010c3e840c1808612b2052c02b1755027e0158658813b00ac32e40958056236a046c02b00862312045c02b00861a1a03fc04300561a0a03ec02b0086199203dc02b008619f2030c02b0086018203cc0430cc501de02181d88093010c0244075808619ea02dc04311c1014e02189f6807b010c01581a08023171c03b85bf0b7a014c01e81f51c12120467c8a07002202941148227043a0b94704801f038237e41dd80f48023171c03b80531c1200f467c848103ea031c10d85c700a600f400185c50042007c135864d0022016c519406f80ba037202fc1e51071016e2e38077090a02bc02a846b08de33e41dd8a0701162e14101819900b5017604e888680a7171c04a85c50042171c01a807715ae136c4dc878f12be1e4436a857d003e035424280af00aa16fc02e8a331a0a04dc54385fb1986129c235846f01de02c41dd8097170e022c15f82030bea) (ReplayFast.packedGroup 6 0x2d406c80211a1e28cc1a6893904ee297c0e68858801b016403d800d00c6012c0448081090a15ac0028019015e008405b83d500aa01440358041153e070c25380f4812700442448d4f02bd01ee002804b002202d400784b11c120f546b380f50afa139c29b83a70162094a006c04b04ee0034240800502462e62006c04b0266003402580c500cf006400240638126001202cc0350009012e05e8890804b204442c40179696031a005c08310f90016448800b1142001445186a7002e221400288a300162284012889d0b9e32dc3b689890f760c244fa84a9003b038403a4005801622840028867002e22142e8876d0eea199c3b588d71312009444e87bb145e14f40c3801d10ee0d0c51080ed012a1c0c23c871b076d007600588a1002e22142e88775130a009402c889c800b002c45080d30016228400b8885004a22742e8876b11ae1dcc52a87bb000a0274505819f0115005e012889d0016228400b88670096228c2e9876d1312257c3658a2f003a14f2025c0630096227c00588a1004a13d431e85c90ba61dcc3b58a5511ae01ec1a086310b06084405d8a2f0b662154025837704b203ac033810280f701ec05dc00b1142005c59e886680f7012c44f802500c613d400b8867001622842e9876b11ae0a9c3e982a50eda1a2c4c685c90c7a1eec42a82bb00f618c4108815502d20bbc18d8c4310ee07c406d407b8096227c01284f5001622842e9876b11ae0a940d2836719d20592031c04b113e018c452807b001629dc450407b804a012c44f84d71502018e31e8a050b922674122404b802e219c00588a106ee16140804031862a09dc150829d055e067200bc00b114200941418377113a1eec2e7876d0ed626244af88d7002e228c2fc85fb0a7e0374067889109560bbc0c3807101a21f4c154816b00c5005e195800b114200942e7876b11ae24e444e87bb145e25340cf8187114a19a431e80310c1a2c1c08d804b043a1f4c157801710aa21dc0c4807b054d018e58480630175037610a86a6819f12a44fa407b813e033a031c2fd0d4d016661e8097015235bc4204025804a227c2c280dc804b002c45080e3110a224402c834100f61744451876b0eee24e43378063004a21540a086a1114a0bbc65440638016228407188850ba21dac49c807b11462e9c1a0823f15722292012c00b114217443b5893906822ae4071888500f62e9c451847f114a32a431d8063004a0d6c23a405981c62214090800b114201642e8876b1272050445285c918b1050607181cf15710496677814c80b3038c4428059024301ec451405980b2229444880fb9952332423f8063177501660058b7d1141009600588a101c6221443b802510ce17443b588d71446210424680591121037600588a101c622143dd81410ed625ac49b88d701b9038e00588a101f6227c092858301c6219c1bb81018b9e1db44c48bf10ee6240452a86f314f231cc2ba85b30202315c4e68a5881f7048407d88a482430504092858301c6219c1bb876d0ee61dac4c48a55127229e44dc8ab917e216cc21d812f046604840f44125824a002c45080e310ce0564451864902b60b240c981c9114a161c5178c730ba2262c0c581910eda1dac379878b0aea15dc11c824a82b70564451800b1142056c63983b51122068c262846a82b721dc1a9815a82b3038c433815902821db44af86cb0bf60c340ae4159824a038c452864302b205043b6895f0de617ec3de82ef0d0a0b9444f81f9143d057600588a109fe1eec0a085870eda257c2fc804303d5049609288a50682056e0058ad3114104961b1836706ca21dc004812508be056c262889082b70d941068643184614c2092c0e310ce228c5d2876d0281040e3e982a881f7172432180fb08da07242d1800881c7038c27f800b114217443b6895f13121eec2fd853f0bf20434060c21519060302071c8a30656038c4528ca91121038e00588a10193161c2e881eb0eda1dac4c486f3127214f46948577157226e4377840b07f208e436180c880f7002c45085d10ee6295407185b3020616c44fa840d00f5040e00588a10ba21dac46b876d12be262407683790bf5038e2c480e280f71eec00588a1062221dc2e8876d12be233443382770bf60c1c17789f5021a262429f837700f5038e00588a10ba21db4379895f13121eec188869d06120c1c07140ed8cae0a92071c5f90a7e14f42c5840f00a61aa43888a590af605b40ff407b81c6061c0e282c7112100961a182f1001622840a087770cde0df43b6898d050e040c1bd8c390d161eec1678a61024a08bc07686a300f201ec22b80248283002c58f406589ae2a046288064802b00540a04085810a000a0acc5bf0391048603086ce810f28e4043888e81b302140078a390041021600780210b0e021206bc0830b520082052c64b0916004458e406b822e2a1a001c089001e044c001806a8113226404480d702f6029400f88a281af036442e80e701ae021c0f340d9810e022406280871a4a22e42c380d7109202e40e288ab010e22e404487c902421e443c98af314d21c9c52a8b7308fa2abc43f87a1034e025406c87031b3e04d61db8540824322ac043894d11710226043808900d5039e15e8011090a26b2044c087002212140738121094215c4044412181ce021c69289e681cf021c45c80111c12007c2be80b1032a))) (q (q (ReplayFast.packedGroup 6 0x26143b6898d000a22b444787cd004621c42fb808500ca01e44258151017230345088062808b0114002802d004a021403c81e50029011600280650ba61dac49c8073008901e60498cbb016d01ce33585d30ed6271c49c876d131a00cc30b89750b362c2c046808b0d221c3404f83c718be062c4fc809b02120a12022c00500ca011401180b313410116002804480cb021401180b7064632ec1df806480c7142c5c58078808b1d14443400581f600140de804f004a161c55c8a150f2229a41538ab90f1e1bcc0148a5f0aee08dc0b7847b08f22b1c06d4005800a120c2628063000a120c2628099000a120c26280e5012611ac65d80b507761844113821d024e02842e9804502761dac039893916b21dbc056812c815328ec49e886280c72edc031400588fe008c262846b17762e1c002405180a215da011c0bf0f9e13340548067017e0c840e882ef004602f42e9876b1272235c0f789a1111e25ec4254099813211ba05fc067017d00160028b6b011102fe05e8085016d0266051809908d502f601180bb898a11fc2e540598de62c9464d4023801e00941a68ab90f2229a401180f714920052011c025069a059c1fb861300460164042860e80b30d34177832100b2002a05bc0230c1d02a605483bf0b4102d62c08057160e11bc08e86108163133404940af877605c203cc4af00f21cba034c235199e01a2056c4d7011d029e0fc815680a308e402840a587ee023a040c60d0c1602044a440a3811e04f4002409996d61dbc4a1808880b30214002805901d232bc30d4093890e260a002c4a30009023e24e80048113127c002408781e60012042c4bb0009020e1fe8004810312fc002407b89d6001203ac4e7000901be25a800480d712c4002406398e606f202fc47f03b5011608f8044806f121c01b403b8b0e00446fa89748007000c01d4059800604fa009c00300250006001800080ab000c0d840278006009a027c0030a2d01360018d188097000c6b540418006340a01ac00310b500b600188a88053000c3e240258006222a011c0030ca1008600188b4803f000c44b4019800621b200ac003108d004600188ae801b174c0de40038022051c0088003001a05cc00a80890032082c0658d84803300443db8021001a020c001889313ba1e443c78af314d2257c5848b7f175e01d40298ba30aba2a3453d8095076e05ac2a14015800600340418113194e08940954011802a000c006801102f606a43c08641057a0acc04c401180ce000c2428011001a0acc15e808314da0082008c00300222bac2f789470c962b5a00ac015000600440af81530112013427f800d174615c469c84df0009005600a805909fe0064033800d0106008405f82668033000c006808303521e0432082b30255005607380038b9a000c007c0670379000e0078003001a020c4ee878f174a01ba001c0150b9a000c0a581bc80070054001800f0022204402f400380ce003404180030256005600f8015028a006200ac01502e5007e00280150006004408580350a32022403380030102008400681d10fea009200cc0a909120ae400881b90006023c006802d07c62fb414f8ab108e9005600a8891003200d400a80030052028a00ac0050006006401a80c4801f019c0018021001a020c4438347001e030c55c879114d207ba007c0030022210c408801f002a18e40018843001e2d24453401f8006007c0068098803f000c0068083002a215c42188870022013c31c8021068e297a00ac003110e022400f80150df2215c00681290105007e0018139108500560018887001a2aa4041400f8a8e0052001c01f004601044328111000617dc00785e28083007c04288828047007c429801f0006003c006808311060bdc0118020804b00340418c2911762cfa00fc01f000617dc0078021004a1e04135800d01060bdc1a380d501fd0096012800d0106000c00780210572010417b8b9510790106007800d004a074415c80830006008402080d5106e2dcc5d689be808320f42af8b72804b000c0078021001a020c5b280d7109a218c011c34701a9005600680110c720052006c06300b20224040802300d6003402a802113721e4453287a300c60164044802300aa008404089b90f1e257c0208675004a129c254800500b20224006806300460154010808113721e3c4af80410d96012c3c88a690daa01ac2be80ff0126099c49680b900ea0aa40d3809c804b018c02c80890046015401080811509008e0358063004a00340088889010e221c4288089070a008c48083410f2608644a6802080d7012c035806f80b20222035c025001a039c043406380c60104141804b090200140568b9880c70104001800d01b200443df804a80830104001802500c617dc0078021001a09aa031c041001e008400680a500c621ac432848116ee21340d68ac509ae00145cc8b8712a1018e00185f7001e004407e4041804a0034020886300de0012020c05900aa018c00f804b0566004403585f1001a02240408055022e00844dc879100d61e4c52a87271bda01042be82670b6200140588b2113f101ae02a800d090a178a031c00d14650156006864106c6053a012c04b004a007e00f800480a3029c0ff4025822e009428e8059011219b408c4025801a04140068051114e00441a681e514be00944224051801a0ddc008800f0006) (ReplayFast.packedGroup 5 0x1db44c489a912be2b5c3658675000e17440c2876a802f019c000800f002e28cc27f802a805f05f42fd40178002003c45888b90ba21dcc3b58901127208f400088b1117217443b589390ee624043e48b9303c6262c30c812f002d003e033800f0192000445c85d10eda1f3402a84ff01dd00ae2e8876d131226a407740278a7a30bc69489b9157208e42198af1025e04da008c18b0129003e000854710de1eac4388011038a003c1bb80a8801f27d42e8876d12be17ec0868989001e12a40be85d10ed6235c49c876d1312016c06886b306a62d5c1ac80ed0365004600088710f5621bc42685cf0eda1dcc3b5895f14aa24e44fa85fb021a004462d8aa30e8a14040214011800221bc4fa85cf0eda257c2fd810d0f56262400784ff095204ac0be80d0801f0434060853e801b007c000889910ca152444185d10eda26245d2806310e9001e048802a8003009c008802f006e0004195800f010a001c4d98611037a003400a8039172a002a01cc58704ee004c02881870f1e1a34379838d00e5004e516853f1c4201e2008c0070026001c00c800f006a063c0de8a4b0059003e0038011001d00de00380128023001c01b8011005207140008377005e00e40018ac5026217cc01d81af041e099404a86c8806f001c0078007004e00bc2b7802d0002161c4a687910f1e2bcc53487270de634a42bb8041057600fc0588487006e2a7c02b83b504da2d1c2a140418006151c0148015017227e4387816f055100be003801e804f001c01c801e800f019c003400d80e2304c0bb8142800f001c02c8026800f01bc0038001005e016416485d10eda2624379877314aa1dac49c87070aae21a45f885770a7e05b4002400780b200342e8876b127201944dc84e1000e1db42ca807d0e32011a006c00d008101e655c8587068201ce0538576808317443b6898900020104031406f91aa01644dc8b6d1afd010602c8001010a0104589806f024e174c3b5893900a101be1dd872508e50196078887880c7219406f862480bb26e469484d70149016603780bb000219240eb85d30ed624e402c8b6d10e90166283800080a326e455c84d70682023c6d986708073000432484c50a0e020401c82290ce22524051810e808f1bcc4c4853d14b234a2022c08700f60222000c00103ae007c2c3893d1105008e0278618801b161c56985cf068201643b6400980f60022002c9b91572161c21d812f00a10006033800d000a0002006c023008a0064012800d00160bc41a38005005a2d4c00a8487010a0262022c5d30ed624e43b6868b001a021400280230ff2135c023805d1afe02241a38e14801b011400687750cce)) (q (ReplayFast.packedGroup 4 0xf404180ae803b17443b689891352257c4fa853d081e27d42fd810d005e0072009c0330061001e2e8876b12721db4379898900ce001a001c013000500f60348002806300c4001403b822a000a01cc107000500de036800280670824001402b9bda000a013c0ab0005006e14d800280330a84001401784ee000a008c315000500361578002801301d40044007804e005a002c00308fe0492001c067000e06f4001800700320094010804d03f6062c466877d12721e1452a865b0eb225dc002400386ee001c0de800309fe00640108029001a196c077875f0f1e161c4dc80f90b6601ac2728b6700fe1b240f48a790e7e1d4c02e400380ce001c0168019004200a400187910f1e2bcc4af86cb175e19d402480530e12004409a4003800e00840de8003003200ac01480330c2e166c01b87830f0a2bcc36a87591616006c045807d00c21a3c38c86c5013a062c62f8543050a2964185830d0af6026c5eb8370806f06f40018617004200b400c8029161600f2015c1bd00322ea4010401b80361d3c03f40018002012a010c0010041005e00088b8801f00042be400780ce000400b800f00aa17443b6876b0de624e400388b113ea129c02e40078002005c02a800f0ba21dcc4808a33000e2f0c4c584770301001e00080550ba21dac49c87731202) (q (ReplayFast.packedGroup 3 0x161c014800b002e0004012804f0046274c0b387910f1e1024579895f0de6316c2fd857705de0c240fc8077009204ec3628709045a07fc0b681348003001c00f8001000e00a40058011002e003c0de802b002a003405c80350006061c009800100d6011400b80110032009c01c801b08fe017c002814916b214bc004818c8027001c00a8587005a253459887910396004a014c01d0042001c0de858716da0d4c3c789d302ce257c37984090bf62dfc2bb82ff00a607f404a400180ce001c000401395e61a6c29f80cd030e004a010c0070051007600380208027025c00c4007803a001a006c0170022003401d80370026) (ReplayFast.packedGroup 0 0xce001c00e8021037a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h41 h43 h44 h50 h52 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u105 := (R u41 Z2064 41)
  have u114 := (R u50 Z2541 50)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u42 := (R u57 (R u43 (R u41 Z2067 41) 43) 57)
  have u45 := (R u57 (R u43 (R u41 Z2076 41) 43) 57)
  have u33 := (R u57 (R u43 (R u41 Z2078 41) 43) 57)
  have u9 := (R u57 (R u43 (R u41 Z2080 41) 43) 57)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),Z3976,(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33)⟩,Z1032,(R (R Z1901 u69 69) u117 117),(R (R (R Z3183 u54 54) u58 58) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4089,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1263 u91 91),Z2261,Z3380⟩,⟨(R u6 Z638 6),Z1492,Z2437,Z3620⟩,⟨(R u65 Z835 65),(R (R Z1613 u28 28) u64 64),(R (R (R Z2802 u114 114) u117 117) u120 120),Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3998 u45 45),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1097 70),(R u70 Z1950 70),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z451,(R Z4137 u45 45),Z451,Z451⟩,(R Z1320 u122 122),(R Z2326 u125 125),Z3445⟩,⟨(R u70 Z679 70),Z1514,Z2470,Z3696⟩,⟨(R Z896 u114 114),Z1637,Z2824,Z3902⟩⟩,⟨⟨⟨Z188,(R Z4023 u45 45),Z188,Z188⟩,(R u7 Z1130 7),(R u71 Z1991 71),Z3297⟩,⟨(R (R Z526 u91 91) u107 107),Z1421,Z2365,Z3517⟩,⟨(R u71 Z732 71),Z1534,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3776⟩,⟨(R Z949 u91 91),(R Z1744 u114 114),(R u121 Z2943 121),Z3927⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4049,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u56 Z1178 56),(R u100 Z2048 100),Z3325⟩,⟨Z575,Z1471,Z2392,Z3575⟩,⟨Z787,Z1563,Z2642,Z3828⟩,⟨Z990,(R u100 Z1840 100),Z3088,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1055 u69 69) u117 117),(R u6 Z1914 6),Z3204⟩,⟨⟨(R u65 Z396 65),Z4096,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2265,Z3386⟩,⟨(R u6 Z650 6),Z1497,(R (R Z2456 u44 44) u64 64),Z3641⟩,⟨(R u50 Z849 50),Z1618,(R u56 (R u53 Z2809 53) 56),Z3879⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,(R u70 Z1103 70),(R u7 Z1962 7),Z3247⟩,⟨⟨Z463,Z4144,Z463,Z463⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2343,Z3483⟩,⟨(R u7 Z697 7),Z1519,Z2481,Z3721⟩,⟨(R u27 Z903 27),(R u65 Z1673 65),(R (R Z2854 u117 117) u120 120),Z3906⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4030,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z3306⟩,⟨(R Z548 u28 28),Z1428,Z2369,Z3545⟩,⟨Z749,(R u27 Z1539 27),Z2613,Z3784⟩,⟨Z954,(R u100 Z1773 100),(R u121 Z3036 121),Z3935⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4055,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1191,Z2161,Z3333⟩,⟨Z580,(R Z1478 u125 125),Z2411,Z3589⟩,⟨Z792,Z1575,Z2646,Z3854⟩,⟨Z996,(R u100 Z1845 100),Z3098,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),(R u70 Z1935 70),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z408 65),(R (R Z4114 u42 42) u45 45),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1303,(R u100 Z2269 100),Z3413⟩,⟨(R u70 Z664 70),Z1505,Z2462,Z3661⟩,⟨(R u50 Z863 50),Z1622,(R u56 Z2813 56),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1116 7),(R u7 Z1971 7),(R Z3259 u125 125)⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,Z1413,Z2356,Z3496⟩,⟨(R u71 Z714 71),Z1525,Z2485,Z3756⟩,⟨(R u27 Z916 27),(R u65 Z1685 65),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64),Z3912⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4035,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),(R u71 Z2004 71),(R Z3315 u120 120)⟩,⟨(R (R Z553 u28 28) u44 44),(R (R Z1451 u25 25) u61 61),Z2377,Z3563⟩,⟨Z758,(R u27 Z1546 27),(R (R Z2620 u49 49) u59 59),Z3792⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1798 u107 107),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3940⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4062,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1213 u120 120),(R (R Z2167 u105 105) u122 122),Z3341⟩,⟨Z619,Z1482,Z2422,Z3602⟩,⟨(R (R Z814 u25 25) u49 49),(R Z1583 u91 91),(R u100 Z2693 100),Z3861⟩,⟨Z1000,(R u100 Z1849 100),(R Z3102 u122 122),(R Z3962 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3990,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z433,(R Z4121 u42 42),Z433,Z433⟩,Z1312,Z2311,Z3433⟩,⟨(R u70 Z673 70),Z1510,Z2466,Z3670⟩,⟨Z876,Z1633,(R u53 Z2819 53),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1124 7),(R u7 Z1977 7),Z3291⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4167,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1417,Z2360,Z3509⟩,⟨(R u71 Z723 71),Z1530,(R u121 Z2529 121),Z3762⟩,⟨Z931,(R u100 Z1720 100),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3918 u42 42)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4042,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,(R u56 Z2019 56),Z3319⟩,⟨Z567,Z1460,(R u43 Z2387 43),Z3569⟩,⟨Z777,(R u27 Z1552 27),Z2632,Z3806⟩,⟨Z983,(R u100 Z1833 100),Z3083,Z3944⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4082,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1251 121),(R u43 (R u41 Z2183 41) 43),Z3373⟩,⟨(R Z628 u69 69),Z1487,(R Z2431 u107 107),Z3615⟩,⟨(R u65 Z828 65),Z1589,(R (R (R u53 Z2724 53) u54 54) u61 61),Z3866⟩,⟨Z1004,(R (R (R Z1874 u5 5) u33 33) u45 45),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3977,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1035,Z1905,(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4091 u42 42),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,Z2262,Z3382⟩,⟨(R u6 Z644 6),Z1493,Z2439,Z3632⟩,⟨(R u65 Z837 65),Z1614,Z2806,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3999,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1099 70),(R u70 Z1951 70),Z3243⟩,⟨⟨Z457,(R Z4138 u45 45),Z457,Z457⟩,(R Z1321 u122 122),(R (R Z2327 u105 105) u125 125),Z3446⟩,⟨Z686,Z1516,Z2471,Z3716⟩,⟨(R Z897 u114 114),Z1638,Z2849,Z3903⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4024,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z3300⟩,⟨Z527,(R Z1422 u91 91),Z2366,Z3519⟩,⟨Z735,(R u27 Z1535 27),(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58),Z3778⟩,⟨(R Z950 u91 91),Z1746,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z3928⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4050,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u56 Z1181 56),(R Z2061 u120 120),Z3327⟩,⟨Z577,Z1475,(R u43 Z2399 43),Z3577⟩,⟨Z789,Z1564,Z2643,Z3829⟩,⟨Z991,(R u100 Z1841 100),Z3095,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1056 u69 69) u117 117),(R u6 Z1918 6),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z399 65),Z4099,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1295 u28 28) u58 58),(R u100 Z2266 100),Z3388⟩,⟨(R u6 Z651 6),Z1499,(R (R Z2458 u44 44) u64 64),Z3642⟩,⟨(R u50 Z854 50),Z1619,(R u56 (R u53 Z2810 53) 56),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4009,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R u7 Z1965 7),Z3256⟩,⟨⟨Z466,Z4145,Z466,Z466⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2345,Z3488⟩,⟨(R u7 Z701 7),Z1520,Z2482,Z3722⟩,⟨Z905,(R u65 Z1676 65),(R (R Z2855 u117 117) u120 120),Z3907⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4031,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z3309⟩,⟨(R (R Z550 u28 28) u44 44),Z1430,Z2371,Z3546⟩,⟨Z751,(R u27 Z1540 27),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3786⟩,⟨Z963,(R u100 Z1775 100),(R (R Z3050 u91 91) u107 107),Z3936⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4057,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1194,(R (R Z2164 u105 105) u122 122),Z3335⟩,⟨Z583,(R Z1479 u125 125),Z2412,Z3591⟩,⟨(R u1 Z795 1),Z1576,(R u100 Z2681 100),Z3858⟩,⟨Z997,(R u100 Z1846 100),(R Z3099 u122 122),(R Z3957 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3987,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),(R u70 Z1938 70),Z3211⟩,⟨⟨(R u65 Z411 65),(R Z4115 u42 42),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1306,(R Z2272 u107 107),Z3415⟩,⟨(R u70 Z667 70),Z1506,Z2463,Z3663⟩,⟨Z866,Z1625,(R u56 Z2814 56),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4013,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1118 7),(R u7 Z1973 7),(R Z3260 u125 125)⟩,⟨⟨Z473,Z4157,Z473,Z473⟩,Z1414,Z2357,Z3500⟩,⟨(R u71 Z717 71),Z1526,Z2486,Z3758⟩,⟨Z921,(R Z1687 u105 105),(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64),Z3913⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4037 u42 42),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),Z2005,(R Z3316 u120 120)⟩,⟨Z564,(R (R Z1453 u25 25) u61 61),Z2379,Z3564⟩,⟨Z763,(R u27 Z1547 27),Z2621,Z3801⟩,⟨(R (R Z977 u28 28) u52 52),(R u100 Z1827 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3941⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4077,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1214 u120 120),(R (R Z2168 u105 105) u122 122),Z3351⟩,⟨Z622,Z1483,Z2424,Z3610⟩,⟨(R u65 Z821 65),(R Z1585 u91 91),(R (R Z2695 u114 114) u120 120),Z3862⟩,⟨Z1001,(R u100 Z1850 100),Z3103,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3993 u42 42),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),(R u70 Z1946 70),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z443 u9 9) u42 42),(R Z4122 u42 42),(R (R Z443 u9 9) u42 42),(R (R Z443 u9 9) u42 42)⟩,(R Z1317 u122 122),Z2317,Z3434⟩,⟨(R u70 Z674 70),Z1511,Z2467,Z3686⟩,⟨Z882,Z1634,(R u53 Z2820 53),Z3897⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,(R u7 Z1126 7),(R u7 Z1978 7),Z3293⟩,⟨(R u43 (R u27 Z493 27) 43),Z1418,Z2361,Z3510⟩,⟨(R u71 Z726 71),Z1531,(R (R Z2537 u114 114) u117 117),Z3763⟩,⟨Z937,(R u100 Z1721 100),(R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64),(R Z3921 u45 45)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4045,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u56 Z1170 56),(R u56 Z2025 56),Z3320⟩,⟨Z569,Z1462,(R u43 Z2388 43),Z3570⟩,⟨Z781,(R u27 Z1553 27),Z2636,Z3823⟩,⟨Z984,(R u100 Z1834 100),Z3084,Z3945⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4084,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1252 121),(R u43 (R u41 Z2185 41) 43),Z3375⟩,⟨(R Z630 u69 69),Z1488,(R Z2433 u107 107),Z3616⟩,⟨(R u65 Z830 65),(R (R Z1609 u28 28) u64 64),(R (R (R u53 (R Z2725 u49 49) 53) u54 54) u61 61),Z3868⟩,⟨(R u53 Z1019 53),Z1880,(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R u6 Z1909 6),Z3198⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4093 u45 45),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u100 Z2263 100),Z3384⟩,⟨(R u6 Z647 6),Z1494,Z2444,Z3635⟩,⟨Z840,Z1616,(R u56 (R u53 Z2807 53) 56),Z3877⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4000,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1100 70),Z1952,Z3244⟩,⟨⟨Z459,(R Z4139 u45 45),Z459,Z459⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R (R Z2328 u105 105) u125 125),Z3469⟩,⟨(R u7 Z688 7),Z1517,Z2473,Z3718⟩,⟨Z898,Z1639,Z2850,Z3904⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4026,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z3302⟩,⟨Z528,(R Z1423 u91 91),Z2367,Z3524⟩,⟨Z739,Z1537,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3780⟩,⟨Z951,(R u43 Z1763 43),(R u121 Z3026 121),Z3933⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4052 u42 42),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1184,Z2154,Z3328⟩,⟨Z578,(R Z1476 u125 125),(R u43 Z2401 43),Z3578⟩,⟨Z790,Z1569,Z2644,Z3830⟩,⟨Z994,(R u100 Z1842 100),Z3096,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R u6 Z1920 6),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z402 65),Z4100,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1298,(R u100 Z2267 100),Z3390⟩,⟨(R u6 Z653 6),Z1500,(R Z2459 u64 64),Z3645⟩,⟨(R u50 Z858 50),Z1620,(R u56 Z2811 56),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,(R u7 Z1967 7),Z3257⟩,⟨⟨Z468,Z4146,Z468,Z468⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R Z2351 u42 42) u45 45),Z3491⟩,⟨(R u7 Z703 7),Z1522,Z2483,Z3742⟩,⟨(R u27 Z907 27),(R u65 Z1679 65),(R (R Z2856 u117 117) u120 120),Z3908⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4032,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),(R u71 Z2002 71),(R Z3311 u120 120)⟩,⟨(R (R Z551 u28 28) u44 44),Z1442,Z2372,Z3547⟩,⟨Z752,(R u27 Z1541 27),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3787⟩,⟨(R (R Z973 u28 28) u52 52),(R u100 Z1778 100),Z3052,Z3937⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4060,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1200,(R Z2165 u105 105),Z3337⟩,⟨(R (R (R Z602 u5 5) u9 9) u45 45),(R Z1480 u125 125),Z2416,Z3596⟩,⟨(R u1 Z798 1),(R Z1581 u91 91),Z2682,Z3859⟩,⟨Z998,(R u100 Z1847 100),(R Z3100 u122 122),(R Z3958 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1074 6),(R u70 Z1940 70),Z3231⟩,⟨⟨(R Z417 u105 105),(R Z4117 u42 42),(R Z417 u105 105),(R Z417 u105 105)⟩,Z1307,Z2304,Z3417⟩,⟨(R u70 Z668 70),Z1508,Z2464,Z3665⟩,⟨Z872,Z1626,(R u56 Z2815 56),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1120 7),(R u7 Z1974 7),(R Z3261 u125 125)⟩,⟨⟨Z474,Z4165,Z474,Z474⟩,Z1415,Z2358,Z3501⟩,⟨(R u71 Z720 71),Z1528,Z2487,Z3759⟩,⟨Z925,Z1693,(R u56 (R (R Z2882 u52 52) u54 54) 56),Z3914⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4039 u45 45),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),Z2011,Z3317⟩,⟨Z565,(R (R Z1454 u25 25) u61 61),Z2381,Z3566⟩,⟨Z771,Z1549,Z2624,Z3803⟩,⟨Z980,(R u100 Z1828 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3942⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4079 u42 42),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1215 u120 120),(R Z2169 u122 122),Z3352⟩,⟨Z625,Z1484,(R Z2429 u107 107),Z3613⟩,⟨(R u65 Z824 65),(R Z1586 u91 91),(R (R (R u53 (R Z2721 u49 49) 53) u54 54) u61 61),Z3863⟩,⟨Z1002,(R u100 Z1851 100),(R Z3104 u122 122),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3994 u42 42),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1093 70),(R u70 Z1947 70),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z446 u9 9) u42 42),(R Z4132 u45 45),(R (R Z446 u9 9) u42 42),(R (R Z446 u9 9) u42 42)⟩,(R Z1318 u122 122),(R (R Z2323 u105 105) u125 125),Z3437⟩,⟨(R u70 Z676 70),Z1512,Z2468,Z3689⟩,⟨(R Z894 u114 114),Z1635,(R u53 Z2821 53),Z3900⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4019,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u7 Z1127 7),Z1979,Z3294⟩,⟨(R (R Z524 u91 91) u107 107),Z1419,Z2362,Z3512⟩,⟨(R u71 Z727 71),Z1532,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3764⟩,⟨(R Z945 u91 91),Z1724,(R u121 Z2936 121),(R Z3922 u45 45)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4046,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u56 Z1172 56),(R Z2033 u36 36),Z3321⟩,⟨Z570,Z1466,(R u43 Z2389 43),Z3572⟩,⟨Z784,Z1558,Z2640,Z3826⟩,⟨Z985,(R u100 Z1837 100),Z3085,Z3946⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4087,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1260 121),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3376⟩,⟨Z633,Z1490,(R Z2434 u107 107),Z3617⟩,⟨(R u65 Z832 65),(R (R Z1610 u28 28) u64 64),(R (R (R Z2800 u114 114) u117 117) u120 120),Z3873⟩,⟨(R u53 Z1022 53),Z1883,(R (R (R Z3181 u58 58) u61 61) u64 64),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1053 u69 69) u117 117),(R u6 Z1912 6),Z3200⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4094,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u100 Z2264 100),Z3385⟩,⟨(R u6 Z648 6),Z1496,Z2450,Z3639⟩,⟨Z845,Z1617,(R u56 (R u53 Z2808 53) 56),Z3878⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4003,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1102 70),Z1958,Z3245⟩,⟨⟨Z460,Z4141,Z460,Z460⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2329,Z3472⟩,⟨(R u7 Z694 7),Z1518,Z2480,Z3719⟩,⟨(R u27 Z900 27),(R u65 Z1670 65),(R (R Z2853 u117 117) u120 120),Z3905⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4029,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z3303⟩,⟨Z529,(R Z1426 u91 91),Z2368,Z3525⟩,⟨Z746,Z1538,Z2594,Z3783⟩,⟨Z952,(R (R Z1769 u33 33) u36 36),(R u121 Z3027 121),Z3934⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4054 u45 45),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1190,Z2156,Z3331⟩,⟨Z579,(R Z1477 u125 125),Z2410,Z3579⟩,⟨Z791,Z1570,Z2645,Z3832⟩,⟨Z995,(R u100 Z1844 100),Z3097,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1060 6),(R u6 Z1923 6),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4101,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1301,Z2268,Z3412⟩,⟨(R u70 Z661 70),Z1502,(R (R Z2460 u44 44) u64 64),Z3651⟩,⟨(R u50 Z860 50),Z1621,(R u56 Z2812 56),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4011,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1113 7),(R u7 Z1968 7),(R Z3258 u125 125)⟩,⟨⟨Z469,Z4155,Z469,Z469⟩,Z1412,(R (R Z2354 u42 42) u45 45),Z3495⟩,⟨(R u7 Z706 7),Z1523,Z2484,Z3746⟩,⟨(R u27 Z913 27),(R u65 Z1682 65),(R u56 Z2869 56),Z3911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4034,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),(R u71 Z2003 71),(R Z3314 u120 120)⟩,⟨(R (R Z552 u28 28) u44 44),(R (R Z1450 u25 25) u61 61),Z2374,Z3550⟩,⟨Z755,(R u27 Z1545 27),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3789⟩,⟨(R (R Z975 u28 28) u52 52),Z1784,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3938⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4061,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1212 u120 120),(R (R Z2166 u105 105) u122 122),Z3339⟩,⟨Z616,Z1481,Z2418,Z3598⟩,⟨(R u1 Z804 1),(R Z1582 u91 91),(R u100 Z2683 100),Z3860⟩,⟨Z999,(R u100 Z1848 100),(R Z3101 u122 122),(R Z3961 u45 45)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3989,Z35,Z35⟩,Z1084,(R u70 Z1941 70),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z421,(R Z4120 u42 42),Z421,Z421⟩,Z1309,Z2306,Z3432⟩,⟨(R u70 Z670 70),Z1509,Z2465,Z3668⟩,⟨Z873,Z1628,(R u53 Z2817 53),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4015,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1122 7),(R u7 Z1976 7),(R Z3263 u125 125)⟩,⟨⟨(R u27 Z480 27),Z4166,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1416,Z2359,Z3508⟩,⟨(R u71 Z721 71),Z1529,(R u121 Z2528 121),Z3760⟩,⟨Z928,(R (R (R Z1715 u33 33) u36 36) u42 42),(R (R u56 (R Z2883 u54 54) 56) u64 64),(R Z3917 u42 42)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4040,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1158,(R u56 Z2014 56),Z3318⟩,⟨Z566,Z1457,Z2382,Z3568⟩,⟨Z772,Z1550,Z2629,Z3805⟩,⟨Z982,(R u100 Z1829 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3943⟩⟩,⟨⟨⟨Z315,(R Z4081 u45 45),Z315,Z315⟩,(R u121 Z1249 121),(R u43 (R u41 Z2181 41) 43),Z3372⟩,⟨(R Z627 u69 69),Z1485,(R Z2430 u107 107),Z3614⟩,⟨(R u65 Z826 65),Z1587,(R (R (R u53 (R Z2722 u49 49) 53) u54 54) u61 61),Z3864⟩,⟨Z1003,Z1852,Z3158,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3997 u45 45),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1095 70),(R u70 Z1949 70),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z450,(R Z4134 u45 45),Z450,Z450⟩,(R Z1319 u122 122),(R (R Z2325 u105 105) u125 125),Z3443⟩,⟨(R u70 Z677 70),Z1513,Z2469,Z3690⟩,⟨(R Z895 u114 114),Z1636,Z2823,Z3901⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4021 u42 42),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1129 7),(R u71 Z1988 71),Z3296⟩,⟨(R (R Z525 u91 91) u107 107),Z1420,Z2363,Z3515⟩,⟨(R u71 Z730 71),Z1533,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3775⟩,⟨(R Z948 u91 91),(R u100 Z1730 100),(R u121 Z2938 121),Z3924⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4047,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u56 Z1176 56),(R u100 Z2042 100),Z3323⟩,⟨Z574,Z1468,Z2390,Z3574⟩,⟨Z786,Z1562,Z2641,Z3827⟩,⟨Z986,(R u100 Z1839 100),Z3087,Z3947⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4088,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1261 121),(R u100 Z2260 100),Z3378⟩,⟨(R u6 Z635 6),Z1491,Z2435,Z3619⟩,⟨(R u65 Z834 65),(R (R Z1612 u28 28) u64 64),(R (R (R Z2801 u114 114) u117 117) u120 120),Z3874⟩,⟨(R Z1025 u5 5),Z1889,(R (R (R Z3182 u54 54) u61 61) u64 64),Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
