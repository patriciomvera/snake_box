import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2472733 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956185273) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 17046839422) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 9150593986187843240088)) (node (node (lf 647215) (lf 3178765) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 16913006716) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545776) (lf 6510329888)) (node (node (lf 5838675991) (lf 3342667) (lf 5838675991) (lf 5838675991)) (lf 7449468967) (lf 15638077637) (lf 60480052543526)) (node (node (lf 4093878299) (lf 1187975) (lf 4093878299) (lf 4093878299)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 68726792429645))) (node (node (node (lf 873787397950718084) (lf 17249050813) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 98967321215016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 16980386005)) (node (node (lf 663569) (lf 3277079) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (lf 15235326147) (lf 6913040483)) (node (node (lf 31338296188951) (lf 3285391) (lf 31338296188951) (lf 31338296188951)) (lf 62125695672361) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 2214846487) (lf 1785991) (lf 2214846487) (lf 2214846487)) (lf 8120639541) (lf 1744981) (lf 1135037413527748780))) (node (node (node (lf 1237127) (lf 140754602934462) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 116560312827956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705567) (lf 69825498701903)) (node (node (lf 12013756563) (lf 3162411) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 15033303136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840311491) (lf 15504007331)) (node (node (lf 88520954912905) (lf 11274616837) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 7315529805) (lf 495455339820105770)) (node (node (lf 12819095703) (lf 17046757502) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 51682885648454) (lf 69826438291535))) (node (node (node (lf 9887797121271134814212) (lf 1157564759124213952) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035920284480454790) (lf 125356808634426) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691421881) (lf 140202699612375)) (node (node (lf 117108257235091) (lf 3309887) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 136355146301546) (lf 11879686309) (lf 11879686309)) (lf 15503777987) (lf 125909316706469)) (node (node (lf 10404224882845128286226) (lf 15301640197) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 8264866511433774596240) (lf 1786001) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105016045559963) (lf 15101272279) (lf 1144045712428351662)))) (node (node (node (node (lf 548883) (lf 140754200363192) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 12886147096) (lf 15235113123) (lf 15235113123)) (lf 11658617006051033448476) (lf 122610245001371)) (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (node (lf 101716168319113) (lf 123159530176596) (lf 101716168319113) (lf 101716168319113)) (lf 9445602263833815416992) (lf 15101321425)) (node (node (lf 84023517438318590189256710) (lf 3162451) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702695) (lf 15638143113) (lf 131407277777123)) (node (node (lf 10805813403) (lf 11275395112) (lf 10805813403) (lf 10805813403)) (lf 4228276263) (lf 12396644407632502292496) (lf 139104127639781))) (node (node (node (lf 303109) (lf 69826438225983) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 117659019165736) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 16980287693)) (node (node (lf 1712273) (lf 3178785) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 139652339056726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1017924579749298371) (lf 7181492323)) (node (node (lf 252215324504653832) (lf 3187075) (lf 252215324504653832) (lf 252215324504653832)) (lf 97318524526761) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 6375596059) (lf 15301927012) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 46734747664404) (lf 62129856929871))) (node (node (node (lf 9739988966106397196292) (lf 141304359002337) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154452519) (lf 125356405981236) (lf 3154452519) (lf 3154452519)) (lf 106115691405487) (lf 12913153249393488019486)) (node (node (lf 46730922074131) (lf 3178801) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009387) (lf 126459138850916) (lf 4094009387) (lf 4094009387)) (lf 15369674949) (lf 1876069)) (node (node (lf 119307280490633) (lf 12482723845) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 1679563) (lf 131407546245347)) (node (node (lf 1318945) (lf 11275477032) (lf 1318945) (lf 1318945)) (lf 1116998273120764056) (lf 122610110881991) (lf 110621361574202983892762670))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 136351925076026) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744825) (lf 140202699579599)) (node (node (lf 99516339658901) (lf 3227973) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 16912449648) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 15704342533) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447603) (lf 7449731143) (lf 68727060930667)) (node (node (lf 2617548835) (lf 15302008932) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 14564384921) (lf 62129789829200)))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 123155503644696) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187765) (lf 16980386011)) (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 128104984289417) (lf 14227996756) (lf 128104984289417) (lf 128104984289417)) (lf 5570601027) (lf 141302345490641)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (lf 12819226795) (lf 1044953874094915720) (lf 131407277777063)) (node (node (lf 10805813397) (lf 12483354682) (lf 10805813397) (lf 10805813397)) (lf 34088618967078) (lf 15101206733) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 69826371108926) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 126455112319016) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 1135030266031145116)) (node (node (lf 1812127763) (lf 3178789) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 15705260138) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 7181459491)) (node (node (lf 84122774184073) (lf 1089543) (lf 84122774184073) (lf 84122774184073)) (lf 797232803100295312) (lf 981897982156300482) (lf 16712016101)) (node (node (lf 3468267126628559306774) (lf 15704580202) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288703145) (lf 119311307415701) (lf 62129856897071))) (node (node (node (lf 237585) (lf 141304358772929) (lf 237585) (lf 237585)) (node (lf 6912532515) (lf 136351522422836) (lf 6912532515) (lf 6912532515)) (lf 140200686117023) (lf 140202833862875)) (node (node (lf 29139004497941) (lf 3326257) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (lf 47834057990211) (lf 59380406698052)) (node (node (lf 7969714099905612644488) (lf 14227767301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170899) (lf 15906513101) (lf 130307900137643)) (node (node (lf 10625473221738958618640) (lf 12483436602) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638710399027) (lf 122060287959190) (lf 140203773485263))) (node (node (node (lf 1679517) (lf 3252619) (lf 1679517) (lf 1679517)) (node (lf 252224121671548936) (lf 14362869846) (lf 252224121671548936) (lf 252224121671548936)) (lf 141300197728441) (lf 9371954918371161194654)) (node (node (lf 6641530511650192507012) (lf 3211591) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 139654889193596) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 1044961022799544484)) (node (node (lf 120407194820755) (lf 16643981317) (lf 120407194820755) (lf 120407194820755)) (lf 103915996995733) (lf 14966989007) (lf 59930565189677)) (node (node (lf 3422871587) (lf 15704662122) (lf 3422871587) (lf 3422871587)) (lf 855787295844221082) (lf 123709622493337) (lf 62129655382064)))) (node (node (node (node (lf 1597575) (lf 8389492796) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 10201464856) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 14698586269)) (node (node (lf 1187857) (lf 3178773) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 14631485526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 17248821457)) (node (node (lf 963857191810515078) (lf 3178861) (lf 963857191810515078) (lf 963857191810515078)) (lf 16040583343) (lf 1486230763086635074) (lf 1071984270166999238)) (node (node (lf 1286293) (lf 14228185172) (lf 1286293) (lf 1286293)) (lf 34088216215574) (lf 5704933395) (lf 1135037413930598572))) (node (node (node (lf 188423) (lf 141304358756543) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 138549740404776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341807) (lf 1826911)) (node (node (lf 10403094675) (lf 3162407) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 17047437438) (lf 129204361715875) (lf 129204361715875)) (lf 13758931139) (lf 15369789635)) (node (node (lf 119307817394327) (lf 1089553) (lf 119307817394327) (lf 119307817394327)) (lf 1466419) (lf 5436448843) (lf 1117020816129425576)) (node (node (lf 14966595743) (lf 16644104312) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 52232641470535) (lf 61030076833871))) (node (node (node (lf 368645) (lf 141303956119745) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287689390) (lf 123710025162911)) (node (node (lf 83418980732527781374738436) (lf 3309885) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 136354877866086) (lf 11879686315) (lf 11879686315)) (lf 12027664488512300269574) (lf 59380406452260)) (node (node (lf 7969822190145161560200) (lf 1785861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482805) (lf 1695823) (lf 129207851638955)) (node (node (lf 106113677893785) (lf 14228267092) (lf 106113677893785) (lf 106113677893785)) (lf 279256166205636634) (lf 123709622509781) (lf 1144045712696983758))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 15436611686) (lf 101716168335525) (lf 101716168335525)) (lf 141300197695665) (lf 1843297)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (lf 3154468903) (lf 15638077639) (lf 61029808365639)) (node (node (lf 981871590655615122) (lf 17046683653) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996881045) (lf 16040714443) (lf 62129722662989)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 16711950553) (lf 6577340466))))) (node (node (node (node (node (lf 286725) (lf 141303956054201) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 92369177608216) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 14967070923)) (node (node (lf 9961593105864873607174) (lf 3195149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 17047224446) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595545760) (lf 53332622835744)) (node (node (lf 47830836371475) (lf 3178833) (lf 47830836371475) (lf 47830836371475)) (lf 7449600047) (lf 15638143173) (lf 56631426072614)) (node (node (lf 2214830101) (lf 10200743943) (lf 2214830101) (lf 2214830101)) (lf 846777897163456660) (lf 1712209) (lf 68726792429613))) (node (node (node (lf 1089541) (lf 16980484285) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 102265856147496) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115557138605) (lf 15101239453)) (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 14362214486) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 7181475939)) (node (node (lf 18143619751945) (lf 3309935) (lf 18143619751945) (lf 18143619751945)) (lf 11215841098488869093392) (lf 120410282221763) (lf 1071983720075411622)) (node (node (lf 4228128799) (lf 15033171975) (lf 4228128799) (lf 4228128799)) (lf 3825541145) (lf 46734814781461) (lf 1957999))) (node (node (node (lf 1368199) (lf 1153061708313116862) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (lf 8523341871) (lf 69825498701855)) (node (node (lf 801725406134829203) (lf 3195179) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1053944579064422562) (lf 136354475212896) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 15772442819)) (node (node (lf 101715631349909) (lf 11275378728) (lf 101715631349909) (lf 101715631349909)) (lf 483379) (lf 7315497029) (lf 495455339819909162)) (node (node (lf 14966579351) (lf 10200743953) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 51682885648406) (lf 69826438291503))) (node (node (node (lf 1286289) (lf 1157564758855778496) (lf 1286289) (lf 1286289)) (node (lf 1035923583082487942) (lf 126456320278586) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691421857) (lf 122610245099679)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 138554169589866) (lf 12685025453) (lf 12685025453)) (lf 14430101703) (lf 130307766132933)) (node (node (lf 1270031589472165906) (lf 15301910628) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 270246767524986916) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 8265006124671624773776) (lf 15033171985) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399648939) (lf 136904298930391) (lf 62129856946257)))) (node (node (node (node (lf 548899) (lf 140754200232120) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 116558433779736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11658900734477227950124) (lf 122060489179290)) (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (node (lf 128105521160357) (lf 125358553464916) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 17248821471)) (node (node (lf 87421443301523) (lf 3162463) (lf 87421443301523) (lf 87421443301523)) (lf 12819243183) (lf 1044953874766020804) (lf 128108608643271)) (node (node (lf 10537361557) (lf 12080021511) (lf 10537361557) (lf 10537361557)) (lf 4228276247) (lf 12396716465226540220432) (lf 130307900350669))) (node (node (node (lf 565253) (lf 8523726942) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 14631108648) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 16980287645)) (node (node (lf 1204243) (lf 3211553) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 15034171488) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 6913024067)) (node (node (lf 252219172996694024) (lf 3219847) (lf 252219172996694024) (lf 252219172996694024)) (lf 106114751783085) (lf 129206509461699) (lf 16712016103)) (node (node (lf 4228112407) (lf 15435874311) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 5704810516) (lf 62129856929839))) (node (node (node (lf 9740061023700435124228) (lf 141304359002305) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003282983) (lf 126455917625396) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 12913288357382309134366)) (node (node (lf 29139004465171) (lf 3211569) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315234859) (lf 128658162139236) (lf 7315234859) (lf 7315234859)) (lf 125908377247941) (lf 59930162520133)) (node (node (lf 119309428007061) (lf 12483338298) (lf 119309428007061) (lf 119309428007061)) (lf 3959840787) (lf 15906480331) (lf 131407546245323)) (node (node (lf 53328528793629) (lf 12080021521) (lf 53328528793629) (lf 53328528793629)) (lf 1116994424494424216) (lf 122609976533143) (lf 140203773485287))) (node (node (node (lf 1417349) (lf 3195139) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 138550948364346) (lf 22542605918217) (lf 22542605918217)) (lf 106115691323553) (lf 140202699579551)) (node (node (lf 117108525703317) (lf 3293509) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 17046683760) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 1062977070778040516)) (node (node (lf 120407060603027) (lf 15704563818) (lf 120407060603027) (lf 120407060603027)) (lf 101716973740197) (lf 7449862223) (lf 62129722712109)) (node (node (lf 2885984291) (lf 15435874321) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 136903762043033) (lf 62129789829168)))) (node (node (node (node (lf 1597573) (lf 1024108) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 125354526933016) (lf 55528357404707) (lf 55528357404707)) (lf 106115557187757) (lf 15101288605)) (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 128105521160329) (lf 136353669906516) (lf 128105521160329) (lf 128105521160329)) (lf 6644342851) (lf 141302345490593)) (node (node (lf 711652314142883974) (lf 3342687) (lf 711652314142883974) (lf 711652314142883974)) (lf 16040452267) (lf 1044953874766020744) (lf 131407143526599)) (node (node (lf 12684894365) (lf 1572871) (lf 12684894365) (lf 12684894365)) (lf 34088618967062) (lf 1008921229322190992) (lf 139104127590605))) (node (node (node (lf 1613957) (lf 69826371108926) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 128654135607336) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 1135030266031079580)) (node (node (lf 5570224147) (lf 3195173) (lf 5570224147) (lf 5570224147)) (node (lf 129204227498147) (lf 1785968) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 106993846205060452603936802)) (node (node (lf 101715094462613) (lf 1106053) (lf 101715094462613) (lf 101715094462613)) (lf 864788446912544912) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 10805829787) (lf 917511) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 14295802005) (lf 69826572574799))) (node (node (node (lf 368657) (lf 141304224751841) (lf 368657) (lf 368657)) (node (lf 6912598055) (lf 138550545711156) (lf 6912598055) (lf 6912598055)) (lf 140200551866543) (lf 123710025195679)) (node (node (lf 46731190542357) (lf 3178813) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009381) (lf 139653278580836) (lf 4094009381) (lf 4094009381)) (lf 56630151012419) (lf 59380406698020)) (node (node (lf 7969822190145161576596) (lf 14228168788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824099) (lf 1679557) (lf 131407411962059)) (node (node (lf 10625756950164884652048) (lf 1572881) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638710399019) (lf 118761685827734) (lf 140203773485231))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 252227970163589128) (lf 1786048) (lf 252227970163589128) (lf 252227970163589128)) (lf 106115557105825) (lf 9371954918371161129118)) (node (node (lf 7822122132367603810436) (lf 3227975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719399) (lf 14564253893) (lf 1062975421309026468)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (lf 99517816152213) (lf 16040730831) (lf 68726792478797)) (node (node (lf 6644097059) (lf 917521) (lf 6644097059) (lf 6644097059)) (lf 855787295844155546) (lf 16711885013) (lf 811091)))) (node (node (node (node (lf 1335443) (lf 8389492796) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 136349643374616) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 16980336845)) (node (node (lf 139273) (lf 3227925) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 123159664394326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 3615931174303144902723) (lf 17248821409)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 8781505959783715651750) (lf 1486246156383649867) (lf 1071984270166999206)) (node (node (lf 1548445) (lf 14362001415) (lf 1548445) (lf 1548445)) (lf 1515577) (lf 5839151171) (lf 1067481769849749676))) (node (node (node (lf 319495) (lf 140203773386943) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 139649252048936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341791) (lf 53332690001999)) (node (node (lf 12013707411) (lf 3211559) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 125359358771296) (lf 129205167055019) (lf 129205167055019)) (lf 14295802051) (lf 15369789603)) (node (node (lf 101715094462601) (lf 1187973) (lf 101715094462601) (lf 101715094462601)) (lf 434227) (lf 5167996997) (lf 1925227)) (node (node (lf 10671579287) (lf 16912449543) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 52232641470487) (lf 61030076833839))) (node (node (node (lf 368669) (lf 1157564759124410592) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689374) (lf 140202833862863)) (node (node (lf 83418980840616371454885892) (lf 3211583) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11611234469) (lf 138553901154406) (lf 11611234469) (lf 11611234469)) (lf 12027736546106338197510) (lf 130307766132963)) (node (node (lf 1269787) (lf 1785989) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 5436465227) (lf 1071986469458690250)) (node (node (lf 123708011454621) (lf 14362001425) (lf 123708011454621) (lf 123708011454621)) (lf 279256166205571098) (lf 14564384981) (lf 1144045712696983726))) (node (node (node (lf 647185) (lf 3178761) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 15705047146) (lf 92919941079177) (lf 92919941079177)) (lf 141300197695649) (lf 53332689952801)) (node (node (lf 1677910035) (lf 3195211) (lf 1677910035) (lf 1677910035)) (lf 4228243499) (lf 15638143175) (lf 56631493189671)) (node (node (lf 981886983952629915) (lf 17046741118) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163571364) (lf 14966972615) (lf 62129722662957)) (node (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 15101272217) (lf 1859763))))) (node (node (node (node (node (lf 548869) (lf 136904835801273) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 98966247473176) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 14967070875)) (node (node (lf 1302673) (lf 3244301) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 117661971955796) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595480224) (lf 6510215200)) (node (node (lf 5838659603) (lf 3211601) (lf 5838659603) (lf 5838659603)) (lf 4058562945784431853606) (lf 14564237449) (lf 60480052314150)) (node (node (lf 4093911069) (lf 10201653272) (lf 4093911069) (lf 4093911069)) (lf 4228325415) (lf 62128917192783) (lf 110016382146554406048989228))) (node (node (node (lf 73733) (lf 140754468831420) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 12886278184) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 16980385997)) (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 136353804124246) (lf 58827831894059) (lf 58827831894059)) (lf 15235342531) (lf 6778806339)) (node (node (lf 31338296188949) (lf 3342703) (lf 31338296188949) (lf 31338296188949)) (lf 11216124826914795126800) (lf 129206375243971) (lf 136904835916005)) (node (node (lf 6375612447) (lf 15033491552) (lf 6375612447) (lf 6375612447)) (lf 8120639529) (lf 5704925252) (lf 62129856929895))) (node (node (node (lf 1630343) (lf 140203706269886) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 14631206964) (lf 2751782947) (lf 2751782947)) (lf 8523341855) (lf 69825364418639)) (node (node (lf 1220629) (lf 3260715) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (lf 14295867589) (lf 15772442787)) (node (node (lf 119307817394325) (lf 12080021509) (lf 119307817394325) (lf 119307817394325)) (lf 417827) (lf 14027432139) (lf 486447590205374506)) (node (node (lf 14966841503) (lf 10201735192) (lf 14966841503) (lf 14966841503)) (lf 864792845361676440) (lf 47834259308566) (lf 110620845065368920025317422))) (node (node (node (lf 1417361) (lf 1157563659344150720) (lf 1417361) (lf 1417361)) (node (lf 1035923583015338118) (lf 128655343566906) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744829) (lf 140202699612367)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 139653681234026) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 15435874309) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986900) (lf 6375989323) (lf 1941613)) (node (node (lf 8265006124671490523280) (lf 15033573472) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399648923) (lf 123709622509721) (lf 62129856946225)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904768684216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (lf 11658900734477227884572) (lf 15101288661)) (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (node (lf 101716705222793) (lf 126458065109076) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 15101321377)) (node (node (lf 118207768879251) (lf 3211615) (lf 118207768879251) (lf 118207768879251)) (lf 16040468655) (lf 972891882010476680) (lf 128108608643239)) (node (node (lf 12684861595) (lf 12080701492) (lf 12684861595) (lf 12684861595)) (lf 3422871575) (lf 14027448525) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 8523726910) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 123156577386536) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 1135030266031145164)) (node (node (lf 1543675923) (lf 3244321) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 15302606948) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 6913024035)) (node (node (lf 252219172996677640) (lf 57349) (lf 252219172996677640) (lf 252219172996677640)) (lf 106114751783081) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 6375596055) (lf 15436144742) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 14564368581) (lf 69826572574823))) (node (node (node (lf 11342651529) (lf 141304358969569) (lf 11342651529) (lf 11342651529)) (node (lf 6912548903) (lf 128654940913716) (lf 6912548903) (lf 6912548903)) (lf 140200686117051) (lf 123710025195735)) (node (node (lf 46731190509587) (lf 3244337) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703013) (lf 15301738596) (lf 3288703013) (lf 3288703013)) (lf 8412670172895966150788) (lf 55531981545509)) (node (node (lf 101715631349897) (lf 1572869) (lf 101715631349897) (lf 101715631349897)) (lf 12550840499) (lf 14027432133) (lf 131407546245291)) (node (node (lf 53328528793625) (lf 12080783412) (lf 53328528793625) (lf 53328528793625)) (lf 1116998273120665752) (lf 122060287959238) (lf 131407411994831))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (node (lf 2066251531580122365960) (lf 139650460008506) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197744817) (lf 9371954918371161194702)) (node (node (lf 117110136316053) (lf 3342661) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 138555109113976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 1062977070778040484)) (node (node (lf 120409073885339) (lf 917509) (lf 120409073885339) (lf 120409073885339)) (lf 101716973740181) (lf 14027448523) (lf 68726792478821)) (node (node (lf 6644080675) (lf 15436226662) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 15101272277) (lf 508967238280806448)))) (node (node (node (node (lf 1204359) (lf 8389492796) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 126454038577176) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 14698586317)) (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 17248821465)) (node (node (lf 963853893275631750) (lf 3195235) (lf 963853893275631750) (lf 963853893275631750)) (lf 12819226791) (lf 1044953874766004360) (lf 127008828350631)) (node (node (lf 1319069) (lf 1572999) (lf 1319069) (lf 1319069)) (lf 30789681332246) (lf 5839167571) (lf 139104127590573))) (node (node (node (lf 1105927) (lf 141304358887647) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 11275206696) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 1135026967093543068)) (node (node (lf 3025491222364862709779) (lf 3227941) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167038635) (lf 16644784248) (lf 129205167038635) (lf 129205167038635)) (lf 11953868503918561476612) (lf 15504023779)) (node (node (lf 119307280507029) (lf 139269) (lf 119307280507029) (lf 119307280507029)) (lf 864788446912512144) (lf 1053962173398221003) (lf 15638241449)) (node (node (lf 10805829783) (lf 1106032) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 118761551593620) (lf 69826572574767))) (node (node (node (lf 630801) (lf 141304224751809) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866527) (lf 123710025162959)) (node (node (lf 46732801155093) (lf 3195197) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 128658296356966) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 55531914428452)) (node (node (lf 7969822186296669536392) (lf 14362001413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824083) (lf 15906480325) (lf 131407411962027)) (node (node (lf 106113677910169) (lf 1573009) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115755) (lf 999917878962077846) (lf 140203773452495))) (node (node (node (lf 918828892453732484) (lf 3285391) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252227970163572744) (lf 15033958496) (lf 252227970163572744) (lf 252227970163572744)) (lf 141300197728433) (lf 9371954918370892693662)) (node (node (lf 7822230220957683957892) (lf 3293511) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228259887) (lf 15637995717) (lf 1062977070777794724)) (node (node (lf 120409073868947) (lf 16912449541) (lf 120409073868947) (lf 120409073868947)) (lf 103916265447573) (lf 13893198023) (lf 68726792478765)) (node (node (lf 6644129827) (lf 1187952) (lf 6644129827) (lf 6644129827)) (lf 846779546229620890) (lf 14564368537) (lf 811059)))) (node (node (node (node (lf 1597587) (lf 8389492796) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 16980336797)) (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 125358687682646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 9445746397715736690848)) (node (node (lf 18143619768341) (lf 3162479) (lf 18143619768341) (lf 18143619768341)) (lf 1450033) (lf 113813212455107) (lf 8781695141208057757862)) (node (node (lf 1302559) (lf 14362402902) (lf 1302559) (lf 1302559)) (lf 3825639465) (lf 5839151123) (lf 1135037413930401964))) (node (node (node (lf 581639) (lf 140754603065566) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 102266661453876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341883) (lf 69825498701911)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 126458870415456) (lf 129205167022243) (lf 129205167022243)) (lf 15369543875) (lf 15772475619)) (node (node (lf 119307280507017) (lf 10200743941) (lf 119307280507017) (lf 119307280507017)) (lf 3959857203) (lf 7315497035) (lf 61030076801067)) (node (node (lf 12819095707) (lf 16912539772) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 47834326425623) (lf 69826438324303))) (node (node (node (lf 630813) (lf 1157564759124410560) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 14631256122) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287591070) (lf 140202833862815)) (node (node (lf 86321931657363) (lf 3244351) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 139653412798566) (lf 12684992683) (lf 12684992683)) (lf 13893165251) (lf 128108474425541)) (node (node (lf 32437539397651) (lf 15033171973) (lf 32437539397651) (lf 32437539397651)) (lf 29140480991253) (lf 5436465223) (lf 1071986469458690218)) (node (node (lf 123708011454617) (lf 14362484822) (lf 123708011454617) (lf 123708011454617)) (lf 279255615845777434) (lf 136903762043093) (lf 1076488969238724782))) (node (node (node (lf 385031) (lf 3211529) (lf 385031) (lf 385031)) (node (lf 128104447402149) (lf 1572976) (lf 128104447402149) (lf 128104447402149)) (lf 141300197630113) (lf 6510329936)) (node (node (lf 2080579607) (lf 3244363) (lf 2080579607) (lf 2080579607)) (lf 7449468971) (lf 14564253833) (lf 61029808136231)) (node (node (lf 1286173) (lf 1187847) (lf 1286173) (lf 1286173)) (lf 846777897163571348) (lf 16040714439) (lf 68727060930637)) (node (node (lf 12013838499) (lf 16912621692) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 136904298930329) (lf 1851570))))) (node (node (node (node (node (lf 286739) (lf 140754200363224) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 102264782405656) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 14698504347)) (node (node (lf 1433745) (lf 3260685) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 14631469140) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 15101321433)) (node (node (lf 5838725143) (lf 3342673) (lf 5838725143) (lf 5838725143)) (lf 11879702699) (lf 15637979273) (lf 495452590436827174)) (node (node (lf 4093878293) (lf 11274616839) (lf 4093878293) (lf 4093878293)) (lf 4228325399) (lf 62128917192781) (lf 110016824881924623227781164))) (node (node (node (lf 172037) (lf 2089087) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 116559507521576) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 16980385949)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 138552827412566) (lf 58827831861283) (lf 58827831861283)) (lf 15235375299) (lf 6778806307)) (node (node (lf 252219172996694036) (lf 3252619) (lf 252219172996694036) (lf 252219172996694036)) (lf 11216124826914660876304) (lf 129207314784459) (lf 15638257893)) (node (node (lf 2080595991) (lf 15301640199) (lf 2080595991) (lf 2080595991)) (lf 8120639513) (lf 5704925204) (lf 69826572574827))) (node (node (node (lf 1122313) (lf 141304359002361) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 123157382692916) (lf 56627600613411) (lf 56627600613411)) (lf 11732696719070832476190) (lf 69825364418591)) (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 139653010145376) (lf 3020251173) (lf 3020251173)) (lf 15369609413) (lf 8634112179769926238370)) (node (node (lf 101715094446217) (lf 12080685108) (lf 101715094446217) (lf 101715094446217)) (lf 417811) (lf 13758980293) (lf 495454789460115498)) (node (node (lf 8191210140627843104918) (lf 11274616849) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120764072) (lf 51682885550102) (lf 110621361578709332567638062))) (node (node (node (lf 1679505) (lf 3162371) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 12483166266) (lf 1384489) (lf 1384489)) (lf 106115691389089) (lf 140202699612319)) (node (node (lf 117110136283283) (lf 3195205) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 16643981424) (lf 12684992677) (lf 12684992677)) (lf 15503909063) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 15436128358) (lf 120407194837147) (lf 120407194837147)) (lf 252230719546621972) (lf 6375989319) (lf 62129722712165)) (node (node (lf 1335331) (lf 15301640209) (lf 1335331) (lf 1335331)) (lf 105015911276715) (lf 16711885015) (lf 62129722499121)))) (node (node (node (node (lf 1204357) (lf 1153058409375531192) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 14630977560) (lf 29139809902627) (lf 29139809902627)) (lf 11658900734476825231388) (lf 15101288653)) (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (node (lf 128105521225897) (lf 128657088397396) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 123710025179297)) (node (node (lf 118208171548823) (lf 3277151) (lf 118208171548823) (lf 118208171548823)) (lf 11745452199) (lf 1044949476048404616) (lf 131407277777095)) (node (node (lf 1286299) (lf 12482723847) (lf 1286299) (lf 1286299)) (lf 4228177943) (lf 15101206735) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 8523595838) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 125355600674856) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 1008926177527169180)) (node (node (lf 5570207763) (lf 3277089) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 15436824678) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 7181459523)) (node (node (lf 88520954929301) (lf 1105925) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766697) (lf 129207314768067) (lf 15638257833)) (node (node (lf 6375858207) (lf 15704342535) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 14564368533) (lf 62129856897103))) (node (node (node (lf 6198790635083801870468) (lf 141304358969537) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003266595) (lf 12080513076) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117039) (lf 123710025195727)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 136354743648356) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 1572997) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170915) (lf 1712333) (lf 130307900334283)) (node (node (lf 53328528777241) (lf 12482723857) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 999917878962077846) (lf 131407411994799))) (node (node (node (lf 1417373) (lf 3227907) (lf 1417373) (lf 1417373)) (node (lf 252227970163589156) (lf 14228652116) (lf 252227970163589156) (lf 252227970163589156)) (lf 141300197744801) (lf 8265145767599913156766)) (node (node (lf 117110136348821) (lf 3162439) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 8707908163813707907236)) (node (node (lf 102815008776339) (lf 1089648) (lf 102815008776339) (lf 102815008776339)) (lf 103915996995749) (lf 14027448519) (lf 59930565189709)) (node (node (lf 2886000675) (lf 15704342545) (lf 2886000675) (lf 2886000675)) (lf 855787295844221098) (lf 136904298930389) (lf 62129789599792)))) (node (node (node (node (lf 1335431) (lf 1024060) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 128653061865496) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 16980336853)) (node (node (lf 927837191354318982) (lf 3326223) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 139652204838996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 15101272225)) (node (node (lf 963857191877664902) (lf 3228003) (lf 963857191877664902) (lf 963857191877664902)) (lf 16040452263) (lf 1663051) (lf 131407143297191)) (node (node (lf 12684861589) (lf 14227767303) (lf 12684861589) (lf 12684861589)) (lf 34088618868758) (lf 5704933443) (lf 1135037413930598604))) (node (node (node (lf 73735) (lf 141304358887615) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 136350717116456) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 1135030265628426396)) (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 16913219708) (lf 102816082649251) (lf 102816082649251)) (lf 11953940561512599404548) (lf 15772459235)) (node (node (lf 88520954929289) (lf 1187845) (lf 88520954929289) (lf 88520954929289)) (lf 864788446778294416) (lf 1679437) (lf 16712016041)) (node (node (lf 12819112095) (lf 16643981319) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 1761367) (lf 69826438324327))) (node (node (node (lf 237573) (lf 141304224555201) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 12886425658) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299262110) (lf 140202833862871)) (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 15435956326) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 486444291670442020)) (node (node (lf 7969822190145161576584) (lf 14362386518) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 837768498751226002) (lf 1941709) (lf 131407411765419)) (node (node (lf 123708011454623) (lf 14227767313) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205636650) (lf 122060220711062) (lf 140203773452463))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 15302393956) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 9371950412022486253726)) (node (node (lf 7822230220957885309060) (lf 3342663) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449485359) (lf 13356277897) (lf 1892455)) (node (node (lf 837756402579759250) (lf 16912523388) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973625493) (lf 14966972619) (lf 68727060930661)) (node (node (lf 3615787041520735256611) (lf 16643981329) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855786745484361882) (lf 136903762026649) (lf 679987)))) (node (node (node (node (lf 1597603) (lf 17249050861) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 139648178307096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021037) (lf 15101239501)) (node (node (lf 401425) (lf 3227927) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 126458199326806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 1859683)) (node (node (lf 18143619768329) (lf 3211631) (lf 18143619768329) (lf 18143619768329)) (lf 62125695688745) (lf 120410416455883) (lf 1044962122311188646)) (node (node (lf 2214846491) (lf 1785863) (lf 2214846491) (lf 2214846491)) (lf 3825639449) (lf 12470386349580669698066) (lf 9298226494919463764140))) (node (node (node (lf 1122439) (lf 140754603065534) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 12886376500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 53332690001951)) (node (node (lf 12013723795) (lf 3309863) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 128657893703776) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289283) (lf 15504007363)) (node (node (lf 119309428007063) (lf 10201636888) (lf 119309428007063) (lf 119309428007063)) (lf 3557187619) (lf 5436448837) (lf 495455339820105802)) (node (node (lf 14966579355) (lf 17046683655) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 52232641372183) (lf 69826438324271))) (node (node (node (lf 630829) (lf 9482770506747171569856) (lf 630829) (lf 630829)) (node (lf 783718705347707014) (lf 123157785346106) (lf 783718705347707014) (lf 783718705347707014)) (lf 1144019321196232862) (lf 122610245099727)) (node (node (lf 99516071190675) (lf 3277119) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 15704391786) (lf 15906218155) (lf 15906218155)) (lf 14430036163) (lf 128108474425509)) (node (node (lf 32437673615379) (lf 15033475168) (lf 32437673615379) (lf 32437673615379)) (lf 33538930286613) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 7084274890716363292816) (lf 1785873) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105016045559987) (lf 119311441764505) (lf 1144045712696787118))) (node (node (node (lf 385055) (lf 3227913) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 16644571256) (lf 101716705222823) (lf 101716705222823)) (lf 7121298999747529801888) (lf 53332622835744)) (node (node (lf 47830836387863) (lf 3293515) (lf 47830836387863) (lf 47830836387863)) (lf 4228243495) (lf 15637995657) (lf 60480052543558)) (node (node (lf 1946378261) (lf 1105937) (lf 1946378261) (lf 1946378261)) (lf 828761849185206420) (lf 16040845519) (lf 68727060930605)) (node (node (lf 15235063971) (lf 17046683665) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 16711884953) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2472733 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e45d28971128a015c0008bc512f225544a6892d12a22fb4462843717ed2fb64aa8ba912c92f164a28057004a009c5d28971074e255407c894d025a07245e28c31105d2f160148025086e0e3c21e894908221214241831d07622fb2485c9291215015e4a2895501f2253402b8975109625e44b68c31105e20ac21e87ad0f4e25244b2896917830d3459a405781f2015c4bc892d12a2176c61548c58bb62312496c02b004e16aa462c3a7125e008c5db8961125a25041d88235118a24d44a483d907f20dec1a8834f0ba6137c0104935869a10441bd48c5874e24b44a083390fea0d0c462492d849a2f0202bc025004e2e944b883a7025a03f407c8057126a30cc4ae81d3115225b4434888d125a20ac2f08bc4925b24d44968c0c9867209c5d288110cf2216a618c02b004e18e42d589510bb61742617c6b50e3521e60418879112d21d64498875121e19225d2c101174930b60ba860a980b25945db8960974b25545d285e70736203439b83a312812e964aa85e7180a2e944a64c2b92b219842e84ba5980e251419d8ba4980b25542f3895501f200ac013894d180a25b4427897916ea174c31c84e718462592614c6390bad309e0ba83f6984b0c4c1f74c238f5a20aa610c7c1105500060808000983f13243754c1d8f5a306e35086fe98331a843814c178d421eb43804c158cd2304e3ea883c9823139c38c4c0f862a025a606c7b30f6a020a605c4cf0dfd00060008954981315844154c07876a202a601c64d0ba12e960148027174a202a600c73710110006000802b004e30041d1839f074e25044a28971180630162d58950980717745de4c01804e00940964bff8cae2102451c92911452ff6417856b10592fee334809697f30d341f848a5925622925fbc8410cc22562000c10100012fd63bb8b7897e718f44174bf18b8215a44154bef8f6620aa5f6c26d12812fae20e83f097d300ac0138be497cf1cd437644cb899601d25f2c5950b512f8e32f8be18a5a182a5efc79500e92f763968121877e2022000c001024225525d1c6391055048609080f9071600a40138ba3129a10dc0ad8bdd12f210f4585894897bb10dc0e4815b12b224dc49786610c16175c0e38845094615242ba8b2b0a652f6e2f18bd990b2201a5ebc5dd10192f562ee880a97a70ed44044bd18bce201a5e7c029004e2f3619d836697970efc5e4c73717692f1e2268b0a977b1cdc5c64001800204845de4bc58c7217425e1c5d90cae17425decbbd12822f06014802504e12efe33185d6977b0e4419c87f506760d0c4a288c5929225341d88411118a258411a837a800304040004bbb8a5e182a5cfc42900e900065cf8121034e03e41c6838f00012ee642a880a976b179c4064b8d8772203245ec3b1046a0a5a438c7ad105900064a689551282090c0148027000225244388b8d12ca2edc4b08367128a0ec42088bb4800325344aa8941048600a40138001117a2e344b283d706ce0fe44a283b1176e2ed44b04bb78d4223125dac92f004608d41bd87fb06a20d3c37884bd004122f64a0887184862ed2002c73512da000e3bb89608003255402c8935000a000c49682f90002020c447889110da21c446188bd11e60aac12a86a912da1e9426c86fe918b00ac01486d48f7319842eb400185f2016402b800300022edc4ac8163114e21d446282ab0d521ee437f84cf0ace175c419866112f12ede1218b8d12c92ed65c68965005600a439a896117671a8436a4bb1924e22f25cfc101173d2ebe0418559012d2eb619e8bab8052009c1b34ba989ce2e3a5d3c4c90a292e5e0418b97111d2e961da8ba386ce25125d0c725100d2e7e07c8243049a25945c68954973b1e244124b8d805600a401384e7171e25442d487f30daa2e325cdc5f3100d2e6626b85c10ad61bfa5cbc86d114a058a5cac4e70e3d2e4e4488b91924e23ca5c7c5db0ba52e364b086b517171c9c38f4b8990a2178432b869c970f109c2444b85884e20925c1c33d07fe0d8a5c0c6ab16ff166c3fc4b7d86760e741b34b7b8aa601d25bcc6a10da52dde3be877f00c12dd62ee85d096e723e449488e496cf15f45b34b718fae15f404b4b6f857a1d8a5b6c6a30ece1d025b5c2590e5a1c7a5b4c6a30eda1cfa5b3c319012d2d962538b638d8200825afc6b916bd2d863d28abc96bf1aec0104b5d855a0fca5adc45508a6025a5acc5a5099e12ac2544b578d821ff25aac6bb0ff92d4e0838105169d2d4650880d5148d2d3e128825316032c040064b4d818a169a5a5c20d0de52d2605f87fc968f11543358844968b03141b34b43966e21125a0c44b07e12cfe0808392967b09341c84b3b8aae1d6a59cc74d106a209259bc6670cca025a59ac6bd0ff92cce435800c962f003410e8b169663186c03a4b2f86a60d540104b2d8eba1d8c175854b00e92cae3e987d1012d2ca64478b2780c22c96436888296471e943804b2190d2033c58fc86700192c76361852f0ec12c6e36186c500412c660068b1780c2219c4948880962b211c41e4b0f961e2232589c847107d2c4647c8b0f9252240a586c7910f1e01d2585c34d08220fc2584c43d10592c1e27385cc960b1374581c52909512c06041886b1256223a57fc88f01052bf6250849f0eb52bee28985110a9a164a57cc0ed0b692bde5798af5074a08d45124af587360dec579c3a1147d) (ReplayFast.packedGroup 6 0x28c0a88cf7818a220267ac3f9102d2ece10d8bb299e7133c2864cf1993a2732677c9d90c7203e44ee8ced8b2a170a675c08700ca33ac15f820704121ff2675c08900ce1d7c3ae8603094e14c2674c5950b49339e4fa8ce58f4e20aa671c6a319c31d9c3694cdf8202170a66ec3b91011036e35180db0da5336e42789d499b3212c4ea4cd78686333e2ca87f89977333c65d89f099ab14cc3054cd380360074668c6c70ff9333e06d89f1198b1a8c3694cbf8f6e1bfa65ec847197327d465aca01195f1e9c651c63d105522062ca85a68e1b0d0c1c945ed849a1c02135c7b70e01036e4f8870d1392086c4e680db07f227542138cb881b71c344e48caf0436273406d8ccf1389036e440870d139232bc1cd8ca30b42086c4e68211041a27c4351897d126e32d41c083391952166c2ce8101072a00342f6826b10ce04ac434818301b532d6440870d139232bc65189f1018a04042f64cb38b362c7a2f6c39b014e0294094826b0bda27944ea8395072e1fdc21b85c3090a18f4500884b191227f2657cca3196a27e444085b70e1a272410d89cd041a32cc4e283af195e0dec1c18339018a04041ca826b025132be1fc870d1392086c4e68cc5195d32ce05280a3010a2604076837f029e0d4408c4caf997227c2651ccb511021c344e4821b139a084410c820d13e21a8c4ec85951952328c6578cbf06f532be4f8870d13920864108821b139a32d444089d919461a8c2ca8ca9041a32cc4fe8caf138a330465e85a7096232c265fccb3198a27f2659c9e513b233042ca86a30eda1b4425885fb19662712651c6a313b2165465485b7041a19e430085a50b4e1b3c062837f070232bc1fc8ca2995f052c657838091031c344e4821b139a277465f8881199f0ecc4ea488193e222044fe8ccd8eda204a440c70d1392086410889dd199e27644e289f10112019c031893b199a03cc00e80ab017214cc44085e113c92206660897d126e026465e84b1001a219c434888100c2073c4f08ca70c1533364f8870d1392086410889dd199e27644e285e113ca33342558cbc999b2774667870d1392086c4e68cb5197e19e44f8820d0d460224042898100ce018c3178ccd0c0614cc2518cc5070231cc2eb4ccf8bb62772666c9c9199a0e0421383cc999b260449d87fb069e0d4401084a9099e13b44f68cc7849a1c0a65fc70d1392086c4e6820d13e2331c4fe876d0bb617a465f8ccb87f2206a663ccc70bd22712664c5970b322c62663c70d1392086c4e6820d198e33142d78382998f046c10d89cd041a32fc662c42713a9330e1a7835100413306351876f09661b4265fc06312760dec1c1835101e532f635186d10b5616943b78cbe996b27c43518cb5197932fe2cb8cb0997b1b4465dc76713e932e64fe8cb78eda205265ac70d1392084410c85e713ba17cc2ff89d9138a12cc25885951967169c658c97d126e026406480d3163132be20e8cad93a232ae1a187f899530ce43fc4c9d876a2752386c20d014e028c64e89ed0e1a27e4396829f077e2752386c70d13e227d4652c6a311331d9c368470d993a12ac4f688990e1921ae495886a913302a4051872f09ce143a386c89913da083405380a30e1a090c39782988e1b277410684ab0d9e1c3408089c5194a2cce1de89d490db21b42588b3296532ca40414ca78c721a02652c0a701461cbc14f4ca188fe2752386c9dd13ca32844e28ca50b8618e431e8a010e1a0e6c1db839506762732386c0a701460a5414f87110e1a21143fe843706720e62652c0a7014a1fdc1ca839907360e8421b89d5139a11fc1fc8427194720544fe4ca193ba02a405183a7072a1cbc28787f7099e171244cc9ed0e5e12ac10680a9014e028c14c829f048622642fd85e10a1e27144ee84cf0b2a324e08085c4913327641cd85f10bb227144ee8101072a0cec64940db9132036a64fc101072932764f886a313ea1d9c3d286d10e021fac0f482cd04ce25f449b80990e021bfc3f487eb091a14fc64e886d10d6220c473800d00c212d406685990b4d3276179809911960c8a64dc33b072514f63a387410a7a146264cc61713c1325e068836497cb03545f24c958b5e0e02649c9cd07622752648c2430e01323e30889e0991b19844f04c8b91020182644cc7913e9321e2268484990b179c2ff89dd138a320e2ca8c7c990310dc1f74b1f90d22c7a63fc64d13c131f606a85a698f703541b24c798ed2204a63bc0830f8a2254488892291f324a447c4c75893e151c2664c73817e044a5cfc42b173d31c62a8854d0dd531be12e871a98db18945ef88250c4e2e7a635c5490a6131a641e884108a22d9a3cfc55700ea189c3cf4c678aa61332632cc5f18c71e545984c618d6a1bc262fc82508522cc262ec60b0bae02f430e8176966318745984c5b877a07740ab4c59884e0df262bc4e50e31315628385b498a71324628c5f515f1313e27385d2989b12f43784c4b862e0a72624c3a1179d311e1138c4584ae0a6a621c7650dd531063d1882a987f090c3914c3d899e1c8a61dc43d17e530e61738074986f090c38d4c35899216d2619c3bb101530c635e8718985717fc4064c0d8bfe202a604c5ff101d2fde5f48950800304040004bed9126248446f48d5925623525e2c6b70ff92e960ba80c2800300045d28971075a2f3a462c55f1811015e2d983808003)) (q (ReplayFast.packedGroup 6 0x27546b1c3bd08fd358633b85d096c719dc5b185d09a4f10dc4164b639ac6280433b80a7014a021c042893b130217345b1839b074a0e9c1d089d5139227144e68427021a11fc22f8935069a089c3fe84a500412d8e07c8b6307260ce441688710f4e349a5b1c0f913c2185c4ec80a7014a10dc21e89d113aa105c23f8d67021a2d8c6b083949acf02144c08d65822631cc688c0bd07e12d8e49d8981021a0ef44e4824d13da13b45b18d109ac719dc2e880f91a7227526b0c93b13020ce43fb833b0686169c4e689d1018a10743fe8381094a07fc0104d399096210467c8d389abf086c1b34d1d86ae1ff264ec9ed100e202c4f487371392327468e89cc9abb1e8c4164d5b869a2f126acc731174f02a40518ba69aaf2cbc15f4d55810e022435b86b50fb9354e1a887fc9aa31ad411a87290de12e1e05380a5076a2e1a06dc9f10ece036a6a7c7290dd535361c98b53072133e61d08cf91399224644880829a9720142434cad814e029421b8cac9a9321a422689d49a8f00740ba8cd496bf2d7c4f44d3f89561b42697cd41165d34963818b530b8921a66978677010e02140328063108a34fc1f783f11a4a05e400d88690ff934960ba8d250ff934fe69f8d4590a2275269fc677108a34bc66c8d3e9a8703e41c94d418a5e2c741f6860a9a7f260449d8b2f0cee019c03189fd0c6e18cc69f852f0c160fb46948b1c9a7f27f41a9898112762cbc3fd89f50112021c03380650fba1e7416083f31a6a181c4f484c30dd61c3c2544d2f904233d44fe4d2b8eee1b42692c089010e260449d8b6316361f72434c7550581217e05280a3077617dc695467793aa19dc42f89f91a5e27f4434844d13a234ec40b89cd07f20ed46924d3d8be6202a434c67710be27e442780a7014a12141fc8d2f102e27f242fc85f13ba27d469789fd13aa21a44e286770c72029c0528cdf074e04043fb8d35102e204c1c989e113d20fe43b28769086e180c69e4d25814e029423f8839091121a669289d510d2029405180ed076617d40ac4d259a4a275433b8d2f13fa273469d89d1089a217c4fa80a7014a0224042866f0c06204c40b8d350eca1da41fc89e91a7b27c424286b7106a1d6a69dc3ff102d34e621b844d0e1a274240dc3ff103534de12683949a5f217c4348089010a185c310866e9a4b21a4646c60d13c119de42f88690112021433a860d0ced217e42f8c8d1a4a27f450086391a5d331e3508cc69a6b1ddc4094d338fea1c02698c085130204cc05b81129a5f029c052882f086e275467a848490bf323469288690c720224042868b0ce6180c42f89f90bba28044ea89f51a5e20041df8087130220ac4178ce50f461eb421e89f113da274435e871b16de097a697c9fd101a204c4fa8089010e1d943bb876913d227c439286b70fc21d6a42fcc8d0112021434586730c0a180c69289fd140218e43ff885f1a5e11a4238808700ca20ac41788130f4610f43b289d107e20fcc3fd83530eb60b02697cc8d1a4a27f45008639014e02944178817086e0fe423f4d2d814a028c1cd83a1074e27344e285df1a5703b40ac4d298eca204a693c9f1166a27b2692c8690112021430b86210ce5348e3d286a90dfd3476350839b108e093419d8d1c9a430cec1b14d1f8eca209268ac0c51a2934761c88701086e346e3d1883e9a33039c1c04d17878e03b41e64d15895616d2687c21b16f131fe255850c90d3019c031886918fe195c330862e98ff31fc4fa4cef8eaa0fda63fc06700c631fc317860310d233bc50086391a1d342605480a31a12144a689c7650da12e4e26c8b930105344659787fc9a1f029c05280871302308c4f684e7105620bc4ea87a30f4e10dc21e89f113a21af420b8b6f0e461c6423f828504bd3436273872b0bce144a685c0d506cd3426398873713d2272467dc6a10bd931fe63f886899f3029c052839b170e2752677c86900ce018c31b864d0c6921a6044808510d233e433a486980ce018c43486370ca218d2656c48713a92d660c1868090d302140448cf90cde180c4ec89dd13ca33bc31c8981127632b43fd8cfb0c023424434835116b20082434c11b0ff618e44c0893b16b22cbc4344b598b2a2d642e048698b2a18e4043806513a20afc4348d0b13e21d843c489e90ec61e8c3e589ed0d4209443804d0b8d6232aa684ccf919de180408d89d913ba279431c81e7069e21a64e6859512fa24dc04c85c30b82169444080ad020e123406b800d10ce21a445481d10d0133ee4ec8cf119f60d3c6754cfb908e20243fd8981127613ec28184a919f60082681c065127607f411c4cf193b232146784cfb86a233ae64289cc995b1ff434f8085011233e4337860513b227746778595014e02944c0893b13aa212c6818ceb0d721aec0108cfb0c0232b40a5813f018533ee4ee89d90b2a02144c08063127633ec1e083b5022e03dc0614cfb9096029c0528cad890e11346564ceb909633bc05380a513d233ec68489f9197620146754d0999f233ec4258cef014e02943ff860119fe1ce41de8ceb890e122441d844d104633aa683c33b0ff1341600d801d0d8d340e3fe8b351a031ad467fccbb13d133ee05480a319f633f625284a10a1d33ee05480a301122604033893b09e213342874b63930224ec35f8b6299f31a1c677c9d913ba33bc2ca863919f2337c4e24cf9814a) (ReplayFast.packedGroup 6 0x212c65c85a70b4a0314255850f0e720ef42448487029e109c21b80f91936273265dc33d06c532e64258cf8990b27a464289d8993b03e42e24c858d4216544be8099126e169425584b11ace2e965cc8d2486d727d41b589ed190a2e9442f89e11972185c4ec85950c22279464e8a010c7a1eb42e084cf1a1132764238c9c990b2e9442f836b0b6e02a40518981011232125d2c85f13c232e430b89d91976211c4ea8b87139a320c5d24cbd8ef61b4a65dc36b13da27d450087ad13c232e430889e51946217a65cc9f506d627b433b8087010a32e43d187ad197633ac5004cb986d627b44fe8cb919fe32f44f486a10eee35a469f8d669ad30dac60d89ec9acf02a40518cf29ab31a846954d01849a1c1267fc5f3197133c608f8684997319dc05480a500c6019c65c863699771e8c3d6883d1401321639885150a2612f4278436b93c232ec30b8d010e560dac35e86770ffa3214297860b1ade350440f880719e22022642c9d91276019c2668cc3139a02a40518c850a29330e49d8981198532ee6808cbb13ca0dac35e89e110be19dc49d89810ffa356459789d119fe30ec5004d5980ca019c297860b1ade1e846a04d0186d61cac35e89e110be34044fe86170f1227646abc6eb1a5b165425585a49a0332ec0318067102232f431b4cff86d619dc04380850f9635ea675cd791089336e4278456997b17cc6ac4cbb8cee02a40528cb98bf235a265ac3ed0ff932863e5883c86d71cac1b5880713e2217c4f08ca113b2183466d8cb913c932864f8836b1942019c03185a11ace18da650c85f13c218444f28cbd100d2df6267851286d734045be806700ca0dac3ce80630bf218dc2d686eb19fd0dae42f89e10c2227944f889f506d6211c65a436b96fa32ec4f48809194233ac1b586f099d712f46964ca193c2185c67589d8974b17fc4e24b7d8e4a33fa42fc9dd174a27e42f3867713c227745d289f910be174430b89d913aa02144c0808900ce21545c3880b139a0f041df89c5022631cc4e480d510d21ff435b89e91637086c5be485f90be2e944fc89dd00c6019c2ee85e30c6d217e4fe8d7110be273458d8ca11a762742698c84f101532864f0867713ba17442e680a7014a24ec4c08b2f0946127430585b507ca0fa46988ca0963727845d289f913fa19dc4ee85d11ae2217c49d89811aae04343fe8b1b13e2356466689e89aaf273419d85d101f2029c0518087010a019449d89810112019c4e28113073e02f405b85b51aae28041c9808900ce35da6abc5d1017a006c2e687fd10d2182c35b86bd0ea608fc132883d09ea0a6442783c51019217e4f08d71174a27e433b89dd0ba2021c04289810112019c42f811318e602f46ab8a010ffa21a430587531af7211441e8d79909e352422b4d578ba202f404480671aae35de21b843d1aee27426abcd570b9935de6a383f70ffa35d63ac860a9aaf355c4164d718cee2e944fc80a9014a018c03386371ad31a746b3c85913a9355e4fa87ad1ad227b42768d2c9aab176c5834d43886e350a69cc1850d01336635487b70bd932b6073837c974b2ccc4ee4b5f8ffa1d6c3ae852f040e355a599c71313e921a600e80bd19a91c4e38985db16650dae1b587fc8e2727846b38b330cee021c042808900ce32b466c8869174a35c45008b5f003a351c299845718ba212c41e87130fb92d7e49d898116bd2e964348b3313c2359c65687fb0cee021c042893b13022c6c5d2845f08ba05d420b860b0eb20fd25d2c6c51302021c35e826513da24ec58d87fb0d3e1ffc4f08677014e028c0428d390bae133c38186ff0bd213ec12687a3139220f414e829910960f241bb8ba508ad34e649d898116361fec4f08677010e021407c80bd1a72182c22b87530eb220f441083f490d32ccc4f08d67195a336434f8677010a35c4500884510d21e8c6aa89e901b61af43a989ed181631726b8c82d1ad31eb43d389ed0d7a27c266cc7fb13c2021c032893b130210dc66c8a01087a27444ea841707e20fbc0ba820916360b0266cc4370cee33644204cad9ad21ff433b89e10bae03e46b38b33014e02940428981067231cc09f8cad069a27341d08393086e275420b847e90d319dc4348840995b175c07c80bf13020214639813f1ae2007c19c80a70146274462e83570a5e036c4f48cad07260e641d28243139235ce11a82949ae30ce449d8981165e00844e8834f139a0e841c98cad887a32b466c8a009ad3139c6b44d6f810a018c6b6c0c102ed35a66b389d9166619dc3fe84df13da133c3ff85e909f627146b687f318fa35a26b6c0a701461c0c37f8243049a1e8c3d689c914020a7414c883d10960dac1e44d6b81aa16aa5afc0db16bd359e599806300ce178431b4d61803a13b408985d696c71e8c3ae4b3396c627f433b8d61166627b42e684ed18f227c435e8d67074235a669689cc9acf31e44f886bd01f224ec4c0881707f234b44e68d3b067627441c98b2f086e0fbc6b382bd021a0082696c93b1302330c3fe4b339ac203e45b189fd0cee17346b48a011a5a2ccc3d18845107a10dc1c983431a922742696c6770152029403180671a5a18dc4ea88510d392cce267808513021bfc382869f0d42090c12689e913922ccc63987fc9667029c0518b330e6a0a726b4c4cf014e02943d688170e0a20b458483f9049a10dc4e889c91ace))) (q (q (ReplayFast.packedGroup 6 0x2a5c5488e0f8f5a37ac54a841709020c7468f87ea9c1337041f84dc9907e21042bf866b0cae2d6c1968481090e10540f04da39b8e04dc5428dc91b46382454b8e0f1521384e3db882a9c23162c587cb0f0105383e54586a113b2254c3d68c170486383418e832f0fd61ddc6f08a949c1b2a2c4ec8953052e083436987670eee2a3c54a841710ae380c23f834d06a6370411f82b507e5382654586a1133227644258a91152a1ddc369820d1ba60a5c1218dcb0e01378e04882649ba70c7419687eb0f462fee5a38bfb1089368e54589d912a62a446d18a970f5a305c60e8243099e374c2f0850910b6105c6f18e089b6326644ec8db1012e198c5434e0b857a0fba704c29508fe380c6e0834d06a60fcc16d823e9ba7374c54b4e078afe025a6e9c82b0c72173a6d1ca91151626644a9884b152a1ddc6d18e051bca14246e94e0590962a5442889d91996380e1f88dc108fd368e1488da29bcb2cbc6eac4df0ba5371e5458137150a17a4026815703aa371c6f28a9515222a146ea8da3152d37f61a683ee9b8f17a4026815708fa275c4a88a911b8e2a5c3d686a104ce373c3bc877b182e30741218253099e0a5410686d50956123425a850d11d2160c49387ef119a0c8a6e3cd970ba1368e3bb8dd2968b02e41f84137950a099c4cc89d712a2265c4ec895301f2371c36487351bde290419d8137152e2ed45498b4507420e4c1ca84450886090c1288da3141637b454a8dfd063a2a44700c7ad0fd61fbc3bf88c50106223c4958dff910622cc5bb822101a20d9a6fec481052e37ee1fc8df3841a0d8a6d1c735021e17a4026810d053a0a6c1968229012e00842718da2968b1cd409b8a971bde290419d80f9168a282c1cf8395048637d4548899912a61eb46b28d1108fe044c18e81bb0fd60fc43b287fb1bf12d166f78a410e6a17a4026880d15262bee1d0833b072a090c14e829b08fa08345a28158826f1cd44cc89d915f620fc420866b0cae19a45ad832d062e1204243829d082a04dc0f04afb9bde290419d873501f21bdc4cc8953109e21444258a9315222a541d0839504862bec6b28df31bea344423f8113063a0cb40498b4703761fac3ee83f10eca1adc6fccb2f1bef12f43754df587f211d46f44df3933227643d187a5168e2114547811318e619a405e83f70576025a57dca911332276408785e9009a2bec14e8845063a1e8c59587eb1be31da45474def846a24d257dc6690b962bea6f6c417090634440da81129bd71ddc3f58815063a0fe42404de5809a17a44cc89d912a6105c2408483065a0cbc0ec809700ea138c2c6850d0972319a6e3ca8b1b8e37945484de986c6083414b4d65836a11dc6b24de59bca379e69a8a949bcb105c4cc89d912a6344408981b508fe378e1978de196622a1a688c3551a21377e408885b1bbb20ac2f08ddb8c7217326e3cdc7152137563d687771b9d371e5458dd5152e371c5424dd989be17326e3ca8b0bd2371a6eaca851baa375e6cb88409bab1a84542884b15222a543bb86d3041a36643d187eb0e020c7417982431b120a5a6e9cdcb1b9f1a8436987eb0e0208346e74dd18cc221126e7c31d1b9b090c14a4dcb8f4636626e4cbc91509371e3d68dc5905618e42e68dc3899e30726e0c1b3031207826dfc4c700e936f602681dd0bf6055a6d3cda70dfd36ee36887e91b7312ac2c1850c9b6f1fac106831d052936d639988089b671ddc40a4db18cbe2a1a6d7c737101936b6208841501e936ae41f88410afe070c04b4da99332276404b8da9108a1e8c59587010d522a3a6d4c665150d369e3f985c49b4b160c2894da3897a14426d0c4c70dd5367e1fb83ef031a2cb26cec39b074229046cdc41108fd36664228d978cc22a1a6cac7650fe11e663b2875c8f2f1e5c03987989b271ddc3f487eb16f216141668d918646020c64e88c89b1329bc4258a9515221e8c4eb89971b12289c3978735151a2a2c35087770da61b4437f87e90fd612342ae82cd0646363e26c8d8d9192362e49488ee9b131e8c1268a8d0e4e1f2c5458a8f0eee1a8c3f582690da5361e36986d90d4a12d26c2c343087a0f626c1c07100de1e6a22dc1c1038a2dd222cc45b012211626c0cd39102d35fe2228647105d35f6315862900e935ee312862700e90a2614582890a2935e631d86831aef15742e04d7186fe0dec0cb80f29adf1aa43fc4d6980661bc269fc2290dd9303e0218c0e9a4b113c5394d09805e00cc2da4cff9342025a5adc09716b633e6335884099d707042eb4cb98d421a8c56a4c9d92522232642c49f0a652e962f98ab496bf211441e844d10c9247606d89fd13d223ce409877713e922b6494891c81b727a45d2836b13c2184442f861713b216542db80a90146169406d84ab138a180428684cf1925036e4f6885f13c2185c4ec85950c22279405480a50146169425584b10b4e0314456863d1402036c2868151099e3272456c11b12fa02642e085c30cfa1a042ae81a10306136c4798927115a074206dc9e10cee021c032893b130227d406d86bd0f9620f440f8b5e974b217c4f0861713b216544f4897d013224dc3508c850b4a12c45d24c85899e27544f0861706d6217c2db861113ca321430086f713b2165405480a5014632e4500863d0b4a170c25580f90a1e169c062814f077a1ce265cc9f90dee02a405380a50146) (ReplayFast.packedGroup 6 0x36cc54845059516364c377813708fe07242828a93194e0a7c14e820d15f62a5c54882430392099c4eb8951132e305c546825b1b46282c08083a702560e5402587f50fee21ec36a85c30b8a24a4322848d11de136a6d1c99913b236f40ea8a89012e18f42728ce5151e1af43e6871895f726644ec884b15222a5457d8777151a1b4c12d86a3151e1f2c5a1cb43150d141623f8a8b1b2604dc4cc89d912a6213c42c8c2b152e2a446e08e05151a368c23f8dc11c060fcc3fd8b2f101a1384282871f0e3212a412d85790eae1f7a6d1ca8b12a60a7c14e820d03f2338c54783f316160ad411f4d939522364c1fc84171b662a526c9c1370e6e2a4c548872f151a11fc0e48ca715f635966f68a9695f711fc0e4884b10a22a5457d8a88994f011c0268a0b02020e9c0954afb8eee373c3d18ca710891bbe3778def14820cec39a80f9026e16dc4cc89531aca0cb419784751522344408c81150376070c0268c2b15260e8457d85fb072a090c14d822900421ae425e8d93152e368c6d487ad1519364e42283f305821d343754d658dde37bc520833b0e6a03e409b85b71332359454983a1072a090c14e8df5009a11fc0da81169acb26642db884f10b2203454b8a91151217fc31e811506aa2f1470b46ef8dde0cb41978475133204dc2db8d11023206ec5858a41022a01345488a8b1b2603e46158a931aca2bec54b85fb1bda2a346d1ca971332254c6d487a307e21fec59784e10e3135964cc8d110232070c0dd8dd3108a0fc41f98a8d0f963592377ca8b1b2604dc2db86ef1c1a2a444cc81370b6e385454a89530eee216c6d1804d0bf607740ac847f1b5b02dc6d64e15882e11fc68881b502313836545899910aa2a4454a87771856368e08b81b51b4538163d688591b511bbe5458d9301f204dc2db8999109e212c5498a91152a1ddc3778a8d1c0a1b4c1068297053e090c0268a0b022a0e9c05e839516160cec5204e058fe61a8c2e18a8f0c72378e3e588448ddf04dc2db8a8b1522212c54a87771b26266437b86a10dde013408a81171c1a006c6f14d93826e16dc3978a8d1522364c23a82911bda374c54b4ded8f5a36a442b8dcf0eee2a526e9c9991096344454a81190eee070c6e787a31089364e39b8a930e5e2a343508a9101f204dc2db83cf04ce26644eb89971ba62a5c4258851152a2a243bb86d3041a24d4520833b07420e541c9824304a60a540268117033a2fb46c94dd395221cbc54681370f5a36a46dfc8571bcd36a66518a888ddf1a84369820d0b6e26646e782950f46090c42281c3023236a41aa80bd061e0fda09bca85026e2a34273872f0dde1ad46f78bb50e3e2904549824304b60cec1d08b5b872a03e470a46ef950a04dc54684e713b21bbc5ad85d30bae17a42f08dbf065a36c26dfc481090e10540dc81e096b72a1437789d9133204dc546872f16b62a5c54584e712a6374c1968a911b7e37b454a8deb0f461e9c7024de58d7a2a3a6e9c4e70e5e12042438dd30822105420981b50226078400d85e1047e173414b865504b6025a377ca85026e2a3427386ef065a379470acdb10bad38166188a8e9bcb1bbc23a832d150a04dc546872f09ce266407c8de5152636fc50583a71a22044c0dd83f10ff60ce438f8e0184860e526dfc99913b217a4026810f0a26025c2b885cc9acb0d4c16046ef95162a1409b8a8d0e5e139c4cc89d90dde374c6b28bb51c0236fc5484e0193b2105c42b8e030ff61c7c2eb825b1b6136fe54a885b0eee178440a85d507f21a4c23f4d6593b226645428137151a374c6b28dbf1521359620b8d6508fd37963978bb49ba71cbc27385e9009a0a74289825b0ba617340878571012d1bbe5458a85026e2a3439784e7133227644258a91152a1ddc3778dd31c0a1fec38c88350bad374e548884b1b7f2a543bb89991aca368e665847e8ddf1cbc27385e9009a0a7412d8bfb106a173209bca8504ce26644eb8951132e27644a981371b461b2439a8def176a2904549833b07421bbc5ad8a9718961204241831d065e2a443d687eb0fde1d942c18dbf141637244128a949b930e843d68dc7067620b422284431c01371e12886ad0e0136fe39a85e9009a07646df8514989727644a983f9082e10542098363152a01d410684c7102a1d9437a4b5b907e21046e48669009a2d6c1968c4a8ddf1cd45da89d912a6371c18e832f15221bbc54b87ad0fd61fbc2a08de1161f2a5c4eb899710b619e4415882d118a16240d78443161d1bbe548847d065a1cd44cc89d912a6212c6e98a950eca1da454786b717f620d459585d70ba2071c0b784df09e6008411486ee9b8f1cd46f78a4106762ed454983a11b8e38545488a97176a26644ec89531bca105c42b8e0308fe1fec5978dc1097a137c25483f30dd6175c3a886391c2f33945474de5952e1eb454a885b105618e467a847f03ae254c4cc85e11bca27641f785cf099e138c37f80970d520aec5474e1594161cd45da8a931bde29041d0833b079e26644eb899713b2254c413884b10a22a4454a8e1507f210542098df506c601d4121820d098e0e541c880fd17da1c0434f88150eca1bba5f6c7af0f62020c5f684469c2b380c23f87fb165e370425e84df07e61bac25482df0ea2152c3ce4dc78bd201340aa8157018a11f41b3820d053d368e542899913b22a2c6e38da31b92)) (q (ReplayFast.packedGroup 6 0x34bc54b88ef9052171c26786fd11dd34be4258c259bce2a42282c50515212d9603084b5110a23a649388e88a0b2a14148813707360ec4520847106760ef4133899913ae265c4a98505152e2fec6f3885715122a1c6188c251b622ebc54684e716b6175c1218d110e3e044c5b281bb0c152ebe60b8253175d30965428bfb04ce275c4cb82ef175e2a34273825b0e3e1c843fd8c24975f2ebc60e4c31950e26644ec89530eca1d9c5478c31056a2cc2618c3ef163a2cba5fdc7a30f5a1e9c5468a8f16fb139c618450587360ec4520833b04ce275c4a8884b10a22a5454487771b321e8c40a87eb0fd2101c202858700c2220c49588cb064611e617a82f307210a4609b839b077e0ec4520833b077a282c1e7872f05262a3454886a1052204041ca839308f22a5c60e87ad105616e43fc44798b6e1a844eb8997104e212c4288df5152a18046d38777099e36ea148ca910e5e2a3409b828b077e0ec4520847108f20ef4133899913ae265c4a98a8505222a242828a9710b6305c60e87ad04a6133c5438baf0eca1d9c5478b7d1b62175c6888113037634bc1f84baf8d422de436887eb0fd2087424683230b0a363a5bec9d912a61d943b38a8f16620aec1764505950a1cbc54686a1133227642828bfb0f461c041298d888a0b2a143978a8d0d420bbc6cb88450f46362438042919522214442b8a97152a30743d684cf1bbd04de2828def148236ac505839f06761cd414881371b6a2a4c5be8ca70392312c2414b7d84ce275c4cb89511b56282c09b8505052237bc520839f02020cec39a839504860a6c106836307f2120c0e4812b009621ec494888d07260bfc6de8a91065e0cb418e899913b22df454b8de5088a075c5d74b7d9b6a16dc4208b7d0d1e18026dec5051bde29046d58a0b073e04dc39a82910902121c1fc81c91b9e329c6da8a929b5b0fe41f74dab92a60a446d68a89009a14146f78a4106761cd409b899913b236d454983a11b7a0cb41978a911b5637340ec81d500ea025c263858d0a1e13942be8a8d107e2d0c54b4dcd89062ddc1fc80c506c936f62408dfb053d239e49588e69b5b01346d68dbc9b47105c4124c2b8e6e3022282ca8b052204dc4ec89531856282c0808da3063a0cb41978a911b9a2a4c1d38505151a1cbc6f98a971bca38146f58d7b152938163d187a7151e1af438d87190486133c1ca87f70b8914164cc89d90a0a383c54b883f108219747034dcd852230026d1c1371856282c08082910902121c1fc84110392290419d839f18022a4c1b18395194e08346e64c2b95160a4409b895318560c741968a911b5636f45448505151a1cbc6f98a970c7a368c672848316ee2a3c20884150d7a03d4701c3550ff937ce41f87a30f961fac6c9c767151d14166c98505152d364e4cc89d91b2621026d5c291009a04dc4cc89d912a603e46d58a971b5a36a46f287ad0e5e2a326d6c5fb03ba05646d68482985701345458291026e0f3c4eb899709020fe42088a41067630ac54983a106c6083414f82950e5e090c5468a91072a305c1c886a1020e2fb43804c2b8e6e30aa38ec7a31052171c267871c9ba707ec11f4b77809a053a5a2c41710b523860e486808ddf2a3454b8a910a0b2d0c54442918dde04dc13389d712a2265c282831d065a0cbc23e847515220a4454587351bde290419d8df31ba62a4c1d088e1152e2d1450581011bca0e5442b8243152a3724546871b0f461fac3f7877d161d2d166f78a4115260e846de8b4491c304dc377850505222a2c196832f08ea37cc6e98a930b6e37bc52083a106762a4423e831d079e275c4a88997104e212c4288a9515122d14505860102020e541c982ff16fa329c0e781cd088e236c470892b1222220c44a8b7701061fac2b087f096fb090c4138df30e6a0f3c4cc89d7132e254c14d822916fa2a3438f871b09c21f2c5978dec96fb37d43f78da70b062df26facbed0dfa06bc2e34b4594820cec39a899913b2254c026814f018a0d9c106829b1bc209945a2801d097a138407a850f0e3201c42b985929bc3080c10083ee9ba72a4423e884f10b2359454b8a891416374c6f04df38ff61adc35d8ded85820fba6f0c73516862a3435a871b0f46328a5a1c7ad19450a462828a91065a0c7409b82911bc2282c0808b43152e36fc6f2cda90f5a1e9c5468a8f0d7a37b26f0c1370dde14141488de515220cbc196831d13b2254c6de8b431bc2216a5a2cb2f168a00826f6ca890c7a36a42e387a31bd3133c38c4de5952211f44278859152e2a247028a8d1aca282c6e98ca30f461e9c6f2871a9ba704041218277126a290419d8d9d873e0e526b2c04d0bfe055a148c50515220cb418e81370e5e0a445468d65168726644ec884b152a1ddc3f587a31685364e59b8a868a0b04dc28287351bde290419d8d9d07f211dc6c9833b0e6a20342ff8a0b02020e7c700833b1bd1373e19d8df3053d36762828def14820cec39a86ef026e275c4a889d912a611fc0e48d9d15260e84653829f053a0834119824306c60d9c1ca81870202041450580d91b7a076444d8a8900ea249c29b888500c2101454a884b152e36ce31e86809b3b0cec39a880d0bfe282c080839f072a090c14e8047025523be3908a8c8a0b14141fc841711de2a526c9ca931b3a0d8c6fa820d04860a7c1ca804d15f7040450548ef9516) (q (ReplayFast.packedGroup 6 0xcc60538330866b029c19a4337814e0cda0efc0a503bd013e01f804e83cb02940f241e1814a07825b3c04516cd044e0208112822f010408b411580820452131c04304c5097e021825e8233010408c40f7805e03da199c0a706650906018824083c702940f1426180860982132c04304c9133601984cc847f00c411f423b806208ea11ec031047908e601882389b8302946e04c858a8e321263ac03318e937b6399880c9bd7089c11882c09bcb1adc3c586ec9bbf066c31b80730869376e02681569baf1e9c4164dbd8a5a1d826d8c58d0a19219e31e8830826f2a446d88137089a2a5c21b88670762290419d882d07361e9c54786bd0e5e375a433ca9110ce36f45448dbf1bb5377627787229bb704dc2268a97086e20b409b844d152e2a545498db1086e1e9c54786bd1bba290419d83a11bae1ca46ed4ddd952a37bc6edcd3515153716296875a9b7f1844543486790ce0efc6004867826e11a46e28a931b62113454b84371b7e1ca435a8def10ce290419d882d1baf1e8c6e6871a9b9f1c7c6e6c243072136fe5488dbd151236fc5454dbd952204dc2268a97086e36f44164dcb8a5a1af43e6875a9b7b36f46d84dc98d7a1c8a6dec137089a2a5c3d38a8f0d7a26644ec84490896025c21b8dbd0f4e2a3c3d18a8717c614b41f587629b8b21645448137089a2a5c2348db10e5a10dc5da8dbd97e62a126ddc52d0b0136463218d909b632a3409b844d152e2a443d68d269b570e7c59f4da584f6143a6cec5e10b99365e221882c9b1f01340ac486787360e84433488f84661bb2441cb5b0f7a020c447892b1106204c3ba877300c136263c5875b0a8e1baa68dc1bf07e1327616782cd06c5312e586882498630ad41f74bfb993a020a5d7c2df05812d6e2038816966f0c0c1808390965f1114595c643105d23be068840706c923ae66f87f7072921d643a8082911301844888888912f1fcc368488d8ed22052433cdef1481141619d81011b390a461a687fc84ff17ac4054137826e0ef450583b114820cec14882670736219c54b827f02020e4c1ca8243132e25444eb8443088a223454885051055223631e86450106224c4468921125222bc43d804b025204ac06881d28a0b14143d38a8d151e1cbc35e871c84ff2a4409b839b0762290419d8267077a282c1488867152e2cbc54288eb151a1cbc273889704fe3774477427f865a0cbc13f871f0ff61af43608dec91df276424288ef1b821fec1f987190e3e0c4c1218b5a91d723ac5484b0f8d422a2a475ca85112e099c09b839b077e2a4c1de8a0b076229041488867152e0cec4cc89d712a2265c4a98dc7165e23ac2f08b2b166e371437f8a8b0d561aa439a882d151e0e3c6e58b0f152a07246e4831d090923ae5058867152e2a1419d88eb1b792cbe1fc8417152a20543bb8a8b0e6a312a475c2531416219c54b8a89150e371c4cc89d712a2265c4ec895311d62a2c6328a951b9220b418e838f090a23bc0e48b2f09162c3a475c9d712a2265c3508c1d175e23ac6188a94966f133c6ed882a91d71ddc40a86d1080a12344754b2b974636aa44bc267026e0e6c1de8a0b076229041488867152e1414546872f17f5219e19d8d1b112e04041ca886707252c3e09581270096031c43e886b90d60032477ce09090923ae3f587e9064614fc46784b511bb24444754867820226644eb8951132e276441f88410c72337c2e3859b0b3a2a1c59b87d7151a371c26b800d169e219c0d18929025621ec02548979bae2a12148c1370762290419d83bf077a282c1cd826713ae265c1488a8b0e6a225c080839507260bfc46e8a97088a23bc4158da90c8a215c0418a91152a22346d889290efe1df44648b0f06461fba477c2430f4623ba46ec13707360efc54983b114820cec1de8a0b112e04041c983950b6e0a4454583cf109621445488a951512180446e8b2a994f068c3404c2f818e02d2595c33b02020e4c1ca82ff04862a2c39a826716562a3435a871b0f9637c46c44b2b867604041c9839505fe2a2c39a826713ae25444cb8dc71b4e133c26a84d71656337c2ce8b4f0346329c6d286829657209c4eb89510c7e111c6c488db1256365a46eca91104e090c39a89d7132e1e8c6fa8c2f1519225e09b83bf077a282c1d88a4107360a445458735150a363c19d826716562a3446e8a91152e2a14545833b1332275c4cb89531b76215c5448dbd04a6372c5478ce51ade1aa432186410dfe020c24b889709b2238c47b4dcb8d6e1e246fc8bc49b7b0e5438280f9099e30a44154dbb952e2a4c6e3833b13ae25444cb8a951b9220b417a8db10efe365c191892b119536c64098a949b570e546ccc7050bab03e426785d491bb212c4288a91152a23745444b2b8e6a139c35a871f0486096c5ad48dd867626644eb8951132e27646e388dd04a636646c4877f0ed22a3c595819d1b2e24ac44788cb01060c8c2c287ee9b2f1dfc6ff4d8993ae25446c448dd9b8e209c1e78951132e0e5438083910e0a06ac07d86ab099e0034437892716b6237417784469b1f372c54b8bfb97f62a42697ca8d0a0b1eb45484291826e0e6c1d88a4106760ef4505826705221414080839507260bfc6978d8f152e36a442b8c249b1f275c4a8884b10a22a4454a8a890eee36263f587e9102a161c2038405164b0c8c0308b25119534be12181010f46) (ReplayFast.packedGroup 6 0x3a7653b872514f102be52280af1d393b364a789d514f620943158b0c9d3b256c4f08ab715623a5c53940af94563a740578e729d9735545574ec98bba201a5eac9eb13562ca22cfc32504e902be2cf8aad0436338c351833d0ff21b542488bd506ce02bc7644bd587362f545734ec984361a8c36a802b0da61dc43b7833d1a2a32ec2ee83fd136e27dc442886f054e3b1e12281f68b3f0cf42d085b707562ab44ac89df0d46086c3fc86d30daa0d8c1b380af0ede1dc424883fd0b3e322a762c21b1a2b1b5468a83669d3b3a7431c8e731572256c4f08ab718d62ac46aa8aaf0f6e2c22761c1d10d093b06125824716013afe2c1867c9d7b07345fd88e49d7735545d48c110afe070c3394eb98de21bac75bc2e904713ad61fd821706c53ace398880698d735f43ca86b7104a0b9c16e86f30eba1d84261857918d53ab635b87890eb620942a48eac9d630f045394eaf8d6e1e2441286eb0aa63ab60cd862e9d570f044074ea9887a0e4a753c6b50e4a1c62752c4c309513a8e35a86ea9d430c7c3f74e9f888210fc5944e9d9c6e2ae2744c5f71d113a6e39588069d33028404e86829d2f18ac3148e95961a2e7c4124e938d421a8c53187cb14c933fe4f08cfe9d2325644cf89df14562ad410d83ab1cf53a3e25b800d11d93a1e24c855d0b4e1694067853f1d0d3a3635086a3155e1f2c5584e8b867a1fe2744c3c110153a1e25b88e51b162c7c35684da9d0b227c4484e838a92154c2544e8183a239fe43b88ae9cfb00f42b184db001a23da73dc33d0ff20d9c65d86a50d4e035c06783fb163e322c73cc4b30b4939de35087f89ceb2974739cab91cda38da738ca25075628fa737c3a507422882736cab9155618f454c4e6b86860e42734c2af0ebd399e2b8857b0a25399615e8d9e9cc7161c2c28b289cc3170c0808a169cbf03bc212837c9cbb04042e34e5b874e0e945014e598372078272bc25d0e4539565348e3715dd394e04a85771ca31d8c4ce82be9c9f15ec2bb84a89c9b011402085d29c97070c08b4e498af613c2135c6a904d5391e71b8a569c833904572876d15a539165728aeb15ba390e3d2873e9c832b9471c8ad29c7f32e471ec76d0da138ee49589171c731a8c3684e1d9c3a2b7c3b68acc9ad300c46b44e37887a20ba71acad31476331c56e4e338afe1f84718c0910ce938be3628671869e1ff2336c671012619b2716c08f011619d2715c6c30ff938a625d850c9c4f070c08c4e258d7e1c625b0cb61157d388e1a787fd03fe0dea710c37d07060d3c11d4e1f848a0e5270ec7690eee2b2a70dc00f00220d5a70cc101141d385e00f82070a621d8a70ac6c30d8a0082707c1990b6926f633b86151379383619882e505b21d7225fc49f097e374a4dcc01b06a226e2704cd3b10261ddc5244e078e3613ec3914e0580e205da6ffc031005e0e0a6fdc04500861c8a6fcc7f90e0637d62de83949ba71d6c4ce87a098db1d74379899983f626624e0c21b170526f63018619133a01d24dcc0e7136b0dfc1be82e7047526c62f989ad8e5620324d4c52f095126962f989a18e6220324cec75b05be1d8a4ccc2db0471265610c8b789323215c636402192de00824c6c957132126264a9898c930b253c4c4497792ee26124c0c95f130125fe4b9897e925f25ec497492b92d624aa494c9471251249e49f89269243259c490491792c6245a48ac943122924464a589109213256c48440979276025a47fc93b11fd23ee49c88fa807f00b401f4035926200d2471c02311c524ce0188dd2809f00b4027404981360122025c09b0095012601b8048809700dc02540979266025a00cc019012d005e00b8096802b005404b4021936a00824c8c99d004126364cc8020931326540104985937a00824c0c9a5004125fe4dc8020925f2704010492b93620082494c98d0041249e4c28020924326b401049179352008248ac989004124464c880209213268401048ff9302008247dc97f0041023604680208117022c0104045808a0082021c043004100fe01f8020806b00d401048e3925e0082047c08f00410106020802080c3238c030400d91c60032468c8e311a1020e488808291eb244447f48c3922223d2443c921110d21de490887690e72484439488b924e222a437c92710dd22d649388b4913f249c44f489b924e226a43fc92710fd1ace49586b2918324ac47d48b99256230a459c92b1165167e494859e912b24a44604893925222e2359c9150d65222e48b86b28b3f24242cf4083912a020a443c893010501864458060910b22140304877910e0182006c877001921ce439800c90df21bc0064b6f8d8a2dba5f6c7ad17d92d4e01c8b52969f00ec5a74cd38182334a6b0c0191ac131a60228c689b131adc6c44c2b878630aa090c733024135961e18d6497d70d345f54b71808a2dc2084c03902110c9604f8324864f027c19341d1813a07420e9c09d03a5036601380d88647027c191421f8052087a111c02904450886014822084ab00ec12a44d9807a136226dc03d09b512de01584b6896b00ac25a4589814216225b5c6c116d5012601280488b1702842c5404b804a012a6f9c7311769374e16d8dd29b4721546d14df1876a24d26f7c3b11bdd2e1e42a8b8698cf00cc6334c73808231ca278c04509e1164e054859281e300bc07840f3805e03ca07ac02f01e9))))) (q (q (q (ReplayFast.packedGroup 6 0x9c012800102513da626486f49ecf07446bc4f658e621bc27b1cd3b015d1cf639e82aa97e319145f84f5b8ad21702785c6451841167e3208f0a815f02bc2cf8a5514a610f47ad4f618d4629327adcf5b147d3d7e52787ad14953d7652687a7149d3d6e4e689471d2a293c6eb8a4c98c7318c4124f59860239aa7abcbfb15fe3d242d385a5096612c464580cd10d53d3e5f98a43105a1e8c1a18391049a090c7a78a4a9eab03e438644ad97f62bfc2568f539e92169a256c0d30192322c256886a9ea314644608afe9e9f139c391486d9e9a1fe436a834910d93d3635386a510d53c5631e8cec8b3f02bc2cf8ac5158e29d421e8f1510593cee0d683929e2b27944af8e951dd32b043d38abe8b3f3ba42cf8a3915e23c5479d8a1c9e9731f47a4c5970b3221aa7a3c6b70dd93d165fd889110de12b46454f3b81aa0ea44fd89bb067a0d9c21e88729e63080415f4f1594720e7451c897513f626ec08d8f0f087a09b2787ceb51e02083c4398f31088210fc4148f0e8b3f3ba42cf80ae989f035c0678c8b110a2c7c43f8247009209c22cfc33d0b3e28ec6278aef1e2a0ea45418f3b143d3d0e2ff8eb29e7709fc79d8f3f8b2a2aa278aca3b189e2bbc78a8aa90b2a0cf45418f3b940225ec632861d18be2b4c5868ae51e731a8c3fc4f15867a2a0c500897b18ca09fc5698a1f1977086c6854c4f940227fc4df897912f60eac79a8ad318ca2a0a2cfccbb0b3e313c7378a36989f0e742cf46d78bd2313a2cfc33d1e2a1b5c79c8bab1e023ad41b380d51e7e3c14784826d088210fc787864117f621ec45488c91916074434285870092167a787cf0f03a21a02136c33d06ce03540678eb51e022eac416882f0c86190479d8f2317f62bfc43d88a91192322c45281d102c61a141ee858703de0124192826c9e8321fc0244f3f867a2eac79e8f35006e00ec1384f3d8136027c13a4f3b85ee0c041374f398052086c10782171e023c147848f3110e620a4220843f1e163c8a784c93112fa31944d34873905e1904321882d1e02083c014833d10e53c1649c809918ca279a439cf2d10e6165c2d28e7b89261fe2439c87310de229c44881631e711b5e19e89c7139225044a1898718ca28bc78283671cf61fcc2d186d70eca317a782c9c91286319451789871282271c78482151e0a3cc279cc2fd07b93cde5fd8c8b096616aa798cf01105620b43218641087e3c8e5fd8891191612b4796886e9e2b289478a86430c8227544e98993129a2c244148f351e463cc279ac33d04363b8473d4f319e020cf441283f907b20f5c5cb8f2d8b32033c2d344ad8b2e12b42d24f29867a0d9406789b713ee3a161c98b371d0a0422792c5a50d3e3c7625586f29e2b0cf44178441087e27544e989931e021a0478781d11e2a3ca2787c8a917f63c2e462867c99773c2c1ce8f0b16123c9465d8e370c7218f478e836b067a0f3c787895704fe342c49f4f0f8c3a342c5868b310c361e8c79687a71542186c5988b0d1e1e285a78ec33d1e3932ee584836b1e163c9465d861d1e613cce2f38e9a9e63253c5868f1e997720941fc8cba9e4b083410d8f311e4a2094214836b166200cc4b186f50e4a25bc3d689669e63086c1b58f311e473c9c6318f270c3a3c8a798c21b041a29dc74e86ed14fa1ad4797c7ad14f13cb60358a191e1e2a8a795ca7b19ca29f2794c82507f231ea74ece9d0f5a29f2792cf271e4a27a43c489f50f4e27c2793c9630f1225ac3d3896e9e4b18746328f23961a3c8656687a715953c7e53d87a714f93c7641283f908520dac1b28b3101aa3c6e4ab893f04ff0f0413f4f198bfe3a6a78bc5e70a290c7e3f587e9063e398a78ac7650c3a253c5988b0d0f2a29ec53b8f138d463c4610d86d29e173c2c5844f0f8bd617442e6810f021a05dc3058575094614cc7268b0d1e1b1b14159875c9e172894782c943139228d43d38f049e13250c4e4821d145e31945124f078202280a782ce9514653c0619e83fd1ddb035c1b24ee9815e3bb47748f0115e13c0e00c801500853c0671b8eff8c7a18e419e8b0910522a9c51c8aed07562a541c8824d1aaa2b6a77ec12304e53ade37886eb03f23ada77dc6b70f1a1bca77cc7790b0e1fa277bc21b19c5339e67389f09deb086c65d4ef384361b62776c0af1dd22a5451c8af11c6e18e431e8aa716ea03e47764ef195d23bbe76d8ada9ddb0e7419e8ea89dd7185c54b4ee98c2e3ba45134b9785fa2e5a774c95313b23ba45458c6514dd3ba64a989d9043629bc5488ce3151e3a5630d861d1d2902be52280af15553b963938c609db31aac3568b009dab1e9c5844ead8e4a3a4655e87ad158102be0578ab89ce70c743f740af815e39cc5158ed51d5a190c3208a8712b2267c4ef8ab71d222ab476c8aff11222fec4548ee51dce31f42d285a701ae2c9c29f8ec29dcf0eac75ac33d1d693b9654389df133e25641d5833d0b2e1664437820f06ce32ec06b80d507f6074459386850b0e2aca756ca2b150e20ac7488aad156e1e8c7568ee3956233945594e9187561ffc19e821b1d223b861b38edf8fe6168c36a4ed5950e2ad476a8aad0bce201c3928aaf1dbb2acc76dc7ad16113b6621f882d0f461efc7568ab09daf083c10b8cc89dab0cf476a8a0f0bd63ac44054ed584360ea46854ed383f61bca768c5e71d653b3e2cb8599163d) (ReplayFast.packedGroup 6 0x18445588f83155d3f9e42b8aed15d20eac21e8bfd105a1e8c3d387ad0f6a2b8c56d86bd19760d845538f9d89ce3e74391436193f626ec3238891156e21fc0248fe704db2bfc45c88a51dce0eac19e85951e0207d43fc8881067a0d84067827102c607cc1364cbb875618e419e8fe9154e35543598a9519762b427f4cab719063f9e3068a949fb717845834fd98dfe1fcc2e0490b9e9e242c52a8a47149e3f6431c863d1fb6290a3ccc7990fe13f963da882c9fc73f4c7f0cfdd19163f7e3be88129fbb100c40b4fdb8bce17342738f349fb3242c71b8a549faf1dfc7eac3210fe13f4e2008fd18efe20527e7c2d510293f3620088149f971dd440a411f823e09ca7e3c7250dd93ed61a183931d0a3e362cc8f85815a169a7a7c90b14a239bc4858a4714aa28845278e37161220a43d387ad149a292c35e8f4e848f1ab412387009f071af43c487271f1a1d7279acedb14953ca63938f82921734ec004800b15e2242c78ec85515053b5e43f88849217002451d89ff137e25e457783ab1f6a2a5c4858f3515a5391633e81a50d09242e0048af11f6a3ca45638a3b15de2a5c7c28ee7067a002c40f8a3b15d60eac78e873b1c8a242c7e34e45875627fc4df897906ce39142d385ab0a863b5a78ec6c9147627fc4bc8ae50d6e3c7448587f90b4a124c25586f313321d743d18c4f1f87221447484b6989f161c2a187e89217035450f863913fe26fc4bc87f30b2a165c5548fc31216161c6278fca92172aa450f86390d0a06940e888a91216192c2b3856b0dfe3f2e56e8fc98bd22c1a7e1c20f1dae3b3c2c388a91f853c761b385ab041a3c727e3c7f90b4a1a7c35484ab15ba3f1639386ea9f871a140d281d09f831ac43fc4e4593fe26fc4bc8367041a16ac25585a70fe63b5c29d8ee51c893ca60048ac714762bbc54b8f291f0a3b9c1d5833d15d627fc4bc890f0d0219f42c38877115e07440d183929f7f1abc3fc4f299f0a0eac4ff89bf12f20cf406a836715d63ca463e4fbd815a04227ddc6a115b93ed60048af11d5b185c55c40099f2e002c0048fb5158a2b0421e882d0f4e2afc3d68abd0d7a1e8c1ff88150eca1ddc55d875d1d5a3e327dcc5890fd93ede2ff89a09f6b215453a4fb3919e3ec619187ee9f5f1cc43764fad875231ea7d5c59b0b813e5e69d8f969f530c843bf87ea9f4f1df43f44f9f813e1fba731c0a11cc53e5e004800b1f2e3e7a7d2c5eb10193e8e1e089ac9f4316542e04f9f9c6e18f45538ae9087a20b43d187a70f5a2b8c56d86bd0e5630427cbc8551f2d26b62ff89ac9f3b090c7354f9b9e921fe27ccc49909b53e5e53e843d105e2fcc41686390f5a29c453c8f958bce2c1a7c9c85514e53e462b785929f1f133c25440099a7600227c6c9990dd93e1e06b88809e533b5c2c3867c9dff06841c94e7f95c21a8c567490f8d0219f40d081d10b0e39fa004c009121e2b1430b8aaa9d971b143fe490f921e38da61ec24318793b0e0e88887115d2e5e0c580b901e1243e00485a11dfe18e4004843d105a185c7368ab30f5a3b2a439c24d1cd501f61268ad680130024561807d1c6d1ace3938c1083eb0cf41b283d907ae033c0d48b9680fb28b41d58a8913c625744d1833d1f0a3b9c7968ac1087a20b45fe87b51e763d1457f8887114a243c0b1864907ba16540fa87f8801338dc19e86430c8218f400489c71282261c51b8a271cde10f45848f2d1d0a39ac59b80d518fa2bfc1b381e91e9100263208643067a00241d4807d13ae265c5498ee7087a2c2464b83931cd62cdc07d824515fe2a4445288b90f4e058c136c2ab07b901f6787807d087a21cc584407d8c82190c7c3843f00f9002631e86410c860cf413689d7132e2a4c1d5843d16123a141c98e6b166e001c00480ad0166093457f8a9106ce1fe43d3821b0d6509b6787863d0c82190c1368971136e10f41ce8b091e520ff41fd8ae70f6a2fec73188a91d8509b619e843d04da00e401d839884db0eac5d6826c9f17083c1b34f4b8f121bca64bc33d07fa325a439cae70f6a3c3c03e86430c8226dc1d480d51e1e2bfc4b8833d06ce083c7a5407d81aa0ea43208643067a3e1c03e887306cd3e1e06a83a9067a3b9c5d68367041e12b401c803702513c3e050809d0d0909b61d58f0f04d93e161d58f008597100440a82cb07ad3d8e0d38d849d431ed47504f59888210fc57f4ea98f0626524e6c0f9073602be1a18ea880173d8c0578a550016290452389cd1c6d3bf6417843f0882205c409867d0b3e10042a08b28939b18f452186410c8618e44e5898b128a205c4098401080610f44168f850f863554525400b9442002c1d18a47139a28fc21e8a0514a22fcc13f8a42939b39bc0054923939a005400c80171251002e5108a471396262c4a288171026167c20084031f0e20b441786431eb2002c3da8a4e80172bfc5fd8083095a2c9c4648923000e002c3be87730a82150c19287c50d0a16ac7608efc9eb3204c2cf88170802100c7c3882f0c8620b44e5898b128a3d647c4c59f17f63dc445485411d853e1e4e5898b128a110421f8f8595fe2c9c3be8a4e9f071ad460f41a7834e02c40b14f8185ea09ca7bfc1af1efb18ec57f4f7b802e24527bcc4f50b993dde00b897e9eeb162c3414f73815a16742e14f71964e167c57f4f6f8d6e1bca7b6c7b715b13dae45781d08003)) (q (ReplayFast.packedGroup 6 0x202a78dc00f0022004c1b485e70e621cdc4058963122a086c78d503fa07e209278dc39b06d241044a985b706720d9c06a8f1b129d419e126826e9ad3004c008800f1ad21cc439b872b12c6417648a89210042415610d8bf49ecb1eb43f54d698ff635a44b183692082254c2f3880d1eca0354833893e9ecb004c008800f20aa2c6c48a43699eca258c1b4896e9ecb1fec01980311ec90da682e800f0022004c1b4898520db2164834c5f9100d41760078011002641744bb877720d224a40098011001e1cdc39589151a1e2482834c36920d221644a75069a0d60da42fc880aa0cb21044bd505d9fe60da275fc61112110da68348957001e0044009905d12ee41941b489670e562024654c855129d0da64af895306d23afc39889630d4232a2834c957001e0044009905d12ee41848344f91806600b403685111f221452834c953002600440079067124e41a41ab906b876a253a654c595195141a60098011001e0d3464189289d7f257c2ca8033005a17042678ebf0a1d419e1e0894ea0cb003c008801320ba418e4bb90618c2e242282fc6671211414e1268914a093199448443698026004400786390c7a25ec4848847162a2104829831906d211541f480970af2182a1b4c8471082412458a831908ae0da404981bd104a1f743a5860aa093113470d836920914176034806d102218dc82dc5f31a1141662269057909e210282ac3bf129d414e009806d0c7218f44bd883d10821f2c3ea87d70a66025c0de860aa0a31ddc010504f9e5a087410a80d7209b12cc2588b18a0971d943bb86f312c541261da8dfea08f1f34728503fa086253a1b4ce1b06d240fa822c1bd08ad410e008800f084e105c1ab50418bba342281fce1b1bfe109c4a7503d8372078a81dc21d198940e63c6878b00e940de12686ab072a04144375035877640ce076837ca0630fe41c0502f89aa135c580502d885a10bc03a4b7b904a10b42178b7a98732094376819b187140ae24e84f0a05318ec72e502787e20b741fb502597f20fd41888baea04708d437650218fea0d8a80fc53b096940764f28017002a260258bc215162d406e202878310294066353833f0ff1404e35087ad20261bfa80ac03d2029404e3d6882b0ace00f44169013035e1a843bb8bdf0fd22fec43c890311ee1b442b3848d0a7e136431e8588a02f17742e65015964e4012809c2ff182d40463fc839307221aac07d80fd169d403e1d98934a01b19a43ea8844a01721445ff50098376044a803c6bf0d8224aa802c567200706bc57f500187260bfc1ca4fff818e0d041b244cb8b6a066c2654ffd8e6a01342884b238d522c8a728c7fb1ca13fee00b8019008135ee0ee815892b718444f0895b1af53fe60f582c705553fde06a81289e830b8c19843619a760d82777c7770fd10d8648583611e8228e26dfc595144d0d86136890b1c6e0d84540861114e50d8642c836115d217e47778ad1043636fc55388590c720cf45ed827f101628741cd8367018a035454a85cd09ea16d26dfcab70c8a191c42c85f91dde2b4421e839d1b7d3fbe7fb8afe9b7f25d44fd89bb0c1a2a546df8fe515fd3bbe5d08eee86c30d842fc88590cee2c243d38fee9fef3d343fc4fef9fde18445584fef9fe63bd21b0c5f9073a0d84566821b1fdd3fd63db882c9fdf216440583c114320cf41b380d50c422a421b0c85906c13fa62ca8cde9f3f1ac44374f9d905633943d68ad49f072164759c5f91d6509b61368a3912163d063088a2a9deb189c7fb4ecd895603142d44dbf9d6a3c047f58b269977086c1384bdf81423e7a590c43f1fc91e4e3c98bde960f3cf410d89e690db21b4558896b18c921b67f486b70f1200c401986f28cef19dc7fa485d8c42254a1b0c96f13ea3194559426d90ba242c1368a811f3a3d0453f8f9d14fa25344e989931dce20bc4158ce50f461eb43d98a7b14f23e0c53b8ef507f20ff47668e9f1fd629ba136c85d121638dc436826d15da184455a426d8c72242c136843d105a2ff43d187a70f5a1ed45718adb0d7a32ec50e83610bf62c1c553426d87563b9c19e8bab121609b46df8f011fde3fe410d8feb1e7a0d9c59380d51dbe21f43fc80490d4a1a9c138803b16413fe63088aac9fef312c2148d7a9fdf242c31c8f090bc23fcc7f78ff5814a02a434e4ff38c22256a7f7c62713213c264ab89dd18ca2a626dfc3ab1b7e086c77a83f90c4227644a986271896338c5474dbf9fde1884545426d87560cf45d58dbf0b2a1fe4136821b1fd61a943538f3d16423c1601e80390b8909b66418f0504da3c244cf426d887a375c1364f059e0a277a136c6450c8e10f441687b504d93fc643d80489b7f18846df4fef9fde27644a98c65150d3fbe30b862712b627844c8486d95ce2ba41d5896d13660cf4773862115223fbc566821b06ce035476f80cf10da21f4465804904ea09c417983249fdf189c4b789f513213fb6030890696430cf475a8f0106ce2c846454feb89661de47794fe9973a10ac4c846b38d6a1aca7f3c617156521764858e371fce21747a08f9d875629fa7a0ca7d087a3d0441687a30f4e1eb453d8a7914e21af47ce4f41887a20b4322864714fa3fa421e87a70f6a29cc30b8a7f13a6264c537826d91223d041364fe994fa10f441687a30f4e1eb41d4833d1fd229cc30b8a6f01aa0d9c10d8a769fd3) (ReplayFast.packedGroup 6 0x250e843800f0022004c84b89771286008482989291a76244403680130022003c63c892b178a258c3bb881d12120fe4333866507de0aec04b4943928620fa84bd0871286425a84cc6ad0ff1425e008800f0026212c41f9049889e11448248096a10f250c843883ca12334ec49450878022003c0099087125242444224ca78c7e329a84ac1070b8542460098011001e212c4bb844d1a76252a843c06d005e00c41bf838120a61184421508590ee235c204505380da00bc018837f08e20e026d9c667108135a634f87f896571144428865d1081250e0098011001e250c2288d6910820084425897716561f2c63c896a9657004c008800f128611446b4884100420244049806d0fba2cac5e289629657004c008800f1b65250e3d18b2b0fa61f5c1868317210a004c0078011124225ac354802d006217b4380894320a60a62842cb2b0fae004c3e980110d8e01b43fe4b2b812e15fc2bc87d1165541ae036802f006241962138380965725ac0098011001e0084595884b18f225da595c069001e2cac0bb9063889a210270dc41107dd36ce4258d3512ed2cae0098011001e41aa49dc30d066123862208b2a86d30eb463d406d8672004c008800f06d223841c9893b20ca01b44c280f91b6626342eb90431c3625ea821c84b18d1386e036833900260044007836911c20e4c07c8db3131a175c01090910f5a421a6ffc4790fdd36ce6ff90650022004c007898520860ce41b488e1072603e41c8806d0042041c080893f210a386c4bd90631b6624fc0088013001e261449c8931005e00b40e48ec3029e09241de8942a0c71ecc32288309b6701b40088013001e2614832904306720da44708393020224fc8428e1b12f603e48318db312bd386e832884b1c362102831c02f005a07742fd81509bff37fc0c3906312a642544408956a12b0da4036833911c20e4c1c88dff030a061c831909501f2422284ac0130022003c4a980f906d2249c080812d0b4e26342eb90951262004c0088023001e139c025892110f609447675095849a421e27389669bff41940088013001e2614821833906d223841c980f9072201b48318953210e0d944a38dff07620ecc48a8927049a259c080898d2127139c2eb508781ae034c843509191c220b2847c8491079423629f8ce89a13061c44048e191c225ec832806d086e424c42048e1802600440079065088610f4222898512220d34494907100260044007836920ca00843fd8939126200cc018908d0f662bfc5fd88e112c63c9c37948e1802600440078d0900420ce449c8931004623847a6877b0ef21fe46458f4901ae08541b3508d80260044007906520860da401083390ff624e44988033004600c484686f3104a258c42b895f0b3e3be457f8bfb11c21dec83c80d7191542360098011001e20ac832904300421fec49c8931006600c43b2881f0fd2157c57f88e112c61bc45ce8ba392d6004c008800f1745422e3d9907f8c8220aa5d1d0530e4e09ac49048e19a120ce4498802320fd01b60098011001e419401087fb0c7223844bd8ce512562e8c40f806d18821d6a83fcf4d0ff21b4c10a8f48a07f12c45804ba38c7223844bd882f0026004400790650c720084470897b19ca24ac81f878912c61d946848339127224c40118443087a1114488834d12522e8c3d98aff11223d343fc86d30da2124410a886e974723845d1897aa07f40fc83248e191c21d9483f406d802601b4845507fa0fe253a845c5770c0614c283fd0652086417e425882486d341940098011001e0da44bf839b074226144a390431bfd238684588e11076253c8328e1b2086417c6ff48e1a116004c008800f0c72008441f87a30fd60c7483f895f130a238483290430909422e8499065801e004c0089090a09711344288f8d8ca22102684c0130022003c1b4897f1a120e6c1d08985128e37fc1fc904312ee412c40a4d09802600440079065020a03ec4c6893f1f1a26242ef8d089f1b3e3483250898bd21742832d06512be422c19c80130022003c1c9843720ca257c84489530b3242344bd843d12220d347968928a11b21045ff8639211942260098011001e41ca832c0130022003c19c9095072610dc84489891a12176c4ab859d0b8618e431e9064a113004c008800f0b32169c4c2908f2112410c4bb50538026004400787270e6a414c490508ba11625ec428894ea12b004c008800f211625ec84789772127212c4a7506380260044007908f20c5422e4a7908b12be004c008800f10ae42464bb908f9026412e0098011001e00843fd80330062412a845c369104e19e442d80130022003c8459070a11b170c4ab508b86d2209c33c885b10c6410c2cc85a72113033c0649087928e24fc842c3b31bfd420e2218b371059420615d875ca0ff004c008800f0ca2242283ecbfd10e9417e0098011001e20f441f81c5086e386c22783b3012e249c334905f12ad41ee36588128d9b1b342d446cb8ff21b2c2d2507986ce41de36785aaa0eb073c34250738c1a2422838d0611311386e2268e1aa0df07140df83f2a0d7182c484505f80260044007836912fe0ce408083a7072535a60098011001e417a1b4c369128e003c00880131ad237fc4c2842719ea25da78dc859180d35a61b4906b128d32a635286a7163d0da60078011002635a44bb8ca906d23c6c5e850418786))) (q (q (ReplayFast.packedGroup 6 0x1e4c2ab879b05d20e0c062906b028a03b4726898911022632835c1e10c4203ca7a8c00b084e23fc7e88c4b125641ac21b8021006a23ec471839b07620ecc48a8927104a1d943c98f51122e24bc226891106861a8c3fc86d30da21244735839304d2084412480fd01661fac43787a9112141ae2138481090a0ecc7e8800b01163afc0f0505b83221212824c19503c1400e0c781789a430e846904d73876235ca7f9c55f20053d460058f9712561d9447f803511f63f443c9891700421a8c3d387e91c762db439f8ce5105a231429f82fb091e06bc7a84fd18c3a24227dac7a30f5a37ec4904f97801623fc3c88f969f370df41c083b904753e5e59889089deb002c77a4f9183de09527c4c63d0cf92c5e25984b1162d3b962e285670b8526565bc89951dc93d2e07f85c3034a049a77ac8571de93c9e10c8ee584222c6276fc215067e0d9a6bdc5f91d35320635e87cf210131ee3e5883e985f404c0104ba390b6120a58dc72b0a1d25ee427880892e72154404496f8b2a17124b5c6ab0d5a21ba4b3c57f0eb5258e3e886651089257e0d181a5105d255e1a087f883e307c40f4836292a71adc7a5494f868e251e2cc87f892871a142af858a927f10741c0406d89621692005c00b129d00ce2ef85b48063159c37f402f86321172016c2bb08a60fda011c72d1019004e83e882e802321ac802400f9016201c39983c48017002c0078011002600b44bb802312e621546d180311be224a4019802f127e426c49385b5073e0cec03680130022003c4a980d51016201c3fe83bf0db624546af8962927f00440078013210e00440078013006237c44949097002600440078c8320e100b6008800f0026008c4b9802d20b62622016c02312e624fc4b1802d1f06257a016c011001e004c018800b004625cc6f88929005a249c49f89630cf2320c4c687310bce3e42016c93f12c6008c4b985ff004625cc1e0800f005e00b40aa815903aa37cc08c493f8026004400789399a6a0082498c85902c317e440740d981aa2c6a011c00b00da00bc0188023128e10441c040978f4e2db2034c25f0e45008e005894312f6004c008800f00d22454011896301b225dc0198031012e3b944b340978066004c008800f00620934135809681b30cec0098011001e245401180d912c605843b2893082c3258c20b8161103e24c601980310dea1bcc35b8ba282c3258c0368b9d104a25ac7938741105a0a8464040d992c600cc018869f0fe61bcc378878912d635bc393896680470f3c06c802311a6086c1d0833b06ce0d8c0c3840d00be0b3c16b82751e223bcc35288e510f6012406a84b48047003c008801312ee086c1d0833b1262008c1b3836302c23c4435386a5163e033c8384161830e24e401182d7081a2364444877912dd036610d83a106760f3c49c802320360d9c1b184071136322c44288a311d2252c06c80d5018e058449f87f30daa124425a494b888a0e4c0d6882e91371e0440940d984360e8480d802306760d8c203893910261e04442889b06ce24c44a5895f12ae036405690011f11252e4a589579dbe1b2a4a5c0130022003c8398988927f0cec49880230ff240643528b1f01f630ba46bc4051fa1217622280fd072501a60348033002600440078031004234d44b18c79012f204c49587651edd01a6133800b128625ec0098011001e25dc0348097124d09b60c2858b0d09025e0078011002625dc1e7809712be41c41d0833b01aa31ec1b38c7d165e0b4c2cf826d10f6234c18281cf08190c16025812c84db24e449880231d9e2fec0f481eb088611e459b8304812f003c00880131fe625da035c40d10ee235a034c0130022003c1de8021128625ec136895f0016105c1d0833b00da24e40358069005e00b4011803110ba053c0aa81d5127e11ac196847d07e20fbc1608097173a05e42ac852d12c6252c14d872f12421a843d68c170dfe17d42f4895312ae18f426a8b5319d9252e18e8033005a004414082650d7a1f343ad87650fe2160c272850e927f0044005841700da00b40188295053e090c1c8843707de0c3c397826490bb0ef4136895f0016105c1d0833b00da00cc016800f006203e41c98395086e090c1f883ef052a06ec1838119012e21740e481390d0a160c271850c90bb00bc01685e902b109b60058417005e00b4007885703ba35ec241814f0bca112c08c400b9286252c824800b04da24fc4bd80130022003c4bf897720d624a41d0885d1f2e3fcc4af4f97887a24e44988bf311c220b45fe8fb490bb0044007801320d624a41d0897b087a0d0c017802d131221744af8f97077a0e4c07c81550bbe2fcc4ab426d80260044007897720e2003c008801312ee41ac0098011001e25fc494897b087a00cc018802110e23e6c136896712c61ca46304f9b81aa0e9c21e8343127224c401183671c6e20b45fe8393072207a40d68b3701f62bfc7a68f9a8017003c0088013209225dc484861712a64244008800f002641244bb906b10aa250c7f9894b10160efc005509d887a0d0c59f509b805e00b400783c104fe05640aa81d50231424684890978bfe24fa848c011001e004c835892918fa004c008800f0b2a421e2f3898c9af700bc0168d7aa093252c0098011001e4244036802f006233d41c049438026004400790872092250a230c37f08c20e02829c48f0a31) (ReplayFast.packedGroup 6 0x217c64c90f6a2c70e841b25161818e0d9a8afc3730ff9456e06d89e90eca1e248ad515d803603c28adc81313f945662f485149efb0224043808512463cb440989fd19d227d48ac8f7d1401456625580db13d219dc4f289e112fa019449b90a10c7a33945bd89f1096e1e2447286f322b22c7c0f382389efb204c4fe8089010e02144918f7d13a9456606d89e913c21cd43754f7d8cee279444080d719d2320c4e285951e5a036c4f4897d014e029404c89371096455c4e8833d0ff2124c8ac83f907f62e74244848513e20ef421b86b113ea2724735839310d609240838f7d121d456619e84ab01b627a44f08363041a1bc4379878913e21aa439389eca2af212c20b8c86a2ab03e478a515381aa0e7c1b25151873e342a8a7c6411841453639a829ea29708d48a4c3b106f5451e16982cf04dd4516393871aa287080c12f5141a25e097a89fc1f904bd44f6392880ca277213c744513983f608ea605cc0b0a19134e26986fe9b3711346cd5137857a1d7289ac3b70bea03b46c7513397f6135c8145131889a20fa897c2030ff944ae00d912aa25b23b44688322a25707e46b85129803e097a893c101224b0cec1ca51239096115a449c2551126232419151218d4e07a4369511fa19a1f2288ec8ed0969446e3e1882d05fe4432479c5850f661fa206dc8f30d92036a46ec8dd119d446635086d0a22f0cec6d551159d12301c0785113803a03c2479c8f313f9225e44b85a4a2230cec685510f8a821a12886c6a10e01442e0fc823aa2131dec6455107853e0a740fc823e991f02ec3fe44bf898612fa646c7e10eb919de33b8c8d13b119de64785fb0ced351641781ab0b8519de33b8a01123a217a658c15902ae02dc07a46779a8a323c2fd8676991f323c4fe885f0b2a27142d281010b8a12342d380d3013224dc40b88130a860b5c0308cb111da0d1483d84b6a20b16243f851038f6a365a880c77f102a43fe16787ea9eb715ac7ad50fd81e60e0287dc55f0ad61fa287cc1cd0d01322625284f093c3278464480db13f9278642f86b50d7202242db84f113c202a4051850f0956132487bcce913b127864fa86b513da1aec35c88ff01561adc4f886c9191227f434f897d126e1e9437f885f13c2184426a861713ca27646748735189e12dc4e488e5048e2c7a644c8f313d21adc64489f0a1eb05d41fa50f3867a43c61ff8364a1df052c07b50ed84ca0a527f6c1831fda162a875c4a10999321e05380a5190d43a66f0825e9f17029405180851a59359e19f8f8a974f110c3da8830923b2e9c48e4d2d82ae056405b8118974f359c4f680a901461c9c5d385151a5a27626b3d0e90c7a27940428087011233fc30689d90b2a18444fe86450c8e25f404c89370b4a12ac6b385a71026205c0c3854305ae2c9c57f87c30e0a0bfc41650e990561eb44fa4f7580c22c9c4838aff12be3dd2873c6d50fea0d9a872c51320561452871c4f1094a128c3ad4d9b814e02946cd50e18f1613043ad857d0951437e13b847ea1bb10746fe50db8ece1cfa6fac7f71be943665368cd914c9435e00e80f2a1ab0af43b050cf86fe0dec0cb90cea1a70d341bd841b8832106c03a50d1869e1aec1bf837b0dda1bc40cb8555219f0bac03a50cd90f22492865c63d105617042b484daa193114c3e98844a18f0aec1f783190eb93f9617a8fe4a18b1cb45c650c387720eec02750c1809e143a85fc6bb0de542f62ab819b00e906260c48178a177107c41250b984b61c6a85bc4e10e3d42d62288840a167212c858c7d7089e20fa857c84f17b942b66aa8ba90386044a855c02b00521b62854c4e10089429e4a7834510dd4296030891b0f0930fe21e8b0907221e8c61f50a3938a005c00c8015124d42862c38f88a13f1e94526509b9f560e441c9824d020228527d5ca9f10e6296a5bdc48d1f55002e0058b7aa05b002c8164ffb80163fea3c9c00b0f2540e600590389897002c6254e9780163a5a61cc00b1871132e00584ca98c7002c6314e9580163a5262fc00b18bd3c0e0058f0298d7002c6354e6580163992046c00b011938b60058e2c937b002c4de408b8016022a020c00b0081023e005808e8087002c0214e4d80163932022c00b008937ee0058dfa9afb002c6be4d9f8016367a6b8c00b1ae11e7e005879e98cb002c6324991801626425cfc00b173d2cc60058b3080eb002c03a4b2d80162cb2586c00b1619425e43e804aa123066c843c18f07e52e2e3fd8b8aa09f413c44050818a9614ca83ecef9191541ce2fa8150a0d7002c83545478a8e14c2838c2e3066541ae2ee8e4c9fa3066431785b30b5e14327dac7a316113e5e16d82be9ea3002c7da4c2980163d444258857125e3e5c48889810082011461d8e37185226327cbcf971ea2212c4978021084e0d3449a837d00160d3404588ff033241ac4958fd1086e20b43d68b3512413f46005834d17d60fbc7e88178a0d7002c47f87a7105a10dc48483ef1fa30b6c5984f979ea2212c4978021084e0ecc2348fd11222002c1a68beb011623fc7cb818f02f20fbc59882db07013f460058043008a10f458488710f461e9c4908dc912553e5e0cc906101e53d460058427011a3d447cb83b106620b944124f9780163d44213808d11fe20947cb82e50aae0cc403a879b033208d41c14f518016109c7a8848911fe3f44625808b104a)) (q (ReplayFast.packedGroup 6 0x40b4625517f80c6215474a517d80c6132437586f11c1e155c1748074a2f715d42518530a2f3007c29582c0a2ef2c9c43580cd02ba02d25cac72f172945d61aa8353125145ce3eb88449d4b06ec75251718ed229328b7c2b50eb945a627185cc9ff707147fd515b809a143a8abc24d04a2087a0d4c1a907b945560ee869ca29b013430050f788a2113c49150e18222022a86dc1c101850a36031828d009d43563ab860aa14f10f41a18398a13f042c045503b921628f2817d013149d407e2ca8a430cc22912804c2590535401e2f185cca00b0b9c1f74ffb8c9e248a7f9c5950782337c5024e3d8d4638f27cbc49d18cd3e2e1a18a3c9efb15242994f4f94fa3cc669a8a769e4f299c5308a2320aa298a781ca610436288a766c1c108ad3b0e305818f02ed3b0603786369d6b299c3bb8a609d4b02f40bb4bd580c621045ea883c9d0f018c00a8ffa9cfb293c84f8a4a9caf043407a81589ca7385c305818f1c7f153c31b4e178ada15142c94d9b98ea182c6b8c18f0aa618da6a4c10f0ba1340e0cb843499cf19a4661c7d1107932fe3e9883e99330c643ee4c8780c6005c00c801512ed31b62788c578a22144c2a684cc987f1d943ad8e1c981f0c2c14e4bd583822d9a5c3c04d053d2d1618b806780c6019a599c343187d2c5e3f98e8686c3099c1b049f1904e27c2004c359001127a636189e88fb71cec71f47d98ee240ea318c7d9012a1f6a316c62d00e218c2487ce99121d28063fa90a686c3209c1b049fd80523c9a4fcc029162d27d601e902e93e30d641b04009904e00224f6c03b1d8127a628e90e093cb027476144bf894212fa4f0c7fb1c2d27764b28bd493b31a8c86d4495892a39f24eac57f1ca527463548cbe939302847f949c5807a40124bec6c11cad24de36290d4923b1f2c6e448ff891e407a42fc6b91d491c4e1878f308cef07ec7cb436b817a402206dc6bd200d02a6288856f0a29029e0318017002a006449040a580c6005c00a80191309028e62b808980c6005400c80171bf5021e07080c2810b018c6074067802e3c0a032ca9515e23c54553406380c60dac4fc406381b627a4032806700c6272439a808513b219dc8ad8c990f3902160448087010a02a449183a113aa018c4e480db13d21cd40448087010a02a449189e1014e028c052820d053e1bc41de84ab1ad62712052c089010e021405489230676029c052885f06ce0d8c4e280c507f20ef45bb8d4308fd10ce25586f480c7018c219871313f9217e0448087010a02a488889228e27204c3b280a904ce036c4f489e10dda340c3fe467781b627a44f08c1e8867018c64c8089010e02140548923075610cc3b289d901523df442f443381b627a44f090f70dd5026635485ec80c70224043826701b627a4393806314021f8442f80db13d219dc4f289f501522784657891d13e2140c8ad8c6c80c7018c06d89e90112021c04280a912460eac39389ed0cee279413387ff13aa25f405380a50146026449b83cb049a0cec1ca839101f210dc0d5843313fa212c8ab848513a20fe475a84391a420d9410780c5015a054483985e913b2277406b8f230b2a40bc31d85c08867036c4f489f50112021c04280a912460eac39389ed067609341ca83910356209c4be8099126e204c3bf84330efa2fb412385ed0e0a1aac5ad8061110a2c9c47b903711b613640408446886702240438085015234ec491406393aa1c4c06d89e913ea022404380850152248c1d5872713da25f405380a5014602640328063126e093419d8395072203e421b81ab08fe121c1fc884b06ca0d8c4fe8433018a02b410b820f10260f3c0a7877d17da27142f688ef0d562c62389c0db13d227d4054872713da19dc13387ff14023d3c3d689d11a4e19dc05380a508fe2d1424340a98e2627e405488ff01520e6c06d89e9014e028c11a914c91ff0e944e4471381520e6c06d89e90e6237cc4ee89d5170e45c2054c0db13d227540548b870e620ed44fe8df322d22772054c9f913ea1c4c4ea80a901b627a44fa88ff0e4e27b44f0808700ca277459987a30f4a27c48ad875d19861324379822f057e10446a48c869987277459987a313aa02a433b89e501b627a44fa88ff0e4e27b43d289f113c2456c3ae87b10f5e1cd44e4897d013224dc4ec8595049a330c1d989c519be040431f85c5072a224426a86f9214d330e06d89e913c2021c0328d9b057e081c1178d710de6140c7c54b3393aa02a406d89e911fe1c9c4f68735139225f404c8937048e09342f687050fea40dc26b8395072206ac0808891138a10e41d98d9b13a123fe06d89e90e4e27b44fa8a010f5a27e433b89e51666328c4ee40a993aa036c4f4867722de27740548a01123a339c26484bd13b245543008cc30b2a23fc1d9822f1d99339e33b89e522de277431e80db13d22784375915b19cd02a68b789d501b627a433b89e10152029c05280a300ca019c87b85150dd6456c3ce84271932212c30083b3091145c68b489fca1ef036c4f484c9095619dc031806721ee18da8aac9d913ba275433b89e5014a028c48e86010766037c8aa814ea2df16dc42f516d868635ba8b5c43d1cd545a6409876501b627a44f086eb22d213244ec4ecd81b627a44f086f11d9a0dfa8b4c0db13d227846abc8130eca355a6b8c01b045e35c28b3c0c50b5545961a987fca1ef) (q (ReplayFast.packedGroup 6 0x4bbe25592cea5db005401052eb9256245c65280209c7724ac48b876d1c754ba65798a7ea5cf083414a52e581724ae2971ca6b15c62a5456d8aa725c30d0c96fc5951add4a365498aa50b2a4a3244cd26111314b768098ae6886301c40398430a5b7200471152d995a62b946528aeaa59b38749668ad0a5af205453083ff14914b5615b820aa5a7114c22a8016a5a318e4967c82f1c814b36571876715d14b2e65c86d5254220c2964cad324ee2b92963c82f105a4a4c3d69296a58b0cec738836514f24b0c06a8b3d144d4b0e59e8a02a58329a452c8369140d4afe18c83110eb94af651d8aef14aa0eac51d8b3d15b94ade95b92bb921629b45308a632026299a95cc18b02ed4ade4858a6aa56b089c105512fa25e1c8a0c8c15502ae064407a52b38d521c02958cd3b14854abe548859515454ab654786a915194aae5748ae314722b6c954c7a5013146ae8d58a2ca4d749ac48592a794b6165452c4f798a063de2952caf115c609ac56d52a3812a024c22e5033876640ca720ce4115e13db67b68ae0a5432b2c3db8ac8a53f1b54568529d8daa2b4a94dc3b906f52ece5688adb14722ecc529529995e22a9c31e8ac4a4f749ec54e5297957a18f454f529594762b4c56e905514a94a4e5758aa30c7a2b02948caeb15ae09ac56f4cb999722b2c3548ac891332ba4571889915a14a3e131820aa5174a3c554526ba4d64a2c947882d17e62d82947cce9152d4a362d28a92a5171694548528984161cd4131527f95d62a8c560863d24fd4a1e552863d15854a1656f8a35159a3c4c5275283865e0bb2940d2750c7210dc4178e40a4ff20bc575527d95d22b8c6718ad0a4f718f455d527986f60e041db80f2a4ef1a8c36a527595d22b8c6528ad0a4e72a2c5478ca5152149c655d8ca5157d49be77b8a26a4db2a745518ca5154149ae2d28a84a4d30cec1c8526786762cf2932c33b1add498e54092619c3a204a808ca4f149a32945244f519ea21eb43d380db12413b6680887f908863b6292fcb4f0721497616b8b289677149c59d4c2f985e245a92dc1bb017a046292cc86b24af10e421d8afea4ab08d41d883829323189c4c85253839a1a040d6812aa4a3092c3dd8700a427005c909524f8eee1b4a49fc34d127d49368f88380a49712e42878545095147a603a91e723d149261139008a48f154c8f3524586961fe2921c7fd069e0d4402252418ff60dfa91fc6b50e321c8c394825ea47b04442eb523b8d7a1f2c608523984620e0a91bc8791226192a91ac18313c948ce0768032a4631ad4394871aa3f3139c8fc522f862a097a916cc750a1d489e3359226a4570434061522981be030a913c66900cd472635a91c8a44b1ad4393917ca4472d6c46b831ea4430ffc44651698bb645a290fc215163d48762da8e0f01e1486e39791bca11f196c8475219865a0a528dec7d52379485e2768044a42b2d1438f5213802a006449752118ae61432907c8b5110948362979188a41713b42779209802a0112903c019002a005c4c65205a376022438585d6a40710940f0520190ca21028ffc19901e50cce14e829b05c20cca8fec6c10d7e01028fdc2e1066147e63978720a3ef08bc1bf51f58faa1f5c74351f389c6173a8f8c351069e24ba8f7c55710aa47bc2428481032a0f0403a82df07e60fbc6e081b306aa18440bc51ef8aae0b9403a91eda1220c1c19851eb877e1204241832f032a01d2104c75f0eb6082415f51e981d20df28f3c425084601d28f2c5ff1865478e20f8c30a3c321245ff51df874e28228eec8250c5240b21edc3dd07b60d241a5840308022c628edc72b12e5476611486f0a3af215474b51d590b2202a8e9cbfb1fc14746027850c85730ae400b51cf8fae20fa8e6c3f5037a05e28e5c415082601d28e4c7270145471e210841f00e94716210879298ef20b45fe8c76a17b0fac8c1406380c642f2861c0632185434e03190d2a183018c86050d180c64342821c06320853bd60318ef48017018c005502d80c640b23c9c0630f2521b6031886ca073018c81c4c4b80c6312a74bc0631d2d30e60318c388997018c2654c6380c6318a74ac0631d29317e0318c5e98d7018c6354e6580c6399200bc063002d005603180148033018c00c4d7d80c635f26cfc0631b3d1e7e031879e98cb018c632499180c62642634c06318d12e7e0318b9e96e3018c5b8404f80c6013a5b3c06316cd01d60318074965b018c5964b0d80c62c328e1c2d72109400e1fa83ef037a400a8e0c5970b322d3a8dfc21d16f20b5c1b151bd89ca1c828ddc06300ce005400c8017008a1c828dcc68b0c5946de03186190c2a01d28dac37f044e01028d9c6b90d7625fa8d8c063205a20948d7c2e907013dde03180191eed46b60318d7d0f39433e031823520461bc42aa90cea357093455e441b80c6106a8d4c19b0861469e17582e90705469607483b31c41468e031872b0a1e142c2ff804ea343018c586875ca33f17342eb85e902252cc60318b30a33b018c20f8b309ef7018c00c8f7aa33715e48ccc60b0f72465e0c78ea4a32b02dc089519388a60fbc18988449a37071468d51918ff61c7c712918f862e097a8c6c6d50fe61a847a686a511e2432a8c5c0630c3e188c03a51898ec21d6c18982bea30f018c00b8015003224428c2c75b0ebe1b148c1c311057d4606031861b0c3a) (ReplayFast.packedGroup 6 0xfe496280bf01760f1c51f814f25194b1621b8119078e28fc0c8928da58a4a3299cc661253a4ce49c69342a67319941a78351011a4ce2230d35908c14e165479385152d4e3669d9387949e31e452653859fea2a329bac19903360e02230d18d099211829a8c09326a14d861a78dfaa5c3296c0808a06a4d7479c92a4461a31a1b9c36e8553086e12ac2818faf0a0e13d428087270e6a4b842308b310c2218749b0926b18ca2e7c236846905da4c8c1bd8311069e0b0a991c90b253b296493fd2a70b4949ae9638a8288c3154c21b845908c2066431b936108ce49fc8f3837b01764e12233c46708d21a72230c459086e49ac309936108c249fe991932088c349fc230526ba55611642a98437095618dc0c79375251a49ac94e927fa4fe4e161a7932ca6eb173c0e0860b08be0254642535594b22a5c4f88a40a5c3154c7d792e11662184430e937726ea4d5c22b92e5012a4d529bbc84b18c94dd69ab843703c6115c04a831106163214176860b07f240b40ad8ea5147e054419d83d925814cce2d28a6ea5c33ebc2e692e126ea4cca8aac85122a94dd69ab92e50c1632142bc809508ae4d1e428883ca667154c2e692e10c264ccc03a529d902e0fe41c0929ca6674d5c21b84ab25564ccc22b88510d3a119c0ee846307064d1c5528a51222e286a9a3d29d102d4cce188830b19ea0bb2970c553086e12ac31b928d0332063c0cd92ab102e4a741c0834f06a24c04305529d9cde3eac67492e107fe296293fc35108c1463693f918d038a180c997929d15fa4bbe2bf8018a53b49fc8c68603265e071494e91b71b7a12ac22f8617038a20ec33289bd002a321c34f9333122d4a762a98c6721d6007c4ea8018a31b4bbc93f84ab0a06141c9a3860d0b66185c8db84bb26ea463439b872b253a024c04881c1037a4cec786808b01860d4495b529d88b246dc22f83191e1a4ddc1e08e8908de34b28c6c60d0c2e46dc21b929d012602440e081bd270a022c05580c306a24e1c397890b1292263c5308a5b14be4bfc8c68a6ca6832b3c56c86a126814e1e9c3938b94d62b14553938998762bc29c3c813258e3ad47048aeaa70b3c343d187e10e5e38bc4858a5b14be328c536529d88b218348db843708be0c6418a830b257e3c3434f86bd26ee1ce41de929ca707245c49c89769b7b0acc00b86c51b794a7614a820d258e4a729bbd37708bd4dd693f9347097646dc30b85b30a02141c28192ef09ea4dd4228844f26fd4da600b9368a6ff4dfc3e89381802e4df29bfcdbb1e1a4df6643801526f324e448b5375a6ea1cdc3959379063220dc22b8ecd101606dc0de8151078a182c71787531aa6022a9bcd1b70c2e18643068f0d107a20049bc808b13724dee5408a3f1a763c9a9bcc1e308ae05649bbd2bf265e023408b87fb0c0e030a9bac6170c1a219441e831908ae06f4305875326e24dce6a98e2f01154dc6540936f94ae205c9b6c3ff147d4dae061808aa6d3321c00a80a70042356448b53679ce229fa9b2cb3d14454d4e5358adb10e628e2977c4f526a619849775353a4fe3de40e28603265e117a977c5030b994b268f3837ca4ff49fc31c93532592185c9775363902649d293fd2c90c1a13d430c85ad26a64d8430b84ab086e390493f882f24e349c431e926ca6c34d7c2e78c8503824d429afc5cf1d4a182a9a9d2c90c2e12ac9a981c51076199427a808526ba226271dcc870032005c00a8e3aa6bb1a7c3918cb8a6b3007424f9344a6a74b2430b84ab09ea4d4c9ac88990d3e32e43ea872f00d344bc034535b902e2a029acd357190a00549a25357812606f49aacc850c154d4e96486170c32183404a80910632113c642860b02ee20f4669872b10c94d065678aed1a562b9a964c553095631d427a8c6721d6007499f93412592182a9a8c09508bd4b2e42a827ea5934d440e2845f166218e418c83150e460c2c188843708b22e7c176820d25964b229a8c01f003a20e4412902d1a394d3e6748a8aa683154c8758c6709ea31d421b84ab26824b449a3534da69249d29a5ccb911314d269668812a68f31d4633801d268b4cfc3055343952a33a45535341803a4cfc30581c51076199404280190e46113c65c92cd1e9e1b44568533f831e06f40bb533d88360e0294ad29515d54cee39587e0a673005400c93379312198499acce913194cce82886d0a5bb2b3c5778aed25ba2b62998c3a714254cbe18c8e6923094cb64958021122a4aa4490532b94d22b845768ae724422942994d1e71a330d4468c5327a64629b45728a9714aa2b74554833d25bd4c8e9919325a5c2290a991c33b13e229949538d6f14c54b8651e8a4d14824b8452545eb8bae17342f5836aa63320bc536931915e1436653190d914454c86536834325794c7e3ef8088a6234c445354f5d9eba295298eca630f5a299a98dca6915de27c4528531995ca2bac9108a549f573eac514531795822af455f92a914594c568f38380a62729ac578931193e2294a49eca5b13e2290a000c00112794c3e532876914cd4c36572876915d54c2e25e808ca6134a9c52d8cdf140d4c1e4858a6c975b2eb44a4530594f63fd453c5303812a115a977c43725dd4c06642849f011d4bfe7818a3ca5fb4b1c72052fb8742295297cca6721e2293a97bce1d1036404297ac76d1e254bce5328a61194a299a978c72d00d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b141598760a7a3242c4158a6ca59f29c46518a749f170cec7c54e3da59e38f49e7c43d14d538f621e8a611c7a2992950d2a116114f3610d8a52a797185c63353c98cca199c71d53b3802a05da9cecdc109094cee3068c66a5df29dc6668a7a87bf4cec25e83dea5a34b443d687a715a94b4656b87b715bd11861da837c87bf118499d92ef26ae128424f83df0aa612ac39b872b273a4b449d9934aa787193c2c053b39b46107c22e93c725021ff2968c437166201d40b692d10c154e769e193b2a6770f7c99d86dd0dce3eba99dd3c90aa60f7c2308437095613d4266860d0c2e46dc28087370e560ad49ce92c30ff61b1499d86030c0e405c1fa841b17664b1c94a533b8ebe0c6499d857f185b30b4047539d88a6113422a939ca7930f7c39893c8a77f405c9df85d2a793154c1ef8461095613342d98617236e1cdc39593c9069a46341158cd0a7934b349dbc81317654a061a693b687bf0f7c25e9280a78f0c4418582eca723182c0c78636a50311841ef92ef09764a02977c4a1093e1d8495f8afd07d6182c0e292eea503140c28083df0942127424f846109564d5c9409391279218c493993c70892006432f8580a78f2cc420f8611278d4f269999272a7234e44939d27319d249b29e3c86310494e469c885cca50311841ef93570942127c255928127654f165458ce915394d3e966926d0da24d3a940d2812787114c3328018a767182c1f487fca6fb0e8452452fd856a1d82658cce915510f7e65884c9196218341ef861726fa216c8db85b30a06118421b84ab09ea141c39793b30896104c19793c325fa0ad496182ed0ff60a2c1fa848924b6055482453c3a36e104c30b934b056a4b0c36287fb21ea39329d9c6170c1a46dc93192c30d3e4ecc21b92c727832b4c5758d2b15e14ece8db93b3063239a430185cca773204c540537d9962132423093b9196246dc22584490c2e12ac39c934d1b9636f49be53bf8cbe3a1a9dcccb109924ee29dec45d26af07149ab53bb8ffa0d541a98e4ca773118465883df0c2e12ac39c934d0d7a320422e87fd06aa0d4c04552bd94aa0cec95e53b786a608f29b5c7fb0d8a4daa9d9c45d038207142e743df996213241ef53598cc24ccc5b3883ca67b0d541a9898487bf32c43068461089a186422a81e308a646dc30b85b30a06154c25584f50a0e140499983df26b24cf4397934b273b4e14052533da67a459411e535985b60b9c1a6823106fa0fd41e6925b20e50f7e22a844d08a646341ef933d0e5e4d2c15a8dbd04ca4e147438c8702a24d629c2c6650fa236ea9acc7fb0d3e0f2414a907107ea05d448b8d2b1c294cf63fd869f0e722cd444c43df88aa113422983df0e5e4d2c15a875d0fa202921efc44d08a60cd41ef53338cc217328c6c34d267932c628184610aa612ac63386dd0dce141c28087270e6a4634999861300ea32c4961d2bf056a1d743b0852d0fc132c63088613086e4d649da92ab1cde4e749c3881710264e14986882f0c72119c96181dd19614b0e2d5835b01aa4b0c50a533398ce154c255933327664afc9d493b70a5a1d841f5860aa76f4afc3f0875d07ce2f129d9d3b31662107c631886308da0f7e1ef87fca76710dc9da8e6f0c6e216c955806f033206540cd939d2766112407c833102a20f2c24453b595c228dc56c92a915cd4ece9c285a50fee0e4a9cec813260a4c32999c553069a4dd48698637001611a4431518d98ce1cd439386e70dba11842a984ab08a6113419a9319231a4ccc309807507be2f12999c453089a0cd49ce9333166246749d3c2b505d94cce22a844d08a618dc0b6860b0a5a4b4c00a920713121654999536794f64c8663c8a7c87bf0f9c1ef82eca31b114c2268335086e12ac148918d1662107c17683e70ff94c663308f78a31b4d9c95593330fee4abc63c8a79167a28ca230d18d0dba118495f93210e624c62990c01f273227540e28018a6334c64230918d0dba4afc990860d274e071422f53218a064c64230918d0dba4afc21b84ab09ea1c9c39a93a908be07042e7937326424d54674893ca76333a449e8aa8a753180c3ad857f0fc14e9e98c8461231a1b7495f84c90dba12ac28184f50e6a117c0e085cf26e64c8a98cc461231a1b74373939d1f5e4c629cec60310761d6a98cc461231a1b9c36e855309563de49cc939d0c26183428185010e4e1cd403a92bf086e4e9c9d4845126314ebe69d8a40a75b29a49d5cd3b14a14ea695f8dbd273e1ff29d3d37308ae45548f38467274b0dec1c1835101e54e762309399231a13249ce539f86ae35b45f08014a73b3de4230918d0dba1c9c39a939d273d4e8e6748988a73f4afc2a9939f08a24ddc31b818f0c1614b44919187274334ec643539f886e12ac98cca6f26ce4c629cec4370ffa38bc19c8351124225fc48a939b874a2cf29ccc01d0a5e4d12230d18d097a11829cbc85518c94e5651d8a551f5a287a9c9c61300e94e460e2865f010a006418c8722a63333a47d54461a31a1324230530fa71a40f6987881288c311840e2918d0dce1b742a985031f5e141c3938735207a4c64598845908be31945cf846d06220bb298cc639086e4d6498c538f8cbe005a9acc7fd069e0d449965339952a165455352c58c9a18dc9ba928d869e0d44726503d838a10dc25586610ca220e43fe93390c3a4ddc631800b207a) (ReplayFast.packedGroup 6 0x17b451754919c9a38b265accb50ec1523e49b860928ed382e1a98e0aa91b24840108c23125d0f8e1aa83e3011a3232a45c35507c624bc620875ca8ef0d4ca3b5489a7822a0aa43c17307ed52162bd857f0e45520e1a986c125aa097400b54818562082aa3fc35328f151f613e831aa79b4f3451c547b90a229fa789cad11472294c7898ae2a8f30234047808b263d51de15e83f6a8eb0d34208903282970e040a5837aa8e70234047808b26d151c688d8b28a8df4b5412b8c2ea8d32a246518a84a5ab4b5400b50fd869a104480790fca8b724dc04794118eb63eec3f04069a6324f2c034872b282138c604a8e30a82351a498c850500d21cdc95b945b282213140348737263214141da91e7137216cc8db8383045651b6046808f011630baa35d01314c151a698c933aa8cf519479a9460a8cb3bc45354f3593e23cd452754638f5a1c12a2fc5ed14411416034945f0e561412a2fc069108e185c4128c6716620b9c36e8fae8a0b01a4a0893190a0613d439b945b266634c489d839b076a517c56d8a39154e294c2828a1ca8bf517ca30cf27147914161268504a8bf38245668a351382293aa2dca81263212ac53c8a7d1ab229daa27c603108a4bdc3e98757289b0cd4176541198ce4c663988068a58b0e041bd83bb01e53e364268f8c80d301a436e86e70a064b1427a87270e6a4c64308861709565044983943726aa242c5118a630f5a16943f985eca823184430e8b310c2e154c255800b085a218ca26928d28220dec06283b301e602dc2e7865f0cc6180c00a8fbb289e4362a26d44d25394c6603492c509564c64a2d545d8f622feaa2dd3770c2e5032962c0690e4e4b12a2cc97728af0084a29cc79125550469469314a58b50449628ad915de2b9c3d693b1961229a2962d41100d2140c2a986e7095613d4264873527624b1498994530c72193498e54559846299aa29c5cf01f23e2c737937f28a6288c69b8a62a8a734ec79a8a54a58b140c2a992c51ef14ec69d8929d281a5136a2680c5289f16ac54b8a8d1db62a42a26d44f26294ec69d89354a82301a4a2684c9282151460ea83caa823154c37384ab0c6e4c6494e93431a7650449ba944f869e0d449d1898ca89b0f7c3288f790ca212ac420860d28972144a065449a6ce2a02a23cf2f105527b64f68702a88b295ca21c9f1147d51065508ce9151d50fe3d3943d8ed21faaa1dcb0914ad45268f39148a85b38dca168a64a8732bac5728add255228eaa1bca6713e2293aa1aca6513e22932a19c0bd008145c68b88a4ea8634a1c5774f3f9e7e2a5aa17c3f9111950b66728a66a8572e8c1478484a8530abca13c32b05d94f661a183a527b14f469fe882aa63b4c1c485931d27a1509631c8e4685730ae410549678a5a259aa11ca5f0c7a296a797cf2f14f9508636e87fc9c8f391c541541f86a22612a0eca9f19be2852730ce6115410b463f782d10fd1506e9b68a56a8332eac4a25417850211faa0ad2a9144d504e55f8b231579416e0cb905aa823290c6748a40a81f3a644f1540d94de33a4538540b890212141de8dc0a813205c95552c1a58228f2a03c6d50da21dec907d20f043d501665c8caaa80702244be8dfa80d34f2c0345401820a27d29ffcaa9152e3fa450f53e9816e01029e0d2d1105501a699d80689f771d6c189876088f72c24530406989564fa4397847b0c7201a49e08fbb27fb4fac3d693fb9c6e299a9f5ce3714c54f064158fba985f00546174fbb95a63eec9e04c2f990e029c00b8c2f242501a603493e90e5e13d423d86670a024e142558c6727d61fec8db86d926d14fae03493e908f613d4280938518ce131433393eb236e180c9fc939fa73e321a9fcc7d31cd1458e8b18a48a7d716cc9f591b6a7073564010447ba7d21cbc23d8d9b098a13d428185b3236e17349fc93eb069e0d449c153f9a73e4fde5748aa715b62b145a18af0a7eb2ba456d8af1279e21c29f9c22504154fc604887e088f701a49f4872f1b36140427a850707be12ac30c847b236d4fae1188381262a4d6e1fc935aa73f4dfc7048d3514c14dfe5338d3b149d1b663e982af0eb911ee9c288450fa611ec36287530c164ecc0b8808a88f72104432832f108a1f4c9c287fd26fe4fbc9cf808b017e030413281c708f60a5410686d9253e2b443508ada8db31b645308e0915991b6636a86d90d424faa9f7c32f040e089410182ed08e20a529cfc017273d4dfe9b9937ea7db1ddc40d53eb8eee2b5a9f4c06907be12ac39c84f527d24fac6f153e98e721af49f493e31aa64e0a9f5c6bd1b9631ec3338835123a1d741878088a7d34c4c4858eb514c24bfc36c52d7a59a49d436892d69c7b1f5c12d872280d312ac71e8068a7cf08c41bd53e5a02629f2938c32d0901390640d8a469c7b1cbc9a540698956140c27a80692676390493885cd0c7238f2938d2711c814f8e1a78b56a5ef15e464252f385ba0e02938ce3d24e24a4a034c4f50a0e140c39c83df09564ccc63386190b6646dc99d88990d3e1ff403487d70faa4f24642860b1ada0304045834f25e64bdc93a406991321a7c3fe87f3108a44bc41f935d00d218e46fd8865061e0c241a880bf047a4bcc176847720e649b49c693e199be28729efc90b14ad4f762428481076641229edc5d3016e39329ecc43d16794f5e36282b90eb94f561a880c2a7a7)) (q (ReplayFast.packedGroup 6 0x3dec9a180a6960b2c14047540d80d21bca387c9990e1e08e28f4c3b323d14f4e0e093d29eef00547bb53d38332030a9d1d0910c6d4e4e3079392a00b401411c4fcb880a3f2a9c2d1c3102d4d3e1a6801b02ea039c9788615046e46329a5d027236d0c965fd88c906494d0e66c892aa66b05d41f84ec180e63b02991ca2d19b22afa978c60b0a92106c975cbf907ea0c44160529d869a1ff4940c6b90d76261271dc2e708691c3e17383f28dbb1ae435d80408b030ed44da406986521cac03443df8fbe4bc2034c329266a0f7c25585811bc601a430b86dd1ef249ca034c3df06524cd42c08de3108a4bdc3ea870f22e64a0471d8069233212ec25594ba9c7712ac30581731c754a061ef8329266a16046f1884525ee1f54387917309564a040349199098652ea940c5531a8e4324305942102e60d4c875d457190d432600c81730c15160619492810c2e154c864872f0c2243ac034849d0c3a4cd424f860b1d4a00740bb8bbf0366128459883df095649cc9918b1d001640b416c886308fe0e6c2c0928aa1934324875d2810c2e2cc499a855309561b7427a8c7521d64bf428185cd24e54a0699a86dd09ea4a04034801d093e182c0c78ea502ee2efc25d84ab2686527469a93c4a50313d499a83df253a16b48db85cd25d6127c303902729921fec94052eba53a0ca499a86dd236e12ac30581752696128435e86c125d54d2e97e934ca53b1b742a984f5266a12ac63a90eb0a0617346cd93430c2601d497e9348a5030ad4a4546dd8e4e0ca22c0cb3325390f962e685e51ac10ca699a83e506523de4940948d19690ca61f286dd0aa613349408b310a0613d42558329266649cc58e82dd104a212ca06432987ca1b7463a8553099a4cd4940860b0c3a007428190eb09ea12ac194935f02ee024ca08927286530f9436e8c750aa6133499a92810c162cc428090eb09ea0f7c20f92fd02e61ce4318858100320ca4a3e528187ca1b742a984cd003a140c2808c7509ea4cd41ef84ab1b36182c309934f25024d2c0bb81b328961a729a7c55307ca1b7426693351b36184c63a860b003a140c87584f509564d2c0bb935f0126504465c934ea697154c1f286dd21d631d499a8d9b0c2601d497e8cb90956226298cc48305c6121a86ac43d15051b7636e90c9897a4c6265ac4ab28192ece5148a9f01322a8236eccb50dce1b741ef8bb316624ddc20f87352192513c97e50c987be2ecc59893352992181c65a84bd266a0f7c305817528420d4c422808f011a1f725d9ccb50dba0f9499a855307be12ac28184f50a0212f499994bb270a2ecc31b816d212243544224bb3a192184c03a92fd0c0e52f4813835517654a065ff8695266532d63988cb4a0bb106c1a692c4996b1b9c36e83e5266a154c1ef905d16621874308841f18c6218ca1384f50a0212f41f18631250212f42558d471ef232d282ec3e5266a154c1ef84ab20ba01d40b6819b21220fc41a983550c164c04297852d0576140c7268bb381162eca82ec6dd266a0f7c27a8501097a0f8c318905d2503160430394c8a0bb0f7c36e84bd07c601bc1f286e7266a154c2558d471ef24d0c9b39427196b2ecc0b994bd01152ece00b93a3240d14161268a2687cb5334282934b266a154ca6784f5299a0f7c420884f0c2e46dc2d984ab2946140425d873720ba05d43038cb5259a0f943fe86c705620fbc1fc881d17650f96940835307ca0fb4046944c996b05cc0ba90c9270a32d49e98f7b190e029c4918e1520aa245a82ed4bd204e45d41aa8bb320ba245aa68c23106fd533e398934aa94746341a682db29454d2e30b93350aa60f7c25594cd099212ec034934b0c2e46dca6787fb0d8a409c0ba9472a99f183430b91b7056a4bf430394bf2401533630b83df0956132425d8069299a4d2a9f9c25727e5533630b91b707c61fec362902702ea51b21f1d2fd056a181c29694bd204e0f8c1f954cb808a01042e754c98c1652f481383552601522e30691b70ec2181ca5e902707e60d54a45898d130218f449754c78c7a384aa62ca3515ae093494854bfa3960fca282c4bb0a09523642a8c5ea66f1214400847ea66b523499b866107be1814a5f8b31266a52e45ae84ab097a18e4a5454c386260c3c39154c1a7822baaa47c6650cce473c00c5337a66e5234255948e96bb107c5ae54bfa91a4cd425584bd269952ee9a1949d18f25102a47d273097a4cd2a46d3350942180c57e89671f761e8ca5c80190cce4cdc31c84ab10564a2a99bc4bb266b18141ef84ab00d2140ca47933727962cc430b9421297a0d544c48e4d26694cde2a98639095652ec26694210e4e0d541a99337291952ee3028503236e1834a5e902706aa12ac26494baa97b0d4c15883f6a97702349e49490a91f0f7c03485030c0612aca4794bb0ff60d543b08e4d056a26348db93a2a97718141fb9421056a46dc63354b98cbe198c00c53bf8bba4efaa5bc57f0fbd52d63278653003152ce1a68411076a52b2a58ca79295f29dc9f28a80a95b0fbc1838480a84f472ca138074a22b416c88a54ab993e282aa54d42d25b1529e196847f050a0c6aa52ca410436289aa51c41b07dd528625c8074a93f104ca13549d952233a45515427855a509aa4dca7114de3fa450454998032098418d547d855a51f41765497874a2892a4aca4f15462a446418a18a927) (ReplayFast.packedGroup 6 0x550600d80f2aa7f0ec41188294aa7b3414701553b9662180c3029539883e0ad497e87fb07e954de1ae85a8aa6b2c2452c55338f061b4c1698814aa63472ca7b522b81c248aaa97c253221954b62d585a501ae3322a95c2b521ea54744bf5529883208c41a6837aaa4f1e0c7e655259052445aa91c1af10e954860478532a41b007c361920ca1db5474a1483b121d9547e52f8d3b148d547611282b305d9546e8868a78aa330ef40ee8488aa2f1b0c297899ca89b2d6ca3850db86aa513486d8014aa2b08c4176551382ea0d54a268be307ee544633182bb0029399636283531cc9543e49b8e0b0a4e472aa86c3552899542e3e084d70dfd515e361852f28ad542671b8a5eaa0f125ca80c3890ff13fb62d2867d0a7e54047f65505802e245aa81c0151ef554063e094ff8aba1bfa7f6cb310b4e1a0433e82c51fd953f6340867d12be2fec481858b0966150436854fb9206162aa7cc41b069a53de1f883ef02da53da136c6410c862fec7b88817120609b24d4c6c3135153de15a8074a9eb00f401d8702a9e71a84a71911b176e20a40d7910d0dfe00ec2b394f1a9da21d26cbc7c31b2d344e2a18812865312ac6898328a2730b6c89c54ef99da0e2c66753859026360477e9384a9db191c57f94e9164d53ae3218f56a9d3342440b54e389661e0436845658aca414a24bc5670b72125c26c544593a2159c13587d919823fd40d782ff202a2bfc06b8edf1e92341aa1cc8e709692e4e1d58b4a92cf137c02246db97261b6c372944518ca215ca1c86b70f12259c3798f6f29ce4c1aa1ccb930e6a50e2a22ca8317271b6c3728b9329c61adc3c486f3288a539c5348a7f1dea3dbc48554458dca1b6ca7187890d6e1bcca2294e784662cc2a22c6e50db6538c3c486b70de653345c994451ede3bd410687890d6e26647378f8b0eba1d843d1852d0fc22cc430b82ef058a08b4a1b9355011a242c0558949131e273c5318a3d1446297c6e38d2106ce093459e8187072a06ac8458f44a88b539ca2282e70f121adc117902d0a4e4622a73cc6329cb18444314ef187363bc472d54e397261cd4a6d54e19612299a5c9c6db12ce18743c949cd946617b456a46db939a2bc436d8a6d0dca2a0c5c9948b0d6e538411a86f30f1640e40cc926aa9c32bbc52a92fb16952e4e36d89cd14da0d0c5778af115d62b744df897913fe28ec1d28b3d087610e47e98b930f5e474a5c9cadd049a0e945368343072a2cf421c843b12f227fc2f68dc70e0a1aac2678b9328022aa25c9c0f915d629b44df897913fe3f8c58f80fb1726287aa6fc64d0bc2173aa69c60b031e40e24e6c9cd15b22b9c3d686db27612e4e2f485d2939b534c36d86e50e6a27345c94ef181d20e0a4e6d4db1de22c249fe88290f4634a44e64b63946a4e6c56b49cd86861adca6686f30eba1d6c5b18237045e0a8433b852707f20f74046807502b60d4407180c3139a0df2a6ec6ab0dfd2e4e5318a6714462c5c3d685ed0fea2e4aa6dd2d1299e535aa6cc3a5146a1da451954d794c6288c04c8a64a9a71b6c39a94d2a9ab175c27d85d0a9a750dc7c58e6f1e6a2e4e4c789cf14c6288c3d685ed049a440c4a5882b0d560e5438285bf0ace2e4a5a5c81b17061d945a554cfa5a22c22a4ec3a1148150261a1939a96c70f5c41682a116c547b60d691ec9f031ab481b424b84963e0295ecb4b06cd47b60d2812a962f0e9451146e58dc60ca236dc9670dca1b6c81c8b17069a4dd258bc9670db640e43c686c90e6a1d940cd86192726216c9dc8b17257a10dc8f69408962f204c4ba89bb15b628e45298ae9152a1eb412685ed0fd22c5c3825343a5a220b236dc9670dc61b6ca2487352685526620982df07dd4d0e318943928424b449a1947d8aae1e729a1c07308260b9416f83ef297e0d4c0b99342a813120424281d907954cd619d92de97470fa4294860a92cf01a44b38ba30d6e53341f1cb310d6e4b0c1f14ba38e6a50e439a8ba312ce2cc420f92d11a4e1fec99a944a97471cd44b380690de62e8c1168b3097471bcc7b7899925a218c411c82e718c643d4308886328fa266411c82e721ea2c145d1844b089200629e9c35307ee0c6c0b98016a1eb0d5487a4f6f846e2cc25d1c23905c2266438781732931259e03494090d6e3dbc5d194cd125e259c9e94f6f8d6e0d4c49b82bd293a149c296875d045a01d43f0816d257e51da5d1d4091ab6502435b8ba312cf259c3019410974701a4a048f6f0d6e53349e9945b1746149c29682bd045a1d7403a87e1257e42429e9c35502ea513430592c3257e149c296807527a600525d1c069299a023c046945b124200843f085270f5a1d7441682b5133210dc03a93930516066c0ca8ba31309533629784a90eb615f4a08549d926e0af4105852d0eba0c5c3f05409a812522e578942795ca31e45755409a812522ca13834d25a21cd44168437289a512aa45c29128114bc61a6817525e151f648a8921013224aaa2bc4df0951502639a9408a89f2b8c6918ae8a8134b44a1094090ff6512ca13944d82ea409c1f8860b236e4e4c0cd85490c6d512e35d86b90d3e24842f68914a84f18e49e05409a84201a4a0481730de62664387835307ed50869688d26a8135034034942104720d4c4cc83ef07f25022a10c99925a218c417082e7045a4d0e69383ef06aa098418d8b050032))) (q (q (ReplayFast.packedGroup 6 0x14345f185929fdb01a4350861b16620cbc88686ff0486133c14a850d1266385c2c985730ebd38463088ac112da27cc3508e110bea17a45489293255e3fb2708c7c30f821e8c3088ac1077a01344d989f30c2e2cc454887911e1a01a470880f91e2a2a8ca2b810d004138460aa8157018a07242d586810d0a12cc3218e10aaab29e4ab086db0e7252bcaaa8a7d009a09b453d87672ac5558653c955514fa55843b38a7aaac7185cab4899313a625345378a7b19c6558caaf5569948e2934aaf85e92acf32bc52155658fee169aab1c8970bd2413c53855618db617ec39c804d2abf1eb43f4858318171a843d68329181555561368b312aaa107caaccf2f28755556136861110c6187462554e5a9ca4602a57c26d0db61ce4a579553aa4601341d88427166208c4197953f06f60d3c1328315061e120440f82ecaa470ec421386171662187411893a4a1db01348c084271662207c118832f21d953b6308826ca95f09b4308826d10c64604968861b166240b441282df268650ec21b90dca8df164c286544d93b229eaa15cfb315d5501e4ce91b6a45705d41aa922aa467469c8db507595a63ece69a8af084db09b457886db1b5b2b4c256cd3515d50a0621b8dac84db1b6c140826d159a2b243d684ad24f620aa256c2810db609b455d8739095a29245688acd15921eb44d389e712c2099c46b8b5b1056422c32191031ea7020c7318fb2895b1b6c1368ad1159a2b243d682811576216ca578739105620b43218437095a11ec2088bf91b8250aa256cabb21160d643d689a713ce258415c8a8b1026205c8818dc716121df48e181871ea62bfa136c28104da12b469a8adb1eeb4a6461144ad93e625b44d98ae915ae2b049498aa30d42226c6c095332a16446c7ba426d8db61ce4a57828104da12b49199074a70b1ddca7952339a6a26ec4fd8adb158a294c35087ad0c82190c19d910d04a622445c88c1d23db125c3fc44ad9582293c56b8ae9095a2b5c3508ae9136625b44f9889b0652406c5ad882b278220bc6108e9f0f46515c21b91ed14cd12b64d9896d13e61904321889b20365132136c26d095941d669a858b98462b6a256c4ad1846556a15cc5e924660ae425d928c895b2ba456089b312da27cc1ac889b270909b6136858b2ab20ec41ac85b704ce1eb48098975137627ec5628a1d0c82190c77c8c1d182e2c242568a6b152a54a48db44ad8d42371c12984ad1122016c5c89407096213622c5c9f312da26cc5748ad71582286435086410c86226ca99911b17f6240c645858b20e909b631c85e9009a555c15c826d2ab5491e8098ac084db1a842f4863904da0ca460e8e5319e509b656b8ac1223609b215cd233248e40ca136cad70d422ba44d9896d13e6226ca99826c85031b6c15c8acd15921eb441582b90db61ce496e94af28de2a741408a4929da284c3068c83151553b61de85fb009a07740ac8157016e183430980f485030ae436d873925ba52bca378a9d15922b343d682810c1a2b245668a9d1426191c54585950f5a20b421b89e712c211ec0808dc7220610445fc896f13ea056c1a380c901690a061d8860d03ba17ec0268a8b02b2055c2ca80c501f216a44b784ab099e20b428694ed086e164414091e708fd51be5648acd0f5a20ac2db8ad115922b343d689a713ce258433c826728de2924a918a13075a235c19d88ef2aa6183454555538f5a20b40d783ad0676371c8818d0b10ea088487d88b70efa2222a91ca490bc216dc4d389e70cf20ef40ee804d02b2055c9be80c5021e0cec1b283f9105a440c4a5843710ea11fc2ac832d1d0d51be3068ac9159a1eb4416843728de11ec1d8864d0822554c5fc950d2aaa0e0aa37c82d035e10dc1d885e10b6e269c4f3867903ba01340ab847b021e440c2088bf910ea51bc2ac8e8685730ae4a7854f390262b6aa78cadb1a6a2b5aa37c32d03ba01340ac847f08924b9215cc2b928de308c574546f8c1a51ba90cc257243151beaa882b915d227ec4ba86a1295e1b6c96e8739183a305c267856728de294ca7889fb137619e42db94df01f2326c1299522a8df2ba43d6946ea9e3553c32384d529dd53b62fd94eca9df253c5a754ed8762077402681590a1a03a42c185910fde01d418e953ea8df0ec45848a6b2aa624d215cc60d05714ae6499829485731b6c15c86a1065220ac9e0882f086e4ae4aa886a129de553a95cc7a328ae4ff48f6ce652a2651b215cd551202626cc4b689f30d4219e4a5786db25ba1ce4666889b15be0ca488d91ed0f8220a415c8a4f203653c40d68c9b8742326a8f6c6a1105a54cca7942b9a02626cc4b689f30d421e8c3e088290572553ca9994ec857318e44d989f30cf216dc2f0955728ae21d40ce81ad12be47b415c8e15874e286215cc5e1076207740268c5b02b204349f48e15044e51bc53392b9214e2f8c12182b8a8df2dbc296946ea3db06b44b689f304ce557c50c91ed024e54cc02580d31dad557e2f083b103ba013462d8159021a4fa405783971c2a089c53382432abb0af4105555b95ae2b24aaccd3515b552be53c86db295d555e6ec928caaab05b4079555384624e4aaa8ca9120262a52aa7caa320262a9aaa6c251163d552e19d8ee0aa9334ec52a52459d9e491458f548186a65202aa3c35307e9551618883f0aa870ab41f7501d80324072770cee10ff1) (ReplayFast.packedGroup 6 0xbe617c8e9f0db60044577826d0e722bac56e861b16622e7c162832f2a3a4ec453692fb284150e64878cec9c8b1ec43f18e4515fd508652a8a971e5a2b4c4df897913fe3c047ac877928420854367952ca843295419e8a9715a6502e3508ee0a7630ad4aaa8b1d125d0be674f86db04da1ce417c9522a1db033c4fc4fed8ef254b274fc0111505251e7ac8341128d004613686db0022279c4d38acd1592184455d8e9f19722b2c4e88b231c263fd4845864305fe21e447b95069d3f004436d873904da2b3c3088abb15922b343d68fed21da29dc5098a49075a269c4f389610c2e186c5988a8b173e0b143c880d52ad216ac5308c4f211620b47808e9ea1db4604a9188629fdb1b6c39c826d00222b3456487ad0c222aec53b811b12c2185c30d8b3115162e7c1628791065e54740349561153a515c48b955508f50be613686db0e7243b4a72401184da1b6c39c801115ce0be4a768ad90f5a29fc59882df05ca207c411882d086e502c1f993b09c23414c6dbc8f5119d0be60088ae71c2209b436d873905f2186c5988b9f065e2b843b38ad90d421b4c5708ad90f5a36da708c26d181638427acc6a116f227e43684e11802201a456c8ae70f5a09b436d873905f23fb49d84d91954a0ff62ca8e8a85f3004453f40eb91822722008c6db0e7209b4a5780eb05f21d941338617166218441628791197251a49688d9107fa54d40088a891416265c4eb8951151e04dc1d68a59194a23cc4388f59189e325c5934d91a5a2293c4e58a47149a290444b8cc113b21fac60e93c11fea422c8298fe5118227121fed2d1288a2a4217cd42125a21b6c65c80eb295e09b439c86170c362cc430882f915ae2b547088a7885f34b4417c83fd2ad60044544899713ae2a3c52c8767067a32946b788710fd223cc2488f590a7e50e217cd2d1238e3644a9a8137288a00465db8bdf29ea307460b952b142e1d9c6528b6d1c263fd4796912109620be4008544593e625b44d98a1915be0eb4a22882aaa6b29f45db94f5183a2824537952b875a035463e8edf1e923e7447884969b23293c5268ce3104a0834431832f1b21508607594af04da1b6c39c8267284251a65258a15075a25944d589eb0c2e2cc43088a8d058a2af406a8c7d1dbe16ac7a48ecf096621f4645804b039e04b21fec9f31366293c50c8a9114ce0eb406a833d0ff23b841b2859907fa27e42d554218d4203aca57826d0db61ce430b861b166218441629421176e53d4a9a8b9f065e54ac3d68c1d17be51a4ab4882b0ace55acab68a9b141a296c32180d5075a2c847808f36aadb320c31e8a10aad30ad458e9568aa6b184430b886302b229f450487ad2ad629bc6418a70a9d7385c2c985730eb550861368b31058a184430d86170d4201a407594af0db61ce42db945728422e7c197952b0f5a55a44158c170f5a2f7c60e86a129ea2edc2b3956b2ada0854a9a87ad1612297c12994eaaadb30742b387ad17be305c35094f5176e2de436a8779091a136447888f711ce12d4796886b049e20b40d78878aad72c2451e5569865e547415a81372aaa0bb44938929041a0eb4888552b949e2a44796952aaabf28f41d68a06aaab0ad487a552b93e626cc5278a1915220eb406a8c7d0fee3b842d5820d13f20bb464b82b514cd5086a57826d0c2e1844431815914fa1eb407588251f160fe458492c082b3186c8e3882481d709b436d87392aaa0ef40758ad915ce1eb40ac8ae128423fd4584843714d2105ca85cb31103e0cbc240542181d62b9c0ac8ae115b21b6c39c826d2aaa0ef430d8b31173e0cbc3b3804d16f208341768295250f0c3c100826482b309b40758ad902b218449438c2315cd3fb620b8b31065e54ac36194cc82b309b460586db01d62b6439c826d2aaa01a4a2b8ae70f5a186c5988b9f065e54ac9d840eb8db61ce41369555295e03ac525815915aa4b4456b83bd1c222cc4411881f065e50842404e118c362cc45cf832f19c636de1068d9185da0a845b641598c222af456b811b02b217a46c841598c222af456b811b02b2364654f89650c2e2cc454682c52ac105660ac8c0b8c3a2c320acc04d00d2515c1de86170c362cc45468b9f065e5474490810d02aa055c06280b903aa169c5f187f30fee029ca14820d07423b82075c15901d61eb435086db0e7209b4aaa8611077a01346c88c0b0bea2edc5ef8c17183a51a41218db70ece2afc5508f152a1636a626a8b529817056407586db0e7209b4308804d18153646308804d0bd2302e6d487ad0d42099c30d8b31058a2f7ca7a8c171816160c2c987ef0cfa15641798d909b532afc3b3955e82b303ac36d873904da5554308804d295e38442fa85e902b21eb460b8243176e1a846d44db78f5a36dc5bc4da9877a046c59882c50f220cbca8e829512662c74ab48da92ac23fb2ab4c98d21ea558e5848a5aaac318f478a88810d02060c4874fed93022a6c52390f50b2a3a2c52f4e1181d61b6c39c826d2aaa18441de804d295e186c5988791065e305c60582431c2e164c14a857312661d7a3c7c175011d03ae36d873904da52bcaaa80eb15be293c3c7861715211e3e4d9896d13e61a8470983a12889056630d8b9e81d7184470880eb0bd24a4c41540eb9c22184456086a1077a01347f6878f161a07640ac815701d6062c07c8a9106521bfc78a84cf1546)) (q (ReplayFast.packedGroup 6 0x1b948db861910ca1cd404a80b51089561e40987650de608dc987538d8a5a267205ac43708da119419488130eca536405a823726cb4e347c59364865340e4ac240b59df61bccac382ec800b004400280b50c1a56b456d8ad10d420ca44a3959e86530ca456855b5a30e029c00c8017240e00544c48917068656ae2ca8e76816b001400895ad15d225d44dd89fb15b62b445358ac50d4202d454a83290f463be488686ff0686371c1298947154e165426b84d516a633b431f95ab15fd251e4a3884086531a84a34959e816b56b45358ae90e72099c00895b50f460d0c2d08adb15a21a8456289fb137625d41948ef9221a1bfc26795b7154e135c26a8b5304a602d421d8d4d19360e9c5298c51143902d656889fb137602d45fd877b11ca12d488c55b78bb64ccaadac005107a0042ad9d5a3150156c669492beab5f14b46e955ad80220014420883d063256b497384511e9d36a626b8da8ab5b1f442bc860b19a64cfa4a3c3192ada53545b3919b1d0d00164a38011000a21445404db7983629da4a3c011000a21447a7415d9a5a032e0db81c102ad0016065873904ce001465c92cd02ba2ba456d8ad114d62b8c54a87a5284249d4660873f0e821fa43f5855b20a60a8c15fcdb7064505769a4800590ca032c15f8739002205743d187d3000a2b6c5688c870d421bfc1948946ab5745dcad4c77b0da6569e16687ea928f133c350959f152a29ac4fd89bb28ae46642eb923d0a4e043c0458637143a0d0c0be819903360e9c9648a53128e4f1606a9078800b0afc065801102ba219439c800526f14ad60c385a6800b1e8c40b92b51b3a100c2008813000a569c4f38acd278a1df444288e9096e124c24686feab4f1a843bb8e92a0a3005400b9051122d4ad640b83f90fa61e8ca6a8f7928ae3a1c08881bb0116182c36285270eae18dc0cc8d9d1a76204c95a8a4925930ec41138382a56b1ddc886937f04860d3c95a415d90ca032c15f801102ba2b6c56895a30d423744acf529f87624b220aec2bf02b93d4e1d8837c9d274abc6554d9d94c234d4533489995ae3824531415d8e7200446ce8844819718340658cb902ba2ba456d8ae30f4a2b145718ad115d24b342d088990e7e1fa477c855b11fe2dcc8294cd58c2a18642ed88dda9aa4ccc75284df19a905769a480cb8c1a0afc39c801110ca3a4c56d88dd14d62ba42d08267236e0b14ad387a30fa6321c0ce80b5954e2b1456886a10dfe135426b8ef9221a27ec4dd89750686371c1298b53169e3d4c5fd859d02ba22c447280b5096a032c10f929eab4f568c42255a5992e398aad1c44f08a2321a749c0110e720afc4328d9d1d264de656b8d3515914bbe197847e9d2721143e992e71a52205c1fc91b7065e01a4a8e8e930a5e1d5c3a9808b05da354c106937f17ea38245304e93902e0fe43d1860b036605c423f808b07621b0c9bf84a91c12133c5308e930dfd4b9e00c8015002e4de26cec865089e11442368469003200540538067002e245c01f80210d424b9c92748dd8bb653547bc933328ae13fc2848dd10fa63a1c08881bb2996182c8db86c50e964fbc3fe4509889e55b474342bf857e32e446e85091b3a567c15f8509002221449774cf3809a33ca6cec4e31b39142646e82bf259a32e428488132b3f29ac54a8cd7154d142643282bf259a025404987390022138c8cc85cd0af21424422846d08d2467c00d8265052a4f0e409820d24f9237615f88dd0e71315621d8b4e91bb32e4aad85a1259a099c8db8899058a204c5748ad114d62b8c3d287410fd62764152832311ba23fa15fc01118aa0afc2ab87a12786214476053c380221f4416ec0932606211215fcc550a5a00443e8809501261d6c3af87fb0d8a19dc15f82dd0c1601bc76086991d4a4b9442893c30d2a1a6ca6a838109fe0544504959f2b432a545538c8314a5567e9bf959d9c12295a62ac52d00221f4404a80930e72182c3068619236e35b4972817710ca006c197884508d21194132837d2b3a0ba414a850918a95676034875f0b6a24cc2848294ab374ddc53f559988aa54340455597889a53b2a28c3f928a25622acacadb14d62b8caca8a38a8a31214a288480ab2b2a9c6fcc6a91bf1564e5188a4b1726298aac6d58d25be563aac8c5490c15563e52c85051cd55636abd8a330fea2cf27d5cfab074a28a2ac5ca8d0a0a52aaac4c92307fe461aac3c6bb0585561635b92bf2b071d7433b86f2ab030d54abb54078a5a501aabfcccf152555f62678702aaf72a3c5508cd714c937e61d2824d068637e2aa6c59b0b3a5532abcc0170032245aabbc605269555d6271953d233d55ce381838d0ff155c67c58a71199e29baab7c4571085129e00e801f094e34729d9d3b300323352ab6c66103825352ab4c3bd090d55862298e65011954d6a838a80aa572a0452b9507a6da20526bac1751aea43d2a76c45308aa0292a72c06f236d4d969b28a62a95f1b0c4c254698cc220f2a22c4510cce210a85ec45525a6006400a89889dd7043402048738c02143236dca5705f321cc512426d907242f4305401180221b6c56e826d0e72099c17c8eeb15d62b943d28ad30ece26fc4bc8ce328424b643f58b2309620b3419181e91192232c58f88b31e5a087a17cc26d18160be24a3c6a1128d50863d8910d05e61faa17cc26d0c2e0be274fcc971915) (q (ReplayFast.packedGroup 6 0x3536546899713ae35345424c5fa4e632e446e802b1ce102d60028011016a212c62f4e7194fa29dc4c989d314de39c453d48dd9482333c5214869a9aa23742f488690225438eab68dd09ce339c45384f7f805629844c78a67139e29645328a3d14b639c68278ce28db7024c00e852902ee182a05ec0050c2202f2149c2e7031a01d205ec005017a1ce400893770d6e1e245a586e50de63dbc4cc875d0fa602940ce87a3163a39c430b8b31045a1ff419c8d432832022c0558a7114ae29e44c989d3144a29bc53a86db0bda10e42ca8f7e817b001405e86e526ca2cc205ec0050c2200140088b63002202f43e987d1000a185c598879100d20a4c7178a571a8621ce1a188729a8753546a1903782223a1a149c0050c2e004405e8293128e3e2c4394293800a2cc43c88617002202f43e987d10f4620847c58af314ae0a4c03494d51d0e043c0888d432a3a0c7453e8a7714de28fc50493c50fd5350ea2b804129a902f60028011017a2d8e4258e948e9f29243508a4a817b00440028617017a02d600880050c2e3e2c57980b505261d3a439ca6f14ee29e4ad58a708e9f29845318a592b56296a05acf8b01690a4e53b8a7914de28fc53886a107f902f605e918100222cc430d881f104208c40348f0d0e9e024c2c990e31352022c1a8838106f6037c14988728e9f08c44228509a78e115a05ed1811ef2515ca6a8dd11c5e3b340208351017a1ff4305874f1662208411893c6816b53546a18dd0800b001428492ab0022142481b80b5000a18349b38851128e210421b8b62a60710c42995037802202d49a3800526cd3f8604980910fb93ea604993029727214485a4005800a02d481b80110d6e14246fc87d31f52321c8cd86e50de619dc58e87a31fc22e4c5534fa9802240dc3e987a3016a001435b85091bf218343728fe126a61adc3fe939306720b1477d82e1046e39bcade88171f52214422894509f534dfc5ef88130efa205c7378a7926da3ea29a9d187014e00547bd80a510a2210421b9408a4a31adc3798237272540de05a80050dca40dc8cdc613207140de35b86f30eba0b6c9c94df98fa237169c6939296331df458c4b4b8fa237120adc7d3014903fe2be919a816b2d2c05a87a3000a142407f815b25561b24a5d8817102600ac2a182d729ae37e42018bdf18f222144748ad52af61aac25b415b816a2d2c0ad87dd012214243d180050dca53540d8944b255640dc0208cd589be467a0d8c0bd2b2221a207fc0b51696056c3ee80910a121e8c00286e50022185466a80ff0a661ae4ac38adb14720264571415b8a122d2c05a8005255615e4049815b036140de40987650de608bc98741b18c16063c6b687fc82b71fec36f860b25ca205c1fc8381261d03fe372860b0c32056c97281770b6a02ac2fa903715d225d44fd8adb158a28e45718aa7143a348c3549251048e27d431f8ca701fe07340d850378c2a4d9cac386df26524c3a7d4cbf7131e288c52c8247199e342481b46018c0247425a5c0b50f462d2c56d80050e6a28e412380110fa21f4c643819d14d627ec4ba86e51fc22a9c1a183a5049a2cf41ca8705087250025a5cb4b000a1cd405a80110fa61f4435b87a30dca3f847d48d290de619dc58e87fd26e607f47608238a0cf3b04a694fa9a30e029c00c8017240e00544718f7b11f600d40108fdd10263ea4123877d06860e942f69037a06e22127f0c6b728ae53543fe8e8703760444020860b03fa1d2c3794b4b800a1cd405a80110fa61f4435b87a30dca56145a58aa712ea26ec4fd8adb14d62b146438a39033a0d0c12683a50bda0e5473587f3020a10e47bf4b93833a28e45358adb13f625d43fe9373067239bc9a9824d0bda10e438283950d5a50025a5c011000a1b9405a87350fa21f4c5c9819d2b761adc3d187fd26e60ce47378d2926de50643798451041a07f411c808b058a05c405f81c703924dfca8f88130d0a2f7c2c287e72b26419c5a58fe11442262c5fd825304dd419e8338a22ab7b296c5a58a42ab77534c3c68efb2b1b0b6c58e4b938d6e461c00a91b71ef63bec5c9823712455616a2b85db29aa1ff42da8e0f251a3a1c08780bf01e1534e29794d324194d961198efa816b001405a93650e6a4aaa9b2c0050dca474c05a850914720e9456d824d14d60d0c56289fb137625d454a8dbb167a2a9c21d84390b2a0e5408287f91eff1aac356886b13ea3dfc2e051d38d6e56b2284c73500090f463568b1e816b001405a87352b0a535c8e98509102e3f74a5d881316c61004015854329b20f446fc8c7915aa27bc4d78a33154255ec7c088849bf337e456b51d3802255bc2ac80050e6a5614a6b80b526ca205c7ee84012976204c5b1802b0a8610ec21c89dd1bf231e44f789af23a52d8e7d594d7102653641a1958d16c656e663c8ad4a9af535c5318a670f4a2992adbc7fb0dbe0dea9b2c093107a3744a6a84e308ca11a421b9333233e17a405f80b71cb60df49b25585802200143729585108936ee28484e31ca636eaab7c09501262194ab755838d6e560aac2cd292b091426008883d0a12219205ac011016a0ca6432883c816b02d400280110dca0ca44224e438d52390a6fccaa315be37e451a5587ab0e46daad6c619236e40e477d82db0eb90ca6228844f0c32185419493b28a13374428494d4816b004441e8011000a) (ReplayFast.packedGroup 6 0x2a742ca8d6f2aa5570e00287371f16570c3bb95c70eee1a8439b8ccf1486343c51455c7948257166878a26ab871a84ae0ce9314cd554eaa98acaab7b29f4ade8a56ab7f005448b55bd8eee541aaddd46b28ce2b4c51d8a552b5b0e744e055aba86e2baa8e8c0050e6e4742ad0c31504c9566e57487ad15e1564e56687ad15a54fc604993f0ab0f29f4ac98a76a9a3568450e54658aae1e828e8d1d107361604a33946514a953166418a1ea8cb519c5788a6d15a6270451d52db95a24f345bc51d18b024adc8e88a83286e51948098a76a3a300142fc91d4a0af0ed4a374581800a1cc42c04d6d8d7619c22c0c0050e6e16026a1c08b011e02349d9481986a2039ca6891b68b03160400285f323a2350c82b879700d253943068c510b6a013c30a80e7260620641fc8d6d25da4b6ca37c841107a3ea464c4d6d8db6164c2868c8909461ff4305933f1ada3f844224819a59a20645405303876a34c282bce2f20ae12ac03484c509761d943d082eb05d2346488c8916a0af38bc2f9860d18a216d4027861501ce4bb49cc89a9108a133c3d190571b6d4bb6022808f28dd47462c0800523a24c0c1da92ec88f711ec5695303950629dc9688a8120265382976c581000a17cc8e8879700d216d4073861518a2013c30694e51972202c43091e71c4651b436d85930a1a133ca6286ff25434b443d28ae4a3a3474403484c509761e8417582e91a3238bca3651d1800a17cc62885b501ce46dc3068e2f28da1b0c71593990a5e53341b683710c160b944058dc108fe21827bdc18f1ad93bbe00b92ec8b03001439885808d2f1adc37994cd046e08bc8c4852d0d2e354c04646978fc2560a2c0c58115a22ba434b8d4315e21eb400285e70b9a133c60d45818d2e350ca358581000a1cdc6a18ad305c64a826a1c0050e6e00142f394d50b9a555c82784e309be2f543fe884f1002350c362930325b5350e9f489b48b03001439b869705c600142f385cd099e16048098e348b032b7c575833799b228d2171c0050bce173426f84e32aae53547bc8e2f0ffa413c6a1826127d21d4c3ac858108b20c6c19b82e105c60e0234bcf7b0d2e0014abd8a808d2f3dec777879700d21a5ca35958725422b4a34bc0051f1a213441e8fe119322d9c307857323a20ee44058fa923ce184c03a832f0d2e12228e8d1e50bf24742777cf7b1dde0014abd8a76ab27404c5414eef9ef600142fc95871f1a213478d883d0f461f4c22b81b70d3a160c52b86a11dde3a4aac3c0051ef655ecac2546ba8d629b2ac2d3e5150555ee2fc8f1a9ef73dec5358a95154e1654abd916d15c555ee7bd80051eea55e6540956d909e210441e87d12b453dd65748f7515e13dee9a480050e6e3deaaa9ca772a0b213c420883d089e11443e894d7802a55e27bdd4d7000a3dec5698a77109e0ed46348d31108220f4281844f08a21f444d480152a093deea6b80050d4212b47a7884f108220f422784510f461f4400a85ed1ef5535ea25946ba8d6299aa25d44b297749ec71b545199be50e2a25c827202651169498e36a81307e40214dbf9b7e28a29dac43d14b14d4e3e88f7ea4a30b8417384848c0320f43008840a32f3f84a224f57873a2942002cf570e6a0012300c0ff1931001600286012769413e8cb860a9bf34aa456c4dbb84660bb2300cf57000a0044acd904f000a2bb47ab86b70dca29a4008860126a628dc6dd919b24a21bcc528820d073a2e0a6ddca6915da1f443e98f7708a228dc6dd86b720ce4dcc9d64dbba36e3bec10682e705c208dc5288b8307360ea423f81d5143518068278f570d6e1b940028011167656b49a98dbb1bf250247bb8e0d08a251144288e530c6e419c0cd8195031e13c423f81c70c0204ec09f850ca813113c4225391a75a2bb26fcc52d1bf24e426ddc011107a21446dd53538e6a3d5e0028f5726a600145678a69209e512c56c86a10022212c30b89472811512e0028ad9159e1a8453480111eae413c9a9884b0c2e51a4a04ca9319ae2a929a9caed159e333457050ed81ae43b29a3cfa91ba13d5e0088f5716c6413a871cb6314fd413e0028a7e9eff113c2288f769eaf0014738cacf15ce34d45764e118f2a08b43794d4d9662207c68fc2370de502f63548a78816b15e429940058022001405e8611016a1cd49bb887394fa29e451292a914f521a67c587f8816b1ce405e8005002202d4434884b128e212c30b8267166249cc2149553058a1e8c7bf8d1f197235344398a4c9a9b353439f87410fd61fa429d855b054a3844191487380562b2c56a89ef135e2a3c550904f16f121a605e80b51fc2001400886171662186c30e82c510e603fc4344d4da55e3a2c527450994fa338c53b40b5800a004428480b498bf2a7455189d911bb2a7c3d28aa28a13212c41e40b5816a1ce40028b31085a08c41628617017a00442848873a4e621cc0158cb914c2263c5318a67139e297c52c8a6514b64a9c3b384b10f4a371ca108b2317323d5c5a9863f0b851426598883d1ba2438c40f85088b47333c53840b5817a1ce400280110c2e2cc430d861d016a1d94411881f05d20b94a34884324e610dc7c58f7f18be511422793b30ab2168c1cd84892092013414a8265003605dc3058517074229345258e43149d168e0158cb911ba3a2c2488d4d1e023cb466785a3153a276c4cd89f906cd))))) (q (q (q (ReplayFast.packedGroup 6 0x7f48cd86ec97670a4c5d98c69076a0efca9595c92ac6173426795ab260e242c3d68d011445558e2f38292aa570b8c4278bd098d32ecc1498b9305c631a4861952b100617442e68e53209e3c5caab84e3178a3212982ca57150610f4982552b85260b8c5e84c6985262e4c17185e70ba2173427184df209e31a435b87fd017e532c0fe86ed0eca54aa634c1b1190a14cc36e956297670a4c6f98b929263434411a829f05360cb4132429385c60a4c5d983b5126231a2ab1c54b0dd531a61718bb305260ed44bd93f705c60a4c5d983b512f631a454f8aa315521eb4ab14c69aada578cab68c6917ca2af2634cc692ad9579e1da897b152e562eac58a849967167465950d1845e4342a0ed41d2bc7298c52f8b4314cd50762ca8c69252e5072ac5d5e514b155b61718b9305262ecc1da897b15ba29b479f8a9715d655b47db8a1eaadb0d0c4ff89bf12f21fe44408fe30d561ab49c4c0c9163d47c611a90cf0de212f48f84bb385264e245d953fd849a44920b0c3bf02c14c969928a96a7130b8c836532594824ed488b8a0a97673e2c1498bb314d62b6c54a8ac5154e16549c4956d1ade2b8a5d9cbb3264a297c52d8be514d94c969588bb3264a2af45f28adca64b2eccaa48c6997ca3b6c5604be58c7a4ff46514bb385262e4c171884f108220f4404812118d2113c22883c117661f44af14bb38782013c3d18f8b0fba4c942b9850f09562ecc1e0839b2b1616545f28a171ade2852af2cc3b1511578e00c90f7240e005c00a90a3190626222fec5fd2bc50a4e52b82932bca579aaf4ca572bcf2a0c7978b08abcb0b8c4269068abc70f0c407429385262a02af0c78d29a551867dd88058cee1d82149ca570526201453a516da2da29ea9b7c3bb1f6d0a4e5c982e305262684729906721864dbaa0fcc7914f5419e2898515205615f416e4293972651842ff880326de35b414986b720ce507c3fe42939ada0b8caf095e31ef60a4aaf1c60b1d82152431b91a90f3a06641be87fb06a24c0437555e181263f8442281bd26ae182c76085490f3a14cc35c86eaabbf07f437655bb87863edaa30cb93108220f4a37831908ae4dbc35b906726e52e4e1719461172656ec5ed8a80ab772e4cac2cadb15a21a84acf54678bc61744803884d17a94cee1dd880c97274ceca308b932b093aae42c85fd1d552e4e42c82e30bf22e4c4078add076a0efca33533ba8c2561442c82e30bf2203c1da83bf2b762e4e42c85f9101e0f041df804f1f1a31a45c9844f08ce14442c7801926755616ac28a76abaf1a64aeb8514ab0b561453c55dda55e404c79f55db909a201aac2d4610bf257644269584abb30b8c40355d78a26127499d54d5873e2822a30d4d52bae213ca308adb15a255b435086012b3d5186aeb95d9076a0efca308e0926fd5766a6a95d7109e0b8c40455d79e9e2a02aeacd3b14ad561e52b8a7714f64db465b54d5a9aa574c53c95d31502574cac35247958a2aec55e9247158d574e1da83bf256d5356a6a955aaaa30ff455354d5a9aa55447ba55d1ab3620aaaa8d46b2897512c6d64431aaa22a2a149c0f306fa0dfc2188292a9ab0b8c5da40f38172062c079534587862032991c3390fee2d341be4805950610f45f98a708b034c8c56342e38b02185c002c005100a0b8c2c0884718c64ddc3728b3105ce3beca3748058b0218440028737100932ee6699344900b53542c0800505c62c544238947100a32ec51f85ff14e229bcae7cc83141132ee002858105c6211c405839b29aa201458a894710823ea4a37861b2732164c27893cb0a1a011c51f8a7914ee28941268cbaab9b29243b38a4c99a7334cabc480585c61604002884710822c54a468c690c3a3a542288c990ae62cc441182e52b9620141e0804f0a1a1b6c63355cb90161224ae3c5ff03c155e600e80b50c1553562c0800505c6211c8c0955328dd4d4630d8b31205a0ba441242e3800a1cc4171508198c6186c81642e38b021844002873705c540ee2449351036e0212171d03b000a0b8c2c094d50bce413c2e684a30aea4f7ca4688551d2a420281dc0050e6e0b8c2c080052af2571c81d917f10cd55e6abc8ad6ab93242c53155c794c22924ae1c9f115a540ee81d8a5514763bdc572503ba076242ca1a8ef7144555e61718a67159a293c95786a11d150b8e0028737000a160417195530c22219ca6a85e7209e173425185750c3614caaa9d48d10aa0ed430e842716624794908c2e9234e48441bd5505a5a253829bdca8f15423c5455f42e3800a1604171918122fe214c433ca5714ea2a0c5388f2f087a219a908c0bb01e5474656a8c7915b5160600287312ab600143988580a1e343dc51f4d15947a3cd452a45818b0200149bd8d150bba2dd480b91d117aa3e2c39b8f79109e16d451f80c515025184878839d14493456002937b0b0217cc39b921114d62b4451c8a53279a1a8419e839d1a2948462c080050e6e4dec30692b70be6554c53b884f2a0a31a489d8841107a1e5c64c804f00d24842aa9c581000a1cdc9bd860d256e17ccaa9877728c2541c3508005109e20f43d1881b28bd554e5338aa3149e0cf453e884f227634c44208a19073610dc59f537b8b0200148e895530e6e53542f385cd17aa213c9bd55538b02474400287372aa62ba45688a3914a655e477b8ae2aaa700147c595c31516) (ReplayFast.packedGroup 6 0x2aa2901d55305261994333884f240657acaf68a66a407213c9018cd72baa574655195c398f22a9a901c84f26060ed4a73844f107e0c3424384810bfe480aa9cca4314821654434525194f249444338a3f052618e453887f32a724dbc66f8a08aa7f4aa45124c018772300295fcb53164548863fc8cf5264532ee31c8e371505219e433816115b229a465d865115de3b6c5734d9193b2330428c4cbb82c229a456c88671b221a7c35086a9159e2b8465d92211c6254fc3c493a8a4432b3c1ac9377272136460b08d90997729fc0b0c8670c7232ec3288161244257c453152218ca2488495f95c315b94afe95f95c390b217e49cac9f1264b0efc39b880ea57f1a8442c8eb315a5488631c865107fb511c541416187fa219c65d86510c7257c465d861102c140ee1e2880e82c30cf44338cbb0ca20d6481d922102c2333c553416186b2194481d922110b24afc0b0932518561cc4ae153258e6e4c920b0c8591d560584992c3ff067a0d644f89394a57f0cf4aee87f8a4432a5c542843126aa1ccc75593249977219c9108cbb257e57bc53c52bf9976298c69d8ada997718e495f8cbb2bde5744af8d45514d9574695f86391a765716ae88af0a7431e245c986770eb932ee95f86a92b8a2a0c65d8a7aa57f1aa43328667257e213caf593a12bdf4e5c8bf8cb8abd72994af19186abab2a84af19206a743213c35493a1089e20fc3e98d3b15c54afe33386652b8a211c35486a10d3e029453d8a770f121f4c95f883eab8b575454055398d4229da910d22107fb2a3454f83fd14c5488643386392a724884ae28aa918462a8aae2d2212b8a575e5338a5f168629b2ae2c3fd24420d649aa8d6506b24c92910c6670cca4884ae28a5b2bae57aaaf6cc7914d557ae6418a06ab8b199433392212bae5712af1c44f197d571633386650c72571430e8e592bd6578c90355eba91a213c227883f061a018c24255e39fd2428aae2ccd71a762a9a910c84f14b2539c227883f061a1f4c9109397291a187454587652b8a0784aebc3c10bfe34c2ae2c487077e5712910ca8f1522488454a55718bfe0642ab6ccdf143d539e00a801929cd54e652b903ba07629ba6b2c5ff009a1cdc7338675038606e46b254e7802e2622928ca5714de3dfe66b8a7090db15442c948678526001456c94e710ce54e45738a690d422b3c354886d15da2b8434f8f7f1db62bba7bfca692ac607744288613272640e45a58f7f24a21bb2ab1c3ff067a2a4c8a98a1aaac30cbc1198b86aab3131c03a4f978a263e5c28a54e7852629a456c800506b254e435086a9159e2b84433953f26ee2e4ca73890aaa7f34ec5764f17963e22a44728f170a7e12daa9cc2931b232a4c6c88a68aa5739e4a568b272a17035c2d354ad8ef608745bc48838f7e220a963c827258d4c9e1aa9326a34b19e400448239046368a212c425234951a63c89538a6d71b0c9b54c158f9651a435e8c7b182a20f433594acaa0b18945cf54b38f96213441e86510d7a196c41f81c5295b0214391808906221d8c95f854b22f5497e1c98107020a497a77ece991df907d62b581f4a2ef3d248bb4995a156265218fcbdf063d528e00c93689fe70ed47f950db82ea436a6c3d0ab1b0d4bb601f92eca8ff1a54aeb546780c6542a192c09f06490f9627683e4a64f1feca3f52eb889252b2902c34d25d530be00c8c2ea25f1b0489751ef9d0e4812411c82323dd46c603991b0a34b01bc8d25025869a40921b0c35906c1093e356824ea0a300648284d4d9a9a4202982c44929653bc67788e6ea5ab01cca51519986a64b528c8c01f23213abe330919898d731ac75752a18fa655828fbc32f2a7d46b637b92a0a28b1ad48a251798aae46b26b3c3ab1acd21b642b886c9c231aec70845658a7615928bac34f23ed415e04a9178a0a714ec8294f59869a45d20c4c1b30311151e24f854680c70bac0314f47964e322c57f824f163d2e1e1de8b869e2f165463e867d0d0a18fc0e84dab989e12da269d1bf1eb208543bc8f2319161ebc2698b1e97271e247a34867852629fa127c7b1049e1c0228dc7af15fd126e24d85c10c76146a3ddc82b0df2333a3acc7bb04a64aca149c29310ce0b8c30887591a022e4c2f385d1101a413c8618e1718ea14523acc29310ce0b8c3088b930c2245fc2f385d10b9a2034403904f09be385c6d58c751e2e04ec1e2828d05122cc4410881f2a3a0bb4a658759169136ae35b87891f5e1ff405f81fd06ad32ee8bf9558972732ec5c9829310ce45fc6d5503b87fa29c26d5ca5721aa4b1a680c6b70f123dbc3764cbb97260a4c433917f150531a665c87f897b733645114bd182023c525d9d2af154628649498cde90cf219c149885517264c12433c2930c220a4c171861b0c3a219c9cb90810f2630e434f8bb290cf0a4c5c982e317b6554c5e8886698cb54145754bdb97260a4c1718bdb18ca2f449934c659662523417282e90c362e7c1df950b20760a5a5edccb905c62ece5e895708b03160455e4b9385260b8c42388091726460482b4b9385260b8c42388070bce210421b8b9322fe17fc7c58a71147e36ac5044b938526211c4208b1528de3264632948d0af2155c65d4afb95f62a12149c2e317260a4c5d985e328ce2f6c63493050d6e555c3fe4c6985262ecc2f185d117260b8c5ed9467260a1adc3fe80bf06ae)) (q (ReplayFast.packedGroup 6 0x51da646c3790d6e38cc96384371f6e1ffc002945b239653dc1aa88130eca34cc7d7808f011a26646464faf8d6e3ebab00c16d20713ede71986b70e66355a7bac3c11f6d38ce1bc93971ee934ce2978d411c661d6a1bcc37914e12006b1795f9240d0f8e699839086f329f4b0083790ffe00141f188012c5a507ea0f8a80ac6b0d1c437562d869a107442388251b062cc49a882df21ea4b12400d60106f2498c40087ff000a0f8c1a6841d00361874598822b25894a6e21b9636900358041bc92632c020de43ff800507c60d3420e962d1a0a1b1c252929b2c6a05cc0b692c5227208ec86e807305d22094537845d012a164c4009638ac6f18f4b1b4801a186200c4008512a5371ffc002929b07c558e667b89b4ac6f4b444185635869a48141fa807300de44e482e529b883a0d346da929aac6705d46ba94cd0c15585606f810b018558061bc87ff000a0f8cb00802d2c2a57c4b18d62f2bf20292b17c02d002e4b4cafd5615908e4602b00c3790ffe00141f1834d2c5a1b0c362919d10c251b4218817518024794b0096152c5e35d45fc8e311a361172b17c175069a106c1ba85270186392c305561599ee4902b00d13904760b9c87a519d869a1074598955523c602348ce443188622a32a66c52708354ea629794cd1f764ea46cd519d811611726dac23116611546333959886f358043ff800507c65854b1683790e621aec3ff800507c646749408db50aa20eec76096248aa31aec35c87ff000a0d34920837b21a6037c20c92f1098e392437a8551218136d60ba834d25360ee46da841925e219943338839002a0fdc183830f052d0de6b1686bb0ffe00141f196012c2a4a0411b87ff000a0d340ba92f1240a199c1bc80c326de045ab16c7ff000a0a441f1562980e258a2b15c6ed0de2155482e962980de1e72b0ad19d2c2958961a692f102ea392c902837501855806b008a832c4a29d2b13d2a91405589631e8f2aac471cc4404560187c61ffc002945b29f210dcb0092c7158d58861dd93bca8b71adc3c585271f7650449d489e90c1605d4a2d561f8e660ee486753bd869a106c869837d046e03a403a4c098e6230228cec34d210210748ce961d103e186c30e8b311ede4b14869817521ea20045f582ad277a1bd2b0ec6b72c371e247b796198de601a437643e387c629c2b0bcb31056a4bf496196118c0e0fca1f1c3e314f1577601689632bf6029a74ecb7b09b50f8e3ff80052bba58441f18a6f15023a74b0a8a7d0f4a29ea74ec6c915061edc74e8a7b219b1adc6ab47c79d3219f42b090cd0f8d0f8e8ce961715d60f8c9685617a33a0f8c8d65611abba1ffc0028a752c222a046518a832c2a4d9a6d9d4ed1b660292b0ac6b72c2653b433287d1271a14b441e8b6f04db09b43b15613805a258cafd80a4ac2329d48ce8ca315050f8e3c486b7233a1cc437584bd07c5583e81382c0a9bb1354a6e560d90f6322c024821704e9582e0829124ac131d943b48abf0d6e00b45a595bf2039581e0b683f6ac0b199c22a8840ac0707e4132519d908e318e8ce8c62ac032a0c7978ca2abff073c3404f978e6e01342ff8f96abfb10dc1c955bf88aa57ea950d5bf2bf6535c016d2a106aa05d401655fb82e651dcafc55bf88a64b4c22a80192b7d57e604886672bea5662afbc5ff268b1cdc9a255f58a5e4322950c7d305764a8436195f38a5e1d8aaf8c66512c614b43e8860b1d825194af7c3eb0ebd42f622990bcabdb1a8437f8ef909aa12d2af5cec128c9579e267850a9a070d5468d90271a06030aaeeca3f14e229bc53b95c514f1575e417882b086e1e8c73255c58b2a56e63508d06aaff02440b9860b0a92377c760863707ea066486d957f0a66007c160557f8a5e0af4045480f8bf21cc4407541d8526194431c93eb1c6e5072a9cd54f153950060839400a83b3cfc56993e58d4232aa218c431152d345634b8859052619442fc93251a291a5e34b8a56a4a318e4a234e0d8bf2268265dd3e514ed1a5e14986511975001634b800515de29a4a188e36800b383434b8aa514d249449bb8ad9283a2b9c34f8aed152654e431c80051aad54e64db89f712e21ab435585950b86512e0828b1f1fc54d4e4209353107950765498cd714d1494656c8343159e1a84abf5203846a43445f250f78f123dbc68086e50de5383634b8a7e97cb0a7c14d830904c9219e3018b31103e4fe234bc8670526494490187f30fea57bc87b83b517ca2a3454f8adb1c1a41ec6748813159212ac3b286972b722b5a706c6650cce213c4bd80a7089e20fc3e9873119712f96928886721ee480caf782930c7254e4ae2886724a2480c87b95390d521a8434f8e0d14b6297c5f28a609c1b54e41498e331c621aa434f944b1c1a2a8440987650eba19dc7d74e0dabce2f94563936f28392f961498e331c620ed439890d117ca2b948f88e0d13aa362433a91e7038a06e423f55398d521a843f993030526199433383b512f6213caea86390e6217fc66f8a12a1ef480c1498a4b1486291c3548a4d197e29547af8ca2997f1994333884f21ee32fc4915203852618e49018a4b2aa62b6ca9c93eba7d62b72a9cc6650cce213c053844f15ae20fc3e995b8a40754e490195dd2bae296aaeed55324060a4c31c95c524060a4c31c95dd2406554caf58cd72bcf1cc4af355eba48e30ec6d655dd9c6e) (ReplayFast.packedGroup 6 0x174426784e309be2f544238b471d0e114c6e8950d0f464e3ca668fbb94ee306c53c4b4781262d1c22a95fb1fc12f6e049957e840b2f144b183e917c5003e1358205001e3eec9328bdb259a574c5e492a497b7003c13585e7040a3eec42a9553264a2f6a95bc21b1dc12f6e983890b286a2f6cae45265801e09ac10282930c7249927ddc26b040a0a4c31c800f22fe179c93295d317924adc7178fbb1c5626d49ed84cf27a238d2932cdf3076a0efc98e50ef95d61ddc5694fbb8ff60d447dd946ca05f292c52a8a53205e29227ddd5eb27512f2e038806f0f41081613582050cc6197c7dd92651796003c87793d3a59a4a964098adb1472093495250ef8bce37cca668f750e62519c403835502ea0054318c471295d081613585e724ca3eec0078c8d0b9a17441e0810f1eea138c26f81b11d0e18c4a368449056e0d4c1f7880b0ffa11d410293d2832f0d540ba8015018652bc0cb90eea92325a44d789ef16514ede4b089a713ce2ca29c7c0450082175a7ddc26b001e49945e5954f271e198c2f38ecb2922519ca5c8e2b0d8614bca2b8f751f760d342558765276d553e2f385cd0ba2138c26f8ecb29964fa4a89844921b54e3e331865f2a26112400a52659796003c135885522fe4e5c411827f2a7a112c22485e728ce4e3c932554597ea2b4a5e5c26b1796003aa9dca530676294c8a88a1caa23099414e54f7812602440b9808b21920b042a494bea99b1aec8b254afaa8a0fd2a45c5d10b9a043426f86dd22ca3932a44d4cd0ebd519e72681131ba93b2e1a98ecaa82b03540964ff38b2e3f0c2d54c8d8b9a174464684e31fe54fde1348b24a537144c288854d0b25003e0079425052547ae0578a569f4b0f0c7d2400f84d6179c0074cf785820fca007c00f19ee3e5a7f9c36b1efb3df43054cf799ee21846054cf7801e09ac67b953d0bce003c13591eb1fe649962e88c8d06d6044c30580931ef9494628884a118ad47ae0078f9704d647461e187371f494676ae68a4e99ef33dc2f3826a9f5f08cc37a40f7832e03da67bc26b001e33dc35c86bb1c9a05d47d78ff38c7252227d7c5cd0ba206c42ba860a99ef003c67b8f97950629e45128cd914f533de13585e719ed37ae30e8b310f26223a67bc7330ffa0d541a98ded100e39341e18c8d0cc6044c2e9849d103e1baa646c5cd0ba2128c1b5860a801f09ac007834d1c5e2f143fe8e2b233a51b4a8981752c662f8c3318015005e0aec87a841b0832149ca32875e801f003c646881119ee37ac36186c528da4a549288ddf1ae933de646881110c233dc1354deb991a003c4088deb22ca380ca364deb902234a49d44d3385d610d2646c26b150232340ac87fb1a6605d44108be307ea54446ba4d338d8a52ba646c1590ffa323499e4cf78bce302e39b880682b3302c0ac4c8d903e54ec6a0400f991a21841358f430bce003a646d45b0d6e1e248e3961686f3584497e426b8ffe00141bc826b191a213c2268841124e58145518665154e31e4aea4c8d84d6323454e8aa9153e0de43ff80052a9e21548bf948d082e2a8430d8b3105ca336451483bf23d630ac244844b2091323613583790ffe00149cb8aa71546323465fcc79154132369cb8aa7191a1adc1a983551a662632646d45b15523ebca984b439bd644e2282cac915aa333456d426b86f21ffc00285051be210441da826b109e11344bd930509020a1c8fd492f910210c2135c26b06f21414aa98431076a1ffc49780048ddf2b4cac98ca28a0b09ac1bc87ff000a1bbc282884f089a21048cb883f0cca1f74186892716862a3409b8a4115162a4454a9055144d2d0e427844d108218e45a183c1292a0f047f98cbf18f2323265fcfe914392d0e427844d1a62120424384152b8d249e226884f082e186c2c0d1eb1045141613586ef0a0a4b3440993f68a0b1bbc1bc87ff000a2154a4684170c3a2cc417285050b020efca338489089630ac0f0450586f21ffc00286ef124e1414546492786f21ffc002948d16620b943778595124e29545a183c118fa287a5a1c855291a2cc417284170c3a120422595ca924f249c1df929b1045249e42a841725361202377c26b06f21ffc002917f0dde213c22688412be200b4b028cbf2c5e0064a738e87002a320c01f90a3078255c2377c26b06f245fc923843127ee249c52a92950dde5312493c595124e292c564833b20f5249e5a18acd2b8a293a377cd651ca63e5a135c3790dde0ed4135884f2c4509ae1bc86ef076a1ffc002834d08220df46f882371bde249c67b826b151933de1bc87ff000a1bbc1da892f869a104467b837c924f516c0cc80748ddf0de43778927109e04844978fb7951a2a44a0a8a8e925f0de43779397125e38ce8e88ad6925f0de49cb86ef125e38cc63c8f75292938ce5268f75191b320c50b492f8b2a294c9328ae2924f1bbc1bc87ff000a24bc4938505826e09ae5478a970a0a09aa497cabd15ae2b746578ad4924f0de49cb86ef124e291c99a8abe924f522c9688ca28ddf0de49cb87ff000a1bbc427844d005a58144b189232c5e539c00c801519063dd449346ef8dde0de44978a4b19063dd450a492f86f21ffc002945b23961adc7198fb729ee382c1aa8c8d125e34ce6948d329f6f3edc21b8faf14aa28ec19d839d16793ebe21b92c6991b0de43ff8005258e10dc646950f2c02))) (q (q (ReplayFast.packedGroup 6 0x372c9d453cb86a62d5a9d4d1651d8251e490b84a90a9218dc84894c30581499e00c8017271d17ae07b86970bd613bc2f385cc8bd7186c2f586bd1a8e4dba2f5cb310c360de43fe8d4706a64c9c2f592172992499c982536f8d7e1b049c745eb8ffa0d4c90b85ea8d2f03dc71d86970ff61afc360808f02ea54348138b308d2f38ec04a8093029a03dc39584e5014615cc34b950d26de007c5b58c6723454dbe6cd8b048d2f03dc71d80950e560a7c272869716d61ff41aa8cb516094cf653b8a7b0ece29f2996cdcb06f257aa98ec33b149138ee0a680f71c76543498e86bf0d822c6e6cd8e53008a00fc58d531d9c76053407b95eb0e564c7482ed50d254a320400c8017008a417298ed30509c20a4a982c71f0e320c5c3ef52db8e5a096c38f52159cca1f3c00b505da42a500a71dc14d01ee38ec82e86bf0d821af430d93cb0b26351c02291a2a58713848c8526796620de4254860716ba0f7a82ec379029a38ec30d91c72b9641728e2c7a7151d3ba67748ac6a0bb289451f8a7714fa3bdc53d4ffb8e3609741009487237538ee0a680f70e5a38ec35f86c10d7a186c9e58f978b26351c022803f0a1d38ee07b872d0ffa0de499384e11c761c7c12d90c886f3186c8e38b310c3a2c3415a83789f07203427e829c9c772cc425186070e322d743ef4df1961a350268ac71f168a1c620a6c0f70e4a1ad40a688612a1a202468a8093012a0a7c2728f431c76028c5b581f90f9a58ac1e24d1581ee1c940a6886110121ad47a18d1505220f1268ac14d10c203dca8687250d6a30047608ddf1a2a51f437686eb045212f4a3c4d15aa1a4a9470580a5011a30be27084bd1351203e2bc85750e311a5e30d91c721d10a7e38d857d0e3d077e99e91c50dd5053607b87250d6a053414f961d03bd0a7e39286b516624ccc25e8293a64e1ff20efc1590f122e4c41089992c221d820a6c6b51bd503de07b826b0ca20a4c7c68455109a20f45b390590c2217e4403880b0e6253b42c787d10d3a1e5c309806903be0534286427f8c1605d41f4930b0ff905862ba850a81ef09ac07b864d0bc60a4c308816110b209fcaa78c8c82c309ac07b864d05261844199864d200e178ca66948b09be323498e804481ef09ac3ff80f702c21a5c68a8859076a554c407941d2b9103de13580f710b217e4992829f069a37c420883b5260a47ec407848906fa44e40ee80f307e90a7e13580f710b218442fc829f089611247c18c2f0c9e163c233880a9f071124225843710b217e4992880f07363e0c3278ffb2a06499c0534f838892112c233858f2752006400b801526591a6e30791ca8bfb0c1c1f7429f81ee09ac2fc8859264a208c2fe829f259a1a6a706d46714390a7e07b826b10b217e499288230bfa0a7c706864f185e0aec7c187650d3740bc40583c10d353e0e613950f163a51b2706c26b01ee17e442c9325104617f4817950d0c1e472ca988e0b28da202c6a083c10eca1a6e218869b252a54e464194668d374b6c56d46938c1e54c22fec26b1f0603de07b85fd1c1a3e5c13595c50d361a4c307841b0f4201bcaaa905c8d271a6c1a686930d8a1b0ca3681752c66193c3298c2f005e0c44a4494ae9c1b17f407b8e0d2b9610741994e0d81ee4b0c706529d8d521d02706c34d04d64dbc706929d003605d48139624a587516ca7c45fd81ee09ac2fc8bbc81ef17f407b843704d62a0c9a1869b8d6e1a6a81dc82f27fd34cea5790f506a6023234dd19b0d274b0c9c945fd84d61844199d4b1150506464098af081ef0644135861101ee5344131ccbb1505064607b826b0c2206445408cbb252906461358737009a51fc2fe40f784d617e4398819101ee013c81d8263012a1a64872426381ee064413586110e620ccc131869b014a193ca868692866709ac308833281ef064413587311a66024408b948106aa05d406180f7295d5206a4095cd8d721aec046548181220254a40808d04ae08a48cc5481897a4ccc9c95071984e0232699c26b0322184439883330d360294327950d261638ec83882292c5234cc3788de1098e520403a530b8d721aec04750719a7e38ea699d6291a6538ee58284bd011d1a6e30887310bf2194c0b9950d022a071c34d880686670a7c71d80a4853f194c952419184d618443988191053e0ccc1aa8175204e4e4a199d28120e20d4c15b83ef07ee0ccc0b68d330dd9309e1aa8c26a0e34c2c75c429f9e86098c3988853053e0294327950d0d2638ee29686132b8e4e4a349d2811c7641c499e84bd098e1ba4349808ea67b1bc475c89992b9941c637586ed097a266499e83ee9c7741c437886eb2c5238ea838c4bd098e4cf404783330dda1a4ea40879c86672664b038e3a853f194c0b992a52a1a4a049c994c926650646398826b0bf201342fe83c310a60a7c0488d2d0d26543408c8190853f0ccc13282291bc241c414f55cd86a60fbaae5c34d17f20fbc0b6817522724b1282ec2e920b957265308a6314da299c8098a6aa4e30efc93855c78d6e0ad481c8760ab8b214c0ac5571a6661bac2a58074aa7354e454f51538676454aa33ca151432404c50953a9a8b61adc309939320720ad496192fd0c0e52fa65dccbb14f14cce37882e90dd54c761aa8bc4a54b49940b9950d28ee022a932c091012657d25eac3c31bd909ae135800f0cc20a4c82c85e72666) (ReplayFast.packedGroup 6 0x3dc5d7869706aa05d400a94af08a600b48e783f9184e211c8a08ddf0d6a32dc6178a6e996f0eec4d64c2f82ea0d5408b80c3018a4cb46178cb7150130be4408aa0975f1b041a9801725a61f5c7fd480984b63ae234bc14d0526199407b80a50d1f1f5c04684e11c490a4e0cb868f27460a4a347c0f7029a18c400d8175002a182c3ea852d0a3e2c545d7463188a645ca149d3a9032e053407b82930d7e1ad4022803f011e319c28785c98a9e164a149c75104824ffc8b9801884831f542758718832f053407b884d0ca23e3460994ec829b03dc0a682930d7e1b0435e819702e6071434b413b8d6a139c2f392510ba6203409d804e832f03dc395868f01ee0a4c35e86c10d7e1fec0a681970cbe30bc02285c9241605d440386311019065e0cb868f01ee0a4c35e86c10d7e1fec0a686751c6238b42bd857f02ea1c84a33825f077e2f744b984651d8209020cbc0f70e560a4c0a6864f0d1e216432680f70d7a1b0435f8eab185e20244038bd3022e065c022468f81ee1cac34749859662377a347c0f7029a2614701857b0d1d380e07b82930d7a1b0435f87fb029a30bc04a808f02ea1174a334c2f985e02146f88720985f30bc8dd8721011a35961878c26985f52dc1899070930b26140a646978122022c1aa94668d1f139c33a429381ee1cac0a6868f038a05cc6b294770cc6194c07b8293178a0d546178e2c852705343478663052607140b98d6528ee03dc34b81c30c72380c0458355018654c481380c50a4e51943ad87a310562a5c4408aa89c772a544408aa69c073594297814d0d1e194c07b8293038a1a5c76094650eb61e8c0b98b0b0cc6024431c84e10e3e12a42a991cb21d23e8c09b882b1552531452a4d65829a1a3c0e280f71aca024404987df06a61cac7fd4d6581ee1cac993468f81ee05343478d650e56340c68a8f310ce9359607b872b0c9e4ffc68a92150c9e516ca0e468f81ee1cac347469b84be5212347c0f7279603dc0a68d0327fe4c7c8a08c27238a0a4c6b288590d36121434788068d371a6c1494d038af615fc38c429381ee4f2c07b8d030526053485481c506f21cac6818293215203dc7018e3b011551b655192af0b8142a607b814d1c064e8c3088d649a0703dc9e58d029e63172427693ba9a0703dc395829301ee340c3fe83550ea2138425e89a92609359633a92171a29340e8548293029a03dc9938d030cea34549ff9513242d340e85480f7052205340b981c51a061d446ef83f101ee138407b8d652321340e0e181c51a0535963318d65292a3cc45405327a1520a4c0a680f7260a4c9c0488e3122824ffc6139216a64f03dc149814d263e05cc0e284e1264e519eb0783f6a15303dc149814d0ca634549ff941d2152516e3e782bb0ec6309c2978044a83b194ca5a80150ea142a607b8293029a194c9ff8d15263e450461390a8a38b0c34184871aa2830c3c189871a930b1a1c34588068527053407b8095290a15ec2bf87190e5a4502120c2c121e905360a680f704821af435a86c10d7e261442c8bdd05262f6c046808b0fbe1cac8dd429381ee319c149498581ee090435e86c10d7e47145ed8984a38b053430880f704821b0435f8093012a023c22e950ca2cb2a7488b8a1284834ea41204f21a38a2a426e2c4ef200d0a4e2c7941c848303dc120814d1b8a184479087250f2e01a458182929e43053407b8241012a0a7c407860b02ea023c27587190ae63c8412f505da9562a12790c5f90a260a0c4064dc58f9a37126a3c1731ef909069d480f70e56090407b930517b642a21efcf2115a509069d480f70e56053430880f70c1e4e4c12093ff2a1a41743a8878d0a5e00643e78dd284834994701808a829b03dc120809507be1afc36086bd011e05d43058549029a2ebe76086370582066c87a414d84820f7c07b86c10d7e023c0ba860b0a921af404a8093029a471c87a8baf1b4611725d1c52d0f9a2dba1efd16507bd2c6e15883f487bf05341208e030ffa2e8c047424181ee0f7c12086bd16362f6e0ba95911a8d09060a68bdb0482112c224801684830f7c07b94670e4a1cb45ed835301ee0a44a2d94831d820902a33c14d17b60d4c1ef80f727fe112ca2dc2912afd2f6e0a680f717b6112c9d193fe97b72f6c9d1c72b01ed2f6e1ef814d01ee4ffc9d1930502e603dc1488bdb0c16128c99353a382e64e8a9ffcd15010a2d9c38d53a381ee0a443058ddf0a9214bc31b875103320d547cbd4af21b50f7e07b872b01ee0f7c35a86bd0d821afc30d8c671f2d0f7e0a680f727960f7a6f8c3190fbd0f9e3d389d887bf380c9d187fd07d2182c30e83e728f2128c1ef8319062a1c8a1f3c3e722fe37c48d0808b005d4e8e3a887fd07d218743058df109464c12996c881153907960f281c68ea3010c022871e829b03dc0a686972a1a2c6c3a893a3265a4ffca2d872b053d516e00f8c671bc209648e5854f283b13948d153ff963603dca3c8d9b160713ac58153a3812a3b04392829f27fe51f437686eb03f2154c16093a2a7ff1f347328ea709d637ea58dc0f70d7e1b0435a8b1a8ea31d449d4c35316ae03da3a8c75101ee053434b950d28f21cac71dc4e126091d4607b814d0d2e1d44af5872b20b91d4634b872520ba40e40b690910ea2182a34bc8230bd721545ee414d81ee053434b85eb2a1a57ac6cd936f1c76)) (q (ReplayFast.packedGroup 6 0x38436192ec82c31994333801881a3064c42380f1150203440c9884702c219842ee8b75202e2d1c2538c8d22d2522c26f922b1d0e4b34a658453056e0d4c66583ee894f00b476589291d0d05860688193109a1f6c2f98731099245f42538665261605d43058e1702c12e6e2fb8bd48fb703440c9884701e229f43ed8ecb2c2624a4a7647db94ee29e42f98a7b2a7a2e6c51f9055144a4d1490e84ab0fb52e6e1f5953e925319943e8852d280e182c361878e90e724a4016887312461b0c3e8940695f3005400c803e83c706540f14929812657e2439c02d0aa224a4491817517c103460c9884701e2034417188730bee172440683c3147e2a0457c8b75026600cc2648b9a95f321cc06882e30bee20341e1819301e2211c2e48a3f15022be45cdca7d14f229dc82a8a2490e703441718193108e213407888730bba2dd48278c8d18162e6c5404c0b8d6e45f25cdce170bba20341cd8a7914fa29dc3508d2b095616d428a80c521860dd2439c193108e03c454080f115f221cc53b83eb2b792be62f980d105c6064c42680f10992129c8be86150b6a024c7d486b726164b94abc884490e717cc06882e303262134078804f10e6419c30a85931f52258a4a3c6b702ce05c481c95df06ad24567d48457010a303a068c193108e213407886610cca03442fb85c91502295c51f9345144a0e744e08a770e62129a372c0e10b69172607683bb246617dc1dd8af900d22032068c193106a198442380f101a2172435b89bc8b9329e453e8a57141229c45408a770eee172451283eb2a0d17261a181011a6d034633286610326213406885c90e66129e2f984c922fa185464485930a1503460788193109a211c33284a71f16199c966887304ce17cc39b880d073629e44a689d314fa295c5048a7b14ea2a0453b8a3f014a4db43d2836505de1fa43f587d901a2161c59245c9809e17cc39890e50c2a164a253c87307d717cc5de41938e1a064a1f0c605137a16bc3fd86c3018602321bbca8106eb295c8798a3e8327064c1ba815901e2584c1f0837710790f863e894ec86ef1994a76437586ea17bc32895d886eb03c41ba8617147e2a043a48f2714fa4fb453b437581e20f840c9837706ea430c606804e87c33b24330894710790dde420883f12c6199c0ad4375832603c47d485f3100e0b8c333883b08ae0c448db86150c0626f42c9875f0ff63224286805780c60ba402b419381e2064c04980950cca210441e8b670ae615e430591b706ea09fc1f483e107d61ff41bb84a70b9217dc82045c9972e1b92253c3b92a510dde30b8797066a0bb40ff823d0d8e479402785f31c510dd60c9866501e251ba0c9c1930fba20f441f866706ea03c4a76437581e2115a1b6c457107606f430584a71ef9064e30680f10b9220fc2298617032617dc6199370832703c41ba87fd0be6201c40581930e6e0db41e24375922a185c07895cd0f2e17cc403880b03261cdc1e2837506ee4f1c8db4915922a1ff405d86e58be6064a2e4c0f106320c4c42086610b92185c2fb819301c2202c0a38c33100e1b943fe8f43259a1e5c54080690c2a18142c9850d1c92007c1ab8ccb07e51b9664495cd0f2e01a48db850d00e6164a0c9c8070c2e16d40c9906a8b931b9430b85c90ffa17cc3a4880710161e5c034921d06da16d22e4c3190dca185c420866101e21c34644804f25021e5c2f9929b00d2172428646e581e224546a986e50e1b17cc60546e5878a34f20c9c8070dca16d2078c84f01e2064c384c6651825064e42780f1216242bc716913b0032005400b90a32a0601149df920702020e8c0c9883f086e113438691868327005400b801903261cac3a841938e122e6a078c84f01e2199482c82e3173503c60c980f11c5a213c00a95e3122b34143a4c7311735064e716884f0326199482c8e5883271d2407886170c1a38b489d884f122a113c0c98841107e013c330830d191217cc94d91151a95245600b884f00321b1c0908f308e9303c4716884f1d2e1adc36286c32bc625dc48b808f0e9220fc22689110be634c4981839b264a540c4e090f08e931b0c362808f0c1a1d24022803f0be64a6c034913b1ff503c6716884f0ffa245400d835301e2005c3328e59907a15e476140f1909e38b448a8e590ffa185c1a7801b2276113c7c6883f061a41c482d80f09cb3578c00b8665198524563fe8e2d109e24540608e592152199441e86152af142a64278e2d122a1ff40608e590c2e02ec00e913b002a3df42278651107e0c34838cb9b1a97352c372906b8f2e01a26a5c5b52092352a72cd5e3002a2f863328be0922b38b448a8665011e14a482c8ec2922b1ff4716884f20e2578c00c80a720d6396448a506ba276428c00c906b131a040419c8d37874634da838d0711cb30efc2f98d3083270efc427844f24e20cb4420848703263962838ce2d1e62023489d84bb0be63fee981921c9e63540c00c80a700424aa44954e2d909e199c85a4e038f9e42e26efc853100d33de40784a31a2930be2978ec2975f1f3c3b14927808a010c04687510e421af43ef46979cd6299a149c60b031e1b6a0cbc0f7029a065c33384552c0a41646f18f8d108e4f2c0b984550122519c1a68ddf1d8233da0cbc197029a03dc427844d124e41648e7948f18f6199400b801521d5065e07b872b029a0a4c3328661032e) (q (ReplayFast.packedGroup 6 0x20d62fa86170c2a46dc0608b5f0faa164c41a845502e658143058f7d10ca128c71494bf239607540a382d908fd37e66908a52906b18c45b8801715f214323edc0c1106a132475e8ae115ce1f6c8db8615046e37e48d9932914fd37e699987350e4e37e451b47db81823af43ed861726551f6e41a84c927021f6a75ec835099219848db86150c2e3af411b938127924fdc9949448a7ef1ae435d9458a79308dc99986f30e6a1c9c3b288132b294e063028615236e0d346198d4b083252bc2d78d169d7b46dc1628617106a199c33286390fb64e049e4801505de4c3c574897513762b1475e8a1ca793199c33286612792058400b8c87004224acac4888ca7931324ae693330e6a1c9c69e53818fb6185c30a8835099219842fa92250b6a038468b95cd22fa1cd469ed30f2b29345e333866502c2005c97647db8c0a18548db883509921f6c22694bf2aee0b6c16f87fb0de51f6e8db88350992199c33287db014a114c1568c27243a180c8db84c908a6573469e933309f6217a3edc8350cce199405284c90bea16d407086030cce198406084532b9a34f48be885f0e6a13fc68b87daa6c71c9c82048098e4e31848a281f9101139f673e8746a5af589c50a48098e4e1ad48a28809239120e6567883915c13af633e8681039e07360e68e629073185c41c4b738542145c3a24b69909629fa41ac6670cca16845b487a30c2e3af40b0901d002a005ca6b80211256392441a93c90b0a23fc5b990529d7b185c9b092d716d21f5c65c82ef0c2e4b343d186610c721684628940f29e6204c9a6948129ea2ba45628aa715a22874af6868109ae3af296bcb690fae0c4c30b883b0f4619842d092d70976507469ec605236e52f469e52d79972185c96685a1283a180c30291b7184e55dca5e83f30ff602341fc84a9099e207437f8ada8ac7158c8294b698cce199430b8b6902c24e025b4cb690c2e181433092d706a2039c0618e4b18a24d86255934ca5af185c96692d709564d8a96bc61705de2da496691b7058a180c31c8c5125ae204ca79940f15c649f45748975158a287493a87a516461a04a3c87eb039e4fda96bd32729064d843fe4b698c2e199433386610c722da400d801d002a34f42d0941d01564b342d08f8b1e261cbc12d871b0d3e4b5a5b4c6170cce19945b48161002e51bea6b89399272321a5b4c6170cc22da4a374c6fa64e31baa37d2cd0b425074a378f12a83b4b344098a6b14a60cf4a0e5483a64e501aa40c813289d3c4e4098f1296d303042298b69107d51e629f867ca8df1cbc12d868f0d821c6aa2dca6b1d16294a9d4cae30d462b4296bd2d7275214fc987867d1589507665c87f915c62ba45628aa726da16742c393a89133226456d540789c212a29dfc69f0ff94ea696b802b0ff2124425a88e5261e487e93e89bb15a2487c52950c18e7243029b6cae915b62b443d28e48a65b1ff4993c6bf0d820232981c72f052d4bce3d28b230fd60b348ab52e5889e1f4c4215281ab7e3dda149cf0d012a14b4149808f0ebe3944073867725e549c611b8efaa467374441e845110c944ce08083a7200244ca915c1710c15485635b933292531f442968b6f1251482e31f8bfaa38b2fec7f1514190963a5a839c76520e544564328600a1e334646a14433846e10ca85ccad5199a2b2285ac6bb045a1bb2854c0ed070541ce53c911914ed41c61a98017056e4b4c1f7506b876e433a833cad114a63c4451c506182e23df282dc7cb107a378c35e80c1236e185c9c68ffb10ca41662288088a0831ad44078c850dd658a4ab8502b8d7e1b040454d1d8d7e3472371c6e300d13fee3eb91731e6320f422788649e4f2ba457189d915a139665678aed146e29a4ad68a509c83390452f4e498ece1fa26d9c83f294e21926b1c6650cce02226a5c0e718652c0e35f8b03003134f62299581011934de1a990609997104c195847e96d346dc30a86170c0a0ab4a5f886483c71ad426194cd03c61ff241ccccd15d9090635f8240906b535c5b48c8686ef1ad4375933322f1078e1aa875081e307546b140d181822d7c3ea863110ca36ca060c0d1018219846aa40c18be603443958807108e4894078883901821af43e58b350e321c6c27082030086354c53e959d1501030641c80d101e2078c60781e301a217cc912872b100e211c41c884d136203c41bb84ab09763df441a80c10ffa1a7c69e8a7c906b17cc39592251a6e2d5c1a795871501078e06885f30e56201c4238839109a26c407886650cce20d48dd83770976078c04686c116ae080c38d41e38e5626c41bb85b30c0a078c6654d3d950234ac53b4ccb8e5626c466587fb0186392c65b930f1501332e8dd87fd1a2a1c6c6a980bf09ee096c83983c486ef0e6c2f985b50c2a03142c9851521860dda41cc5f301a21cac403884d13624f2c66588390c6234f404987d509ca46f40518e2504be1fec0479345050605d408b85110b66030a69ecbdb1a6f34dc25d803f008a4a6a69bc61525da164c270850a907303449e585f30e56201c3328667107220d48dd95810d1d341682785331efa01c47524ccb81a22cd43e586bd1d9600b41aa89291bf60584afa4c8d84b61c82619c34d231a106416d83f4981f1f5416e4c0d8d7e023a5f0c01d06aa05d4acc8b47822e16bc06147db83c634b2253d02b2535064e2da8615137a) (ReplayFast.packedGroup 6 0x22c8608f0d044a0b946d28243194e4e426d2c297079211444224ca792724dfc7048a3d14b6281caaf912692732a9c50e8a53075a449a464c017127121ce06080d10326416c6a591b7058a185c494962f2b7e428c4398f77190e40740538019240e0eb419d88e3006a008447d810116b62cfc8929001194e09345af91331cc61e8c4648fb0900b064c6a580d120b6185c30a91b7018217d42da8be105c6302c6d985931b4a35244024db3812614b47614da585c603142c990e50a16013426784f1191214bc4ce87a31cb23e2c44c86ff18361d3c5308ad107fe458a5f0c0d1125258bcadf8be09a9703446a1c617018234f63e98d1d9e622112679c3c9052d201617185f50b6a142c28a80e1026230bc2e884f08fb7546c53b43e1957629841baca13153a44cc7f1419381a2199433387db236e1854301859306ea064c62883e102c2019c00b8015008a247467943e198a203443018375236e199433087d327f226f403182e90d7a1b0c6448d1919e50dd68db86190d6e474c81c8efb0fa620120c9c1930182185c33286150b26180c30291b70fb6199c33080d12092345c3e982af27f226f403187fb0d7a1b0c3628c89011a430472580c307c203142858db3089e2a0497483749a2f199c332939e87c31f4c1f086c51379064e30a80d10bea16d40708d170fa626f4362819299e7199c33280d1018243046698067002e2be48fb80a499a7023415786c5069e4fca665c43b2265315639a91d893732b6c525881b14c520661d083a714091f6e30b86670cca0344016962f02c2321c00a80210c3246dc30195c70db734d495040d18c1a03422a8cdc108fd03462a880d084f709ec12f41b386a20df2068c1b301a21f6c30b86db10320b8ca728d6d236e185411b93330dea1ae403190f090334d8c39386b51ada501c6a987508db7206430a861701a206cca7287db0db61e8c7f08cd3106a3b0a36dc0c1107a2114432846908ca113c2288e2327661b6c04786c71aa52066060861701a206cca7287db1ff6185440c87a30faa4ecc4dc88358a2e20d24dcc60b02e240aca0387fd069e350a40cc0c11ff6539441e884510ca114423484651606388c6a1881913712d1e6668acc836706cc2a8c4c90956185c9a641b381a2030430b932b0fb606cc30a91b701a20b0c17193330d76186435c8d430ff6185c06085510c1612d47be8e170a16024c8b485f5168d154605593330d761a7c16180b90b6a17d42ed8dc11a7a08cc37a876500c60b942a887a318aa0e6c5798489106e11fa62acf8b0ff24c3ca79941913f6294c5358a1d154e520438091170b36135c62a4551907a21144328469089e099414b435784660a5a161c7270d6a4cca0d9c0d10182185c995861701a21f6c16182e30366385c30384b506ae142a25ac57509463df20d9c2c30c2e03443ed860b036602e41ab85b4836703443ed904f0c16030416186171d864cfc7f081b3108615444328357051a48721abc5a10bea4c3c25a42c38fb60d5c3058e170182185c7fd80d10f2e18548db8cf30586332c00e95790a6620f4422857510ca1544236846524361cbc6d282ec99e7007c29980b50aea44ba665c7db06ae182c06886151a3a548241ad2cd10263c9a1abc0c10c2e1f6c7fd80d1259a1e5c8db8357003605c400a82c30faa304c422886508da11949e182ec86af181c3ed80d10c2e1e5c8db80c11d8640ac99f87fd10820d5c43281fd04061544397832f27de1c7c5c384fd243915469668f128a473f840de8844851b0ef46ed417780e2148c045817681a31f6c068828d269e0ddc19ac4c9069a46dc30a8237083220d441c8ebd231a41c400c85af25d90a3e11790be851b03441a693bf051a12ec2628617259a46dc2d98c33231a05d4106822b0da6245a146c0d1069a314430b8797236e185441a828d0aa205d46a5428d869a106441c82b10456005c1f782ed21a646342268335051a16bc14780a88aa303441a691b7083220e441a86150182185c3ed855118a224e4582808f094a2d7c2b990c1046245249314939803251ba41cc4532a8515461a680c10c621ff436086bf0c2e2d7c2a887d529ae2f6c49c40d18182185c06881e199e62b82068c7db01a20ddc26491b703c216d441c8ebd02ea03843058e170aea142c2868735009d20e606884c903c216d406287db107218545ed8ccb0eca45c41d0833b257a1aec35c92eca36708341b34be180324bb20f0c7db01a20ddc2648617236e186406085f517c23af40f04be18bb617d400d8be09d7b0254264930b160a4ccc11682b106a64a22665c0d1102620e20f0cb5f1fc21f7464c93f703c2210499988650e6a0f2c665483986ee185c8db84c915c62ba456d86a90f4a20e4714c5ed147120e6119873526661bd435d86b900c60b7c87a897686ef1324393837681a30304068883899e72bb463c8ae6906b11540b9902681a3185c9b0883501a2185c96685a1102612d69668ae315d225d44fd89bb158a2b445298a1d15b61e941d0910d0fd2329412985850b0e513c24684b511ca362c90f8bfb09b216740638f4a81a3185c96688130fb6030430b8b5f0faa1e8c31892cd0c2a2b8c643845502e6034430594bf0a2e0a843a148358fb617d42da88350c2e17d46798617269133ce5748adb15c61e949668cf30b061fa2679ccb9259a419c56d8cf3289d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c3fc869f0d4634543938a76900b1a8c65547db8d6a1c9c68a84e124851b963eb8453069a20fc4328beb02ea4cb21e3ca7d14f6198453883c70c72158ca078be91f4233b419ac33514f1158e02b8a6e866b36a4591410399c608543b390ab19821f6465283cf0b2a3c147d08ced21da3e1c4fc8c8b0206225447c8f3705521ea419a43e18b2a32942588cc1157a2d845cc8d911c922c442c443c787c21f5c02b86610cce199431c85630e4e451435a825b04ba34541e3868f10121ff427b84f3017602fc0aa949a8ac7158c9578adf149e2b3453386a31d15158e31c87d714de158c5268a49203e1a8c434456394f6158c397825b0e4216c626785ad9f4229c22b1ca770d46338c77b8f031b7e3a2a253c72f19190f8622987d7107e0abc4324375957e2aec5238ef714590cd63a185631c710abe598860516b90a4e54488811535082e35e80a283273e2c1c94171812202546f186bd27fd050e24281430901056e0de80d1896a182a060c04d0531021e4e58b07138d015e30680d103261324262808702b6232402b835101ce185c15782e30182082c149809302e246dcb0a80c30b5a04442538805009d0a4e00a87d1052646da105c0d102b6350a060c3750f41015e0c984c902b6232404384c50976034402b80c10f460cd404591b70d8a0d3c159822b04164a3c12191490fb50cd60c9808702b6015c26480d10c2e1b9446484ab294503060c9808702b6015c06884bb0c2e1b9446484c909560304a5195bf011646dc91982e30d8a0d3c03782b304562cb41bd838104164a3c2d88283094d015e06884bb098a185c37284c901221f4c04693d7069e015c3d0415b810e0344332866702b60d4407380150fa60cd21bac2eb05d2346219ad1b70c0616bc734415b8cce19940c984bb099212ac06883350c2e4da4068819309760dd40464087810e056c06880c10c2e0f848b485db0ba2044469e801487c30f840608193010e232425584c90c2e03440ad82af26820b8c43987a30fa200540ce91b7058a16b42538899009a329c01d8ebc9133314444c487387c2185c0c984c9010e056c6d280d1055e03042fa80e1108a20f4432845108d211bc00a81530a5a413a1f0c0c10c2e021c69e80d0855f00b44394087832612ac26480d10cca056c3338015005a185c0608661010e0abc9a0889907c218e4a078f8b125244643b291b70c064fe2494cacd12c2269c55d8a4914262b4454e916519963f8a1f0ca6714d6356453042af8cca199c00a87d30d7a26f2043c0c10326132430b80d10cca056c33380150fa600b426284ab0c3201d43028603137a0abc9fc869f0ff61af43b2806305ca0ba4043934101f23e2c1f0844f0636090c1ca86d126f90f864328af52bfa20fa0adc0d102b60f84372c9291b650f8606081930992056c46484bb0956034430b8be12b7e022c9a086e507c2176c2e69233099e1e8c72c46e581a2064c25d8be10116185cadf815b119217d46a48c6e87c346dc162819d099212ac44c86e50f460f8401d8e9e87c33e2c8868939159a25844f389a707c131be17184c9098a12ac2fa8619094e01d402688990dca1e8c628cddb0d42517c36a821b25fe4f347048a348dcb3c343b286e497c3185c06081930992056c46484bb09560344a398d3d002d232682d80d086eb199c33286c5002e1f4c4de415b81a2064c25584c909760cd40ad83750cce199468b87d3011a4f5c3b288990dcb44645248a6110362b421bac6670cca00b4b1792a1014e4e0c643415b81a2064c25d83350cce19948a0815b0976132425580a5011a41cc9eb43358cce199435e87cb2806358c6fd84f518dd064e06880c1032646dc30a861720b61b946288335003a0d4407385b50bb60dd417192150b5e201446487d1052523262c984f121812016073835104624a7c9ad8d188b5f018c8d74375805a24a486d43358dca064c06883350bb6515c71794ca866b1b9462880d10326416c30b8615236e030419a82e31b6648542c98805119206745f087a306ea142c2d78c9486eb133c1ba8cd3959e306c56c4c95a42a26a428790c1011608c4362834f05660dfc141820a86eb30bc64a87050dfe00ec40987f50d423ad4566896113ce0dd455d4c9595924e1456b4c2f95a2306c56d4be1a36e1864a8b808b09e21b141a7822b0566142c5968c94900b024461784f119a6430219ac6170c2a034401689292c5e56fc5f08335014e0064a6b8c870b5e1a84010924f041a4632372c1931a96034482d8617236e201443982e3242a1b948b485db206e1742372cf31018203440c9905b100a1b9430b8d4b10e646dc16287a30fa2396400a803d033a3c9a798c193100a1b9430b8d4b1b4b034443980c1108a10dc6d28ae714a229a456793ed15d936967c58da526fe382451e8a5b222e281a6d2caa7143a294c1d68b3e90e724a4adf80148dcb17d4372480581a2064c82d91b7100a48742ed887305c648540688193100a48742ed88731b66030482d8d4b0c2e46dc16288c9033a36943d18e59007a3c9e9c88ebd91323a7e7c58e9f2a3e4dfc40b8e0917be252451e8a5b140e2984899840720f93a7e7c58ae912ea27ec5628ad114d62a9c50e8a5322663be41d68e9e9cb3226437f86a11bb72b345308e0915a1369606086170326352c43980d11b66232482d86150b260b8c8db951709e2) (ReplayFast.packedGroup 6 0x27bc5658a4d191a3e1c2e188690b8131be2ca8f0517d21e9459194dd17be087c64a85c3263a4df41c7925e843f2f7c6718767198207a43f58269059a0c8c59288cb1f0e22cc10f43e199722aec1f08abe820716547828be913d62b545648a4b18de040a68bca6719972b7c56b86a900ae3a4a36cc6b70f121b645984915809a245224dc4b10935329ea028a628ccf0d3420e8666992b18fc43c88ed1b5633a2646c59513de2afc56f8acb149a18fca958afe98df27ac56a8ac919822b5455e8ac9149618fc31d87d91f0e2ca2628c19f00ae0bbc5448a8d14de2d8c9bb8a8f165a2a4241cce172459199e41c8b308cc31cd46f5419f85de02f48b986310fae42cc18a86610b2a451453b8a7513a6264c4a68a570686067c26785c112de18fc31d81051fdd199600e86bf0e46128c7614661a166158a0cfc91d26ba1fe20b0c7250d6a345205ec6670cca02f40b0901d0cc2481c31c819f014e015ca738017002a23ec471803500422d662ca85a516f651e44408ced1f42337c7b98681020e135c0c189e510d2093c7474869820a135c26a8107169e16543508e7910d21ec4886419f817a1994333801702c200540228067123a067c8754867804216c600a801728a5067e0b086670cca005400b8067008a24744958661240e067c8c38343014a068602b94e726ee535c3518cce833f199c3328161002a005c0338045123a24ac01f8021014a212c9bb8c29089a535c491883f0ece1a8c3d187e91e2232942c1950309561cbc28740bd817a067c02b80f7034231ec427866114e2015c31c86650cce02f40cf80f70d7a16c443384cf1f41219e3958d148b63015c0cf80f7017a068463d884f14dd068602b80f70d7a199c332872b27fd067e05e802d0cc206845b187d305de18e42d88a9b14b62a9c55183431336255469a8a9d1b021adc4098fd30cfa1a043b28e630eba10ec0cf82a107b916c643380bd005a16c40d08b630c722d645f0c2ef137a23262ca8d8111023e846768f050cfa1a042ae88c8937b27ec56d8975137a29aa5acc867017a00b42d882ef0c722af44ae89e314be26f61a188738b2a1fe43568fa1280233b2433c0bd005a198402b85b103422d8c177863912a2275c4cb8a89150a2a3454a8a590fb72a4412ec3431b023f4c7f1825d09ae2fec083843b0b8655341cc45b1817a06845b185b115da00b453483430cc2015c5498aa50b2a199c332907b275a1f6c56746098b2a36047e994508b63068405e8b630cc200b433386650b62296c5518aa71a6a2a743ed92b08b63219c2ca80bd0d7a06845b187d3005a0bbc33386650c722fa47d08ced1e0a133c07c891d1c7a090c187875d0ec61d942978609280621cc4de881319da03e42ca8ae91472337c0838a1d16b216c45294b598b2a3c14a858ee71cc60c7c3418f5b13c926f65628e4119be0d449148a1090e72fa452f8a6714d62c5c51188150cfa041c68491471cc5219e05e81a100ae2d8c016863915122a4454a8a591b023f4c02b802d14b2198454289510d7a1f4c33386650c720d0c12e84cf123a38f4121830f144e1d743b183a50eca14bc304905d072a206ca0180f9148216c606f93d484bb171c72e890e8343158c0d0825c8b5b1e24a068b9289a71a84269425d8c7202f40168661281e0bbc52b825d14e2253453c859519da0d0c0828107213227d212ec6390cc216b20d0c0bd00ae198431c81a110ca31ec18a8873123906862b180bd0cc218e40d083150b6224720d0c0bd18f6219c05ec0570cc206845428aa11536097454f80bd05de2a8c46e95c316464ddc54e926d0ece338c72484b10fd64a7413482c70b0a0afc6c841a184ba02f41778639137a2d640d089b315822b7c5748ad70d5216546c08881173233b4464868083432d744d78abf15aa22046768fa10d02047426b81a124692d766768fa1281e1b965f4859518f22b6c35486e515b52d6605e80570cc209749bb8cb916ba570405e825d0c720bbc4de937719da503c7d085951e0a2fa465c8be1157e2b545658b991cf221a45ac888097c302f412e8b5d26ee32e4404ccab14c613544044b5d889e0aba4dec05715122a3c5488a8d165a4ddc4de4b2d8f4a2a2c3b38ce3194a1fac59195ed059a09a4896425d8cc202f4859825d1623574455044f787620cb412d930284bb2c4412e80bd2166199c33286610c72015c7d084cf09ee345434f86b52692567a27bd0b30e4e4b3440984f68d1f015c57a425d962202f485987d7089e18e47d084cf12fa09743478d650e41097631c8fa1099e129c3938797259a01a4789897d069a2c2c0ba825c9623015c05e90b315eb2a3c54889bd98f22a52494c1a3193523260d0811d13c921ce26785ad14dd13de9d4959e84bb4c9c046872309520c3c30483f6817b02f4464805701ee1f5c33386650e4a1ad4753887327fe1c6c8e7825b04ba211c75c84f709e61ff434784c7227a02fc05d83c502a2065431b48c994f602f402b8661032e158c44cca5714e216544028a7690e7015c07b86670cca1f6a05ec661017a29c21e3c5971e9223c426c85850cf902f653d8a7d078e02f41e385630c72503c7d085950b862fa43728a7890d3135408381051e8e27d43bd82130da51b965cc86e49013298c5cc92be8dcb135495f43c794f6198453883c70dca158c31c86670cca16547d084cf14ae)) (q (ReplayFast.packedGroup 6 0x1fac17a8e6282e304f40ef845502e2318c41b91c882e3077c22a813d02e229f453f8a77096a077c22a824129da29ec272841d069a338c652820d095624fc1bd83cd01be44bc27e44b5817a077c22a8241027a29dc21b84b514f62bcc41e8767194a12ac31886a306aa05d4410860b16e60fd2318c4e509fa1b04391824324d228fa27ecc0d160912d622a92d3002a006449195031dee24aa120c13d017a015c39791bb048213941e8866518590f463608259053d0f2619d8cce84bb1d0c3b38a7683bf02f442287d517b60974a6687270d6a0a443308751097a077a12ec0bd108a1f545ed87a31082015c09e817102e640ac3058beb1efa12d44108b310ffa122c1f982c506720a841e4872f04ba49cc53789f3136625b456f92af159a28d452785a70d4612cc8768f2d01ae322c7638b1e879319948c8425d8e5e49cc5388a6f0b2a00ac2d3837517be313c7828a3f1e5a035c0308c8b11da2c7c80c84b682e31f54052413d817a015c09e80f704ba1cac0b8425d80ae04f407b87d7017a45cc18a9145162a4b3422793b8827b02f409e83c915da0974573844f108a1f4c63c8ae0879302f4404825d827a29fa0cfc01d19a904f605e813d0fa6097468e413d827a097405e8ffb066a067c5888d1d061a02540488b450f46445417183c915d22b7c56b8b470d5234ec52788bd0bda28d21e4c057027a097405e8ffb066a067c5888d1d012a1e8c1e48e3317be13f405581b10f72133ca2787050dfe24b47f1803b0d560f4227ec25d017a025409e819f1622024468e8ec309fa3df470280b489fb02f466a43c9952a31e45474335a07a29aa12ec4fd017a04f412e8b630fa618c419a8dd1086e0c541858311107a207c9978527017a0b8c53c83432736289436e8af3072603e43dc83c90ba11b768169515166113f609e825d16c6295a1e4c5e909fa0a7414c8db507910cd612e8b630669199663a8e17107245342854631817a09743e98b63033e45cc35e83150e46139c538425d817a04f412e86310c02212c53e813d04ba02f43188601109629ec09e825d0c6202f4300884b012a0b8c048866514f2348c2678c5d0f72145c64281b10dba310c7214665817a1804425809114f21e9469184cf18ba145c4ec8a768c63097409e8091012a02f48b987d7062a1994304cd050a0b139c3dc425d827a067c52d825d153e2a8402b8a850d5223744cd89550686371c4a787f90b2e21bc47e850526ee29c2282caa311ba2a7462f8e490ab6364212ed0b314e104f62298057033e00b412e8505162237443d180bd2a1a04f454889f3136625b45748adf0d522d1cae68291149e0cec3fc881710262d6c20287731916371c767413d84ba02f42298057033e00b42828b11108221946e8830d012a02445a287a32a1a18c437c8bdf0dca573409e8ae305224e1c6e38ae3135e25a405e8f2d0c121aac5ad881311ae2c6209ed50d18f2348c95584cf1bde1ee42e68113027a0ef409c829508fe08341fc8df88df34ab409b85ed144d141605e825d0c6200b4719425d84ba02f40168091012a14145ed86f9299a335404646f988a637443d18095017a00b45ed863101221b9665c86098dfe133c8cf4505817a31bc19ac19f14e1097605e863118de29e20cfc057017a067c19a850504ba1b941718c250c121adc6ab85950d9216dc1778ae913f625d44dd8ac50b7e26f431d8aff2b3e18ec35586ad10d604144b786f91929182602b80bd033e0cd428282e30dca16dc12e8c250d920bbc68e87a316ba345c5f485950b6e31e455f944114ca3f742df8c4f1fa621a43044b5d95c62ba44fd89bb158a2d7431d94dd1929314657186a92b3d309656d90cd1c6509765448a9514b22a344cb89d712a20bbc5488fe304ba18ec9054be194ee295c1a1907a8dcb1b942ca83350a0a015c0cf82ef17d2556c782891516b230945668a6113ce3f8c5f085bf0c762fea612c5b70d4234d4ae04b5994be4f9455d49158b6e5612372c0571516015c0cf8c248ccf34d45484505833e0cd401684530cce1414364859505de38cc36c86e515c62b7c409881711921df43bf8d090c7e21a631d94908dcb38cc5f48595079e1b944f98ae91ade205c44088131a120d6c3b991c28dcb16543548b990f4a348ca6e86e48db32b145609609157e2d8436c929d1ade0fe4150833907dd1b962ca8f0517be325437285c28db32b1456096091029141617785050db22b8c56f8d3515951b6636c8b4715d11b665f487a5164631e410f8ad087c30f845604667833e00b4347438d871a1c0a2dfc63f21290cd60cf80bd1ff5067e0cf8c510b2a0cd42df93770db229e48b68a568b7f067c2db83350b7e29f45338b63199516fe02b85b7033e31442ca8335000a02f47828be905c60bbc04886670e761f4c5b18a7914ae29d44e98a770d4239e41a18b99108a10dc9cd8a2510d218fc43c890109360e4c1cd891523bd126e31f86a10b2a16fc082870309362d3a434c5951e0a2fa45ac4667817a199c53d8809889e21a2333ccb90b2a3c145f482ef0cce329c5cc87a51a462c8c5ef94dd043e325440485c28ccf32ac52f4335817a067c628859505de00b43338c6f14f229d44e98993129a29fc53e8a7b02061aa43d286c91732348ca6e8335191b32546764c6f88a621a64258840820732e42ca8be91e0a040c5cc83e118de) (ReplayFast.packedGroup 6 0x4a9402b813d020657744b188451082539c00c8017203a1e8c4718035004221946748881189e53746e380c502fe1b244348f59124610441be83b321460324747417f8db6321a0acc0cd027a02f40b88159240e11540bf41718fa205c441e417f92c62114903926502e651dc1bc808b0eaa309a0acc0cd02fe056463186b7106e0de20acc0cd02fe1f443d18159017a04f4081826d08aa0f64053426d817a04f40818841066a09b41ecd4dd17d2165480e80150032005ca6b86310b7e23ec35094ef22190cd6053826da4ca05cca3b808b16622084aaa417f817a13f4066883d02fe05c6296817082ff02f4330813d014905c6598881f056a1d7a0acc13d017a015c0b887d1217a539c932817328ee056404588211aea0de20b8c0bd027a015c27e8845107a539c296860b103e57ba081cde30f961af422a883d011214b45d1938d04d90336066810303c103360818b11019a02f40b882e30206015c0bf421fac062e1a0d0c8bd21a209920bfcaf5066a1654971817f069227cc5608adf136625b41ec8809102616943b2843329b105fe9718595066a05fc1f083431ad2355a0bfc21f157d05c60818b1100ae02f40818171019a2bd4226950d027a05fc0d08ac1089a015c1ec8411069a2c2c1f7816d0d1e4d221ecc3d915bd068602b810302e2033405e8af502fe1134a86813d03420f842d88411069a2c2c1f7816d0d1f43f41178237058116c62ca892d110238cc9c38b5b11ae204c1208f0f019e0cec3be87f912d622121f0c595259a49cc4408c79217220743188acb030e16fca108bf509660b4ca4841a18b2a2af436c83e082ff26ec5628ae315b612d457440cd819a1a3c02b810303424c3c2d88aa3255e27cc5608adf14ce26cc4b693490d6a20241d2817f146920261a18ccf0d5e1ac440b88131fba16fc200877311b916c60668cbf0d1e03342d886b50e4e355a2d8cd3518f22b2a0efc3a114850686066868f017a05c4081813d089a2d7ca8687d503be10441a681a10032005c43341df83be2a8463c8aa283bf02f4226950d027a015c9a486b503be0f6456f85b102e6202244cc3a1149d16c600c85b087b316542d38027270e204c1208f0f06763cb406b87730eea333c44286af1f3d077e56096091025033602b8103017a05c43478aa70b2a077c44c8a6b068622cc35a8ae915c62b1409e88c30f461f54643819d019a0e9451c817f8e52354481196290aaa18da066c3430b2a26ec4ba89fb199e169c35786b119d212ac6a88a390df2313c46e8d0902fe03340c183d910d635e492b48dd910a322c43786e5020a4002461c84508a24722459d3a90ff1226605e813d16be10441a687d50342321a0efc59515c62b144dd897514a6077ca2d86a30d5e1ac4434cf871e5a3c5c67441df958a165402b8a530b7e3e1c05e813d089a2d7ca8687a30faa321c0b9902b03be2026760947d19d253dc25583531da60fda0efca5315d22b8c4dd897513f62b4493a927d13f2077c0828c9a8d1f040c347476b8d8226d236eca7b14de29e43548f7f14ad10ce25582350de906860b9845507e105c653e941f0207015c05e817102064ddc33081a1069332e4ae041a182e2015c05e81030cc200149bb8cb9109604f48cb84330ab20d244ed899b150a2a8454f8a9d24da296c0d08ce307423c044a789f88693015c09e8171017a040c9bb8cb91096465c33080050866156417183490dba2a3c4b489ef157e29942ca83430b7e202421b939b146619844f7896926ee212c02b9043107a19943d1876a9013156442187a30af21dae76194dd0e0202ac5a746dd997253d436e84b50e871d6459646dd843e2a221a4ca8d157a0d2453146619096418a219d207014e539c80e8017002a0064a7a84b512550d2e8408b31103e10cc674434995aa16544d589eb12ca2b246348ca506960d24258886b001a21bc478890109b636447d087ab0c7e22421c6c2db0581040e53f8a7b14e205c40818ad70ac629d43ac85950b7e2fa435489f325be0d1c1a289f5071a1712081c10314f518c626b8630820705c402b810314e229bc120821f14f212d63d28bdf0b2a1aa45cc94dd16462fa42df825316a62bfc67688b3192a1d9c671952b25e5087e55e86a90969040e0818a708343348c54e926d0ece338c25892f309b2230c45b4103820610741a6817100ae06843648af717ee29bc2ca82410cc2165420e834d157a278c5b0931728261aa4a6e8b99129e08d45a7893f06f603141db8f4b142106860b8805714de2fa453c8a770f4a2c8c129821e820705c408186c90ac616545f482410342198653c89d30f4a1aa4a6e8b231732094c5a98c8c83432af499a8a468207015c0b88a6f14f2040c0d08a7689fb115442241a18f4a54ba0b8c13d017a05c44258841182611342289207230e005c00a801906860684495417194fa29fc27e81710cc2525a0b8c563017a04f40b88c0f09fa02940ce86dd14e2264c4a68a7514f6274c2ca83430ff21abc35887431cd60e4c082886f0cc2289412488910b0a18ec33e474394f60d0c2ca87f90d621abc4e9894d132606743648437087221143d186e511ca36ac2d246f98ed60c843f546e597f62c7c0828ee48dbb05c452b46618d6a1ca46f546318c763e8227ec05702e229bc44c8a7a896b2a6c66b8a5e848300f401c896f1335077e3b38e490fb2))) (q (q (ReplayFast.packedGroup 6 0x40c0a8939904ba1ee41948451033a477c0008b310f223c349c780ab03fa06f441385b7099e0b141e9937326d603142d3859708661a7c38184551e1e1ebc8e0445593c62b043d78b4e886702f409e800503420794228825d14f10f4e8ef800114fa29e47dd8a750f5e1ec47878a5714ee1a84a7a88791226192c33e8e631e0228fa0fec005017a04f40d081e508a2158a0f2c0bd027a0014081815104ba0b8c0d0884116c6207c1e986b7172643dc37587fd065212f40fe938f128e187408881e487a7097408180bd00ae00146e88841103e1e8c5b1813d02a206840ce8433247a3abc5df852f1c2e31d407c810f00820f4c8ef8f8b21822cc441082c52a3a506453a8a7d14ae0c743f78a791f7600f41ca82531412569451f443384ba040c0028dd10f462d8c2678fba87a74dcc717875324564e3a194c10f211109ee5308c1b14c5097605e813d000a040c0d08de303821412081c005017a04f40d082dd1ba21f7400280bd00ae04f40d082dd04ba394c6e8810306521ad419a8eaf177e4bdc682801f0e4e3b04a3e871f0a1e09ec37a433589ce0012194c103017a001409e81a105ba09746e887a309ce20d475742dd838206f406887b884bb04f40028dd1017a1f740818609027a00146e880bd0fba210442587a3020613b4757851725ee2cc41618a77289a29f20d0c01524cd05465988791056a107c87a8b1d02a2382c9c74103800a04f405e8bdb02a2374408180cd8fba001405e813d17b605446e88057240203340b98f7d003e3b04a7b415188aa4b4c00c938e820702f409e80051ba21f7406681731082207c5ed936f0c164bdc598882107e60b6c37982a10a2e1e8c3308a7b04ba29f2066ce8716e21ee2002c057019a040c0a880050f961af40d0852d271a1d8c38984e50e4506860668103017a015c0a880050d7a04f419a8a7e82a30b7406680bd027a040c3e88963086e20f40a8832907a60b8c234846d08662a9c52d8a9f15460d0c9cd8d3b1a6a28a452181a1153910ce05e80cd0206054416e83290fa204f441e896308da11a41e982e3086e14b402b84330d6e4e345a587630eca19dc3899183052e434473789b90de212ac674958e8867015c066810302a20b7405e832907a61f444b1883d08d211b4219852d2ab6126c2ca83d9102613fc69d8c3f14921a7c910449b80ae10e63338a8a886702f4171813d0fa2258c21b852d0ab21cec02b8a9515b629ac1a1939b147210cc56886b7271a1d8c33b8713052d10ce2ca8ac515b62ba42df8a6b068626ec4ba89fb1cf20f844de887915fe240424d896f0732135437e843287a70334081815105ba14b43e886bd1b964e343b185570e264514ad743298fa255ba16ec0cd05ba1adc02b8151020604f405e8329066a0b8c27e843912aa276c4cd8aa714b62a7c1a18d3b14862a8c40b88131fc61d9437590230dda12ac5148fab041a169412683d30fe607dc767443980ae0334081815105ba0ca421c80bd027a1adc19a84fd0d6e0cd41718d56887302f409e86b7066a015c27e8c872b4602f41718561158a18c4535834312ea27ec35b86c9108a1e8ca6e84392736497c51c83a114a6408caf0937288732ba4a6e8ac50c6229ac4dd89fb087232544de45618d6e355c56d44fd92a2275c4cb8a85152a2964a738a8d033a2a447f184010f5e5172200c3431b8e537465986e5163e094c21c810507310cd66f187cb20b10ca606682dd0d6e015c0a88103017a29c4537832905c6355c5404329819a054405e87cb06510c7e4a889d7132e2a2454a8a5929ce2a2c5488fdd033a443477c8fd30eee2fd4890881b063e483a16ec0570206054416e955b066a2a9c52d84ff15390cd616e805702a204f4081955b066a09042ca8be916b218c41ec84fd2b6a33a440b8fdd033a3c3c40984010a862c9c57f84ff159a3914127834324ae094ca6e944b073113fe3508d351d2513f602b810302a22452219c3431b8e45dc3bd95a716f10f863d8952e87b336745354335827a015c4a889d7132e2a245428a9514b2539c5468a8b0686067435087f91fba0cd438185bd0b720e6421c87da866b16742cd825304a22d3c65989f50c7640a445486ff03a2158434142dd80ae054408180cd027a02f46f187cb0d7a02242288a6f14e216545f08a8082b3080412f4151817a033408181510fa22d8c16e415182a203345b18a7082a3033405e810300ae05443e582e302b24ddc35b87890dd612ac6748a6e82b303345b180cd02a21f2c081833504821e8c5f4859514ea16fc52b834313a629f453c8a770c62371ca6e910d04a62d4c3508e7915fe56a48bb41518206033409e80bd02b24e640a882e309e20f6435b93a087b3015c06680bd02060b8c5b1813d208a182c21b8a7914ae0d0c9cd86651449054608180cd027a1af40a8878927421b8cac14151819a0f6405e815916c604f40818457036e3b349cc84370d7a06745b18a7514ee295c1f08e6b02a230da1f0d37315e505461a189d3129a264c2ca8e6b07262cfc121810514121c8c26784fb09fe3e8439781510c7628940628245049240fc2d443d9819a0cd65b1856282b302f44224103819a04f405e805702b2040c40087d10a5a2dbc3058ec102da05d403a898d0d862cea081c159019a02f4081826d8fa22d7a081d597020505fe59d86368207056405e950d019a) (ReplayFast.packedGroup 6 0x21020bfc611000905de002884910a251220b3c0050ca23f6a09ec6b52485040e002885110922a02066c595074246fc7c38e790c6216fc59440bd83aa55a2002c057000a03dc08187cb02ce1acc02b800501ee040c35e87cb02ce1c9438d80bd107a213c09e80cd04be07e465a8c60819b015c00280f702061f2c0b38197017a378c9cc813d107a213c22b86bd0e4a1c6c06682590116354c9b8416780ae00140cb80f702061f2c06686bd0e561c6c76095eb0e261d72081c0bd000a015c07b80cd032e040c39286b520821ff43058f7b00ae001407b80cd02061c9482086b5017a182c760947d02ce368403a4103819a001496681031c5a4ee20b8d3752589040e081800500ae065c07b813d017a304c0b0c019002e056a081c103000a015c0cb813d19b5056e00a8f7d1d8600540bb85328207001402b819701ee04f405e88450faa2dc400a801715f2040a066c0bd000a211c420815b037a38b4066805701ee2c543e58c13032e04f49ab836d0c16385c60091a282b7033402b800501ee02f44238c13032e04f400a801715f20584081c72b10723b0a066c057000a03dc05e8b150f96211c420815b16e1001609e80bd000a040c0668a6902e22bb40bf81e11eee064c757923d0a5e25fc0f28d6d275507960b881031ce1078602b89630fa214b45f18db302d63b0431b85572309064e09e81031eee064c19a84cf020605c400280bd24661e8c669419382060334534817f02e22bb400286b709be490c9d5417f820607840b8c1710206438a0b8c0cd000a02f40b880ff107a212c12e4171820602f4002813d1eee0b745b48840819b040c09e80bd02e203341369280819b05c400280bd16be033404985790afa182c0ba919e819b02f45af813d019905c608180bd0cc229fa081c0bd020600140f280ff02e2015c13d819317c61adc6d9816b02fd09ee05e80050206079407f8dd102e2015c0c9852d1d8251948c24193820600140f280bd01fe20f412e827b0b9a1ee407c8dd108ca11a421b8171012617a48ca8c7306fa064c1d0930f14a5081621c8a9483cb05c408180bd04da09ec0028103012602f40b8831f017a08140b88103240202f413f94cd0a52079213dc10309c60012102c1710206015caf881710206024c00280bd040a09ec18fc44d2a1a467a13dc17124c508160b88103000a15f46e8844d24c5079609e80bd00ae023c76082c125e2261487a417182e24ddc0818005017a097410281e484bb03fc9a341e582e24ddc0818005017a024c09e8c63299a079412e87b90b9a03e40cf85e9233e4fa41b58c730c161ff4a338b310c36208428b869f086e30cc87a82a114f6326c73e425d8afa15d413f8dd083cb13bc3ea923e82e3040c00280bd027a07945f1896302e22d8c82241e583ca040c00280bd012604f412e80ff0c02448c6e8425d83ca040c0498005017a55d20f2c005017a040c27787b901f21c24425900d086e024c60781e506d631cc8ca860b1662186c410851718660fd49df8a7b0542326c8ce874483cb13bc0a8c5e90b99040e05e8005020604f40d081512b7e09740f2832904f611446e887a30d920b8c02b819d0b6e0c7c24d923d1d5e2efc293852f0e9603e402081e71ada18dc7c5817d08da3c3c219803d078e0f4c22a84fd1a7624b45028fe3074e3b3c1ca86fb0ff113f650e953b14a6083406a86f509a712ac2d543c7807a3c3c7c5894914ce29acaaf8a07258228f4800840518fa3c8c2b383c68937001405e813d0342040c0a895bf04ba079413d84511ba21e8c194831f0d6e1b2426784df248610ce21983d308aa11b437f87050fe61aac356803b0b4a169c0158c4f1d1e03247968a0488db547c562445595b634ec5254433940e298c51e8c7d0fe61bfa18fc6b7017a015c4a889d7152a29645468a9114160e9c7f18dc7063e48f47578bbf0a5e01046b693ae863f265c4a884cf09be490c37f8a410d560ffc7ff8b1e84f7040c0f286b7017a04f400281a102a256fc900939903821ee4921937083cb0014081805702a202f46cd813d034256fc12e81e508a20ca4a2b8dd10f46394c0ce955b063e09ec01e84cf247a3abc5df90c1271e149c07c863702fa066c0cc92c91f160f641e98e0917be25d4568953b14a60e848008f2d09a50f4e9bf8ae884f7556c37f8c2f0e0a09ec3f986a10d561ab401d8acd12c2279c5098fe32712169a0fecec128ca48320f2c25d017a04f400281a102a248040e087b9099e29e40f287a31b6d07960a88005017a04f40d081032b7e295c00280bd027a06840818151240256fc12e832923be015c00081bd0c16149c31b819902fa158c53c8ec114ea3c3c0f281e713262a0453b881306861a843fc87830f0233220f2c1bd03824dac9cc91830eba4dcc3b2953482a3040c05e813d000a06840a8825d05c607940e087b90ba22cc42799215017a001409e81a103ca09740e087b9099e11440fe87a31f7507f600280bd027a06840f281c1020605449cc825d0f720ca42288b31058a133c0ce85b7104e07f41e993730d3e115437f843288ab02f409e80050342079412e810316621e4478681fd08a205449cc81c10f720ca48ef81bd104e16dc0ce84cf058a0f4c9b9936b018a169c2cb869f271e02ac000873b08661c0ca7a830108aa3c3c23687c70ad62d3a236c005017a04f40d081e50382)) (q (ReplayFast.packedGroup 6 0x145758adf136627cc31c942d1c2620ac4178b2f0f7a1efc21b887911ee09eca3681e10d5e136a13dc6630cbe0abc17841a982ce185c57441678326040c31c800502ce26440d441678c7200140d4827b0326040c180827f000a26fc5728ac7152e0d2c0b3801115ba1aa42f68701096a28ec1218aa9117a198c32f832d2425059e0028a970d6a1c9c0b38334869700143d191ad15ba1c9c359833586962aa213fc27f060318e46728a8f278218e400286b50e4e059c7188aa1296e165419a427f8c7200144bc89bf13fe2b945638a9725f6295419d827f06da2b7435487010eb219f4340858503460c048e08c7c86db001431c86b50e4e059c7188f3f155252dc19acde90b81059e0028166863f3cfc2df8aa886030cec0d189e505fb035c0c2836484ff0cec57289ff137e1e8c8d687a90f562b7439386b31e7e2aa42df85c110f2221c26788f711be1c8426d82430d5e0e4474584468347068c77f427b8c72001430b81a995e2339457141938c7200140c98af115c6339457441938c7200143088193298218e4002827b03522b4a13dc6170c723e7465c800515ba26fc5728ac7152e46b42f687670dfe12d46718e490b0a508496c87eb09620b341918d8d09b1064e081861703262b345608a9115be001457589b313e618e441587bd0f7e1a8ca7e41e1a55e2a8c2e1838b0ff106a66728aca832706a400281930cbe198c31c8ce500ae09b422482ae835300140c9865f0cc618e44df89ff15ca2b4c5638a972426338c351820d25b2330425584b109ce06a452a842709ee28ec30d859303c2253c50f95ff13f9078627385e90dae0ecc2868131070506a666082ef0ece27fc4bc87d91dee28ec397832d094e2e1c3d18a1f0fd657fc59241938c72503c0c9942d19ca2a3c55f8acb15424dec5d3859519be04140838e61035229341d9834d169a31620d4c595214225a47c381a90ef62c9ca4888ab1ecd06a64d7896911e62bfca488f4d043a1b4a0c9c9bf15ca2b4c54b8f3f15524b646718ced2ada0834082819314aa403c4028a6c83273e1c4fc41678cbe139c98241618d6a1ca468a410394fa18e400281031e562b92081c63919ca03fe0028a8280af50b4572402d99ca2bba002c0ff005a0014328884d00ae03dc38481e12966065c716816081ff001402b802d032e194407b94b301fe3e3442681e1208a20f43848f7d01a2007c35f871f04be33741b640ff805a015c9d1402d805a040c002865101fe4d4c53f4103820600b607f80050ca2059c66180ff02ce00b40c980050ca24b9459582f0832700b453e417f85ca0bac242402d81fe059c016415f846e1bb2016c057000a1944650802d02fe06a40c9827b0e7620f442095e3063e2cac3d18437273209fc2ca9187002a005c05388fb11c600d41a187f90d561ab47e98fe31fbe22542008b1f00fe057c15583da84f700143288ca1035200b4171817f00ae2a5456d8a6b154e2a04ad188430f461f4c3078c87033a075c9c9827b07364c6213dc2c51b8e53741a18595137625d44fd82dd11ba3c042d28a530956479c90a848515a20cbc3508e28835300143288bff035206840e0827a805b05fc002904b0059059e07f8167000a214404a82fd0126115c4b142fd8a5a1f44002865116de4e4c30595170f1d0bc600c8eee85bb42340bb87e882cf001442880ff02ce29f402b80050ca22144424802d05c6064c16e904f0a5e03e45408a5714f20d0c1788e870fa6374421b808506164e6c512839307362bcc8ef829d052e0434113803e85e300143288111271e34ec69a8a3f1ada29da16ec00504f717846014193950229c452b89d314de264c4a68a790b2a0d0c3fc8fd31fc63f7c35586ad163e04144b791771dca0cd20bbc54319d1059e002885114fa059c02b800501fe2144424802d0ca2378c21b8a810d7a1f2c37b873b104e29c452b8a6f02ee2bcca4b83a503261d943bb8a7703cb1ca481141938b2a0d0c4a689d31fc63f4c7ef8815114622b42018b27119607943f5832305e60bc40c941e586863d6c3e482fd0602064e1ee81a7073105de5388595068625344c989d30b463f8c73581e5048604148a28ca914ed00b60169630820751ec00240ff800a19440bb827b0326040c07f883c820709ec0bb81930e121564081805705ba2a3c5508a6515aa0d0c2ca89ef135e25a456f87f91fc63f4c7ef86ab0d5a2c7c082896f22ee0cd637d925707310b76081817704f6064c38482dd0d52015c63c95c085bb31e456b41938326001416e826d165629ea0b0c0050ca2058218fd207165629c216ec00503261944081827b26422cac0b0427fa9ce2cac537427b82ee0014328827b20c629ea13dc10302ee31e4002865120c629f2136c019002a005c495425da1f635dc3f441e58b8a30f41cb410383260014328810303ca2ffc41e82dd03422d9c2bc93590f72182c2f2836a83cb040c0bf805703ca4b8c081817f000a19448318a8083cb001432887092b6621020c9c0050ca205dc0c981a997fe0c6441e4193800a19440bb819303c2345c0f2819300ae0014328817703c20bbc36e844f10861e8c12e8a8f12d226bc4f78a6515422b541a1859510e61fe47e98fe30d5a225420082ab087606a212ecc7903cb0014328817703c2064c0bf8adb000a194402b860118a107863eb883c832705dc002865108a6) (q (ReplayFast.packedGroup 6 0x8c48fb93c704c913d61de80e903b2363a266c501095215142b685348943046426f810f0216082c39b84f1026a01343fd84a1033e14342b88e87010a113c8fb86730b2247a221cc20b0216046439a810f021a04d41de804d0872129c26f850d0b0613342c685451d0e12a419686c3259a13d423f83f9102e13e22d8cae715b22c8c57044f9a6da2b8a27ac7fb0d3e04bc920837d041a0fe4369881715a1133609a83bd099a363c0ec8456899b0ef4074812f0271129e9468041044e486474384e30a1a16348f3837a88730464087810d021604d41de804d087204bc0ec84a71d0e115c25c8041044e4862253c095094e007c25c826523ee01d2253d28d236910e608c82b904161cd427a84ab0e6e042c087810d09e204d41de804d1b1e0314074813909724fa40f3822724323a1c25384310872216c24184110b520f643f98597156e267c4ef8959156649147f144a78cd2467a08cc135099a44d407681d50b6a04642a984a6899b042c105873709e21cd409a80f9077a01342668d2d023207240ee812f06a23164543846b153225bc2678ce91b721a12278c00500211336105873524b6042c09a80f9077a01340498091038207540e18d8f018a03a409c8073099a133c27c84f1094616c44ad9155086225bc22a45b18b6216f48648beb0c5916f6171854c8b6304dc1718a868b472a145468a910e862a22266c1c1027213349f4857d897215f2266c1c102721cd4266857d8a9e14322b0ca870a9b11b42d344cd803e319a24dc5a908db165454c446b95822b1469a8aba88731644633850c87a7089c1a7842724f1082e0858135077a01341058093021e0754498913507a6007c63643d3826a0ef410581d51b1e03a4087810b009a024c8728be50462153c03a436fa6922ada105c10b026a03e41de804d0416363c23684d103ba07641b78e8709c6399c2be856f0232145400d835118b22f94132820d04620a7403a847d08d6131442184cc86df04d4236810b077a01341968b87053a089c21c810d09be172c9c7420b821604d41de804d01da037c074812f06de4fa4105851109be04621b7c01f044e434462280170232138c62b420ba7d212e48f38075065e126a085c135077a013439792490ac6042c74384e508da144c28880ed01be4fa42b984bd24a2304408c410b8e5e0ef40269249026a042c0e081d50116363c27080e90a2614442a68139a3ce4bbc03a4135877a01341b7872f249204d4049856107a6479a09ac04d077a0dbc3978563041604d409c85e90bf617fc74384e50b46479c2d8838304ee1c7c3fd929e8b63479c08c835118b2216c24445a386de1cbc026855309fd158e12d832d05390f4e085808b23fa0f4a2b0c13506de1cbc1de804d249204e41c184751d0e042c0e0808b23fa11fc27082770e3d13fe27284fd8b1a143a27bc4fd24d5082e09a83bd000a082c27b838289fb131c6a8420b86de1cbc1de804d2492083411a84ff07f2109c105832d04ee13f2105c0050e5e0a7412d820b08a2070c6f1927d0ab72ab4294cd351565082e8fa820b0a0b205c93e44ff86de1cbc09a83bd009a492409c85e908ea13f413b850508fd13f68de8e870216022c8fe90b686df17a41b784fd09fe113492d8bf889ff0dbc1de81350bea17a409c804d09a213f4294884b000a2adc1ec955b09fe2ab2294c4830a0b11440d9811889fb0dbc00284f787f2109c25ac817156d0dbe02683bd026a13442f485f50bf603e41b7838307f2109c25a44d18e6a24c225ad247102e01921b7c3bd01f217ec09a85f50bd213dc106823509a213348f38c5906a204640e080f1050e0dbc25a44f78ff6490462c820d046a1332268c235041a17a42fa85fb01f2133411384d1008217a409a804d084e04640e080f1050e0dbc92544d1846a08342f485f5026a17ec07c83bd06a23164266c4550862491c2ca85c300ca3c54949954515b912d62f4925b046208d42ff8135027217d42fd83bd009a479c23a8839096a143c25584cd003a046404981c10fc2120c42d927317d6207c10444b58bd217ec2c980930232129e1a8929e8937544423ac09501220cb414e808508fd11b61de804d1b1e144c28881d90a9a115e8f3923900e90dbe1de804d06de043427184df021e01046238e8686df0ef4026836f053a2e1c0fc843984ca0254048843886df133c07c83bd065a0dbc23a847d0706495496491351b1e083422b85fb06a20d3471380450946137482787e11cda3944232c057155a0d26671834886df03e41de804d08ae0d441a78be502320dbc0e081d50905115e1de8c5920d611544b78431206611cc89a4455aa722aa2229c0050cde210a21dc82f087a0f6221cc4f1003a0462219caf108032fd457543db821607545bb43d389c2492a1e3c3ad068245821ccc6b51f890db6213885510490d2e39b83b923e10cd60cb8ab8860307a417982cd11250abe12a88bb117e21ac041859b0c7613442e0427f840e1fec4f0875d0a961d8a13dc0f714b907860028a5c8353267c4ef91c514b9064e35b90390de608dc11791890a9201d20b3d58d2419040e35a87fc8133026451d8add0d5246b42f64099a5a22c245318099144503ae57187a715a24ea496689bb13b239242ad92750e823394416905305f603aa016c10315ce18e457080050059040e0c9810302ce2ba40d489911582) (ReplayFast.packedGroup 6 0x1d400883bd009a1cbc9248563001e17a42fd820909fe0514270817a84131cbc25c808f02f505160a1804300ea00441de804d0e5e49242b1800f0bd217ec27f814502f72604045898d121246ec00287a30297328c9094145801e0134008872f0bea17ec6a8883902731afca0340858286010c03a8011077a013439792490ac6153c04280df1852138425c850e8087004439784648023050c00785e90bea17ec2ff83bd009a010c00887350a0613ec0a5845700ea037c0a291f707a6568409c414b884e0ef40a58c5925920d4461485490351052e2788427077a037c0a283d31852052c196847f062a0c641888449089e0a54736820d02f61b0c8d0414b81be0f4c614814509e2109c1de814b04120dec3fd8e82841313c40c48e6d01261f84039820d050e11fc225817b161a1494104417b80ae0d24564959308f5052e06f83d31852051421383bd003214740d4814b050e05ec23f41a98ff612a20bdc0c5084e0ef414384891096117c2a681368023010c0a1800f0bea0ef40268011065e0cb403a808501be0f4c614854f19fa05ec3fe418990961144241417b86e62f92042c42700820ef40268c5916ee4b241a881d5010a30a2008c0430286003c2f485f50bf601041de804d053a2e1c121820d046a08c4113807502f631645bb810b0ff60d340ea82e3062e0c3c0088e6d0a921d8c948805719c62ab20bdcb87044e0ef4026829d0086109c007814508ea099209ac0df1851010e09a80c5077a010400785fb0bd22ddc0e48043158a2adc00292990d01010e02683bd026a0314268800f0bf601045bb81c90bd2010c0028455248e204caad86ef0d021ddc9494043809a0ef409a80c509a2003c2ff85fb008217a40a1802716ee07240ea804303120d4423581a90d0205ec31c8e6d089a10448c9884108fa042a0c4c35109e211ac55b81a90d0205ec31c8e6d089a10441f78383108a464c00a87d11685010e02083bd026a03145bb81c9009a1344013800f0bfe17a42fd804309e206242358ab703531a043428e6d0abe2ab454c8aaf156618fc1f08bc70351010e02083bd026a03145bb81d50286115c02684d102c208341138043053a0cb404289771242245c047905116f1021625c84390031010e02083bd026a03145bb81d50286115c02680430972087c042843989ba13f210fc00f0bfe17ec02083bd026a03145bb81d502c209dc10f82e310b61202219c813156d0b8e00785e90bf6042c04a8317062a0464422421f826a03140b08277041a01041de8b7703aa0134268800f0bd217ec208846308ee042c04a83170232210c22a92472ab60f6461d843315a5058602083bd16ee0e0c2398b86828701041de80e903b22dda09ac3bd009a134400785e90bea1584002892f08a9042e1de804d043e0a72007c041077a01340aa8c5b051a031407680df03aa04d421c81430936042c0b08561000a003c278929a82c3042c21c8041051a075402683bd02aa03b439781610ac6006462b410b80820a3402683bd02aa037c62d84f501da042c09a843903aa050c24d804509c20b8c002800f09e238fc872449b8b9e137ca654439826a01048f9849b009a0ef4020815501da13d462d8439000a003c27884a5065e01d42c685530a29129624d8041009a316c1de815501da001400784f101be13d414e8b8703f2010c11a823109ba49449258074893713d4026872f09ca144c2c6807508cb08c41978b868873010402683bd02aa03b4171c0c50ac104d60858041051a07240268c5b0c7204d473387350d0211aa105cab7155e2ab48098ab2826b010414681d5009a0ef40aa80df18b604640a18967009a010414681d518b604d20a1c2272432005a09ac5d30231042e020828d03aa01341de815501be03b427a8c5b07a630a408581350afa01d4118832f170e1cbc39b84cd09e204642538672826b137c26e81198cde001433a410b809a0ef4020815501be03b427a83d31852316c08584e102320046002800f166200441188be48233010402683bd02aa037c07684f507a630a414681d509ba006419684df09c2109c62d8119089e021423784491cda35cc14a8c4b041a119208cc041009a0ef40aa80df01da13d41e98c29094a457c02683bd0082055406f80ed09ea0f4c61484df18b60a340ea84dd00320cb42138143109639b40c48beb09c212942518b8724f20a5439a8339062e0c3c3b18057155a168c2368f38821701341de804102aa037c07684f507a630a42138c5b0b9e15f403a823123ee49e480787fb065e2e1c3978265062e0c3c18a82e305da21140268265062e0c3c04a91a110da31fc73680c5170e1cd402b849b0b45010609a81190572043408784f508720f4c02084df233e04d4085820b0e6e13c408c82b909ea10e408683d30082137c2538427021e01342668e870ce60cb442b9518899b02542b882650a1a47dca5044a7884e212c2e688250cae12862ab862e887310e42538119021e0434085820b0e6e13c409a84f502f20ef402684cd09f20cb418a829523ee089c03a80410972149426f84a1095113e6743845f09c610441a683f5056a0af403a8041097236c2266c44f1d0e138c27c44a7887204d410581190e6a043c08683bd009a1e5c2669361094d13e633485cc899b04d427a81190216082c39b84f1009a007c26f84a1099a143425c91e700ea))))) (q (q (q (ReplayFast.packedGroup 6 0x24440a58f77014a321c28080a7007e540c47d88e3006a20b45fe882f0f4618e48f792070c8e24240ad873b074a0d0c59b8bfb1fc631da1bcc60d1311029600c8017002a13ec0528b091221029600a8501014e029406d826d09f620b421b837919fd0bc61b38363030e0b5c03540a589f60294415863905e2535c4c8856120390bc601f9503002a006400b8c2912463bdc17844fb8aaa1e8c01f80150032005c0528c29104e140405386bd1dea242c48884fd09f5140605284d58a0a005c00c801509aa26240a58f77007e540c2a2921311c600d4280882f074a09349cd83970ada1fd45009573091a1692280c5452426140428280170032005426a898902963ddc01f95030a8a484c47180351052091c1d2824d0ada17b43fa86ab072a3e14437451d849a1632282c5050a8a484c01f95030032005c00a88fb006a093422184450b1a2242282c5450a66484a26ac14b1eee00fca8185452426006400b801511f6238c01a83a5049a163428287f506760d0c1a383450bda248c48887c328ea428c26a886f1122111407e839689ab006400a80170a0a00fca81824d0fea1c0c0228e8709aa2e3c903450582963ddc01f95030a8a484c126858d074a141400c8017002a23ec47180350ff24e6c4a586ad0d56110c2be88910a3a21ba2c6cc210f82159c382451da40e00fca81814b1eee09341d2839501f6428c2ef851c8afb252c7c08f0b112115b63fb87f30bda20a49cd45058fe600fca8185452426006400b801511f6238c2b692071e1616742cd85050c8e16e44f645058a8a14122b6c017003200540228e87171d092e12683a50e021fd41ca839103561aac3828247020204144fa8b1f1fe2092a14ccf250ff106ce39486b50e3d050e0d98142807f029414c803f203a1514909882b0c72158631e81a08aab09b43d382f08a6721c417842998a8a484c00b801500323d4401041a18342481a033c59f13ca1a0201fc03f240e005c00c8015008a3a1c299403f8a9a006400b8015007e3afc4bb403fa5ce00fc03382991e16029a01fc735002e006400a826d121218344c4803f063a50fc010429980ce33fc0538735104e19e400c8017002a23ec471860d131200fc18e832f00421f843d68fdf0fde36243f5858900ea1dfc482817d164d019e00b8019002a011403384ff171624243d1882d161210dc3498910807f006400b8015007e019c14e829907360ec41de820d12464444851414b814a15142aa814b203a216440392130aaa052c80e8859002e005400c80211ea247541df95030032005c00a8e9b0e62029c67d89168aab052c2fc901c8297151400b8015003200849098555014e1eb40a545558e56249a0a5c5550296481a2aac5e70032005400b8e4c8a9b484c2a2c00519fd14cea6f8cfe8a3b005c00c80151c9a481a282d2130a03308c17844ff8e4e1c8227ec06f056a468227dcb3119fd13e63c6916e89eb166c7df44f391ee136a26ec5e10ba113461a18a6a899b172c0e18d14898b034c2d344a78d6a3a9c252d18f0e3d126e2a9838126ea16cc3174477818a03b42d38a9688e721642fc932488db130c03186f288d7277c00289fe88cb0f6c541446380de18ca22fc2a507ad11668bd875a8873065c53943db800a29ca1e9ca9b0b2a2a221b9cf3f000a02fa1a4cc93141d0c561fa83ef037a00ba171d0d514ad0a5673592e1072d0a0e5568ab70eda2ac210fce191531053e2798806817f11b454340bba1e6295a05bc5dd0e1a211c4298737101a3e9410f80b709921cdc3868d7d103e3eba05bc5dd0e6e2e347d2870d10aa211c05f85b50c2e48743148d7d172e006c00e80b701764f6c5ba87fd22f618e436394691c8d02fe38680bf171e138c4238b7510a6185c33981bf08b6131425d88550506471c0a783f0850750945ba411194ce298460e8a62817f185c39b8fa50bba20341cd870d0c56131414a916906d612ec42a884700ea0a0c08880bf002a0c5441094af08b10a0e1b580f9108e21542ee8e4d10420a0c171431581f2211c42a80bf204e0b8e8f58a82852b211c42988550c72070c0898673012a208422e8d111c8d0a0e1a98b1a847f4f9c03a421fa15a2ea46aa81110c2e19cc733857f050647e2104c779221106ce3c8895a82f703dc55c4161a7fa2b720a7c3551a6d05165bc87eb22420b34134920e8287209420f895a81bb208481a40cb87be11ea042c80f0a65010eab09558808301341de8563008617d42f485fb0081010e28980cb09c24822020c04d077a158c00780410086019c0de81c508a2112c04286bf0d7a1c547be850f095639b4a544085801e010402683bd0ac6010c03381c103aa053c0cc8c8f01e9010e14e829b065e08fa020c6b5008211449ff4041aac201341de8563008646ec22580408087558402683bd0ac6010c28784ab0082112c09b8ce9240d010e1de804d0e2e2d9c14e844b065e01060268041077a158c22f81d50382053c04580dd00ea131c2ab83988083138425e850e802301d43c98da0801f003c2fa80850286010c03a8041002201341de872f0ac617ec0a2835101be0f6c00a84f716ee058427284ff107208342aa817b053a06cc1fc84110e2608243af8504841306cc1fc804d00221cbc1de8563028a037c1ed801502c2083427b80850f9a14120d9c3bd028a037c0d9417b88e60df20a2c1430086) (ReplayFast.packedGroup 6 0x24c830492b800a03dc5818b11003e2634396921713124b6c495871e962327840028af7029a2c169a493a9152a29acaa88a52960703dc4c689e1259a1cb4002808b07a209645b5871b0fbe0c349dc83bf1f052be62fc90c495ef03dc862872d19ba1a544f092cd000a06444f092cd077200140a68bc9285a204c94c49e18c2e00140a689e115eb0b8c53e89bd150527b63fd8351869e0d424f0c9e10c361844598861701ee00140a69397291a21545cf82e517ba06dc1da89ed152228645278c7d1e664aba4f6c9b9121650d45308a231dee28f20dbc489090206dc82449e18c22185c07b8005029a3e8c65b95f727bd26f66eb8a7a93732b9452a8aeb15a63bdc51d49b590a635ea4c6c6bf0d82022a4c4c4ed1c4926166d1844d0aae1602160c3f5295e0b024c0cd7d0f2a42ea4bfc657107925de7068a1e92d71f443e9801492cf2aec55f87671581258e4f88a5e928f07bc29e4931a9aa28fa497c259172924ae49587df01263582495d227296d0d461a892170949249e7358a5c92474ed454b40c38186022a490c0bf0ff1245e7b08a48922b20fc0e2883c9227179c39584e71f2a15fc2664911909e44c20c5c34d083a24fc1fa80b90316036a47ac2a9118e23d42b249099082114400a4905800a28aa3a1c4c30de516b62ab80630e85126e35b89530b5a126a252c4a50e31219e037878912a64dd4421c34f10cd1d7e1d18b3c839b1a040e6867c89431284412442f885e1d7a3c8c855084e0db46258791108523ee56988f3800a2ab2471ca43148a18f40028a5491bf001452248c38112173209ec4ed027922f61da91da916703dc55b48ad8d7608e2451c34f03270d44045400b808a1e245ce800b0336064a071c0e3011519763ca815e8cb7196c32e489581e60df2449c83f1fc221ce2bf811890d321645e94867869a0d448c4849f01152196241848906160cc2421c199076a3004710465d8cba005241bcd33295e081c1aac355011520d62f98c0a90432164541481d8a8e15e43ae481b83c63ae2404c86110151c4600f801b28121c4437648018f5e53fc3f447e18d421a9c12a47dd869a0fd23edc75d0af21d823e3c7cd1bb91f0e3ae87630a9614c22bac5750ec51efe2a985b48f73132470747a187822ee20a2d4ad0ef605123cdc3f507de06f422e479794e2573c51f478f967241ba3afcd8310491d5633580148ea7065c53981970c5a029c09b83bf10aa29145e48c2b0ea32a646418a0e8b03472c42a85808e870fc4a4c818f00e90396072808a8e430cec8a847178c86471238ac2bd2a8d10fe3e1843f10591356228844f09a91c4e2648c548e13173432a84cd8ba613342e646fd943e1e9c50b469b8d360052372c6b50e4e1b6a36ec2e904751b6e6818d148ac31af43e5856112391b66a708aea8d8f42ac4b0469385762c0a347c7cd0d071f3c00a4311a3060c4433ac44b00290cb6007832c8ccb01d4317832f2a3104d63fd86bf0d8204d462c432d884e0ec433a832c853f1c6c14f87de865b023c341881f084e0ec434791a7070649541be92c9069a022c2ab952312b6115c0ca84890906360c1968287086e19940c48e6d20751a3e04791fe8d071a0c397881f084e023c1d8855723fe0e0c1be92c908ae1fec90b81950e3e09dc2444683884e0ec433ac35118b20dec07182e90aae01d2337c82f087a4c22333c1c519d5199635e801519ee411a330c72d0a69023e0478557047d14d642a8bd2852f1e9c573408d955a2ac46718ab28117022c046423f8762397c8f3823e811f1cbc3308351069e1fec3a883b10976354414b879b05d2023a14bc7fb0cc9023e3cd832f052e096c27094070e32203c3ef80050a690236047808d00291986330834f01ce1af43a884bb09c2501c3a587188ccb152ca0346618cc2155c1d891a724d61e82330c3b10ca3469c6be463fa396112c242460983ba17ec146460190ae2e7c24145cb800a2aca2e1c005156916f642890b08183030467945b985b20cc22d1c34314b515f671b85bb015d158638987628aab0edc0268735046a41ac868920318c20d4425e87508a0319ac33485008a9b00e401d91248a8b20ac181882e8a671cd460f450596562134af180150cb6330a27dc731134a13243a490c30d32145221cc6b70f121bac1bcc55318710b7607b8a7284db189c62541a19f5220fc2bf884082e30ed45dc415b90621eb455940a7814e05c40ad80050c2e05320b8c41d104a155c022834d003605c46258075204a02e48d8417180de06647cd415b883a20942ab8045069a400c16f8d7d00ea05c40cc81fb1f35036e1a6841d01b5029e42a80a714e5036e8e690dc814f215430b8438814b1774273872b1aaa0226733929a808b0d3420e8825173a1e4c3ca818f26ea08bc902403f95ba00145574035909e578c673854508a233e2010c42d104900666c98a8a802b15340528c87104e00fca818089002a09b497a94d70a02029c35a931e802f1dcc4094015808a20ac31c81a1014a321c0448017002a00640108045105a110c41581af11f6238c01a8ca30c8a40744848aff06f2235c5ad82dd164d011628080a70d7a005c00c8015008a1e8ca014089811200640ad8f59104e1f7c5e280a525ce321a044c015002e00640528c870a02029c0228089247e036c666891682b7006400b8015122210f400c8015002e)) (q (ReplayFast.packedGroup 6 0x21341ed814b10163a6c42084670b1e3262282c5050bf23c6c1ed4505909a00142828b13211e245469280148a0b334c2fc884d1016237c479800519e62f8441e85050cb60f145968cd51456141467b8d0f14f133de0028777156d33ce66988f3000a29146758a2a91bf237c2fc95db0e5a241246fc8df000a23cca598ceb9566337677b8ab099b7035450a4cd7941e03545434cd5889e28fa669c5f90e6e576a665c82712153326597888299870bec47a4b97972e16d265fc00515611d56334875493a31dd47098ff5202a274265ac0f5018532b60b98b0a8cbf198c32f80149957242c0f04ca7868a3f02086c5d30b9a043c08686da8edb1dd43b693b6992b191c6a24c8788662adc5588769156531fe208834d07ea481403982db21a5317662e81bb00353176a1981bb02f117662ec84ef0b9900c661087c10061257e4af81d297a71ca42784b1787420cec4a54501962e295a26ac4d50a02210258bc1e114d20e841d38b17147a003c50341e183c21cac52b8c5d192a2f4a62ecc5d14b2321c5038c7f14b6320c51e4c95990e31fc9708a5b14ae317452c884f10b229b478a8a5e98ff295c64381e11187179c79984e710b2230c02783bf0045317652b8c5d03c231b40f083d90e4a2f646438c7f009e323e39285f30992144428a84e50b252f662f78bd8991b1cac38d4c8783c23e8c52b4c7f98fe0ed452b4c7f9362078263ace2f011531be2f98e9a98db0efc4d841b18e5606c2634c8a30ff9317e42c8d7a97df19145f7427b89ce19342e641e183c209ea456cb3d0fea17b22c9c4c910da164c60f86f500e622b20f0cc6918be078441a90d898d331a41df8a5698d3269462f4c638d72022a62fc1e114c651ac5358a5d01ce295a3d0c5ff0f4131760738a5c98b717dc4064c578fea1bec1ca4c55842a30f480c46918bce2ef40278f331a1a1cac27388c30d22401a32cc659021e1372628cb27110a2bfc5009000988f344c6744c45913651c2621c64321f130fe1a080cf06cd30f63f987f71dc130e632d8840986f1afc36093e8985b176c8be41f59e0207d20a2c05f02891eee3dd8fa090031a844004c2b800a4ec2291c1bf0a4515863e58560985335041aa4175800a3a32073d17f13c1022e073808a82d305a4045416f82de022a070c0e10115037e06f808a81eb05d404540b98172022a055c0ab0115007600e80f482f300740bc401b803605e2089c01b0225309e2718c258bd2173a607c78916c62ada606c3551789300ea9d8a9497ff29144f88a5c97eb2cb450c4ba396c62ae25a4cba3157120d639888348297213caf1883d10821f44228814a822b2d2408a4be58e62576a5f1ca09074628925f0c84d108220fc3e9865a97bb354c715808a97b71e245b18bc79a522ada5d1cab3105a1eb45574b99a7c22a9a185c4890616120a5c5c34f045e4dd25c3c4bd28ad2d8e6948b6296e7003c4e34b63800a2d843c4919b03361e345788a6b279e2dc456d8e3716c64a625b8caf12b3620b25b1c6b7032614bca6984ed2972530c5d741938d6e1ff46b6819296c31e348db878903362d8c1e18b6115da29a4ab18a5096c31d943c4800503362d84409931296c31e24002919b16c2178c0cd87650bce204c9c545e38046178c5d04b6faa9229b21e1cb6316c21e248cd819b07862da60028b6916d73c647d1886096d3001498d43c396c62d843c48d2907862bb2051ce0301452d8e3c4876516c62d9e4098a5296c700143c48b61033634a49898a6b15e24f3c1d0882d1cd61e8c121923096c31e240cd8765102600149fa4b5f98461904590871696bb09044cb416b82d6022a5accaa71f422a520cdc78d033646dc0cb419b8f1a4e4c6948d5b0f12066c81c878d15d22b145768b59236e2a525acc9bb000a2bc452989750c7205f45ac83a1174e0cec340867d0346161473182d30e4227925acc63913760014578817d06760e841b48ba70d0219f40d1858513c9066e81c816d16b2066c38a4b59a07205b45dd83550f1a1e245ac808b00c606647cb4b598a5a182c0c7817500ea27a40454b538b2a2fc21aac35306a9028e00a87cd01452d367f38a9106720cec5278c59018a559206dc1991afa185c07382db01b52d1e5a388249697109c412819926a21e4c1748b0d0aae1e7c8bc862e968f155c2418481032a2d1617280748b97172c94945618d7a26742b04b43884e0cb44124b3b8aae20922aec443166e20c20e8cfa119d21a0433e8b7b03a215744548d8b09b50c2e18591fa91931514464465181da0ecc32891dc811f023c0f24b2d94fa2acc59680f70782269456685c9149e2b5c2ff8b3b2bee28d259dc33b0d420e74762426183f2098259cc5cb15d52cb67d18a7c821b04348fe4b298e56139c6e74b03838a4ffa495c0b7162120262f98808829b0534489892b13c24d244f08b02962317747648b058bc62032581cad113c200145788b0516064a62582cf9d15d12c0e4f08ae915b6001457886391b86405a489c14d0be6244a4c6c7fb195a263257bcb030c164c0490e492b8c1a0532489c14d0c1a2784002872d100e008c2f1c3bf10c1053607b814d07870f0c4d641b1922630420a6caf7000a05344f08b05162224ac07b8b290bc619346018dc503612ca64f080f7000a2c6e4308f32963321645ee4b11877e2bdc002814d13c22f245824b03803a) (ReplayFast.packedGroup 6 0x20ce4e089bd0bc61cc40bd8855104610e476884370dfa39b441949c18752078448589bd8e62214c83445e38752184464c43a98e620ea468089e087531cc429a8731014e0cd40bd82e3137a2aca19ac6b717261e24a3086eb0a8e131c25e80950cee14c20bdc3350e62053c0bd8f1d087105ee19a8731029e1adc58a86ed041a1bac25e84c702f6270451d8af1174229544cc85e3143e0ea45c181e1032e14c22f1c14f1382178c55c4ba1866a053c35b8731162a1bac25e8c68962b0cd45d1814e93831adc39881b70f12307a19aca83066a053c4e091d715e1270658a8a5515d6270456e8a3b20aa2b4a4e0c9c115052c4e1aa87fc866b05ec58a833493831cac58a817b13820f0419ac335260d270650f8b13029e28ec58a8a5507522b4c57889c103c20cd44d88c6f08d211c4705814f0d7a1cac5b4c4a50ffa13841aa4b2da586228a58aca8315a6053c3c8942a88db03b42364b1381ce2ae2410cd3b03c111860718460873b0c2423f417b904217e40bd8a55180e2a0a0dec1bd003505ee541814f1dea05ec2fc839d10422e821ceca3b15a62c5410d85f90e56377c5788b13073a2e0c0f04b158e5629544348a8296272084637833482f72bc41ac814f252a2f6c35b8731183e05ea4dcc859121514c63ae87610af214c2488c61701ed13ee1268aae81773dd40a780bb0b4256ec16e8cb714e6065ca2181e081771cc448889b91d5629bc2ff87311d56132427d8731017645f24dcc1b71511244633c81b7150e178e2ff87ff01ee065c65b85e316d1201e4f08f9313c23ac460441b78e92051c7ba8860828f1d244d28861076a0efc027859280671cc42648bd7028e00ca0d0c855076a109c0db414f95722b945758c79034104ee37e813b08ce2a0c37e813b08ce30e442c886908e63acc4dc413b8276201c4088bd5165a1bf461c87a30eca4c343b492cd14f63a9c1cc884f029d201e09d88110dfa201c0028190900f04ec37e8c390f462ae4539891112f60784272cd3b148904ee37e813b034300144f08af0827704ec37e8c3903422ae41b985f3100e2ada0d0c7a318722f5409d8ab709ca2c544038b13108e17cc0e28119012a340c8de86c104be42bc3a981a089cb139437e8c3915ca0f7c3518d0714aa14d454144e597aa1bf461c87a30d6a3a9c2728ab9162a2c0c5894c5b8be648925fac6b520452416045837c87830f0462d4465920a28ea09dcbd51872119409d83c1118504ee5ea8c390f462f5c6088bc90275119637e8464900f211c4034bd5965a1bf467c8005155e2cb437e8cf9000a32fa596c6fd167125ee1da897a8dfb1bf44d78d0d15d126be4d78f210dfa209c5968f5d191e2fd41cf833b01aa4be2596c6fd165a26bc61c8c8f104e078453e886928892cb637e8b2d0d224b424d7cc3925a23c7c5ea83b50dfa209c5ec89af252650b4208834d131b26343fe4bd58dfa209c61c8f1f17b23ba456f89f312da26cc6648f5c935f30e49688f1f0dfa2cb446146fd98721bf44d78f2118b60f0478f49af8f4e16845ea86fd135e34441ac8c8f286934464138c3926763d725eac6fd0f4e26bc5ea814d156126be2ff86fd98721e9c4d78abf0dfa21a478f4c8f832e33f237ecc8f1e421e9c4d78abf104e1bf46868ae31eba0354558819703c23c7c688814d21e60ea45194d1190b20484a1a4c8f8f4e26bc55f8c3917b23c7a5f2c6bf0d82022a4d7c7a71a1a2b8c4138d111eba1bf44d78f2101aa0e7c8798be5156126be4138d111eba1bf433c87a71a1a2b8c4b489af0f6a4b44689804f191e4b3440a8407080a0294550863d0399323e33c8c8f25a1344e78f8c6d25a1344661c8f1f076a20343d38d0d15c6179c5508f890fc6204a686c9e119fb2acc3d38ab099ef35f403182e5036d17be2f78f1a993f327c67c800519ed33e68d68adc99ef2abc65fc7a51561327e9688b3898731cac9688b390e564b4461c8cbf15c930e639592d10f4a00fa5f0d59b15b52d16ae4847b0db22c247d94af39c6a2c24088414390a6050a36fcac71dd22c22265c7251d4510d607180c284af025412b9198858310147e79020818321448588c38817728fc0608a7f0d761ae42da8e0f018a038405c8931058202ec39886f481771fec03185570f2601d454082df07ea02ea160c0c114fe1ae435d85b501c224c405c8e0f147e1adc3fd820d0dbe20341e282331afa2a0421a8b8305820782060c7ff17c228fc19d8af30d6a29e435d86b90d3e13242da8e0f018a03842658243049a28948d9873501821bd42ab8b4497c31fec2168c630b6a1b849ad8380899728fc19d8a091262132c64f8a70899755f45f0446d86fe08dc26585b506fa130c451437f86fe11b41c14cf38fd21fc416682f716491d0e31e84648b27132439885f30a2a14442b7859287fb00141fe43db87b62182236c7fb08da228a216cd7d085a1d0a631c6bb18c51d0e3158d7d0f2608dc67983810ff61d0c4514cf39afa08dc31587930b661bcc7088c6296ab139c35a87270e3e12941018b5499ab1b5c2f4810f0dca1732669c2430f8d32664858be5832e07825f0d11322ba4f6a04bcae9012e2b8a385c70b09da31a2479d013155d237e35e93ba909b0b7c1f947b183c2510c54144678bf22f94233451b8f62146a282c17906a9119e1ed850508ce196c2fc8f1b0fa633ca233c5050bf2))) (q (q (ReplayFast.packedGroup 6 0xbde213861b1662187406280f905ee1b541069429127e493432f8ea517750bde06289ff12f226fc2559457114649341be929f04560e6c1d98a3b185602ac50f8a6d01a60d0c70f904c839f2bac3b38ae5084e03e454b877b102227fc4bc89bf0b56169cab284ab06e6166455c94570c3a2cc430d88a305ee0df494f839b076628ec1ca8a1f048a049c0e7904c85ef4fa4aa0822b05ed048e54b84270ef21dec5778ac712f226fc1d7867d0d021f9c3f1840f023657fc1d381cd024628eca918ab882470924139826f024641da207ca9713fe25e450f83b3001e4c8c51d83a50bda068c56e8e810306169c36b8372875f1d9c5728765084e1b2431c83af143e0ecc007840f06e639b423b838306fa44e458e88a2881f17a42e784cf09ce38d21d7c63915de2b1c08d83a71572548c51d83af063e06b40d79093072e093456e43af8c722a5c3bc877b15de1b2456389ff12f226fc1098aa921262b7471a83e10ace48da109c3a7110233a431d810101a612c462841a59d5a04920c8c6c9024a20445418ac70da61b4410684ab032206942c1821314aa109c17b8a1f039e1a0431c840f075e185c73643af8bb60eba207cac715060494408842705ee287c0e786810c7205f43648a9701a6169c1b9840f274a0e6c1d88127218212be07c9092881f133c26f84e711460dec1d88e34875f555c1bd83b1009e143428a84e70e710bde1d9838306f603b423b88a306e62ae4a2b84df0bd200b42e6421389562bbc56389ff12f226fc10d82151476072c2588f8721da3cb44358aa9157221f40258213143e01340f34213839e084a0e5cead152d069657587e90fe20bdc02d86d3041a27fc4bc89bf0d0a19f40e781cb21f6287c0418aff119e0c8c788821114aa109c1d9838301da11dc7a48a9683232bac57786d30da22b1c4ff8979137e064402f84af0a7e3be4a3c86850fe243ec0d282f713ca224404188cf064608441d7826910de0d1c166c0fb0729064636886d3024a27fc4bc89bf0322085410e8c8b1d5a2a5c4fc8ecf12ad084e1d6812c83cf17a4286851509ce13c20c8c6d3041a1b44364812515062954213819103ce122c248848d11464934819837b0116287c1d88e350426324c55442139aaa2ea40e1811283cf16844ff897916ca0b146be4191824a2954541842715d61b4c10686d1158e27fc4bc89bf152e12c40c882c705a60b3410982190fe228ec2c283b1126a0dec5368339129e49641eb41918da22a5c2588a550da608344088ac713fe25e44df8c8b110a222459388d9081e06443fc85991d9e27f40f58a3b19e60ec42c2893514da495c1eb419192f226fc5004125a8562bc45698191261a049435b89c0824b2b4c5788191261a2bac09281e717061adc3b286eb032712f40c941e795e22b4c3b28639158e2a5c35b877f0efa27fc4bc89bf14aa2dbc5ab8b5b143e221443b88e90d0a2ae43f189d118522e1c375928b0b5654b425e80c503ce243e07a8eeb018504965638aeb15de064454b8af10efe1df43b289ff12f226fc33e86810fc607244878a551252287caff81cd110a23a45c385a50b561fdc08e812520012e1e56984ab1b560e64249848d0dfe2b72494ca8303222bc49868ad30d6e1d941d9892909561bac5c1c9d1157124a654b928b0b5617a455c80c502a62e1c8ba8eea921f2b1c54b868113fe25e45ab8b5b121e24a47404b5781aa169c5ad8ff290ef21dc0d28f6a962b08b4615479d8dd64ccc3ce49d18e4e13c24e0c7651e52307c2788ab891e71adc5b19618908716143d48e48906722dc110481d8e6a10e2403cfed112d01ae10d83ab00d632f41678ca92c191e460c2818702591bf651d817b14da295498d83ab170519de07085b48bff007c36285308bc71dcc4e843c5846646da105c20b0e562cb40bd83c5166a1bf229ac20314e50f161018a730cee05ea105c0f7156602ec0bd80f70789080eabd817b0176080c39580f70752082a1e2caad11e62ada1d4c42710aa1e4416ec42f0941080e05d8535076a2ed440685ff040603dc4bb80bf1cda337c22a4203876a2ed41018b2d1669080e05d853504064d2494c420382f61bf4415817a817705ec39880bb04060b741da8df30752178c43483c48bc702ec16e83b51be60ea410185e302f50ea6101817b0dfa19da16ec0bb05ba0ea22f1cc5f0dfa39b441543a987522adc10184a79566118663c8ab0878b39b49e0420381760f1410182dd81ee065c16e81e0840702ec10183c58d6e1cc41da90d117b61bb43758237098e12f442191e708c201d216ec90b137235ea101c73105b902ee101873102f628fc4f881e1032e02ec16ecbdb0d6e178a05dc3a9040602ec1e2817b094e17e489e82dc840705ec10186fd0f6329cc33bc19716120782253c8611da239b479542038e62080c5968bc484071adc5ed87310dda1bac11b822f094e131c03a84bd2546080c20d816917f1129e07b85472821080e0bd82e31e5e20b205dc3a90e6202ec35b8203196e2f6c07b86ed0dd6131c25e96210a62518433b80950a8d080e4038731075202ec10184e1181a1ec2101c6b7094e1c7c1018b56900f0ea405d86b70e622f6c07b85e3903a1bb21d4c7310752178c41989c1162a201c1e28df2962b05ec39883a90bc627044de8aab15322acc6578ab093831adc5c98789103b2664375881d0ec1) (ReplayFast.packedGroup 6 0xd2c4fd84270d0e10dc21e89ff10962d1a343c09f0142109c34388250eca20f2343c84b13fe375c4f9467f938604b445184cb01360274050812b01f204044ed84ed0ba6175c31c86870cfe278a265c4cb074a27dc1cd89ac825b014c03d805500f2014403b8087292204b41068103276e1a8c67089f289970e8c4e1412d825a272c26589f707561ba43938b068dd327cc1d58b070d6a07e2265c4cb13f6021c4f089de8997014c03d805500f2014403b80872922132c04f80a113e604ec3f644cb80f601e403b805500a21d943b686b51f8d04b609689fb0697014c03d805500f2014403b80872922027c05089f30ed21fc2096c4cb0696031404d809d025a270c410837b0766274a265c39b10420dea1a5c34b13f641944e9434b810e014c03d805500f2014403b949107020fe444689f2810f201c04389d3069627dc35e809f0136132c38d8243074a09ca265c09f01421e8c3f789f286970ed44bd8869101a08f64f189ff281e18f42f389da83f3027c0508f3d041a36543764087810e27ec04f807b00f201dc02a80510142014c4f981f906964eda0fcc1f9100e1af43768b6313bd07e6133807b00f201dc02a805100a6132c9db823d03f227cc04389fb100e1af404f80a10eee22ea265c9f31396099c4cc86e9041a201c35e809f0142243c4fb84cb1d6e1d9445dc71b0f461fb2374c6e9010e27ec35e826713be00140a38b1d162627c44e74087900e021c4f38b93087208344e9885513ee22ec4e5890f87563cf245dcf6f13bd021e04388bb13ed021e4f986c904ce027c050890f074a1fc4043876510422092487c9d310ae236e78789e29177274c07389de900f22ec39588069177014c02a807700f201ec0288727276e099c04f809b010e09cc79e8243041a22ec4f9890f11b60e02487c6bd069a228c4e784e1123a2ccc4ff48db813e02844e98427069627ea46cc4bb0b6922ee79e872704ce021c029805500ee01e403d8051276e031404d809d025a270c07689d720ee21de04f80a1107b1fc44f94821884e274a403c3a513ed1f8e416882b035e1f844cf89df15fd1f863228a988fa33f94191415f8d6e057a3e4c9430d01051e0a38dac8dfb1b0c29792fd27251b86197807481ff03fc55c46cb8e6e24aa31ac5fb02a5181642895e30c09124632b885125ca1242302c851088e2cac3e88014892321446738b2b0029114e4db89711601111e41f883d089e196a20fcd0316050ebe242833112760254048845286b70efc6f6434b8eee1fc2173c005133d0b6e2488e7a842701cc037863481ff0014575814715a603fc0738fb282f712ec88985b4829f03d41fa4147800a047456e814f028e2bc43088617166218741098e1106b60b6c07b823704661fec35c8aef14aa28ec19d939b260e10dc07a9026829f001427883af02f5051e00281470d6e509a0a3c005023a0b9c0a380f7029e46dc5b182332c31051e0028811024a4e4c119814685cf0014575881102f604949c98c791a522b94b0c90b5041a08dc1738c2b0df90b6e5988213266504760028a830d6a001408e841f05b60d2c0bd441f8426353216dc00505b604921ffc4e709490b6e35a80052726184411b8af1028f34a4b0c411d800a0b6c50f8a5506762bac1ff811d0c2e051c092411d800a295419d82db143e2bac1ff86b5083e2cc430e82130f2610a40738e11266604745e98c2b260d107e0028af1024a103e0cb882087ff00149c986110c1a2bc41ff8aef163205ea1ffc005152e0da41fc83ff14da31e440994cd15ca1d9461543c39902005216dc00505b605ec35a8aeb0786049430e82130f260e621e1c005272618445788b6f18f2104c57283c3162a586216dc0051f461ca435a8deb2ac20b6a1d7c73309e10d6e10987930de90b6e9c981248427154c25580050c2e2a5c10987fb0dc20bdc52a82db19610bde816916707010b6e0028617152e12ac2d582130dc62cc43ca90b5000a185c54b80c501aa0b6c50f42138dc62cc400286111bd619740bd8a5506b2001430b8a970dc62cc43ca90b5095616942d58373018a035450f82db1bd6084c98342db8ff61ae477585e9018618142e84213800a185c54b84ab0b56035450f80c50b4a0dcc3718b310f2a42d410987fb0d72243a109cb31083e185c2558005152e2bbc2d287f706b21b8c3ca90b52c3237ac16d8a3b04261c3c1fa843706aa4e6c24e919115b9084e3718b310f2a42d425e80f4839f0d6cab241a582e62d0208eca83023a031454b80d514aa049421392550d6a06942d284ab1a99069635a837302061c9c1a8411d95de0e9c08d86b5024a2a5c40888812aca2aa455c802d0ffa424c07c836b18e60e5406880930122090c3ef872281a7049454b86bd01a6169c3f98ab9034a586c56940d38e761bdc09280d315a6587455c40d3952e03240698aef074e2bac56389ff12f226fc0d287f30fea1a9c6548f4d0b4a1b2c826887b1176236c48f81cf08f20c843f0804b072a0e44929811d088e495c2c28684839f1fac3f88b370b0a1f220d2c123024a06445778ead14aa2bac3bd89ff12f226fc54b81a50daa085440341a5952e1b3c52a92fb2a95048e0928aeb03221d9c57287790ef61d945778a83158e069409181cf1572031407c8a9713fe25e44df82f715520c7c6748ced12de084c25584cf143e26a41d988a318b1)) (q (ReplayFast.packedGroup 6 0x8c6bf834321062adc5fd8fe31565051e2fd81dd0c1e184430686790076003c13981a7028e35fc2d1894a84e7077432785fb04e6003c01d86790c1a183c8f3861107ae0ecc9de8653018a119471d4653869a0e0c0a9913924b60fd2232d393002a204c3b28e1d0a5a36f437e80f50c150f5e8f3819d034e0d340d241a7806e008c0d38a6b14da296c4a48a2314b2299c8818b53188e21e457f89070b1253a423241a7804600dc1d98343028e02bc841843d22d6069c58442738bf60774308803b07660244696804703ba17ec307860d0cf2003c1398147828e2bc2139c023006e0ecc8f385c705de09cc3298343015e45ac21e8b091296069e07c8bfd0026054c44380830afa03a445388c70ff201d40f982c50e7a06061eb83dd0302069a329c023006e0bbc5358a5b14b2299c6bf8b53188e21e448385890ca620b44388dd70f46298c53286bd0cca56c423f4665863a0c1c3cc4653886e20a4739847e84e738dc139882e8c9f1ffc31c864f0ca60054332802d1dea2bc471b8a6b0822112415d8dfc8ccb0ecc3278653002a17ec0ee8d2d008e18e4306803b001e1ffc0a38e37105620bc3d1827307f2479c20888151d6a50b44e88d8884e710dc2e3847f14b6288c52c831d19da0e3c13945c7889237f4183847e8ae7008c5fb8c470a9b34248e144b9869640ca232cfd7164d0b9e213800f076607742a6403b874a00ea0b2c3b306f60df411b822f01be47a435c84b909be15242544149914617d4173403b801e00ec1a68a23029228b40b285f50bd2289c5148dbf08ca28e42b98c3b14751196451848b069a288c19c89410046169483d8fdd1026205c2a182d71f850596007803b029228b40b284648ae700141d984271096128477881d906150596007834d144630ec71b8a290c72555a0a4c14902c91536412850f89120b94432434b91460b9e07688d88483084c432414991460ce400787ff0c1a184451c8a350482183c0a44241848228ba0a4c4bd029109065138005147617ec8098a3104f636fc83d41498ff627443758b630f3900f61bd948b1c4608ea01dc00f076600ec0a4803d14720dec1158b3102c900f601e800f145e34d451a41f9a02628d20a4c03b076605241be4165801e28aa0a4c0df001e00f4517803b07660dec10691390dba28ac58e8a3319c628d201ec00f00760ecc3ff837b06fa08bc11b80e901be47a451a803d146205242788a2a829312f435c86eb2ae240e45198f8f1a4500f625e86b90e4e1384638850b0292143a01dc00f084e33d451c4039986e1daa01bc03702ca00ec01c4037806e00f44d140378ae600da01cc9a7007226ec3bb89b282cb00e440989ba807700dc4cd81f913561ad43938c2c807300dc30b899e806f264c1a589b70482260c0b2898705ce26fc01d803700720e9c853854d072a04a44c7898b0672031433f4241932e07e44d58165130e04341204165869626dc1d28037007609c417389bf0072429c892839513160ce4106898f1326104401b80390702403c0b244cd90962d0a086c72f09ce17a4086434b8696268c266803d13350d2e0fc89ab0e560d2c5ec89928ae718344cf434b899a2d7201ec039007a171c31e834a899b07e44d5899308d71cac7d188c283f326cc0fc834a8717176c61a4165818a05921a5c2e7137d08f67b482331af907e601d803d28c505960948982825b1aec35c867681431c9c35a84e71822142c2b984cc813f0d14b1a409d804633b40828b53105e15141c58fee8137238c5234087857a0ad40b781650a4a01d203dc0910f3501e60ea909f051901de5df866306d62eec87040558eee2aea028c023004a3b5c025402380a227dc01189df01ee183446d402388d6209c04389c700a227dc396802313962e3411e805113ee021c4e3802315f2272a011c46b104e021c4e3805113ee1cb44e983bf00aa2f6411e802280ab01544fd805113ee277c0cb8d3b139d015604389c700a227dc396805512e6274a02ac087138e01444fb83bf13a5014e00286270cc901464f9805300aa01dc03c807b00a2026c9db809f01422f7c3f887a30eca1d9c3bb89ef13f602744f5834b13a627fc09688291dea503a096c1f9025a090c4ff916b139e1af41c8833b0522272a1a5c12d010e271c12d824303f20d2c21b8e6b13a611344e7434b825a20fc4228849244e1ba44f1409d80a6015403b807900f6014404d93b717be1e8c09682430dee305c4ff92870eba1b14ad0883f1096274a04dc12d13e61fb404d809d13de1adc5ef87a3250e1d7204ec9f300ee01e4029807b00a2015404d89dd025a090c591409b810e271c35a87ed03ca272c0fc809b013a3ca44eb87b9010e271c35a87ed03ca272c19d812d048607e440389db0696278c1ca80f90c12274a403c4e719a91fb63b288768f7350544e1476d8bb61ee2374c34b13b504b64f9812d0f462f7a096c087138e04b44f5872f013e01ec03c807700aa01440508053228a1c6c9db86bd29221d9c3f8412d813e028409689f28d0f1cd411a837b0ff63134451467f88223d4a265c16900e90d2e74c863d08d507e61d083a71396270c4e98b73010f27cc03b807900a601ec0288055010e277404f80a1025b1fbc3d6846a810f27cc04389cb099604b43fd8b070e4e07e2043c9d30cfe0ecc096834d139e014c03d805500f2014403b80872922) (q (ReplayFast.packedGroup 6 0x2e245598a5d15723b6c55740998076051c15c802d05ce07742c88b8927ea01cc3ff85e90b6e003c1d9811b0aa6205c1fc88652372555c0b287392bce02c2044c1d5021e055a02bcc5d0ba500b602b802d028e0ae43164057828e17a402b80892aad015e02b8147005a0ae476091e880e300140a385e90b6e00ec00783b302361ffc26784e709be13c445180b321a202c40d2809880af015c01687ff000a051c2f485b70076003c1d9811b00e6216c0448865082201c426784e709be02c405984f121a102ce06f8eeb02a501c6038854926bd02c601180371c6a02c41a18b091c6e10f4050894b0ad6001c74240b194c629846638a228143008c01b8343161238dc21e80af2106252c2b58e85010602cc05888c70ff236141ee82c90e7902661a6841109be138c00a8449295e37f415b80f480af07540a38005005a17a41d987ff10b60224aab815109c6015c04c801480af0ecc0a3802d03aa001402b80890bd2072415c84e709be138c00a82ef014245d477585d08143008c01b87ff024a4f4421892472b922d143218343087a2f84409910f125a3f741658f708113051c32f8639000a00b43ff885b076602240508411069a4baa050c7ff000a04949e88cd50875022601687ff10b604940a383b309ce137c451809927a1015e00287ff10b6049415c85e90766050409786d709e2015c31c865f0112133c26f88a301be434471b81110133104497540578dae13c42f485cf1ca6137c0f380df21a2366a016c1470bd2003c1d987ff084e015c002809903aa00b40a0812f0dae13c40749557184e173c1bd8015099e2d2c7b7826108de11f489c8dfd014103a62f4808909be388c06f402d884e20441c18c591ede388c451955722721b7458e802c8133051c2f483b30ffe03a462c95570c3a0262074c1470ffe03a404c8427076617a4aab837b166208ac6ec80de8133109c40883b3005a197c58685c71662180c195932f08fd015e00781470572053c01d80570132109c0a385e9001e0ecc3ff8c5906f6050409781a7012a138c613913f1cce15c42bf850d0dce1ce409a8722834f02641d98c59025e109c1bd81d503b2003c0a382b9029e17a433980150b9e128426784e709be11bc23e826101be08bc0fd90dd01430c6c3d18af2813302641d9800f103e008204cc00f028e0ae40a7842700760ecc3ff805718b20dec074862f00e6153c2a98549013202840d381ff01be1ae411d41a7841a051c00787ff2822069c26f80df045e02320d3c5e90a161ce411784a901bd028621385e9001e0ecc09a80a109ce442c89c87230ec224ec6f8847e813317a404a84e3227e142c2868131184e15fc04c823b0e7207fc3914099845e56dc72780de80af17a43fd8339069a0d3c451955709be18e42e980f9021e0e54339824313aa521402b809918c9008621388650a1e00820a7c427076609ca0a3c00f0766051c002814f034e109c17382739096128441281d90a1d069e0a3814f034d061602e81850f91069e0028ab3034e09ca149c3070b7109ce0028ab7153200141ac8a87102e204c7ef8464834f008c05f8343096a2adc4098fd308061df41398a8717d2069a139c02312aa2a140d3c06111da0cc20a7c0ed0bea12e43df91e6828f069c0a385f5236e108c25c4147834e051c01d800f0766046c139814f05250b860118037068e0d143fa824b092a1d1a149c3d707f21044149881709a20b821ebc3d7052511de0c181d087af4c8c170c0370046252c84182e115362b144ae8b53188e205c40994e924b90b8601180372106252c2cf8bfb11222bfc472889f05c225545148aa710260cc42cc8f490212387a198c5a520f60b6c2a184b685c3008c01b90831296167c5fd88e5199e3e242ca8be919d218f4249908d013a12da149ca8515122a546bf863d00cd053e01d8147034e09cc21382931d2a207c598814f2b16008c01b842707664c8c4a5908305c210f458480af258e2ff43d18135110e1d7445382a103010b860118037254e296c52f8bf10b4a18f443c8b7b0b821eec279414f869a403c15a822b163a053a149c037034e051c139829315422a3c4b4937b157e30ec2ca81070c7a29948078f6f013a2b2a149c03b034e051c21382730526008c01b87f30fee0f4c957894b210632bc84587a71bae3b545428879086e4a9c2cb89011bfa0a8429e4293828e069c139800f07661ffc14980c518b20ce41a687f9285a1a8c354927b252e274459642938b4e0a4c5488caf150909ce007837304e60cc41708ae48663109c1d9847718b20e0c1a6834f11463dbc36e816685c32bac54b800f14764aa456e8427001e0ecc3ff84772646316479c8b2d13a22b4a139c7ff0249019e01b85451b02019a0d3c147034e108c13985f5097109ce21183b3017e09cc17083d70705069e0a3800f034e39d41398411069a0cc422485fc84e739b41d980bf04e639d41a68c5907af03141a5c5a7150d09ce3ff885b024a38dc41784370902104452e41a78bea03b41a587bf23d1051e1738273028e00ec1ac861f034e0f3c1eb8ab688cb008c5f4854c87af204c54388170ae62a62173c85705cd09ce2fd91e70972051c33c803b001e0ecc0d393bd15722a6401b80231afe2a1c5f48b5314562adc5598aad188e53a4881877717f6240c64585891fa9069e54c8ab9150e2fa45a98a5d006e) (ReplayFast.packedGroup 6 0xa5e3d690fb1055066e3d68fe50fd504fe09d8296822b1ae435d80de81a3085c2028d2080f7185c03d819b01a2498a03dc07b24ca14bc36191b7056a4bf4175906e81a3066c3068173000a0b0c14f80d10c2e04540e481b50bae04fa16ccae10742293209fd26125321a045624115889632b40b9829f0c2a52fc8db82d90586024c3058c85082601ec00f809128ce1fec0e3847f027e2bdc2ed8114827f04fc09985b4853f001403d801f058606e422581730122519c3fd8cad0336183430b91b70c32185420994bf05b218fc23f8677053e450c078817a8cef200c42d44f18ede0bc214fc1b9000a070c04884f110b64cdc14f44f1800a05ec14693d28587112c0b98615236e0ad4a5f407b82e6185c8db800506aa409c22582c3056a4d6c03d42c386aa024c6a381c52aed0a5e14b8ae0833705cc27882c303360d549a5419b8cee066c341cb1d0cff0ad48db467789861ae400f84f1058605cc0489467069a46dc9998bd30ced13c68db817309e2130c1aa8c0d26ae409a278d4cd02e613c481387fb069a4ccc39986778e1e1bcc175884c89e307143988676858707148db867f0d0619dc27891b70cfe0b0c341c173236e070437193570986066c1aa90b5018519fe0e291b70b66274433bc0932666485435c8d468ccf0e841b146658b8650c232cce6f1eae28da32ac1b70175194e5878a8c8c9f1cc4635462d8c5235f45cf87951049180e239820a8bfb08ec0a945e39daa2a822eac1e702a5114e5189013145d027e18e91cb090100de01b809e813b00dc04e40238046114a2e3c023214917060118e8080d7008c01b806a8b73008c2f14013806e008c009451b806e008c28d45a3806e008c5af4591804600dc622414580460512104c0230411073601b81cc8aef00dc0118716849700dc011824a8ae7008c01b911e8ae300dc011904c855f00dc01182ae85e3008c178456b806e008c46e454d806e008c7a240cd806e008c066453d806e32ca28fc0232a55143e0118b248a17008cb0644f7806e008c72244f380464212192c0370649138e011803710e91376011803718ed1346011803724ad12e601b8023244512d601b80231db1125601191c28927008c8e04465806e008c4fe443b806e2722211c023006e26521fec02313890f5e0118fe2873b008c4fa437180464052198c0371e910cae01b8ece863700dc7a641f5804600dc0fa430b806e008c7914307804600dc79b42e7806e008c7b842dd806e279215bc0371cc509ee01b8efc84e700dc0118e84801b00dc0064261806e21aa120c03710dd08ee01b8b1e83ff00dc0118afe83f300dc011889083cf008c01b8bfa834f00dc0118878834b00dc0118886810700dc01180828323008c4444061804601820b2c0231109055e0118b2682a7008c6454151806e008c5f64147804600dc441414180462d3a09ac12f07f904c61d18a3103f228ba097ca750e8629c2091c3b51215044649b85490bfd03a61a18a6881a72b7456986a1032102d605a94c302b102d63b185770ce61f0c0489128807700ec27380050eaa19ac85987d70dca02d4a61836f178e1d7205ac03b0eaa139c33586e52166001435e836e807700b401d80b51aaa139c6f1891d24763054227872f08d248bc8a1912a816b00ec7ed84e7005a02d439386b30d6a034c1d8868709ee0dc486740d38fae1f5435a87270e3e001402784a5165a44fc38886f110da131c7e89314816b00ec0028fdb1aaa0dbc03bc005084e212c16e403b9fb600b4273803b033e228c03b83b10bae0dac089919518b2028c05a88a3253e3df428f860a816b1ffc05a812481471cbc35e80a2816b0dac63f80d280ef01dc84940b38f8e1a0a03bc03b033e228c016836b232a01dc35e86b5024602cc8329315190e341428f904e816700ec0cf88a3005a0dac8ca80770d6a048c6aa81130d7a1a7c7ed820d047601cc037862f0076067c039802d01f23f6c3ff904f016a032c05986d301d253843b3811114c9048e20883f522720e0203bc03b033e31a201dc02d09ce175c1b58667161600b43ff8fdb00761acc27385d701f201dc06580b301a603a436c8b0914ca0f9c28b904e81d350b441480e9022302bc8538e5b048647e2074ca651bae299a069ccfd007902ce09186a315c901de01d84e701221af460887230e5e19c412f403b805a139c04880930fbe1af401d867100ed00ee27386670bae3f6c6aa802d0ffe1e8c1b5809101261f7c585803d007502c686b93e880e30ec4343403d9612297201dc0d3143d00b60a385e9005a00f427380390cae173201cc147005a17a401e827b0cb20ecc173803b001e01c41fc84110072137407c8ab9102e02bc535403984f6139c3728ab90ba602643fd803881332ccc52e4071828e00b42f4803d04f6139c32c803b1f9218e432a80151572174c07c80710ff60ce441587a31c021c8a038c03d028e17a427385d30766003c01681dd06fa30dc41587a30e4625f4917839c807b0ecc0a3802d03ba17a400787ff007a1934278860f2aae479c074807129be0df41bd813128fe0c2a01ec3b3028e00b417382b90bd2003c04c8411069a0444109868b007902660a3802d05ce17a42db803b001e046c04c91e701661a24074811110a22ae4ae480b10baa02ba088c2e703ba0ae400783b3048103a62f4955702c902ce0a3802d03ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103a0cbc5a101fe065c408820b081e1cca0cbc55b0b4203fc01a80f7032e244c35e81e10362052c71b455bab7620442ad88611da230043cb455bab761cdc2ad80ff10220c3c1df85e702961a4c2ff86dd0caa37bc9e845ff8b4203dc07f8ab30bfe1b7635b93c08d27168435a8687292a17fc32a46878d0e354426391e68cab355c52145ff8bfe03546ab8a0c8bff17fc4408a0c8bff320c4aa88171b0210142c4c5450399156e2d0835b006a20440028535000a03fc2d081970296542225fcaa1154628a49548a9e8287019423389b51222050a207c197006901960328471097e103c459853588d62c6a25fc4bf081f019401a819708e2103c1059312897f019401a80f708e24ce494c8b6b17310f160b783f0874709241c840a5918a079ca7d406588e201941d180a50e5a2c44764868b1aa9029654083a300ca0f140278c5f01490e8e03283a318be2a021d1c3a314722a0424fc3bf093d0e8e2389299154e01941e28a1d15e21ffc29a87a3027e1af401a83a3020202bc535807b162614bc25f86930ec514d6238882b15e101962388065028501862c48061120d127e2f98dae80cb11c42f9860d00ca1c3439b8b0480cb28e4238806515a22b6c3508be10bd9103e2398a80878b57dc51c806515a211c457883c515b6093460b8ae8878b1cac1e08a8086b711c407b8142825b1324096917c80cb11c403285e7061e2a02032c47106b62a9c39880bb2b7628740808a8120da0194562435b98b611c4540830f0be622ca187c73120da0d6c32a4159861e0562101cf410905059e35c849f0dd5052e408814b0406059c2388e6d078a026c05d826b0e4a1ad45fa961f1aa258a445184c10c6d0f161018471081e39b20b3c1670ab5080e408847101fe06dc0b3c14b02cd07f69e586b50e4a206a0b3c5ff24f5052e0978639029639b407f81fd0dba2d8c47986b70a6a059c3fe81e111460f1448541fd8c7204bc0a58e6d032e07840fe8d3b013507f631c812f029639b440881fd11462f1410141fd84d61af40cb81fd17762d8c3928d710dd51b7693d86dd03c2209c73688110e2e1af43fe8739114614bc30a843d1aba374a39cd27b025e1b7438b8c6d0e67332c0f04717904e1c5a36ec8271cda18e40cb91b7056a1b7438bd29720264a4a36ec6bd162614bc36e8baf219117fe66685fe8407204438b800501fe49ec2e59013252e04bc48982028e2f09ac0cb86bd03fa31a238ac8b903fd1ba611d88b08bfb033c06b85fc8bff2afc55085818c7a156e23880fe8a6b30a45e24471800a00d21d5c759073902f622880bc85670ecc85440db9d2e0d3430b8d7d056a478c0c5846901b6316209dcd5509ce198c36d400d8fea0cfc1a086d5001a4472090c6291afa185c15985fe816f0eac6af403594e6050c2ad8ab7027602dc5228121228200d45438a9919061e845074121827628ac0908aad0286156c55b80b719d629121b6c8251b06128205bc46706da02dc38a43a99a6a2ab20a1c3a91556050c23885ef14e5050e0a180ff02762ffa238c143027603fc5ff813b0a69050e1d48aab02862adc0908aad156629cc42c80ff202635ec557414387522aac09d8a2b02422ab455980a70286337452243a9956629cc07f813b0dd22ffc3748a4501fe04845568581156e404c557813b07522a1c5158c6f13621cac23484710e2e4bd455847178d7a382c5b446e981fe04845568581156e404c55783a9150e0ed44d846618f6607fa2c0c3a9150e19e43ff8a7310aa16040f08661174a301a330c6790276242a1d4c66107521ba238ac855076a109c010819509410ea62d0867902420ea453946e981fe198409d867917fe29cc2c0c7ff10aa1602330c1210a532ab41dcc529156d04ee09d8a8714e60efc3ff8ba51b5d04ee09d95f7141d04ee09d8a450ab62adc1dc8aab10a630021dcc13b148a156c55b83b90cc229ca1dcc13b148a0ee437487150cf2156c55b813b148a16dc736884718011c5609d8a450ab62adc600884710aa511c07f46e997922a622adc1210ab504ee6418a9917920efc539412194e61ba4543813b02420efc6f78a451eea2f243a8471182a6440c0f34121824229cc374884f017513a625184e8827729cc38883b51be6048453988590dd2213c07f8e6d04061cc4038823523ce20ac6f2813a8e2307840908a7310aa1bf62728ab68dd30484539885910aa213c0db464f93324012090c12114e5107e650841f18f5048609087491e863b443988a0f153225ec5228c83150d04860908749017513a627494108b032ad455989851b4603fc2ab8581086e193c6eb8ab08c9f368c2ab85810892112c00a8765014e291420b864f23ae312c5568753031e28ac38a8d0f04be2abc35e87cd191906a60d483548dcf0d3470d4523812a024408c4505800a52fc1f785230a091a6e717869a8bef0e8c84e4593973e4a0a2b7c8e703fd145642a8e888a232e440fc446d80c223b21ddc4c90a2214542b78c8922f906862fb83bb08d903768f2814901b902de42a8e89034100ce05b89bd0b2600cc02746e385e6143a11ec7350c5608f2334c7350eda08f63c9823c88c719a48b442e580e6118a0d0c1a105ca35f236ec7cd0ec51b669e39542806700cc2c942898992155c2a782891ed11a260778c631a3e01d233bc6b728c21bca161c1c318e50a7e52290dd14b9) (ReplayFast.packedGroup 6 0x2ae20bfcab300a61e8c0d68a4512b2123c55b88130efe1df45ad8157105a014c3d1848f156e2acc4098769156205fc0eb81db0efe1df41458aaf0f9a110c3e78015033a07fc41587e10bca0a1a145cab300a61e8c0d68a4512b221c44158817035e101c0ab81531196110c21d81e70fde163412687d0850f1e8c3e68015088635243f141db835a014c559876915621ddc2a181db0efa1dfc55686b700a606b4522869519ea0a2c8c582b525fa0fcc2bc8547172d075e0d68a4500a62acc2478ab710261da45588777155a1adc2a181db0efa1dfc0bf828719ea0a2c8c586230c3e0ad497e83f30a6215e42a3817926ca3bec04881d723f618fa145c959150e335c2d385970b562d6c2364287835a014c559848f156e204c3b48ab10eee2ab42a181db02fe077467a86b7090a120c18683bd127647ec97e85790a8e3bea0edc4370c0a21c43e68aae82ff1d944098ab71566014c3d181ad148a05fc0ed8b0d0f262ac45568ef719ca375c3ec87eb21f606bc17a84710fa105fe3b28813156e215c559862712b62c340bf8ab1086e375a136c319038a15fc00a41678062138a070c0af10ba03ec0a040c18676420a029cab3035a29140b38ab710ae0a2c5588053079e105c4c88447155a2ae4351876719fa1b4c652882b042a087413689d919862db2029c28b1562059c55b81ad148a014c51589911dee2ab2029c1ad148a297419e828b02ce2adc02980e1157226448f080c1153232e46678621150d03860708679050d03860b38ab700a61894070428b82ce3bd455b428787360ef432a416788c2014c0d684e514ba399440987650eee2ab435b875b0eba0aec40b83f9010e0fc41aa81670a562bf400a86f303ae1c3c145828708fd021e15d82b5010e005429090570995084e197895a81c3215c5cf86010902076c3704053806a2ad40d68a450742014c33a8ab7035a139452e858f0c09014e07080530cea2ae41098ab281c300d455a8053157219d455b8437035a291433c895908d211bc5598871155e139452e88d7105a375c4178bfd19fa1ed435e833b1296326c1c881f903fe004c07c82431c3204142dd87f903e60c6c445848b0c6a2d6c062870d06ce2a1c106835301c1084e01a8ab5156e10dc0d68a450cf220b44178bfd0f6a18e419d894b1936004c70c81dd091a1a742f882128ceb2acc0298ab9086e5414136c85704d91816224867480a7113452e86051dea14fc5588aaf15664aa4515885112fe2a6421b81ad148a18844ad8625222e10a40298a0e8c0b06b437e45d99a762ada136cdd704da2ac22a1c4e514b9123619d8035156a2564881918b150e235c5ad8c9b1296150a1cbc397153106b60d68ab2872f283c10f88ea85d310dc226892682d305a41f841ad85d21ce43028ab90eda2abc3ce8a5d08c21e6435e84370892112c4178015091a35fc0d68396891b19e4174860515721e743cc8437091a2a1c881895900261654a74870d0efe204a1cbca9919a60e5a246c60515720ba43b68aaf0f3a1e6421b882f0c722974224844b002a19e4a3a8a0f091a35fc2ec8a98891b1ce45fe910312b2004c0fc8b3f02021fd43fb80370b8a12341bb8d2b15591e76174860515721ce44ac843d06862ff44a5876a8f332974174876d155e118435e84111c160d345ee4797a1f6138a3b6c035156a181455c82e910e21eb441581af20262ab433c895922063b6c52e8def1456092c343c24d0b7b163427141d38346074a29fc8510b7a2cac29f84468c0b1814174453f8faa005228cc3b10d0d0ba655b8ef5084e215c5588991155a0ba45598519157218845c2842f12b60b7c0c58a5d006a2ad40169211076228ac40280bf255200ec5574519956e123e77a8ab113222ab455987670d461e9c7248ca507ce1d046eb8ce5118a14fc247851905f6230421d42e9956e264442b8ef5170a0ba43cf465594ba00d455a86550686420a3b5cb2103ce0f5a39cc0350e722ad23acc035156a0e9c539800f141d1d4e35080310b211d4601a8ab5074229122fccd3b14b9155611a85f90aa91d0e39a8c0a8e7b1a7c3508aad0e6a45f22a1c1e7034a054c4508c4710263cb42a18d6b0211032606485a88e730e841d38a45141e00b4539425d9eb60972396c0050c0b181423047258e4a00145558a7313222ada392cac7150626445784717820e0e4c389c1af19d91c365f88c470ba910ce19d90830ff20b045ad839318fa283462385c506e233b208ec11d15710d4e1a9955c86ef1c9c35a8c1f06ee40e43c487650c3210ca36ed1b71cd91a4e35d8712883f08a4394900880cf2cbc03340ef8eca40e440a80ef206109ee35e841e84eb360433e8813102e09ec2a08494804b009401482748cab283c52e83a7213a10f41a1885d002517fe25e88a28bf30454920423984723da22adc33b200111c604188ce88cf1e4c412420b84663da20d8c59d0281065e52680d5142d03de12088fc817720442d0819708ce03fc2fc81b1134202ec187820b006a03dc3d886b50f4626bc9188b6104f258620d8c8110b42065c23385f9041611c451f88110b42065c23385f9041606c4238941b03c2156c9a28a09067a0354498836488e320442d0819708ce17e410581b110b211cc238855b83c227c407f447188ce35ec817420b977a082a0cbc471032d06f60de83f488db11b425b41b18b42)) (q (ReplayFast.packedGroup 6 0x2663fc85a70d5a1aac2fe408f8f5e13da03bc1cf102d006e00d8021148a014c46b8b5b0f5e2aac4ac88130efa055c27b401b8036099c03b8021148a014c555808f015a235c5ad8098815b161c7d340998e72256428782f305ea0f8a047c7eb0eca1ddc55686b70a6501de0108a4512b22ac459187a5002e50f446b8b5b0dc5006e1e78a2b006a2ad40108a450e72014c555895906764aa4126905501a20e441ca8ab1155a06ac00d86b702a2371c2f686ab16b612e43b2877d02ca090405580ad09864af2024c7f518ae00f607d84b480770b5c4698903030a1022010c959007a2adc39c8ab300ee29747e98fdd00422ac401d8d35155a204c3be815710fa1d9435b87fd1146012425e86f2809329741a18ab3155e014c555820d046a28ac126826f04e20e543f38cf1009101de01e8ab700422ac46ad83a880772acc37b803d156e0084558803b1572076c69a8a5d1ab62ab201dc035156a1ce40108ab1007601dc12182e91bc618e4016839680ef00d455a8077007602fc54c802115622474267802d069100ee01a803b156901de01a8ab500ee00ec0108ab100362cd41a688a306721f2c35e873900a6023c2b0891d0e32149412191e705d20e546f1821f0a460acc13e9142811f1f2c35e84a309d61d8c4ce8e510622148c8b9407780422ac435e86f7007a2adc55c81db0522297201ec077157200845588053155600f437b8099153230ec52e80db011d026603b8021156200f404c8ab90d7a1d642738b331782297204cc035156a0084558803d14560e9435e80771572026474b862901b6207c52e916b0416090c22c8722813300845588077007a1af437b8ab9011e1ff401a8ab514560e941a683510e160262047ca871572014c5558a99017e39b44408d7f19be11dc340403d80ee2ae45598035156a256455787ad007a28ac1d2824d221a2ab445685ed1b8e1c14221842d0fe6126462b8a871846169c1fe80ad04c100f6559807715722abc3d6808f155a37bc01e408f811e03140108ab1156601dc55c8aaf0f5a014c5558035156a2564350803d01b62a1c60b802d141e0d2c62180310925023e1d88ab300ee2ae455787ad084e0df41a6803c80ef014c2138021156245044258a870942002c5c2817d03322ab43b28897096612c403b8aaf16f21a84106894f0706108c1d88a2a80ef212c35e87cb2166133465089150d35008639d802106de109c0108aad00a6044454c873b15562564559808d195e210c1068ab9109601dc4128d7d0ca233dc16f821f07360ec40c58a2b14ba03bc10883430b3616740c683928043014c0888a991556023c55b812114ba0d0c61d842700a62a6455c884b16762094216862f0f2a06640ca925500420ebc0a7839b086e2cfc5074121811e2adc029811115322aac022884b156632bc55c408f8d92014c0888a9906b22aac4ac8739002e081c13383b11bde08d452e83431fba048427a8191116e088c0eb86b1194e0a9c05f81f706fe0944631808f155d075e7ee812102a60d0c29e81d6840f00d455a805315561ce400b811115322564515802d043e09fc653820714ba0d0c27a81d684ff1fdc05f839506ee13ea103c111006a2ad4016821f141e28ac029873915322aac2df834919be3b94736844d0dce0a840ac820709ea35bc800851109b5081e2678035156a25641a382e10f4613fc1d58aae83af16fc7ee81210ad5063613084d082431dd47e6411195661cec1ac812103ae014c55981110242109c39d8ab90eaa212c4208451002a304c55792a91456118c038807682230634559873b06b204440ebccfd1bae3b5421b8a5d053e0d341508b6d155a37bc0818a2b25522aba088c09100a62ae42278110831b2acc090cc79156d04464258111061a20fa088c42710964f72077cab1100a297200dc0ef04fe2adc362801b14ba34ec3388a44803703bc0eb801a81df081c00d84371691006e0778aad077209fc55c8207155e2acc76d8a5d1cca382ca3b93f10842006a077c6c5057e044452e818d148a0d3c11780ef0f120482077cab701de1324379418d94e645042ec4111857a382ca3b818d2072044215fc207057e29747328e0b28ee06349f8801a857f2ae415f8ab7181e048215fc207155e014c555895911c2453c21f81e707ae2aca141ce0b28ee06fc0c6801a84ff4504539420785061f2c3628b35225e081c2ba827e85071bdc362873b003e2ae41418ab71626076c52e428395721b1400f82bf16260a0a15fc035156a0e9c1d283a114e6283c5158a45084e089c159428394ba082c0298aab0d8a30ec8b58a9904861f1c13f87fc84173ed455c41db868610f439c80531556256471b86430c82420c2bb84dc83af113453941ad8d822ab47328ab105061a8c7888a2b04b21cbc38d405380a629ca0bfc1ab0e2505d639a820a80a705fc55c805302ea18e4620417f82ea18e455980530f4606b45228679104e214441d86570cb62a64177830d0fae1f4c5578ab11fb2135c0bf868d090905fe1fc888d0e4a2ab477b8767295a329472190530a76240447c88d112060c8c7dc41759566075c557817f1572014c3d181ad148a25640ed8aad02ea443460d8287156212444b58a99033a537426b833b02820a2e2ce87f8850f52b477b8767194a1cfc3f5880128420afc82941db82fe2ae44c88ab70e5a2aca0ebc17f0a7e) (ReplayFast.packedGroup 6 0x2a6405e8ab9022202d405f80ef1c6e297439481b9038a024c35a80bd082e346c1aa84ed03664c145c9827704f211fa077c0b3016a02fc0dc81c500362abc0468a99017a00d401080531216297420b906f1a3604841aa83cb09da335205fc01b155e02cc0468a99017a014c33984ef0dc902d65598aad00362abc059808d153202f40108a4500a602fc5158ef715621af4077867309de15fc05a948481df006c5578021017e00d4059808d153202f455c8bff082e112c0dc81c320de048436b83ca817f006c55780b3011a2a6405e8ab9022200d455a8021148a056c3d18cfd0d7a0cec1d08e3714ba105c03b817f012606e407780be82ff006c0518aae82b7023454c801b155e02cc05e8ab9022220aa077c4ed0e4626241429416817b42cc3aa408d8166044400d8aaf00a616dc336884b02b610dc41f8c7b15661e8c4398ab1030603bc556808d0ece1fac5158021148a00d455a801b07420c7418080bd072d03be05980530b6e19b400d884b02b610dc41f8873033a00845228aab022203bc0bf418380a602cc2db866d1096006c557815b086e31ec558883f0f462acc0108a45155604444ac86f91dee2ab40778a871fd2060a0adc035156a0084522805300362abc05985b70cda0e8419d895919360e4408381050486056c12482450312114408c8559290a07fc34f8b7f04c106260ad8021148a014c555801b155e02cc2db866d222e212c0888959107e31ec55987a315621be477b8aad01de2a1c0c1cf872871056e00d8aaf00a602cc2db866d0042291401a8ab515560e8464d821f020a041c19d83911096256451583bd02b620fc63d8873156207540c483f9082e07c452e845f055d056e00d8aaf00a616dc3368035156a008452283a106760e44121845124360462059c021148a00d455a801b155e04440ad8ab901662a640298aab12b22acc0c585a1031a2ab41d0833b0aba35fc7c486810b0e16140ff81e711ce060c15b8209043a361a0c1cd3903060d920c6c01b06ee2aba0c5c1110042291400d8aaf02b62ae40598a9900a62aac6bf817f950e3fa47c381d08167006c557815b1572044471b8a5d01663b8a090c29308fd0446090811082df3e440c0411180362abc029863902b639b46aa801b155e18e4029815b1cda2ae40888ab1150e008452280531556190432189590676420c0ff81f9113e05bc3f986b10d5e542c1858261019e30fc169836482df23040108a4506762a1c0298aab0c82190c31e863912b2253c3fc8597066205bc08d810907264494414894682df2a1c00d8aaf0042291450790930e4203e40f4912482b7212c8598c131211044631c801b155e014c088815b1cd9044631c801b155e04440adc84b1941044600d8aaf0d7a18e455c80b314ba036e2738b328167105c00d8aaf006a2ad40108a4506760e8403b80b309de13b405f40b387421af42eb80f9224a090c391871f016606ec1f883f30eae3de40d440bf9c160d541f883ef02de0aec67f40778d7a10dc3028dcd0f8d006e01a8ab5004229140298aab12b2036c0888a87017e16dc00d8437089a181455c855906760e8464d839104a601dc321849303f2227c7968c7d021101de21b815a8037006c55b80bf00a62aac0888a8701b600845228959156601dc55886a90f4a4acc0bf8ab919ca453c321833b030b124c3fc417f882e212c41f90630eaa0c4c84884a080ef0444559801b156e02fc06d8021148a062c55c8c2315722a1c0298aab006a2ad455986f712b218e4321864102fe2ab460686b70f12122c2748f2d0bae03e41d0807682ff18e43d68a8700a62aac01a8ab5183a133c2e685d70bd203e45078cd7075a049c33d956520f21fa205fca9900362adc06d86f700a62aac05f8ab1298e2ae4425814f889a224c83140bf80a62acc06d801b156e02fc0a78ab91cda056a0a7c41710961134831883f0f1e21ca05fc111150e2a640298aab0c6202fc00d8ab701b6105c1e78021148a25640bf8151029e2ae44258b9d155a443428f82ff03fd053e413814e8223006c55b86f701b62acc0888ab90f5a008452280531556053c2db85db10e220ac0d786410676110c0fc8b9102820934515873d23da1bfa0a0c7010e0a1aac26c4111882e4504425844d104a35f4314862b05be1412066c3e10199036e0108a4514ba0cf406d8aad0d42061449080531556050455880db155a1a8452e801b156e0084522818b15723a2c0888ab28317212c67395e309a90446611843f11c2453c0888c1c830b05045588a5d00362adc8a08edd1571053e55c80531cda308a0a0c0db155a1a840108a4515661e94143412180421d4206dc12101b6297400d8ab7029e0504558414f90961e245ce8b9f0a92131c33b4141950e006c55b884b156605049548a2a8283348c26787a50d52006c55b8021148a0cf44ac826702822094233876502fa390c3f487410fd614e415282a30a1d050639a8021148a00d455a83f9173e0da4263854f22b6283a090c01b156e00845228a5d067a014c5558ab912161cd419a8ab10f6e1aa43fc86ff1c2610fc470914f0223144424b40ef909618b206dca5d00362adc01080531afa08f4214879520be242a00dc021148a006c2fc4099833e3baa03bc1412249006e559805315560084522801b150e01dc5ad895910263f7c46b815702a6023c04c8dc70655))) (q (q (ReplayFast.packedGroup 6 0x2ee00291df14fd02e61aa83c480f706ac0a84069834e2492032c419055a1f72027c5f5077500ce1348300805f080c243400581ea00cc0278005005e0d6c0348065017601ec239860326a901ee01980bb150a03fc01795e503c101a6002802f03c226d42f588bd1215013e002846b06b500ce02780f500f6001403480b90be605c42f781b700ca4de407f802f03c210f41a18005017217cc03481710bde06dc15c897700ca00cc06e875f08a5037607f802f03c210f41a18005017201a42f981710bde06dc15c897700661d7c51a4069806602e42f98069000a0c3c81780ff01ba001401789b903c10376002802f272a0782034c069000902e60028c5f1e66215429a407b81ea03fc002802f00f6317c4d883bf076a1cca03dc0f50be601ec002830f08a901ee00291d700f612fa027c04f000a00bc05c8c5f18de26c442783bf076a32aa05cc0f5000a17cc05c802f076a0efc0f08f3501fd02e600289a11a62202c5dc8859248d013e027800507821454032913b0cf200bc7d187371eea4aec2e4801a809f0014019804f00d3039c00d404f809e19e42db8069017203d4032802f03c203fc4bb8101026202ba034c005005e078463789b1109e048a019c49f000b050c07a8005024200bc0f0890b00660484365403386b60014090802f03c2242c8e8893105c63e2c59486bd031229ca002c14f14f2006c019814f024200bc0f0800504d627841f5880907360b8c17c4033829e0d6c0a780dd07d601a407a803280d320d406e85f300d2052e451955709be0b0c5c740698be638bc0908e2b18ea16d40bc817b05ca16bc0028069029505ee01791a91f3505e630b801a806703fc01782e317c600ca06ec0f501ba048443091e481bb053c06e835a82b3173416185d2829f050c65b86908287050c538414b80ca02ec09088611d9229ba0a1c01b000a03fc0a18581005e38dc0f04143824229d209ad181003504860a180bb030629ba019c02f03c20d0c84d80af1e0e29c2017c03302fe00ba03dc3bf177100be03d802f026a006a017c02f02b201ec0198065029600bc09093c101fd05360fd838c824300cc03d802f109e053a072c715055102e62f987310775029e07a8110806700bc0bc80f50066029c03d8cbb01fd029e2f380b9006601ec017814d1022278405392cb082e21544118da302860db46be845b1b060b7c072817b024233420a6c033031503961aa8c731ba902e6019802f029a006a019c40f0066007c35c84c3017206845cd87311d7102e62ee8033098616d470786b90522444a019d4cd0065022e30c801a806700cc9f4838a806702e41aa85dd16ea030c04580e50e92269439880330d16063400281b6831b0b9431982890aae08e205cd4cd01720e2a0bcc15900c901ee0c6807b02f207f4207418d805e05640c5c02f24c201920c4c9e10a6901ee207807b0307183400d407b881e0d3403d8411076a263203dc0a7081e32dc1a680f510c2006c03d872b0ffa4f2c7648be50d7e045c65a4179881e31b42078c6f02f205fe00d860d081d05e61ed802f02b3278400d402f805e103a031c159245e0fca017cecb005e056c031402f82fe00bc0318e2b07da424458687651026019207ac0050035018e07a802f02f21d3403183f282f300bc07a817902ff1a0c00d417986aa33bc5894057856a0fbc1f987fb06aa4bf458e84a300ad03d607a867f003503d60178e65003603d43fd95f306a903d671580f507ed00be01783e91d9638ac0adc0f5003500be00d802f0c0a14b430a91b70c16472c15a826d07ea1fec9c6402f80f6001422e802f0c2e01948db951719ea20da090c1bd07dd04660f08a68822303fc57740efa18e1e6a05fc21b1e2202dc1b18187041102f638b81fe816b1b1489b40b3873a0d0414540a1a21e204a003cbfd068602840038272811b1fcc36640538556060201ac7f918ae1712010c3410481006e539808d156e129c0108a45011a2adc00d8aaf006a34ec52e80b31566023455b8fdf00a602d45558ab90c86023455b8021148a235c8458b5b12b21c4205ac05315562ae45978053011a2adc55c85450042291446b8aab16b6256415b867c816711346f14035811a2adc00d8aaf004229140598091037e071405a80bd157234ec52e80bf006a51dc3e5825f228900d60468ab7006a2ad40108a4500a602cc55980bf145603440ce8639155625645588769002e360425c81570f561ea40ff40bf811a2adc559846100362abc05a8729017a0084522808d156e1ce40598ab90cd634ec52e8a99037207140df80910c7251dc3e5923f2462133c1218fa1072e2a1c1de81e31b1231848e590de817b014c413866d016a18e400d8aaf10561e8c35940b5811a14a2059c63900a602cc55c86730ab202d45568053011a2adc0108a4515562564417882b0606406c44d8b5b02ae2cbc0ff40b580a602cc339857f00362abc04a91c88167006c55780b30eaa1f5c359808d156e00845228d3b00362abc0598755089e023455b8a5d1566118435e82bb19022c4c5d78bcb02f2152ca5f40b380a6023455b801b155e0084522866d0a4621cc08c857b1a7629742268ab3016a02cc051836e816b15ec0468ab700362abc35a923f290a0a0c6f0942f156102ce00d8aaf145611340468ab70042291455681ad25ea097c48e8ab0811b006c55780b3011a) (ReplayFast.packedGroup 6 0x10dc51e841709050e1e44c83a101ea2954881908b165e07e45c8838714963d7c416838502810e1e39781c28697026c78a834b070e20c21bfc3a1102e294c18781c3038a0e6c1c681dd10ae0dfc214832f09110e361d08a4301ea2954523809b069620aa1bfc3a1102e256c529413f96a635fc0ff410b8886111417340f7861e03d40f8813f02e2048408581fb03860dfc1c681cf0372341c3b280f702f2048a07bc18d0b2a16642cb8131021a039c14b91190da60f9c10a80f720a50e3609f838d06fd0e4e61d8130827f042c0fd83a1113204fc69a8a52827f0e840e18899038a0e340e78393148e215c09f895a8727070c1d080f514aa042c0fd86791bae33941c2809b021a305c525438d85062c320efc1c301ea29545848c3b1ebe04340ef428d9dea3d720f1c04d1b1e0a3420f93e909c2078a1c1cd3b02310bae2f4828c857b013439a9158821703d4085413f865e0baca8c410b838607141cd81f1027e19e40858121073e03fc1bf8793103e07642158483086e066415e85e91b1d0dfe3b288130285042e1d0876502161e245b3410b827e20640e2837f0386076444c83a10cf207c43b281cf2c5210ac085831d1eca292c086956686ff22641d087932072294c63c81ce827f071409f83a1148e26446948a5286f320547ef87eb22060b3c287413f832a0dfc0f89039027e0714090839f01fe07740e1839b070601cc197837910590e0e81c879328f90dfe139819486f310dc21e847f239604621b7c41323150db6321864110521fbc1688fe506b711c4145412d8bea04b21a9c7ad0dfe1fe461185970b2a16642b3864305490d4619585a8869f09ac3ad410b8736070c0e28819009a1cd423a889903e21224085814f021a1e240ef8caf039d01e62fd81dd009a043412c84e100f234b200ec5fb009a144c28681990b661cd400e8c66869722640fb85950f5a3d6c3da85bf1f4216540fc8b911d3a16921a4c5a10f4e20b46728639035e355493d86a30ece1b441f38b6d21f623fc17d856e847b2b5c3b48ada82eb08f40ba43358262531c0ca430f903204841cf80fe82eb060c1bb830f01ea0cd40ba81250dba4f0219ac76506690cf60b881bf19c90cd6092881325324f02027c73506ee0134027430f8e6a30b41c586930d72176c9f485d10c724f0464f830e862733e4575430f8e6a30b434f838b0bb61a4c35c93db099e4fa42e8863927821bfc01f42e58c0a0fc215cc6bf09da12a2156c26d04e601d2004c44303cd00160c58005055a0aa44c88142800b029c19a82b9061e048c00280090242037418982e50e4e27b219ac2b9000a040c06e42e58eca0b94255839885cb33a40984009862600140bf882705720374004811902e20b94194c10306aa1c9c00f408583b61524042400980120c4e15c80dd000a1ad441387650e520aa40a186eb062606241bc43278aa60c661418074862705fc0b887650572001415481431bae037417986b50e521bac1868169886e1ca435a84bd002210ac21e811906aa05a215ec1bf105d00160c587650572037415e800502fe039c1898417050609f403a823304920ac417084371fe90b865f387fb05c20fc2189c2b901ba0af40bf80e7000a37bc090819502861dcc3ba818d16b6055c7fa914f165e110c0ff4005800a0c465848118857b068415e817e861f05e41548142861b1aec69f42a185421b9a072c2fb01c90c0e073817102fe4aa40d0430182e20be676a811885e71ad4394888e85df0a0c16142bf81e60afa04cc5d106520262174c82504fa471a172c1bf19ca0442170c15b0d721ff216fc63921250b660c7822b058709f403a42bf8fba52bc0a642bd99b2039a032c34d27c61ff4141827d0d7e01d40ad821f00ca30dc0f0909285731b2415642b38d824eea157caa315421da455342ad82fe05c43b380dc855305fc3b48170854b1364127c8f111ee098412781a685471cd437a429f8abe423427142918fd615043f7428b8fa20c9a02cc05b00b1052e276814a851318f446441498bb60522143c6b710cd05ae03795c6803705ac00d42858c2a006a141c61d003509fe303801a82db05b400d417382e6006a13ec61b003509e6331801a84ef193400d42738c26006a138c611003509b6307801a84d714b400d42698a5e006a0a2c5270035007e35f801f09da129202cc05902890096012850a81830e84060425f88860e8a0a5c6c309d101063978040829305240a5413b82763aea12bc3cf27a1094e49c8142849301cc2c94239804e17f2021c7350085088e0158570843f01cc61940918122095a105c7352ac1081e1d8845684070edc2aa4087857a021a0afc78d02bd07f6360892e83cb1ad40f241df83be04c20fdd37d01b907dea4e812283e34bec08841e9989206320f1c4bd1ff9078632f801a83b7182c00d41d78b162ba20e8c3a7142900160028f6c839f001416c41c5800a4ba20e1c0050cb106fe0028664837b00142e14125800a0492074c00501d1008e00280228377001472a40d3800a034a0dcc0051cfd06de00285b08367001496e41ad800a4c6a0d4c005079906860028a36832b0014561418d800a25c20c5c00514fd0626002886282ff0014570417b800a0f2a0b8c00515cd053e002885a828700145764131800a2a92091c005152504860028a5081ff001450d40e7800a2b6206ec005159d)) (q (ReplayFast.packedGroup 6 0x1d2c3ab8269238e0d54077402980321af454187a3005207a451f802b1c6e295c097c4fd050601e2015c639105212bc64d402984e22a0c0bc8a6f14ee25340978a710b2a35fc04e40278056009c01490e7128907a600c8271031204d20cdc1e9128904e65f48954803304e41388a8300324b440c483ab287504e600c8cb904e22a0c968817914de29ec53e8a77267a29e409c82a727822db44ec850903361c041e781ef058e23d2174c2e91949006600c8af4854f253453a8f1f14f629f453b8a5710862db44708b21105a0f5415381ff06623ce2174d05307cd0066138818905d20ea4138818902f20ee41d7933d00310ee60bc87651b06006420e834d0aae01d42d793e30ffa076435f80de80330f3c5418019079e29dc0e28a83147e29ec53e8509043a0b0a1dbc1ff06170c2c198950a876b0b0c55f401980322a421d7c41d10490eae17483a985061e4a1d1cf5d013620aa1cfc2b501dd0e763ec81528737420c26e439794c627c4525435f951a292c1b48a14869f17842738318867f178439384e70d6a1c22030d08d00c10c6613b85cc861f139c6e4418594ce25b434b8343129606120f9c1f304a90896148822485d707fc0f38157041212cc88c42c398aa0392159c1310792048a00cc019151d09262ca809c844b01843f742138c8e041c6764079961a01e2034c0690f8907ee1a1894b002507de18d87f8803300645458a410d461b4c10e821501cb33946eb87a721f606bc07241d9aa8203cc8124127818e03ec0934021867e008207bc26901ed073e2e685d109da0acc77540e581ca2db20a6c2f31af904e653b933d0da103de25d81388153172c6eb8aa0806700cc1c840998d6a1c9c1ff401182221ad439384e70e3e1acc18b87a3000a05344098143227e2c244168233023210dc0c58011082e421a04ac7fb0d8a1b0c482404f882202ac6408605002a05cc5fc404184d21b0c3ad401d803a010405340438e8605d2020c01d0086073c020814318f205c2021c01d0082050c0b88099009e010400e80f7061e070c0e2839b008604340f181be80871adc39a8c1f0416050c0b88827009a04841cd80e70f5a34ec08c882d086e07740a781bf0bd202540ec804300ea02a40f8c14528210256241841505d5013e00e8171061e070c027810d1846039a027c01d0082050c0b8830f0386025402780999a6a07ea04ac01d026201040a1812103ee16542d3835f102d010607a81f10632071413e81c3061e03dc026839b050601d41978041021a17a41a78249044a025431c8098812b070c13e828300ea07141cd830f009a0cbc18c8041021a0d3c00e81710bd202240e1828300ea03dc0e28249044a209c5cf801d058606ec04a837f0fb60052020c1c5038609f41418075065e209c18c8b9f061e03dc109804d003a05c41cd81bf0586547402081bb069e0e161bf87db04fd0dfe3fd86c301e3056c1fa4095850601d404a844904fe1fec8f14041809a1cbc2b186bd015653ac00a804101e10c660e2827d03860c3c1058318869f4a1c95c42eb8bd2013472b82ea84275414109427f856a4bf4302827f297d0d2e13586048647313c2d542ed8d6a353a14dd103105610ec416428d865e104c15a8dba83bb07741468605055a104c977428d84d605ac156407f91962434191807f010219220e3cc81016a1f34302801503aa043c0b981c6816b320435e80b50eb609ac13481450c0a00548e580b883bf1ed4330419da2062cbc330882a82bb440c597882b0f660b72055c6bd0f9a0d3a03cc29d0eb500761d0819d147a070c055828d07f20c3c0e2839b009a1cbc08681df148e07742fd860903c6363c0ae925b09060fcc499829b00f21a6400e41df87420c3c0e180ab021a238c07a8a5505da294c4a28274833b070c1d080f514aa02ac187843d021a290c0ce8bf3148d06761d0830f038602ac0868a43009a22640ef81f701ea29541768a53128a07141cd81dd0bf634b40ce8b530ed50576026810d0bf605720f1c1dd0bf6078a0efc3a103be060c52341df8742077c18742ed82f2070c1d080f514aa0714187828d07f2084c52380ab03ee04341a58a428427215c109951881570a341d080f514aa292c44c8f5f015607ec81790130742305c60e83e11db60e1402c840b1062234c2b381e704e2190c52340ab87420dfc52982ed015601d40be80f514aa22647af8a4b051a25147ef8edb092a43fc279437f85da0c64055c3a101ea29547af8a4b01560dfc0e740ab8d6e0e8407a8a5511323d7c525828d07f225146e38edb1b2e20b451e8437070a111470587010e0a16340fc86ab099e090405584c10a4a12a2176c1c3074203d452a8f5f051a0fe407b81c5065e08cc1768397039e0ad4ab54397874203d452a8f5f14960dfe1bf92b2871b069c48d81e710260b5c01d87851fba0e1e16e910e86ff0e14416429d828a01d2146c28d0742205c0bc8a52851b0e840e180f514aa0c3c1468f5f021a0dfa146c28d0742205c529827d05060a72161cce5039d0a7603a81c50742070c07a8a55161228f420b839b1a4e4bba146c1c5061e0e8440b8a5301ea29545848a3d03b20a341bf82c3038a0c3c0e1820b038a0e6c0e1830f01ee0e8420b882508fa0134086829d14961d3c648428d8742205c52980f514aa0c3c0e2839b06fe16dc1c38a4703ba215c146882d1612) (q (ReplayFast.packedGroup 6 0x2f4455041299bae1e9c21b82a116d902769688cb9139901b603183cf0056396c005881102f601b44b68acd15be28d45279285169a086c278406d805609c40318375079e396c005817907aa066c0e686430c8201b41ef8acb14262924517882d01aa1be42218d67076d01b60368f5d233a29348088a21122e440c39f86d30e82062410888f480db04a451980d9142d018e0bc80bf005605e40fa809d04e200ac0bc81d10c7a018c04d927b150a28a406c8a0c80c70274015817b047e01b498e8a13149228bc0318ac90ada31f2036c23f005605ec72d806d140a280c19d821b00c630f41f5406d847e0274138802b02f20744320864302f6396c000910303f20a5406c836100da018a14ac09d04e200ac0bc81d10c8605ec72d800114420cec1c48063146108fe015817902f62904513833b00c634bc54686530bd902760158179017e02740facacd146a2a4452780d9143102fe0058417069a04d4141827d00ea0ad48f187dd08d2225204ec27102f200ac72d800103a202fc0fa823f141a284c2ca8b2f013908fe7f48a291486036454e41f584e200ac0bc81d11cb6002c20b81f5017d02e656487ad292501de7af85ed1495018e00584171cb609c435e8077047e382c0318e070f9e1a3c0f08173082a02e20fac17b1cb60004aeb882b105e308c84587a3086e018c187836114622b2410d87211429018e87483090aa2018a05fcba700022a2c5208a271416529419d83c71296422c05f819c83a32aec5448a11148e036451640bf83ce02c618d80be808f086c77994791b0d00ae13881790056011c0e8942d0c7207d42e594e101624b420fac1d1008e09c40bc942d07da18f431c802b079a07d4058830683eb50b4320864325a22c2402c40b1801607f4849828304fa02c410341d1808e00ac138817903ea07445668a9114322b042e58a67087a0e9c320816315ae1a840c241d183ea011c015827102f207442048b091db61e8c03c929683a309c402381f502f200ac133816304ae190c32082950586016476d81d08587296476d8a8c852b095c3208643081e016459081f9034a2ec4453816f9db645ac0578343087a05ba02ccc0514c2281c53187ad07c2443402c8493098a0baa12bca5f1db62af20fac27102f200ac023832d08122c2412b87a300f1058e03c80a30f9e0782023c00b00560ec40bc8385057d00ae13881790336058c015942d07da0f6c31c863d0c8619040fa82c3052a011c183c5e308110a569688b09083907d61e68a908057058c0bc8271003a066c00583cf026e07d414a863d0c861904161802b07462a84094927a858700745668adf149e2864351833b01aa1fe40608edf06b900ae138801d02f2058c1e7800b026e07d414a864100563d745248a4d1c920ba4460829a805709c40bc801d02c60f3c005813703ea0a5431c819b008e4b4465c802b02524c740cbc353159104a63b387d9058500ae565802b15a9011e00e872f09ce424c07c836b03b6145c41c804702520f9c7fb8a128253285c0cb8128852b066c00e81cd159a2b7c5278a190676157406a836910ba342caff882b05a61ef418341cd833600746728a17149a0cec2ae83691a1657fc16981cc83eb2aec5608abf12ce291c3ec83b482c705e4138801d0336099c1c28f8b07ee058c5d9840916422c24470908b0f5a07e45d8866f013649ec31e8829150a0a5462a825482c709c40bc801d03360e147c583f70e76102c31c86430c82103c051841d07ba2c841b081f5034a3c044538f2d02c50f7600e819b159a293c56b80c1071107d6138801d03363e2c1fb841d0c82190c59083610106231c58488290f5a07d41ee8ac907f63154155441d94c2299c53187ad0055028e0fe909301460dac870841584d2076a207ca9114b23b6c00c8a8c88170e14196d3d110561e8c3978b7c857f002c213834d126a0afc62c407980160ec421386bd065a010414188a327ce01e2204d42326110ffe584825710524b1a1fbcabb15820f1452f414b84d2052c25443f586d6076a00cce370c7200621c2c00b082e0a0c13e8b0d00ea0ad4197951d070908fe35e88df0ffa13b40ac4149801618a40a4823e82771cbc35e813a87e7172c9fd43ed8dbe297a1f5ca15142656e450243d587aa2a2a1f4c10d14250f6e1ed8a4e87c7002c213914a866f2b7c19b8ad683c70ef40f143db949a3b5451e436194961d3c7af870110e2308c0d780ee83e70d840f9916a86cb06bc2b380ee819f20440678c3f06ca0b4c20643d5951e290409b926e879b2a3c4918dd6879729042ca8a42878b2c844a5843d1c6e2c24057801303be04142dd81f687832fbc19d8213199e440c62a86a503f22e441208f99020a25ba1dfcef5001703d400543bb84c20ee644e81ff0212156a1cecb370ae50e26350914f18aa1fe41aec33103fd01b63fb806d006d0a9e485811883d31fec6fb8354805300a43ec86a318aa0cac3fc8341044616a41ae927683131a8c3b882190da504be19887f881df124ca80402999820e7200cc4af015d002e0c5801904e206245418029001629d451f83ab14ae20748d24029805209c45418179129a29bc53a8a7d14ee3cbc53c802b982e1a84416838906a500a600c8271031200a400584390e52242c1d58a56805309c400c86bd150600a45848a57259e04bc3e787cd002a07840b981db04fa) (ReplayFast.packedGroup 6 0x3544088c7d1e5a167c2d587f30b2e079c0fc81a711a624641208901081a07ac829805d0f0e1d12036c17900b209c450c8bb31522009c0548a4f00da28d405f816714ce4f6456b40a981aa02e43904059804e09c402c8179019604bc0ac8045285a18f4054816729b502a6a168409087a02a2022c00b084e011415f834d08d205320b3d3e3013105660058427157e0fb46eb834d086e05361f880f325aa0bba097c00b0196109c1388027019f0bbc93882370bfe126a065c27102f2016472d8001004e002c06780cb029a190c320812f0c7a02a44718f09141a28a4542833b088603543908d67103e07fc1068331053104be065817900b2033c0a686410c86009c09792d11f6e05645258a4d0d5201da0acc6c902b24b5c50b415981aa31f42d583230b2e12dc881856e829b33940e68a8e825f032c067817900b209c44858e5b0002009c0818339065250b41ed9355140e288c84586431a16440c0ff8217041e0c2a065c0cf04e205e402c8027262e032c19483ec819f01640bc82711216002c01387891cb60bbc13e80e51446281c51e80cf26aa0e5c3d6824d0e021fcc63e40e58d6e09fc135816a819f242c0818339013a4d5451e8a071a16035405cc20d09a6254a04ec28301610166013800b00b2109c038406d87c6228c005842724aa08d404e828721ad016613380270d9209c403680590172032c067863d0c8619044718aa1141a2a1405484430f4e03548a9872103ce069c16988b1120208842d586b103d615943a340cb9422291c54d8c83151102e602c8175004d0166138806d004e027402c838507fe102204ec6b70f1214ca036c02700da032c03c809d07b501e603c80e4813b009c03c806d013a02e406780cb003a066c9688267004e03947c583cd26860db42c38735025e1bb437a869f09560d4c66d85aa825f1d943c987eb02fa0bd464e850e81cb002c20b83ab0e6a207c177830d065e527c13282e108d20d5a067c00b285a073409b40cb804e1ca403c86b507521bb205cc669004d027603685b704e22afc774809d157a20ac3548871035e110c0b3409d84e2291c19d8a11003a009c394809d15122d44685820d09a6318204ec02704e201b41f68981103e0532036c02700da01e611982ee80db009c39a8b9280b31e2417682f3064d00ae89c80df0d8609a43b04027801600ac01c802700b2299c1a18271158200acad583f302f22a4471b810d0c860f72013c059004e032c013805914c210f41388abb0056046c036882f0c7a190c23d8edb0f46001c5648079074a28ba036c02700b2298421e8271003a21c456480192975009e015800b007205e4138802b0236016400e8027102201b448592ff26aa288c51e8d21187a30fc73c950b00d501b61388059003a3e2c01383f702f2099c013908b2206252c0f381ff03f2234c4528bb102de28f404e8a5880b300ac005803900b22b340368adf0d4609c4560802b003a293c19d81791522333c5518b2f07ba043495b8a3480db00ac005803900b22b3400e8a4f067605e41c28283152228d4058821b28162b5a02cc00b005600e402c806d159609c455d83df12c200ac08d800b003a4c7452480b9145e20ac12f86390c7a190c320927b03fe07e437c92a9113e2b2406783d51e5a042489282450615033e2ef81ce81732b2c1388abb0236002c0bc813719ca49ec4b083e91972065a036c059005609c4005806d00720f3c005801d06ea05e405c83d480db00ac005803900b2007413883cf00da002c0bc81370173009c8459103165e079c0d381ff11a6240404e82e9149901b655f8ee912ce291c3ec8b6d198a07ac072405980560e140368059070a28bc1d28961079e00ac08d931d149205e414180b115162b2405c87ad115a371c12687f30d56092c22184450b1a542c1dd81e711a6033a02cc02b070a0164036801c80b30e14015805900db002c20b8425201e2c3489c86e70fba181416c837f0fb50166138802b070a01b41e7811b02f20a0c058805880ef01dc5104059804e422c8818b2f00b2079c0ff836111a60272058cb0d00161af4055827d04fe01d204ec33b18aa0cc4a8587f9019e0c6a02cca2700b22902036c3cf023620444ae8a2d00c6291c19d821b00b21ecc46287e90ef20bc2031c03900150166881881106762c5c10d80b703ce34840c388d3081a0b3c02f8024805709c40158e5b00c60164065806d14ce0cdc00c83f280db09c403180590056396c1f6942d0c8618f48459103034e24041748a65013a0064550405980c600ac1388059146a299c1a1843d12160fcc9cd812915ad0166031802b04e201b402c8a61087a21c45648e37025249ea02cc02b1cb609c4031806d02f20004058805908122c248b580af068610f461d88e1000e077c57d80fb14520c6c122812e80b3396c05880010b6e056432186410252103c02c8b211db645ac0578343087a2c2400381ff1462091407d833103ed05669e881298d7a1ff445189ed04d213b415c850302b102c65088a5f04ae42748b58b091536090c3d1830e80db396c7c5890b14be29844a48a3d1446281c781885d078e422c88181e7016207fa031c02b04e2018c036812915be28d466c8ad702f201945d9412980da018c015827102522b2c51792a919ca2b24032927a825301b4031800b005609c40bc8129151e2afc50b809d00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1406e8023022205c417c800b084e0d34369820d201e0dec1c080f317d611a421781d9075d008e07a80290046006400882a7003205fc088806d003201f40148011065101f60088302805303d400c80dd00220684088802902e206b414180b100f900a600c8121002205fc0d080dd1dee05c2011c019013a004600c80a70046004400c800b005205fc4c8806d80320cf2011c0190046029a035c0190379008e00c802301ce01ac0bf801104e20cd2035c019014e00a6413801900220efc0df83850375008e00c8023005205fc00c80110262029c0ca8caf02e100a6011802900320444008819502620e1461d811880470064011812100220efc0dc86210565004600881490032002c00883b100d606f40b88111001e0afc08c8ed502fd01ae00c81bd02e201b403540799db6039a036c00b0022003c0b140238016215c5a1401184e203d4011801900da05fc090801d00220064088817100f20be2008c0190676044400587290d6a07f45ca824300220e4437886ed0f2a05a2011c01902e20374088806d02fe06540bc812303720014090801d0136039c6cb82971a0e16642cb8ce518aa190c011409b803203740888171021a026c31c8ce48137424c1b581db0a2e0f9a036c09b003201b404ec0cb0359026e00c806d03420374088817100fa0064036809d035901f607387ad19f501b602e801902e201ae08880e7070a019676d811880bb0434013404d8636055c063821d06cd006607a80188053002c425872f04f50066138801915d6013451d805d001600a4213806515ba4aa40678ae480cb017435a80290e4e1974177405d80322bac569802904e2013451d83a502f22a5c02e8add01a61a84954824d0eca17b457287a30fca09f4020826f1146083436782f680bb09c400c8179152e2b4c0268a3b074a2bac0148ac712f2002c0168a1f00ba2b9496c86a319c6210c66081890962084403585b700ca29b41a18805129e0cc4232890d09a257fc79d864a80d72b4c1088a9712f22aa41b9831f098a15ac1a3846480bb00640058029005a287c37b827102f22a5c569804d14760e945758ac712f202740948a6d15520dcc18f83431fd2040459f8e79098a18ec4b7900103f20dc45c882191f3232f2026c02902f2002c1d8842705de0a0c13e8231040e0dec451803921ad00a6014801904e22bac005804d15ca017451d9307082e4aa456e86b50e4e04bc1cc86ed03d212f41778999045a03c202ec00b00ba01b4014405d80320134572802915d6017451d92a9023a2b7202ec27100322b1c52a8a1f009a00a43648aeb12f2099c02e8a9722a6035439082d3023a2b741898dc70646088445888b70656542c0c8405d809a05d4014404d80520064138804d01964c1a026c04d017200a2026c0290032295450f80a9039500a600c8aeb15a629541388979003a013457287671dee28ec02e8179152e00a40698f87021a2aa202ec01914aa2b4c0268ae515d61d9c66282151dee00744bc8a1f02f22a5c8a980292a161e441989096809b00645758ad314aa09c419d801d12f2204402e811b02f22a5c0268a3b1216086c05b8feb06c6018e61f80d700d50136138801915a601740bc8a9702361cec5758a5506760074563897900160ef41c28a6d1e02013403e8aa906e60c7c0668e7915ba1cbc2b1809b01461d943bd82090156170403180151af203140ea81e716ee03e480040a384ba0e743f5409b84ce0c7423c9107058a143a03ec04d14da3c041de833b15d62b4c56389790bd2043456e80d3237e0f843bc820902ae018c0628d8f02aa072407c8c9b0d0210ec3424063979a3b7c367835080bb00645698a55143e017451d80d9039501761388019158e287c5698a55067600744bc838514da325c0bc8a9722a6035468583fb1dbe02349e280d30da2009c25884b315520dcc18f856a804f1af4051872f09ce09e436d40198032018c013405980160ecc13e93bc804f05e400c811b004e09c400e80e500b22b045278a9106762cbc060809b07560bbc40f8f2d0b3e07e444f814d146a01742e5863d0212201c03e912480bb167c33e8681014a017416e414d92da08cc179829915ae124c948409b965e299ca70843d1876001a02cc05902f209c40a680e50032009c17782c5003a066c0b38ce5195e05f40ac8a2101364aa44038a4a82b32cbc8458caf023605bc79681592116440c1dc82b701ae542c6b3833082fb3edc4038a8482df32bc6eb8ce5144e28a41b69103056e201ca858a3109262c8a0b3c01d033629345198a8f1e5a059c31e86430c822a8440392d1139a2b54355824d049e05020b3c33b0cfa1a042ae81a305fa0ada0acc33b1d421a1417e82dc80b30534072802704e22afc02c93171bae04bc35a843705de1c9c0f490b50c9e1bb20a6c0190172009a097c81f0755039600e80190236009c13880cb01ca299c56083f3087a16dc71b8643000e5382072c02701963e2c3c4801d02f2006413880b912164d5402c8a23147a252479680e5072e1eb4126824b0bda2cf438286ab088a422c15240e5873212ac403927e81971e2400582ef04fa039205cc00b00db082c177405992c6291a00cc02704e2016450c83a702f22ecc03680b9149e0114533801929c102e61388ac1074e2b7c5978a9112da009c36491530e42030405c8b090033006496840b985a6) (ReplayFast.packedGroup 6 0xe8404d80ab067609341ca80f9024a053441587050c7203642678c2480b3005c08d80f5024a01644ae8e91157a2b0451691ab105621c412581af088616f202cc12d1ebe292c5278a21194620ac438824d0c861904221805903f104b60e1812d011306cc3d68ca3011106ce518833b04be2d6c0688b2f2116068e7ef89dc81131eb4438882b0c8619045ad88d7015a066c04482e6825b2b5c4b68a35067609349cd80d116b61114221858d05ba07fc0508156813f34ec53340678b96019a00bc0f5003a00440928017013e031c0a680b7015202ac023887106761114221882b0e6a190409681ff1b8e04dc79683530d56098204fc017079e049400e801104ce027c4a28f5f148e292c5278ca3105621c452180ad06da160c15e8813102e17a402184ab092a061c2d58a40813f005c05f8125077a099c0d1895d1d222af45608871088610dc5ad88d7034e14dc04f8290834f055c287829b0fdd068e08d812503362d6c40981a30efa2cbc46b910305cd068e00e8817080a167c597881316b6066c00886c915ae00246cb83870b8d005e0928189002e065e06680ab10e2011a0c4ca4b149e3b6c51e4017802e049469d819b14c6299c085c7ad10e22d6c05688d70215051e69d814714bd05f67ee88e10ea505e658b80c1002505d6066882c82df0a245384169992a2d6c6cb83c905821c320b3c1db04d209ac1aa82e4828f2964047828914b5005e69d8a5e80132d6c7e580170012054a015c01101ba00ac05c4009965e051c415882d0c820022002c0050479058e0028b5882b300141574155800a075a0a7c0052b9104960028124812f001404b414d800a2f820a5c00512ed05260028b7082870014601413b800a4ce209ac005289d04be0028e32825300141294109800a0f62078c0052bd503ae002927c81d3001421840e5800a491a06cc0052531035e00281b281a7001493a40cf800a4b32066c005279d032e0029312818f00144ba40c5800a2b8a05fc005029d02e60028142816f001452940b5800a2872058c005152902ae0028ada8153001456240a7800a2bc2052c005154d028e0028636813b0014568409b800a28e2047c00514d5008e00281210706050a008c0f500462924006801115922b345699593011e060c55d408f800a21c4568882b035e235c4b0914f19462d6c05693b70113059417f805997220502011c0f5000a0034a78800500b20494006911b0d4200c481792470046566c4158c2f0c86069c47b833b23d9008e0028125180a406c5ad802280d737d460c4063aa4a3972006c0f5000a018c83a806300d6004400680590112023c69d809a811334d4044409b94c203dc1aa809b105e575c21b815b19ea0fc204dc6391aaa49ea047c0631a6a0032044c34915950036008806300da01640068005158a04ec07b8aa725322fcc41584370f462a049e780b506aa16b2006c00500c64c44036801101ee003455385db11bd00360028ad100b2242c562806b0c7a0034540406d800a03aa031caeb00c629f2034c0ab0785018e566806b00b2011c4098ac112da1d9470e87830f022d6c69d815314ce2cbc06080b503ce1e8c83f4047800a2ba2006c00510561e8c9e68a390dee00442d0800d20ce011c3f986a511ca362c865400d800a29ac4ba8765016a4ea457186d50ede2dec00682f080b3060c008404d8ad201a2008c005002203740a1802b9a6a05c2008c0050056026c002802b00da00445688abb14922b3456488d716b63f7c07a8005159a2b44409896102ae023c4788ad30dde2cbc438908b276e0bfc0a04011809a0074008404d805603d4044402b800a0814036802b149200145688abb159a2d6c46b8fdf11f6422c5979103276d00ae00e802b0023004402c402b803a03d4002806d00b231545628ae912ea0494845802b06762cbc88181ff066239e4a8587f9009a018a015c06d005501660028058813703d4218406d80da02365458a91000a379a040c0f500ff0014199406d81ea0014036806b0cf20074046896115a22b345698ac916b6235c7ef959310e2055c415808107fa10ec09f87050fde093403f408181023f94112408d802202260028c0517c22bc456d910d105a30bc41586a106c901f62ca9103001501b6002806b003a01b45688acd15a62d6c0028ad112c2235c7ef910302ae04fc1a78a9c80f316545a980611d42002a031c00512ea2ba45788a1d067604343fc8a39279a27c48108feb00c602da036c06b069e1bdc008800502722ba457883c1154d01ae0028a4900b3294c69a8a4e808b440c40a821316a6002c0f382cf12064412020cc83026100ae0028ac515e22cbc4ba929904922a9a00cc0051501004680d8011283200ac00c40118fea1fdc008402b8fe61a9c3528e79047202341b34029880e3bb2008cc550ff2406c5ad801080471a840188b170b21006662a901b16b6538c0a9832b0ff200461a082232a6e1b52005cc950e19001613881790016008c2138005019e0064035811102fe0c04002802300b20112002c0190246008c06e8005037a00a40748119005639dc0738011037e00640de8029037500ae0de811102e216540988079002304d4008800b0d7a04a41d987fd103e228c4f6814b0082140c28380890d1d00a600280230022002c1a68135017e207c17783b3201e08ac0158c58800b03d400c81b902fe)) (q (ReplayFast.packedGroup 6 0x5c33c85b7010e053405380c11b8e060c41680b7016a0eb441581af00221b2402380b10286454c16984e30442231445a88cd004100fe0a68175014d00d607a8005016e00d41d0809b0156031c00b814d014e20ac31c803f0496029201fc5e5049a3664892403581ea00d401b8005008e02ac05b80c7002e0534053803f014a21c4415833b035e110c32281f900ee53746e38241018a16746b7403f800a029c0a68035006e011c05580170b6e21c441581af088619e403b84e30ace04d201bc005023e00140cb4035803a0042010c2d105161fba002c01d000a292c02b801701ea29544388f5f105606bc4a2807b00421914a6e8d971b8e07fc0fc8261006e16740828034804321c441581af0cf200845108d970d0d00864388c79149a20ac0c18a411fbe06bc4a280110cf2099c03b8a051b2e138c462803105a21fcc26281a6800b00140108a9f00ae005c01f833b16b6018c51880d104be2fbc6bf80d513b9018e00b8057002200845ad803f000a2a7c03d80631056191c322910301aa235c4ee40d5988e060c5464063867600fc54f92d10f6a1ecc03b8a1500c6235c4778d7f167e133c4ee8437188e0354546835504d2217a06ac7a325a21adc6cf82b50559008602b800500f60f3c07a80fd004228ec554897902c20cec125810702a24e6a010c0fd00ae001400886c9002e19e43d6833b1756060c010824b01f5008646b8a27128228a45ad8fdf29ba06440b288b70042333c356823904420d9a043c44d2015004e46b80d4800b16dc03d801100ae005c33c80f5024e259456e833b028228c4068825f16b62c5c0098437000a1adc7ef809f13ba077c14d85590fd21d94a08814504d20d548e583ef010e0fc2002c0f515ba2b547ce80050f2d0506093833b01ea2b744b285b700ae005c33c82670282060c1af8407080a05e4222844302a73f7c04f81df034d0506133812701ea2b744b2807b0022015c00b807725a22b540028b5b06f1049e00b827700f603d41e780570cf2235c07e814112f228ec0b0824d06764e6c5ad80f9035605442f682470e0a1aac2678fdf013e173c0a988ab0bca08ec0e98127143d05062db867901f721c43d6882b035e235c7ef8b5b0676110c5d584e30a3a03ea07ec05711ae005c03d80f500221b2413380fd12f20cec5ad814100ee060c50f8a970e423f7c04f8191036620ca0a0c0f5284d03f613388d71fbe2d6c06ac33b175603ea04fc8d701133f7c5ad815680f701ec07a818914a901ee02b80d5011234ec5d68a631446296c7c5824d2736092c03d91248113099c02b80170cf202247c580f5013e2d6c69d88d7175a29b4785894b01f61eb4881835b0521035602b801701aa34ec5318a230b6e19e407a8a6d0f5a21c441581af1f16093412f85bc81f71eb488181a681ab099c2db8057002e19e4044809f81ea2d6c69d88d7175a29b488193d1162e1eb40d140899a76298a02bc05714322b5c5278089074228d44b680fd152203546b380f515d60cec126885d1b2e44942c681ff01f60cc425a405795ae293c1d0896d00ae2a8c07e8a91255e03d40b48aea80af046c56b8a4f01120e8451a8011013e005c2db85e5067609349cd9125086e03e40d58057152203d413b8aeb0b9e365c2c684cf034a1c0c45087f31f7a169a02bc5e51786462c1b7929100de1e3402b4089803a099c5278ad7002e19e469d8a67011203f409b8a4f12da03d45758a1900221b2419d81670e422c5c6cb833b16b603540a08c210f82159c63e87f30b32165c38382510dd208820a0c1a503f222bc43f81d3060903f60c1801681132ce456b80170022293c69d8a6712da01dc56f8d9716b616e44094077877a077202cc647088220ba00bc01700b2031c05b80a9015602d402383ad067601dc04d824d224a03f407d8089023f03d405340899846453c2b684b480ef016400b80b504ce03d403b40438bb6010a03bc0ab008e02dc1d680a9024a05340a48c23088a110c8a7836d0c7a07e433d887f1722012c0d8814080b3005c40c805900ee291c4ae8abd158228b48d58a11067634ec068939b16b60e5407e80fb02a217b46e386ab04823f7c0b2407780b2005c40c8089128a03d45258a05149e29545108c2300ee093432186410fe61fd416684b48113016400b80f5023e20640448124823f206456b896d146a286419d80d1023e03d4092411f849a0e5407d80fd2736163422184b5064a15b408f868080b303d402c41b384a2371c1ca80fd0a35016613380171032049402c8f5f148e292c5028a4f194620ac4388445088619040f381f910f62e441b6804b028219ec0d8c38f025501660928267002e206402c819b03623a4455e8ac114222a6c6e3833b0202440c42e83951b4e1bec05941b19032066c5ad81b111ae06e450a92970b1106c60cd8ad71432172c551914f067604045978cdf170206c41ca4059824a099c2db805912ba3a4455e8ac1105621c40d7844316b6235c0d1c1a70efa1e5a02cc12504ce01640cd8b5b0366235c84581b922062cbc0d141b98f5a21c40568443034d06ce00b881916b6066c0088ad71b2e453c19d8009165e2b7c0ff8167025a055a0b3c405102a0b54333412d8a6e472c40987650a820a3433e80750c7205b40b34059824a099c0cd8d3b14c6299c3d68d9716b6235c05681a6802f005c02c80f5016e) (ReplayFast.packedGroup 6 0x23841a190830c82175200ed52702fa4f645164007818e02ac04780a7013a02a406686a10686365c4168bfd1fea23848b580af0106069400380e1118e229c16d81811ff21b52009c14f0026498400283b1024a005639d8c05002a2b2455d843f229e23841a1916b015e10f40ff82510596229445c8052802b0014a93881707f2100c04a87fd0672005455e93eb113623843208017a106277200ad52712961d4a009ca79129a29dc52b8a8314ea549c0be401186b2001600880050315004600e8027000a071453e894d002a29bc04f8b5b0022004c07a8a8322062c5c09f801714e2099c5aa4015800a29f44a680f51506440c58b8063030629d2009c0f5000a062c0028a83000a07140118679003a009c015801514f225347978a6f005e092c6238b5b002500be00281c501f629e2015c1830047008c013c0050031008e0928005038a007453e88d7179e511c53a8b5b0c86440c01b401d800a28fa00aca7d000b007407a80048013104c6184005800a0024088802f02fe05c4090813119ca191c322818d00ae02e2004c009004e00ac0028111005e008c0bf80b9055219e40b881210b6e00540d0833b04be33946eb84450f2d005613b86b50e52005404983d1101e0f940ad81da802b1ca435a930509da02140b9815b002a08a4048402f805600240128022804f001406b80090046001405c8029004b1adc156807302d61e34135827e804700140114009800a065408881710242063405c8009037e027c0ce4009800a00940d680b9001200ac40b83f9004e00a61548812804f1acc04c868f0896382a012c005032a02e40128123022205c40908027037e01045ad815d0d01009e004802b021a1ca435a86b303fa2e5412d80270fbe52dc049880f2126067ca1981da804b00241bb802a801b328c0984009800a02e40c6812102e204440ca810b01cd001607a801d0052029c02380b7001219e4002800d009a026c4f8803500a202c409d80a507922fbc58b910303f22e4437b8f991926029419d806717de2c5c88181f9172207fc46a81e7018e1bdc017802500be05dc14f840d0fd21fc469088290065019e6848eec804b00941908156809b00140068029014e011c05b80c700121bdc133833b009a029403380b1199e084c5a9910303fe020c45f81f3011e01e40628077028604a40f6825480f30cec27a86b104c20954b05406786ee0012026c00500120cfc0064029803a0014006811d009a00140068035001219e40148945149e290c51083770796290462394e900f21dfc0224057a2060282028c00506ee0032014c0290012013400280350cf2235c5e78b172206014402b8bef011207fa02bd103162e001400686b50012027c0ef829b03fe1fa42ac876502b20ab4039827e80a3014449e4029800a003401a837706762a8c4b692af152200a41e482130582420c3864051a86e27c451188d7129200341bb935516b601e2026c035009a014452a8a43140a00140068267001219e4527910317de35fc0f388a910f604041bb804b148204aca74895e80a30014006811d009a00d40028009001a015c133867906ee066c46b807b026e027c7ef8b5b115601444af941500ce283203dcd3b14b24b84953843280af001400687290d6a00244b68aa314320cec0808b17222e03044778167224a090c38e882b0c8a07fc0ab8c4703062a42026c005001a078c004400ba9d2002a01ac005069e002607a8008803f2cdc6ff4009800a00740068009008e02a405b8125003e029406c8d7f2116440c0fc8b91005f029437b83770162058c7cc83c8803f0024002802f016a049400e800d0d6a02dc19d83770e4e1acc27380350162007c3d184a50e3e026c0658fad06aa20b41008280805f001400e8086801303d40044021925a2542004c01d00420494002800d0012291c521828906ee2902004c021000a049401780010166000409286f700f6000450c85cb15460cec8418b1700123974026882a805f0084092811b005e2f3c02b80b395822a6c8818b1717de028604f81fe80af2f3c03d8056805f046c0108005001a04941bb8147026e2f3c0178ac11536027c033d103027d00be0108005001a2f3c0928377028e04dc0338289013e422c5978f2d0771008600e802112160494002802f147a003435a87270d66139c3d1871f105a0c5c40b843707f243a2043c807001901ee8818b1700c500be03d8005001a1ad401080bf024a1c9c35984e70f461c7c416882b062e10dc31c817b013200bc84981b5022501ee010890b024a046c0028bcf00ae440c58b806314be027c0ef829b10561fa431c87650ed2071c55f4057958228d45ad833b01a22cbc84182e70142167c16e4021803a0014092800d0042291c527810d2116440c5238b2f140a293c4a28377006a29043fb8345068e204c262877f0a9900860928bcf00422c5c02b406391ae2d6c01b4057a206099c5ad8016806f422c0ff8fdf02ad00d635a8b950d66090c3d18395105603e416f4021800a00345e78d3b0d922b04533800916b60cec56f8167102604b42e3401791ae054a002c0f5000a005c04d80ab016e00d405a80c7029a029c415882d035e0eb419d824d0ada163401e9124802f03d40028035016a005c05280ab016e0eb4063814d014e052441581af020203046e38da718ae02ca00bc03704ce001405580b7006a))) (q (q (ReplayFast.packedGroup 6 0x1d9404580750013002415a8605009e1f6a005c0f500fe498400588128027112415d8070801700043b2801504ce003c1e790ef029600bc60282ad0016004c621908b102e1df488181f900ae21fc0258790802b00f401c832f274d004e0058c430006205a007c0151026003c07a8a83001e00740098183003e29bc3bf8017005a53a403e402d803a003c538401d902600040078013003a1d942f2804101ea09dc13682ad00aa01bc01d86d900b61e6c09980730562173c379849d00c5007600985e5000209dc0e7800f0101004e00080130082040c00e401f801e29f200ec813001e03d454180010026008400e810f0dad007600e808d001e007a010c76500d2033a00ec01d0001004e03c800f01ea2a0c0099447102e204c16b802d14ea003c40b8001079e00847978a2514f229f4056856d256a017a03cc0790105004e0098083801e03d4131404f8d8a0dfa002c04f000901ee344800480f3080c0024011802209d203bcbc1000901ce08a800480e31b9c002406fa77a0012035c15f0009019e596800480c7037c002406183ca001202fc01109e5017696a800480b746340024059a3d2001202bc0110929015620d800480a737bc002405197f20012026cb0b000901161be800480830d34002403f8832001201ec411000900ee11b8004807308c40024035844e0012019c3b1000900c61d98004805b003c537401f82de29d200ec00501da17d42da808b050a12ec03a918d0456056c10f40158032003e0168004800700442cf8001079e005456b400181ea00040079497001e000405d80050406007c000800f00322a0c1718a7d14ee20bc3bb800321f6140400e8a70803f043400795e8803b01643b5401b8f9a09ac4ce400f803e000400e800f0046385400d8d3526610076000800f005e001403891e7098e155c00e402f874e052a013c4350009003e007800480470e9c05a401f8002009c72d400181ea000402380a7011e2c8406683431daa45ac057894b17fa069404188a7118e0d0c0c081ef05560b2402d8f62803714640024007800a09dc081813d000e228c2eb826907e9001e002813d0bca0c62001c0030d8d000607a800700022bd2003c005000e008c393815f00020b8c0178b2d1a52001400380230e4e1ad41cc86ed098e12f4117807501c6006c0618f55003d00be0028007004634a40f2402b800a1c9c081805d13d9008e0008f4e803f295c000c0f51a5200140008027000e498435a87270a320e643768b2d098e12f411b822f00ea038c00d80c30132392c08b8093190a076a000c005000e00043938519165a040a000c027000e00bc00086bd005619e41a7803100462aa45698aeb06e62a5c50f87771cf23f4c12e84c500c20d0c0ab801f0179008e011805900662fbc3b54033a13a2862015c007024a042406d802a806329b45338a591d6a296c9538c4729d20112017c005000e1af407b8c68805704941f988131d6a1ddca5d400781ea001a009cc530009002e02a8ac0800f57a401f800b14da2b74575800700262a5c7ee89791fa63f7c0b2815707ae0d0c364800511d225e40168a1f03660cac3fc86ab096e0324120401383060492005c00b04da002c00982730055004ea6780128057001c0028075046e064c77d401d800a08d4151400b80160ffc009401782722542005c5b70026005c0058013000e009c000802b003a00c44098765005d00c65c58004805f001435b806f231209a4634402b87da4b4409785a329c1007600290390146131c147801c804f00e4002401d80e61adc81c81452311004e00e8a5b004e4a9c52c8c9529d225245318a670026440c38640278306298ca119454803b001c005801d14c6299c3d68871105606bc00286790b6e09b48f38d9700e2138c28e8a22803b004452c894914c6297c409881705ae299c7ef84f3030e169cab287f306a5005601d8d9703cd002e005800680271eb4880400b800a13241c582851a521a22003c00b0032002c541800b14ee002c53c800b0d4254cc6028007002629c402c8fdd0ea5004e52b800b800e002c055808f014e027405286a1068615f43fc400b800a001c0058ad314c22a7484e80391425002e008800700162b744bc8aa914da1a841a187f92a6601ac128853d1162455c200400b802a001c005896514c62a7c5468213068610f41448ccf078a1a8c1cd400b802a001c3508c052a66446c01880130cf2007452d92a700162962009d11b0d4254cc6028007029e05f400940158306005200ec02300b23f742c84015800a001c00e83b1029e005494b93ea802b2c24a938bb70f6e00540be8abe80272a6c54483d30015001e00985b7011e029c00380178cf2008a009c5b7002e19e40098ad314c2008e21e8343004638da009c4ad002e19e42db801314c610f41a193eb0047420c5fe80228027005c33c80130b6e1a84809911b0062053c013843d0309009e49181fa802f0044009801715922b4c55d8a6112c211ec545843f165e168c8a7834322d602bc3db8817071a124c01e4017824a009c5318abd2a4e3f74597889b0b3e0d0c00b40278b6e1a845db911b2a6600c40a7817d2a120d0c011c94b09c5004e0c185b7000e004c00ecc05029e007456e88fb147638d4350834311363f7475485ed167a055c2b484d0803b301400e8ac927b228ba00ed527003a2af49f5889b1fba) (ReplayFast.packedGroup 4 0x260088009284d00460048003268610dc9b38001001e00f40298071009a0a4c008818301e601741564011817e4e72005c6b700820094156803f056a0c5427c4009800600040208bc4800b1adc0a2878b03e224dc0ed89e902b5000e07a80030032000c053809d00020f3c00280c5008e03ac069809707ce33946eb82fb058e07ac47a40058016000400486bd008200142d682ad00361812004c0090002002c07880048017000c04e80ab0d42029c00480b1018e011c0aa814d02921bfc0d7856701de305a004c0030032000c00480f5014e00040238041166a01b2004c0ab030603d4000803d001e02fc0a4843700e201346e08485090600cc149400381ea498440980090016003c0d48003000201043b28021190205cc40b83f90f36346c15a804503b6066414e400b8002002c0014009a4c2204c0008003002a004400480410eca00846408173102e0fe43cd8d1b07e20ad40ed81c1055a051413480270145005635e8041006a0964aae401180064984000800b9a520012004d2610002000c40986bd00821d940028285011601541cf8074800703d4930807f001600540748c050002010401e881710261d9400180090559000e007881321de0b5c0a580e5188600440018d352206114c01b8ac90ada131200ac07f0002010401e8813050a)) (q (ReplayFast.packedGroup 3 0x44001800102221eb4154800b003100160008011032a039c08887ad001e0014006400f8006000401440058022000406b801501ce04443d680170032004c0f080050146063c007834b03b500660008310802f000406b811101ce00c400b801300de07840024017800201940084015802200040ca80e702221eb4006800101ae13240738043050a176c1c581a100f6383c1269039036d00460008170801f0154028816d01e6017403a40099026000e05c800181ea00040018011001e002405a80a7018e000c00080ab004605340aa814900321114029809b049a15b42f6858d00921c12004c00300120004008c0410205) (q (ReplayFast.packedGroup 2 0x41544005800a01dc07a800103160014000800f02220464006800702620004002800d00160684393826d00d6019c02c85f701fd003e0008195022204640028001001a00ac1c9400d8022000c0008d3501b9002e00188130022000c00280010eca1ddc03080dc800b00040c580f50002039c06b80050012) (ReplayFast.packedGroup 0 0x480050006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472733 : (runProg 6 (evenMask 217) (s2472733,get4 s2472733 0) p2472733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472733 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3096,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z4014,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2272⟩,⟨⟨(R u7 Z297 7),Z3372,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,(R Z4100 u32 32),Z984,Z984⟩,Z1635,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u27 Z484 27),Z3670,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u7 Z1129 7),(R u100 Z1837 100),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3942,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1320 u122 122),Z2005,Z2770⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u110 Z3200 110),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z4032,Z868,Z868⟩,Z1517,(R u110 Z2367 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3427,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4127,Z1004,Z1004⟩,(R u65 Z1676 65),(R u57 Z2490 57)⟩,⟨⟨Z533,Z3823,Z533,Z533⟩,Z1176,Z1881,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z691 7),(R Z3962 u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1379 27),Z2117,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z4052,Z897,Z897⟩,Z1550,Z2390⟩,⟨⟨(R u65 Z411 65),Z3517,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1053 u69 69),(R Z4143 u120 120),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1725,(R u121 Z2529 121)⟩,⟨⟨Z564,Z3905,Z564,Z564⟩,(R u57 Z1226 57),(R u6 Z1921 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z729 71),Z3978,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3314 u120 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z948 u91 91),Z4083,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1614,Z2420⟩,⟨⟨Z451,Z3611,Z451,Z451⟩,⟨(R u70 Z1095 70),Z4159,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1775 100),Z2577⟩,⟨⟨(R Z601 u5 5),Z3925,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨Z787,(R Z3998 u45 45),Z787,Z787⟩,Z1457,(R u100 Z2254 100),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3100 u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),(R Z4019 u32 32),(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1502 u32 32),Z2317⟩,⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z991,Z4115,Z991,Z991⟩,Z1639,(R u110 Z2463 110)⟩,⟨⟨Z496,Z3697,Z496,Z496⟩,(R u71 Z1142 71),(R u100 Z1845 100),Z2621⟩,⟨⟨(R u70 Z661 70),Z3946,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1333 27),(R Z2033 u36 36),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3231,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z4038,Z875,Z875⟩,Z1522,(R u110 Z2372 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3469,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z4131,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1687 u105 105),(R u57 Z2499 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3866,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1190,Z1889,Z2677⟩,⟨⟨(R u7 Z701 7),Z3966,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2809⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3293,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u27 Z903 27),Z4056,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1562,(R Z2404 u45 45)⟩,⟨⟨Z425,Z3545,Z425,Z425⟩,⟨(R u6 Z1065 6),Z4147,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1733 100),Z2541⟩,⟨⟨Z568,Z3911,Z568,Z568⟩,(R u57 Z1234 57),(R u110 (R u70 Z1940 70) 110),Z2727⟩,⟨⟨Z739,Z3982,Z739,Z739⟩,(R Z1424 u91 91),Z2201,Z2832⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3318,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z4087,Z952,Z952⟩,Z1620,Z2425⟩,⟨⟨Z459,Z3635,Z459,Z459⟩,⟨(R u70 Z1102 70),(R Z4163 u120 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,Z2586⟩,⟨⟨Z612,Z3929,Z612,Z612⟩,Z1296,(R u7 Z1977 7),Z2755⟩,⟨⟨(R u1 Z795 1),Z4002,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,(R u100 Z2258 100),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z4024,Z849,Z849⟩,Z1508,(R u110 Z2358 110)⟩,⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z996,(R Z4119 u120 120),Z996,Z996⟩,(R u1 Z1649 1),Z2469⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,(R u71 Z1150 71),(R u100 Z1849 100),Z2627⟩,⟨⟨(R u70 Z670 70),Z3952,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u100 Z2048 100),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z4042,Z882,Z882⟩,Z1531,(R u110 Z2378 110)⟩,⟨⟨(R u1 Z379 1),Z3488,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,(R Z4135 u45 45),Z1035,Z1035⟩,Z1701,(R u57 Z2506 57)⟩,⟨⟨Z555,Z3897,Z555,Z555⟩,(R Z1212 u120 120),(R Z1900 u69 69),(R u100 Z2687 100)⟩,⟨⟨(R Z709 u143 143),Z3970,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1412,Z2158,Z2813⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3300,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z913 27),Z4060,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1570,Z2411⟩,⟨⟨Z433,Z3551,Z433,Z433⟩,⟨(R u6 Z1073 6),Z4151,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1757,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z575,Z3917,Z575,Z575⟩,(R u121 Z1252 121),(R u70 Z1947 70),Z2736⟩,⟨⟨(R Z760 u32 32),Z3988,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1429,(R (R Z2219 u105 105) u123 123),Z2846⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3322,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4092 u32 32),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1626,Z2431⟩,⟨⟨Z468,Z3644,Z468,Z468⟩,⟨(R u7 Z1113 7),Z4167,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,(R Z2591 u122 122)⟩,⟨⟨Z619,Z3933,Z619,Z619⟩,Z1301,(R u71 Z1993 71),Z2760⟩,⟨⟨(R u1 Z806 1),Z4006,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1477 u125 125),Z2262,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3182 u46 46) u61 61) u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,(R Z4028 u120 120),Z858,Z858⟩,Z1512,(R u110 Z2362 110)⟩,⟨⟨Z315,Z3412,Z315,Z315⟩,⟨Z1000,(R Z4123 u45 45),Z1000,Z1000⟩,(R u1 Z1656 1),(R u110 Z2475 110)⟩,⟨⟨(R Z526 u91 91),Z3810,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u71 Z1156 71),(R (R Z1874 u5 5) u45 45),(R Z2641 u123 123)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3958,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 Z2074 57),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3247,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z4046,Z892,Z892⟩,(R u27 Z1545 27),Z2382⟩,⟨⟨(R u65 Z399 65),Z3498,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,(R Z4139 u45 45),Z1043,Z1043⟩,(R u100 Z1720 100),(R u121 Z2522 121)⟩,⟨⟨Z560,Z3901,Z560,Z560⟩,Z1216,(R u6 Z1909 6),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z721 71),Z3974,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,Z2181,Z2818⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3309,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z4079,Z928,Z928⟩,(R Z1582 u91 91),Z2415⟩,⟨⟨Z443,Z3603,Z443,Z443⟩,⟨(R u70 Z1086 70),Z4155,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1768 u36 36),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z579,(R Z3921 u45 45),Z579,Z579⟩,Z1269,Z1958,Z2745⟩,⟨⟨Z777,Z3994,Z777,Z777⟩,(R (R Z1451 u61 61) u157 157),Z2250,(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,(R Z4096 u32 32),Z979,Z979⟩,Z1631,Z2435⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,(R u7 Z1122 7),(R u100 Z1831 100),Z2606⟩,⟨⟨(R Z628 u69 69),Z3937,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1312,(R u71 Z2000 71),Z2765⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,(R u100 Z2266 100),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3097,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z4015,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,(R u110 Z2304 110)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3373,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,(R Z4101 u32 32),Z985,Z985⟩,Z1636,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z487,Z3689,Z487,Z487⟩,(R u7 Z1130 7),(R u100 Z1839 100),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3943,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1321 u122 122),Z2011,Z2771⟩⟩,⟨⟨⟨Z35,(R u110 Z3204 110),Z35,Z35⟩,⟨Z871,Z4034,Z871,Z871⟩,Z1518,(R u110 Z2368 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1013,(R Z4128 u120 120),Z1013,Z1013⟩,(R u65 Z1679 65),(R u57 Z2493 57)⟩,⟨⟨Z538,Z3824,Z538,Z538⟩,(R Z1184 u32 32),Z1883,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3963,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1383 27),Z2126,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z4053,Z898,Z898⟩,(R u27 Z1552 27),Z2392⟩,⟨⟨(R Z417 u105 105),Z3519,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1056 u69 69),Z4144,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,(R u121 Z2531 121)⟩,⟨⟨Z565,Z3906,Z565,Z565⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1924 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z730 71),Z3979,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2824⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3315 u120 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z949 u91 91),Z4084,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1616,Z2421⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨(R u70 Z1097 70),Z4160,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1777 100),Z2579⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3926,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨Z789,Z3999,Z789,Z789⟩,Z1459,Z2255,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3101 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z4021,Z840,Z840⟩,(R Z1503 u32 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z992,Z4116,Z992,Z992⟩,Z1640,(R u110 Z2464 110)⟩,⟨⟨Z501,Z3750,Z501,Z501⟩,(R u71 Z1144 71),(R u100 Z1846 100),Z2623⟩,⟨⟨(R u70 Z664 70),Z3947,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1334 27),(R Z2034 u36 36),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,(R Z4039 u45 45),Z876,Z876⟩,Z1523,(R u110 Z2374 110)⟩,⟨⟨Z368,Z3470,Z368,Z368⟩,⟨(R Z1027 u5 5),(R Z4132 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3868,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1191,Z1890,(R u100 Z2681 100)⟩,⟨⟨(R u7 Z703 7),Z3967,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2810⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3294,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z905,Z4057,Z905,Z905⟩,Z1563,(R Z2408 u45 45)⟩,⟨⟨Z427,Z3546,Z427,Z427⟩,⟨(R u6 Z1067 6),Z4148,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1736,Z2547⟩,⟨⟨Z569,Z3912,Z569,Z569⟩,(R u57 Z1235 57),(R u70 Z1941 70),Z2729⟩,⟨⟨Z743,Z3983,Z743,Z743⟩,(R Z1425 u91 91),Z2214,Z2843⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3319,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z4088,Z954,Z954⟩,Z1621,Z2427⟩,⟨⟨Z460,Z3639,Z460,Z460⟩,⟨(R u70 Z1103 70),(R Z4164 u120 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,(R Z2588 u122 122)⟩,⟨⟨Z613,Z3930,Z613,Z613⟩,Z1297,(R u7 Z1978 7),Z2757⟩,⟨⟨(R u1 Z798 1),Z4003,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,Z2259,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z852,Z4025,Z852,Z852⟩,Z1509,(R u110 Z2359 110)⟩,⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z997,Z4120,Z997,Z997⟩,(R u1 Z1650 1),Z2471⟩,⟨⟨(R Z521 u91 91),Z3757,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u71 Z1152 71),(R u100 Z1850 100),Z2632⟩,⟨⟨(R u70 Z673 70),(R Z3953 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R Z2061 u120 120),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z4043,Z884,Z884⟩,Z1532,(R u110 Z2379 110)⟩,⟨⟨(R u1 Z383 1),Z3489,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1037,(R (R Z4136 u45 45) u120 120),Z1037,Z1037⟩,Z1710,Z2511⟩,⟨⟨Z556,Z3898,Z556,Z556⟩,(R Z1213 u120 120),(R Z1901 u69 69),Z2688⟩,⟨⟨(R u71 Z714 71),(R Z3971 u120 120),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,(R u110 Z2161 110),Z2814⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3302,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z916 27),Z4061,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1575,Z2412⟩,⟨⟨Z434,Z3598,Z434,Z434⟩,⟨(R u6 Z1074 6),Z4152,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1758,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z576,Z3918,Z576,Z576⟩,(R u121 Z1260 121),(R u110 (R u70 Z1949 70) 110),Z2738⟩,⟨⟨(R Z763 u32 32),(R Z3989 u32 32),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1430,(R (R Z2220 u105 105) u123 123),Z2847⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z4093 u32 32) u45 45),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1627,Z2432⟩,⟨⟨Z469,Z3645,Z469,Z469⟩,(R u7 Z1116 7),(R u100 Z1827 100),(R Z2592 u122 122)⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,Z1303,(R u71 Z1994 71),Z2761⟩,⟨⟨(R u1 Z808 1),(R Z4007 u120 120),(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1478 u125 125),(R u100 Z2263 100),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z4029,Z860,Z860⟩,Z1513,(R u110 Z2363 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3415,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4124,Z1001,Z1001⟩,(R Z1661 u161 161),(R u110 Z2477 110)⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,Z1158,(R (R Z1876 u5 5) u45 45),(R Z2642 u123 123)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3959,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1375,(R u57 Z2078 57),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3257,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z4047,Z894,Z894⟩,(R u27 Z1546 27),Z2387⟩,⟨⟨(R u65 Z402 65),Z3500,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1045,Z4140,Z1045,Z1045⟩,(R u100 Z1721 100),(R u121 Z2523 121)⟩,⟨⟨Z561,Z3902,Z561,Z561⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1912 6),Z2700⟩,⟨⟨(R u71 Z723 71),Z3975,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,Z2183,Z2819⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3311 u120 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z4080,Z931,Z931⟩,(R Z1583 u91 91),Z2416⟩,⟨⟨Z446,Z3608,Z446,Z446⟩,⟨(R u70 Z1089 70),Z4156,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1769 u36 36),Z2568⟩,⟨⟨Z580,(R Z3922 u45 45),Z580,Z580⟩,Z1275,(R u7 Z1962 7),(R Z2747 u125 125)⟩,⟨⟨Z781,Z3995,Z781,Z781⟩,(R (R Z1452 u61 61) u157 157),(R u100 Z2251 100),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3351,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,(R Z4097 u32 32),Z980,Z980⟩,Z1632,Z2444⟩,⟨⟨(R u27 Z477 27),Z3663,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u7 Z1124 7),(R u100 Z1833 100),Z2610⟩,⟨⟨(R Z630 u69 69),Z3938,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1317 u122 122),(R u71 Z2002 71),Z2766⟩,⟨⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,(R u100 Z2267 100),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3098,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z834 65),Z4016,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,(R u110 Z2306 110)⟩,⟨⟨(R u71 Z301 71),Z3375,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z4113,Z986,Z986⟩,Z1637,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u27 Z490 27),Z3690,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1132 u151 151),(R u100 Z1840 100),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3944,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1327 27),Z2019,Z2776⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,(R Z4035 u32 32),Z872,Z872⟩,Z1519,(R u110 Z2369 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z4129,Z1019,Z1019⟩,(R u65 Z1682 65),(R u57 Z2496 57)⟩,⟨⟨Z539,Z3825,Z539,Z539⟩,(R Z1187 u32 32),Z1884,Z2675⟩,⟨⟨(R u7 Z695 7),Z3964,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1384 27),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),(R Z4054 u45 45),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1553 27),Z2399⟩,⟨⟨Z421,Z3522,Z421,Z421⟩,⟨Z1057,Z4145,Z1057,Z1057⟩,(R u100 Z1730 100),(R u121 Z2532 121)⟩,⟨⟨Z566,Z3907,Z566,Z566⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1935 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),Z3980,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1422 u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2829⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3316 u120 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z950 u91 91),Z4085,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1617,Z2422⟩,⟨⟨Z454,Z3632,Z454,Z454⟩,⟨(R u70 Z1099 70),Z4161,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1778 100),Z2580⟩,⟨⟨Z609,Z3927,Z609,Z609⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1973 7),Z2753⟩,⟨⟨Z791,Z4000,Z791,Z791⟩,Z1460,Z2256,Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3102 u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z4022,Z845,Z845⟩,(R Z1505 u32 32),(R u110 Z2356 110)⟩,⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z994,Z4117,Z994,Z994⟩,(R u1 Z1644 1),(R u110 Z2465 110)⟩,⟨⟨Z504,Z3752,Z504,Z504⟩,(R u71 Z1146 71),(R u100 Z1847 100),Z2624⟩,⟨⟨(R u70 Z667 70),Z3948,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1336 27),(R u100 Z2038 100),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z4040,Z878,Z878⟩,Z1525,(R u110 Z2376 110)⟩,⟨⟨(R u1 Z370 1),Z3471,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,(R Z4133 u45 45),Z1032,Z1032⟩,Z1698,(R u57 Z2503 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3895,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1194,Z1892,Z2682⟩,⟨⟨(R u7 Z704 7),Z3968,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u110 Z2154 110),Z2811⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3296,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z907 27),Z4058,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1564,Z2409⟩,⟨⟨Z428,Z3547,Z428,Z428⟩,⟨(R u6 Z1069 6),(R Z4149 u120 120),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1744,Z2551⟩,⟨⟨Z570,(R Z3913 u32 32),Z570,Z570⟩,(R u121 Z1249 121),(R u70 Z1944 70),Z2730⟩,⟨⟨Z746,Z3984,Z746,Z746⟩,(R Z1426 u91 91),(R (R Z2217 u105 105) u123 123),Z2844⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3320,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u148 148),Z4089,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1622,Z2429⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨Z1105,Z4165,Z1105,Z1105⟩,Z1786,(R Z2589 u122 122)⟩,⟨⟨Z616,(R Z3931 u120 120),Z616,Z616⟩,Z1298,(R u71 Z1988 71),Z2758⟩,⟨⟨(R u1 Z802 1),Z4004,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,(R u100 Z2260 100),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z4026,Z854,Z854⟩,Z1510,(R u110 Z2360 110)⟩,⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4121,Z998,Z998⟩,(R u1 Z1653 1),(R u110 Z2473 110)⟩,⟨⟨(R Z524 u91 91),Z3767,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u71 Z1153 71),(R u100 Z1851 100),Z2636⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R Z3954 u32 32),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u57 Z2067 57),Z2797⟩⟩,⟨⟨⟨Z88,Z3245,Z88,Z88⟩,⟨Z886,(R Z4044 u120 120),Z886,Z886⟩,Z1533,(R u110 Z2380 110)⟩,⟨⟨(R Z391 u137 137),Z3491,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1039,(R Z4137 u45 45),Z1039,Z1039⟩,(R Z1715 u36 36),(R u121 Z2516 121)⟩,⟨⟨Z557,Z3899,Z557,Z557⟩,(R Z1214 u120 120),(R Z1902 u69 69),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z717 71),(R Z3972 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,(R (R Z2167 u105 105) u122 122),Z2815⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3303,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z4062,Z921,Z921⟩,Z1576,Z2413⟩,⟨⟨Z437,Z3599,Z437,Z437⟩,⟨(R u6 Z1076 6),Z4153,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z577,Z3919,Z577,Z577⟩,(R u121 Z1261 121),(R u70 Z1950 70),Z2739⟩,⟨⟨Z771,(R Z3990 u32 32),Z771,Z771⟩,Z1439,(R Z2221 u123 123),Z2849⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3324,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4094 u32 32),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1628,Z2433⟩,⟨⟨Z472,Z3649,Z472,Z472⟩,(R u7 Z1118 7),(R u100 Z1828 100),(R Z2593 u122 122)⟩,⟨⟨Z625,Z3935,Z625,Z625⟩,Z1307,(R u71 Z1997 71),Z2762⟩,⟨⟨(R u1 Z811 1),(R Z4008 u120 120),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1479 u125 125),(R u100 Z2264 100),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z4030,Z863,Z863⟩,Z1514,(R u110 Z2365 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4125,Z1002,Z1002⟩,(R u65 Z1670 65),Z2486⟩,⟨⟨Z528,Z3818,Z528,Z528⟩,Z1163,Z1879,Z2643⟩,⟨⟨Z686,Z3960,Z686,Z686⟩,(R u27 Z1377 27),(R u57 Z2080 57),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z4049,Z895,Z895⟩,(R u27 Z1547 27),Z2388⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z4141,Z1048,Z1048⟩,(R u100 Z1722 100),(R u121 Z2525 121)⟩,⟨⟨Z562,Z3903,Z562,Z562⟩,(R u57 Z1223 57),(R u6 Z1915 6),Z2713⟩,⟨⟨(R u71 Z726 71),Z3976,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,Z2185,Z2820⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3312 u120 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,(R Z4081 u45 45),Z937,Z937⟩,(R Z1585 u91 91),Z2418⟩,⟨⟨Z448,Z3609,Z448,Z448⟩,⟨(R u70 Z1091 70),Z4157,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1773 100),Z2570⟩,⟨⟨Z586,Z3923,Z586,Z586⟩,Z1277,(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨⟨Z784,Z3996,Z784,Z784⟩,(R (R Z1454 u61 61) u157 157),Z2252,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3352,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z981,(R (R Z4098 u32 32) u120 120),Z981,Z981⟩,Z1633,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u27 Z480 27),Z3665,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u7 Z1126 7),(R u100 Z1834 100),Z2613⟩,⟨⟨Z633,Z3940,Z633,Z633⟩,(R Z1318 u122 122),(R u71 Z2003 71),Z2767⟩,⟨⟨(R u65 Z826 65),Z4012,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2268,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3099 u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z4018,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,(R u110 Z2311 110)⟩,⟨⟨(R u71 Z302 71),Z3376,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,(R Z4114 u45 45),Z990,Z990⟩,Z1638,(R u110 Z2462 110)⟩,⟨⟨(R u27 Z493 27),Z3696,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1139 71),(R u100 Z1841 100),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3945,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1328 27),Z2025,Z2779⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3211,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z4037,Z873,Z873⟩,Z1520,(R u110 Z2371 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z4130,Z1022,Z1022⟩,(R u65 Z1685 65),(R u57 Z2497 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3854,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1189 u32 32),Z1886,(R u100 Z2676 100)⟩,⟨⟨(R u7 Z697 7),Z3965,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1385 27),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2808⟩⟩,⟨⟨⟨Z141,Z3291,Z141,Z141⟩,⟨Z902,Z4055,Z902,Z902⟩,(R Z1558 u32 32),Z2401⟩,⟨⟨Z424,Z3524,Z424,Z424⟩,⟨(R u6 Z1063 6),Z4146,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1731 100),Z2537⟩,⟨⟨Z567,Z3908,Z567,Z567⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z735,Z3981,Z735,Z735⟩,(R Z1423 u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2830⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3317,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,(R Z4086 u120 120),Z951,Z951⟩,Z1619,Z2424⟩,⟨⟨Z457,Z3633,Z457,Z457⟩,⟨(R u70 Z1100 70),(R Z4162 u120 120),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1780 100),Z2583⟩,⟨⟨Z610,Z3928,Z610,Z610⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1976 7),Z2754⟩,⟨⟨Z792,Z4001,Z792,Z792⟩,Z1465,(R u100 Z2257 100),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3104 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,(R Z4023 u45 45),Z847,Z847⟩,(R Z1507 u32 32),(R u110 Z2357 110)⟩,⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z995,Z4118,Z995,Z995⟩,(R u1 Z1647 1),Z2468⟩,⟨⟨Z507,Z3754,Z507,Z507⟩,(R u71 Z1148 71),(R u100 Z1848 100),Z2626⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3951,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u27 Z1339 27),(R u100 Z2042 100),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z4041,Z880,Z880⟩,Z1526,(R u110 Z2377 110)⟩,⟨⟨(R u1 Z377 1),Z3472,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,(R Z4134 u45 45),Z1034,Z1034⟩,Z1699,(R u57 Z2505 57)⟩,⟨⟨Z554,Z3896,Z554,Z554⟩,Z1200,Z1895,(R u100 Z2683 100)⟩,⟨⟨(R u7 Z706 7),Z3969,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R u110 Z2156 110),Z2812⟩⟩,⟨⟨⟨Z188,Z3297,Z188,Z188⟩,⟨Z911,(R Z4059 u120 120),Z911,Z911⟩,Z1569,Z2410⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,⟨(R u6 Z1071 6),Z4150,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,Z2560⟩,⟨⟨Z574,(R Z3914 u32 32),Z574,Z574⟩,(R u121 Z1251 121),(R u110 (R u70 Z1946 70) 110),Z2732⟩,⟨⟨Z752,Z3987,Z752,Z752⟩,Z1428,(R Z2218 u105 105),Z2845⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3321,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4091 u32 32),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1623,Z2430⟩,⟨⟨Z466,Z3642,Z466,Z466⟩,⟨Z1110,Z4166,Z1110,Z1110⟩,Z1789,Z2590⟩,⟨⟨Z618,(R Z3932 u120 120),Z618,Z618⟩,Z1300,(R u71 Z1991 71),Z2759⟩,⟨⟨(R u1 Z804 1),Z4005,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1476 u125 125),Z2261,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z4027,Z856,Z856⟩,Z1511,(R u110 Z2361 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3390,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4122,Z999,Z999⟩,(R u1 Z1655 1),(R u110 Z2474 110)⟩,⟨⟨(R Z525 u91 91),Z3769,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u71 Z1155 71),Z1852,Z2639⟩,⟨⟨(R u70 Z676 70),Z3957,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u57 Z2072 57),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3246,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z4045,Z889,Z889⟩,Z1534,(R u110 Z2381 110)⟩,⟨⟨(R u65 Z396 65),Z3495,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,(R Z4138 u45 45),Z1041,Z1041⟩,(R Z1716 u36 36),(R u121 Z2519 121)⟩,⟨⟨Z558,Z3900,Z558,Z558⟩,(R Z1215 u120 120),Z1905,(R u100 Z2693 100)⟩,⟨⟨(R u71 Z720 71),Z3973,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,Z2170,Z2817⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3306,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,(R Z4077 u32 32),Z925,Z925⟩,(R Z1581 u91 91),Z2414⟩,⟨⟨Z440,Z3602,Z440,Z440⟩,⟨(R u6 Z1077 6),(R Z4154 u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z578,Z3920,Z578,Z578⟩,(R Z1263 u91 91),(R u110 (R u70 Z1951 70) 110),Z2742⟩,⟨⟨Z775,Z3993,Z775,Z775⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2222 u105 105) u123 123),Z2850⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,(R Z4095 u32 32),Z978,Z978⟩,Z1629,Z2434⟩,⟨⟨Z473,Z3651,Z473,Z473⟩,(R u7 Z1120 7),(R u100 Z1829 100),Z2594⟩,⟨⟨(R Z627 u69 69),Z3936,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1309,(R u71 Z1999 71),Z2764⟩,⟨⟨(R Z814 u145 145),Z4009,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1480 u125 125),Z2265,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u110 Z3198 110),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z4031,Z866,Z866⟩,Z1516,(R u110 Z2366 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3425,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4126,Z1003,Z1003⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨Z532,Z3820,Z532,Z532⟩,Z1170,Z1880,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z688 7),(R Z3961 u45 45),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1378 27),(R Z2086 u45 45),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,(R Z4050 u32 32),Z896,Z896⟩,Z1549,Z2389⟩,⟨⟨(R u65 Z408 65),Z3505,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z4142,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1724,(R u121 Z2528 121)⟩,⟨⟨Z563,Z3904,Z563,Z563⟩,(R u57 Z1225 57),(R u6 Z1918 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z727 71),Z3977,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,Z2188,Z2821⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3313,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z945 u91 91),Z4082,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1586 u91 91),Z2419⟩,⟨⟨Z450,Z3610,Z450,Z450⟩,⟨(R u70 Z1093 70),(R Z4158 u120 120),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1774 100),Z2571⟩,⟨⟨Z592,Z3924,Z592,Z592⟩,Z1281,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨Z786,(R Z3997 u45 45),Z786,Z786⟩,Z1455,Z2253,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3353,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,(R Z4099 u32 32),Z982,Z982⟩,Z1634,(R (R (R Z2457 u44 44) u46 46) u176 176)⟩,⟨⟨Z481,Z3668,Z481,Z481⟩,(R u7 Z1127 7),(R u100 Z1835 100),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3941,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1319 u122 122),(R u71 Z2004 71),Z2768⟩,⟨⟨(R u65 Z828 65),Z4013,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,(R u100 Z2269 100),Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472733 ok2472733)
