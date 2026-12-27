import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 16040714443) (lf 136355080093864)) (node (node (lf 954848893111279762) (lf 1523770) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550824083) (lf 999917878962176198) (lf 141303956185305)) (node (lf 4093878299) (lf 33539064504365) (lf 123709890977997) (lf 3178761)) (node (lf 12013887651) (lf 56630687883331) (lf 1585320401457348640) (lf 3440955))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 499757) (lf 5839167571) (lf 8389484589)) (node (node (lf 1253401) (lf 2031736) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 1008925627905638552) (lf 8255135803)) (node (lf 14832345237) (lf 851282596235411612) (lf 8265136760400524181660) (lf 3522835)) (node (lf 1368103) (lf 1663051) (lf 9445746397716005191888) (lf 3342667))) (node (node (node (lf 5570256915) (lf 116558433779736) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 14698569923) (lf 69826438324303)) (node (node (lf 119307817394325) (lf 138552827412566) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119913) (lf 121510733439179) (lf 1720444884026638398)) (node (lf 12819112095) (lf 105015844126878) (lf 69825364451415) (lf 3211553)) (node (lf 1384489) (lf 1053955576194228418) (lf 1605796) (lf 3490139))) (node (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 990910679573217428) (lf 909417)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124557991190806554) (lf 51133398294605) (lf 141304291885280)) (node (lf 123705863938201) (lf 1613893) (lf 140202833862815) (lf 3211569)) (node (lf 8560118009301034123428) (lf 1695823) (lf 130857387475110) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 8781650092566125297862) (lf 61030076801067)) (node (node (lf 47830433718291) (lf 123157785346106) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782372) (lf 999917328870719638) (lf 140754200363192)) (node (lf 6241394717) (lf 68723570860061) (lf 139103053766869) (lf 3195149)) (node (lf 29140078370853) (lf 127007486173379) (lf 123710025212121) (lf 3277119))) (node (node (node (lf 647215) (lf 3539325) (lf 647215) (lf 647215)) (lf 11879686309) (lf 6107619411) (lf 1957999)) (node (node (lf 18143619751945) (lf 119860995244116) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973103820822) (lf 1794139) (lf 141304224522429)) (node (lf 2214846491) (lf 1135011022027194524) (lf 9298167940976408625308) (lf 3277077)) (node (lf 6912548903) (lf 12175328513094859710530) (lf 9445746397715736690848) (lf 3473749))) (node (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 51132995625029) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 128657491050586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 122610245001371) (lf 141304358756543)) (node (lf 14966579355) (lf 1597507) (lf 69825364418639) (lf 3309861)) (node (lf 89464347826477860678582308) (lf 5167996997) (lf 13208364209916567371846) (lf 3342685))) (node (node (node (lf 10182836931263069331474) (lf 139649252048936) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11879694504) (lf 1761367) (lf 811091)) (node (node (lf 120407060603027) (lf 138555109113976) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648923) (lf 68725718605853) (lf 3187075)) (node (lf 1335331) (lf 1459212463857246274) (lf 140202699612367) (lf 3424565)) (node (lf 8560118009301034107016) (lf 5302214727) (lf 7047274537) (lf 3457383)))) (node (node (node (node (lf 2751668233) (lf 3449251) (lf 2751668233) (lf 2751668233)) (lf 1417261) (lf 6510223437) (lf 15973834922)) (node (node (lf 5838725143) (lf 138550948364346) (lf 5838725143) (lf 5838725143)) (lf 11363464596172608667668) (lf 136904298930391) (lf 8389615723)) (node (lf 10805813403) (lf 11658900734477227884572) (lf 123709890928845) (lf 3326221)) (node (lf 11342749859) (lf 126457663250626) (lf 123710025179297) (lf 3227975))) (node (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 6107586579) (lf 8523735143)) (node (node (lf 10330428900450345598984) (lf 136353669906516) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515577) (lf 104576584825608357357961290) (lf 140754468700348)) (node (lf 2080595991) (lf 8523341883) (lf 69825498701915) (lf 3424537)) (node (lf 96218610196643) (lf 120410282221763) (lf 6913024035) (lf 3408215))) (node (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 1531270608053633044) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 126458870415456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136351858458792) (lf 999920078253801626) (lf 140754602934462)) (node (lf 8191210140627843104918) (lf 5033746499) (lf 123710025195735) (lf 3457321)) (node (lf 101716168335525) (lf 761933) (lf 131407277777095) (lf 3375457))) (node (node (node (lf 117108257235091) (lf 117659824472116) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 1540278906820018198) (lf 1728691)) (node (lf 120409073901723) (lf 105015911211163) (lf 68725987057741) (lf 3260675)) (node (lf 2886000675) (lf 14295867589) (lf 9371954918371161194702) (lf 3359031)) (node (lf 58827831861283) (lf 7449731143) (lf 991337) (lf 3457387)))) (node (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (lf 3288703013) (lf 14027440332) (lf 1024107)) (node (node (lf 118208171532435) (lf 1785946) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 123709622493337) (lf 8523833435)) (node (lf 10805813397) (lf 139100906021037) (lf 139103322218653) (lf 3260687)) (node (lf 11611218085) (lf 1477237857751449668) (lf 141302345474265) (lf 3424585))) (node (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 14295916691) (lf 8523735087)) (node (node (lf 101715631349911) (lf 123159664394326) (lf 101715631349911) (lf 101715631349911)) (lf 3825541145) (lf 104576584825607806998102042) (lf 69826438225983)) (node (lf 6375596055) (lf 8523341855) (lf 53332690001951) (lf 3195163)) (node (lf 95668787273890) (lf 129206509461699) (lf 15637979301) (lf 3539287))) (node (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 121510599237781) (lf 1144045712696983726)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 53332555817045) (lf 141304359002337)) (node (lf 1297054836638056472) (lf 14161584323) (lf 123710025162959) (lf 3244331)) (node (lf 128105521160357) (lf 14027432133) (lf 130857454854342) (lf 3514795))) (node (node (node (lf 117108525703317) (lf 128654940913716) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 119311441748167) (lf 206716307046456)) (node (lf 981886983818403986) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 3482023)) (node (lf 11476967587) (lf 6912794691) (lf 9371954918370892693662) (lf 3506487)) (node (lf 129204361732267) (lf 14966989007) (lf 16712016103) (lf 3457393))))) (node (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 14966972615) (lf 1925227)) (node (node (lf 954862087519248530) (lf 116560715481146) (lf 954862087519248530) (lf 954862087519248530)) (lf 837768498751226002) (lf 999917878962176150) (lf 141303956185273)) (node (lf 6241361947) (lf 33539064504349) (lf 139103322218715) (lf 3260681)) (node (lf 801734203301724323) (lf 56630687948871) (lf 12986944728738600452128) (lf 3522875))) (node (node (node (lf 13691617436) (lf 3441021) (lf 13691617436) (lf 13691617436)) (lf 11879686315) (lf 6107603027) (lf 1024077)) (node (node (lf 18143619768341) (lf 2064508) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 1117012018962530456) (lf 2072701)) (node (lf 14832607389) (lf 1135011022429913260) (lf 9298167940976811344028) (lf 3178773)) (node (lf 2751782947) (lf 58829979623499) (lf 8302034753247350751392) (lf 3375445))) (node (node (node (lf 82814444134824463330082835) (lf 117657945423896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449600047) (lf 14698569875) (lf 69826438324271)) (node (node (lf 119307280490633) (lf 139652339056726) (lf 119307280490633) (lf 119307280490633)) (lf 66524279119897) (lf 121510733373595) (lf 14093884496544365527102)) (node (lf 14966595743) (lf 139650796044462) (lf 52232909938719) (lf 3277089)) (node (lf 26940786663461) (lf 1053962173398221003) (lf 15570862244) (lf 3178845))) (node (node (node (lf 46731190542357) (lf 128654135607336) (lf 46731190542357) (lf 46731190542357)) (lf 1369121227842879528) (lf 972894631594852500) (lf 1657385142991847472)) (node (node (lf 102815008792731) (lf 136355146301546) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559987) (lf 68725718605909) (lf 141304291852512)) (node (lf 88521290514584) (lf 5704818755) (lf 122610245099727) (lf 3309873)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 1908841) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 1712209) (lf 109412288176132714901618730)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608782356) (lf 123709622509781) (lf 140754200232120)) (node (lf 4093878293) (lf 68723570810925) (lf 121510733455517) (lf 3244301)) (node (lf 1315075283132653602) (lf 127008023044291) (lf 141302345490653) (lf 3350935))) (node (node (node (lf 148439304618014) (lf 3359103) (lf 148439304618014) (lf 148439304618014)) (lf 12685025453) (lf 5839151171) (lf 7449960551)) (node (node (lf 31338296188937) (lf 123159530176596) (lf 31338296188937) (lf 31338296188937)) (lf 1396146674166186006) (lf 52233044189267) (lf 17181941980)) (node (lf 2214846487) (lf 1564735) (lf 1826911) (lf 3211543)) (node (lf 6912532515) (lf 113813212455107) (lf 9445746396616225063072) (lf 3490133))) (node (node (node (lf 10403111059) (lf 128653061865496) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 51132995624981) (lf 131407411994831)) (node (node (lf 7969714099905612644488) (lf 136354072559706) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 120410684874907) (lf 140203773386943)) (node (lf 12819095703) (lf 4765294659) (lf 69825364418591) (lf 3227943)) (node (lf 89464347826474012186542088) (lf 630859) (lf 13208364209916567371814) (lf 3277151))) (node (node (node (lf 10182981046451145187346) (lf 102266661453876) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1466419) (lf 52232641372183) (lf 811059)) (node (node (lf 120409073885339) (lf 139654620758136) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 53332555767885) (lf 3195139)) (node (lf 2617548835) (lf 117111747289283) (lf 140202699612319) (lf 3473717)) (node (lf 1400875) (lf 6375989323) (lf 8121032807) (lf 3506535)))) (node (node (node (node (lf 145138219417609) (lf 3473785) (lf 145138219417609) (lf 145138219417609)) (lf 3020251173) (lf 663629) (lf 130857655943338)) (node (node (lf 10256777031044749778962) (lf 139650460008506) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 101716973740197) (lf 123709622509721) (lf 8389615707)) (node (lf 10537361557) (lf 103916399665325) (lf 139103322218709) (lf 3162383)) (node (lf 11611185315) (lf 126458200121538) (lf 141302345490641) (lf 3342663))) (node (node (node (lf 13825851550) (lf 3473791) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 14430150867) (lf 7449927759)) (node (node (lf 10330428900450345582600) (lf 138552693194836) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825639465) (lf 104576584825608357357961242) (lf 16980345020)) (node (lf 4228112411) (lf 69823216705583) (lf 53332690034719) (lf 3490073)) (node (lf 127004935774371) (lf 129206375243971) (lf 7181459523) (lf 3424599))) (node (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 1531274456545656852) (lf 140203773452495)) (node (node (lf 7969822190145161560200) (lf 128657893703776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136351858458776) (lf 990912328639266970) (lf 1153061708313116862)) (node (lf 1318945) (lf 6644359235) (lf 123710025195727) (lf 3522857)) (node (lf 128104447402149) (lf 14027432139) (lf 131407277777063) (lf 3408225))) (node (node (node (lf 117108525670547) (lf 119858847760436) (lf 117108525670547) (lf 117108525670547)) (lf 483379) (lf 1540282755446259734) (lf 1720498)) (node (lf 120409073868947) (lf 102816351084699) (lf 68725987057693) (lf 3350935)) (node (lf 6644097059) (lf 116561924366530) (lf 8265145767599913156766) (lf 3408183)) (node (lf 10994520702001000833058) (lf 7449862223) (lf 8121032745) (lf 3309933)))) (node (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (lf 4094042157) (lf 15034097870) (lf 876621)) (node (node (lf 86871620378770) (lf 1835104) (lf 86871620378770) (lf 86871620378770)) (lf 846777897163571364) (lf 136903762026649) (lf 8523833403)) (node (lf 12684894365) (lf 139100906021021) (lf 139103053717709) (lf 3293455)) (node (lf 12148088997) (lf 1477237857080344584) (lf 123709890961569) (lf 3457353))) (node (node (node (lf 5570207763) (lf 98966247473176) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 14698602707) (lf 69826438324327)) (node (node (lf 119307280507017) (lf 126458199326806) (lf 119307280507017) (lf 119307280507017)) (lf 8120639529) (lf 122610379350227) (lf 1720444884832075870)) (node (lf 6375858207) (lf 11732696719070832476190) (lf 69825498701903) (lf 3244315)) (node (lf 126455112851618) (lf 129207314800843) (lf 1900740) (lf 3359067))) (node (node (node (lf 46730922074131) (lf 117659019165736) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 119311307415701) (lf 1076488969238724782)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124558541550665770) (lf 53332555817037) (lf 141304358969569)) (node (lf 1297089471455674396) (lf 13624729795) (lf 140202833862871) (lf 3309867)) (node (lf 128105521225897) (lf 14832771277) (lf 130857454854310) (lf 3195235))) (node (node (node (lf 117110136316053) (lf 136351522422836) (lf 117110136316053) (lf 117110136316053)) (lf 12148170915) (lf 122610110881991) (lf 25233924152)) (node (lf 1286173) (lf 846779546229620890) (lf 105181121531399715726917660) (lf 3514795)) (node (lf 12013838499) (lf 5839118407) (lf 1843297) (lf 3522871)) (node (lf 102815948431523) (lf 16040730831) (lf 15638257833) (lf 3482023))))) (node (node (node (node (node (lf 141841429446674) (lf 3506547) (lf 141841429446674) (lf 141841429446674)) (lf 129205167055019) (lf 16040714439) (lf 7449960491)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 972895731106496662) (lf 141303956054201)) (node (lf 2214830101) (lf 68723570860085) (lf 123709890977949) (lf 3293449)) (node (lf 1351717) (lf 12027736550504854511682) (lf 1585320401457250336) (lf 3195197))) (node (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (lf 11611234469) (lf 5704933443) (lf 1024045)) (node (node (lf 13745439023113) (lf 2080894) (lf 13745439023113) (lf 13745439023113)) (lf 4228177943) (lf 1117015867454570648) (lf 8389369917)) (node (lf 8117414157133615939732) (lf 1135011022429913244) (lf 9298167940976811278492) (lf 3195157)) (node (lf 56627600613411) (lf 58829979639883) (lf 9445746397716005191840) (lf 3391829))) (node (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (lf 91277957943850287122169894) (lf 8043744303020015894674) (lf 69826438291535)) (node (node (lf 119309428007061) (lf 123159932829786) (lf 119309428007061) (lf 119309428007061)) (lf 66524279021593) (lf 122610245066955) (lf 141304358887647)) (node (lf 10671579287) (lf 139650796044446) (lf 69825364451407) (lf 3178789)) (node (lf 22542605918217) (lf 1679437) (lf 1892455) (lf 3195229))) (node (node (node (lf 46732801155093) (lf 136350717116456) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 990909030104334484) (lf 1007715)) (node (node (lf 120407194837147) (lf 138554169589866) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559963) (lf 51133398294557) (lf 141304157634784)) (node (lf 123156108132508) (lf 46734412128323) (lf 140202699612375) (lf 3375413)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 8121032807) (lf 3408231)))) (node (node (node (node (lf 13020446866) (lf 3408249) (lf 13020446866) (lf 13020446866)) (lf 1053944579064430763) (lf 6510223439) (lf 131407411765419)) (node (node (lf 5838675991) (lf 128655343566906) (lf 5838675991) (lf 5838675991)) (lf 11363446580124630417428) (lf 136903762043093) (lf 136904768684216)) (node (lf 6241361941) (lf 68723570810909) (lf 139103053766861) (lf 3260685)) (node (lf 95119098552483) (lf 127008023109831) (lf 123710025212065) (lf 3547567))) (node (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 5839151123) (lf 8523735147)) (node (node (lf 10330428900450345598996) (lf 126458065109076) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1396149973103722518) (lf 52233044189211) (lf 17181941948)) (node (lf 4228128799) (lf 4228341807) (lf 53332690034775) (lf 3227927)) (node (lf 6912598055) (lf 120410416455883) (lf 7181492323) (lf 3539285))) (node (node (node (lf 12013723795) (lf 136349643374616) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 1531274456545771588) (lf 131407411994799)) (node (node (lf 7969822190145161576596) (lf 138553095848026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 999920078253867210) (lf 140754603065566)) (node (lf 14966579351) (lf 5570601027) (lf 105784551419033653416149022) (lf 3408169)) (node (lf 89464347826477860678582280) (lf 663629) (lf 13208337187768711561254) (lf 3318163))) (node (node (node (lf 86321931657363) (lf 1474612) (lf 86321931657363) (lf 86321931657363)) (lf 434227) (lf 1540282755446358086) (lf 679987)) (node (node (lf 102815008776339) (lf 139654889193596) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276715) (lf 68725987057749) (lf 3219847)) (node (lf 2885984291) (lf 13758931139) (lf 140202699579599) (lf 3506485)) (node (lf 32438747504683) (lf 7449731147) (lf 66527500754985) (lf 3539303)))) (node (node (node (node (lf 1245321) (lf 3506553) (lf 1245321) (lf 1245321)) (lf 4094009387) (lf 6510223437) (lf 15772237994)) (node (node (lf 118207768879251) (lf 1736788) (lf 118207768879251) (lf 118207768879251)) (lf 103915996995749) (lf 136903762043033) (lf 8389615675)) (node (lf 12684861595) (lf 103916399665309) (lf 123709890928797) (lf 3211535)) (node (lf 12148056227) (lf 126458200178887) (lf 141302345490593) (lf 3375433))) (node (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 14698586323) (lf 7449927727)) (node (node (lf 88520954929301) (lf 139652204838996) (lf 88520954929301) (lf 88520954929301)) (lf 3825639449) (lf 104576584825608357357895706) (lf 140754468700348)) (node (lf 6375596059) (lf 69823216705567) (lf 53332690001999) (lf 3522841)) (node (lf 127005338443943) (lf 129207314784459) (lf 7181459491) (lf 3473751))) (node (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 121510330785941) (lf 140203773452463)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 136351858360472) (lf 999919527894007962) (lf 140203706269886)) (node (lf 53328528793625) (lf 13356277955) (lf 140202833862875) (lf 3162411)) (node (lf 128105521160359) (lf 13758980293) (lf 128108608413863) (lf 3440993))) (node (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 417827) (lf 12617996332616565440534) (lf 2039929)) (node (lf 837756402579759250) (lf 855787295844221098) (lf 68725718556749) (lf 3416479)) (node (lf 6644129827) (lf 1630279) (lf 9371954918371161194654) (lf 3424567)) (node (lf 10994736874783114616866) (lf 14027448523) (lf 860201) (lf 3285391)))) (node (node (node (node (lf 1417373) (lf 3375485) (lf 1417373) (lf 1417373)) (lf 401453) (lf 15034097868) (lf 876589)) (node (node (lf 117657945956498) (lf 1884262) (lf 117657945956498) (lf 117657945956498)) (lf 846777897163571348) (lf 136904298930329) (lf 8255266907)) (node (lf 14832378013) (lf 139100905971885) (lf 139103053717661) (lf 3326223)) (node (lf 12148121765) (lf 1477237857751449608) (lf 123709890896033) (lf 3162443))) (node (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 14430134467) (lf 61030076833871)) (node (node (lf 119309428007063) (lf 128657222615126) (lf 119309428007063) (lf 119309428007063)) (lf 8120639513) (lf 122610379350219) (lf 1720444884832075838)) (node (lf 10805829787) (lf 140200551866543) (lf 69825498701855) (lf 3277083)) (node (lf 126455515512999) (lf 129207314768067) (lf 1900708) (lf 3391835))) (node (node (node (lf 46731190509587) (lf 119858042454056) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 121510330671253) (lf 1144045712696787118)) (node (node (lf 50031738707987) (lf 136354877866086) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 141304224751841)) (node (lf 123705863954589) (lf 14161633475) (lf 123710025162911) (lf 3440943)) (node (lf 128105521160329) (lf 14832738501) (lf 127558852591782) (lf 3260771))) (node (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 122609976631495) (lf 206716307046456)) (node (lf 2214830107) (lf 855786745484361882) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 11476983971) (lf 6912860231) (lf 53332690051105) (lf 3359035)) (node (lf 129204227498147) (lf 13893198023) (lf 136904835915945) (lf 3359091))))) (node (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 16040845519) (lf 7181459499)) (node (node (lf 1677910035) (lf 119859250413626) (lf 1677910035) (lf 1677910035)) (lf 33538661720085) (lf 999917878962077846) (lf 140754200363224)) (node (lf 4093911069) (lf 68723570860077) (lf 121510733455565) (lf 3178765)) (node (lf 29139809902627) (lf 118211393151171) (lf 1585320401323032608) (lf 3277117))) (node (node (node (lf 647199) (lf 3506557) (lf 647199) (lf 647199)) (lf 12684992683) (lf 5704933395) (lf 1639378441197944876)) (node (node (lf 31337759301653) (lf 117661971955796) (lf 31337759301653) (lf 31337759301653)) (lf 1396149973103820838) (lf 1117015867454554264) (lf 1711436586065559612)) (node (lf 1302559) (lf 1135011022429847708) (lf 9298154428528259072156) (lf 3227925)) (node (lf 3154452519) (lf 12175256455500821782594) (lf 9445746397716005126304) (lf 3424597))) (node (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 1744981) (lf 69826438291503)) (node (node (lf 119309428072601) (lf 126458467762266) (lf 119309428072601) (lf 119309428072601)) (lf 101716973658265) (lf 122610245066907) (lf 141304358887615)) (node (lf 12819095707) (lf 139650795946142) (lf 69825364451359) (lf 3227941)) (node (lf 26940786647049) (lf 5436448843) (lf 56631493189671) (lf 3277149))) (node (node (node (lf 46732801187861) (lf 138549740404776) (lf 46732801187861) (lf 46732801187861)) (lf 11879694508) (lf 990910679573102740) (lf 1007699)) (node (node (lf 102814874558611) (lf 139653681234026) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648939) (lf 68725718605901) (lf 3162371)) (node (lf 123156108132504) (lf 5704884293) (lf 122610245099679) (lf 3391797)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 860263) (lf 3424615)))) (node (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 6510223439) (lf 15973834954)) (node (node (lf 5838659603) (lf 136351925076026) (lf 5838659603) (lf 5838659603)) (lf 11363464594523139899412) (lf 119311441764505) (lf 8523849851)) (node (lf 6241624093) (lf 11658617006051033448476) (lf 139103053766813) (lf 3293453)) (node (lf 99517145063587) (lf 117661570228418) (lf 141302345490649) (lf 3227973))) (node (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (lf 846773498580123812) (lf 6107586627) (lf 7449960495)) (node (node (lf 10330428896601853558792) (lf 128657088397396) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1396149972701069334) (lf 51133398278171) (lf 140754468700348)) (node (lf 6375612447) (lf 4228341791) (lf 53332690034767) (lf 3277079)) (node (lf 10847144907794660253730) (lf 129206509478091) (lf 6913024067) (lf 3359063))) (node (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 1531274456545771540) (lf 140203773485263)) (node (node (lf 7969822186296669536392) (lf 139652607492186) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716906541208) (lf 999920078253867162) (lf 140754603065534)) (node (lf 14966841503) (lf 6644342851) (lf 105785658228184424664121374) (lf 3424553)) (node (lf 89464347826477860678565896) (lf 630853) (lf 13208364209916567142438) (lf 3342687))) (node (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 1540282755446358038) (lf 1666398938913718322)) (node (lf 120407194820755) (lf 105015911276699) (lf 53332555767837) (lf 3227907)) (node (lf 6644080675) (lf 14295802051) (lf 140202699579551) (lf 3522869)) (node (lf 32438613270563) (lf 6375989319) (lf 7047274537) (lf 3391851)))) (node (node (node (node (lf 1376393) (lf 3539321) (lf 1376393) (lf 1376393)) (lf 368683) (lf 794705) (lf 130857655943338)) (node (node (lf 118208171548823) (lf 1753174) (lf 118208171548823) (lf 118208171548823)) (lf 99517816152213) (lf 136904298930389) (lf 8523833451)) (node (lf 14832345243) (lf 139100906021045) (lf 139103322218701) (lf 3244303)) (node (lf 99517413531813) (lf 5436399685) (lf 123709890961617) (lf 3408201))) (node (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 14295916739) (lf 8523735119)) (node (node (lf 101715094462613) (lf 119861129461846) (lf 101715094462613) (lf 101715094462613)) (lf 8120639541) (lf 104576584816600607743361050) (lf 2089087)) (node (lf 4228112407) (lf 8523341871) (lf 69825498701911) (lf 3162395)) (node (lf 127005338427555) (lf 120410416439491) (lf 13060772241828601151522) (lf 3490135))) (node (node (node (lf 1220629) (lf 1376296) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 121510599237829) (lf 1144045712696983758)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 1810525) (lf 141304359002361)) (node (lf 53328528777241) (lf 13624713411) (lf 123710025195679) (lf 3195179)) (node (lf 128104447402121) (lf 14832738507) (lf 131407143297191) (lf 3490145))) (node (node (node (lf 99516339658901) (lf 126455917625396) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 122610110882003) (lf 25233924200)) (node (lf 981871590655615122) (lf 855787295844221082) (lf 68725718556701) (lf 3449251)) (node (lf 11208532131) (lf 5839052867) (lf 9371954918371161129118) (lf 3473719)) (node (lf 102816082665643) (lf 14027448519) (lf 8121032745) (lf 3441009)))) (node (node (node (node (lf 1679517) (lf 3391869) (lf 1679517) (lf 1679517)) (lf 368677) (lf 1728595) (lf 8389484621)) (node (node (lf 117658348609682) (lf 1917034) (lf 117658348609682) (lf 117658348609682)) (lf 828761849185206420) (lf 1117015867454570708) (lf 8255266875)) (node (lf 12684861589) (lf 139100905971869) (lf 9298167940976811344076) (lf 3490067)) (node (lf 810742502202319010) (lf 1477237857751433224) (lf 141302345474209) (lf 3195211))) (node (node (node (lf 5570224147) (lf 1245208) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 14430134419) (lf 61030076833839)) (node (node (lf 101715631349909) (lf 136353804124246) (lf 101715631349909) (lf 101715631349909)) (lf 31339638497305) (lf 122610379350171) (lf 1720444884831944766)) (node (lf 10805829783) (lf 140200551866527) (lf 52232909938767) (lf 3178785)) (node (lf 126455515504802) (lf 981897982156300482) (lf 15570862244) (lf 3440987))) (node (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 3288719401) (lf 990910679573217476) (lf 1144045712428351662)) (node (node (lf 10404224882845128286226) (lf 138553901154406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178115550791936065562) (lf 53332555816989) (lf 141304291885304)) (node (lf 123705863954585) (lf 945866985711370435) (lf 140202833862863) (lf 3522863)) (node (lf 6789194545579406164104) (lf 990906280989769924) (lf 1071984270166769830) (lf 3309923))) (node (node (node (lf 810733705035423890) (lf 139650057355316) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824099) (lf 122609976533143) (lf 206716307046456)) (node (lf 1946378261) (lf 1548349) (lf 123709890978005) (lf 3383707)) (node (lf 12013854883) (lf 6912925767) (lf 1585320401457348688) (lf 3391803)) (node (lf 129205167038635) (lf 14966972619) (lf 16712016041) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa56fc37f08e12b761bf8a6c939f273c33b4adb885214b45444ad980561c643fa874302b12b5e55182a88faf1f643eb4ad5801203cc5404ad3810a0aa2568c671077a13541798922944b16ec2e8835e8f67105c51287b2959f0b9c30a4acd8d2a0c143534acb886a19ca564ca270fa12b1e0d482aa958b20a43b782889587197c3074ac180f6034a55fca330d4d2af652386ba9577207c3e94ab98c5616b42e44ab78dae12344c94ab580ea0a82559c2d100f60b52558c495146d2a3634b8a8c955f17e432f4aad93061e8a407c5f1154e203c33b4aab80ca0a32554c1a90b952a9e20b857e8deb06a433785cb0dea1ffa552c2a7154720c43bac8110ee92a8641887e790221f9a54fc0650f4b1e9422749f98f6e1f643bc480f93f2203a54ec2ff0d4d2a6e513880a953317dc33e4a97889a0d842e047af88422a2237fc7a3011a1bfc3d7846e951f2a3c1454a9588421132549c417152314b42bf4a8f944e1d92546c62d0d752a2e22180f4951302342374a8785fe1aca542c2c90d112a0e210844e921319bc484867c95030f0426a4a7f8782134a53ec63b0b9129ee29b86ba94f30dfc2e64a778c76172a53ac4d70d6529ce21284271241247648e82a894e31b5c3554a6f8a121aaa375c81b0dd524ae495802a94db02342384a6b942e0e62534c26d0551299e30583cb074d1f8e3f186ff101619da532c0610515277603289dc8e0f1c1c00d4a638a56169a530c9cf0cf5297e2108a5d80ca113a487c90f0e111ba6161867a8dcf1ba43734a5b86fe11b24ecc06505151e7621d89d8864b20643ce4323864a00741914a59886a133a415c68f0d4e207437f882b122d295e026809a94ab0f642dd4527887610cc2934a5392f20efa528c3dd06e5293e15f8a4d802202ca525c5311195250621d84d5099a1224025850f01e91d9e28789408e9b1d343b349c5891e2712524c1910b79291e4188a4593da19da3cdc7fb0f35290e0d085e08b2b16540684a4186ea178251fc36f0b7528f60ca85bc94770cc450247ab9356203237dc7ab0cf21bec40a4a39845a008a51bc2cb0d1528d616586889467268c40e4a31892a1a32517c2ff0d591d36410874c945b14dc5028a2b931a11b2514c8110f65289e41687ae944b27e42bf47898e321fd43c4478590361e12511c31d0d5928862d685e5126d1ac628186b0943f09e43394a1d8a121aca4fac3e513e91f3e28986b48e3b1f3c379c02b0de61c7250dc30505b9286620b8584942f1f8c4168794942b10a429684b293e310ec4f84a1385621a2a508c66d08a11bde3b482dd0dee1e02507c3550721283632286ba94170c5c359475381e60bf237ec6fd0ea51d3e408874e9413008c1b885c09217242c3b44a0792161e9a502c5370d7d280e2b68a018ca61b324ffc6bb13fb268c3e849fb84aa00ca4fcc6f70fa927de29d858513eb0f9c35d49f390421d9a4f8c551090527be40a87338fb21cca4d3c9030c62269a4f6c6f7101d1cde40c873693d709e417b49e98056038438a873990361ce24f3c3bd09a5279623683f10d75278e18b82f693c30a642e049df86e2008a4eec42108a11d463b581cb0df31be43a849db8db21aaa4ecc563077613524ebc6370d7527562ff868893a719f44e8c6a7139f203440fc821103d2736246868c9397123434549c9891a1a1a4e3c5f90d19271621984848deb1bd43f249c38a56120a4e0c55b0905261e4c381ca937f159c24449bd862e1ab24ddc19b0b7926e631485da936b10d427f84ce8edf1bf43b747a5936a1e924dbc767136b1bd4406867a93671bec3d549b1851a26be3d587d90ed926b63cb89ab90421e924d4c2c90d19269e35e89a59016268e416882a9343105c1cf499f8cc6203c40887f6933b1594244499b86fa17224ccc79b0ff6204a4cbc82b0dfe202c33d474b90121d2a4cac2db0efb1bfc3be4987930e1d424c9c5f90d0d264631b86bc931f144c355498d8f662044418479190121e424c5c5ad0cdd2626214853f070611b24c3c6f9102619f24afc95f0ecd261613783050511260e41687e293030f74011497f824614941eb861492fb1b6c24e868a92f7188c312801a92f30f5c3554977886612342414975880a25aa4b9c65512e31014019496f840e185a4b6c1b30bfa17724b5c259006525a610082fc92cf19c417484ce92cb07dc17c4963867e258619e803292bf2084406495d8122023c489495b8eee25663fd87e892af01343394955867e15bc36a495381e6133a4a8c08d0551253e0d482a6929b15ac4a5c5690065252602f844e928f17042dd85ff033d25162218943888200324a0c50d004524fe18d893d8632008a49dc27f12730a04006493786fe172249ac4010c2924ce36b86d092630ed4011492f8ca224b6327803292571c54494c01b0ddb1bb438449278c56172a492c6e900be1b9e373800492470ef430a4921800a006c37388190e0d247e153891d90161dc6416877092370c643594919877615a4266491786621af248ac3b706bd244e0d581ad1223001401586eb10361c52487c6ed121b1c54015490b8dee208a484c7fd105a202a483c3570c1d24160d985dc9207179433c4901851223fe0c285c091fb0dbc2e048fb86de118a47cc07b08c523de44e88f58bca19da479c8f111e60aec0cd885691e70ac414d88f1856e21b2477c1130045) (ReplayFast.packedGroup 6 0x5642c34c11891e117a4d2c9a50cf1303e4f68a98981b136c605c4110afd302633b88a0980f0c040c4828894a7294c602cb3d0d55294e356822d044e1704308861506de10045294c0387520c943834c0197b61aea5ffc6ab0d5a25e45fc49ff8c6227fc5534bfd88a20a341b081850b7d2fee35586ad0b760f745fcc1230a412fde0dc8bf582ee16f25f9c42115c92fc64c686ba97df019426c844e97db2c3419882b303522fa25f5c1850b791f4651387d1178e2a9a5f4caa317692f9e2d68b0697cb038403587270e752f8e19882a897c316b431d87bd17bf20bc35d4bdd880a0e3a5edc63111392f662fc85d897af10dc1b7835e97ab097c3314bd3866a0ccc4954bd1858219ea5e7c0a30b012f3641882730fb12f2e06e8920872f0e5c2264bbf84de1ef206fcbbf01bd2f26095803d01fa037a396c72d0e2d2f1e26b86aa978b05645e1c6f10e852f0639f81588f7f108c26c857f0b0227d4386874302b203f408284b3089e1e9c3df4bbf8e7224324fbc58113ee13ac4954bbd93da2eee33d8bb985760adc4294bb7976e2ee4462854111712ee62988537116d2ede46c88c30a5a233a5dac273054d2ece46a84dd11952ec62b68baf8ade00ca0aac8d5109a16042bf815702aa2eb620a840f12552eae046847297530af415d8838974f052407b4ba584a6095c0c14ba3836e17825d0c2070c212e7e1ff860e973b1a54348888c87f30fe420d4a778b5a29da5cacb0d11012cde0a480f4961b0cc435f482d882e00441ce48218ae2101c2bb802d029a197c2e884849037101c32f8575805a15e22b8c575005e15c240cc6950d1e224a408c4370ce5202613d8672900f02344224805801606041df861690072004292845e9003118c090845e8ffb09f421c86728feb1a4c34a88868f9b05e43e647e1897a183a3efc43506de1f6e1de835e8f9b08940cf478b887a2c32123c2471729006e3c5801a80571f3401547058f9a1c1238fc7f50e3d1c363fa870c8de31fd437840058fea0012381c7f50e051bbe40486ee8e8f20243a3472d90121cb2393c8090e4d16de40d85b68f8b206c3e2479f90361e7a3abc81b0ead1c9640d87248eab20643aa47d990221f6a3dec821166d1eee41087bc8eff20843bf475f905a1d7a3c6c82d0f7509163c6824480871e3402147838f1a1e0a39ac78d0e691c463ec87108f831f643e047b78fb21eda337c8070cdd1f76402866e8fb72004337475f8ffa19ba3aec8030cdd16de3ed85b68e431f842db471f8fba16da38dc7df0b6d09163af82448e331d7412240438e42010a388c71f008500ae38d802a8e1b1c64015401b8e22006a385c70b00351bc6386801a800b1bc400246ef8dde001219dc63106752e6e33d88d49503110c5404ad588862b5251dc69b147528863158a2093c709e44f14b998d36245a5cbc68f0d792cb61ea8b2c972b088c1334b93824614a45c8c02106512e3e1dd84cc971b0eec30a498b871a17823ffc8210ffe262a5c5c3bb0c1d2e261dd864b0c1d2e1e1dd8408970b0ad44a847fb86aa17723f8c7fb0fe12e0e4f6867a8fdf202c4d18a8c8ed320443b44715833216f2384c8210fdd187e015871510361c24310861f00352e063078b7f87aa16ea5bec429114d25ee0ff82f4921f18dc31c890e8e271c4c015490f8d1e25ec5ba890e96f715543684b4986fe2d225bcc55b0da12dde1ea85c086d30e741cf834b06d12dd62798b73861a1a9a5b8c24304820a9a4bdc3390a7a1afa487c90f12f50186030830d05152dbe086828a96db0d842dd470f80361f343874b6b885211b25b4c4dd11511e6641888110f3216ec1b0839896cf09b404682b5055627e42394b658bfe1a325b1c8af0c3222ca375c6eb00091d8631888ac8ddb098c00d86ed0ec11e3e404878e96c308d411982a696bf011c089808296bb05fc0be82f496b726345444789844a0bd2319c1ab0b62172a19dc6330c6a00ac3c4833a96b318ec35d4b5783fe0be255ec53115792d5610382f496a709e417a4b518aca1b525a4cb490b912d3e30c88ae969b0ee41af4b4b885222a25a4c66908e12d1e30888ae968b093c3084b4384e60cc416e43458296053c4bb4343868a00b41a14b418bd60dfc33b8a9b08e52c6641187d509e62c643534b3f8672152c35f4b3d8a3a146c01145198a2e14640114b3b803e00841904b39853e0a6c08f8080966f1ffc3374b35886612342304b3382961222598c009165f002c580435d899e13441ae83c08e2720643894b2d86ae0f02595c6e50d992ca61378288964f2c0c2364b258dae1b32591c68f14f52c8634085ba8fd31fa43fd87b514d92c7e10386148f4f20443d34b1d877a183a235c46b07391cc64088730963720443cc4b19820e160258bc5ad0c762aa258ac77505511dee3c6877a950300240258a809627066c2e04b118d2e1af2587c05101e92c36004838b01361222585c6490d992c2621d8672957b1a6455e4b0786fe2c1623685c9160725643da49a5934a1aea580c2830ce52b4e569848295ff2a8435d4afd8bf2176a57dc9a50cf12be63398af782f6170257ac83315e7198c3fcc7fb0ff12bc61bf841707312bbe2f88aed8cee2bae3d5844c95930dfc5538ac908d92ba613e867295cf10cc2404ae58c620dfc571ca2b0d751116003800b08892b862fd85ba854b0a942e747178e2e)) (q (ReplayFast.packedGroup 6 0x24a448685450be618dc4d24b8398ba16043898105178127a6030805913d1292e219846293d314c462e857f121a24a437583c7085e12c24dbc4dd0a622b3451986be826313b45668823103a27b44d1867b14961afa01ec131007a03824caca6115991f2609b812d01611f1e13783050e9a208c40e87690efa268c14582dd0d7a1afc4c880ff007218e409a89e88e9b09bc1828acd07a2265427c8103021a0b7414587690f0113e627c86f10f8d073e0c48c07043a1d340e7462194c20c141378acd17061e04310810d0e3f26dc145462187a209bc18284f90f861f243e387370036301c10b86210eca1dbc16f881701c219e40008003008217b438f875e9967000401c818b051d32c63a3818a995f0a2c3b5879b07313196137880d101627cc3bf89a316520b6c35e821f18c932b6147803900d5329e653841184de0c14208473b895209bc1828cad104620743b4877d13460a2c16e86bf007214f4070873b0e4e32a40354cad8952329e1378305159a13c44ca8ca70d7e20c441787690efe2ca416e82db0e0e061c6498755004a18640fa4c31856609bc1828c3108232dd4411881d0ed21df42084c31895209bc1828c310d7e32ae418882f0ed21dd440f877f05522b3416e813109e2324a618c4a904de14dc6538ca9114e207c618884080c32dd44858060995314ec29e826f060a329c411881d0ed21df44d1828b05ba0b6c35e80591889329e29d853d04de0c1456684f1132a24a448686390d7a20c441787690efe324c16e499584de2652652c057051d328e01b842d08dd32863a0890d02b210362068584993f123424d8842993b13c45e285849937181c0fa4c8f86660cd46474c999652301c64bc1871241323e33d880d13e6301c494890d0a76323a64ac36f08bd324e1378c0705161bc401c873d01c1323e41887d50e82323c4864c91936e30ca647c9f502b21612304c26f104620743b487d90efa0b7416d81750c1207d400c818901c2017c1474c8784de0c146458991106220bc3b4881f0efe1c946038acd05ba13d46438c8d8e6e1c1a645c26f060a1c34389873d19162b3427a84f70e0e26566038217132a1d92645c26f104620743b4877d190e0b72302c85f04de0c1446a82c117362034405877f13460b6c35e860503d618a430888d29913019c1474c7d830e31f2642c53b0a7a13b4566882313da32145dd8864990b12a46424c8784de1c94145805f01c132162768acd10461da43d3826f060a243439c894901c2019c147844f030e31c24a4c4271291320e4ac875c93cb15244f243f187e211b2640c7130c4a1c1a63fc2c104de0c14406880b103e27cc3bf8acd18662ca4392828b07a2061c02f844b0e0e1c2c377875f0e6e1d542d980e103ea0b7a63ec36518bb14ec62e43658e260d944864c7b8c6221da63cc713121a30d463c8c710f4931e6031805b06cb1c1c1b286ea98ef14dc6294c7582720aa2639cc3514ba31c621284270dd515f609a81570afa03842138c2a98cf20c43d3845106c216fa5f4c1a917d21af262fc17d041130c621d849513871dcc41782a90d7e02144e142378cf620344f98c070e4a20543eb880b13461a6c0c3828718ce0cd419986b9046d27de21088c284830b04450423798be05644fb41c984de19ec40689f3051a01946038725102a1f5c40589a310261be435e86bf0a7a14ec0e48713121a1cfc3838c3502b230c20e4c237048217dc0e44c6f83de0b7a635c0d5099d319611e892a8e371ef4228834f0e35190e33d880d13563192143c67b1016268c35f853b0a7a1af440689f30e4a1dfc4d5818704de31ac3bf89ab0312061c13784eb186a29cc387890d0f7a190c323823d0e360d3c16d828708a131ae6318c6b084a1134636c34f0f7931ae00286ef0e7a1c5c0708c69847a0b82633c67b101a27cc392880b134626ac35d86bd0a7a14ec1998c658e261c5c4868707186a0d943778c63884e017c3d24365884a0d942264c6184de31843b287710efa0aa4396803d05b9318613787250516017c3968c610ee51cb61548b710e5a024a630c77f05ba311416d4c5f8e7e1d043898c3518bb27d42bf4c5b93462e5262cc631183d315e316889e98ab07f43084c53884211ba60dc08d10711c96137830300ce0a2a0e2c5f710ce23a429d853d058219ec40689f31866202c3b888130f361dfc1378c1b0d7207141818411851603fc16e41c58c5227cc43388e90582071414682a9054e2dc401b81a10352243446f8725125217840358375014a10420e2c62910ce23a416082a716e206840d481c5121a237c49485e106ea1046208839c98a300440e64c1b90ce23a41608c1b0cf5313e3e68610989b00441cf4c4b82b2160a624c6391219311e31888de89fb006c3e484fc988b08f44f44be580722f92621c3ff165930de61b82dc988320d461fc7d7154d30f62d889109877151c2a28c170b6a1bac48683330c861af261cc5f90b7530de3c18836986b13bc275892898670b04603c26f180d30c620a8586985f136c4944a73830e06245394c2d89b2108c13782bf00ca29743d187ad0f1a1dbc25982d9051530ae15f89b180ca26c452e4c2982f21702613c5311131309621284270dcd308e26c8aa698431a1c5f68c1f8bf2227260ec4310ddd0d2e1a583849837202c4d18b98983318ec5cc4c178b66305621787bc9827) (ReplayFast.packedGroup 6 0x112453a8a5c889329cc2248c0a8e5b04ac154471b88a611442758a728def1c3c3f98626846f16042bf812b046d0da62fa8447106a1f5c4188b1b0022105c606870b0f1e0da2320c417154e04242c24019803215f445044fd87a213f22bec83113da137e2f886768033006444d43c98f7612e200cc69b00322c321b2c1a114810d2e008839a85c305242694263975a312a0e2c36118990626089804700fd006600c88a0810f044c23240198032111c34d8087038a219a043c189058619ec40688130ff21dfc298852b00321a6c13782e110ba142452c80d5010e14ec29e83330d7200ac3b184170be2198c10e826285c30624161867b101a27cc53288130f3614dc29d853d0d36324419886bd0be618c431c8bad05b31c5c3c88011073a0d2c1cf4287886a142410ac46100ae2a1c1454189831200620e4c26f050d062629b853b0a7a14c434d826f0392062442e41c98a6e14ac13784350392219c42788c105822f44247880b0ee20cc456941c98a56142452c80d50d362ee433d880d0efe2a1c5a14087950e0b7200cc69b0032235c46a8b0d1156217c34d826f010e23142a28547197632445e881c9101a1384256877f125232e44868c690d790726211885f05821a6c1378bd118c620344d589f30f761ef42268c3b06c2234c2e081850f9a2ca430a8611074218a425b82d90d79021e42f82c111561a6c2548cbb17a2021c40684d713e61dfc19886bd13220556543826f05160b7416d805f026a3112043c4a910be0b04455869b04de32ec6488bd118c620343bf83310d7a2644314862d0c72234c04381351981021e3bf89ab06ca243438687390f9603842a682e1084205d43de40198d3609bc04381550d7e1aec19a833300322174432885908461364546863719721e7c0e482c3153d006634d86bf06660cd435d8215057e006445888a90dd23244406881513e61f5c31b8a65197224a45d684db0afd006634d86bf185a006446584ef09d615f210ac69b0d7e1aec1e488b111520b042f986370cf232e4406881513e61f5c619821509be30ba10ac69b0d7e0ccc19a86bb0c6e1c343a1826f042a2e0c181828a87931a6c35f83c909b213bc27588cb05822f444f68c8e87931a6c35f8333066a1aec1378cb711962a3431b8cb903df1e7c0e4c4230f7e1f543e987a70fb21eec22684b1069e0f241d441558a6214f429d885d1152232c0f78c9117a232ec0e48815066632e43eb870d186a1d0c6094087810e05540d145b78c5232f22bec065057e1a6c35f8333066a1aec13786e9192220344d589f3051a061c63c870f141a1904539871a850f0c0c5b7421582b22eb42c241a38d362c320aac4d704de14ac29b815510ca216442d843b099e035429d853d0d360cc435e81a3177a1e020d1c2e105ba085411e8c351219055629b853b0a56135c34d826f02aa0afc0d188b1114e32445e8843b101a133c4f9877f01aa299414386bd05c218a431681eb168d0a1e65c83d11251068e15f85370a7614f429584d709521a6c13781ef117e10ec26780d506621af431c890d186a0c0437b8c0682ab14dc29d853d0a56135c34d826f02aa22c445382c119222f4421d880d1016133c3bf877101aa0cc45cc8bb516e20b8431681a3121a05ae3ab81f482ab12a429b853b0a7a1a6c19882b3173231841808c351891021e34d8b0d04de14f429d8537010e219442c8bb90cf60cc45cc8c63101a202c4d589f30ee21cb45da8b7100ca2974486828d02d631c2043c53b0a7a12a434d826f02aa0afc14388b10dd232441988b99101a202c4f9877f0ee229941548bb516e2021c0d1890d0e721d5c31680e103ea0b82143c2bf0a7614f4254826f00ca07bc47483310afa2e620f7c53b0a7a31e4199828682ab14dc29d853d0d3609bc0aa88b103130b041988b990cf6203440587710e5a0aa45da8b710002000c01f81a9121a1ef431685b682ab14dc29d853d09521a6c137833105662e646308303060218e43898bad0e7e05642c387d50f4e1dd44a4872c80330afc34d86bf06660cd435d826f18de18dc65c873902aa0c040c48c0718561d942138c710efa07bc16f801901c1055615f8065014205543ea87a70ed231cc0c3828c98df1a6c3748c79102a1f5c62e4a6584de0c0c532457d8c7215f43d387691292301c392828d030e0d922bec69b0a5612a414387810a6e22fc21d853d0a762434637862904de18c431688e30afa0c0c661ccbd05b515f6471890d0e721f543c084a904de2eb42c38cbf0afa330665e82e0997f1d5c39c826f030e07d46388c7305c21e8c070875f000616da143c065057e1a6c13786e9101a27cc143828c98df09bc108830103121d9c61584cf18e203546374c7d8d3609bc4d589f31292301c63e828c98f3019415f826f0dd2324440689ab13e60a340c38c78997b07ac3084cb78d361afc19a8c9119762f4440a87d7196d08de0ac8741082a24a20e4c2c10d3608dc0e44cbb858219ec4af872499230b046484c13975a304a183c307042e0b6a65cc3350666243265bc5810afe05641e68bc297c709cc5f1491f8bda06a448f8678996b2434311892896d313b45b44c0f918a0b5c40c88d5181e0c141378acd0cf62034405877f13460b7425686be978323545e0876f102e2a625e0c8d51782303e60788229783301c46a88c506660cd456683d109d2))) (q (q (ReplayFast.packedGroup 6 0xd9c270844c847b10cc569415584de1a6c2a088990a0608f444a872502a908f624c828681630904450869b0af617cc54c880d1026202c40a89f30f36268c3998c0714ca11ac4c886bd0c720b8444b80b1047a2252235c5f30d36004423587be8f8f090434d82d711422a64209cc5b101508f60328a4f025e1c343a1815a81630044295848b08662b9c2418375010a0e740588413025e08f2235c9f507de0e72170ca650022301c34d854b0a921efc35e86390e1a24343a182e102b6104c23580b08f7f2f4c20983cf18991e4e1bf87918b9219a4236476b8066003410186108e97189427986230e0d13ce27983090d4d1826304886c8e7f06a45da41a58b6206942e547398c32239a304c019114913f620b837f08da07bc1cc44f188461132213c37709f9098e04786ee847b0b8448641af891e11820bac4350a1211820b5c32f1219006600c889a825305d464d402b921a18b40b540198d3609bc09486a3060a00ac00c885909da2b34411881d0f4e1df44d18331136e0b7416d86bf140a264435e8135047a14ac42d890d0e72217421d80d510b2133c26a83d70a5203ec4a480e0803300ac094801906621a6c4db885d086a09bc13186bf140a264435e852b0a7a216c31c8631091a2b9c4bb871710c20e2c042874b0ce601340068169035e0abc487881f0ee5098e42e8435060a09bc418882f0ed2207c3bf8acd16ea0b7416d830709ae13c430c80d503d61c2c378870f10c61d1c39e875b0c222964269840104c632cc0704263824e00942bc81f5166a05b465240618bc616ea015c1290032098c198869b136e0c14030873f0a7a14ec3b584ed159a20744d186bd04de20743be82db047a0b74411876900561c34486875b0e7a18242138c7101c2061c644476b8d3626dc61888a88e7f0c1434d826f0d7e20c44178769103e1dfc5668b7505ba0b6c18384f109da2da40f5870b0e4e186445789230c2a0ed42c181851959160e1b985c080c31a6c4db80610b061afa39dc90b1599018615f826f00c20c146554621857e2762208c90b0515098e09483050d3609bc22382630a6214f41988583056610446538823103a1da43be828b17ca0b72302c433086a2eda2c1c69b04de0afc03085311951098e34d8331136e1afc417881f04c513f6215846c89b7207c4e14449954e2aec566438589ba0d965668abb0afd098e1598ca6842b015c159828a83df289c3ca41298252215a0e1c0cf01a204640b241298032070c09488a2839f108423641298252225444c853109b2310426c85310d3609bc35f86bb151a0cd41998c2d0c6e07bc4864129839e0854418877504de225441f81290a5614dc44b843b092a120c198808505660aa2094c331056620d43eb88330ff220bc3bf88310eea1da434d826f180e1c9413184170bea2a9c2c2866309ae30d412f8ca10d6604a417f82dc84c718dc31c8263082e1cb42c24263921a1c3461a874304c508560d1852b0a7a14ec29b869b04de225441f8897087612541988917090618e415980850e2624344e182a90e7e27cc3bc8c070e4a1f5c61a8c12839f09bc15f81cf106220cc41a87a70ed21fe43eb8c0714ca2254032828d030e31cc10a853d0a76243431c825f082e17d4331421580ca0afc3b487a70891073e15f84a90d36073c35f8a050d7a264429e86390c5a18c41b287691636301c53288950e261c1c5d685f504290d9634d8781112a1bcc4868011082e17d43c983650ed61e6c626839d06c60e121b2c065057e09bc3928c07197e0a320e7c3350666225420b85f5039e14ec35c8cb906ca17d420b8065057e1f543fb866304c230d42c3815718fa24a43cb8214839f17d420b8011057e1a6c35d86371972073c1b2c76916360b8410ac3671899073e2fa87d5154e073c61a41c3842a070a170c2bf14ca301c49441c380320d94170844710621da441a87d710661fe43ba869b04de226441f853109360cc415982a9054e2fb460381a1113a005c20b85f509b6070c60f89b90cc5136e042826f051a2ca402b80370606032c03581530e52160c26d86f086d314c45ca436585c2226429882bf10621da46038a6506d10b86198869b184e1afa10ac8a3066210d400c869b04de142417086bd106220d43b487d7042a12a4223826f057e29946038365091a225c29b84fd154d0d9615f828685c3142400c84350d3609bc16b862905c20d944188769042b20fc24d82b304290d9621a85090d7e28142958c9f099a2964230845f07aa0d5c0c4807900e223bc07a802f001a315459642e18c52142400c869b04de028415f85f50c622274008841705c220c43ba8b1b054e0d941ce42e18d7e28142958897166a062452c413185c2133200cc0190c0a219415988d5060a1a6c1378621066222c409884ed159a20743be89a305ba0b6c35e87bf0d7d188646a8865060a1a6c137873b11962ecc29889b7159a0cd41998823103a209c3b4878d13461f5c4c2828b180e061c4f48b828c0b006434d879110be0b043e384a90c4222ac5cd8605066a0ccc63f47c78d362f046074621888e0b0434d84a90f8e0cd431047bf847a32123c8cbb9132e006434d83310d7e264429e867b0d361044182880d103e2b342788c648f1f13b44ca473b8d360cc420884470d360cc439d47638b821d5e3e686148e3713bc0338a8288930a2c14682ff0e36) (ReplayFast.packedGroup 6 0x3466004807e9a2f2afc35e429193e60a4268ac35b0721344e21f86729a2302345a444e789d2139c4944d0f8d7e04dc23746618d1e1e8c4d589a3101a1aec33086769a1b10845764d0b89ee1a9a684c4f506ce1132683c9130b9934162fc86889a070d1c0be82fc9a0311043394cff8f9a160a1f9c639066e2e5a1f8c3f307e1279651389a313c9254e221895299fb065415046478c8e2e5a67dc8310f4e33a2278c4e309e133e6338843f01020a8267bc3bd09992f9e1ac86729423179c5f342138586084c0328a108fc71f8c5104cf581e60bea679c95910662c8a678c421160d33be34281e699db03cc269495796ba06e2027c04f12ad097e33386ba848b0cdc31c825f034e0912675c2eb0d6533a65b6844c99cf03440698045013d339603d846099c70db4307840506bd2d4e18b8b5299c3224c58b888c99bf09e414d8cdd86260c540114235846a11aa66dc6a70c460c2438347919306289c3c84cd98f8220d266bc433091a117a60ec42f1839335613c8a9e99a7044407b4cd18d561464667c3190d59037e25c84b10266040c06f4ccd836a176a653c14d01352c5621a8b1514b1105620a84eb194d332e08f807e999321c42f3837f160a18ac43c4cc78e7e0a9c15481a9011a212239fc8bb0e7e2212662c123022e0be2660c62b17cd32fe34c85410d7532f61ea83be97df089c5f74cbb8456099a65bc11501e932ce107822e995b08941044cab8bca29124fac11701ed0f961f289f4995319242f04ca78a6e15fa531c47107de11ba056c46f14c602b2652c08d01591eae3d584508e771cec4c24be58c9a2f92650c6490d9d327e0a280f6993715045464c9786fe324e214852d08d932461c884888117022c2a18c52991710a46454c8f8c762c42645c54108dd322634c85410d7d321e214852d08dd32162768a9498ff133463ec4070c1d31e632785690da931d61b1892094c7054c5314c73862e0a82637c4e30d261a9a634c42309c6113a632c4170cc5318619e82f49497123c5254c5b84b20d1a625c205067a0bf2120c6dd048131262a4837b08d9311636c8240987718b45884c378bfa1a3261ac69d0b5a1f72206c535081930c634586870bfe0b3a617c6dd0d551bfe2118a5f0a821bfa5b3c37f16cd30b60dc85e086230884188433986720aa409c86be95372a6c2384c2b8a12308621a84648f1f0adc3c74c138ef60aaa606c42318191e1e048846e861f1bc43c3830e981f15ac266474b8d2a1d2a606c065135d302e3af880a980f256c5da46f58c5616b437a4c058846113a087c10f02162a0a5f7c2e7041100ae2a4802a97db0cdc5b886bc97cb08143084bd3829e052417c4bd1812e05925e0c2cd0d152ef61bf8ab8951f10840328a8f15112b262108ac8973700c41a04b83871e17825b7c75f10392d1e3388165027a2b8c2674b1587fe134a586c14706812b8e0a18164850f122c1434ad3835216bc13182aa953f01ec14e41ef86fe004453681ef07392a1e1c08383122129d618e831f0045260635686ab063a0c7c4c04a738d5a1aac2de81231471299618c8c048cdf1dec3374a4f88462fba11cc22d022a0ca20f9c2f7044e0bf20b8c23902e207ca520c66b051126be18284e3051626bc2274a33828a026a4fac13b121927a6154823f05552766215837708e1270e02c82710515265623084630246277a493c5ad124d257e2dc83de906f12142018a0e8f071014507477d8a8a1aea3a6c42309651ba6022807e895b009c42b421380ca1ba409ac95f051502c60b6821303e900ae31b837b15c500a60b7818a804f02c4304899506620acc09a83050d3609bc013802b026a12b43b28028895b2b3427189c2805304d456684f709ea0c14271826f13b21a6c4f440278d36009c0148545190d04d6182869b04de15ec3c184ad0057208c40e87690efa268c4c28c0705b60b743df86bd030e04d401544ad8d3612b43a647838d3615144c88a330e9912b62a38545060a1a6c1378acd0c4a12b427384e905ba24a43c1890d106e1efa4f4c13502720b7458a878093b30c1434d826f190e324c61b87be93870c1434d826f0efa268c16e87bf132204d464549b98c32238a4cac3050d3609bc19886bf106220bc3a78769103e1dfc566862505b60b7431186190566040c1378305130a0a2c0c281870e0e1bc43aa87290b7a07d42f1802504be08e464981cd09c600444ca49b789ce13a45e948298f0620a24cac0dd01b201aa058c0b110ad1cc64d987dc816302c4304873111461b744ca8491048224964928896932b0acc36e89930d362274318833117d124962a08898922f1c742a6490b85fe2ca2398c0b10c12228c34d890b093a125c248883f112a225c3988831122d1cc6008842100ca0afc13787a70e621da43ec8451015e0a345328c0706ce0d3c0448c96922f1aec54686290c62227c44e8bd90c1e243e1ad83fd071d242e36e869b18411e4e3f38a290f251fde35d8a8d0c62236a058c8570c1202c445147c780ca293a3dfc69b066611ae31c86bc82b704ac0ad42e18a260a1e21984608483140c355423d897212c406e80d909c224820aac26f180e1c9414689250e0d02c612087c701622284295869b04de15ec54c880d101626ac4f9877f0ee2268c603833113221af441f863902aa225c249823d112a1c9463a870d121a1f2c2a684231252)) (q (ReplayFast.packedGroup 6 0x108445e4e47910a10844414e4581ea390e00f83729c8315a42684e3f977219e271ec68f0d2e2392716c8eb11da22d471688d89c7719dc46e4e3991a214dc45d4e159c2a38ba71bc37f117938d647688c111ca235c46f825f168538ce2768ac89c6318644254aff8d2e2bfa717c031005e0d1a348c68f0d22239a4dcc677137138b62768aec9c572c7c29184089c5322fc29b88d49c4f291c35f4e258dc61aaa711c29b05420b1c0404e1584fe00c400585691c4638542dc85f90bfe19cc0de843503060dcc17883d509a1388e71183ad1b4d388e2688e1f85ca1aca70ac27f159615a470a8a010b7209fc00585e306e618041ea8b1f099a134420f843b05e20b940c181d50536386470f8e2191d2230446f87e311c9387e70e88dd11c622fc136837f0d22350270ec897113a386e3f1889e9c3321dc438887b0fc621e270bcd5d10f938562b4827f0d8e19cc21d85b904fe002c1b983d507b2134420482f10726384e2ea8182909b1dcc4068677109a2e1445f4e1189da226a707c31b004538361ec83729c17244c1534e098296051417e4e07828a012c04f4e0581a62d9400b4cf7888233da0b5c32d02d535062d68d4098e709e46394e03886a2c5459684d28e3f119402b871e9c0307f430a4527887610fc08b852701f20f5c58f427784ee1d7a6ffc6490da937f66de86729bf717642f085fb037137e62fd8a489bef066c2fd85bc9beb367c2478ce49be7025c0194df180f6292a5e5c5fb0bb5036606c8bca9bdf18644464ded8c32237a6f5c463100201fa6f4c58f0b16117a6f3c61910f926be0328881135e228a6f2c38b0019378e1c585e09bc316243554ddf880e053c4b54ddd8e8e1c2a6edc3bd041137661c680329baf1b943684c6b89ae31aa6eacd3911bd374e0f381e50452099a6e8c64f0da9373e011837108bd27be00f811913dd046e08d812313df10642d140af858a004433f89ef015d261e1628011130d37366d488c09b9712646bc84609b93065414f4dc78ca6371632a80329b87005c24f80ce9b83005c0684dbf833a17026b3c5571acd36f613e8dbb84f60032583c63b0b5a2c1a54dc421153619da6dcc4e3096d36de134822e9b6736cc2674db5886a29646d9c4cd01d624c26d8c443001936be2468ae692f70c644bd42bd857a20fa443c69f0d3a221a6d6c6ad0d56146c53a4aff8c762bfc53b498f8dba263a5eec4ad10e126de2ed8bdd0bb91df60ca85c089cf1a84406880b103e268c3df84e7136e18dc3be49b7866a189435089b70e26336a273c80b13461efc406881f0c4a1a8435f89910a8e1c4c48684e719b5080e1018032841b05f41068031174a2e0a504c6550d9d0c7e6d6831d063e28226d6c671054211543594dab85f6051c07b4da98c3222f26d3c93f0d650e8e1d1892a9b4b1ab418c8b3c9b470a6c55982a09b43194c36a84030bc1367e21988969b3b03dc0118147063207ec17a4d9b84420c3a4fac2fb05ea051c4fa4d998842302c33d4d978a16141c0114d9580f6046c08e8a9f0ce211826c9c11501ed36462b580329b1f260c3b88d6f0cd60aaa1edc5a50b520f6c20c4d8d8ab62de4366833f12ea1204243843f0135362e4cb8c889b13048c1934d8786360c6417280230ece0ed42684d858802360e21d84d5133a13346c0c1171a8535fe6bf8483086610fc0404d7f808a026a6bec5dd0bb235ee12b81b8938312444e04d798a2214540114d778a0e134a6bacd7511da1a4c4674d758d1e1a6446642098c2a183c12982089ae7143453a86ac84bf256441987eb0f6e18c429b825f14b535c629b8ae49adf06a42f785cc9adb0dfc5a18b0308e535ae1fe835b077d35a600583b90415359e1da80230a0a039426740d78bfa176a021c9290dd6017406b80429acb09fc0064d638caa1b526a1c1451a85357e0a78d5e9ac307fc3084d5f828e133a6aec61910f1356e1398c0a9ab302640064d57829601526aac33104e60aba6a9c4190b41354624884809a9f0ef41c74d4d84e621aa6a5c3d7078135260a583409a8f1354266811701e9351600e85289a87012c07a4b6996d222ac27188c49a83320c55c4d3f84a2184269ec56d19f3193c366477984b2196a056c26d0842023403282b512a21dcc3bc89ab0e661edc22784d70159338e12581e6951f095c019423d8d4208f21cbc669072d1bd62f486f4804f070401349af884626ba256c6b70959006614280188cb310cc67c465784da2a3a291c6570062196228fc51f003e148a11ec4230479009e35b8026935f09bc4d744ad850a12b2183c695060d006635b801897c31a5c5f04b078bd62c1a508c62b14210eae1d58ce28fc717ac3f14c0d84de3032547c2b5151d13ce34a84f2982f1a7460b4d3b880e2e7a53ec5ad14f92d0e2f38bbc85c31a6c5a1421789160b82094c2170251317e1278c5e9a2b0ff468a4bef83022fba656c179195928ce0258a329a73186446d47358e6a1eb269bc4ed1a6b2db454a4b39800e065459c47fb8ff60dca699c35908660dca698c53706fe0e643c887949a5f09fc3394d2d86fa2432510c5f114420dfc5354d2b886619ca694c43b0999349e29b8a8c9a4b001c03f475180221d445554d2380ca0ad41454d2180f6347e163829e920b0e3c4824d1d82fe06e2609cc130fd9267621d899c9a3709b4155453b8a76275a5c2c26d1709) (ReplayFast.packedGroup 6 0x392a754c2791d513b8e73481ff0c2218541dd865e9d872d9c3394ccf999e1d9a5b3c2ed05c608ba435c60911122154449886b1116221441e81a90a6e2d9a5eec14f006520a65ee88c28d9312f430784070cbd0d0e22b8a50819b0d0c3648e690b720b941ee84d71d8626e406685ff0b0610d42848d970ce609ac6fe832b064609a411781eb10da220445186951d9620a45664ec3897a1b2c3074b8d89fe29424e8c88f159a21ea066c2e50d9226e45c68e6909ae3b5421a845d08ae14247718ee5019a18020eec9d10ced033619585e3068235247618141019607740664ee5971217ec33986491d1234742f04ee385ca1b244dc8ed51db710d46fe49b9888226e248fc2bb123d2e363648e6905ca10ec33989b914a2115c6cb8483029601345c6800c937300241de89b89da323ac46a8c410d7d3b2640788d88d931b241a14e7b8a0a008a5cdc14f0ac627ec01982590bc11b26764836f06aa002c0048b9b029e0b9425d852b0b720f7426b83610bc615942aa86c90d9615a433989fb050617844c085290242048c1518ed10bfe0b2c7518e7b1b522a543d4879b0c323a92768c2b10bc6394c30082c71d463b4444b4ec986860b9476a850908ae117428584ff1736053c25d84d70aca1b2436585690ce63a244fd85e11db617fc3458017029e2b8c7644edb8bc636ec76d4ec79dc637ba6ddc7fd1b752e6e1728b9b001211047634ee3959a357269dc7a713da34ea770c8b31a1a230276fc12102460a8276ec88d0c3222425cdc2e51daa142c21a8e770ce62c3c5cd84d49db7394c33b880d1026207c4ac8ed91cb22b346f74ed991ca23045a188de9daf09643664ed594a20b92769ceaf0c12220c7238aec9da31bec54a4ecf84e61bd2766c40700652e360fe8b8d006520a641482da9d87228c44086951d961a9c761881f109a21ea765c30510d93b263398ecb0ffa01347644ecb801a027c13d8ec981960b3a763c35713713b0e33b880d103e1a9c4514e77805e051c59684d4960329d45804d3b8cee22c454a88be937326e426a4b8f9166230468688e89373045c0a380f485cb26e41728b8f1cd234ec1b78e771d863b140064ec3886a2cdc52c4d3b9a760b9475a8ddf0c1d34ee1728b8f1d6a34ea754ccdd054134ee26882f10c292e3e7548e7705ca39a44dc836f1a7639a45c7800c9d530b947348ea9029e34ee69d80329d530b944dc8cf71cc92e3e2218b8f0065399675a83730042082259bc2ef0ce50b964dc85b9166e0b947618e65068d0b960188251049625145968ced09a6003417280eb06da3aa2762c03307fe33b62218cec9d870cf44a6833d1cca254c7488e8100653b064758e8d0cf13afe47388e10fc6230a55ac27d15693a9643188db117a3a944254e499c92114258bc8e511be2c5c4334e638d4e13b45a7486f9cc621bc4384e6384da12b44468e4711161bd442a486f90d621e443788531cc621da75ec489090212545194ebb906227b433b8e529d731ce44764eb7854639842694ce19116338442a4eb587aa0d5c1b94eb38c62222a758c6771d5f223c47584ad10f51cfe39f885a9d5b23444698e8510bd3aae72284d0966f2cdc1a14ea9845e008a753c89111da12b443e4bdd97ba2212582c8e7118623841bf84210b5a18ac5824ea586fe0d2a750c8eb11c622fc46e8c8f06fe2a8453e4e9580a2003259bce650b7226e474a852b0d9215a436585650d562cb44fd8e890bc23a844a2867309a601447308b37022a0a0c15182cb1cf93a8e45788a7115a39e44204ea19d2a1b2c732856913f6159474485e1165a1b2435589b9128a19cc26980511cc22cdc08a82830b72178c1518e5305623a7e33f8e9d9026256474c4e9b9c8e2214544883c9d33227c44b8b43113939960178b2d1cc93a5e6ae84ad1bdd3a564dc8945099e13340a38b9b97362cb2749c673099e13340288e9186ae0032747c4351d161342746c2b710fd3a2e73084609d130d541c74e878bfa30b2742c1a9124d3a0e47888a09d0315a44a284cc9cff32dc3594e759cea1a6c34b888c9ceb224c34f88e69ccf350c08a86b29cc3011c7304b9d973a224434f88e49cc709cc710c4210de9385600f8021064d26e670a8e671cee00cc4dc85b91ce526e670a8e671cee00cc1288259086a002c2dc86111cea2cb470184cd1cc6035408a852b0d6638845d189b90936123473ece551cf7239446f88c11cf2213a4dcc9fb006609440c1825904f609ac30885e313720d0a73cc08d1ad9388623d838e93730964005832b0aca0e3c5d189b91c4139de0a7814714b139d621a800708c239847014e679c2a002c73385b91ce600cc078814f09a22cb41da83729ce709fc12a8e718402060a737c33f006538f615e86788d231a4471e4e679c2a399a736c8190d362242735c6bf0d7a18c471c4e6984b234fa71ece3d11d9399e00583730b72007c1ea8e639cc639960a7814709a1398e003803313f603d412884d30ce2060a730c11301e9397e43b887110ea21fc12f8e5894f3230c53c88e09c2b385472ec031005e0d0250dc26f1435288620b8a20937326e45ce880d10261dfc4ac8e591436396e442888b1686223272cc87710e22d0c43c4e578bc205fc3394e558c32227a729c8e30c3223a23d5c7ab0ced394606780d10232020a727c5ad0b95393630c88d29c9710ec2404e498c32)))) (q (q (q (ReplayFast.packedGroup 6 0x4545874e378cfe202c4d188a3181f20646074cc19b960b52651c3231c2a3b6c1b94c0f972a2292391c43b005e3c642b384ce8e0b1c0c2ab8f19099d1c0e1dd85530999091e40689ab041b225479d88a2801f033460786b3001e091c10684fd022a390a37bc8db082e38dc1cc44fd899e134c2b48b2c848f003c60786b305fe1aac4ed85b9019a0d842f184a912321c14295856b0aca1b1474486731e06183c3088f1104d60f540f58247044e2fbc53a802318be08c400680fb006a0dcc300844703820b4c05084fd0cce2284478867f10261e6c381806b026a1bdc438470390261e6c406877f0e461ca439b870300263d044d0c2df0e8b0b6c09980e089fb1d1446a88dd09fa22fa3a2c8f1112e19fc409879b1016289c37b846f08da04d4048806b0e460dec3894705801e24643018c0f0d660bfc4ed85b9019a0d842f184cf1bfe133406a811507aa350c0118a7504223c54113822b006618440778629001a19cc0b4826b02fe18041c881c1133a0b4c05088a111e219fc44b88130f361c144448af111151c16406881313e61dfc3cd895911e21bdc144818b0e8a1d243aa87051d56004c33289a1126e234237bc87515e221da169c01505a6077a007cc0f0d561acc2dc80cd06c2178c20f8671086a10ec221800f0dee32dc420852b0ad21b147448f2d06e6180459d8ca311c6237466088be994723dc406880b144e3cfc3d580571a3e3a6c1398ca30d3e1ef42d68e2391762a244244ca3917a2a244254ac79096212437a883890831b5478584d08def16e40668c7909d6183c26286d489d72b1c019400f981e276c21d84350886107c35985b9019a0d842f1802d0ad608340068cbb0daa180c6ff862906e6180475a8b3b0c2a05f445088f71026202c3fc879b144e226c27582c703be003c4d044eb8d46225c27588ad15ba2102275c4eb082e087610e866289d73cbc57684eb0ded277645588b910ea27744234c0f819a328c2b5820d1bfe303c33884350876110c36a86291c453aae16f82dd047607d2711c5b90bc60dcc3008eb5003e385430a84d11c4607ac06a88a11a9a23dc40688130efe2564755889111be23047668665126d3aae406877f1a9a220434a8ecc9a23105c1bf8c85135a0e62652c6951e0d29ae46a88dd117e105c1bf8a6b0b9d303e651856b099e039460783d500460844066820d1e0218a40a2813d1bfe00bc2f184a90da237f475a8447072210644ce86e50af6168c24c88a3114219dc40688131016205440f89f312b2289c3998ca511162214688883c994b0af434a8ecb0d4e188c27c81c9021a04244388ca5107508362b5802d005e16e459684cd0ce210d421d84430daa003432d85d306e6060c010820c99470334651843506e23aac2aa8a591e1e24647908f43806603a478a80229e1f15547874e9d9d3a19da790cf2100653aae75580cd0dca3cc27a0c9a111113cc636886cf1dcf19444a64eab994610d40668f0f0aca178c37286cf1dce37162b48dc481930b440644e4585ba0b7c196832f03e22442651c5b9019a328c2aa8eab08861b545638e4509a210040194eab994615547984e43961e19ca651c0cd1c86328c63c80330ca23c0c4a24ca38876110c338841f0b720d84755852b0ad23a240068033174a2e8c2f18e530cee202c513881312b220344d5823102d23b6479f8da90f5611bc2368c851946024454388d09e7f22b452d88a69d57110c36a8f0b1d552b1e3388ba5128921664568ac710b1390e72189191e6d3cf603287aa9e77226c64288969e7322e427688a69e6f3ad479acf270065390e06686731e1e15a459684d31c862c3a799cb2d1e1615a43694f319d6a1332797c7ab021a2bb2605cc0b0ced3cb60198ba3001904d609a86789d873b0c2c786aa9e5713b44684f2981ea080c20384d09e4f183c12986149e4b23c433c4f239cda2692790c6510ed53c7e46088b310fa27744274f1d831a060a78dc891173223b278cc02d0cbe3c0278bc02d0cbd3c5632881f90c213c4e077800c9e2337fc5c48ca10ad61b146548611049e00ca787c6d51e161332573c55115cd3c3636f85a7027a058a785c40116593c2630488809e0f0c1416f4f05890a01140064f0384061842780c0e501de3bda53dc8a5112e226c7368a7a9def3bdc0114efd899a30642694ef798aa003276ace6105413b3616f8ecb114535361368d4c9d87380c0ba8c19829239824a5c89111be306447242e5891627c2066c5e305ca0f74066894b1daa11041ab8ecd1cee16e42fc85ff1dee3bf476183469dff18c431688da9dfb110426b832b0ece008c34880eb0a0a135475c852b0d7e3bee41887e718823ab2768c5530811252e06682e507ba3b54220835706aa3b3473b85b91da21d9c28183190d5a3be4019841d0dc6252c36384089da33b541b785b9019a11047668e7706ae0b941ee85e31da21414011867305de0b8c26a8ef90aa600ca77cc251049608ba77bc44112962cda768c44109ae0cac29480eb09aa14ac4a586911d72389c7684ef589aa045c2944ecd86ae110430a8e69120e0bc426a814f1d993bce2818ef18dc61ab24a5c33d12952cde59b84d49ddf218c626884a9ddb07fc30a4ec384963b0a76aced5086a3bac0664e77829e39da775c93b0ce53ba62f18ee79ca619dc40989591dcb395476c4b878ad2193c5c34e4b8aca) (ReplayFast.packedGroup 6 0x3bf2106c00f068617e41064343801e1b5c53786ab0d5a0f743b38323845a160a106c00f041a10d433985ff0b7203342a68dbb06462dec1a1850b08ba365c6578af10646005c6db828300a2013426a852b0ad615a4571803301963c5473c4db7802e001c0c08e01045e09a4016824d013e059436a80cb0a5639e2657c4bd0daa3c2c328860d1b6d2dee007820d086a17fc33980cd0a9a36ec1b085e316f61a0424d848d195e1b442c884d30a5603a414181810c2a39f273cc89d112e20fc73c889e96f710d457884611102228c5bd889c995f1a0436886cf1dce3cca626c65100652dee7658057113609ac436889710ae0dfc20b82b3195d08362f18361019a003c2a68a511d6a16e42c1801f0b2219cc21d844316f63444626820c9a232244444888b11063444442420d841a1ea43d3879b10461efc34a87c29c232ee44564c4d819a003c2a68c4c9b8b3ce44604c4d9146384444a4bb99e56237a5bdc01f1c2a2a76150829b059602022c8c67109a604c4587454d8db62dea007c00f0a9a1424528454d914231342a6800f14a216e42fd84d70bc62ee42fd84d70bc6228c33b8819101a207c54e8590989b0334007854d14a213fc37286d10d9e15ac6e2454d9142153400784d70b72178c528860108ba31346cb4e938722121a626cc4d0cee203440f8e37114531364528e6d1b7a0a8468f82271c7a27b462688231062184454e86291e352ee65dc8679101a207c7538e3790321f0a2a6c54d11412e363e1869511011f0e38286a68a9b033400783430a9a2bc42f187c295e3392c5a8840507211f0e3728677102625647988ee48f7f237c4608af111ad1c1676588808a9b2e3400740c79caa228a060c8951a1a225a007c00f01821aac371854d0bf6003c38280c10d661a8c76a83610bc63ad41b983c511422294063888d09be18b474940c7914a39d43df80c709991efe254857b1d6e229473a841f0cee202c4d1889f112e22545468d0d0056152c3df87131e5e1f0c27d454d9142003c06086ab0a9a1b8a3e5c89f0f96225c21088948f97226c44b87cb1139153600787051cea03042f184a90af638dc21a8ec3099a2cb44528eff0cee204c405895913461aec44f854d113938de2f18eb51d6e38dc75f470591421c142fd800f0182178c3598ecd1dab0dc453a8b069d9b3ad43078629114a3aee74986768e0b003c06085e31d360dc445088a5110210d435586b30dc61c1453a8d2991e219e4339880b1c86268c267852b0345323e34d8c00960f2294550c88114f312b4436494b962e2a844a548e39126239c470886913ee09cc0d485ad14f21d723e5c537160d15361f08a7d14ee323c09d823f0e1a1f2c1bf854c8e071264672445b88b638ec33b88e3116222fc31d85ad19e1116e406880b1356268c35d81670c76237c45d88ad190a23420b3c8e5117a234c64288ae81831c0c0b3800f0182116c6944df5989a19da6bfc4030721313677f8b9d1016268c4a586bd066237ba4ccc67709472664626445b8b72178c22d85fb114a35fc2518f251ca535fe2518e5308d237d471e44a39dfe3a4a22dcb9d0bc622844528413087611a46fa82d5057a19fc40589a3172a14ac2518da3053e047c22d8d7e9a5334a40604eb7887615442664d298bc63ae4694852b1d76091a694ceb51a513a4e40589a31d1f2e644404e5b9d6e0ac433c880b13462e5429584d109463b52607c6df0aa213442d084931e19128e13d8e92848f068c546888c818316e42f180c10bf6303a060c0c106e2228412388a5173a031c1b08ecd081610641fa8e8f0932396c33b40c19d6a0dcc00f83d91ca6091c75c86df173a031c06084139d2e3a9a063c52b082619da060c5a10b4e134425180c1018e2c3c14f4f079dfe2692777c88d095a21e2750c04b0019399633f8e529cb7204c3cd8eef1c7318644514a7992b229e24dfc43b137d38b64fb8e2c8e07059c0178b2d001e1c0c21a8130981f2e246078e379dfe19dc409880b12b2268c5cc8e5a94f7053453d4e299c5223aa651c1450911303e44783311d412e2675f88ea94f705142684703805e2cb41b983d90e0527de4fb88b48e07178c36f82d30e0604c2123c2471d711c0e75c843b048f394c33b880b1346227c3168a7a82cf178c2dc800f1946059c2fd8b89048e0dc420c85911d623a9c40589a31e123b342958c0e8b2336f46d1424786c23ad41b98e651e6e18541ec8181026210ec36f82d3114223cc123867885a7155c268813d0b4d059e0078ca30b720d842f186011d3610d41b88c7f02cd07e60888b0e82cf3c1c2c883910e0615e45658dbd05a60124026803303f227140b342d3886a0a0c019818102fe3c0c126822f05a6008c247807908c11c0e1c88f070b2210d452c8e6108c21c0c2478a3309111c0e3398dbd114238e471b4591886a1c0c20c8ecd0ce636f478c8049006611842c881f89e3310d41418033030205fc781824d045e0b4c01180791b953b3636f8ecd09321682783c435005e1c143918f1914b237f42958f071c6f23c471b4c7f877631fa788c0510ce531f61dd8c7c9c7319dc40589a3114a38e43188a7a9e1f14dc4424f0791aa237447588bf082e18c46984f019e3239820fccf270992049401181f904ca08ba766c6df14b2169c0888f0c9d373ad41b98e650c1e1854793801f000e3ca4017865e9c87)) (q (ReplayFast.packedGroup 6 0x178c2dc8a470bf63ae45ce81310fde396c45047ef9d621fbc7774a47973a14ac2f18eb90e3b394c52387f683a704e41ab844109a603ac38e81d2927b1acc1b5893c8e3b0db438e41d382720d5c556844109a603ac09881d30ad215942aa803306aa0d842dc836f06da008c0fb8c0f0ce6195417485e118ff09241174c0f8bc62c6a0e9c13906ae2ab40e9852b0bc616e42fd836d181e09e466e829b05623ae47298afb08b5303e75c8e530a5638fc40589a308b72a3444f41d382720d5c55685230882134c0758131019a0d842f1836f06da180422d80230066099453581d297130b4467387af912e22543d7883e96ab108452d41d383ee074c1174af58576215a556c441026231fc79a4a7791ce234c20b8eff15ea1aea12fc8db11ce22f44698eff04be24da535c2e90ce52776607889e92730bcc30a484184fe2d52264c9dd099226b449c82fd03fe0814011811f001a21047624a17968e132449d82f693bb134c175c2eb0c2926b613f8a769083053402a445b8a561a442b1855308b62e223e2cced00191e26079800c8e3b246c01145d581e20bf209cc139001e34bc2ea46f78aae00ca2eac139001e174e49c86728a9f100c20385e087b307ec0c142d381e6084e6b28672827310d4221800f1d6a2c1409c84350b72160c1ec843b0bf20e4c75a85ff0ce2107c007878906c2178c10986ab0dae1b744a282d311b622f447388d3082e3bfc69842d39cbe0b4c07884d10a56229444e8a8d10a620c2169c8a51dfe1a5c44e85ad10a620c435d852b1c5633840d0892712b209b43ae4213827210d42dc858307b2008400f843b0bf20e4c75a800f0f1203346d8821305a513ae76c8aad1e3d0b4e29186910876107c1698eb91c6a373469c84eb09f735c446944eb8876186471a42d38ce236ec7688ce106522d72109c4350886020c2ff85b9087619c41b085e30a9a210410986810d060594702824502cf186475289ad02cd09163df8a171db1084e36886cf0ad22e9432d41d584da35020e9c1d304b504e6221800d042617542fd800f086a075475a843b093e36ec1b983c51c1a16e42218671019a0d842f18b1f13ba13ac2a985d305ea07ac72983e10d2210ec21a841f0cee202c40b89a30272239445788bd10c6239c7978244827310ec33b880b13460f842bd8435083e12a409c86191166230477088ed1e5e1af459f833709f61f14486413987c215ec21d841f095218a47688375027218b446141399016289c238846d027218b42a7862f0e39084e221800d001e16e40ea84351c1a3ad421d849f0dee10ec1c98dbb0886276c10941d5888600340ea85d5086a0dcc1ec801f1d6a16e4338800f019a0d8458f89dd05a61a4421d84350bc6394c33b880d1356059c75c8dcd0c5a19dc40589a30d7614dc30c88d68ba7174c33884d108120bac70945d38ce2174c203818305d613424eec671108227745ae8da119c11756221800d001e1acc21a837307b23ad42dc84430ce2033458f89dd1c4a36ec275855309a20bac0c185d50ba63b424eec6711c820bf40c184c70ba61b520eac44303aa003437bc4351d6a003c58f843b1dd1075621a837307b210ec1c98eb50b72110c00781d513b636ec109c601160a148c768800d03af19c473841d5888600342dc84351d6a003c58f843b0d660bfc3c4844306e6007c0418671019a0d842f186011c4a2104720816505fa060c26381a103aa075c36a80d30c5229ac33b880d102626ac3cd895913ba396437b8e4f115a084c4244a77840e0bf23c4c00f019a09e473c8a7707ba11746cb8cdd0f123aa273cca5114ed39c601981b119c1320627688ae908303c42b58840848b091459f8c809b7703c42ab84d094ef003c0668a771b7539061758201108239046c84dbb99da282c58280c6981f20c43f386191db113ae21d85b91d1213aa169c5b90dbe003c6768c0f0b420b4c2a98e8909d619ca670ce71006513ae2758f2c995f03c40194c558cee20344d5861902cd2d1e3078f270cbd2c6e7298677101a204c4d5879b02ce18643df4b05963e003253bc27907aa33742dc82f513d63aa407988ef03f63a422bac0310ae90d0e21a8efd08c1003e106800f0bfe005c1a18a77086a142453786b306e219cc34086830dba29d4230886b023e01240118b47001a01fc0688c55010a22943148881173220c43ba8d55183e29f60d4885694ef0d0c00785ff0bf216e410683610bc6160c5288eb5003e3a6c35585910dba2c244528a771112222c670825f110929de77f8b9910622274429cb1b0fce3ab437b8a7d14ee06a41bf885a8e472c1445a4343801e08341a187231db632ba41dc4ad10ee214c41d81a90c620ae41988db7954a2e62657c4ff0bfe3c22565c8310eea2f8a471caa910a51c8e471834306e2003c2ff85f9041a178c3918acb16f7252c4764acb9d2e2292435c4351dfa380c5968793805e3982391c43518fe0e443c9848d166a1c8c57384850ce61b8452b8829816e1a2a3c9c7930936125c4354793886a31fc2f184611e0229642958acb00920a0c0c086110c52228c40c8829114a2e544188a790f26222a561cf2718fe2b0a471cedb0687003c2fc85b9041a160c5288e9b068521be46f886711ca230471088b286873ad452885b9003e164470a83430ce617e45ce85ff0bc610ec43788e28687164454e82a10886) (ReplayFast.packedGroup 6 0x83e011844109aa3bb407889fd0902124c3c5417182ce033412d8413126604e42098171001e059c220825b0a1e0d5c26a83dd0bfe002407a802d04d2002c01787670b722d1c1078b01045d104e12d8171001e0d5c220841302ce04e41ee80cd0a46153477a45238272059c0b8800f08820d5c12d85ff0012178c26a811701ea00bc5a38c0e869314d44ae425b84b605c4007813909ae059c209835706aa0d2212dc171001e002409c825b0a1e0d5c220816709aa03d401785030826135c1b085e30a462d1c5108e290f962292291c13902e2003c1ab825b0a1e11040b384d51a860d5424443a786622292064c0170191096e0b8800f06aa0d5c20981670272135c12d83499b060d842f180c084bb216c45d88bd0352393a12dc171001e0d5c220816709aa002409c811701ea00bc209835509ae0d842f18b4713fa045c6a184888183030445041718b72104c0b3813907ba033412d81710b0615343688eb508821b5c77a41718a4604e43b383190422096c28186a30b72104c0b383dd09ae03341b085e309523ad41b986010692110426a80f10ce60bcc36a822f0c520974132803307c209e416b83a702e2199c44d859d1162113420b8af30f51167633b8aed1026165c57943a791a238ec20b899e82e3228433b880d102626ac38487f912b2198c1e6859715da114c33485cb02e2019c43641718e1e006c3ad87f30f4205c431383a70c15165e20b88aa8a47096c209816702720f7426b80cd06c2178c75a837308820d5426a8117004614a477689fd09d72de42cc8e4a84b716e4209816702720f7406683610bc625942ff85831d6a0024220835509aa045c07880231dda13ac12d85030ce63af4135889d112e229429186650d2e097a291c52310a614dc418845a8a4722ac42f8e2111a5096e08b80230a523544703825a89d7337413c8a9c84b71a44291800b0376002404184eb081200cc0fb825b04560bd41358e5510dd13ae00b85970b3a032c72a84ea93bb1f9c74c4965827225940b3813907ba03344ee802301d6048c17b867104fe0a0474884d4948f0ef400649fd8182394a4eec4131d6a1c8e77680c689770dfc2e744138272365c21a8167019a0dbc00782d3048b135464081f305023a42106c2270c29059e10685630aca15440b38139097a14ac26b85e30bf217fc5a388a51df6116a106c167027212ec1ee8413048a1d9c36b86ad06320834004800b1601091609c80cd02ce104c2a6856b0ad212f41b085e30bf200cc7938244882704e4209850902ce17e429585e30a0615d436487230bfe0d8444e885310621fdc546866504bd104e0b38139097a14ac1ee85f90826206c2ba860f171e2ee41b9441382ce17e409c84bd0a56178c27f8553168e27720b3ca7702ce15940668139097e104c3b38b1b0e3a140c29584d71cea27f42fd8c55148e3aba62ac6e3130130fe129824f0bc1291e304880f111127f62f18a4711aa23ac55389fd0fed291e33b880b13461fdc76441678272104c2818767171e29dc0b383550a56135c06683610bc616e452385690ad600cc510865514121784354824f18fd288651088d5116222fc56488dc94432884686880f1171288645788ab114e28844564a478272104c2818b8f14ee14ac26b83610bc6259473a86e313023b4c2fd8a4692cb140c3b383191de11c7618c896488272e3c53b8167027212fc29583dd09ae03341b085e3187e14a4090812318aa159458d86910bc60d542dc8eb9196e1c742fd84130546091c158883113da399238eceb90d22178c38e4cb785f227ac12782530bc23a0c7838e5298ab394c62a8ee0987f0d8409c84d70aa22e3c53b8e530bc603025c7c36f02cd29de0b3800b027212f41ee83610bc6241c4918c7d1e4e18a453b8b1b006615ac61f8b8f041200741138ef10a512e3e2b5852b09ae07fc3b38e2d171e1a3c35d8d3b106130fe0b38139097a3c9c63e80330ad629dc4838629124614ac26b85e308ba365c28481ff044e089465b82a3114a0ac47368b951e4620d461f88d4996f228c40c8e37104620744f689a30cee1aec4754c8184fe07ec17e41678272003c49d84bb0ce504e609c800908820d5c0e981670999074e35984d3026219cc1748cb682cf04e41ab8aad03a603340b3854d0aca0d842f185f9048b3954122416782ce04e41ab8aad03a6178c2fc85ff181f3ae44a5ce5512952c6e2b1856700652c5e203865c94ef154c37b4167963604e41ab844109a603ac0988aad03a603345718a770ad21594019836f06c2178c2dc85f90bfe0db4339801700460ba41798245045e093436786810d06339c0b34a77963604e41ab844109a614ac55681d3019a303c348800b0bc617e42ff86730a463ae40dd82f304b6116c12e883114ee1f9c30c8b16981f11042958357026200cc203856306de2ee2604cc8111a52ee62ff835500163a1c75c86910fee20c441a87d70bc61f9c756836110a622b45dc8aa6963704e41ab8aad019a074c1b7854d0aa214ac2f185f913bb1c8c4ee845a83a704e41ab844103a613323f7c4930135074e09c8357088200240e987ef09a604c473f4a47948e202c6044a479346289c3fb88c311c227dc52d47ef82720d5c22080cd0bc604c455687ef0ad215942aa80330dca28241b0836f16351fbe09c835703a62ab400483570882134c0988cb70a56))) (q (q (ReplayFast.packedGroup 6 0x392c522cd1509a91fbe26684cf1a2a148c02887ef1c951e065228e191d961e0441186a718d6286a623c88b110a1f8c4464913922618025a1c6671ace1332489c01302e2214c3338cf712262bc62218c4700192a0615b88fe922707d4009817110a6199c48984cd1ace3134778491382e200c43278ea491df10146c2401380261802025c04b150213541eb84ce8027004c77781f511de1de46eb48ef80263bbc0b881f50bc610142008d831dca19dc4068813103e256476c8b431de91efe3398dfd02f600340cf80ef048a133a380ccf70c4f09146ab45b7844a248a009c1f502e2180438085e303823bbc328864f10a6189c009817103ea193c32886010e02214c31383950fb6178c33b880d103e18a42db80330b82066c0c8800d088603bc26784d70f8516de2db81270065189e0fa843b00663a046ab83910c4e2bc2380c43510a623ba2dbc6650d2a226c4458677082e204c3fc89590cc617242e582330b6e34b2009c8df11820dfc46b8417116619dc54d881310160244046808f0f36256451387bf073a39c41b180130a6a244c38085cd1c2316c43734dc582e23bc25a1cdc51c222d0c74b4ef58b82066c7634ef39e063d0c0064ef19d4e1b52777cb2b03e93ba60ca800c9dcf365c2e082250c213b960b8802f1cf2365c42986009dc3193c5c54edb8c22089c1934ed58282052c0684ed38216113a768c33f1d9b003469dc4431a753b2609e80329d8b23fc4364ec3833a365c1944ec18b5a227a75fc3d709a9303e34a8c0e9d63296461081471cc13a9e7348ea58c2232b42e0442d8d3e38320d5c42b085a06aa74dc76714153a5e60488e49d03159473fc14b028e148c26a4e7b9742003273cc435099e39842324e7191be2d544594aad877a2ab2736c98510d92e365c688a29ccb159436647db88821f6a72fc0950019396e21088969c8310845ef4e3583fe29da716c24f02fa06fa5efc69b17be2efe34d8bbe9c5724fc714c50d0d553896787889a9c4335cc355440b8816168a534c2b714d130961038182835706ac37342778e0e309413b86e687b309fc1ec4e1384fe0bea707c25105ed3836137875e9517133454584d0855b1dec1564e0783ee0bd2148c291101937d644f8b598d2e2d626edcb951b6b1a6c4404db3910a09bc4384da1886a117a6b8c15f1cc123be6cb8b8f099a0ed44778c209aaf002c6ed4d45876a2c7a3f9c2810fe6355c0194d4189823bb269dc2810fe534c66cb8db492f7342c4bd8e0e9a5329d43594d0d99ba09e4685c2f705ea03ac67ac1ff004533863b38db2999f0c346854cb789ee043c3534cb3827a3206088816283eb07d44524c7f80ea3082264ccb7196507d6450817103ea31fc2e086910992178c640819b0322066410487670d661aac3718767001a110c6b38d29110132060b881f518fe17042648c81154232de116819514ea0ed41044cb3833a1d9c3594c7f98fe2282640cef30d6531fe26485e31dfe3aea63ecdbf0ecd27464298766926300bc2ab835c83eb07d447684c9112605c42f18601162623ac43f8e8d1d8223fc40648dd89ee13d438345b78c4a188c2e089290322066407d8931041107d62db88dd0c6213244478e6d02e2178c1988b99106220bc3f3881f0efe18cc3008b13111e23a4729887b13a218943018a1b181e0f4408181eb0c22185438783bb0eb6197c11881f498f716bc2e448f9886a23e22dbc5b702e22c4c3004c478322170247fc9f311fd16de63e84c90bc631fc6a68e6d0cee0cc440589a30d7a31ec62389ed060a16da152c37f054a2d2263fc4c9110131f626485e31be931564a28ae9001923fe47f89848b6f1e0441882db0b6e1af2607c30504de0b6a569c5b115a52f76600868f11452ee677f86bc971f365c52c426984d23a02579c2ef076e13522c9cccf0d551326264800f0b8218040c881990ece1aac71286b30636008c2c9895f801a24ce14084430ce5164e22089330762164c4af4a77850233d2510ca0b033a1d9a348c44113f91326063869118fa132450bce6917b9132663e8b47077a131425e83b50992285a348c0c70d2211042218b050776132c4a28207135a1844734865e8d23003c06385c113fa1a445828a21076a0eec10381930c2236cc011865f1cd23312348c28101e61fcc4a984d51dc639a41da83bb00461a440194a21801e00344fec3bd06be183c4cfc405168d059e13c80f302ce254a4b2c4411267133c26680eb0762008a437cab911c9214e0cc85c08fe703cc4a981f305ee13546cb866702460f5c29447cb8b8203063e680c1033d1a460a5812100a9199e2808e7a8c4f12242cec097094d148e68a848888270c2c353432988be119403d84a485a706747544269876e003212dc3b7006509160108d4482cf13541eb8cdd13d60bec128820a82730acc13681a90ea103361168328818308b417c400f82e217e40078167019a05c436880c102721aa428487671bfe1b5478586531ac616e42fd8a5104d2002c659820f888200cc07884d4801f04e406085090a0605c44b2800f06aa143c220816706ae13546a1800901ea26fc26b83610bc617ec62a8ed28183059c09c80cd018210d46cb836f001e083c2618244841f03041b7800f086a059c16984d4818305c40b3813907ba135c1b085e31d6a0dcc004844106aa135408b8529041e350c07a89bf0181) (ReplayFast.packedGroup 6 0x34461ee85ba940f211c503884a97c32234503c53717c112ee59685ba807b00f44514471940e2f0a01ec881002611c401e8d11113a225c4528bdb173220c43f389bb10ae17a40d484ba9057227444a8897107e3b9442b403d9cfe220440c84a91d96227444a8897114a2f6c2108331173200f44154e7f9a2211c2640c5a719021342688c0130db615343668259160616ec2de8eb51cfd2f0e2dd85bd1d6a1d5a238c8a308e22272503c5bb0b7a3ad40cc8191041126a675a85ba88e3004c23885e716da3442238c8951352226c050889709da1a541bf8ac9082e179c13985350a7211c43ea88230b0e13cc31281590c462f0a238c4210f4e28a43f387d9150611c42d785b1006e257437585cf0c6a24324d4c89b0026281c25089a9112a225c41f88570842105c0f7c5e703dd281e4408a0711293c062de85bb1df73ad4760cf271cff32b430a4e6d965e0a0a712ce5d0da909de40480131ae639b413b827d161e045c71284cc9cdb133c26a824507ae14a46c48121053a09f4712ce910b7535ce62386d51cee16ea642c2b310ad281e34a80130b760d8444d889709da321450387c2980f3b043ec4bbf8ce62cbe0bd85bc90ab1a5426784d70f8616f441181850ed239b2170c4cf09aa0f5c1e08855165d00f6418882f0c46189427b877f0de21c3c39e875b0eea09cc17087d905b600f409481ad1aa90ab61bf82ac95030ad441f4867887639fc019475d977e20ba13bc0ad053a0a7c70a8276815b011c0898080802702b4009875d14e2004c3ae80ad0dae1ab40b88767045a170242ac009088631ac26a48398dae35cc538475d802602b412080ad002617fc12f8e010d023884784425f8bfe3c242ff81710bc625ac452889d04bb3bfc73a825f0b5a0974418845b17323892310c6dd1c410a5e34d8421145902b6056889c842b17fc25640ad9146004c77d829702e202b421a85ff0ce621b411586810da2220410a8856845710d422f84631b2e01242e081930505085675884d715021702056c0131df608ac2ff82970bc608542a686db06561b3431480ad1122219c460887d06fe0acc0d48c070b9d02b60098efb052e085436d8b03002608ac2a686db0d9a096431485ff02e2178c32780ad006621540a0849d07b502b62ff854d0db61b34327886d04b20cac1a081410b820f6c0c287cd093a18541da84190b4e135c44a873b10b602b441c42159146004c77d82971a9a17fc4368881060a1a541158013113622542768acd1046209c3b48a290fce1f5c20b858702a6215c310883f002e178c3ae86830d020854069475d8d9a18a43ae4efb852e004c2ff8b06845710ec11580129deb10ec26784cd1a2a3af26d8c02f1e2d1efe0de82570c2109763f38db104b90a5e3df8171086a3bd46108673052e170277ac7bf02e236fc6cb4b0396061b42778ceff0c56239a777c43509fe125c22f47bf8f7e228a774c117161d1efe3df8e5496071b3472e87788fb736fc01147bf9606004c0b887bf1c321b6c366864f072a1f6c6fe85c108863ba2772c37f08420ab60d482ac8f7f1efc21d8dc58e0237f23dfcb031b8a193c328801302e217fc1ca87db0b8206543df475d912e0dfc2108ac90eba14d42d7847112ba173a3dfc00d0066110c3df4b0391462c0c72a4e9f8b423a061fa83d30831097e12f88bd0cd213ea581c17112d527f621d89fd1bf921564428e4710aa20f41bf81a914da2c0c2e74b3984f62ce262ac2cb093a01dc0b08e0492d71704348819518a908ae70086810da236143668e811a7a25aa114c22904560a82545c01f00420ed42808b4315153a762468e00855b29b404682b9055a1ee2738c7e51add399e0bb800c945b0dfc5164e01887638042414e59886a13fc24b800f08bd392e004809a9c33124421d89f11c03120468a8d809b631f9c49b475d8eba256449b46fb8df62a0a6c2c6cd1b0a1b42641cc831add361647787789b0313346c084d49acf186c3834a81830a1cee159873a8027004c45044c18ece1304700491399ee3c4c26740fb83261702009c01301f610ec4894013802618024e8c89510da2aac41f4013802603ec0b885e313a2148c54049d1802605c44e84c6b88020f02589cc2113c327843594af18d661704116832095032c4c5404951917a25444254a8191e23a7a489c5e31d39148e26784cd1cce148a3f7c5091cf11e063bc86d08e1300bc00483b701ea1352305c28910d913ae35984cf04ef08b408a802281f71804009817110a617043b38d57033606443598321022a36c426740138c0207d40b8801312261e046238c6b0c522e742f187ef11be224447288b30fc616b426f88c1101a204c405843b11de1c244ac87790c362ae41ba83790912360c27583a1099e182c6a1861d03e203ec13b47ef82e22bc40b889130bc61fbc5404d2d880a10041af800c8fdf07d44898781188e19cc00988ef0ef21fbc5bc4c47805e00b432d47819226004c0fa85e30f02237c472862b0b5a1b343f184df1182204c21d89590b920dd42448e4b0b32124c51984ce9503311c5898677101a204c4ac8a811cb131ae27f8e788f0305c40fa86cd0daa1e046358af188822bc2635c14702e2004c26788530ccd1e0672e89fb0f0219c41a08251128a06440c14781802607d40b8832b12262e742f186730fde311c58987808fdf1fbc2828599161e)) (q (ReplayFast.packedGroup 6 0x1e745a34c658d9224fc63286b296472c8c7764aa5954a1af2208c4110d4d1cc63988a5c9a8b393446b46c99a8a251436446c19dfe1b026aac769192134de18b8e9b1c6a003227dc56b1da10d2633a825f069209e43398945032a13ec2de4cf184f206546124cdb8596334a364c3b51e4e2d1c56186c9075613540798b0499a709e466e8cdf053a067403b802294432884652c5c118f7003c2de43498692225a632c76703fe3bb47718b2389860be2538c5e718c90d261a4889c91a7234c46b43498cea097c1a48a7116463294315889e96472f6c4524a71978e18a4538860f0c223ad40ff8207128d0d2644a867504be0d24418889b18f6228c59188a5197b329472a4a2d8ed231e4516803298f7226c5e388a50a6e1aec33285e719e12d260f9820a8693225451487e70bce226c63d837f16aa2d241a485ce98f70e0463d482d86fe20b2469c61911a632963b48ee119232b9c0194c4b8bde218a5f9c56b067e1b425e6c4ef02ae16025e3c6d70b252b9e19f8a2c8ed31da414080f3189528b607889ad112700b42b58ed1041f0ef410747698ca2081457383bd0c2d188635d8629174111d601680f1099e13541eb8b93048a14a417d81210fe611d41e0800b041511d61de820700190c1e440886d0c4222743b4803d1126225444b855511460e9c2958c8f105e1dfc40f883114521dd433583070b6216bc23a808f0dce1bbc5fd84f509ee1c2a23ac66908ea171c6aa48ed92d63ad45a34769807a14ac44988950ed2225a449c03d0aaa229241cc5ff1375206e34a869b11d91da6210869b0ed11f764d58d3683cb066c51e81e48ebb132412e84fb82e2170212fc25f114109263b384ce83cb07a40f28249037d0a5e75386ce84bf2274440825f09f60a5c3348665112e0e9c44d8a2d11490a5e4368839007a14ac44b8895113638cc451425f913a22043ee84fb007a22543ae886d052e14ac12f825d1cea229460088310fce1fc644f8c7110ad1f7627d88950eba21b412f89ba852f1d7401e852b052d1d763ae86d71c4221b23aec03d0a561d744514769979a068a14bc3a70eba230446b829711d91d7634a889704e61d7227dc8a104ef1da429582770aaa13ec33287dd110a222c4418bf311251f7644e852b0aaa19a433285530b5a229425685ff0b763ad45a38ae5117913ee27d88808ebb10843ee87b716a913ee3b482770aaa14ac44a889708421d7213bc76904ee227444087f10aea16b4142881b0c1213ec45e85ff11cf16f4656861089f71fc414286090cca19a42d685ff1e0213ec47347f18ad615a43f886d70b5a00cc44f86511cd21b3a3f8c8950a56220444b88a3113619a4332828509da1f0c1b288230f4e28a41cb846c84ef227444088950fe209da3aec8a50eba323a13bc8a50c6209da3f8c769112a1fc429588971146226c36b8bc7159131f616689d48fe3220444a8e5b0fe2226a63bc06709de113a603c69f180d2fee3128bfa854b17ac15240f9800e03e2589cc7d1625261e2fb898697370e2c5cd4c718bd23a125b7c42316dd294e5378a529447288c28c86aa942f192436d86cd0abe285c3674c5d855202440478e0a808731c40214c0784e63912580c93f16012fee34a8cda97c310d476147f381e61fca07ccd9d01f11d4615f8750955f100455740af8bee02ba4f7c12113dd2dee0d48d8e804f0a14013486b88ba21aa5b7c6931b712d6e0058d7c952313645484b598aca360a588ca5317f52b9e3288e7a94e317147784a6784de329250dc48b15cd26e64dc8cf6940f1a5450d49fd886a35da444c5091b41219e13d8dc8907b00c46b442e985d2390a0fcc13d03f1209e09e8cd2904b0d5c65e47f184de13b434a8b6f15991da601e88a08c7f18fc0d68e4e8e0314dc5ac452380723aaa238c17b050500f601e80131e01109677d85bc84ef226c44b85371c81097626485bc807b11c401e84951c0100f644e8013007a109413b86dd0a4622942de819b0bce0972291c03d04ee1b742128d4d114a1c0444e8897084a229477f8b991062353444a8e750842301a238c471007a1da421d85228ed300f413b86dd084a1fc43b488928fe3225c212803d04ee1b7473a83a7114a39ac4188a29112a108413987f1140e21223f8c08d18ee226a3b4c889110a391c41e888d0a6e2d6c6934701911622244428e4717c111c6238803d0ece004c31dc19d0b7911c62128277007a1d9c36e801311021c543044277807a1aac01e801304ed109601e80130dae29c413bc50d14e507c67148a72807b00f470c8277007a11c413b81f1059200f431d84250e02237c2f38b7a8e0307c401e863b1caa1096212803c8c771b346c286d11a7a194443341f184ee00f445181f108e31a1470041f18c7600f4009843b095207c438086730b7a11c40bd800c8c7700f47728d8483e307c444a44258e023bd452889fc84ef004c34486e1084a00f4009868d092a10ec6e2827688e310ec028804d0f3a3242212c013095222543b48471114607c644e889b114a2e742768e37104a207441387f113461f5c62e87f7113e14f42d6863b10da22044d18b11085a0ccc212890d0f3e31c40f88a668ed3228c01e8013112a1a3424a8ef509ae3b944408d4d0d2a3b2c3e188230ed239fc4364ee58876004c38086730b7a05ec1418051009a1e741c8899c9cff2a0414580651c61) (q (ReplayFast.packedGroup 6 0x9fc33984c119de176c4fd80f115a133be12c865c95a300f41238a7b04fe19cc260817d05f624fc28687528983361c26086b294f724cc4a1893319de19cc17784d515a200341ad8a7b04b209542f04ad195a20032677c00d088219cc17784d515a20d6c5bf4cbb8bf2177232bc6810196195a5e3cbc719032f940194b7f8bba176412b865c836b17f40da85dc964719340194a7b8cba3a1a2eac5db036e05f42ea803292f71784796817d0ba9259e286893f0ece07fc5914657912a225c44d88a510da20fc29b865685d7259c338897b076a1acc17584d092cf19cc4b386b292af177454785d891db0e3c4b6800c848f00f42fc8247087634bc3398281001a37942ee85d911da2d6c0da8401077a1972123c03d0bf2091c3708b7f0062257c582803d0bf21a244c984a114f60b2c63e8b9312ad2dfe12386e11a7626a601e85f91326128463e8ac30b760db44d44ac3871e24c42de4247807a17e4123895f160a00c40ae8ac314f52c1620083fd0bb12b0e286893f12ad29ee4a984cd0882399c2de495f8bb610142ee4247807a17e4123895f007a17e428689dd8b7626a61b98e8916b5257e4a985bd0b76367474489319cce17723a9c4d116fe0d72123c03d0bf205766fc8d8f12a63674006403d848e05742aa803d0a9a0cfc36d86cd0ea612744b1840107f632043338b370882251452880fa8ea715542a6833d0db61b3434385ff02e206f44b183fb0b42199c3a9894503260f623a9c4011a5e13540798d2c8d5f0fdc2d4415d848e05742a8803d087615444498d51092235a468a87230ccd098e131870a816b02d42d143df87620f7a0ebc02d006225140c881d68ceb0a043a941bf9ba606fc0c88b5d197607a2262c68f1a2d0c1e046883e84ef254c10081f712ca00320aec15d048e19d413b830682bb091c26285030cce057425e8722898b091c357815d0aae131406346af8dba38ac35744c5898a19cc6978ac30502291a262c4410886131c262800d12de316c4d6482b8042251a364c26d1a45166e066858289972774418415d848e224c0638247112605743338d411dda3b8c69783bd1d9905764a98cf70b3605742658b0482bb166c33886c919ee0dcc0ae882b1cd20d1a415c9ad1a1a07cc4a3459b99ee254c109415d848e224c53d815d12be166c19589a91055166e0788d3b013a05442cd8dbb099e24c475a83b10ce20034614cc2905f9257e017802d0cbe2ddc5d0895e978f2ddc0788d3b135a00325bbc02d005e083a0aec24714f626a40ae832b1055057644980f11a7602740a8815d178e19c422082fd03e60034333802302f22ddc6dd4bc7899e19cc2cf8279186126a62ff89a90e2a199a4d4c9a91b7529ee0178247093a057c5e38b5f002e29ec76a814b0596032c4f7808312a6140456a4a7b848e1274017815f07b603c44498d3b02a233bc33881f30cce29ec2d183d3126133be24e8b5f002e133c26a86730a0a3ad413c80830b761a0c0694bc7805e00b432f86c90832168c6b0866691271b742c94349805e11d2123c8930692091c2b2803d178e3bd41228d768f3b10ec3398c7905de1e72449c349048e159401e843b1a5e2f1c2ff88330d8200544498cef006206fc6e986851cca100420288ec99df1594019833d16a21b44547824d19dd224e697802f112635ca6bbc43b1a5e19cc13c819f0b7a05c44a34aab856a2aaa632c3730b7525ae5518b949297383c17d48ed88763af426a46c1887612042418d151aed09766c2800c848f2294360803d0a56376c41882471e121f9c44e88ed12d60972476c6c1048e00f444e8c6516360d2478485630d0a3884476894a84bb09743434c658d82091c01e852b1bb620c478487e718ca25ae0b8896b0fe13196344825d8dc209743f84a31859628c25e6c11f0d652bfe5f1888090670b3451842478d8200f42958c651a96091c44d41e58bfe0b240f242478382229444a8247106a1f5c41987f91dfe227441f8bcd113e179c20b861b14e22bfc10e82330dd9352e2ff8f0098cb0d245b3c49516bf0b345b24b1b8bce17d443046c198ca1b040634b0184160be256bc4d51a96133a204c4cd0812143420e4a218d660f7c49f48e18332170a434cdf511391d461fe84d48d8322541a4843b0ce60a0413f826b144231946d08ad7092a2c0449d8b1b0a56164c0e9868109ae1d9c25f85bd0e3a061419586c110fe238443488510bce1d42360c6c11b7220d42f387d7154e2342580c43b1dea143458086ad0d0216ec748837309aa0d5475e4ad79b420d2421d8673050209fc1358a2118ca2d7c2958b1b1b8a1d9c25f871d15ae092c5b382cf030a1a342f18db910fe238443488510ea306a43a84ad786922b5c6e2c43b0ce60a0413f81d3001936e644e8857113e06a457f4ad79b42005c1a4843b0ce60a0413f8a2116be2c6c295826b18ca14342878767160212fc0418ae303ee0be470280cb06560ac40428ad70d8222920e9c1d30d66360e1d8893e96bf10ec00684810906360c1aa835b012e16ec26684d50a1a143c5808b5f02ca1ab43418e049b430d2421d86730bfe24ec6c78d9d8b761acc1b6893e9b1f1c543b34d8586aa16ea6c1c43b0902120c1ad8d77946613526b4c43b090234542664abf8d461a3c55f8bdc83cf09340f34c65869210ec339828104fe3194364843b001a0ef4561852901d6) (ReplayFast.packedGroup 6 0x10d425ec5bb041f0dbc7754037806e10d425e856512ee36bc1c6838b041e1e5432486731bfe013400683451e051e566c083c115ae007c6a1420f806e15946d7838b071a10d4697820f0692003225ec037086a12f4324820f0f2e15a42b5879500663a2461f86108f2f19246ff81ef13720e3c65485d91cae09547434795897a083c01b84350ce619242b4856b0fc2159c2328efd0092291a107c4350ce634bc3b482811dc200344a6820e897b00dc21a85f90ce612f42dd836f0d9607bc56b8e89128601442ee802d11da3472365c5690ad6250a25ec435006e061e33985f91a5e0a040c3434384f23aa4189822505f508ae1ad85d883df194c7124187947e003201bc4bd0dae228c01b84bd0dae32f2055c49b16bd00de0558e9d03de02ac009849b0d1a0b3425e86db0dae1b2c43688a30562353421a8b1b113a220444d889710ae3b2c1bf84170ce608ac1b083990f2e1e5440f89f313062dec3a58289051635bc01b81870b5e1b9a0f7c0ab1d3a12f436b88a30156004c25e86db086a0054440889b04e6105c0f781e5068621b436a8a810c32227c63c865110aa19cc47c803283df225c41f889d10ae258433481ee86870d0c0a38715171d0d0e72e8435068227ec1a1824b0d0a078c0cc8b8f1b2e3a2a47cc0ef1cd91dae004800b050620420f3c033151e079a1a1ce5d068227ec67140ab897a1b5c36d852b0ad215ac36280ab09361b2c451889b10da220421a841706ca135c22f846106860d5c038876b10d520b603884628d97126c16588f9001e1a32055c4bd0aca14ac36b86db002a2274440883f1136225c45185e7082e0dfc5d587b10f6a28a43cd87d5105a0e641ce858510ae0d8405581e51d8912f636584bd0b2628b453d84bc8d9712f421a86cb0da21b3400986510d0e0d040a384cf15ab115c2dd46cb897a15a42b586cb189a1b3a365c56b097a1b2c69f834094f729ec3668ad18c9e258a53dc56912c526a63fe800c897b10d425e85690da21b342008b371351279e24d8bc0935312f42b48b02897b12f432d8d910d99258644e883f112e258442b44bd886a12f436686cf1cca0cf45378b9d1352126c3458a3713ce0ac46a6886d00ae21ac451845f09ae1c1420849a98a5629bc73e44bd84b21b442b289a90936279c0388687086a19cc21a839502e2117c25e8bd715ee00324f3c687086a003c23149a984b226a227ec43509fa30824d4ca6f0da215942958e7c92f715a4500482d8bd220b24b0c37f03520ae40468c131add19363268ccc92870e3c4ab49338b7a16ec0cf802106e51c2636e86868bab2c141ad895689f7193430b435d89aa133408b8708863700f40e9831b005e15ac19f80f117e637fc2a686d706ba002c13f867305fa10ec0be838f19750d76078833f0ad600b401784fb0dee110413c84cf06ba0914580431b807a17e418d4567801600cc1c7865517450c6e0e9831b0ad200f42ea856700660cf43f986748bab09fc01989630caa17522b3c1d3063615a401e800d1b0a255a2a7c33d14110c6e2a781d3007a1ac418d85f90acd0c6e01e81d30d62001c22180f312a600cc26a865307760eb4592831a8d630cf46b14567807a159c53d80328acf074c01e800d0ace195c6b180328acf194c1c485d88a9f074c01e86db0aaa1534500896085d31d9c5c9425d805a003414086f6848f100c20385d883a7091c01e854f1266074c005827f0ce62c2426389a9005a053c4d6865d071e25ea0e9c933128600f412e89330a9e091c0e980f1029e00342b385f905d1159e4b389e685d309742a781d3007a24cc006802d0cba2dfc2ed835b0372363c09841d3807a091c4998673001a00cc17485791bca2e6c61f81d30e3a0be43b38567127d074e49984bf03a50ba636e85030d6224fc17485678762134a12ec54f048e00f412e8671088210ec2638567135200b40a782fd135a05f432e8b82935300cc10082fd04b20e3c5d14567928a0976697803d0bf2153c123803d04ba1b84339828115a2159c4d44ad18af237944ab49758d1e229237bcb4905f9097601e854f048e155c4ab86570dee1fcc33a825c912712745af47f3849e094c2ed454f848e00f4018854f0806101c2ec85fd0fe6347433947f3806200bc3388945098e340a333c8c310fe2e144284247807a17e4123803d14f61fca123c4c1048e00f43f989450062257c58284cd0cce1c540dc47f3807a17e4568803d0876224c00587f312e92b466978893807a17e43f9803d128a2dfc1a4825c8fe700f42fc88930fe634bc449c03d0bf2091c449803d15a225145bb85d295a3195c5e3434981e60d244a9435d97260d74294c01f17210c6e12285290416048c53b4247863600f412385f9007a29ee5fa895e88eb07ec17d4247848e0c6c4a289330ce62bcc00643499d7e2b5218dc03d0bf2091c1a4827f063600f432b87f308e925d61c78b7e8fe700f421d800b000e2b0a23aca1f08e90d2601e85f9069113062fc803c86930c6c123803d0cae13045bf894501e2287c1a484d506b624ea260c0f116ee003422184c08caf255c4fd89750bb5130650f84cf09aa2e4c1eb83bd0a520034090828112961fca18dc247007a24cc53d800b04fe19cc58484c119de2b442fe8017071e3cb42f080f1029605040be82fb05fe0c6c18b893f01061434268865712f12b46123803d14f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d410986511de5084e21a80c309fe24640194193818600fc10984ff19ee26d403f843504ca004c1898b4301de064a189c0c3086a084c27f8919189a084c21a803f09fe13344da80c312320ed467b8ef284cb00fc10980c309fe10d448c89b50ed232ba109c03f018601fc21a826506820c4c009835d1c02084c0178ad50725084e061803f00fe004c21a8809042600dc01986e51a79084e21a85091226084a1aec34101860c4c03f835d072a10d43ef8dfc86270d0413280c3007e34c4189802104f2342c19f8ee100650e4e67b84cf072205144ce435d807e030c03f843512320eec1ae8507072610745c3434180fe00fc26180c3113a179433b880d103e0d04009843509fa220434a87c309ae077e67b84cd099e0ed407280ef03bd13f626184fd11450d0613280c3125a130c27e80370dca099401f84350da623c41a0867b028e2034267881f09ae2e3227ec07f007e004c06184350a12133c2668213076a039448980c50045130e061803f1a62106c13284c30c9e3242261c037018600fc6988b2b0837142448d43e78a721c4a172c07f007e030c3b480130ca200b401b8e6504261b9214bcf151b2d099601b807f007e030c3b480130ca200b45958213886a14243f7837109d616f20b8c1eb134100fe01b88a102e2159403f889d0a5600fa0b8c0c30ad215ac01b855504261b940b88c4d052d084e28486ab018605c428485550aca14ac03f803704260ed413284a5111205d4359800f023e0b82132c0c300fe14ac2b286c502e2084c1da83bd113a099401fc361007d0996615807100f23bda109c509086a3bf46158361113a00fe44b85eb0cee202c513881312b21e6c1bf8b41084e296c1cc8791007e024433483e71a0d05c63b4894c8187030c03f843502e213fc2668d15143600dc10988a084b7169c24c8cb2825f17ac20b862b101e186c5388ab9124e161c494823306fa04bc486417182e2099421a80c3099a00dc12d86e505ca106c7998e770681106e03f80c305ca0eb600985ba85cb096c01b8265086a030c26684cf01e200cc2008b2a84b7099421a80c3099a01fc12d80130b763c2c596802f06821b52170c0230d6608b42de425b8186099421a84cf099a254c078825b1aca33ac70f82f5127e0eb401942658062030c03f803704ca1b943c086cc84cb00c420d843501861334596802d099e01fc01b8c2b1cf2011c476800d0b8216ec0c886008187030c0b8c509018d030e21a80c31c060dbc03f81711e222efc00640c3886a2be46108565006e155421a845f094a01c4061800d11f219ca109c07f1c39030e03f80c302e2310c1b783711c0633b407581df8046064e00680c5832616f2061c213129a10d46978c210aca00dc2aa845f094a01c40618079018a01fc2b483950ad60cf4006835f076216ec37280230c021b3c0cc8265151e077a109c55507f2159401b84351a5e084c621836f0f89084e21a8c2108be129403888ed001901fe03f821305c2159417284ff09f90b966ff84351232133c7588147001e195a170c6490aca1ac45c589550065084e03f8565086a084c329865505ca1b2c1708af30b76360422b848285c301fc10986530caa0b942b286cb1b2e10d400785d116b2130c6df82e08d9710d433984cd099e3c2c57b80511cf2379465142e5886a19cc6978281001a0dbc2dd85fb148d084e03f82e5006e3994109885516a210d42b284cd099e2c0475881470066003c582421385ca159401b8b2b0a12084a172c565086a0b944da8a1b028a0e341c589730f2a258c5a84213886a159426784cd0d62254c078825b042501fe21a807f0d9613fc2aa89b5123233dc6ff8147071e27ec65446cb80fe1b2c27e807f0f2e1b2c6ff89b90c9210d448c8eb1071e003c2ec46cb80fe10d433986490ad215ac3f086cb163a0e3c796800f0092308227ec6490d9a00dc42a4329968a32a203fc43509fa01fc19484ff15e61332194c329086a19cc03f84fd0f2e00dc4b08af3099a13542858051161e16ec017836f1d121d4468e85dc95e72c1425d432980fe13f43cb8037086a14242668329160a2cb2482c2bd0cf51d46482800c80ff13f43cb8037086a17ec339800f00fe142c28484ff0ea2194c27f8d97086a19cc2e08be103260b8402882828ea300dc4b084350daa2bcc68e8033161e1d442f0407f801e10d433984fd0f2e00dc26684cf00a239e4610845f01ca2bdc00683b1004623e424c8dbf00fd0ca621a84cf065239e40728af0960310d42668031005a2cb473c4af3805e051c56b84d500160d6c61649618caa2caa27ec4fd0d95235632a8ccc8d9716ec1b786ca89fb00dc29585550bc613f426b85090f2e17ec2b4856b0ace10d43398961001a09f4224ca7b11aa23a4447844910f529ee71f880d102a207c3eb8ec7154e235a4b0c36f1ca6258433b880d103e3b1c5f085c092c3203c46b44fd8ad215ac01986550ad215ac2b385550f2e00dc21a867312c20e3c27e8f2c92c310d447c44fd8092014427e48f980120dbc19482828f2f1e5c01b843511f21ac469785fb0ce60a044b0850909fe2cac329800d148f10d433982791a5e0dbc019833f01e21f2a4b0c4350ce60a0435884cf04d232ba47cc5690ad600cc21a8673050200dc2aa856b0ad2159c1fc833d1412003442a836f0dca23b63598d831441215628486e48f2f) (ReplayFast.packedGroup 6 0x1d7c2d985b500ba2ed4154808f0dde1b9c07f8df710ae069c30e87171ace103c29a84ef0afd03fe0b281df034e215a02ec89f04e61a7c33d880b08421d7c2da85b3102a1f5c513880d0efe26ac093832d03f218746b384ef021e2a0c07f805d020a103460341f98e261b9c0478a6283bf227c139869f0cf6202c210875f0b6a16cc513880d13e626ac093816510da215c38d8c330c86298c30d82628357057444041658bf6363c3a980e5007e0b820aec0f5006e06ac195833f02ba077c0b288a083bf287c4a28195194905965dd880b0ee20b4400b849f112e21b45c28a69107e02146e18ce71ca201b40b2415d8bf605720ebc05718e506ae0d58443088219c407a86d50ca6012c561800f006603c4614825c835703d436a86530da2012c697803301e2097426784d504920d5c0c9c6a90b82089417c404b81ea00dc025803d1ac639a402580f5032610ec01b803d005a195418d8d6304aa0ca436680310f2a120c3408656832700c401b804b007a195407a8d6304aa00b418d83828097228407a804b0ca2075c595404b8326075c07a89611dba06ac6e68b2b006218a421d8dd50bca23d44068813103e25646a281df006a012c4ce837510de17243a585af1c21077e0eb80f50062064c0d58dcd12c200b421d8d47165a03d41d641d781ea064c0eb81f90026077a0fcc0f503ae194469f8d6283af227c0fc88f703260f8c0fc81d71026256407a8031002600b444e8ab906ea12ec4a041f987c610ec0c9802d006203d401b8d630caa0954194879515ae120c73084a7179619cc6fe81f90191064e0c980f5067a375a0c9c25f022203d40c986b1067a1da401888f1113619ec4068813102a26ac3fc89590fae0f8c21d8b51069218a4129824d1a5e17c400682490422008418c8da7045e135c0cc86010b760d8457684530cd204be4718067155204bc43143e38356225a12fc0f50d622272124c76712c906ae01b846904920f8c0d5825f0ed2394a0d5c03701ea09241f1841d0356004c1f388a311ea20343ee889a87cf234444588df0f1e1f7443b880d1c7617cc4dd8860835722ac4598883115a08c447a880d103e1d2c0d5853507cd1076124876907c610742f28dd4883b00dc12483e30ed210741188677101a26ac40f8dd511a610b474b88e50892199435380a30c46189408785390a6a24aa224c6771026256407a84490c5224da224c33d0da910b63f18dd4883b09243b4841b806e2d8a1fcc5390f0d0f8e12480f512c1092601b846901ea0f8c08884210492004c12f81df113a220444f88f50d3e16b46ad424987c61da444e8e1b1141077e01680310ca22e047818f151aae3bcc4a28248832709e418b819303be1d9a1f1c469005a00c407a8d630d62195412a838397060ca600485e108820d6c6a342378bf2255a07ac94d0aca225c11b80370a5603d43288329007a04442e2889b17b20dd40e787b1183e1f7211bc0f5065200dc01e823719421b5c451432f8d023702128c5fd0c9908de01b803d0ca215a42b2825504a232a46a78616814713b4406880b102a27b44d58a270fae2c6454181cf18a615fc2c083e3014506ae139869511ea2034405881513da207c3b88a270fae2c64312874b046e0e0c3898091065e11bc0d582ae846f11cc5d58091046e2eb464e4329806e1594194852b01ea1da412f889d112a179433b880b144e2d5444b43df95ea19ea194c8a101ea0ca433d86770bc6193457a43298222159444b80f51016289c328852b039e0dd419440a38256028c56c4341910210b4436431394b6227207ac0f5006e00f432a85690aca17e41ae8bd881eb22842f8889f0aca225c07a8313022214ac33b880b144e20341188421039e314c44082730122023c34f87bd0b6616d4375837b12190c4e19e8279062619ca0ebc5e51139044601b889481eb00dc2b281d701ea387412f40f583ae15ac2b4852b0caa03d426b81110dca1b3c12a86571796178c22441118ad2159401b850f0a1a2b8c1a0811111410d0646a89dc822300dc2b2856b093e14ac2f185fb0cee005c4058a27171103d62b485650ad6159c4a2865503ae00dc29583410dca2e74367832b04aa385c5e585db0bc2178c1c7835b0012134c77e809f01ea044406488a31ca6213444d8a7b103e1a947314341868219542b485650bb20d7674485ba868315a42b2856b0ace25140eb800f15e219cc00f82830012014453f41d7867a075c36280c706821aaa0ebc33d0aca1b3c372834103ae387445043418ece12fc38e43138ce2131c4b4894483af075c19e85690aca0c4c0048675071e093c2ef43138ad215942b5856703ae0cf436786e507f200342ec85d51d1228820ebc0c70ad615a42b283130ace09fc30081d70ce50c4e1fc8945001e369c1ef85d285cb229c5de88ac852f23444558b551171084e10984d484ef1944308426580920032109c3fd06b62b5a0efc33d1c0d064e13b8c608187332c359407f8c56227201fcb3b0d6500de01b84ff00fe00fc1328013018610d40ef8213006f00dc0c98265111e01fc01f8013018610d414b81df09ae365c28488e90b7a06140ce819910f61cec432429781863b84061807f00660b941ca87df052e01fc01f82650026030c0198651170210d477984ce84cb00fc0618d310ed23b8420d8c90842713fc21a80c3007e13341da8cf71232)) (q (ReplayFast.packedGroup 6 0x2dbc3a683eb0751112621987fd101219cc50f800d06de02640b344418d1e18c42f384410a6e19a4572444199e624da216c01d0a4910766b5860e8837228c26e8898881b15040e7440993ee004c10943c185f60bd40a38c5a84270f0410988a687cf20bc74743a7874e22021f1c807116d0f061098b4a876f228c2718894875b15742488482873b1cd405943938bfe0e4c1b8836f073a2cd42de81990322008c039c07300190e7638a8b3c872717fc66b88e116790e0e613889a86fb09fc23a4379891a10cc41b8976808b10cc2318deb008a00241a4c9771afe1212194cd611b950bae24d843910590ba624b8708855f0dd45ec426986f20df4488426396d2233446b84d91165097636e8cd084ab16d43de424b960a0f02124c67106bd09162b980130af107d600981f48427108c21088b684230fec20385a883e310dc21c800c83df01f4165849b1b2a034a0f0c6dd1445071e28b8a74837f37cc24141938bf2257c5c1416b9e0205ac20285d10cbe3454793416b8c1e18441ad8d151d6a17ec2e081790f9a379421f8dfc82cf19c464a41658d8a1b1c0a8412d890212142b6856f009a00340198651100903fe3278649072102662e0819d032a08241eb8022812b16dc6ab405d9bca1222025c0130ac611ec5bf4043825a1cb201bccab1061004e02580130a9a155436d8037007a02ec18d8b0d12f6285c2fc8af30ea61354280844118c9004e4508165009615540098cf902ca004c01b804b0aaa2c2c04a805d0086012c2aa843b16f203d4019814b028e29144ce409580ba3552009c1651dc2059407f80370096155436c8d550026010c21d81671b020ef404288a31102227413985e5013200cc3288b51065627ec125891f10ae025448e8902812b0ac447882bd03c202540c7800c813310ec0258555012e051404c8e3d099e003440684d7103e2b34404886c82cf012c2aa89f1133a166467b83908087228c44b8881112a2274210869504e6179447a880d1016205c40f87bd0ee2289c312815d0c4616bc2d886e7011e2a6c0218a6302cd03fe0b280ff00961b646aa85551bfe26e421d8a8b006e0dcc3248ea681ff012c0b286d91aaa15546ff832b1372192444080ff0cf6202c3b88bb503422e0a0b3c5c702d60aba0b2ce5500ba228a07aced716f102ee32a86cc80bb3114025c05d01ea00dc01e81670c921b346ff80bb0636012c5868d4902ca10ec267848303261a042ed4193848a317c3084165806e017407a803d02ce192418d8dff1372012c0b2838f19521764743817d0c21059e07a805d006e00f418d85f915e6064c21d8673099a13540b38ee8832703d402e8165006e017401e85f9009600cc0b3844108862b0a0b3c03700ba00f405d85f915e603d426684d5048a0394688802282cb00dc18d81ef007905562fe8a84825f3b7c54e40ef86b60e3a05dc03700ba00f436b85f903e1017645080f500ba03bc09780bb01de03d412e805d01ea02ec0778dd7087603d459b8d2f076e012c07a8037001a254c122820b02ce0ba453b40bb81de017407a812f0f3a02ea097c8ef1cba2d4205dc05d01ea10ec077819309022674042804b1a5e059401b8155017602f404a800d04d22c2450f83b70492245426b826b11e2102459b821106c2003c33d8629037e2034409880b163626ac4ac87711d5a21642298aed0cd223c433d88150fae204c4ac87f9163604bc44e4193887610141fe8b3716a105961c686531bf5055601b84a70d8103be07a805d01de012c019815515ce05940c98037094e38020c9cae7087600dc04b899d0726189c1c8416581de03d4131815581ea012c02e80ef04aa055400980371e01055607a804b00ba03bc12a843b006600dc6ff86491372357c28683731d4d03be02e80f5009600cc1098b510cb6017421d80f5006e012c01982eb032603d402e804b087600cc109816508362d443148375071637f456b8d4d1c2e03bc6f281691dba35140aa878f11c9055615b84df082e17c44068813101627cc3fc879b0ee2186c30e87250cc60e641ce8b6106c61bb40e38154842710ec0a58147042626720b2c04b00ba2d4407a865b032610ec019803706521e5456b899d09063b2407780e51bca129c1a4808302ca03221a4c27b16110ca6025805d16a203d432d843b006600dc1c582eb937e16742404255887633840ff831914ee248c73788410019064e0258e6f032603d40258e6f1bad064e07a804b00ba2d4401980f10da210ec26784d51e162b5c0c9824880bb0174450415d8c4a23745fd405d84aa057444b805d006e03d400988951146226c3ee880d0cf623c44dd8af480bb017412a80f504c71924595425f82fa06e212ac89700ba03d40ae803704aa1924009875d0b7a16ec6a688f1030a0d8433d880d135627cc44a8a9509ae1acc17f860a84ab057402e804b11ce003c752415d82ba017407a825504bb193c595425592c60574516805c82bb03d402e815d0b261b1c4b382ea82bb03d40ae805d009600cc1dd896f128a33840ff8612849b038416f41f9832a251202ec05d018d077e112820a80bb017445041ab83360b1c14d405d913e225c02e87e31139057619f86d4824f061465241118c5e2f5202ec8a100ba03fe4788df715e9017608880f5009605740f78033024e19ec40588150ee21f5c0d588971136227c210869f04e6) (ReplayFast.packedGroup 6 0x125441f848d112a004c36b889900ba21b452787ad0ede036c44e8c1f0caa1a2444082b104de2fac4e840db891a017436b86d1164a124444d8495107e22542e280db0ef2258c6a5872481b71714009889910da13642118d3d0ce9012e248889b092a20fc44a89ab0f76012c01e889d1132108c52784d910da113c03b80631102164c1d286d700ba1584295856f0ada227c25884b30066036c118861d07450e9644d84d90f2a229202ec6d700b9012e4d58491113622542e2804b1132108c26c844d06c2307c2dd428384fa37946be404b8096215c248801303a62c2444083a504f61822025c9ab0922226c24a883f050622640258b08850722545278df710d9012e6fb801303a617f43388df91b1e3c04141804b00a2133a1d2c01303a622040e084910c1209f46f28d7d0d0238821d1c3a507451e1e3568b3b0f0d20162a0889680ab015400647ff8d9e053c36647fb822e331417b818104151fbe443888d0d4223222e8c6db0ab61b342e884868fc70f6c00f811d1aa51f865c087348fbf023415c8a8913f22f8a3eec1d10b791c96392874a8f6714b4564479d871637f202ec56100ee01745924797852a0db42e047958a6227fa3c8ccd909611e3e36b8ab08ebf17fc542405d8da209640408d490cb617e43af880915d201723c3c6ab17f21ab23c0c95b129d1db628c89da8a43004c36c85208ac326f435586ad1302048c04c455f8abe15823b4c5bb08ea24cc1c48e888ebf28f435c475d859612744e347518dae1b443678c47080e0912263c4c70d551d3635c8a1e8e971ab43558123004608b41f585828e77185476087cd127e13bc35947358bf23c042de8077127e16ec3598eb509de1d5a396c5fd10651c96355897907ba1d8a2b0c56100651c7600589b68e3716ec2de8ec10f9a209420086108e23257c1ae85dc8e131ae433946cb84f20bea337c2730cde2ed2360c9350c21193e325898a87fb0bd417d8347028e28cc019856d0c9e34f4342848707fa185a35cc43f087a0032067c49b059601ec06746a58f66325a28fc2811a2513be18d851f00ee21b444d831b11320c6c26b851f098e225435286d7114a309c27746a596ce0c6c28f84c70dae2edc26b86a50d721b0445588a7116a310469346c18bfa0c6c28f84c70dae2edc26b889b112e2a9c3ea87a71a691ae618d851f098e1b5c26b8895176e1ae21a3c2fb05ea051c1a346b9912e226c564889c8d4b225418d88990636135c263851f0dae226c5db86a5112e1eec4d5831b09ae131c28f86d704262edc3548077152a0d84452889f0d321d3425880d507423bb42ed89468d6329744d586a58fa62a9a263c31b0a3e27541668895098e01dc26b889910da226c277c83f09de2a9a32aca0312c6280c3688a09175d131e44a852b0636147c03b84d7098e1b343688259067e00cc329864f18fa195434fc4231131195632a89b310da19d4336c845109219b44254675913a226444f85ad04da1a74398466d84da30d232ac86d0c9b297441f44c78636147c03b8383119e236443f8c7d10a2293c3d6876f098e21421c1c31b07051916298889a80e7125c3138461192a01ca321c26d155518d600f8529193e0bda02dc42318d21134684806300b631d22edc2071c25088e2d78c1483cf374c01681e6831b06341118f1c836f06dc5d285da8c5f0e2c23fc4810ab2121423f84808c4f35e46e7460b8b7a16ec0ce89de8bdb01f428a84608bc3091c4ab45d3829e2cca2ccc4290b31173645884e31195170e34d86a11186004c45b45b7913a17b442b446f88de1682261c49909851676644898d191516662a08a2b1911164e34d86a10ae722942b5c013113115a635d82430d7d159e019855f19f1159636d86868ac716f42dd81d108ae0f743fd44738d5616ec1ee8a728873124438440819cba1b3c20386d080ef020413c8d13112e26f436e86d7025e2edc0408077062e229421c889915d2014c4f5832b191226343d74439810226f413c8317087201d455a829d033a1a1459e8460825f02040048007137a1b5c0e9856312a633b463f8d371885020650589bd0dae1b7403b8279062e158c4fa8081167a089414d84730d06170a040c12f02f20894006808102420a743418be70b7502060408023053a0f7434185ba8ac714240e94077862e1ab413c831705960a7403b8cd5063601bc2b1829b02f2089436b8565005a082c006802314160f7401783b30c1e197c59089c68acb09e407b894b068e27aa2b1c279062e36ac5a940f58ab603d21f7ca0d0c8a0fbc2e745558cda19a42f68aa90d72247a0e3c6d913b6071c356454d8d3a1ffa153c80b0ee206a415d881312b217b42e5866b054e0a9651382a48a8726ac54b40df8852150406f846d06a20ea2111c22303c514e62fd81f4894f136421189b081bb26242f2842914b60dfc56f8543094d02262ff825d1e010166137842901ba022402c89c30e221db229acb270b9d143e645854117e113f621486990a822b92277c7d50f4e293a263ca2f0d91130e2898460897f10ac2d987bc8977118c1ee8b34894f023c4ae85cf0b9a18d461e449f8932325223fc47f029a255a069c48d059607bc03d80cf17a2034a23acbd91af61772239c3dd05423b7c22e852088df04740b144539b3e1182106c12304190fae09185c1041b0f741ab820d004500e634980030072))) (q (q (ReplayFast.packedGroup 6 0x1a644ff40db8af61b842fc85bd1cce17741ba8afd0c521a7c42b889f082e036c2fa879881af1864464409b840e1b0204cc05d092a026c04c8bc10dba226a04cc09b0866026421d841f11361b743928cd10fde3534066c8570dea227a04dc0991136171402e8495087a1ae4118809b0d160ac4066855b0da21b3407f87790422101406b40ff8ab634f407f83db01af02e424340cd8d7210ec21f841f1aea21b413688a50c6212b442b888103521bd4552889f065626b44208827022a149c5d385a4813721b421d86db1aea107c35c843d086608c413688a50c6212b442b888103520acc37a8aa5113e0cac4d68841022a14a42cd40998d7208c444d8099183e10e204cc89b10da215c02e8099113a10cc35b84ad056609b421d843f087a1ae433888951132228c4408c1f013616f417f8185158a31ba04dc5f90b7a399c0bc83c115f9026644e88a5092a15942ad86db12fa174450180b907b50176436843300ba026421d841f114a225441f889909b205aa04cc89b0922035c2ff809b0ab2157402e811b0132033208dc09b0ab2157423e8236819b01742f180330a5610cc21d843d0d7219c420f817d019a10ec21f86b906f2377c4d68d93108103360be8201019a060c0c68e7316b903360be8d75030a3ae43fb8139105e1eec06682ff05f603541db84b2819b228c75c83b7157d026e248805d086610ec21f843d0d7219c4066811b059e1a2c36e817d0136121c68a839107ee00bc01884051c5e06f44b781e30306058c1a341e38f9a07ec0c682f7104e03dc3fd85a2831b14a42c1409b8136052c704863519fd046e2ff849101af1ae43468a49059d0336248805d086610ec21f86b90ce209642fc84390d1a0ac416781b301ae046c677865d0fe606dc06682f503d1046e35c84910bf21a3416781b3086619c400a818d056210e421f82590876094413381e302f203341fe81e8819b14a408d80cc84b300bc12c40f581ea08441fd846e857f03d411cc14107b505f60f4883f10da0afc42b416384720bf207ac3db0fc6058a02ec433087610f435c841f064605f423c805d092203d42ad8d8d1a923974749405d88760e9420f86b9087e10cc191817d08f211444b1833f013615b4366840500ba121a228c433064610ec1d2841f0d7205f423c8786874b10ec219841f0d720c8c0be8479086610ec131841f08a20e944118d3d1146258c28b44798dae1b6c363826308f2208c451851717420e9228bc7f50f8511e636d86d708a111de55d8c6e88a321b43d3826303b3193444a417d864610cc21d841f02fa15b43688dd10dae1b6c1d2417d864610cc21d843f087a1ae420f839103b21b4436a86d702fa121c04d8a33188e26b43c581e9912a20fc43689af113105f636d86d7002a1a1434084510cb611dc0f38e6702fa07a4133861500420efa23bc263112a20fc4368857057e09b42de81851361114636d86d70ca20e9645182630749076635c867108ee15bc01984510d9e1a1c3458ba503b20b3a228c55b08660c8c21d856f0a56107c36b86c504c60de422883a59aba0e945a74451909e21f446b86b111650e9633a8e3086f33c0c35c4323864610fc21e82cf0bf2271c2de847912610c8e6fc86b885270b3c4e34259871a026c2434139908a231c45488730272217204cc433087a026436e8c2f0d5a145c191851882d714c43584099886610ec2fc803f113a225444f88990d3a0e9201fc1b5052617e404c803d02d61c9436b86810dba0de40a686b9087a10fc01f8eb50b821f343608611077e197c00f83d7005a096407b89ad15e100fe21e86b90ec62c7c6998a51007d0de668a87630f06183a0a6c481090a05344108b9f0aed05ae04c829300ee158436b86830d0205ac59c86b90ce61204242827d194d026614985f9091a10cc52986730dae0de466b8045100201dc04c43798bf20dbc1bc804d001a060404d86150c2200b45574293836a10e42de84510d3e1234219868d0ce60a4c0bd8265127605d438d469f8b7616f47808eb500ee1d5a228c5bb0b7a0dbc1b683571e0201dc39d41b5872617fc21c81b508a220e42de85bb06da0d5c39d4451872622541c9804b007a1a7c2ff88330726012c01e88390e6a1dbc3ca8451108a1364326479590e61364674476f8e6a17fc21c88331072211c43a845180ca2db422847358bfe10e441988390f5a1dbc39a884717d6190c43a47358726012c01e88991366012c2ff883310720e4c01e886d0cda012c41c84d910da0e4c01e8674836b17fc21c81b5113508c62ff8a48836b17fc419804b0a3e1e2c0da8231072600f45f587348f172a0443647359a9a20fc43684a71131147e2ff8833002a0792118c393112906d62ff851f14920032025c04b0a3e06d46fc800c836b012c32a8077072617fc21c883300160e2c2ec81b50e6a08c232ac6d70ca91cd639a836d105508c6118865d005e1e2a025c5ff0726012c5ec81b512da1ae47808794809717fc21c889b072617fc41985bd030a066c025838d15fa00540f382b11a9a3c044e88765134622546a68629107e21b444f84a70ad6036a025c3930bfe0e2c2de8df9001a10e42eb81d113aa2d943f086d70a3e012c4528881105e315c5cc47958c52227c11884810bfe10e444d8393009620bc02e80da84632ec458b40db914a2a34747853103a6226202ec4911136) (ReplayFast.packedGroup 6 0x36320aac6db00a6264c0aa88db1862071c71c415580a61b6c4c980131132225c74c883f06fe10a43f4402f8abe00cc0178238824b215c44c8897113e10a476740bb8da6397415f40898fe22272029c089024a02ec02984910db617e40aa8e5d06b9049604485f90db6341405d8053093a39741678657024a05040c9856302fd064e52a8418811302ec4408491092e127436d8013032622dc453884304c221c415a8c0d1182378404442618922064c05d849d1086125c4538013116e014c19586b708121b6c23c88810b8622ec3af885b002217bc15c81a90e7e19bc3b987770b6226ac37c826100b5022605d8053092e1b6c36680810ef20224129419383262272129c5610e49064e1bf84910d6e125c204849d032629b441f419380a6124424b86b70812127419586db0f721dec41f8b8503261d7c43640bb8176097445140bb83a602ec35b8491092e102424e82530fd61edc6d4847d1a71094e0e980bb09223a620f7c8ad115e179c17240538922125c24e86db002606dc26882ad01761b3c3688c470abe162412981ef04f20bf417a811501ee001c029867283df1adc20486d10a5607bc3da895907c61aac76c43e38d6e10240f787b113561edc75180131a7213843368a5f09c60f8c6b688c8846f1304018802d046d13065fb8710855b0ab40db8e5488fb186456e884a80b7138c02d42ad910206dc35b8491092e1024009847d055a130476c88e5119a1f9427ac2730a99130636d84c089c321e42d68cc8855b11f436d84c111bd05560aa82ac846f0d7411b44d1892206dc6d484910db62304260cde10da111f636d8a090abe1b4223cc1e1118102ee36d80bb0a9e157a238c4e916e511be214890888a327ec2ef4275954628ea12ac27504a9110e2a58d0e887f10fc0a28006887f3a840a280f6871b122c1c6848087fb0adc1368338813f03cc04f43fb89363462130c26103990fc62fc8f00878317e45b643a5893a28da1cec54913ad0de62f4894f0cd62aa21b3c3750b9d0c8e26c87b28187126c50e888902ea030c63d431f8cd6171c155428d851a1fba189c42315dd0bae1d98034859b0c7c0ca81f08577018c3d240d389ea0f3c069428d802639d2138c27100be0a32156ca3d1af90a0e03a807085031b5c367427d83e219ca133c39d089d04b6009812c83df11a40f7425980261a4204ec43d013901ce0f8807284a31ae4782424b887a18ba076c6490c1d01d621b8c94801b01d400640e781ce0032041c0ed001901b6036800c80e301c4006406f80de0032029c05300190136026800c808f011c0064035806a0032004c009010503de00480f6800f001c07b4247876e2262115c42309c20d9c57642119526137445142038d76323c759420180ae31a20fcc8990846225204ecbb10901013e027809c83df296c71140738a2a01ca0f4ca290626225a0f1c83f0572215a0e9c6db036e0cfc19e8566836f1b6c36886cf0ca2157a0c9c89d112e20fc156885683071ff4408800c82ff168c34285a682ef206c40c889082d700cc10184fa827f10844f240d388422bac33d40a39016028c4d1856881230aec409880b054e25643b88a2716f635bc04886690cd62b4c1f88b710e2d033e1bf84290b5a1534738409f80f60b2c24d801703de2b04067813f02d6034c04f827d06e22a7c51c829e81a710cc0698ab082d7033c165849b158204fc1758df1013d053629283d70c1e267c0a64143932631f42fc849b146a1da45fa871081a70b2c24a8ce501a6167c560412f80160e2c23a4125829e195a089c3930dc22722079c49b059a30da025c27b05050126025876701e6012401e85f90c7503ce0258503009200f400981d31e1217f46c740519876227a025c04b0886012401e867300a2134c2678c431871012e024803d01e6004c0e985f90096164417086b30b7a19cc0fc8b3a8097012401e85f901e6004c0e9804b025e002c092824712be0904268817f1cce044c08a82a11e110496024803d01e604bc2fc8125165e2c22092c013009203cc01e812f001605ac2fc804b03a6049426687530ce2039401981b7032a3c22092c0f3009200f4097800b02d617e40bb801303a604e429582450aea04c40a180e5162e107c0928193074e229444a80571cce319c35f41778016012401e85f90026045426885bd0aea05dc58b819282d700f42fc8eb7158504be2fc800d128a134c09884cd022a178412386ad071605aa025c049007a17e4025812f128a134c09884cd022a091c356816b8dba0912097c5f9149103ce024803d002604bc07983d5187104be02484c081e703cc115824a81e7100432e8c6b005a1752061c11f045a0a641904049818629bc36e85090026227c452889b009221ac7018175166a1a0444b8d2710621f9c74c8509086a0dbc1b889b705c219cc0bf80e981d20032024c0c314de10d44448c2b0d0216fc5898673009211c2061c509025e05ac36e81e301e6060c4448c2b0936030a0c1c5090305078e284818319ad06360c1845e81e7142400380f2827304e4009817c83070dc46d3417d913e1a5c45240f3886a004c079828112a62c542ba85791abe1bda0b5ca6f063502ee3688a01017639ba09cc139113d058e36b811a82731a7444c411b9b4a1aaa07fc86d04da033206dc433112a10f421f843b0866026436b80db1132229444e84d90a62)) (q (ReplayFast.packedGroup 6 0xa42f9867b10261e6c1a6834a82c3207c4f9801300760b7c0938985043e1a5418286a703920f44387874900520d4c64c41278d2a0c1435384d70d460b0c123883f09320584093889685bf0a7c4504251869e1ef20b8c4d7050e173201dc619103e1a5400982df118a2dd414f83050d4e2ecc35182631192094415b881f0d2a0c1435383d10efe27cc1378985051623fc10f803b06e20dbc38382810e6e05c2128c013103e1a5418286a705be23145ba829f17661a8c131844707a21dfc4f9826f0f7a0adc4c2828b11fe09441a783610e1e1c2c3ad8727153217d420b84a300d50b7e009829f103e1a5418286a717661a8c13182b7060a207c34a86a709d2111c1e8877f13e609bc4c2828b030a087c387870b0eb61c9c1cd87bd069e05bc47f85bd06c2178c33c88130f360b7c0358eab00220d7406c42df8efe305c30382de873712bc60e816d14cd0d761a9835c85bf036416f434f843e3774014429f853e207c34a83050d4622941a786a7005e106c44d429f853e0e6c24b89f307b60ac45b284ac87b70a144c281850b7a17fc53c42b5856a2b2c0d14025804a03821cdc81f0d461a5418286a7053e0b5c44d841b0c32007444f4377856a01aa1b3cc391df6329214fc367007a171416b8c1f0c320a7c44f4367903e1a8c1238acc86bb17dc1cd434d869a31b21a7c0131149079e207852f0afd07563388cfd0d71074635685c10d560fac52841a184d624020bac4ff01e2155c52c40b3820e042c059409580160a0200ecca5012a007421a80130ce605ec132817508c61b840ea401d891a00746528ec1077602541c7849b11020ed421a80130342079c45284ad10da06740ca81d083cf06440cc81d1804603a45c741a1994a3b041dd8095002615d465686110cbe17e468285dd1bfa0744167401d893600544408ca51d820ed41dd843500261b8434286810a121324275867305c21acc2ba826b02f62fbc00e8611033e18a40f381a1114a1e2c1d38db6867b249435d41779aea0c6c0bb43279102353441d431d83c60c2e1d382cd90ae22745ed8be8855f10dc230845f00f224f20dbc07b036d0a7e2128c38828f051c00342818c22185420083be81af0f04226407f98ae01fc01788a480ff18a403f829f059a0a046e6862900fe0b34009829f0502035c44c889b0836064c54987d514520abc23640d78c5201fc14f82cd0502004c6e6842901ae2332140cb250502053c122840317b10b962148896859b315c452429f818e01fc62b829f0c52229415f86d7164a0a043ff8a0308f6114215fc6d70d0d0ab604280d500a90a7e2fc807f80fe227a130c491087a3544242855d1c9504be2fc812e84a30c2c10f8a40847319c422f41d5801e1a1a022c48d0bf201120dbc155033a2654231829d06de36f20aac155053d064e29685370ae5049e13785f10cee20344f9881f088e2b3430c86250c46064c08684e9051e049c44c419384de164c33b880b144e204c3cd880d0efe27cc383870b0eaa1c9c3a381d500d606dc21581931815075613785930cee20344f9828b051e0b040c2818b194a05bc44c81d38852302a035c06b0002148a0dbc26f0b260b0c4e182890dce06140b78ca508de22620c9c377069e2764052839a82ff1a6431b8545134905862198ce511e104960b08b3d063a04920b0c17f02c227820bfc2cd08ca05861b88d28824b2cf40ce81250542055647e8dbc824b2cf40ce845d0b8103d62968bcf190d033e26e841281971b34367833d176102ee68c8d2504a1014e2488009146e0b2c029843319ca01ec2cf8e0480a7002451885e3092228dc36e82cb005e2d7c3ae8c55002e02ec45288a31caa032c02980cf032a06742dc8e5f00460ecc1af837518b23a3c41887e7113a29f42e740cf8012124451b86dd0eba315401e80bb005e0e9c45288a31caa033c16580cb053617046de8eb5120e0d547938d510ab2197a067c2ff064e06742e082271d6a184c31482470989032e338843d0d72065414d8e150b0502ee3ae8491146e1b7401780c704f219cc35c8195040e2e845d286c10cbd02e62718b4e801300242488b5f087215ec04c802f160e12f45e180c6801312445af80170af6026400486dd0d06014c04285f90af60264339826b10da00bc45285e317b6307c42b81a905660aac05d87770a5625641b38d5080a7165424140098bf212445af80170af60264017868b0562014c4f88483075a121429585591a2a283c1c8800b017200240b0858d01ee17044a387cd045a1ad45838eed05f2228c75c88691aba0cac30c883104da218c46d8775129d002601780cb0b56048400485131af21c8c58340b990561062029c4910d1615ec04c80b900a614ac1ed85a907ee3542029c86d005e12445af85f9010a1a2c029825d056209b445280bb97ba20c43ba82ab14fa2272029cb07005f15ec36d80530d1602ec1d2802f0132270405c80f4805f033c440802f0272014c2b285ff0026049460f40cf8db609740aa8053132637b412e815501761b6c1d28de702aa225c029802f027215942ff85e30026033c42e837f08520752067c15504ba225c0098619119a09b40674155913e00be36d805303a606dc0408e69005d03d62ad84810d5e0f6a05dc0530db602ec0e981b71cba39a42af82be8177014c36d899302aa156c0bf80bb188e03d20bfc0530db6) (q (ReplayFast.packedGroup 6 0x227c03f888110da09bc0178899107e229434d830503f22254032805906020c0c10a84390052225c1588541066a16cc2da83431346289c3c686c3011608f419983a286871e8c3b28bfc866b15045ef421590da00bc10a88a4860b1b743e742e9910221b412f883f005e229417f8059112a08541744059910221b401788a50d361b7421186c90eca268c51383410b5a16cc2da889d183e341421c82b1112e01642a08c490dd632e436142758dba1ab459d898f0e95097e36e849d005e2f041d288a519a22a82126c89f113a215c139824c84b309d45f14245848a1302022c4330ce624ec1b785f9091a0964022424f849e097a16fc7110b760dbc1228bf685bb002c1c48dfa85a310f450f42c384f633f2160c5f90c922f645c0841c852f017c0338920852335ac1c884050c1d0a3e1c38b4c81f703ec02b84550b821acc0c282ff052219e207cc51b167a142449f80f906f9051628d8b3d0a1207f404a40d1827a05140684281974209f2133c6371219098e19b846a829b0d6c1314045886617e450f8eeb00ea0dbc0a6812114960112131c387168d041e52981068137026c35c4249849224ea128c279040e09f2093c49b0596049a126c78118e1083e01787510dae083c3bc87fe834b0694373424783e211920d7c433035d06de010842c824f01ec09381b6848b00c4016894284773be4703420f848a00cc76b86d081f7119c2318b3d01f607c20fac5130d65055603d82c7033605520bac14b03e1053e24189ef0dd1052e0d9871c828301f43ed41319d821702062c0bd016e118a007c4351dd6003c4918aad03fe365a007c36f0016031400780f1005a1bdc13c85bb0a721f2a062c0f1005a10d469780c51b2e2e3c09880c908ca3bac1d883bd0046082c08f8bd2819310d410740c5886a083c21a8d2f01e203140f982790b7617fc3e540c580262294078832b029e0d1452c85bb0bf236c4773813909962ee2007c247001e16ec0fa8435029e03c45c78247001e16ec29c846314b208ec0a5814102ea093406484a4801f03c40a78b8f029610d4007836f1276031402a424d937e19cc1c5893a848f03c40a78a59171e08ec22c845d0b76091c29c801705a23b52123c43501e229642858d191dd508ee2838343033a337c559845d0a7216fa10cc7bb103e098c30c86a7096612c4312862302020d441f48c0284270ecc30741c9914a2edc60088311452084c44b88350fae3cfc14b81c9039b136454941c994b6231a094c871085221ca083cb110bfe094a02dc1a900220ae43d3874f0fce072c0e686330432016a031c2b9104620c431286a7173204a4083806304cd066658d889d0c62084c44b889910ae15040d4837f0a69065e44d8193112d063e58f83d70129062e1bf8af5012219f20b8cd79050d05be3278b2282db007c1404161887e1212094c6a70c460c3a093c86703e1043e00582088207043c6cd40a38d1e028a073c5590aba00ca071c6cd0d9e39a45d84083840e07fc04180e30766008a070c33d06363a3a06cc5fd0c92004c2ec8b811ad603b2058c32b1bfd029e4518693113101ce073802280d701ac690818f03e101ae03d8d21032e372a020c38b04c100ee2de863b0b763b041ea8eb5167a34a2014c6dd0d11009e2dd85bd06e206440cc80730045009601d829f0efe27cc40f8695060a09bc35386190c4a0f440128447008212a4274802716520a3c02b89290de21c3c394875b00d60b0c05388eb176605c445f8429005632e42ce402780821dfc40f83050076186434a86250d4e0f44274870f0eb602c4257874904de1ef40148027114901060128447103e1a54182803b0d4e0f4431289f3050a010406c81c1058218240e4857b09f103660208129103e1a5418286a70c4a18643bf80e080830b5c142881f053e00ec34a83050d4e009422383d10c4a18643bf89f304de232c75785390b7a0614594828f021a1bc438787290eb60dda012c81f053e040c01d88b102ba1d5439b8695199e23ac06c83050d4e1dfc4f9826f004e0104147844b00be00943de812705b9040e06c881f00761a5431283050c321a9c3bf812902c222d401380e18082040c53380b102da32c43ac4041903e1a5418286a707a2189430c877f04de1bc4387834f0e7a1d243ad87bd031602c402080e082c304a440f8695060a1a9c1e886250c321dfc4f9826f199e057438787370eaa1d24058802505160b040c5800101c305b43a24025903e1a5466783050d4e1dfc137844b00be1ef40708133004904a640f8695060a00ec35383d10c4a18643bf89f304de0a14594828f05860434378870f0e7a1ca43ad806b0896017c3de80251d1a049e199833502520932012cc0f140e009409440d9903e1a54182829f00761a9c1e886250c321dfc4f9826f095231bc27485cd116a1bc4387870b0e521d6c01380d916520a3c161806a81b3207c34a83050d4e13a41e8877f04de0e6c128403b903e1a5418286a300261a9c123881f0d2a0c1435389f3002600ec16f812703920f444c2821f0e1e1d6c3bf861901b202c634a830504de0b74533823b0161036634a881f13e6004c01d82df024e261410f83050d4e072413783d1088e15ec27c84af0f7a05bc06c830513e6207c009803b05be049c34a8985043e1a9c0e4877f04de0f4437887290e1e1d6c14584470c3201ac4e181610e92) (ReplayFast.packedGroup 6 0x97c40882ed05c6090444c832b019e263c0b18bb7114a1a6435f882f0f761acc26b861507420b9425840cf84be204417686151146097c40882ed03e2092c120889906560ecc1ab83b912c6229406782391006135c1d088990d2603f443881290a821e4464440fd9872018a067c8a511461a4c16b84970936065c0b3889b0c2213744368629112e033c07e425f83e23baa12ec8a304af00644364251891a12ea125c241143e07c412885db031e06f2123c92f18b50906007801318b610d458e8eea81fb14c42148699197e20d43e084b109661f5c28785810afe03f45e483c7191908de00f8b4e8463117c1fd846483330664229421f8f2e36f210cc6b305fe1c7a0f0c6b30c2207fc59e4105820a0a2a0ecc3370c8d01ce039860e81f3147407c41cf908226b40a48115000d07162038db10aed06f666e83710b82065414c824683770a8414e82c3033607c46604199855e01c2030c37100c1020e1368bec80e708140ff808300660ebc41e80728303198c10f83cd12510016002874282ef16c4377416f8cf6202c34789e501a624aa0b4c27f1849059e411881d0eea268c35f866682b7003c556893b0f120bf458a8205006504de69586d50c220bb421986110c1e3a9c0c08d1506de013424440818102083a098c46108be01e41b882e0815f056c057412f858a3142077c6511761011613689e88033018c44e86a30032229400988991136106c022801f112a226c24680ee808b1a8c031889b00322294009841b1132227402280ef832e1a9444b4045825a0064452806301de0112096c2b105662d9442b40ef803e225472a809986e20dbc21980130ce60a440964045803e2254219826d0026226434986a31136106c142845f08c606dc02b8947082234bc38240198d46007c44a889d00c6226c35b86e10882225c4e485ff003222040228e5480c7026442b82b3113a06a4136802f114a016c24b868f050a1a8c5ed84ad154a220419580631caa035c0f8827d1dd6059c1b785151af217040ff80c10c2236c407b40d7840e21042948094819323ec775409980b6009e2ff802680c70324777405b803e225202ccb0501dd007e02c805b0bf220e451e801f00961c2200fc897003e00bc02c805b0eba111c351883903c605dc452842100c6226418d813311020e9c62b8b99106220bc1398775103e1f6457f895102ba16d42d9808f0dcd018e02c805b0bf220e451e809908e9016e02c84471072007c01788a5007a2c6c02d80530331016e223803d1132138c21186a300b220e4142801f005e05dc4528857107e22745ed801100b6018a04cc01f005e111c02c8a3d0d4620e40bb88a50846138c67d80e10c522bf40dc80311d1230e202cce55025e016400f849100a61e2c2bd80990262226427186a3088e00bc0bb88a501ae38dc6a683a709b504be00f8059092204bc5b282310bfe15ec04c824b08fe04dc2eb8e5502de35641d6412f80b2007c24880530526016400f80530af6026409888990d46111c0178177114a0c9c06b8c5702d2151c2a2812f104620c46378d5d177208841868337196904be00f857b00b2026401788a50d46111c0bb81311132014c19380d718ae108c58d8d5d04da04ba0b4cb1b0fee078441840d7805e3bac0a6826080b304c444c80d700b2225a06bc01f005e229444980d680b304c402c8899003e00bc45284fd113904de2fc87dd179504c6223831b003e2204099802f114a01fc1f386a3053e385a06bc86d107e138c37f8896813b06ec0de82571741007e0e7809d0482147c0e780d71caa04dc295809d0482111c35181691e02007c35c86731b7a04c42448481092a1a0452b85d30da104c668a83550261007e005819504f620242c1801f1c2a1964165829a82d31d3410387bf19e104de0b480a1013a04dc13c80d71136073c0098899088e395411b867305fe1ae40ea80ad0bb505a641f809d026e09e406b81cf0026226444d8cdb05a2395400f8eeb046e1ae417f8841040e051c17d41379136035c009889909da2a9c34984230faa1f4c3d387bb089a39542588361074204c204ec86d0432073c06b80131132226c0e280a1092a2d7c642826d0d26108c27681d90f862dd406786231caa215c49484170e8204dc226844f06c20d8c14b85c102d216c43e686b91906184477583750ca2027209bc1a904da1e8c4d587710fa6253c68d8587026e05620ecc26d0d26108c27688230f4e1f642d785b11a12189414b844e838b086406b80131132226c3c5826d038a097441141c5888e1a4c21184ed16ea20fc0ec8623082e179c39884a70f5206141a7879b038a170212ec0d700262264211889b09da111c3d381d88433090444e41cf912e065c06b801311321a4c211889b09da111c3518aa70faa1f4c5148219039d036606c8e548483035c009823d8582395211bc4ed08ee2a9a10ac1cf072e2a4206bc44701ae226472a8133842a00f206bc89b09da229406b85311881035e44d88a50a621a8c06b8bdd1149035e44d8133084613b406b4133914a14c421186a3088e05dc27687a30f4e1e3441186a7044212cc08084b107961afc35d856902660fb4495421586360d9a097cac70c3204bc46d41e18d4618646ea884b025f016c431408b825e28f435c8dfc8053228c12e8029114501662fc8236805309040f0889904be09d403f889f05d2))))) (q (q (q (ReplayFast.packedGroup 6 0x11a404c86e102850266004801d07e20122045c013114a01fc0c980091102068c4188a2908d2007403f81930f5d0206452807f0012220415882cb060e096200ec0810012009c00e8049018d020604f8307113201fc6438a290faa0494108407f804e226a031c5f90115014e36b8041804e00243c34029801222042c98895007a226429884d913fd009e014801f004e2252017c009110209cc6638be31836225a013c027005e010444c402f892e00bc4528009110210d472c84ad10da17b43054041801222040148695005e229403188970866014c1d381e3059a12b40208dfd10d9018e42b8009110215042148a79024e1f7c41f400f80c6003c03f80c70726215a03fc8bd1c7201de00486d70101003e0078063912e013e0048433091a0264695880108c617040bd84490ed60992007c02f0012003c451804f0ea23974107404f80fe227c0e086d7091a284c2198b1b0352002444082731c9e1fb43bd81250556021459880c8801f36a402785ef001d013e02787e518e2227a027c009110200946ae86190175003e15c8011113e01fc0d48009110209cc72787ed0dfa1dec0e582ab030a021447e80c8801301dc02780090032228a004c0630012013c00780491132225c0cb889f113a10a4508406380ee013c031802880ef003c44f886d00ee38e2060c17903bd02ee093884a815708dc45140098156002418d8899009e003c09c801700ee227444a842301fd02ae004805d836a005e02d88a28013003c219848d0176002c1b78801019e049c05585bb002e002402e8049023619cc36b86830b8209ac45280d501a20d1406040d5809e003c09c886d001603dc0e180c1010a0cac5dc88310eea04b4154405d824e017445140cf891a02ec219836f08c6200450f8d1881931234219834880bb095c027c05d009e17e461c836f048a02ee49d8d2a810f225c56d883e80bb013c043843300b9021e02785fd02ea01760c3804f912a007c451802900ba1b5c263805d112a007c45186d70caa01dc027405d914a225400f802906362264007889b018a14c4620845a809f050c1678d04801f003c027805b0051013e02788a3003e003c44a404f801e0c6c44c805d019e229434c80c9009e02ec06b86b309de021c06a40d780ba013c35c8eeb127e0ecc567867281ab1ae460086bb17ca18a477581b91bc5033e36b80cb15a203bc36840bb8a56033c05d88a4819f003c1c140c9801e0c6c062889880bb003c18d889900ba031644a84d91135021e41a87d7154e226a02ec00f0636021c02e86d7113a2ffc076405d801e0c6c44c88a50d32021c0278895112e22745f280c50f6220bc20680e106ea18a402e40c593560f0454a4087801e0c6c04340bb964a1b5c56886d0810f021c04ac6d7020d021e2e28899114a1a640e4405d9d0e1762027c00f0636081c44c818f0d561b5c4528645001e0c6c44c8207031e1aac36b88a50d322c7c1d08d2f0d822e84222841f00ee188441787bb097203544d68e690cbe017439680da801f025409486290176003c20f8435113207c44d680d5009e021c0b188a50c0a2c7c34c833d07420f244174087812a003c0f8843501ae025400781f1108210d406781bc809f025400781f1135a10d44208115000e04f406781cf092e263c2d180d719ba0f4c58f400f9dd6013c04a881105e618541ab800f198a021a007c04f10220bcc30a835707660e84697800f04f203540628231113202ec094862909ae14940b188a5176e1a6425a8cd90d75013e04a8eeb102234bc02780c9023a118c23280fd092e046207ec0fd023504761b5814700450466007881104f2115c0db8946819334bc04a8eeb001e013c40882791a32126c062811901920be430a897f06ae117a007c00f1245046608d82af01fb1aa45ab8b3c819307fc011836b128d0316408802904f221b40c38062809f02540948eeb1a5e02ec062811f024201e408c82f902b6013c102860d06de02540948eeb102202ec1248801080a125c1ca80330c9203f2062c09502523bac06283570c1a331423240c59dd6204413c80c502c603b412e40c5817602540948eeb0192126c02784971a5e185400788111e4e15c4062836f08c9031622b811d049205444b840bb886602ec7758433091a0dbc40040bb88663bac2198d2f0176008c12880c5025220441b583b304f2335c124828f1e4e27f468c8d79071600cc04b897701de0712062c04710220ecc49c40bb886634bc246809503fe031422f8b350176051e49d83571dd9031604a8433091a051c18c81ff004205840f9893b1dda248c106835b0a4a12142408261018a162c3454161812a10cc2468a6b028f07fc17a82f912763bb4491835b02c104a65d081f10c2207fc140893b0252123430789070766200401141298c220a0417982e7127609e404a8ba1001e08140ff81f10c1e241c1d9835b0772008c0198801092e126c02781e1025215c40a8811d02321192094c8a30d9e1a042ec825681fb15c40a8400f840a07fc0078d311b2e00cc1ff8b150f8a0bcc68040bb9022011c17e4095812a0bbc13e809505de20441788d2f086a05b40a34095848202ec1038095163e2e8473486c107aa258c61c865e819f081c0c740bb849609040f8825f10220bb4067848d068a091c30b835706b60ee466b880108c636bc24280bb12c615dc2c58828819f) (ReplayFast.packedGroup 6 0xde0768649006d044e05381bf0312044c07f83d51bd106fe053846108ca163c1ea810683771a6429889a48373008c59e8bcd08c106de0618614836b031c307416b81862d1a0a4c187018608240898107029205aa0d9c20504ed06b631981ad0b5e1bba0d6c6330b9617240d6826881cf124c073419184c61aec1f286bc82d306440d9816882f73c9c58f80330176036c08340c981923bb458f817a832718e413341878c96061a0c7c60f0186008a073c0e7037d04fe4d1813f167e24320c3c0c90c1d05ee06a80bb0192036408341718c4e01e40b8417589ae3014068412781fa03fa005c00b07161ae41af40d5819e0354011411781a2282a02ec6d90d5a1db411680210b8201741b940179be20dbc6de8433091e37c467283dd024e3b7c08b8195002d05b614e82a10336012a02ec359166100c608d856b0a3a017428d86a903e23bac01888fd06de258c08e87cd05f2289407b81490da9037e35586ad01be24fa0b3cd1b0c86024a0b2c5fb0e29058e2198c1082c30104355415b89ae113202ac0fd00a902b614e829b015a03020a8c0ab0ce5053630e8d66801b23f400640c18d96252c0604147820e3064089414398862cb43c980fe812f093c6544085810a025c1558dc7148504f620b8a190956161a09cc5ad0c7a266a04dc6b90136258c420413389161204775807506b63bb46bc412f939e31ba06ec80b0b5e289c4c180dc825b164c706408b8a5a022a094c38b0299028e29b80a281230dfc048401997420062018c653006101ce2ac8072824f12a429240078952001a07bc4a901ed047625483c2823312a41df411389a62262083c4cd113103fe267889881fb1e2444c40e981d2226207cc507113103ce285889881cb039444c40eb81d62262078c0f111310386284889881bf143444c40db8aae226206cc5531131035e2a8889881ab141444c40d18a062262067c5011131033627f889881930eec44c40c7877a2262061c3b5113102ee4a28898815710ec44c40a7886a226204fc6a300262dd204cc6a300261a9a04ac69901bd022e26c821481070adc041403989c600e200bc6b9002d02062fb812e80ff0b14526403180620b7203bc5f7133101ce219838c80db10dc24f405d84fe03e202dc4d51131005e72f8016801300240dd405980123a0a029c0091bad013e0048da28097002416a404980121b7a020c0090dc500fe00486e4807b0024300403780b21762017c1d3112d00ae00488a08053002415e88a0804f325c44b401f89ba226a00ec6650b96172431981ad150d006603986108027004c053401780da015200acdd91bf5004e00989751145003e00488a517b6227445088a3006e2e5a004c07f082e003c44b8017107e023400a8027032e21b40048881056a22940098899003e00bc3e88c86802f003c44b801510da005c03f8009110200744528a3b105e00944518019112a030c01484fd1131006603f800f112e00244408027003a229451d88350fae0054436882f082e065c2c286410efe20c451483a70142353400c8421082a0fe40158bc515b20c040f682da803b004c00b8015003a00be03f800f082e009c0cb801510da002444088a308360d9200ec6d713ce010200cc0090b26220200bc01d0032003c00b85f905bd005e44e80150b8a09742e280168033016c451801d002600ba00bc013001e009c04a8076801f005401380091102003c00b8608801f003c02e4017801e005c009802f001f009c007889d00320e4c2fe88a301b2044a00cc00f113a00740098019047a228a00cc01d001e2adc44e400f802a21b42348027001222042e2800f0032228c1c98608805f0054029402981e6227200fc0091102004c44c86d7070a228a00ec0091102009c3048015805e0054055802f003a00f444c801f00fe227444a8029064622943c78896805f049c00fc839007e228c00f8015003a009c004888116c60124370804b13960ac4017404b807e012400e80811145012600e889d007e228c00e801f002a2d8c451807f0026226426e800f03261a9201fc015027200740048881009209cc01f807708d2227400781f9019900fe004888103c6005400e802f874e093200ac04b002a013c00e803d002e002444088990d42009c01f81e504a61b5c5db802e8103009c0cb800911021a54017404f8096013c00a801d03c9013e0048881009e36b436b88a50d36012c00e831c809f013c04088a300fe004c44c84dd004e065c00e889d0d4a003a040c04f01021d7c045404f8102002444088a30d2a00744e582b10592013c18588a48103009c04086e08117228c0138197003a00244408695009600be4528009074e078c4b5802e8103007403f8027002622640278897032e084421481e90fa9018e0b2892e8097049c0258013004e025400b404b824e2254004888100fe0074452812702661a6c44c8531040620d43eb8c22803b020400e81b500c5007600e88970bf2228c00f804b0592273444a404b802e10cc02586728103225c00ec01d002e11a400e8027011617e4250868d057e0202045c4690286007401384690596022c44c807f0326002444086d7114a0e9c0d185990b3a20d41ba80850fae02640a9809f017611144dd8d7c8177022c44c86d7114a00241d3859906ea19cc6de89bb16b5027e2fe832e813316142c084d90b2d022e009808b004e)) (q (ReplayFast.packedGroup 6 0x23c6da86bd0d7e18a45ed852b0c1e184475a85c1044a05e428c80770d6632240418896811f137c40589a300ea1a6464486bd006a225a03ccbe5174237ec35c81291dd500d63148ba10c22358428c80790d65006603a832b0c0618a4318863703262e8430780191ac21e7c75a89e30a3217042dd86b3033e24fc2fd83c5042622ec01a8094810b036c01940838e122b8414a819e80f30b9c3844077836a063c05d80e901fd01d606480d100ea05ec061893e8063227c01888a480eb0344359406d89ca0aea018c02b0be200c43168eba806300c401540518156041a018c89f114a17c40288031000a225426f880b13462a34295806d00b2137c40689ab1016268c5468545084630ec09d862d10261fe430d877113e61a5c436826d0106095460b890d0e2e1c4c377894900be09c4272828b0302086c383406d81a202ac3598a6b01fd0146031805109bd018e002889480a301444064031805622942f880310cee202c4d18188806305f444f8897000a19dc40589a301a21acc17f8031112a1dc4406839d08422a3461d813b13e60164436826d0106095425f828b121a017c3754031805600142f886770062203445a805193560132018c677022e202c4d1880d13560014018804d941614640ba819d03ad00c64578c9b114d00be05d8126800b001401540158366192401b895517420052002c12500a20164036856b113621b433d880b144e001444e8c971b3e00bc44f808f110202c444b8673082e17ac40a87d70ee2204c3cd880d13e61dac01886b304320bfc1b0828b073e0e6402b81af107e02a4052813d063e04b2018ca53082e135c0a2880f0b0e013474a852b02a6018c09b402f80a2226c03680050ad6049443680590cf6202c44e84170bd620543eb881312b21fe440689f30b5a00bc4408341086210bc3158927027a29c430d821d046600c40a681a50dd900c61378303020900be002889d024a01b4436805100b2226c33d881312b217ac09c856b1016289c64b88971b3e20543eb87f9082e18ac4938ab914e2186c10e8375046601d426b880f0b0e14ac2998481121a123c4948157107d0016092806d10da014402c889b0cf620543eb880b0ee2204c3cd880d13e627b42b585c5000a192401b8611016a11a4219867303d622046a6876b005e025c42b807916c20cb45b881a70e310016028889b00da105c2f885c5024a21b402c867b102a1f5c405877110261e6c3fc880d13e615ac44f8031110209bc0028469086619cc0178857022201e40d08361073201dc1ba883f010a271203cc4170be20bfc18186b309ae203c0f385870a660b6456c402f8bf605942de8b3d030a242c3594005913619ec406826f182e1a742f888150fae202c5138897032e00bc6438641000a2862018c89f00da049402c8079086600c203cc06d0be215ac34e812500a2016444d867b102a1f5c4058a27112e065c2138c870c82286403c802f000b16d40024079824a01e2058c86d0ad609ac1378d2b1116325c6d9409793e61dfc0d08371016100de324861101da00dc48785fb012d02c62b586a10c9203b4308811903d60ffc05882da816b2e846b081f1167a01d2047c86d00ea023c01e84bc811f15ac59e851b03fe3bb442986c106de0462043cae1189d00c643686731dd609ac1b7821915c200c2038c5fb029501b60288125114a01b444085931136016433d880b13460da4070807080eb1acc49f837100e901e6136886c800b04ac44b80870142023c002815880eb09b410c407180a20582036c0510082046a028c51313b60142030c6a11101014601580510932144c092806108d210cc0d7807900e21acc07d8b3b0642089c03686150d82046420c80d70b4635c407f4071914a014424c851300e20e9c092806102c606bc219805902620dc42f18afb051a10cc24c8b95177214ac0398419016a120a038c51300a20184219849903190186452851300a2126403a8061074e049402c8071014e362c6cf4071824a144c3598b3b00da126402c84c3037201c40fe86110c52265c74740618d66049402c818d127e0dc42f8806081f7144c24c8d9f1a5e066203ac0510932144c452812500b201d4098818d0bc6050c57d818880eb016405389970311018607d886c80a300ac28980510226018421982170916117c359807506e2047c01182270c2a1b0408c40618226014428986b3114a0bfc09280590cf6202c4d1880d0efe051c49f80610229051e34c8d4d074e3a3c64486291986221208ac0590cf6202c51389a3101a1eec49f81c90396225c1e282d70d32180c2148cbf0a82110c3148243032618843cf809505d6183a089c051024a016428981130866085c245805708be0dc40fa82ff023e24fc6a6828d074e0b842f18e3d026a202c43f89a3091610cc5dc845b00e614ac0a74113824a016433d880b1346051a028c12500b2144c053867b1016268c02886b3022622946da8b951d1e14ac31480ff0c220454113832080a3049402c867b101607d408983a71346014445241138a2624fc0898a64839719fc4058a2702fe230c1bd853f16d5021e44d867b1016289c04341c99912225a0a1c0a70286118208ec11d0ad507160e28a27010e226a08ec11d07fe100471241c5901624120a3c1891149050e05381470286117a0e1c33f01ed06fe62b8abd1135062644f8c9b112d) (ReplayFast.packedGroup 6 0x22444b405f8866017c2ad813280bf00fc02f406380c600aa03fc08b197e14ac05380cd020e03fc740825b0b41018e452805900fe15ec4368067010e22745ed8895011a240c13682a701a6018c058408d80b2227444a85e502020232043c08700b2227444b8bdb001e240c409880b12b20a92043c07f09160164033886d00fe012444e8bdb0bca02a4089852b019a3a7c043407f8056226c452805910da019c04d81c100fe227204dc8a500b221b4095880d1016207c4d18625015a226c04f853d07e6029203fc67b101a207c312809f024d001605580cd091600146978124803b033c06180c902f5004633d88150e66203440f85f30c4a004400e80b301320424086807e803b202c4d181110022188c05789291016268c40986f9032624345cb809b003902be33d88150e66152c05741138cf22034405881f13461dc431281170232020c06f41018cf205fc406880b103e268c3b8812d0232020c48640af8f92044a032c065015e1f1a002c0d7019a001414340f18c4a027c052c0a51969037e0bf8cb481bb1894096862303260472044c5e501e2037433e40038cf2202c4d181d9121a1e7c38b881312b218cc60e86230ff220343dd8619025213a406d8101035a022400183a88163240c312880b1346204c3fc8128811b02342f28631015204ec481880d103e189440589a3102625643fc862301620cdc48b81290352037a096c6250c4602c4494412b9532240c43041298bca18c41f9811c808718fc09c8042824f19ec40589a310261fe42f28631011a188c19b811c80ef138c6318076824b0a0c0d7411d92521bb408e86628247137445540f18bd603c2048c8db117a312c048886282430bfc6378894823f298404c4091812219f2051c0a3112d032e07980228083010444f404389ba010c30f405f9a7a032c4b180ef00a5004e009805e823b004c0c8411b802604fa08cc01304c5005e0098a148003000400b4117802611c208ac0011b99044e0098e26801f0004007411180260e72082c013196d03ee0098bec81e3004c23740e18026077206fc01307dd036e00989d281a300041db40538002014a063c0011b1103160098620816b000476d40b18026333a056c00117b902a600989a4814b004c29d409b802608d204bc0130671025600989908127004c3de408f80262812046c013134d022e00986ba809300040244089802612da01fc001007d021e05380cd020d020e00983fc8103061c64040778026108c02f407388420fcc02e40678002228a031c013061a13dc033841080c3004c18689d3021a04d202ec0130cf6202c51389a3088605ba017c107018e00ba009c001002501160468c8a803b08fc040400b88462df2002c073091610cc0a7400180560014005800110da0164030857b0cf620344d5856b112a108c062844d06c220543eb81e718c6293c02e889d1016289c3b889f30d4609b42e081850512010c00e88810d4204b4111808b0b621bac022401d8cf620342b5842305ae26ac63b8a4f102a1f5c4058a270ee2204c4ac801d008a1e14188401d84da1794649808b1b320e0462e833b0039018602e800b000221b402c856b000a225444d889d08461b6466886ad0bca018444082ff0cfa09bc40687bd135627cc52081850b82276c1b0815a80bb0014000856b001621b402c805d0cf620344d58063084620543eb880b0ee2226c0628a4f18c6113413681cd03ce0d8403b889f0d3a095460b86eb008a010e29980430b010116395890d0126011203bc00b0002192404385c080bb000436c8cd10016001402e405f844605dc3de403b84f2012c056400b805600042b580050016006403184230106017c01d85e300ee1364576836100f3170403ac19b0079017e18b809b143d006632480ed1bee18441278ca906b63ad400c890e8017137c02f800b000215ac031880d113e108c44084f51139017e00580010ad6018c211805f062e09e4479867b0f4a204c02b895918e6066c044400b8106018c02f800b1356203403c400b80ea00042b58423089a0d843be87091b7a002c08e83d7043e1aca041c00100be071c03b8197101d01e66fb83de80ef00040e3889a80eb0004002831704f226f43398a0b0e120754090877d07ba148202fc05f000215ac00280c480bf071c000404d930e01a2020c89b112e1c0444e4001805601340008041114a00142b086ad08e61aac02c81230bc6017c314889b0376037c190822d03a1017e35586ad02461844307822712f2008a026c02b009a15f44528c571d1d01360008041114a037c2f881be806b03c406d80fe806302ac06b8480800300ac00088a4803336f43be8708800300c403b83a7006201d4002889509be202c4d1869900321aec2a280770276108c4098959101a27cc2f883370e2e000444e81ad006a0d8457787ab09ae017c505886c806b001444a85c10b76061401e819b00b209c44364001806201dc002889509be202c4d180750d32006435d813b0a8a0cdc386872f121a1bcc65f88970a5617c411584230ee2204c3fc880d13e626ac2e2804d00f22f9402c886d0c9609b40198c0b00022bbc7978f3d09ae24a441f821d0926057c20540018c060d841b185c10e420614000817302cd0066002889500ea108c34c82d700ee137c4058a27134620343dd8639006a225c221801880ef001426f880b1346))) (q (q (ReplayFast.packedGroup 6 0xdb475a806f163e04bc457401f892602042b580d70092007c06780d50112029403c823b011e0d1c05b81fb090e17041aa806e803f02ac06b8493010200dc07f80350b4a168407583d307ea02240528023006602fc03c81f7013e08ba000c5f1000200fc57a8679101a1eec00f802f00b2036c11088950846188c30c801a805f004c000808102a215ac452801f007e00f200fc5f100f6004c040801f01c20bfc054827c803f007c03d8013005e03e4079808f00f2008a017c0a700f60204230846501620dbc04380a9017a015200bc081014e19ca000c001002e00bc02c800b00822bd41ef880d103e1eec04c86230c32189444a801b81421e94085801b0e161e84393803900d1010600b80c8805f005c000856b114a00bc01ec3df0077010c44a402f8ad60004452801300ba018c05285f1013619dc05d880b0b8201041ea8b1e802f000400980af15ea19ec405802f0be2005c42f803b11a1005e01e867b1016289c40687bb103e01ec009808109ba026417f8a3f015207c444b8c87055a005a017c56b114a014c020400181962bd4000802f00b2004c16b867b112a047c4068423044226ac227844d02160f3c04a402f819a00bc72a40cd819616da017c013019602ac04e809715ea15ac45280010cf22034409880b135625644d180ad0a5600bc26b80e104422254070801305ae215c44e86230aaa3b4c04a40cb80020326009808100ba02cc03180a505fe024c2f880e10b82186475a836d18122c7c0374001815e01ec00081af007a03cc051403b831622e2002c03b000903060608004818f1df400240b582da0012000c001000902ce0d58004816306f4002400980120012057c155000902a61618004804b009408140a599a60012035c06b000901be03780048147182c002409f8452001204dca1f0009025e6788004812b009418740939a3e0012047cea90009013e0278004811b2ce4002408b804a366a044ccdd0009021e54f8004810b337c002408393d6001203ec07d000901ee03d8004810309e40024069804a01a203fc315000901e60ce800480ef065400240638336001202ec2c70009014e0028279013a33c40c14051800a124c03d8df1086605c41b882d28083268c020404d800a033405387028087028c44d403781ae0142009c013006e00a2006c00d000900de0098af500ce00140aa819b112a17c400280370ad6138c00982b101c219dc17f880d054626ac100403780262bd40028df700ed009e06c80848027019c0098027006e01d44068019009900de0028013004e37dc0298e54804f229403a80431caa009c03a880b1346203440f89ab00c615ec4528e8f0c4a18e44408037112a041402e4063800a01d440589a3114a0e9c7478629036a226c6de808f02a2225a013c0270be219e4452804389ce2202013ce55074e22940028013014e37dc01381870be2018c33c836f101636f44d18151172e376c1c786290a56184412785df0b72013c0218227018e03fa026c005004a15ac3dd881f1356188c6f78df704e617c405c809904420c2430c8863115e2fec385842318d2150c192872701262bb401c818506c6013203ac5f10cf10136377817300990176210805c80630014055879d092600c200cc0190009014e07686490c22014c127890f1951018e00280a71b7e0504065846480b3138c0914053800a10cc40486111352093c6f14043800a06d46de860f018618440218023016a07f402382a0808706d40728f0301d100fe6fb8004804f029c01080f90291004e03385f100ee15ac3118679101a1eec40f802709c6108c6378619113a0884440805902ba09cc3858325002600e43d24027912a009c03b856b007e2274440889704e6022201fc005091610cc2f68e5508920012013c067000a01dc2b5889b09ba010c013819b0b820d841898894804f01dc2b5889b004e010c33d8e5510161dc44098959113a00fc2db885700c6038c31480ef06f20cac029406389ba19ec41f88150fae202c5138897112a03d437d4043800a01dc2b584dd0be219e440a87d7154e065c6958dbd147e01d447e402780ce001403b80790be200f433c880b144e22740138a3d008618ec10485bb07aa018a013c0050ad60004013889a80f3001403b856b0be219e440689ab0336055403c85c0808701dc2b58679101a207c44e88150fae202c3b8881312b2220444d84f30086227a03cc36109e22252021c273008501de1d3800e80bf0014219848b0bda017a032c371000a01e430540639d6a043c1b9406187e605ba02fc03d0c15016627b8309013100de198827313461dc40d180fb012a025c48b4025850a0016015886d00ce17c403180590cf220340128881000a044c30c88a5002a227a002c0590cf2203440f8005112a04b43a0802511022054399880b0ee2268c40987f904da0184031856b114a0464041811b01ba03c4486889711360f84055861900ca227c41f8be501cd001602c8679101a009444080050226229402f8e55006e018a02fc05f1ca9001602c80630cf220340128881103e202c3b889a30ad6029c02488a50232020c078889b000a033401a889700fe020462b406380560164031886d0ad6019c44e85e5120609b4311880d00c21894385808700ee2252043c067113a0164481880d00c621b40128619113e220402f806310da016444e826d0ad6) (ReplayFast.packedGroup 5 0xdc4063401181121444058400f8026000c000804b004215ac04080b5009e01f403b800f0182070c023400f8ad6020417a82f70416011c01680f6801700040098081001e02d403e80650146008c03c81ff004208bc0ed800a801f022403f80648013000c00980811a5600542b5400380ce000c00080288007005c00480030c3219e4406881f0002004c16b884b115e188c007400380121ce4001803f0012006c30c80011096004445e401b802610cc04d4017802e002439c40178006004c0408151007e002408a80170c3200460088862802f00240008e3080130024452400f98de007c04540098cf2000c00b800f0011005e00780010026005c01f804b011a008405d803b003a0354044802301d6006a00bc0170025003e009800101021c24695816900960232001ce55114a19e440589a3002602040018673001e2014056400f810202ec04b8207013a06c40db8089068d000e00780030cf2202c4d180ad0a8e000444a883f0c4a046400f80de8007003c33c880b134602b42a285470a622f6c44d889d0c4a000c0e0805e801f19e440589a3002602ac056852b004e0094195800e804f030c0b58b1f00b60eac07e40258112020404182f501d633d2010c02100f2021200fc42300d9006e040894b004e03fa00ac0010389002e040804e8013202c5138001114a20fc02288968003019c2f8802f0016007c00080130c32188c3128025002a10a401f8af50cf2203440f87bb001200cc00c88af0172006a019caf5005e004c00f800b002a10a431286230c3222d4068801b803631ba004c07b0012008403c808e801302040048d790161005608a801511850096012802f003e0004009808100f601ac57a86791016268c0c488970a8232fc062862903e20ca2012c623005e007c00982d701a2225c44a80e10a821984012403181021924140402f8ad62294000804d005e2bd41ef88950c4a20344d5880b1346207c018810500e500c600f8896805f00fc005c5f1003e00bc0188af507be20343dd80330016034430c86230c4a036c00d8031112900ce018802f07be2bd42b5862510ae229400f880d1356202c4d1881f015a00cc44b81050a9610840304033914e22b43b082a6806300bc00f801315ea18640298090805f007c009808100ba02bc03180a50126170402b836106da3ad433b806f101a204c58f89ab12b239240f7401f803e00040098051007e2bd403a880d0f7617c401886250c461864068803301b5007e01785b70026000400f80510c4618640178af50cf220343dd80d101b60884019c8950846006a017c0130002007c028808100ba018c05980a501260bfc2f885c10c32)) (q (ReplayFast.packedGroup 2 0x19a004c0b90131001e0038013000615ac00080811c7a20344d58009016a015c63488948013000c0008e3d101a207c00381210ad5001e00480130006002c000856b0102004405a800f00fa018c00b833f001a001c1be8014802f002c0098001001200440078063010202d403e82f51c5a00341ec80158046) (q (ReplayFast.packedGroup 1 0x203440f800905fe00fc002400d8016000c00c80068017000c0098081000e19cc000856b1a5607c403880311752003c17f80db002213747264007800e) (ReplayFast.packedGroup 0 0xac2f880670006004c00380010ad6002c00680290cfa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h96 h100 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,(R u71 Z2000 71),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R Z469 u66 66),(R (R Z4077 u32 32) u96 96),(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1261 121),(R Z2217 u123 123),Z3095⟩,⟨(R u6 Z641 6),Z1486,Z2357,Z3351⟩,⟨(R u65 Z835 65),Z1760,(R (R Z2458 u44 44) u64 64),Z3593⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u54 (R u6 Z1077 6) 54),(R u57 Z2067 57),(R u54 Z2762 54)⟩,⟨⟨Z527,(R (R Z4099 u32 32) u96 96),Z527,Z527⟩,(R Z1320 u122 122),(R Z2271 u100 100),(R u57 Z3124 57)⟩,⟨(R u70 Z677 70),(R Z1528 u96 96),Z2377,Z3410⟩,⟨Z898,Z1852,Z2482,Z3670⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4021,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),(R u121 Z2107 121),Z2820⟩,⟨⟨Z566,Z4130,Z566,Z566⟩,Z1390,Z2307,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z720 71),(R (R Z1581 u91 91) u96 96),Z2394,Z3470⟩,⟨Z951,(R Z1901 u69 69),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),Z3739⟩⟩,⟨⟨⟨Z433,Z4042,Z433,Z433⟩,(R u56 Z1176 56),(R Z2166 u122 122),(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨(R Z602 u5 5),Z4157,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1454,Z2334,(R (R Z3314 u96 96) u120 120)⟩,⟨Z778,Z1693,Z2418,Z3546⟩,⟨Z999,Z1958,(R (R Z2646 u113 113) u123 123),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z2005,Z2713⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,(R Z1291 u58 58),(R Z2222 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z648 6),Z1491,Z2361,Z3373⟩,⟨Z856,Z1784,Z2462,Z3610⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3879,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),(R u57 Z2076 57),Z2806⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,(R (R u27 Z1345 27) u59 59),Z2276,Z3200⟩,⟨(R u7 Z688 7),(R Z1533 u96 96),Z2381,Z3417⟩,⟨(R u27 Z907 27),(R Z1875 u5 5),Z2486,Z3712⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4026,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1142 71),Z2122,Z2843⟩,⟨⟨Z574,Z4135,Z574,Z574⟩,Z1416,Z2317,Z3247⟩,⟨(R u71 Z727 71),Z1640,Z2399,Z3495⟩,⟨Z973,(R u6 Z1912 6),(R Z2615 u59 59),Z3749⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4047,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z613,Z4165,Z613,Z613⟩,Z1460,Z2339,Z3318⟩,⟨Z792,(R (R Z1718 u2 2) u50 50),Z2422,Z3566⟩,⟨Z1003,(R u7 Z1971 7),(R u56 Z2654 56),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3861,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1057,(R u36 Z2022 36),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u27 Z493 27),Z4088,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1295 u58 58),Z2255,(R u57 Z3110 57)⟩,⟨(R u70 Z661 70),(R Z1505 u32 32),Z2366,Z3380⟩,⟨(R u114 Z875 114),(R (R Z1795 u67 67) u100 100),Z2468,Z3645⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3883,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,(R u57 Z2083 57),(R u56 Z2811 56)⟩,⟨⟨(R Z552 u44 44),Z4120,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1375,Z2297,(R (R Z3208 u118 118) u125 125)⟩,⟨(R u7 Z697 7),(R u27 Z1547 27),Z2385,Z3434⟩,⟨Z925,Z1883,(R u57 Z2503 57),Z3718⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4031,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1150 71),(R (R Z2141 u44 44) u58 58),Z2847⟩,⟨⟨Z578,Z4141,Z578,Z578⟩,(R (R Z1423 u91 91) u96 96),(R Z2326 u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨Z735,(R u1 Z1653 1),Z2409,Z3512⟩,⟨Z979,(R u54 (R u6 Z1925 6) 54),Z2626,Z3758⟩⟩,⟨⟨⟨Z451,Z4053,Z451,Z451⟩,(R u57 Z1226 57),(R (R Z2194 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨Z622,Z1468,Z2343,Z3323⟩,⟨(R u1 Z804 1),(R u114 Z1736 114),Z2429,Z3572⟩,⟨Z1022,(R u7 Z1977 7),(R u56 (R u36 Z2664 36) 56),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3866,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),(R (R (R Z2060 u72 72) u100 100) u120 120),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨Z513,(R (R Z4093 u32 32) u96 96),Z513,Z513⟩,Z1312,Z2262,(R u57 Z3117 57)⟩,⟨(R u70 Z670 70),Z1516,Z2371,Z3386⟩,⟨(R u114 Z884 114),(R (R u36 Z1820 36) u44 44),Z2473,Z3654⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4015,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R u121 Z2100 121),(R u56 Z2815 56)⟩,⟨⟨Z559,Z4124,Z559,Z559⟩,(R u27 Z1383 27),Z2302,Z3231⟩,⟨(R u7 Z704 7),(R u27 Z1553 27),Z2389,Z3443⟩,⟨(R (R Z945 u67 67) u91 91),Z1890,(R u114 Z2583 114),Z3724⟩⟩,⟨⟨⟨Z424,Z4037,Z424,Z424⟩,(R u71 Z1156 71),Z2156,(R Z2854 u120 120)⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1431,Z2330,Z3293⟩,⟨(R (R Z760 u8 8) u32 32),(R u65 Z1675 65),Z2413,Z3521⟩,⟨Z992,(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123),Z3763⟩⟩,⟨⟨⟨Z460,Z4058,Z460,Z460⟩,(R u121 Z1249 121),Z2198,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R Z631 u69 69),(R Z1478 u125 125),Z2351,Z3335⟩,⟨(R u65 Z824 65),(R u36 Z1749 36),Z2433,Z3578⟩,⟨Z1034,(R u71 Z1993 71),(R u114 Z2675 114),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,(R u71 Z2002 71),Z2700⟩,⟨⟨(R Z472 u66 66),Z4079,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1263 u91 91),(R Z2219 u123 123),Z3096⟩,⟨(R u6 Z642 6),Z1487,Z2358,Z3355⟩,⟨(R Z840 u113 113),Z1763,(R Z2459 u64 64),Z3596⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3876,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1086 70),(R u57 Z2070 57),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨Z528,(R (R Z4100 u32 32) u96 96),Z528,Z528⟩,(R Z1321 u122 122),(R Z2273 u100 100),Z3158⟩,⟨(R u70 Z679 70),(R Z1529 u96 96),Z2378,Z3412⟩,⟨(R u27 Z900 27),Z1860,Z2483,Z3707⟩⟩,⟨⟨⟨Z391,Z4022,Z391,Z391⟩,(R u7 Z1130 7),(R u121 Z2109 121),Z2821⟩,⟨⟨Z568,Z4131,Z568,Z568⟩,Z1391,Z2311,(R Z3237 u59 59)⟩,⟨(R u71 Z721 71),(R (R Z1582 u91 91) u96 96),Z2395,Z3472⟩,⟨Z952,(R Z1902 u69 69),(R (R (R u114 Z2593 114) u118 118) u122 122),Z3742⟩⟩,⟨⟨⟨Z434,Z4043,Z434,Z434⟩,(R (R Z1184 u8 8) u32 32),(R Z2167 u122 122),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,Z1455,Z2335,(R (R Z3315 u96 96) u120 120)⟩,⟨(R (R Z786 u72 72) u96 96),(R u36 Z1695 36),Z2419,Z3550⟩,⟨Z1000,(R u7 Z1965 7),Z2647,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),Z2011,Z2726⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,(R Z1292 u58 58),Z2250,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u6 Z650 6),Z1499,Z2362,Z3375⟩,⟨(R (R Z868 u2 2) u50 50),Z1786,Z2464,Z3613⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3880,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1097 70),(R u57 Z2078 57),(R u56 Z2807 56)⟩,⟨⟨Z544,Z4115,Z544,Z544⟩,(R (R u27 Z1346 27) u59 59),Z2277,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z691 7),Z1534,Z2382,Z3424⟩,⟨(R u27 Z913 27),Z1879,Z2487,Z3713⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4027,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z2124,Z2844⟩,⟨⟨Z575,Z4137,Z575,Z575⟩,Z1417,Z2320,Z3257⟩,⟨(R u71 Z729 71),(R u1 Z1644 1),Z2401,Z3501⟩,⟨Z975,(R u54 (R u6 Z1915 6) 54),(R Z2616 u59 59),Z3754⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4049,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1216,Z2188,(R u57 Z2927 57)⟩,⟨⟨Z616,Z4166,Z616,Z616⟩,Z1462,Z2340,Z3319⟩,⟨(R u1 Z795 1),Z1724,Z2424,Z3568⟩,⟨Z1004,(R u7 Z1973 7),(R u36 Z2655 36),Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3862,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),(R u56 (R u36 Z2023 36) 56),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z496 u3 3),Z4089,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1297,Z2256,(R u57 Z3111 57)⟩,⟨(R u70 Z664 70),Z1512,Z2367,Z3382⟩,⟨(R u114 Z878 114),(R (R Z1796 u67 67) u100 100),Z2469,Z3651⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3884,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),(R u121 Z2093 121),(R u56 Z2812 56)⟩,⟨⟨(R Z553 u44 44),Z4121,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1377 27),Z2299,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z700 7),Z1549,Z2386,Z3437⟩,⟨Z928,Z1884,(R u57 Z2505 57),Z3719⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4032,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1152 71),(R (R Z2143 u44 44) u58 58),Z2849⟩,⟨⟨Z579,Z4142,Z579,Z579⟩,(R (R Z1424 u91 91) u96 96),(R Z2327 u125 125),(R Z3261 u125 125)⟩,⟨Z739,(R u1 Z1656 1),Z2410,Z3515⟩,⟨Z981,(R u70 Z1935 70),Z2627,Z3759⟩⟩,⟨⟨⟨Z454,Z4054,Z454,Z454⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2195 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨Z625,Z1471,Z2345,Z3328⟩,⟨(R u1 Z808 1),(R (R Z1741 u66 66) u100 100),Z2430,Z3574⟩,⟨(R Z1025 u5 5),(R u7 Z1978 7),(R u56 Z2665 56),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3868,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1071 6),(R (R (R Z2062 u72 72) u100 100) u120 120),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z4094 u32 32) u96 96),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1317 u122 122),Z2265,(R u57 Z3118 57)⟩,⟨(R u70 Z673 70),Z1517,Z2372,Z3388⟩,⟨(R u114 Z886 114),(R (R u36 Z1823 36) u44 44),Z2474,Z3656⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4016,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),(R u121 Z2102 121),Z2817⟩,⟨⟨Z562,Z4126,Z562,Z562⟩,(R u27 Z1384 27),Z2303,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u7 Z706 7),(R Z1558 u32 32),Z2390,Z3445⟩,⟨(R (R Z948 u67 67) u91 91),Z1892,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3733⟩⟩,⟨⟨⟨Z425,Z4038,Z425,Z425⟩,Z1158,Z2158,(R Z2855 u120 120)⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,Z1450,Z2331,Z3296⟩,⟨(R (R Z763 u8 8) u32 32),(R u65 Z1679 65),Z2414,Z3524⟩,⟨Z995,(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123),Z3767⟩⟩,⟨⟨⟨Z463,Z4060,Z463,Z463⟩,(R u121 Z1251 121),Z2201,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z633,(R Z1479 u125 125),Z2353,Z3337⟩,⟨(R u65 Z826 65),(R u36 Z1751 36),Z2435,Z3579⟩,⟨Z1035,(R u71 Z1994 71),(R u114 Z2677 114),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3840,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1045,(R u71 Z2003 71),(R u54 Z2704 54)⟩,⟨⟨Z474,Z4080,Z474,Z474⟩,Z1269,(R Z2220 u123 123),Z3097⟩,⟨(R u6 Z644 6),Z1488,Z2359,Z3357⟩,⟨Z845,(R Z1772 u3 3),(R (R Z2460 u44 44) u64 64),Z3599⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3877,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),(R u57 Z2072 57),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨Z529,(R (R Z4101 u32 32) u96 96),Z529,Z529⟩,(R u27 Z1339 27),(R Z2274 u100 100),(R u54 Z3178 54)⟩,⟨Z682,(R Z1530 u96 96),Z2379,Z3413⟩,⟨Z902,Z1866,Z2484,Z3708⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4023,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1132,Z2112,Z2823⟩,⟨⟨Z569,Z4132,Z569,Z569⟩,Z1395,Z2313,Z3245⟩,⟨(R u71 Z723 71),(R (R Z1583 u91 91) u96 96),Z2396,Z3488⟩,⟨Z954,Z1905,Z2594,Z3743⟩⟩,⟨⟨⟨Z437,Z4045,Z437,Z437⟩,Z1190,(R Z2168 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z610,Z4160,Z610,Z610⟩,Z1457,Z2336,(R (R Z3316 u96 96) u120 120)⟩,⟨(R (R Z789 u72 72) u96 96),Z1698,Z2420,Z3563⟩,⟨Z1001,(R u7 Z1967 7),(R u56 Z2652 56),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3859,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1054 u69 69),(R u36 Z2016 36),Z2742⟩,⟨⟨(R u27 Z484 27),Z4085,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1293 u58 58),Z2252,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u6 Z651 6),Z1500,Z2363,Z3376⟩,⟨Z872,Z1789,Z2465,Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3881,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),(R u57 Z2080 57),(R u56 Z2808 56)⟩,⟨⟨(R Z550 u44 44),Z4117,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u27 Z1347 27) u59 59),Z2280,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨(R u7 Z694 7),(R u27 Z1545 27),Z2383,Z3425⟩,⟨(R u27 Z916 27),Z1880,(R u57 Z2499 57),Z3715⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4029,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),(R (R Z2138 u44 44) u58 58),Z2845⟩,⟨⟨Z576,Z4138,Z576,Z576⟩,Z1421,(R Z2323 u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z730 71),(R u1 Z1649 1),Z2404,Z3509⟩,⟨Z976,(R u54 (R u6 Z1921 6) 54),(R Z2618 u59 59),Z3756⟩⟩,⟨⟨⟨Z448,(R (R Z4050 u32 32) u96 96),Z448,Z448⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,Z1465,Z2341,Z3320⟩,⟨(R u1 Z798 1),(R u114 Z1725 114),Z2425,Z3569⟩,⟨Z1006,(R u7 Z1974 7),Z2656,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3863,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1065 6),(R u56 Z2025 56),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z504,(R (R Z4091 u32 32) u96 96),Z504,Z504⟩,Z1300,Z2259,(R u57 Z3112 57)⟩,⟨(R u70 Z667 70),Z1513,Z2368,Z3384⟩,⟨(R u114 Z880 114),(R (R Z1797 u67 67) u100 100),Z2471,Z3652⟩⟩,⟨⟨⟨Z368,Z3885,Z368,Z368⟩,(R u7 Z1118 7),(R u121 Z2096 121),(R u56 Z2813 56)⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,(R u27 Z1378 27),Z2300,(R (R Z3210 u118 118) u122 122)⟩,⟨(R u7 Z701 7),Z1550,Z2387,Z3439⟩,⟨Z931,Z1886,(R u57 Z2506 57),Z3721⟩⟩,⟨⟨⟨Z417,Z4034,Z417,Z417⟩,(R u71 Z1153 71),Z2150,Z2850⟩,⟨⟨Z580,Z4144,Z580,Z580⟩,(R (R Z1426 u91 91) u96 96),(R Z2328 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨Z746,(R u65 Z1670 65),Z2411,Z3517⟩,⟨Z986,(R u70 Z1938 70),Z2630,Z3760⟩⟩,⟨⟨⟨Z457,Z4055,Z457,Z457⟩,(R u57 (R u27 Z1231 27) 57),(R Z2196 u59 59),Z3052⟩,⟨(R Z627 u69 69),(R Z1476 u125 125),Z2346,Z3331⟩,⟨(R u1 Z811 1),Z1746,Z2431,Z3575⟩,⟨(R Z1027 u5 5),(R u71 Z1988 71),(R u56 (R u36 Z2666 36) 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3873,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u54 (R u6 Z1073 6) 54),(R (R (R Z2063 u72 72) u100 100) u120 120),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z4096 u32 32) u96 96),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1318 u122 122),Z2268,(R u57 Z3122 57)⟩,⟨(R u70 Z674 70),Z1525,Z2374,Z3390⟩,⟨(R u114 Z889 114),(R (R u36 Z1824 36) u44 44),Z2476,Z3661⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4018,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R u121 Z2104 121),Z2818⟩,⟨⟨Z563,Z4127,Z563,Z563⟩,(R u27 Z1385 27),Z2304,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z714 71),Z1575,Z2392,Z3446⟩,⟨(R (R Z949 u67 67) u91 91),Z1895,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),Z3735⟩⟩,⟨⟨⟨Z428,Z4039,Z428,Z428⟩,Z1163,Z2161,(R Z2856 u120 120)⟩,⟨⟨Z599,Z4155,Z599,Z599⟩,Z1451,Z2332,Z3302⟩,⟨Z769,(R u65 Z1684 65),Z2415,Z3539⟩,⟨Z997,(R u70 Z1949 70),(R (R Z2644 u113 113) u123 123),Z3771⟩⟩,⟨⟨⟨Z466,Z4061,Z466,Z466⟩,(R u121 Z1252 121),Z2207,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u6 Z635 6),(R Z1480 u125 125),Z2354,Z3339⟩,⟨(R u65 Z830 65),(R u36 Z1752 36),Z2439,Z3589⟩,⟨Z1037,(R u71 Z1997 71),Z2682,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R u71 Z2004 71),(R u54 Z2707 54)⟩,⟨⟨(R u27 Z477 27),Z4081,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1286,(R Z2221 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z647 6),Z1490,Z2360,Z3372⟩,⟨Z847,Z1783,(R (R Z2461 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3878,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),(R u57 Z2074 57),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z530,Z4113,Z530,Z530⟩,(R (R u27 Z1344 27) u59 59),(R Z2275 u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨Z686,(R Z1531 u96 96),Z2380,Z3415⟩,⟨(R u27 Z903 27),(R Z1874 u5 5),Z2485,Z3710⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4024,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),Z2117,Z2824⟩,⟨⟨Z572,Z4134,Z572,Z572⟩,Z1415,Z2315,Z3246⟩,⟨(R u71 Z726 71),(R (R Z1585 u91 91) u96 96),Z2398,Z3491⟩,⟨Z963,(R u6 Z1909 6),Z2610,Z3746⟩⟩,⟨⟨⟨Z440,Z4046,Z440,Z440⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R Z2169 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,Z1459,Z2337,Z3317⟩,⟨(R (R Z790 u72 72) u96 96),(R u36 Z1704 36),Z2421,Z3564⟩,⟨Z1002,(R u7 Z1968 7),(R u56 (R u36 Z2653 36) 56),Z3787⟩⟩⟩,⟨⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R Z1056 u69 69),(R u56 Z2019 56),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u27 Z490 27),Z4087,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1294 u58 58),Z2253,(R u57 Z3106 57)⟩,⟨(R u6 Z653 6),(R Z1502 u32 32),Z2365,Z3378⟩,⟨Z873,(R (R Z1794 u67 67) u100 100),Z2467,Z3635⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3882,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1105 u118 118),(R u57 Z2081 57),(R u56 Z2810 56)⟩,⟨⟨(R Z551 u44 44),Z4118,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u27 Z1348 27) u59 59),Z2283,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z695 7),(R u27 Z1546 27),Z2384,Z3427⟩,⟨(R Z921 u3 3),Z1881,(R u57 Z2502 57),Z3716⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4030,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1148 71),(R (R Z2140 u44 44) u58 58),Z2846⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,(R (R Z1422 u91 91) u96 96),(R Z2325 u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z732 71),(R u1 Z1650 1),Z2406,Z3510⟩,⟨Z977,(R u54 (R u6 Z1924 6) 54),(R Z2619 u59 59),Z3757⟩⟩,⟨⟨⟨Z450,Z4052,Z450,Z450⟩,(R u57 Z1223 57),(R (R Z2193 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z619,Z1466,Z2342,Z3321⟩,⟨(R u1 Z802 1),(R u114 Z1727 114),Z2427,Z3570⟩,⟨Z1009,(R u7 Z1976 7),(R u36 Z2657 36),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3864,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u54 (R u6 Z1067 6) 54),(R u56 (R u36 Z2028 36) 56),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z507,(R (R Z4092 u32 32) u96 96),Z507,Z507⟩,Z1303,Z2261,(R u57 Z3116 57)⟩,⟨(R u70 Z668 70),Z1514,Z2369,Z3385⟩,⟨Z882,(R u36 Z1800 36),Z2472,Z3653⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3886,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R u121 Z2098 121),(R u56 Z2814 56)⟩,⟨⟨Z556,Z4123,Z556,Z556⟩,(R u27 Z1379 27),Z2301,Z3211⟩,⟨(R u7 Z703 7),(R u27 Z1552 27),Z2388,Z3441⟩,⟨Z937,Z1889,(R Z2511 u50 50),Z3722⟩⟩,⟨⟨⟨Z421,(R (R Z4035 u32 32) u96 96),Z421,Z421⟩,(R u71 Z1155 71),Z2154,(R Z2853 u120 120)⟩,⟨⟨Z586,Z4145,Z586,Z586⟩,Z1428,Z2329,Z3291⟩,⟨Z752,(R u65 Z1673 65),Z2412,Z3519⟩,⟨Z987,(R u70 Z1940 70),Z2639,Z3762⟩⟩,⟨⟨⟨Z459,Z4057,Z459,Z459⟩,(R u57 Z1235 57),Z2197,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z628 u69 69),(R Z1477 u125 125),Z2348,Z3333⟩,⟨(R u65 Z821 65),(R u36 Z1748 36),Z2432,Z3577⟩,⟨Z1032,(R u71 Z1991 71),(R u36 Z2667 36),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3874,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u54 (R u6 Z1076 6) 54),Z2064,(R u54 Z2761 54)⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z4097 u32 32) u96 96),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1319 u122 122),(R Z2270 u100 100),(R u57 Z3123 57)⟩,⟨(R u70 Z676 70),Z1526,Z2376,Z3408⟩,⟨(R Z892 u66 66),(R (R u36 Z1825 36) u44 44),Z2477,Z3663⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4019 u32 32) u96 96),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u121 Z2106 121),Z2819⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,Z1389,Z2306,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z717 71),Z1576,Z2393,Z3469⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1900 u69 69),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3737⟩⟩,⟨⟨⟨Z431,Z4040,Z431,Z431⟩,(R u56 Z1170 56),(R Z2164 u122 122),(R Z2857 u120 120)⟩,⟨⟨(R Z601 u5 5),Z4156,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1453,Z2333,(R (R Z3312 u96 96) u120 120)⟩,⟨Z772,(R Z1687 u113 113),Z2416,Z3543⟩,⟨Z998,(R Z1952 u118 118),(R Z2645 u123 123),Z3773⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4062,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1260 121),Z2214,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨(R u6 Z638 6),Z1481,Z2356,Z3341⟩,⟨(R u65 Z832 65),(R u36 Z1754 36),(R (R Z2456 u44 44) u64 64),Z3591⟩,⟨Z1039,(R u71 Z1999 71),(R u114 Z2688 114),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
