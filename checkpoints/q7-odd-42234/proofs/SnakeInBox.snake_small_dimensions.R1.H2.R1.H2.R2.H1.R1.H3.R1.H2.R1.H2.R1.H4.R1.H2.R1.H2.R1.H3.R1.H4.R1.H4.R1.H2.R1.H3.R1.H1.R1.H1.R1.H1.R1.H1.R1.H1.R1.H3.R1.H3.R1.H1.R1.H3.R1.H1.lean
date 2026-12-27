import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2181496 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260715) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 117659824472116) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 136905372803303)) (node (node (lf 1695879) (lf 3424599) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 16644833376) (lf 11611234469) (lf 11611234469)) (lf 14027432139) (lf 139104127590605)) (node (node (lf 1261025489527685140) (lf 1187973) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103366442524836) (lf 14295793812) (lf 811091)) (node (node (lf 12819095707) (lf 17046757502) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 8265145767599913156766) (lf 3227907))) (node (node (node (lf 172037) (lf 3522871) (lf 172037) (lf 172037)) (node (lf 1333091880732508196) (lf 126456320278586) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8486466154191170060422) (lf 9150666052579048063176)) (node (node (lf 1812111379) (lf 3391845) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 16913350762) (lf 7449468971) (lf 7449468971)) (lf 14027448523) (lf 69826572574767)) (node (node (lf 7969822186296669536392) (lf 1785989) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716906541208) (lf 119311441764553) (lf 16711884985)) (node (node (lf 123705863938201) (lf 15033171985) (lf 123705863938201) (lf 123705863938201)) (lf 4094042145) (lf 141302345375905) (lf 3195149))) (node (node (node (lf 40134926082057) (lf 3490115) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 139651399532616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668971721) (lf 131407546245323)) (node (node (lf 46732801187861) (lf 3178861) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 62127843418185) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 17046741118) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 136903761928345) (lf 210015244632126)) (node (node (lf 11476983971) (lf 92369177608216) (lf 11476983971) (lf 11476983971)) (lf 13624713411) (lf 1876069) (lf 3162391))) (node (node (node (lf 1417361) (lf 3244363) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 129207314800843) (lf 13429720636300764741676)) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187603) (lf 5704933443) (lf 1657386792527724592)) (node (node (lf 10805813397) (lf 1785991) (lf 10805813397) (lf 10805813397)) (lf 139100906021021) (lf 69825498701911) (lf 141304359002337)) (node (node (lf 125905424130211) (lf 102265856147496) (lf 125905424130211) (lf 125905424130211)) (lf 125907571876035) (lf 1062977070777794724) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 6912532515) (lf 126455917625396) (lf 6912532515) (lf 6912532515)) (lf 56630687883331) (lf 136904835915945)) (node (node (lf 927837191354318982) (lf 3195229) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 128658162139236) (lf 12685025453) (lf 12685025453)) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 84122774184073) (lf 11275378728) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163456660) (lf 52232641470487) (lf 2089209)) (node (node (lf 14966841503) (lf 11275477032) (lf 14966841503) (lf 14966841503)) (lf 8523341871) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 16912957498) (lf 92919941079177) (lf 92919941079177)) (lf 40136939708425) (lf 9150666052579047833768)) (node (node (lf 82814444134824463330082835) (lf 3539301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 139654083887216) (lf 11879702699) (lf 11879702699)) (lf 13893198023) (lf 69826438324271)) (node (node (lf 32437673631771) (lf 15301910628) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 136904298930391) (lf 136904835801273)) (node (node (lf 1335331) (lf 15435874321) (lf 1335331) (lf 1335331)) (lf 1441185969645944864) (lf 1153045214564843680) (lf 3326221))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831877675) (lf 125358553464916) (lf 58827831877675) (lf 58827831877675)) (lf 8560262138234951729288) (lf 1071986469458493610)) (node (node (lf 117108257235091) (lf 3375473) (lf 117108257235091) (lf 117108257235091)) (lf 7583703085) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 4093878299) (lf 10201653272) (lf 4093878299) (lf 4093878299)) (lf 4094124085) (lf 122610245001371) (lf 1720444884026638398)) (node (node (lf 55528088969251) (lf 116558433779736) (lf 55528088969251) (lf 55528088969251)) (lf 55530236715075) (lf 1603340847750594596) (lf 3408153))) (node (node (node (lf 1679533) (lf 3490127) (lf 1679533) (lf 1679533)) (node (lf 1053944578930204834) (lf 15034171488) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 3959840803) (lf 1744981) (lf 141303419347177)) (node (node (lf 1302559) (lf 15301927012) (lf 1302559) (lf 1302559)) (lf 1135011022429847708) (lf 69825364418639) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 14631108648) (lf 99517413531813) (lf 99517413531813)) (lf 117111747322053) (lf 1612349146651181126) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 16912908340) (lf 127004935774371) (lf 127004935774371)) (lf 113812943986883) (lf 132506789388457)) (node (node (lf 401425) (lf 3342687) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 5436465223) (lf 1957999)) (node (node (lf 101715094446217) (lf 12483338298) (lf 101715094446217) (lf 101715094446217)) (lf 170428463464470) (lf 1540282755446358038) (lf 2089175)) (node (node (lf 53328528793625) (lf 13422362641) (lf 53328528793625) (lf 53328528793625)) (lf 105015844126878) (lf 1585320401457348640) (lf 3514795))) (node (node (node (lf 188423) (lf 3408193) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 14631370824) (lf 101716705222821) (lf 101716705222821)) (lf 1477220814650114056) (lf 61030211084331)) (node (node (lf 84672462880915) (lf 3457383) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 16040714439) (lf 140203907735787)) (node (node (lf 1270046982769172498) (lf 15704563818) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 11584834534455803985946) (lf 136904298930389) (lf 140754468831420)) (node (node (lf 2886000675) (lf 16107044881) (lf 2886000675) (lf 2886000675)) (lf 4765294659) (lf 7181475939) (lf 3260687))) (node (node (node (lf 237585) (lf 3375433) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 16644735060) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 43435877294147) (lf 62129722712165)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 6241394717) (lf 12080701492) (lf 6241394717) (lf 6241394717)) (lf 33539064504349) (lf 14698496154) (lf 141304358887647)) (node (node (lf 29140078370853) (lf 125354526933016) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 130307766132933) (lf 3162395))) (node (node (node (lf 647185) (lf 3375445) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 16107913328) (lf 7315234859) (lf 7315234859)) (lf 7315497035) (lf 130307900350637)) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 1531274456545771588) (lf 132506789224625)) (node (node (lf 6375596059) (lf 15704580202) (lf 6375596059) (lf 6375596059)) (lf 4228341807) (lf 123710025195727) (lf 1157564759124410592)) (node (node (lf 6641602578041397330052) (lf 128654135607336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7822338331541218279556) (lf 16040927463) (lf 3375401)))) (node (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487942) (lf 117660227125306) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 127008023060679) (lf 136905372803273)) (node (node (lf 1450129) (lf 3473761) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 16913317990) (lf 3288719399) (lf 3288719399)) (lf 6375989319) (lf 69826572574823)) (node (node (lf 119309428072601) (lf 14228168788) (lf 119309428072601) (lf 119309428072601)) (lf 101716973658265) (lf 122610110881991) (lf 17249018073)) (node (node (lf 6509830169) (lf 14362001425) (lf 6509830169) (lf 6509830169)) (lf 1144019321196232862) (lf 123710025179345) (lf 3211529))) (node (node (node (lf 1237127) (lf 3522881) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 128656283091016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107132035269) (lf 109411845445267746617638954)) (node (node (lf 46731190509587) (lf 3391851) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 120407194820755) (lf 2031749) (lf 120407194820755) (lf 120407194820755)) (lf 103916399583387) (lf 136903762026649) (lf 140754468831420)) (node (node (lf 6644129827) (lf 2064401) (lf 6644129827) (lf 6644129827)) (lf 5570617411) (lf 6913024067) (lf 3522835))) (node (node (node (lf 630813) (lf 3490121) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (lf 120410282221763) (lf 59930565189677)) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961228892078224) (lf 8855378520966094717072) (lf 1657386792662171728)) (node (node (lf 85837127663781805736280084) (lf 14228185172) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399665325) (lf 1567305453124812828) (lf 140203773386943)) (node (node (lf 88253503491431971867082756) (lf 16644243480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926090784102505085681668) (lf 129757943210180) (lf 3391773))) (node (node (node (lf 1433745) (lf 3490133) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 125359358771296) (lf 4094009381) (lf 4094009381)) (lf 6241755205) (lf 132507057823949)) (node (node (lf 963857191810515078) (lf 1105925) (lf 963857191810515078) (lf 963857191810515078)) (lf 11363464594523139899412) (lf 14497259716) (lf 8892402629997261095088)) (node (node (lf 10805829783) (lf 2031751) (lf 10805829783) (lf 10805829783)) (lf 516127) (lf 140202699612375) (lf 3162371)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (lf 8412670172896167501956) (lf 132506789404901) (lf 3522857))))) (node (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 14631206964) (lf 6912548903) (lf 6912548903)) (lf 56630151028807) (lf 132506789404873)) (node (node (lf 1433759) (lf 3473751) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 16913268832) (lf 12684992683) (lf 12684992683)) (lf 13758980293) (lf 139104127590573)) (node (node (lf 1261021641035644936) (lf 10200743941) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103366442524820) (lf 118761551593620) (lf 811059)) (node (node (lf 14966579355) (lf 10200743953) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 9371954918370892693662) (lf 3260675))) (node (node (node (lf 303109) (lf 3359035) (lf 303109) (lf 303109)) (node (lf 1333088032240467976) (lf 128655343566906) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8486466157489772093574) (lf 9150666052579048063144)) (node (node (lf 1812127763) (lf 3424613) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 139653681234026) (lf 4228243495) (lf 4228243495)) (lf 14027448519) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 15033171973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136351858458792) (lf 136903762043093) (lf 141303956185305)) (node (node (lf 725166411895472272) (lf 15033573472) (lf 725166411895472272) (lf 725166411895472272)) (lf 1441185969645944864) (lf 1153045214564909264) (lf 3244301))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560262142083443769540) (lf 130307900137643)) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695688745) (lf 62128917192781) (lf 9372026984762366017742)) (node (node (lf 1286173) (lf 1187847) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 9150593986187843240136) (lf 210015244501054)) (node (node (lf 93469629776035) (lf 98966247473176) (lf 93469629776035) (lf 93469629776035)) (lf 13624729795) (lf 59930162520101) (lf 3211543))) (node (node (node (lf 1286277) (lf 3293515) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 16644751446) (lf 129205167022243) (lf 129205167022243)) (lf 129207314768067) (lf 13429734148748914294828)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 483379) (lf 5704933395) (lf 141303419363561)) (node (node (lf 12684894365) (lf 15033171975) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 53332690001951) (lf 141304358969585)) (node (node (lf 99517413499043) (lf 109962437656616) (lf 99517413499043) (lf 99517413499043)) (lf 117111747289283) (lf 1892455) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 128654940913716) (lf 6912598055) (lf 6912598055)) (lf 56630687948871) (lf 128108608430249)) (node (node (lf 1187857) (lf 3277149) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 131956697071716) (lf 15906250925) (lf 15906250925)) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 101715094462613) (lf 12080021509) (lf 101715094462613) (lf 101715094462613)) (lf 4228276247) (lf 47834326425623) (lf 2040039)) (node (node (lf 8191210140627843104918) (lf 12080021521) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341855) (lf 53332689952801) (lf 3416479))) (node (node (node (lf 1351813) (lf 3277117) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 139650460008506) (lf 128104447402149) (lf 128104447402149)) (lf 44535120453641) (lf 9150666052578913616040)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 2064632) (lf 11879702695) (lf 11879702695)) (lf 14966972619) (lf 69826438291535)) (node (node (lf 32437539397651) (lf 15435874309) (lf 32437539397651) (lf 32437539397651)) (lf 94902964506261946789871642) (lf 136903762043081) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 15436226662) (lf 2617548835) (lf 2617548835)) (lf 175926021586976) (lf 9445746397715736690848) (lf 3162383))) (node (node (node (lf 6198790635083801870468) (lf 3211591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 126458065109076) (lf 58827831894059) (lf 58827831894059)) (lf 8560262142083443769480) (lf 129758144315562)) (node (node (lf 99516339626131) (lf 3408241) (lf 99516339626131) (lf 99516339626131)) (lf 7583703081) (lf 123709085573321) (lf 9372026984762097385646)) (node (node (lf 6241361947) (lf 11274616839) (lf 6241361947) (lf 6241361947)) (lf 4094124077) (lf 14899962058) (lf 17249067247)) (node (node (lf 29140078338083) (lf 117657945423896) (lf 29140078338083) (lf 29140078338083)) (lf 46734412128323) (lf 1603336999258325028) (lf 3424537))) (node (node (node (lf 918828892453732484) (lf 3178833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 15302606948) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 132507057873069)) (node (node (lf 5838675991) (lf 3359103) (lf 5838675991) (lf 5838675991)) (lf 3959840787) (lf 51132995624981) (lf 132507057856721)) (node (node (lf 2214846491) (lf 15435874311) (lf 2214846491) (lf 2214846491)) (lf 1135011022027194524) (lf 69825364418591) (lf 141304224686305)) (node (node (lf 125905692598437) (lf 123156577386536) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 1612349146651181094) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 139650057355316) (lf 127005338443943) (lf 127005338443943)) (lf 118210990497987) (lf 136904835899593)) (node (node (lf 663569) (lf 3375457) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 128658296356966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6376005711) (lf 62129856929895)) (node (node (lf 119307280490633) (lf 13422362629) (lf 119307280490633) (lf 119307280490633)) (lf 170427658059798) (lf 1540278906820018198) (lf 1892567)) (node (node (lf 6509830175) (lf 13422960712) (lf 6509830175) (lf 6509830175)) (lf 139650796044462) (lf 12986944728738600452128) (lf 3547567))) (node (node (node (lf 319495) (lf 3440961) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 123158724870216) (lf 128104984289445) (lf 128104984289445)) (lf 1477224663142154248) (lf 59930564976683)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 16040845519) (lf 132507192090831)) (node (node (lf 120407194837147) (lf 16107044869) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 123709622493337) (lf 17181941948)) (node (node (lf 3422871587) (lf 16107315312) (lf 3422871587) (lf 3422871587)) (lf 5033730115) (lf 6778806339) (lf 3326223))) (node (node (node (lf 368657) (lf 3408201) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 16913170516) (lf 102816082665643) (lf 102816082665643)) (lf 1486230763086635074) (lf 62129722712141)) (node (node (lf 117108525703317) (lf 3506545) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (lf 4094074925) (lf 122060489179290) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 126454038577176) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 130307766132901) (lf 3195163))) (node (node (node (lf 647215) (lf 3391829) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 2031834) (lf 3288703013) (lf 3288703013)) (lf 5436448837) (lf 139104127639757)) (node (node (lf 87421443301523) (lf 3473791) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136125476) (lf 1531274456545771540) (lf 141303419117745)) (node (node (lf 6375596055) (lf 16107044871) (lf 6375596055) (lf 6375596055)) (lf 4228341791) (lf 140202833862875) (lf 1157564759124345056)) (node (node (lf 8412490009117514285188) (lf 131952670539816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412634141899923931268) (lf 15638257831) (lf 3408169)))) (node (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035923583015338118) (lf 14631256122) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127007486173379) (lf 136905372803241)) (node (node (lf 1712273) (lf 3490145) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 139653412798566) (lf 4228259887) (lf 4228259887)) (lf 7449731143) (lf 62129856897103)) (node (node (lf 6789122479188201341064) (lf 14362001413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 14967054551) (lf 17249018041)) (node (node (lf 87046200935750735069642768) (lf 14362484822) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228358193) (lf 141302345490649) (lf 3227913))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 131954818023496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107668906181) (lf 13355938164705535279146)) (node (node (lf 46732801122323) (lf 3441003) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 62127843434569) (lf 131407411994831)) (node (node (lf 120409073901723) (lf 2064389) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 136904298930377) (lf 2089087)) (node (node (lf 87650737709102135901454371) (lf 2064529) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644359235) (lf 6913024035) (lf 3178773))) (node (node (node (lf 630829) (lf 3539273) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 129207314784459) (lf 62129722662989)) (node (node (lf 7822122132367603810436) (lf 3473779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 434227) (lf 8855446076609906966672) (lf 1657386792662171696)) (node (node (lf 10805813403) (lf 14362001415) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 1567303803253391388) (lf 1153061708313116862)) (node (node (lf 88255274378863047984037892) (lf 16912678936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681079912863791333380) (lf 129757943210148) (lf 3178785))) (node (node (node (lf 1695889) (lf 3539285) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 126458870415456) (lf 7315234853) (lf 7315234853)) (lf 7315497029) (lf 132507057823917)) (node (node (lf 1253401) (lf 1089543) (lf 1253401) (lf 1253401)) (lf 1387141674136010772) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 12819112095) (lf 2064391) (lf 12819112095) (lf 12819112095)) (lf 1040447) (lf 122610245099679) (lf 3187075)) (node (node (lf 2751782947) (lf 102266661453876) (lf 2751782947) (lf 2751782947)) (lf 1630279) (lf 136904835916005) (lf 3162411))))) (node (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 3154436131) (lf 123157382692916) (lf 3154436131) (lf 3154436131)) (lf 56630687899719) (lf 132506789404841)) (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 139653010145376) (lf 15906218155) (lf 15906218155)) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 1261025489527685128) (lf 10201636888) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101167217803412) (lf 1761367) (lf 679987)) (node (node (lf 12819095703) (lf 10201735192) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 1843297) (lf 3293443))) (node (node (node (lf 565253) (lf 3391803) (lf 565253) (lf 565253)) (node (lf 1333091880732508168) (lf 131953878499386) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8486466157489704943750) (lf 8855486620552901755048)) (node (node (lf 3422740499) (lf 3457381) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 16644964464) (lf 7449468967) (lf 7449468967)) (lf 14966989007) (lf 61030076833839)) (node (node (lf 7969822190145161560200) (lf 15033475168) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136351858458776) (lf 119311441764505) (lf 141303956185273)) (node (node (lf 1008894837821505680) (lf 15301640209) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 175926021685296) (lf 1013431976446263456) (lf 3260685))) (node (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 14631469140) (lf 1400875) (lf 1400875)) (lf 7969930299079227113608) (lf 130857723322570)) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703087) (lf 62128917192777) (lf 9372026984762366017710)) (node (node (lf 2214830107) (lf 1105937) (lf 2214830107) (lf 2214830107)) (lf 104466155389082) (lf 9150562459341049888920) (lf 1720444884026638398)) (node (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (lf 111063963566275) (lf 59930162274341) (lf 3227927))) (node (node (node (lf 1417373) (lf 3342667) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 16913186902) (lf 837765199746654370) (lf 837765199746654370)) (lf 981897982156300482) (lf 132507057873125)) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (lf 417827) (lf 5839151171) (lf 132507192074449)) (node (node (lf 12684861589) (lf 15033491552) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 69825498701903) (lf 141304358969569)) (node (node (lf 125905692565667) (lf 116559507521576) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311491) (lf 56631493189671) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 131953475846196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98530627489893313900199942) (lf 136905372803301)) (node (node (lf 139273) (lf 3342685) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 16644866148) (lf 12684992677) (lf 12684992677)) (lf 1062963875027697860) (lf 9298226494919463764140)) (node (node (lf 88520954912905) (lf 12080685108) (lf 88520954912905) (lf 88520954912905)) (lf 4228177943) (lf 52232641372183) (lf 2040023)) (node (node (lf 1318945) (lf 12080783412) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 53332555735073) (lf 3449251))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 116561655005256) (lf 128105521160359) (lf 128105521160359)) (lf 44535120437257) (lf 1925227)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 17047683198) (lf 12819243183) (lf 12819243183)) (lf 16040714443) (lf 69826438291503)) (node (node (lf 1270031589472165906) (lf 15436128358) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11584834534455804051498) (lf 119311441666201) (lf 141304224653501)) (node (node (lf 2885984291) (lf 15704342545) (lf 2885984291) (lf 2885984291)) (lf 175925887369248) (lf 1153045214162190496) (lf 3211535))) (node (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 128657088397396) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443753096) (lf 130857655943338)) (node (node (lf 117108525670547) (lf 3441009) (lf 117108525670547) (lf 117108525670547)) (lf 91882494582086001678942224) (lf 132506252353743) (lf 9372022478413690945710)) (node (node (lf 2214830101) (lf 11275395112) (lf 2214830101) (lf 2214830101)) (lf 4094124061) (lf 14899962010) (lf 17249067231)) (node (node (lf 55528357404707) (lf 14630977560) (lf 55528357404707) (lf 55528357404707)) (lf 55530505150531) (lf 13134568224772871192612) (lf 3490073))) (node (node (node (lf 253969) (lf 3211601) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 15436824678) (lf 3288703019) (lf 3288703019)) (lf 5167996997) (lf 139104127639781)) (node (node (lf 5838659603) (lf 3383707) (lf 5838659603) (lf 5838659603)) (lf 1482805) (lf 46734814781461) (lf 141303419314385)) (node (node (lf 2214846487) (lf 15436144742) (lf 2214846487) (lf 2214846487)) (lf 1564735) (lf 12913153249393488019486) (lf 141303956250849)) (node (node (lf 125906229469349) (lf 125355600674856) (lf 125906229469349) (lf 125906229469349)) (lf 125908377215173) (lf 1612345298024710182) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 109963645616186) (lf 127005338427555) (lf 127005338427555)) (lf 127007083520195) (lf 136904835899561)) (node (node (lf 1187977) (lf 3408225) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (lf 5302214727) (lf 69826572574827)) (node (node (lf 119309428007061) (lf 13422862408) (lf 119309428007061) (lf 119309428007061)) (lf 170428463366166) (lf 1540282755446259734) (lf 139654621610198)) (node (node (lf 2214830105) (lf 14227767313) (lf 2214830105) (lf 2214830105)) (lf 139650796044446) (lf 1585320401457250336) (lf 3383707))) (node (node (node (lf 581639) (lf 3473729) (lf 581639) (lf 581639)) (node (lf 101716705222793) (lf 125357748158536) (lf 101716705222793) (lf 101716705222793)) (lf 1477224663142137864) (lf 13355938164705535475786)) (node (node (lf 29138736029715) (lf 3539303) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 8781650092566125297862) (lf 132507192090799)) (node (node (lf 120407060603027) (lf 16107217008) (lf 120407060603027) (lf 120407060603027)) (lf 11584834533905444192282) (lf 136903762026697) (lf 140754468831420)) (node (node (lf 6644097059) (lf 2031633) (lf 6644097059) (lf 6644097059)) (lf 6644342851) (lf 6778806307) (lf 3391763))) (node (node (node (lf 630801) (lf 3424585) (lf 630801) (lf 630801)) (node (lf 129204361732267) (lf 139652204838996) (lf 129204361732267) (lf 129204361732267)) (lf 1486246156383649867) (lf 62129722712109)) (node (node (lf 117110136316053) (lf 3359091) (lf 117110136316053) (lf 117110136316053)) (lf 797232803100295312) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 6241361941) (lf 13422878792) (lf 6241361941) (lf 6241361941)) (lf 4094074909) (lf 53332555767885) (lf 17114718399)) (node (node (lf 55528894308389) (lf 128653061865496) (lf 55528894308389) (lf 55528894308389)) (lf 55531042054213) (lf 128108474179749) (lf 3244315))) (node (node (node (lf 9961593105864873607174) (lf 3424597) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 2064602) (lf 4094042157) (lf 4094042157)) (lf 6241787981) (lf 139104127639725)) (node (node (lf 963853893275631750) (lf 3506559) (lf 963853893275631750) (lf 963853893275631750)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 9445818464107210014928)) (node (node (lf 6375858207) (lf 16107233392) (lf 6375858207) (lf 6375858207)) (lf 8523341883) (lf 123710025195679) (lf 1157564758855909600)) (node (node (lf 8412526040113556504708) (lf 16644374568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412670170696942895236) (lf 16040911047) (lf 3424553)))) (node (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (lf 7896134315035445444742) (lf 132506789159081)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 131957099724906) (lf 7449485359) (lf 7449485359)) (lf 7449862223) (lf 62129856897071)) (node (node (lf 7969714099905612644488) (lf 14362386518) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 999917878962077846) (lf 16712016089)) (node (node (lf 123705863954589) (lf 1785873) (lf 123705863954589) (lf 123705863954589)) (lf 4228358177) (lf 141302345490641) (lf 3326217))) (node (node (node (lf 1630343) (lf 3391811) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 16644636744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502109321) (lf 13355929156955920744490)) (node (node (lf 29139004497941) (lf 3457387) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 62128917192783) (lf 131407411994799)) (node (node (lf 120409073868947) (lf 2064517) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637226) (lf 123709622395033) (lf 69826438225983)) (node (node (lf 11208532131) (lf 17046683665) (lf 11208532131) (lf 11208532131)) (lf 97322144410151951708749891) (lf 7181459523) (lf 3227925))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 120410416439491) (lf 62129722662957)) (node (node (lf 7822230218758660702340) (lf 3506547) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 8855446076609906933904) (lf 13577312605488510795824)) (node (node (lf 10537361557) (lf 14362402902) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 1826911) (lf 141304359002361)) (node (node (lf 95119098552483) (lf 139648178307096) (lf 95119098552483) (lf 95119098552483)) (lf 112713432342723) (lf 127558718357668) (lf 3211553))) (node (node (node (lf 1302663) (lf 3359063) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 128657893703776) (lf 7315365933) (lf 7315365933)) (lf 7315628109) (lf 139104396091597)) (node (node (lf 18143619768341) (lf 1187845) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 14497259668) (lf 9445818464106941382832)) (node (node (lf 14966595743) (lf 2064519) (lf 14966595743) (lf 14966595743)) (lf 8523341871) (lf 140202699612367) (lf 3195139)) (node (node (lf 56627600613411) (lf 109963242962996) (lf 56627600613411) (lf 56627600613411)) (lf 47833655337027) (lf 128108608659657) (lf 3195179))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 125356405981236) (lf 56628003266595) (lf 56628003266595)) (lf 47834057990211) (lf 136904835915977)) (node (node (lf 1695919) (lf 3539287) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 126459138850916) (lf 11879686309) (lf 11879686309)) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 1261025489527668744) (lf 11274616837) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103366241058964) (lf 52232641470535) (lf 203416228479026)) (node (node (lf 14966579351) (lf 11274616849) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 53332690051153) (lf 3326211))) (node (node (node (lf 1122437) (lf 3440955) (lf 1122437) (lf 1122437)) (node (lf 1333091880732491784) (lf 16644522042) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1646665) (lf 9150634525732254580904)) (node (node (lf 5570256915) (lf 3506533) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 16913399920) (lf 7449600047) (lf 7449600047)) (lf 16040730831) (lf 69826438324303)) (node (node (lf 1269787) (lf 15301640197) (lf 1269787) (lf 1269787)) (lf 136351858360472) (lf 123709622509769) (lf 141303956054201)) (node (node (lf 1008894837821472912) (lf 15302008932) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 175926021685280) (lf 1153045214564909216) (lf 3293453))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58826892337187) (lf 123159530176596) (lf 58826892337187) (lf 58826892337187)) (lf 8560226109437932765320) (lf 130857723322538)) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 101553310987325458780586000) (lf 8855513644349823500462)) (node (node (lf 1946378261) (lf 1187975) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 9150593986187843141784) (lf 1720444884026638398)) (node (node (lf 29139809902627) (lf 109961363914776) (lf 29139809902627) (lf 29139809902627)) (lf 1613893) (lf 1603340847750594628) (lf 3375385))) (node (node (node (lf 1679517) (lf 3391821) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1053955576194228418) (lf 139104396091627)) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (lf 417811) (lf 5839151123) (lf 132507192074417)) (node (node (lf 846764701413228692) (lf 15301640199) (lf 846764701413228692) (lf 846764701413228692)) (lf 851282596235411612) (lf 69825498701855) (lf 141304224751857)) (node (node (lf 125906229436579) (lf 117659019165736) (lf 125906229436579) (lf 125906229436579)) (lf 125908377182403) (lf 61029808136231) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 16644472884) (lf 96218610196643) (lf 96218610196643)) (lf 98531217785703672605851654) (lf 132506789388489)) (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 16913301604) (lf 15906218149) (lf 15906218149)) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 119307817394325) (lf 12482723845) (lf 119307817394325) (lf 119307817394325)) (lf 170428463464486) (lf 1540282755446358086) (lf 2089191)) (node (node (lf 2214846489) (lf 12482723857) (lf 2214846489) (lf 2214846489)) (lf 140200551866527) (lf 1585320401457348688) (lf 3482023))) (node (node (node (lf 73735) (lf 3375425) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 117661166649416) (lf 128104447402121) (lf 128104447402121)) (lf 1477224663142154308) (lf 61030211084387)) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 17047715966) (lf 16040468655) (lf 16040468655)) (lf 14966972615) (lf 132507192090855)) (node (node (lf 1270046982769180699) (lf 15704342533) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 11584834534455804051482) (lf 123709622493385) (lf 17181941996)) (node (node (lf 6644080675) (lf 15704662122) (lf 6644080675) (lf 6644080675)) (lf 1597507) (lf 6913040483) (lf 3244303))) (node (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702001000833058) (lf 131955623329876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1663051) (lf 1941613)) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 123709085556937) (lf 1974385)) (node (node (lf 4093911069) (lf 12080021511) (lf 4093911069) (lf 4093911069)) (lf 33539064504365) (lf 122060489179290) (lf 17249067199)) (node (node (lf 55528894275619) (lf 123155503644696) (lf 55528894275619) (lf 55528894275619)) (lf 55531042021443) (lf 1603340847750348836) (lf 3522841))) (node (node (node (lf 385041) (lf 3342673) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 15705260138) (lf 3020251173) (lf 3020251173)) (lf 6241755211) (lf 130307900350669)) (node (node (lf 5838725143) (lf 3408255) (lf 5838725143) (lf 5838725143)) (lf 33538661834773) (lf 51132995510293) (lf 141303419314353)) (node (node (lf 2080595991) (lf 15704342535) (lf 2080595991) (lf 2080595991)) (lf 516155) (lf 123710025195735) (lf 1157564759124410608)) (node (node (lf 125906229502117) (lf 126455112319016) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 1612349146650951718) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 116560715481146) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 127007486189767) (lf 128108474212521)) (node (node (lf 1319057) (lf 3440993) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 16644882534) (lf 3288719403) (lf 3288719403)) (lf 6375989323) (lf 62129856929839)) (node (node (lf 101715631349897) (lf 14227767301) (lf 101715631349897) (lf 101715631349897)) (lf 1396149972701069334) (lf 12617996332616565440534) (lf 17249018089)) (node (node (lf 6509830173) (lf 14228267092) (lf 6509830173) (lf 6509830173)) (lf 139650795946142) (lf 1585320401323032608) (lf 3178761))) (node (node (node (lf 1122439) (lf 3506497) (lf 1122439) (lf 1122439)) (node (lf 128104984289417) (lf 126457259802696) (lf 128104984289417) (lf 128104984289417)) (lf 119311039013061) (lf 13355938164705535475754)) (node (node (lf 46730922074131) (lf 3359083) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 1712209) (lf 132507192058063)) (node (node (lf 120409073885339) (lf 2031621) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 119311307448473) (lf 16980476092)) (node (node (lf 3422904355) (lf 2031761) (lf 3422904355) (lf 3422904355)) (lf 5033746499) (lf 7181492323) (lf 3424531))) (node (node (node (lf 630789) (lf 3457353) (lf 630789) (lf 630789)) (node (lf 102815948431523) (lf 14631485526) (lf 102815948431523) (lf 102815948431523)) (lf 120410416455883) (lf 59930565189709)) (node (node (lf 117110136348821) (lf 3391859) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026328720) (lf 8265082710607389065360) (lf 62129722499121)) (node (node (lf 6241624093) (lf 14227767303) (lf 6241624093) (lf 6241624093)) (lf 11658617006051033448476) (lf 53332555767837) (lf 17114587327)) (node (node (lf 55528894341157) (lf 131951596797976) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 130307497435301) (lf 3277083))) (node (node (node (lf 1302673) (lf 3473749) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 17047437438) (lf 7315267629) (lf 7315267629)) (lf 7315529805) (lf 139104396091621)) (node (node (lf 963857191877664902) (lf 3539327) (lf 963857191877664902) (lf 963857191877664902)) (lf 1387137825643986964) (lf 1531274456545656852) (lf 9445818464107210014896)) (node (node (lf 10805829787) (lf 2031623) (lf 10805829787) (lf 10805829787)) (lf 516143) (lf 122610245099727) (lf 1157563659344281824)) (node (node (lf 8412526040113757855876) (lf 16912810024) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8412670172895966150788) (lf 1071984270166769830) (lf 3457321)))) (node (node (node (node (lf 73733) (lf 3506487) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 125356808634426) (lf 26940786663461) (lf 26940786663461)) (lf 8486430125394151096454) (lf 136904835670185)) (node (node (lf 1543675923) (lf 3375461) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 16644915306) (lf 3154468903) (lf 3154468903)) (lf 100949364644900102929465414) (lf 69826572574799)) (node (node (lf 7969822190145161576596) (lf 1785861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 123709622509781) (lf 16712016057)) (node (node (lf 123705863954585) (lf 1786001) (lf 123705863954585) (lf 123705863954585)) (lf 4228259873) (lf 141302345490593) (lf 3178765))) (node (node (node (lf 1122313) (lf 3424579) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 16913072200) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128106595131529) (lf 13355938164155175485482)) (node (node (lf 46732801155093) (lf 3506539) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 53331750395977) (lf 140203773485263)) (node (node (lf 837756402579759250) (lf 17046683653) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 136904298930329) (lf 210015244632158)) (node (node (lf 11476967587) (lf 17046839422) (lf 11476967587) (lf 11476967587)) (lf 13356277955) (lf 7181459491) (lf 3277077))) (node (node (node (lf 1286289) (lf 3195211) (lf 1286289) (lf 1286289)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 129206509461699) (lf 13429734148749316948012)) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 5839167571) (lf 1657386792661942320)) (node (node (lf 12684861595) (lf 1785863) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 53332690001999) (lf 141304359002353)) (node (node (lf 99517145063587) (lf 98967321215016) (lf 99517145063587) (lf 99517145063587)) (lf 117111478853827) (lf 129757741613220) (lf 3391779))) (node (node (node (lf 1433735) (lf 3408215) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 131956428636256) (lf 11879686315) (lf 11879686315)) (lf 100344827939109294114947140) (lf 139104396091565)) (node (node (lf 18143619751945) (lf 1089553) (lf 18143619751945) (lf 18143619751945)) (lf 103915996881045) (lf 118761551593620) (lf 9445818463007429755056)) (node (node (lf 10671579287) (lf 17046683655) (lf 10671579287) (lf 10671579287)) (lf 8523341855) (lf 140202699612319) (lf 3219847)) (node (node (lf 3154452519) (lf 116560312827956) (lf 3154452519) (lf 3154452519)) (lf 56629748359235) (lf 128108608659625) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p2181496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f62d78c02987713142c74c3984061c1c2f58b2f965e235a61bc37b172230d61878c3391e2206e471881a986323c4617c8e3115d30b63ca88eb172130ae1a4832e9853221444e881e984f2f8418788d711d2206246ac79511aa1c1a612c87f11d2235a611c70b1355307660e82f498430b2c36d4c1f89be13c260ec8951015306e34a873e90fb227c3ca887d183303ac2884c178ece26ea60ac3470e6d304e26f84f2832306442ca4c118b621722607c75f0e5d2ece5d983d516553036386899a907323dc1d387938f2620e2605c8eb0f2a227c2e44c098d4617a2603c695180b158439f4c03840617aa600c4c50db12ffe26286e097fb10142f64bfb8d4617aa5fcc30f043e0e925fbc0d5060d2fd60758bf386de0c425f8c64f17df1dac3974bed8c9e1cda5f5c2030bd92fa62ab8be789c2138c5654be58b62195c1eb85c6902f205c47687c697c71d9c3974be185c61c1a5efc75d0e5d2f761878bdb9622206a5ecc5b117af19442e34bd58a2610a408140bd832a02f4080477d91ce1df25e9c19907592b5656a807497a309e4139c27307492f3e0758512979b2e94389899a979703ac1894ac5880a131436c88c911da2b125e4c37901de2f1e16d8310978b18fc31b847108a52f0e35187909783064c1bc83aa968702fc5a14bbf86920e9a5dec35d0e652eee16e834905e51e7e3cf805c977307545854bb789be2ed605f84f297670f542e34bb185c21dea5d7c36d06792b4659585c68ef71dec5684bad880a143a5d5c0bf05e91d161ba874490bb239442e4ba98782120c1fb4ba78b5e16c454b86af153d2de62698b789717122424385d896df299c2918a5496671bfc56fc2af0de9215e4688856914b193c2ec487787062daa406c29d07551e461bd87408f1f1a645cb478b926e2e2c43b890b0f66240c01180210e1a246c599870b12560b6c17b880d1022204c3c5878f0f221fcc452887916de1cac5be89270c2a2b7c4834b33863e241c3858709125624fc101837b16652dbe29c8b6e971b193c36e4b8b926e2e345c589230ed224ea5c5c8771216008c01082db05ee202c3ca88eb17162e962b08b90971b2e3449b4b9186f61d0a56fc023003e2b7a59bc56116d62cd6589850e9103238c4404adf8406088a44ac8ed10f921de5c68b3710ee1c2449f48778f66240c18e8ba506f62b7c491853f0e162e8c4958917168a21c443b87950f1e23ac452889516692b7e5b58adf11d61e545d18b90974b1cac384893f06f62b7a59bcb8d17161ecc481837b15be1c2c5d1892b122e2d14438879511d62cda56fc5390a7e245c4918b4515be2daa5d1c0d509f92e861658226973f2c3444f48958c02183444a4b9d83da2e6e30885da973316dc5cbc4050bd11ece5cb89368f1301d43c487b2972f03ac5c64b958e8e0eac36a8594972713142ca4b9190e22dba5c7c8ab11da214244ac92b16fa249a439c87311d222525c6c70d12352e2e49f875d12752e261ae8736970f04f41a24b858cf201aa3fcc7930ff12e0e355873e8feb238c3fa4b81963a227a5bfc5650e8d2df6012802316352dee1f685d896f319e437f4b598cfa2d625bbc2c50efd2dd634c8b738b5e17a25b8c5af0bd92cde3a18b370ac2248a5b7cb45122d2db62d786990bd52dae2b0874296d316445b3c73f16cb2c744494b6396b61f225b0c2b701112b7e56f88ea96bf0fec2f44b5d90622d6e474880c914323a44504b598cfe01aa3e6c89d0f992c46588874096af0fa427c4b55902e23b441747d191ca1f425a9c189072d2d463a1849d0e812d3e1a387328fa7239c3e94b4b9696202a5a6c69f0e7d2d2e3ca88eb0e852d261ae833e968f0bfc2ef4b45804a00845a1c4df09e91fde3c787f696831c1c40588ed11a92cfe2b7854c967b1a0c0354b3b8aba1cfa59ccb1d10152cde3b68b358e821a644994b338046008416d82f7061e2cc6563880a965f1e2c45648158f262052596c79110f12cae27a8b29914a234443b4b2790f22c9644e88129647214c590c8e910e52c7e5738810963b23b44754b1b8b5e172a3f6c8e10fd9208e3ca88229633008c01082f68f5b0fb4226477f80ea1dfc3d648598f22216258bc77b0fa204b258ac40b0a1e12742f4477f8efe1f4c0964b1391022c4647188f0909b23844264b0f8fae20064638800961b23b44554b0b87aa172a3c6c5af0b9103f616d88eb11e21e543c6880b105e206c17a83a701fa0c42584c85d11ca210a583c5dd0bb6122c33d806a960b17742ed848b07e12c0e131864c960316c43288636916f23b445b4aff8b6218fa57ec485050a01aa57dc69314f52be6242855095ef12143974af584a60d02579c0ef01da2bba578c81d116323444584aef8412082c55dcabb000d2bb619f8aeb83121532574c13d0a992b9e3c788a495cb03ac1884ae384060c3a570c78b101a0bd256fc79510e12b762ef85d90c2a07c2564c00703ae2b2256dc36115852b66323864d052212140354ad7856e070a56ac7ad0f4301743bf87a095a71a4c2f54ad18ef2001a567c4630c952b360608acb800e2b2602e877911ca1e7a563c8ed102d2b1645585e8958719d4339806a9583118455fc57d0a952af61c187408823104422ec45d07892aee03a877d11ce1eb255cc7ad00e92ade1e08644956b035427f4ab383da1772558c029015a057409f807700d5) (ReplayFast.packedGroup 6 0x176416805c800f20b400347e9905a1fa23cec82d0f391e1644787849083223c4314075918e01d23c3c8c70f0d1e0e46387829013231c404478191c21e023f2c8e10fc91f1647087c48f7b23843de479b91c21e6a41fc8e7111120f6473885e8ffb239c3fe47e391ce1f8a3fdc8e50ff51fae47287ea8f8323943e047b991c61ee23dac8e30f691ea647187a8907723a446b447f91d211fa1dec8e9077906ee47481ba82b323a40ac40a991d202a2412c8e910491e9641d87a4905320ec41447cf90761f3a24fc89d093d1ec644e87b08fbf2274442470791be1c1a3ecc8dd0e0d1ee646c87068f6f236c383449f90d2127a23fc86708fd0ef641e83bc8f6b20fc1de47b190820ef20ddc7df037505663ec815881531ed405447a98f6e02a23d2c7b9015101d63d8807480bb1ea402e47a38f4601723c3c7a500b9001e3c380068f0b1e1400347838f06001a3c0c781000d32ce2d78cb295e700c45794aef80662bba3bcc0230ef134fe3498b989a0f0c7c6834cfb863e33ea078c03101e10b3604882cc8337023c0cd40c5804203120ecc02303b1076e01181da841b00cc106440d806a1032207c035081d0f6e01283da87b300941ec44c78126131a022c01f0089010e00f80428993024c2644047803e011a061c021018534e604c8d389997026c66544dd81361372212c03d0849107601e841c884300f42104423807a108a20fc03d083d0fd601683f4809f00dc02744d78136135a26dc09b09b5136604d84d881b300a406c40dd8052037206dc02901b5037e01480de85ab026416a42d981320b620d1c0970345069e04b81a6809700dc025404d806e013207bc03901ed03d601c80f4843300ec10c40f9807203e21f8c02d07e1038601480e085af026416b41f7805607da0d2c0970349085e01d8216843700ec10d43f7805a0fda1f9c02d07e50fe601683f883eb00ac0fa41f3805607ca0f8c02b03e132d62418cb4975300b45d44d3d83be07a413347798b5e16e42dd800703b61de447287e09a771c0c17281d90b9134e613f82d69a6f01a41b54d3591d61d02699c4610c89129e37b84a70dfd234623086bb0c8922f646888bc87130e243a04d3180920492697c6430aa134b6179880f91c6203a45cc8e9117134ae12982bc9a5319bc32284830bb1349e0c1833e9a4b19a4335806a9a47096c19e47ab8f5601d2690c28504cd347e2028cea854f0a9c152830e87170e2c2b387428f4f017444787a69a3b1c042e34d1b8dee122437e4d19898a316c60248cf857e090a44cc8cf11a2226268bc2db01d60c4c61485149a2b1e643bec77d000d211e47088469a270a6c14c830e9a230d1c19e4d0f8d323012686c3471a1702cc17a4d098e0a3062422c8e71089341e30f8d058a821caa681c4b707f6112a680c1c1067933fe47586da99fb16343704cfb809215040914cf983f208ea67bcb13183133d6140833c99e708242dd85ea99e31a8c39f4cef84c60cf2676c5c90db617ac0e282bf03f208e2675cceb0bd123b636c88ab91da22aa675c7010a2533a6478873e99cf0fac2ec4ce5868a0cf40af8ad8970b01d43d587968d0f19ec5c246858d0a01a43434ce38b92173c2d983d899c30b8c1c1832e99bf019c032868899bb1ccc1cac54d0a960a440af8af700d50e4e1ca80830725336e1c5856b0e85336662d8abc99af1c0c6498740962317bc457cb11115d33564f58a7f150a287416583750749334e15a826699a3157c2ca84910a1d333e033806906cd3336182830102ca036a582cb05005a1772665c48909ad33261718cc786de0c3a46bc8d70e0d33160f085da96c300ec5b04cc3805200b427f4cc192c2022265fc28906cd2d8e5b182f4997b0b6c58fc1d5163e312a65dc979011132e6384871114c532de2d785b1152530960af855097c32f846128c18965f10143838b2f0bd11eae47287aa963f2c7c1794cb58782119a659c5e9173e171a658c02902ca2d62657c707184a143a656c029005a1402655c1d106a60b7c1794ca985ba0bca653caf1061d2c8e1ea842f164613c2652c1c50f19328e0cc83a699430b2c3704c9f8e1226fa64ec8c919370b2c36f47ad8a6a1eb243ac8e310e9228e47188a28f97238c3e54c93992623ca64cc2cb075521564718854992f1a443c84c958b6e1a8c601482190762082649c8b10bd132463488646991f23c43c84c8d898a06642cb4c8b8a1e17a4644c8b11105321e04d80990d221a8c37d8667135d321663d883499072dd46188742990330c439f47ad8c261eb263fc69518b6306a3d6c09b012a1eb263ec8f30dbe31ee46888ce98f3101463bc4c5085d31d633b809b01321d9c30686fe964b07b42ff85dc90f321e459282f498e710145b94c718ca23042637c699080a31b659a873e98d703ac60c837b18520c42629cc53074931a61888af3061d1ebe3d7807498cf17e42ec4b6596ca1642632c5971137227444d4c6381c61442630c6990e7d317e2d78bea98bb1cfc62dc6d911d723ac476c8ed11913166365864498af1a4c2db85e898ab0b6c1794c53868e193c3984c4d81663132628c0cf060d313e19180d5064d31361e384fe989707543c647958f2a23ac624c37b0e8d311e04d80990ece180437e4c458bf61b2a621c64f0b8d14ae61688928833026c04a84190c0e14ac2254c418e1a26da61fc0bf05ed)) (q (ReplayFast.packedGroup 6 0x1cc02f896711e225f26f3c3d50b9d017e10f81d5065225f42ae805f1bce1cba02fc05f00c20d9c3994de792620e52587c12d161e09426aec70d14c124c6494866d0cee24c434a89348f8b1f1455e88f112cf203c5dd47c5957a01cc6f385610aca159c1ba88f1101e0d440ea87c511ee1e4c1a483a7074a023c1658d5d12ce19dc4b947c591e2203c1a888ef104a206c16e8731068e0bd419780bb017e04b43ea87c51bd303c41884de780e61cfc10fc8f111ee1e4c407881b06ea0d241d28ca9043e35626f2c4e10b7a1ee2039c0731bc7158438689e692eb02fc6518b5d05e9241e561834f84b2191a039c3750e8623dc3c988ef104a23c4407834906ea252c4838987195211fc1a780729013137c288447f869211460c983a6869f0d3c16e826f12e901ce478880f06a223dc3c988ef104a0b741ba83491aba0e94197832d19520bd403980a1035a04b43ea87d70fca1e04404878703b60f3c166855508a2196c261847e9bbf155c6ef4de189be1ee26efc1970b210d4616e83511afb030417a4d5d91ee1e4c477882511e2203c16e837506920cbc19682f5074a028409682971ab933766cc8d7d19ba2aaa6eec013001e00ea6edc63708e218fa199c7d30ffa094419980a10259376633885de9baf010421a4cdd955a33745284dd58cb6130c36c4cdd8e5e32b43de897d0aba26dc66e4dd3878e173a6e8c1d50b9d37262ae897c9afb36646e48aaf1afa15846e7c70d14c9373607589da8f7b23dc3c988ef104a23c440782dd06ea0d243de4dc9865237244df8c2514a937266e48dcc8eff0a843bf4dcd9afa15843868a42872b1ccc1ca872e9afb0b741ba83491afa1d0a6e4c3291b923096399872f052232b466e8c250cda1a04035815f02ca15442808dcb895632d26e4c7330e5e0a44194805f06cd371e6e0832e984b1ccc3978291195a3374612816500d62bdc2a880ad15f530961488cad09fa140429a848b07e601ac1e08c249b8b080c61b4dc387aa27f26e0c82911ed36fe2fd860d14f61a6453f4dbd8aae15543d04da385ba368a276c2f70e0213b42e54dbb8d322af2598cb311241326e2628c9a9b731384271877a897f155425f4c7f8ca2131463f4db7935225ac56a4c4d83aa22845ad85cb189a0bda6cccd9914e536d63518abc9b6708040fe8aba9b630d2417a4daf8a4a13e225fc4bf0b1d36b60e285e09b5717742ec828f03e136a634a8a709b4f2e2c26b4da593ea36045524da3869e07460e882f29b331c346cc4da1916223cc55e4d9f93d6362c53d4d9d953a131451c4d9b9136163a6ccca771406356c5fc89e89b2f07142ee4bf985ba2e441c1834911e223dc407881b0f262fe46544d958cda1cba6c9c4df18dd36465b58ca31b1f1e4c47b4d8b92fa0e0c1018d8a9b1b31bc51f4d8b986635626c4c5b71b0f10146454d858cee360e30685da9b030b2c1d24d7f8bf6184c51b4d7d91e223bc47b880f104a1e4c3dec2f5065e328c1d38145014205ac09680c50f7a1f526bdc383062135e62028a309aef16dc351883b1aeb23bc39f4d738caa1e7a6b8c6550f4135be06287830f7d35b61718d6499fb1ccc39783470c9e199c50682cb19fa0ea2660c093011e16524cfc99f198123a616588e8800f0f6c00388489ad70b7441d4d698f021f526b3c7c50f5d359641d88ee909f2bdc1e2848b0e5d103e01a8495081e001c4274d638aaa0f5c2784d618b5e29b26afc375169624826aec7d3157124861a489209ab729dc534856114ad3566171830e9aaf09543244d55894a12bc2254d5384c633926a8c4c3097a2b526a7c43708761be26a6c0eb0a29352e343806b07de177a6a4c2b50572070a6a3c2631a4a191a6a2cd250c89350e04384ab0c9a24041324d41895e12ac1e24d3b830e03da26ec4a509b934e6257842497f716dc5fd4c5f8d2618d257dc183027d26062d885c692fb0e0c3a1497994420b8c4bac383065925c654889f918be2a6a4b6c4b30d9625a6041858292cb020403e858292c31b8c374864492bb061c07c495995f629f2026c0950099255609f855092a703ac4e6495187820f8c4a44947802a251a4a6c067027d252632289010d1d23e60df88f8928f033c4a2c30506060a340f9493d88c6116c1f984f892430b740ea82f292230dbc1d2490988c60f12480c645050a193247cc28103e123a6171836f04060c3c5aa83a491cf080c1128c19005d239616d8d3a803724d400d48e3923a2392470c91911c5237e49e88e091bb249446f48db9272237246cc94111b5235e49888d8918f245446b489d921a231a447c90511392226496888e910b24a4444486992122212433c91110d1218e490886690bf2404431482d91fe217a01bc027006d022600e882c809f0aa469c404d804e013a025c0270095011e013804c805f02340174043811a010a022c08d008d00be0178044808700bc0214047805e011a009c013011100460088088801f003c044401b92ea006a472c95d0035238e4ac801a91c325f400d48df92ca006a46ec9790035236e4c0801a91b325c400d48d792aa006a463c951003522764a4801a911f25b400d488992d2006a442c94d003521a64a9801a90cf258400d4863928e006a42fc945003501fe03f801a80fb01f400d403d807a006a01dc03b003500de01b801a905b23e400d40818102006a01cc0390035) (ReplayFast.packedGroup 6 0x1e6c3d14cd596b620c4488407380e610ba5e9c2cb0a0213f429c89dd17a620cc42a8cd49c97130c23d86d889d713ac72585bf11a9392e2aa84eb0f4623542de87809c9301845564e4787fa1f12717c19702aa1642710c3ed1baf148427c4cd5878e0fb46eb8a408eff149427e406180be1dfc0308cd5150537be40782f499ab27ac4d0896305ba0ca43b38a7f06ea0d2466a8833106220bc4078825163a368c654832f065a1d0c0b8cb510e82071c0b882a115721a547104de389061542649c5db0bbe184c1f84b838d56100c6498b828f8b139428747bd81221b7a10fc0931aa101ce44a885080c31dfc030821f00e6279210fc77f00c2378c1ba874309d21ef2030c77f00be01843e2821e9b03137c28747c58ece360447888ef11ee20943c98ab10f8933f6425840c8f8b203c16e8a4f12e624cc1ba834908fe0e9417a8ca9065e0cb46d182c10142071c3e28cfc9b030b746c0897d0ace0dd41a482cb0e820e943508695106620c440788251b460bd4654832f065a02840a381c7161d36061ba8b6b1ab91ece26286de80c3018453a877f00be1d9c3d988f70f2629c4558c375120f0d246c047b38efe0dd43a1870d1ab501863bf84e9070601843de8dee80c30e0c27480610f7a1d02030c77f09d20ca43488e2f0f7a32b43a18b6b0aba1ecc2a5854d09fa13e424183c11c52034c0648ab1027e0184042807d120e32d2717c4e90f7a38bc3a181270aba1532722c5351c0938ce719854a9c8719942ec477f8efe2a0271cc8f90c95200647c85da8eff1dfc71c89f5100229426ebc4c51bad39062fc86770bb538fe54f85b1151938f61ba8e3b8692328a71cc4e90f7a1dfe3bf8a809c6f130432986d897db0d1c5f6477f8efe25f271ac041086138ce0c185509c63165423a85909c53057405680d88eff1dfc16e83290aba27d45558a730a9a049c1c18e291c5f0b741a48ca3065e38b641288309c5329cc2b08a630aba27642928e2910162b1c187871304062a5a715c2dd0a9a049c6154e29995a13e427e854d0a9602cc0ae80ad027e0f0424182f5010a01dc1a3846715861cda713c34919c11dfe3bf8a809c4b19b439b4e239b7a2ae2710c7fd04a11dfe4be877f14a2387e1c189748eff29442b085650ace0e0c55e83490efd387633685de92eb0b744ba4e1b865a09143234e199c2633821c3c387070a2ae26bdc2e31af5385e24084d69c2b2634007801300222272709c16f014604b2708c1750abe2ae2707c01110d1383600888da813f027c27385109c171a8c54b44b9897216523d9c5230a72272a010c021003e1ecc0814e0587da13e2700cca91b46071c5654dbf89ce028c2884d9987ce13e267ec2dd06a20bd405d812c98a7138c05d84f2966b22c43db48918ad22cd45c1405f8652366402f8a13131a284444889ff184a283a448ca11140a277c50783831c02281c6df84df1bea1d0c47888a311e631ec47b879311ea226c47788b91316253c4858c53112207240e98e05141a0b2c3508695074a0eac505834d032633f46a8858e9c0b1cbc451898b129e2634485890d0c9e199c5ac8a0b028616c45f285c70f721e7c1e78e08912322447024c5389be228c6298a0d112207240e9872f1146262c4a7898d12162434327866716b2282c0a185b117ca18d43cf85c70f720ecc704c2eb0ef5314e1658c5318412246397864f0cce2242703c5b1141538163858e03941a1a645044e018e660d1c5028df50e8623dc3c983a5059628346ffc6770e5d37d62b08dbf8e1a28026c2c83d157125662da85b30ef922466088a0a8f131584404405f9b320ca402f8a8313461e245238c2515011e2654289eb1342248c4b1832906ea0d24540856d124232a453c81c50f121d0447b87931b0a33523c4cdbf0bb619b433b870b12b229fa2b6c34906ea0b74405881316b6208c58e8b2d10620cbc19687410e860e9c1d28171054212740a282c70f562ae43c487db0f3e1f4c448819b025a15b405f84e7182611e427a405f80be37d45574dfd9b7a2ed46fdc4e109c61df21e5c7ab15721ebc3c0879f1b7a0f2a0e0c1c104c937d64fb8aab043f0dd43868a65043e2daa6f7cb6b1b9d33763f9822080bf33746cc805f1bdd25d61a489749bdf0dbc4fc8aad137a25fc49f82dd06921c3453384df1bea0d446d18ca905ea07140e380bb1bde37ec4908a909bf737dc2ed866d154616dc6fcc70b153537de30685fb155223a454d4def86920b743dc88d5104e20cc438832f08fe37ba6fac34905ba202c4098b5b158e208c596883106220c3c197847f074e0e9407681fb028a0b1c6f7cdef025937ce26f8a669be321e46094def8faa1f5c3c087870aaa0f2a6f6c08d0122089a6f5c29d054a088239acded0e69359e1a38127065d259e3d58ab90f3e36f41eb84f6879713841e584f080bf017c4fa89670ace15942b0837510021d0416e834912ea1dfe16e8977136a1dfc4058ac710460c446b380a3065d1dfe16e835105ea02ec4bb89b51ace1dfc40c4d6786220a9c6b380f08eff2094197877f0659259e4be880191e2203c6d1835105ba2c6447b879311de20941ba834908fe0e94197832d19520bd416081ad017604b44bb87c58faa1f5c3c088011bca094239ec0bb09e9017e03987c500be0b746f5855d0e7a259c41387331bdb0d1c19781270a9924b6385892c9bd7))) (q (q (ReplayFast.packedGroup 6 0x237a199c56906651f463e8812e9dab02ec17a4ed3854a09ec56a4ed184c2191a767ccad11c13b361bd830e9d9706240c183409d93038c0c6811a9d8f36e43f081d89d8b16cc2da877a964f075459348ab8596080c45585ea964f0f5458582f70e022c9a761cc7b17fd307626f80bf183a3062760c6670c8936ce2f680e91b653afe1eb83cf15953af625585509d7705f40d24eb98a3e13f2608c1d718213ade338866f00d53ad618e8eb381aa0c0a758c06700ca1a32757c513191217b2756cb8f0865089610180eb080a01045e78883110e1fdc3e78821044a04141cf83149d5718642264de98812102c55d497186c60d9403541038e162a6c3868a670e360b6c08183c7155e3ab44ee831f13f2080c7558a5509be25c45488d95154616dc397867715522cd46f44ead955e040c3868a670e3603ac1e382db1d56295426f80bf1d3613d4438887b158e1f3c188839d02013aae4df89411d4e29da754c8210e0d3a9e61287331d4b1cbc1af8361091601aa750c1370aa13a6e26f80bf10f321e427a4e5b89aa112a663c3bf08492d3e26a85ac963f157c6a64971953616bc2e082db137a25fc4fc820303aa2c6c44f88a9161a2b1c3fc89710bd60c4c111840508160a9c07780eb1cb5040e557870b15361c7c38d810313f22d3c58f8a2b0e66080c16d834705e6202c5638cc69d2f0fec2028e9a963f1c6c397810313f20b6c3858a9b137e25043278e97068e0d8458f8b3d15213a5e38d873282071c2c54d870d14ce1c7c38d8721063e040a5a7c1c503aa3a82081c2db13ba03ac74b8b4f0f92206418884f914aa040c080839d05e92d3e4ee8e9716b62d3c17a4ea386222b8657088189d4317745484e9f86de28aa74ec33f068a0a0c1b5410389be202c40988950f9a144c08183fb080a00fc74dc44914813a6619f828306893a5e05980bf09fe295274ac1770b493a4e14f81b1049d348619f834305663482748c1ed0bb53a3e2d886950b8e3a366108e8b9142232a744c3111cf20de43d54e878e060bca49ec4fd1c5224f42a84e858e8a23ac6104e838b4616b40be81a287b311b41ec4e6b9cd6171a740c9a30022003c46e4e7f8b6a0b7c3dc4ac9839e2b2273ec5b505be20ea73dc0350f4239ea455c8ab0db539ee24c817582ea2ae273cc31105460c4a73bc4e507fa144a05ac0b505c20bd273ac617009211226f4caa315362b4e2db8ad29b47174c2ea848c9aa30fa46eb4c6d8022004c01c4bf987de319a3e0c76b0e6515b60d6826f04a10cce34f840118d906be0d781da82e31f3c44340a180be0ca46a8817113ee1da4050855d1cea14ec19989e8828f2cb43ec40a185ba0dd41a4874311e2203c050853f0a6227045d589e481430d241ba82dd0e8623bc412832f11ee1e4c478881b101e161417a83a70ada02cc0a380a102d613f44f280bf03361f6c3e08de88adb27cc1a4837505ba1d0c4778825065e0cb447b879311e2203c4a5858505ea32a41d383a50166051c05081ad04de05ac16284fd13ca137c05f87b903361de43ed87eb041a30da0e3c4df13c905c66a882dd00be2fe40e3897b13722a9c1ba834902e1071e2ae82dd06521da42b68e750a7e14c4294853b0666071c52189cb06922ac45ae8baa86671cbc3998ccf05220d9c0af81630a9e16a425084d8838f0b742b5856912be26741ba8349120e20cc418882f101e209458e8ca905ea368c19783850e82071c0a38ab90d2a0cca2b6c2dd0b0a25cc49989b1069239d429f853113ae293c2b68baa9ceb1da42ae83290b4e1cbc39981631ce70a441b34c7183aa31c2593cb2709e939c639f8c1b0d322a4a6a8cd5113e939be5ec8e6d9702306a0b8c171120d39ae57387b68f7b024c3de4385870a39a63508740967b1a0459e4e6787aa2f626f6cded03aa2692732c1610b590f461e8842e9cc700a401685031231398604b809b0b59397e01a80310a25397634a87409cb71eac3cb802e9cb301744374e5787ae196c6e84d5185ba395c5528977136a0dd46a84e57954a0dd44838e539b1e1d0a6a8cd51069205c64198831105e203c4128b1d1b4632a41978171065937d64908a6a9b4b14bc7024d5186923692400c40509d717a4380850e88a3114455c405f89d6284c502805f1422394c3b38a0d1bea200263ecc7d0e81200650283750e8623dc3c988f318f6277c165898b129e242c1d283ab069a0d2c0c98801098a2ffc36f864f0d221a8434a86990d3e282c5048ab90c8e1e8447c865b140e17ec2ed480186ea1d0c47b879313be0b2c1d58193074a0d2c1a68e5511e631ec47887f51316253c48589fd10021b7c2618d510f421e6401781ff044920064c5894f12161a8434f88011572087c50387a10cb61b8272ac1990755394e2758a0e9ca3080c6ac4e4d8cba1b6a0fec5bb03fa17aa400c6910d2a1a645058a090cda17f440086469c9313e4700c3c11bef120c1f94d7f8a9a3356714850097a70dd465144eb80c227e402f8aaf1c921d9c5548349059639344fc876715520b2c1a48cd513f20d2465481c505ba0bd40598a850ece2aa44de897f127e2f4c52a8e51106620bc72984eb154619b46fb85da89d721d416e82f501760d4465481c51b46379427588d51c0213c42db83c707a235fc2ee4e5389be1c345334e5193f2393e165891097a727e45e98a849c9b2a4466a89208f37) (ReplayFast.packedGroup 6 0x304a6f5c9850022004c007888e9bbb0b6c1874d53898615544924d4b82ca03626a3c9df1412283447489fa9a8b29747288a1895ab0b2456a47c587621f12692c737068e0eb2004c0091d4d34360048ea492e300244b84c6d801231b259ec009167933960048eb6872b00241ca4ccd80123772661c0091a9532b60048d4696b300246a9407f801201fa4b2c00912c92cae0048d4480fb002403e4039801200e2040c009010100ee004803a807b002401e468780121a1a593c00919c92c1e0048d2495fb00246664add80122d6256dc00915f92b660048b069597002456e406b801201aa564c00915b12b0e0048ac29283002456d490d817e066448688fb020e37f449cc799008924d624583f2926314dc06c492d89061192494c28905ad21a60af813e90bf0a041324175892605d241ac8db0012217c5618365106a1d743994835801200ec42f8ac306ca199c00d86730cea19b4327807d00fe00dc46c839705ae0dec41a8303060205740f98733169209043b488670c12187c46e8889118e1a642628cd8906b00241b2801b007a00dc040831d0636223c43481f305960c1c06b83f70e661da439388dd09b6111472a88c71d8620d21bfc56b06fe1d1a492c5610b1d24763b0872e92330f5c1e78ac8922b1cdc68685008403144c24c851083a708046f585ea8393074c0e48aca82a7137c27a81d5121a0f3c17b82fb0e060b840a985c90f0209f43d1490d839e0b7c17b490581d604023e3c4df017e1f1a47fc6bd1da11f1e1ea8b2b0f8d23ee1a981d705f5203644087888f8f0754593870316151b5e351874087930f242d985ca89370afc1d243fd8332040218ac4df0a250b1e2a581b389661912006c2a3001900ae3cf87fb10ba3a4c229863e803b06cc0d582f2801b0a641d2400b85ce138c41d4009801a002c004801d11b500a62cb80278dae0eb200ec01d005200ac013890d0e420c12016c4df04490076004800b001a009c486801d05c600b443342c191e203ac40d8314854f04ec2a6406386ba0c1a00ec00d0016002400e836f10ce009c486802d805200ac183835d11bd0076013890d00520034005800900560a9c40c881d1036228459088b1106624e4182830706360c741a38869111e0e9c1d282c105960b1c0c78195126a018c3858889005a24a42d78cc311fe23ec00e85ed0bd6126c55c87a107ae2c6c2e381c908fa37ec278402d805a00ac30685dc854f0c3c006800b0012236c031c027121a00a4006800b001200ac182831b125a21a2013cef312820dec153802700c623dc3c98ef680c73bb448e8ef3128224c45d28924804f0a9c77e8eed123a24c44928ef3128215841bd87c7120a018c0148027103e206c3ef8833195a246440480e31dea0472153ceed123a24c44928ef3128215841bd87c7120a0b6c47f88fb0052009c00e8f01127214e42a08919122a137c1538819103e206c5908b5b0fbe226c41988f1029a202476784bf04e61d1c07180ef0f42046c55c818d10190a9e16d89310f8e24147808ef312823bf41bd80630052009c18880e3023606340d28177054e23dc3c98e7a854f24c40318f0100521f1c482802705b63bb448e8ef312820dec18880e3023606940bb818d01da0c3c5e48925127214e448c84df0a82245477e856111fe23ec006800b003a002443b874710ce0a9c19f8e7b068e20cc407888105e63b3c28781ab07f93bd60c68ef503493c06006800b00121c8446d4eff91e22e9277eceff02f61f1c48280270052061477e4eff92623bb43e3890500c600a40138009034a03e477ec11d02363bfc3908eed12623bf277fc7c7120a003400580090a82236a77eccad0a853bde49887c7120a0b6c0318029004e0c440718ef7023907461a981d09df70e3419e427386a609cc1794ef981761e9277bc18d034a05ec77ac1771cf5330e66188e09de71c2449c4e7b801a002c00483a7177e0d1c73d4eed8012002c0068eec9de31e6c0214eef8fca076a498c009001a002c49888e31ddb1c3446d4eeb8fda083276bc2bb072d24c676b89310e1225025eac261071a0d12498c00d0016002446f8ed706f6003400580090f8e2414282853f17aa0c7c43482db12620c3c496c203125924c63b4872f0c9e3bac006800b0012206440e8b5b18f60bcc0ea8929126219dc610801a9daf0034005800911b535f61aa8d7c9d9f15a4200850e977f0dbc5df4e9b8ec21cca73dc33f10cd398e3c3888b0ab12f56014802700120484092817982f203e23e3c009001a002c3e388da8973157c25c47c7801a002c00487c70e1a238a3e3cbd5124a003400580091d9e03ac0cc82db11fe007405f84df02021f243e38b2116b62b1c44a8bb705ea0c4473c88090a2615542ab83531cf52f5616d800d00160024386891d01d63b5c3b48e63017e3bac60e82f517aa157440988c70f9a14ec080818d0b4d2f5605f84df1d360bd44058813112a1f345ea4eeb801a002c004834711be3ba63b487329a2f101468b4ee78d4e1eaa415c78710550ff61fe8aba9cc70034005800911c214c47314ee58766114a771c82106253b8607785109dbf15fc2a54edd8b722bca61cc6930b6e30e223fc37308fd2dfe34f8b7e829f0eac0a783a482a311cc23a8c1e829b054c1d38151029a304a0a9c15702a6304a76dc1cf1bf53b6616282a70db53b5e004800d0016)) (q (ReplayFast.packedGroup 6 0xb8c18b4f4b842208fa7a4c3831e8f20ec477874895af01dc231845b026e04f40358ad700fd3d1635182789e730f54786c40519653ade17189fa9d1f287c0ea89e09bd302bc09f4c7787aa31da636c077001e31b26dbc5af0b8d2b3627081cf1599350e12e833c999b128424084da993f2ea42a54c75831a33ea60ecb3518ad0ff605f83fc982306940d3816100920482606c16506d5302626f8caf0e0e102c204882118d101ce26f840507aa13140398bac97f314ec30f844295c32b845724b41968224825efc0770022004c00788de972b1124225848707ed2d861e38448937f012412049bb857214a603b85288143087405049b78ca23a3a4d1c73b13450186176806093670b6c60e49af8cb23042362c07702ba01aa361c6c3010e1b124d5c7031d6d028639d80a08393008c0e44919804624624d3c0351bd1268e17680a080c31cec030499b925636da4cbc5b11e19264e33c8bf8881f0edc20749898966350a1ecc5b7181105d6049817487670ecc1ec41038e12040a0e0c2b10381217e0df885e930b01dc008800f002622223d6c07716c114a60088ccc8137294c557878914c902560e283c70bc101e61f6850080ef26dc38689b70e1601e44d3898913261eb44cb89af11e226fc44085291346026c04a899b00ee112c4dd854118ea26144d989ab193d26fe4c4899300f2269c30989b6935f3ce44db49ab81d606642b08b950f1126264dd8079134e262463a89b693132f7c4d7852913761cbc3ba870b13662f7c4df89ab0d32262429489af13761cbc3ba89a3098a0f1c6068f438ac2101421784eb10a131063ba872e97bf26bc4db8bdf137526be4db87091e8626bc3278529134626cc262870d1882266a79eccb50a9526264db8989181931064d985291e8a268a4c4c529134601e44d389890bb23cf44d984c51e8626bc3278c4113561c3c7a2c9bf0d2a316c6034c9d91f20cf2620c98900f2269c29489a30bb2193c79e8f43136626bc476c4c50d2623b469f498980f2269c620899b136e183430a85fb136626244d58c9f080a14a44d184c50ac21a642758c9c9e8701e44d3866d13753d063818ecc9e7f0d7471240d9802a036279ec079134e19dc4dd4f3b8d3a388a79cc52913461c2438689bf174a266a79bc31906093cce1bd8ddc9dc73b8c45a407980f226da415c1bf03e50d5e415835696bf2d7c2224f13970a010a68ac53709f9263659088a113192c7e3c98e4e8537010c05d8d148117102c58f407b874e0eb414d82cc80f3022c64f40779336137c1fd807900ee01ec4cd84250a1e0f0c789431385b60c4a77fc5b50356172268ec5af19c722842e34c8785b62b92623c01701b12f366188746931b3474278494384ee09f41d648fd88fa11dc2cb427584ea0b32457c799005d02662d785ea811702644c4808b04f23bfa20cc65d0f3d09e61bd85af040622bc2f5409791e22204404408b937626dc04b808b1355025e34c89b30ece321a045c9bb0a52268c04c8989179a23c44db88f70f2623cc63d888111461a441bd8943011623f462389b305961a7c35086d31caa053c1d583a519422ffc4c281930986162c10f89930f5609e41a984190a82210c671898d012e266a5e6cf33179a26aa79ac6670e6d2f362948bcd13453cce4dd86991366321c3b389b69e5f1a5469acd3518413cb638e84f8982f16bc78c40998136026479689b31e5e1a444db861b182e1bf2797c9b706f63cbc3a04f318cce1cba797cf2d136623c430d852913461c34385899b135615842d7870b13561c344cd8c2f1102026c04c8095100217a42f5899307f607e47974f2d86f614a44d1809b0132025479689b70e1a1c2c4cd89ab0ac21d1c4788881185e20045ba8b6d13260fec0fc861f1e5f112c39082409e5b1a6477fc9ab0e1626da5cac37b110e22043c9889711e22e52631c8811dfd14a629489ba854b0a9455c495187ce254204bc4df012e025418e8c6302453cae0cd83aa95ab0b1456a4db3880a36cc4284e6186ea33dc3a143898d420e225d0c0e90ad61442020c041174122961e388a48927124c24e86d88a5314a43b489b698470dec572487d88c6152a294c9b70e12398429889970a52266c26f853f130a14ec4c9872f0c9e026c04b85a90aba26fc61189a707aa137c43e85c70e0631aa43ec4df10f9308e4df8993133631d433689b3135e1a546c48c229e530b8c5f94f2784ee0e92369c64f0da61cdc1a383a49e4b0b6c17a4f23827a0d0a72cce59099121b643684c89e2715747894f21819e140278fc8b111e630126c3c4df1b0d3c761a382fa96cb06645b24f1b827a154278ccc2f18053a2e26283d50db23a2c2e34f1785c62cd278ac2e503f63b32055c123024a02ac07c4f138a96267a788c44b198e1132787c35d06793c3632886349bef2adc6fb4f0b86de0b8c4888f099c5a0cb2783c2630c953bf6182830102ca3bf2782c3011e070d641ad806a9e030c1418085db0bba05942458efd852201aa56bc641051e2b5c5934ef784c20cf415d86469cd30a6c7344db3961a2254275850f0a2a1aac38084e509ce36ca275cb0d112a13aa77ac31b063a012a779c52309f13bb6399872f06c22b72767cac306ca1cca761c5010bae0c1a75ec8a3101e3a1c2e54eb780160b943c04ea78b863a1a752c0cf01ae050273dcebd0a9939460608ddf10e6) (q (ReplayFast.packedGroup 6 0x1754827905b002204ec0c4854f196a116c13183f10c8e17f430786caa0b70adc828c25d0385413e1c6838f002126de4aa8feb00320db41e38ba907ea3c1c2a5818900220e344db90510c3e186482790598aba32dc557904d20af1d0c47888a320ab171c829caa10ca22a9a828caab209f1cdc19b8550936f180c303860b155a2a9454689f5136e2a7a826c9ed150e2a2436b904798623252800d0011529410e5268a49149e292c4f2869504f125567f59043208e184c4aa8cb5209200440c490491eaa0042825c7430e82403434c900ea0930aec159864692ab25542a8815f2041411e00c83f71752019c4aa5045996e157482390450b95411e80e8a90a08b227c58e87431559410e00c83f100ce120c4aac955208306240c0854e92ab00544aa503f82ba04fa81ec05f14512ff65338a9b17fa290281dc43b09f940e65048a01141634fc4fe4feb9fd6021c0428390a06f0484091816101bd40d62db85eaa06729ec5108a091c76274a818ca25141a29fc4ba89d6a05f293c26f8a60a05b29342db8a4a9edf3dbc4f5502b9432137c50b5027955e409c814ccb7114630bc2e59024a04f23c43a150259512296c5438a35080a0f62811c33720431cdc555501d996e4074705ce0b153d407e54f8c81152d40763a088f11146172c5464ffd810e3ff280dc6151ff940661018c809f230c6c7c85007947e401c553501794b62a1c69f8a34a02b0c6c1805013951e2a644fb8a1107370b6c1cd5011955e29942b08a829fe73fcc52d500f94f6158452e500d955229842b08a7ea017101452f5009953629ec52e89ef1526274c6038d8f1ca9401e5578a6515422a0c54c8d0f1a7d40165548a9519022a72801ca95080a28ea800c9b715253ffe5538aaf14ca2a845478a830ca2171c5c08c06996f32dc54485b7150d3ff610c81c29ff705fc0e14feb9fd63fda7fcca630ac22a027fbc087010a0e5a7facb810b8d3fce2b08a789fe30c04183831901b53fbe2f981c29fd715f47f58fed8e122aaa7f5cfe908ae3e2a7f4c54f066e1cda7f3c81913b2321c5314fe586c201aa7f1c437090e0fc27f0c73717bd3f7e09b816506853f76577830e9fb704dc386854d0af63f660078e0c9faf0e5c19f4fd580d6116c5954fd38c8e19a45838f599e063d620bfc2b7072d02be0bf80af01f13f4620284df085e21643ec422383aa088a7e7c60f16f53ee60088fb8983b16dc60e4acd9616314c27b8acd09e13f3673d8cb50aa13f2e399872f0cda2cf40af81651f9339ec2a88cb50a0137de5958b071bed3d2e0ef8f4a960b17fc0f08b04914b31ec42b86d9114a10ba7e3c52517453f160cb81991de13f0e3af8f8e98e331c43288e8c9f83166c27c4fbf92ea274a7dec4d90b593eee15686fa8cfb1cbc33e87c09f73003c00988d89f6f1bf437a828b05a91f963f287a29f6b118c1324fb38026003c00888e29f631eac3cb80449f5f090411f828705ad3eb603583ef09f13eae29984fc9f53079c1824fa783de3bf42ef412b8aea04aa7d2c6b505a21be23f5c1ab053e09bc3f5459396ce164a7d1c0eb07f93e8626f8cae9dcf1aa477343d182a20f426c4c6a31b113e7e06883029f3b0d745c4830301a22b727cdc54d0a9604dc22d806a8fd708343f581da9f33206c3dc85b918d13e5e1d28b5d96ba0bca691c35f1a453e565e0821e9f2707842ee4c818d4632045fd4e55859639527c8c1df06013e3e399872f0cfb19f44b8425f84be00427c6c343030205027c5c7371f130d847c3c35f00d53e16399872f06c22cf27c1c75f1dd9313e62783069f031dac7764f2784fa3c9a7bfc8ef104a33827bec25706793dee35986b5001d3bd60648d1480ef01dc77a4efd80ee3bf2782c0771e093bb603b8eec9e0301dc780400980ee0022686c0771a1925c603b8970967b01dc59e4ce580ee33921cac0770729309603b8c24998701dc6614cad80ee32b25acc07716b12cae03b8b2a802301dc008400f80ee003a009c07700251a1e03b8686964f01dc5934b0780ee2c1a658c07719612b7603b8adc95b701dc56d4ad980ee2b62025c0770095011e03b804680d701dc0354ac980ee2b22561c0771585250603b89409ef313842718aee9eef199c32441298f4604a43d74f75851e0c1a706c0770026383265dc0770afa15fc65d4cab8efa32ac3d04f7380ee07b474885dd09163bf27b8c37b15513dbe1018a7a9edb0dec1884f0380ee3c0a72cc58f1c5e39627b5c0771586191a707c0770026383a693c1891a4d0e6e10185af03aa172c44f88a9158e1fe440a830f04420e6c17947f1859639544ed831d074a0d1c0a789b912f624ec2d782031d660c0452981c504421fcc3f888a1161a2b1c3c685cb0bda0c3c32d865d07623da64d587a29ecf1d1c6188098979b1a645e68b6c9ecb15846354f6380ee003c009883484cb192c32282b504c939361648e4c90cf01dc008800f0026219a767c0771d9e1cba687c8b111e6343a7b0c56118dd3d7e2028d3f0f4b322428a445f8032117c133412b80ee116c03581330a9902e63d0877d017204ac3d24f5d83c235226f4c17f1bd13d6e0c48f549eb304dc1a149bf8c3a26fa7abc04901553d560c0854c8fd71fac3f048e58f3e1e8c3d587e511ca3b623fdce930ff61e7a7a9c64f096e1bd27a8c31f1a61385e2508e169e9f23bc55e4f4d8706) (ReplayFast.packedGroup 6 0x4232851cfcd09fa42860c1903e928f2aac84e855d212638042a88737024e0d1c5568b9111de20946708a2682f304944a381790241427e5148a991b6a2a8284ec54b211e2ea2747ca1f14463a3c2d885caa1370dd450f50999c02152a84bc375145142561ba8a22a127303c5555091801e04fa847c54b204e021465a508d8dde0af2845d08b0d321a54549508b952a1a8c54e508991e230bc83144b58ae212d2843c60d0c320fca4aac2b3055a0a4a19dc3c10c96412455b833b0aa606244aa4bd98c922a3454f8bd9154941de308861d07e541d65328a11190e276a81cd04904b6191c32584610d95400619d85529fd32ab454f89f5152e421c5524d1780be28744f08a2b13f628545108a19138a080c2b08d169fc341d45334fdb94a6137c5324fbb94a2289c54f8a63152e283c26f8c1f0b6e0b740a34399810a0e627aad039141939965508a3f14ca2a6469f8aa69c1b070c03f4c45865e20947f349558966004a373ca2914220d243734759816201f23abc2bb1f751b9e5148a99154e23a44fb4399810e0e62324c8a7165a294460f8a62872727bc8008a86872325541c983910eb21754824864907ce3d6c1f683ef0eae1b9c841808120ee18342fd84d90d96191c12d806b0e2e3f6c38e85831cca13f2373c75720922ba47cd854d0102096c19b864705261b9c2f886ca8eaf1d5c7cd825b0eaa191a324c3930eb241241c889551c1a062484186490c260f8446d46499c1a06241c883930eb241247f0895520fa19242598013188a41da706c3930eb241242ea839112aa21f4574854b1eaa38327f0c75707220e3c1c98759209217544aa887d15d2152c706c08108b6324c7064de39e060c1a3acc3910eb21cdc1af8361066e378c03547598eb23d6c1c88fe11fd2420c1c9895521120f7c46f50899c02154419d864aa103187c8094fe19eb60e441c9895510fa2ba42a6807f01020cdc7f0475987220e4c4aa8ba920823c6c2a590810c921d64259801307ea020446d86190c0e1b2a324c64906761542840c2bb156e01fa83bc00f11b531163068c448ea741f43a983f087233d6c7f48390a04f152c2a68e01207e40ea7f4d049072525366f788f08ea701a4132439392aa25342ea9027072641dc840872f0e6e0d7c1b0806b09063fa43a98396a10f4114842cc310dad42064aa894d0baa0e4c83b9081204e0e5a83bc08705660ab465a8f1b0aa201fc19b813707ca41da841c00f09563c6a840d027071a41fc2be8bdea0ff2ba4835854a9c6b28e44f88a9314be38d44ea506395422a6464a89f6987330e48318a0098730b6c4d18a23205628844f08c391449418e50689fb141627fc4ef90631411362626f8d88a0fb120c1e083f0a0f7289c55689a3141d35166a289e6936f29fc53d8a7d208a27aa1c9c9b7072541e65138a0f05ba0cba83bc29300d541d650c89a3140141ce5518a411552299c54d840509be16dc3498c8aa0e325d44ed4e35880a38d2837caad153e28f45318a9720db1b5c2028c3107b126de3ab89b68a3329345218a2d1496272428c8a4ea04f021465a904098570b746154abf80be28aa4dbc54d0a96060465a8087072125364a689b712aa3f3409e906b0a96157419b8737026e0cec7ad836d078e2afc1cb8ed7010e0ab403f83df07c601ac149906d15561c2c0e29026a0db15bc38984d70e1a1dc437d8620957f0e3455f506b996a0f040405069865e38b45e94e8f9d1e27ea832c8f120c3228c61785c72049417e5508a1114ca2a644ed86a3190e30cc3a450599e1a2a6a4dbc9b70725415e55086a3153126de3ab89b6993f28d45448a8714b614644e84bd786320c0a26bc439090e135a4dbc94d1f9a060481f854b09060f044db494d929a2ea464f8fe90e5e1d4c5eb9041072d327e5eb836d078e4164555905f193e15743859056a0bf2f5c5558ba92082408c30c861b07ea0fe400980690a9612cc38b82d50df541665d49041157f2afc5ef504584062b4a5ebc94d175225541b682bb071a0acc15685510a9604f419b813700fe1cdc5eb502990362f1a5ebd023078e40a41ee806b052607148228bd70c0e187c82c4bd78aba2f5a822c6190c064112814c55d20be41945eb870b155e18948308743202a23c40e2902897af38fc5eb50658aba1c4c82b505f8df61c5c555494da0be2ea4820839917522afc2a88013001e25341fb505f9752152c82f9065072521a6434873697af2ab43a188f111462a3454f8bd71549419e0af8de8a0cb1d4c397505f9752152c82f9064a07f02b481f5065975215442a58393010641742bc8aab0c0e187c5148aa114a62a6455389f714ca418e17184df1871417e15682bb20461bec3a98392a0af32dc82b505591e2228c82a8a8ea0bb0fd41fc80171299408e21c848707f13fae033806906d125567f58f5b00224174811904912a9408e2ea905a92ab41747f589551eb600441c68fcd066e1cdc65a854b0aba04dc15682b305760db41e390230e16417c830ccb72026186c82bca8f20ae2aba82fc70b00321c5c82f8f910c4a0fa403581e30525417e30c86fb090e0fca811d05d20463f3282ecfeb1eb6004415987ad20ba17540e14f5f947e2a8454c8a65154e276c28cc0eb1ebd107628c841ca0a7414c547505da092020c4aa8019002a3f3409f903f00ce26de81d83f292ab3fac00c8955136e))))) (q (q (q (ReplayFast.packedGroup 6 0x43de700871d21eb429c27e4dc79b8e09a430f875321e72abc878ca99151e2a9c4fb90ef8d3209e261acc35155d437e134875307ea181c30f86191752371c62c9062a18323c45c847538ea6402e1348cc98e2e1cba4dbc855185e26dc80583d917f633248018a60999330bc6648203080a279a839ca2b15362aa447489f89fc341cc52a4c359d6e28a454c8aa713ee425c10186991869345e4d18a0d1412277c1018699070630d661a8abc98732afc7f0805f142a278450e8a21144a101468782030d3217ba601cc0313bd1d4e61c875307de09a430986150bf618346e38d1720c7418c557509fa14e3f3465a9067810a40fa68bc70d20ce14e42988d16a0cf3adc16384fd218215342ae8a9913ee37145574c398ea609a42fd860d1b8e30e462c8e3320cd316686782c718b130e61348dc70baa18342fd86130ea60fbc61c8cb5010a419e7e6903f0e3a13f261cc46109b21c7438687170e3e13f45d1830101ae43041b48e830a9a0a0c4b686468ea709a430985fb0c1a17546e38c930ea6184c83e85d50c2618542fd860d1fd6419c3868c3921bd419e85383069b8f1c241344da1950e27bc4908a088fe327dc5fa836f103620cc3f84cc9947241144f14c7990162b1c5fa4c45860e0c0418e80da920f1e4c4834bf58406332258fca9914ca2a9c5418c79147d107e1718bf484d309a46d08c45083e2aac39b85ff0bf20d1c5138a9f155a2a944fa8695157a2c7c47b4da1988a107c1348aab0e6e427c1a38a27153e2a5c55686a31b420fbc7e68971024e283c16e8dc69b432ab454f8a970d46289c83e90670c2236844fa5067944e0d1c55285510a96049c2ae8f7f1835371e1ba8dc71579107e1348c451556107c2fc85ff13ea2a945568a270e6e0d1c1658e4f1e1620bc1228b1d0c8e1a4455e441f84d231145558737213e43bc30887530e5e1cdc3ba82c7083e419c38a50ef8e5e1cdc84f83470baa18a437189610c8e120c83e8245050625c4661815f0a9a15745138aad141e0dd416e90ad12f9427e30b83eb0c1e25c483d5063a0c630c484f50ed944e2a7c4fa8a970d4636866d08c94a1bf28ac5518a9b13f237cc17182030b6e437c3db50eb94f636d450e50e98a662e8a84ac743212a1a8c86e50e78ade152a872ca2707063fa2871ca2513462832870ca231346282a86fc8b117f943761ba8a20a1b73fe45564df39be62952865d0cb0e7d40a681488f0a1b3034c27e4e0d81a63eaa163c461058d097e12f8e0c836711840d950d18ac22862860d0c1207d419e2b7851f20cd1d4e83e83f10ea6191432590cf00ce005486880850d95435e2b790678a9a419c28e50d392da152a76fc4610ae2152a706c647137638343654c4584d22aac3978737181e247486b8edf1a8e1c443a6854b090625c43878127068e0f1c62290d2a0172a4c51c8d9d201610ba622c43b087e185c6224d478a9a15442be8cb4988b0d1c6a38eb7024e057c81f80af034a311286bcaab0e5e1d3455587370e5e15342a5815f090601ac141874b1ed5434e5138a3d15022a5c5318aa5098a10141b7842f10a6209483c4c45823a289c1b78c449e7b297460c89d284ef1b7c13b86d89dbf15fc0428f3c8d6315fc0428edf0a9a120c65a86b1212143360078135217a01aa58ccb191215046e191811aa12710145f54d4594320dbc6a24e95998226826f4c7e503b110e6171883a84d32aac1348de91c66380421d84390e5e424c3ba85751d2a1532849caab1bd238cc5d48e01087613f43978085196a116c2bf874b212542d6105909d81da269a6f4caab213a42d48668de90e6e1cbc81383470b36157427e80b3214e116c4b88eb7144e2ab4507894d12f937a685a90cd15560fdc1fa8ba900ce10ec21f854b0aa2429c6f4855d0ade1cbc2cf811d218f289c5568a6314a22764730c4df1cc142d684e8aab04d242d4310843b218e1cdc1f484fd0e5e409c1a38971016640fc3ba8e7b0af21d448558eb7144e283c46d8ef506de0bd45ad8fe6a18f2ea4863854aa16b427446890b5204e1c4c3878582a13b2aac84e90d30ae615c42b78cb50aa2429c86c90d70e294366851859b0e5d435e1fb83f500ce01a421d843f0c1604fc6f480150e5e1cdc2cf8367023a0c9c4a250d39556427413490d3188143564d989d8a1a71d3439750d1827e097c259854ea19f191415a864aa19b15cc84c854b0a9a10ec21c8ba90b4a05dc81350cba1961a644be8a24a19725f451050c9841e070a863c3f71752019c034855115f6005413250c594ca294c5088b4313b5430e0ee81c2a183020c3659090a17f020c36550bd8d8242ee12a8646a17304e403e50b7869e01aa85ac8d107ee2ea4034864b1c66097c13250b383d20c02857c56f0e29423e851908ea0ef12b465a4f7b8aea15c4008426984d242bc83b861d00ce120c84c85511c662bec7bd8644a1630e0c4be8dc1066142be13490a508762aac79887370dc642bc1f484fd12e205941b382831ed542be5d48644a15b370419650ab84be191a854c187016142460998139212201aa853c54b21421542852ce010c4e1abc32250938a9a409c36280ad21230d3c03e508d94ca2a645d68a3e9d6f0b6c75b494794be29f484a8b6a84d32aac84e89470876428c1fb8069175215440338afb002a09a430190930c3a0e4410b8715030615dc848872f0dc6) (ReplayFast.packedGroup 6 0x3e438e871f2116048439f89b712dd097e6e58db2842b0f1c306861b0c02404a0fbc12504d207dc1918ae90a9615347cd85f302760a343848483210e118413488df042a097a191c125199207dc1c88269198636cc1fa839104d200ec2a48ba91c0210ec191475982ca3a721fac39104d2049401d86130dde41f42a4871d06473a740b284fc83ef09a41c88cef0e6e07dc1c8826919de1d646d94125824a09a41c8832311a20fd26d9cf1b11bd330e783854902310fd60928269072233bc191826907220fd2468c6ef09061bbc2a48119068a096c130806b02ca236c854908287eb0fd43acc549067d1bbe2a883390c9512d62bf813d17aa420a191c12504d23e6c12d854d0276152c2308391067a2ba414688db16b23524008412591a204943ac832304d20e446618dcb0aa238cc55584b50c3a1cdc68683390dc61bbc26b80110aee43e455644d7841e0af225acaab198604943ac84d700761cdc2ae83c7068e2ab45078a9f13ea2a3425a8a969987234409282690646135c01d8391078e426444e861d04ae0cf41af901291ff137c6bb4771a1161cfa358c0af141e047452890d514c5135e09282690baa0c8c46886110c1e1ac426b873706be0d84661889d20fa154419c81c303f2157480f8aac89af04942ea832311a21844358826911fe372c719871521ce15dc26b877122091ac613486b111fe15f42b9874d09ae441247fc54b113a32d412b8ffc91a309a409287591556310439b835f215e22762a5854d090604dc035488fa1161e423acc26906460e443ac854b0e9a1cbc55547599a8e04dc241806b04ae0cf41af8aaa864709a483f8dcb07e908ce5c7806a824b09a41c8812511a223fc11987590646098c008813b06891d66301860521490c8e092826907220c8c2f887371a4619141b0848300d517ce1348b8f1f350c8e11982690646182c70083f4864704941198269072218ac21d81f70be20fd432384831752152412d806b09fa059419f4233824a09a41c882330be22d62119c12504d223fc38785fd0bfe01342fc88d1007608cc712872f18820d1c1af836106463e6c035855d0b36167c2b7857507de420c70a8fb3015623844d9888e8467049413488ff11a20e4411983f50906152419f8345050601ac0b28bdf030e1d621facf1b11b508ce13481f795d2237a092c2690076049411986030c0a38041f98fcd1e3601a40fb88db15561cdc19c8fee84670494134839107ea3f3409d813d0e1e22742f9860b213208cc64f4cf598361a5467f4233842215c4008821504ba08cc88345f39f9a04dc31583e900d6095c19e828d0be62bf244ec3c720fe157444e43f5824a09a401d83c707ee0fd45d480690c163c6c719854b03ee1574387889d042a15c464fcc4115550856828821500212276442801b11ae39bc46c412584d217540928fcd07de04ec09e813700d617cc57e889c971f0d7c39b4afd84ae070a44ec08115f904962fe85ff009a09a42fc85d500760fc483e80671e3615442a580df0aba1c3c38985f315561cbc39b8c410b36167c1a38339064604940e1888f11c222744d988e295fb17cc82888da92df25bc54d49b7936e23c24b7ca9506f640223b7ca9b13f22904533822513b91d4e51c8a9d1ec229f2394cb1f171e399225ac1d50d463af4674422b84560af216bcaa70d2a2aba08cc2630689043e7818cf51bc500ee835871d20d61c2c01d84fd019e0b5c134906b02322e241c8810f21321c24386896520d60f1c134803b171204645d1839109fa043c84c855d1c021c2478384b50c362abc2a291030e5227dc80c8a988e5326b44b78a39152624bc4ea89f11b6638d22a2c37b209912d665b8aaf20a6422c386873f1fea0b6664f8a8a821f033c06b810e85af41ac385803b20d614c427e80cf01ae0e44874826902322e240878e0107e6426487384870aba237c5c48f071d061db47af41198baa0fbc38f8f04821f0fa4781806b067a095c46f403b872209a43a98b891e3643f421d8fe307ea0fc403482d7007617ec2fc85ff0a86151416c90ff0e1e1dbc46f810f0b5215c4884410f821e04647d4403b84d20e443a990fd08760b5c01d871d0a850b5e28d854a807743f421d83f50baa09a41c887531e3600ec394853f15f900ee1c882690ea63c6c87e843b07ea0fc42ea80691fc600ec46d90ff05ae152a210c307022a0c0216bc5710b36441201dd0e70a8a108478d862906323cdc089803b11b643fc80586c3096a0044107905080773c1c867803b05ae08e287ec26907221d4c78d8b89078e43f41fa906b0c32187c30388df1e0e443665b9053151e171c45088cb13ee2a645538aa122171a4c61051098022085412e91078be20af2882c01120a2352415586faa20729744f38f4514bd440652589e51e8a293287fc13b0aea153a87ec26907221d4c78d85d520d618342fd86150c26324c026806721fa152c719870d0e3e3aec0558afca1fb3c6c5c4870921ce43dc557908b21f743843c85051a0a2004287cc37b20dd43de783808121bd438e845873f21c323c46178e64a1bf191486786caa0d709a45c48aaaa01715cc2a5475389062ea478185d5067a0cfc6f1813d0d8a096c12b906a84d3402c134870b0ea5371e02f90e121c6287c4f089fb0d2a31c23a9c26921be1d4c6e3861921ed25a604389689b8f09a486f87531b8e)) (q (ReplayFast.packedGroup 6 0x2cfe2ba854c84572aac1158b3d06c204dc653866d1e6e185c3998775167e43e279bcaab0456329c3368f369b4722f44794ca79556174433b822b194e368c2ef81ef03ce0994712845b12e1368e5558677045618448764ca7955619dc11586110ba2329c33b85df1b461cba7d4c67717dd2ad629b8ab48ba7174c3378efc9f0f034418444998b7217a2249c4930932233461783d89efb035c2804f61904e23c4648c32d0e82091464845d18ba200ea653ceb7152e2a7c4fa8a27192a080c1c18ca69e6f3a3c7f44ed1a1161d02747c37b155939b68418ae89ccb350c1a24dc7947e1014532422b80762aac11585df17121cbc6d18dc71cca38941b0806b08b63c6c87b4e65851a38926d1c6110dc623e4323422b955a39b48458aab0076177c54b8a9f0b6e399430b81e103d628f43978c410e6e0d840358da311b62ba47e0855d0ade08aa732ca9f152e2aac4fa8b891cc9368e6a384590b3a368a736caad15562e243088a97153e27d4732ca0f1c6b080c64a82db15e23b326f1c345057a04ec0084dc788c60f1432284b121bd104e20983c49a8f15342a5813708b201aa6a1c13713c524c6280893109f1104620880809a6f00ec2ef44418b5211042d34d2b9fb64232664c2a71fb1330e35a8ed0985b1184359864495f713e428080d50a8d2bd619f83430566099a4f1c28d06d5251654b83d9153d21ce009813b0aa521a65208a850f662aa21cdca9713ea0e6c54647c78abe2bca3d2c3831d3d046e026811a8e73279c52e8a5f040640d2394cf0318891bc610189e48d63083c8614039807a00e428e462b953627e45518a2b208a2bc45fa460993e62a5410190048c0f21cc60f45fb973210143d245f19b8e2afa2eac8f10ee1150e50a89e317ea28da259ca8d1e8a27d210ac1931571084e1af8af4807700ec1e08213199208542a543918a722e8a10bccb720c1085610b803b078208540928213078e0e442bc85430c3e12ca2a1c543078e1754303910c8bab1c3c3124543878e0f842fd8728896718243944391842e00ec1e08e33042a04941098391010e1c342c143f9955e42245c84391878238cc00985770722187c25943918aba0e4430a83f88967182480343f98e162abc844877084bf293c53089b313ad085e01d83c1024a084c384856f042a15741e3821704be187c30a860920a632dc7f090650ee1097e384856f0aba097c1c8c70b21e5097e1f085fb21c63f8210bc3c707ce0f7c10b86090ba9085e3858624842b084c5f1803b0782049410a82170426186430d86010c1a157400c8017078e097c1fc806700d23fac57d81f31a8e2abc622823300be23c44518e8e84bf084c38e821300760f0409282150c1a423a10ac21317c6084c3068619042a0fe4034803b078238cc38482170e1a097a185cc2d113d097e30d8583010e1c5c12f421580760f042a8813707c601ac1098e330e12085c1c883c70e1a180430d860d0b06404c7818717067a09fc10a421784261db4397803b0426085c1e085750c321834185905d0aa10c2e29890f4842f00ec2ba85710026084c1e08551026e0e4438490cf0c02183465b856f0c36157400c83c7042e12cc0d19013063a25140598aaf0a8a440488184df09ea21c458e889511aa1d0c185880889670f1c0d190e92025085e1e08551026e15d42b880130eda183410b90230e3a16b210bc76d0c02186c00c853107c616b403582170de21b94695421380760f042a5803b0782005c1098aab0aa238cc43443af963a22541198a4114ce2a6c6f98bac859f2f2c4e44233a12a1cfa115ca511b0e298a109c03b0782154409b8aab096638cc1c882130afa004c3878f830c42188c1ee806b06be0b3c39c87510455084e55583af18822aac1c8803b078208cc2a8813709660f741d7873706720d1c4b78b89002e037c71985710ade004c2ae86210c56084c5c4872f0b36167c2f882bd046e1ac21d7c03b04660f741e08551026e2aac259896f171238cc1d786051f02150c04387130b05150e09b8ebb009a005c06f80130aee150c057811d151a28f452889f514c6283c3e389d8936f27fc0ea89e4894b2a7c5468aa50ca212924b7c73707c63e1a1d7c03b0782154409b8aab09662e24092855d075e32dc119846b07ba0f8c7c0893712ee26d454f8aad152e2a3451e8a51141e2a04351873f11e223bc47a88a311362c2c4d78ddf039e1e8c0058780846700ec1e08551026e08cc55544b387ca08ca252ca9f151a2a94736898084d3137c5d6422b84a608ac149425f80260b5410ac4a509661bea0fbcc2f172d049671982c7219e004a01dc12504d200ec1e381f7042a097c2a5854d20fe227465a83390e160d7c14680872036420484c425f824a332412f48d194b62a2c54890251a1e29e21faca93154628e452f8a7d153a422c191cd0f172d097e092870904d2049410a81f71b96154412f870b067215741e3832307ea175665b8aaf2116415439f43f58aba17542fd861303861c340fc83f48be7297c4d989d487eb401455790e11ce10c8e0fb82690076049410a8dcb0aa204dc69b9086842b07dc092826900760e4439b821520fe3df444e42159b963c6c71982150afa237c6a18010842b372c2a881371c663c6c2ae83c7042a097c19e825704ba00442bb85710e160c8c65b8ffe864701ac1e386150c260fbc0268aaf01be) (ReplayFast.packedGroup 6 0x32c0ae88350a9e190c0e14f6380ce407c0328fe50c4e3e6c15982630ae215d47b1506b958600ec83587369a6314f418c80d1034234c2835cecf12e21cb480ec4cf2009104e1b68f0e8073149c2b7854d21ce104c22d8971203e19d456186c5026a0c1c0ef80389f9307a40354f5992023e6a7a2c4b70db13b6e5538dbb14513a060b081630605389e26785a29c1332c43974be98a6e2e8a566c6691cb124560f981bf16e100ae0158aac909b2fd44fc47fb909a172a3f0c6eb1e8a2b72169c2db0b5e075464a82d311591cd6159833e8dd30b7446a44ed889e153a215c25306790e6e3998f310e5e2b74658815f1f910e1e0098e8085a722845ad84ed10750a4e00a80da805705bc1cd861d15560a4c65b8a97147a2a7c351802b05a6157467888f111ea1f2c617889b128a2e5c53183870856146c851442b8ade2a042ae84f90a02149405989d9033216542158106870f3bb4374803b0a3613e2169caab00560a4c54f8a97073618740b7854d0a960e540938e010dd21cdc1a382d3144e3dfc1c342d38a9a140427c8b891c52149487c402b85262a7c54b86a30736187451e816f151a26d44bb8937196e2aac10e8a5107aa0b4c2ae8cf119022e0c47888ef114621d461788b917ca2c2c4c08945172e06ac327865907fe298c2b78a8100561cd4513402b936a25dc49b83291712283c27b855700550b4e0b7839b0c3a2aac1498a3d151a29441ea8a9f152e26d44bb8937196e08743fd8a2705a62a041c388f111de228c6178be5161626044a28bfb035619641ff8735909a076476387e11c1220ea1c3cdb5144d0b4e51e8a5107aa2a7c54b89b512ee24dc3b5867d141e0b746da88f111de228c617882505a626044a2864f08060e1c39a47fb82de0e6c30e8aab052628f45468a5107aa2a7c54b86a3136a25dc49b8cb706522b34540891519e2320447888ef114621d445c8be5161626040d5864f0cb22e24507854b09ee113c2ab87fb0c7d24565288a3d15022a341ea8a9f152e1a8c4da8977126e32dc10e85650ace15342a58137089e2b745c48a0f1d1e1b5c80e88f111de075c61788b9122a2fec31f8dbd053e2ae2566cf81155524561ea8cb70dae407447888ef114621d46178be509e22fec56681ab1d8d213616e81cf159a2fa441d46ed9d262f1232fc7991eb10a4e555839b0c3a1b3c0b7862d0cce00ec4268a97151a28f42d782931c4e289c76d88f111ea203c44d86ed141e0b7432f891514a1197e45183d51616197c2e346ed8cce00ec80f8ecf0dda401232fc27b12ee24dc16e81cf0f7236e426f88c114c6197c2b784bf15013b6e8418e278cce00ec76d8f3485270e6c4268aab0cce0a4c513908311de20942a6854b024e116c80f8e27141d0a4e1498f9a9db7116c24686ed0e5d2136555855d0cce21f42a6854b08b6118479886e3212241ac7ec88db026a42ec03542d3914220ec76d85ca85270b4c333884d06be0a4a847ca2f0ac228ca844c70115e617b2843c97d13f5024e049808d133210142194d4d880a3532841c97d144d2b361ea88a116422b3227bc4f709e203045f344d18cd61342149c25b1e460a4c46d508186b242ca837ce010a0141ae616906b00213ed600c8fb4a0d71ad4855429383ba09641494f59808610d27a2c1630b51396622d8f0696e3189c22d864a909b118c6168cc310e5189e7ac806a89a30d64169825b03d20a4a259c9710e650e6e555839b0cce05bc4fa8a8d1e8a2a5a1cdc16f152e0e6c2598a9e87372aac01d89f502de2a3454b862709a221341cd8737203e140450781651abe01ac1af8a2687372aac0b786270076134480f8a0f152e213421386cf20122a044fa8a8d03aa294454b89b5126e3a3c1cd820305b609e46ee83d70d56206440f8b5b11360bdc0e884ef1cb1213601d900921b6375c5468a510aba402486d803b08262a042b385650ac227d44da8977084e41ac51385af04062fd413c82e310322074356883b11621ebc2708b71109a1032835cf9b06be096c79188db19de0d3c1a1813b1dad3d167a28a9ea0cb0fec4a2486f85b61ee20c8c05d0f4221bc0c844c98d56102c2f44191957213240c8506190322fd2209c463082540ee7be80d7207541767be806aa0ab023c04883aa9e6b3e2479a504d80be287a707c00f1c1d409624885e889a3199c22d84d109193f9680d8d231fc9408e781901b867e0cf409b901aa03f25c439b501b84b601aa805c035006617b2804c76b1e61401622d848c9fff14bc27c4c43878e310c01d44518f420d5c228482b850220aa7fecdbd1feb065c2cb467d8ed619f27f7c1370a993fae24b8ee49fd30d541d34fe381820d5417d417782ee056c0d14fdb8a0214dc7144fa78a3e13e2653c0691f4d241e51086a3144505be0b78aac84573f6c712416f95561744653822b02de19b42ef8a97154a289c34c89070c2e07840f58a3d04ca116c712872f00d61dd40b2815f157a14042a688f114a215742b7888104d2298a483c9f5144e2a943368737157a0dd47ed88f7120e283a7edc28d0cda079c4b8845b04c905be653908b0456174454b8aa5144e439454f83830c2e16dc55e8a3d20de23c4477881b185e209445c89450bd60ffc201816f1fb6193c66c8635098a113c8738a809fb707b42ef416f944e26d449b8a0f05c630ac5f9816f01462bba79bcabd1449))) (q (q (ReplayFast.packedGroup 6 0xd9a875ca7d03322752872ca5b14c2265c52e869314c1438e712854d051a43860af806a9bb319b46ec85df03da38941b390d782be15323b0c76107293f6e22d854a961f3f6c27c42978e963b3a0b5c3a5074e0a5c0b58b0ea1ab407c22d8644a1a3281c2d78a089c231534286887d0a9604cc22d8ac321211b1e04280830d8d34ce35f8d3287030e047084dd983d63762708c5b90b761df44d38e110a1d431e85590cd00fd317e2db8c5ea187102c296436995920a0c1b4418582f606140914439a05e10e2607ca5314ca2edc508461d854618746078aaaa1772fd454b50af8ebe0e6a854c40517ea2bc45f550a595d201f2607c677181d425650b86f11ab1420e323885f0bbd1876151861d20773e0c5554f5988c23d6230ec2a315561d7c3888a63073629445138a97151a16bc4da8977126e40ec30e855d06de3c5e1718c088c3b1d7c1cd8a5109be3c5c30e503b85462aac3af871114c60e6c5288a27152e2a342d789b512ee24dc1b682e320761574604503b8546409e3af8394a03b199c6074ff989ce3fbe2b18aee9ed32c1c616461d8eb61a445cb85eb147a080c30e89f49ec310247b44f459352024c4c84dfd8022004c4424c9f9496290c6398a2c976b2fd44f64b3b8332241249cc711054523ee1c68b5900fd143681384a58a9a40fc280412588c60492239c0d117ad10fe0698d14853322c463d869d01320a6436d43b981762462151c02b155905b60b6819a82eb1ccc397835d12e2122c242816fa14e140201cc8f11036308a015c16f151a05bc01586230c42109c5558aa50072283c1dc89d908e614341518cdf153e194454b821d0eea05d4528843f0e663fe414884a500d60d9c1e384851e3624c20baca81033219444da8977126e02fc0ba8cf119ea23c447782c90f9625140838dbd12710a8e23983b9007205bc01586211ec20ee44ec8039141e29442c2802b02de11cc2868cdf154a2a7c3288a970d3226d44bb89370c420a8c53188fb06aa0654747883990721b5a151d0e71676113c51389971b462af20baca810ca21a644da8977126e15742a5844f132e22ec45e88b9114621d461788f311961e344d78b6d0e821b640e782a31bfa05d2286c16f0056188455583b9154a00e4507847300761434620494591422c845ad898d0f1a2ed462989190e0a35f2286c9d91ffe294405f8a970d32143451382dd0692253455e450d953e2a5c34c850d0ade3fbc59d450d93b23ffc5288585153e194454b8699136a25dc49b8a6311f60d544d987371f12133c246844f132e22ec3e58c2f017a14344a24b3b8ca2439c2b78527089e15344cb813b1172068c4658f450b4911ce54b802b00722aac80e903b193d10fe34c85211bae13f421f8e2908e62cec2a6506b8b5e41aa81dc62d141e2a943ba903b12832504399506b8f1a24642e34c9fa03a00ac64f506589be33b280eca9700562a9434c8039141e0ee4555816f0c4240743278ac30cea4194835852f09fa3ffc71480cd087e0f7c2a688db08e6157455e8747144e0db408c506b94c62b0c0a1864f0b0a27644da8977126e294447dc0bf0b5e137c56883d70d3223ec43f88ad11962e845b686db05320b243cf84c90f5523ee05f8b2116b62edc47d8e62a0cb18b4507856f1f3640ee5138349014d40765558a9700562a9401c816f0c4200ec80e862d0e6e0d1c7c480a6a04313f46ba84f88f3b1e744244f639c5213f27b0c52f09fa3ffc6bace291f99329612d8f22847319443b88c8119ea23c40fc82bf1146329411c4d3195e62db2676cd6b1ae92d7e1228b008a5b102457943b9807205bc0158621077225dc4da8a97154a283c54f865119da2a045af85370a5a29447fc8a63094a1dc426f88f111ea35dc451889b05c21e346ef891896bf00ac55283b9153e194454b908b02de1884311804916bd33b60158aa507722a7c3288a97211605bc3108623009214f45afc4731d1e1b5a2b6c53709f10ee601c8aab02de00ac310862d152e2a945078b5f068e33b43ba80a712821cba053c6990b5e283c4bb8937144e0dd416e8abd11e223bc4078c2f0f7220945b68b75077241e419680a703620a7c3c288030ada3152676c6990a7a33b4327872d158625040d08a270b5a12dc66c4ced8d3216bc01d901d1ffe3e245288a2705ba2af44788c2f0f722dd426f83fb21ae298a5afc02b155612440158aa5152e1a640b786210c460124555853d2042193c561867516be289c55e847391e223cc4518c2f18f611ca5afc1371f3615c42ba8fd904c20d0a248c7750e6511ce36c84b70b5e1a646218b5e888b2b0c39b422d86ea0d2416e8f60807300ac55282ed02de188c10e8039153e194454b86990b5e3a3c36b88f111de23cc47b88a3185e22e463d87930b8e17244a28cf30c6a1b642398bd10922076477288410fcd00e62228a9700562a9434c85af155605bc31086231d9e1dd483580671ec6407c81d8a270c9e2af447888a31886172401c81c5045911160b7802b0c42188c0248319152e2a9434c85af155634c454f8651088a0d745138abd11e223cc4518c2f18f633b2222caa5153e194402483190e661cdc3ba8cdf0a7a0c0454b85af038a07a42e4806b113e133c2458b0d20ca1112698cecf0eea34c48354d2f826e34bc3134fe5957a4344875422da18e157443e8067203e0d941808307045a) (ReplayFast.packedGroup 6 0x1654059803f1d911ce610e86e705da389c46841c9a18606a4065900b0dce189439c84271442292c54d8a8713de0b8c1c1910703913cbe3288f2e83932a6c53d89a912d624ac52e900f2096137c47888f510ea1fd444087b91136358c3c48c190b6616d4076877d0f320b2c6ef802f0392089a861c1a901961b9c5128a9515161ce42d7861f220e445c51d500b8ed21ccc3978971090a152a468c6d311a1389e88c82ed1d9e1da43698a3515223fcc5248d9314b51b4e2d78e2714ce290452a8a851d3e0f542028c7710a6214442d88a1161a1e4c2e386d30bd1389e34c900b143228547138a1ca0171a642d78abd11e2228c42a8881185e3d148058c9f0bd217ac5be911b211e28bc8618808a237228c1ea8b0b0b8e09ec0d582e31d8e1ee288cc6e7144a2a2c51d85af222f1b9c1718aa9149e10e48178a6110fe2cbc134908b201a1da4767511589be2cda802c56100e53ab6802901e9c4f343c63947398352032c37386250e723ab4713870d20c1389e3b4853b0e66389c4b84ead9552422c75650ef8ca233d239cc1a901961b9c8838ecf0ed21ce4830d0611456287c87789e0a0c34184839ca79150a43bc4f55061838e42a483090ef1f2b0b2c49f897f20e62fd41a5834d103a206c63d829910663e5465051138d32158474241c793f227b40e38699157a16bc6b650a995223fcc6c550618c9e30544744739944a2a2c2d790608dcf1d9c7c740cb953242a40d480cb0e7218543734c0f919a1b7a39cc1a90e1a06a406590a9181e1ce2882c8ad20891ce60d487090e7132260e7816a8e7306a439c90a9154e2a3c51f8aaf14ca16bc2028b75115a343c4508a831886420a607c61f0dcd1ce6644873896830b745a047f1927626e45538a8f147e299485f850c8e7342a40d487390c3e1fc42c2870d181d42fe5538699155d418e5458699152130d604290be8fe306a430f90a90e1a1fc2607c93b13722a9c5478a53147e2abc53286990a192c7e60789da8fe32a3c58f8a528e7342a461a80cb83521c2406546c7985e1b1c39c40cba1521fc40d4870d0196185483147f1a20a1fc40d4861f21323cb40d4510583521c248825111a1161a4c55150838a6213e23f8c7f119131c240d447f183521fc430a8c8920c5411e3158aa89d5b2a744f990471e6d3a0675685e887eb0fd452f87010ea532260d487f121521c3406545d3991217ba065c1a90c2a184c02685d10e3e1c7443e8ca70ba6177c0f3826508c2116c841806b010601fc74080cb026a02ac07b80b0a1071b2c841510f985e22045238a430ac22002886ca2514c240bc51d8a7f07062cda3f8c7f1220f1c340d447f183521fc45298a650e122a3c8548aa7137224ec2c281a9155e1a642868a3f0c3e4412286c4df07aa31cc78688ad0cba196c2865105a15243ca79dcf9911e11fc685481a9151e294c58f861f0fe12c7e5418a6509be16bc55389b912f624ec51f83d5080a13140398b1f1646157c2b1885310a222845868b0b0b8e31cc13d8f3a8fe32a0c54790a9154e28a43f881a89bfb003c6fe50c789be4412830c9f308724182854ca990352183454785af0c32186c386893914c905e606a831d0a7205e259bc405166d071e0e389e68a1b2c8460f850d09e9388e53386a314bd376651c86a314812e6652686a314a91b1e40d8c2f0d8d24e65148a3f215227da363cb970a8502e617185af09be1edc3838e6b11620f5c1e785e90bd633cc205820b15e602e455c461d8d021cba286c1551cc506a60d48aaa8867131454b86930b6e26d44bb893714c62e6420284df116630bc6458859113623342b1855f08661b7c71b82771f8a0b14711859683530a8c30e850d0ec22a0455281a90d8e185c51e84c5043a2a5c54f8693144e17444da8977126e0dbc49c8a631732101445688b3185e209442c889b119a10cc36c86df1c6e09dc7e2864f058a12e42cb85950ac6153439b8ab9024e0d1c6de907915f62942363c9f50c3a2a942868a27153e188e54b90bb0c432bc4822450d83521744513861d154a2a5c555866d0bbe08ac50783491bb223a44fa42979b7a314a0d4c2a30c3a06a45528a27151a2a7c32886230d8e2a5c2d7854b0a1a113c5288c5f11761c44171910083532aac31182a3052e441c31182a3152e2a3430e8621144e2a9449c8a63141e0d2416e86c10d7e3f640b486910b5e26d44bb89370a9a152c884813308b619040d4806b007609ac587836f218e294470889a7196617a41e783d7115a1e045ad83510f45441e555862305460a5c883510990fa42e42a651078c9e00ec54b8a8d0b5e18743108a27141e0b7449c854d024e2c3c528910106de209c61550c7858a082c1d28099161a20ba751cb21176d13b616e87070f6e20a445e8c2b18be049c2764623854618745138aa50c462aac3b0836f15022a3454f8651152e1a4c4da8977126e152c2278c5f117622e440d8c2f11961b6425e871114c6315c171840918d1384607680bb1d45188e151854b08b62aac2a68ac110fa18743118395218e2b0c396813511b638440ae81df060d38461518aab0a9a289c1b782e3024e38445288a97151a16bc50783490e22441a863d091218e3f62883d101104e0cba324c64920d5441617187b8a20337845314b478a023df459e8b470e6d43f65fa89f2a1f32a4c5fa89f0a1db2cf439b85df051a)) (q (ReplayFast.packedGroup 6 0xc2618480db0a99449650289c301d61e22863d02f14c2275c8068c1899f3299c54d89dd154637cc2db91248da71c3449c911d0ed21c243698cb7222e032c893908b225e2af489488f111de01a440d901f22560a3c145843919f2274420f8a5a99f32af44788c2f218e29748818b6d063633e2897ca1d143240ac51289c51446158467b8c06a253445c3848939223a32dc893908b0ed22af447888f710361e4c89483472256431c896ca5917a6272a895ca43083e2722894d11712721cdc891854aa24f299c51589dd1be644961718ea99d52107a369c70d0e1224e488e8769196e445c6f0908b0da53a9e5108a1d143240ac75346d39bc23adc7b2900b0f4a1b4a891c4850d11448639c861ca23f07bc2ed50e593a62744296809896cb291c52189c9149a15845b28c069bc3295424b8a2a993f29742868a5a9683289416e8b40964729545918aa88fc30dd4369cabd1bc2387a2f8c3750fc1125e533893f12fe26f44ee8a13150a0dc45544239a11617c418f821d196e3adc55e88f111de1ee421c823900921b4c64f4239a1162af447b8793196e23bc21c88b911e230bc88f84df14ba246c4cc8a5f1402296452d90e5013208e423f84971ef1447e5258a47148629345248561047144761ca89388da7137c52e86d314b52c8e5488a6715362a146f98b231481327e5258a551732327c52450a9a15227b2821d04314a9446e3288e8aa2331d9c798511792721d9c1ca4f65943a28648158a2b1eca271270fce1f1401443e5238a4313fe27245aace3b16aa321a49cc70d1271441e6198d7a9e032fd44fb49eb97ea27aa467c8cf075117960f38f00862f179418b50c58d32443a4bac9cf12ea2752832d0c508f2398a5edcbdb190d2b8605f8ae09ea315047a84ea7944625d62b08d7692733a9c065897514522a645298a6509be24e43848aaf20ca42fc55e88f11036435e20f8bf513b627dc861c31d1ee541965328a990eda2ea48468a3f13b6423c11289f69273299449c8a2914220d2416e8a5309be2a644bd870906de38445578edb014223c447b880f0f721e4c65482730ef124e64ba876d142229945298a991d4e032c5d4893918d3419471c493994520d2426f8aa118d216dc4ed893916ef14fc5bb508f83da0c6c780508d8a7e0c743954e398cca17642ed907d1c7131a616e8bab101623542db8aa096ef0c7c395497594522a645298a6509be1c245579011212e25f4478881b1102143c204840b137225ec49d82e318d10dce6f883a501762dda1b8c34905ba137c0cc80bf12ea2eac6f8837306e2202c4098b5b112a226c4188cd1075a2ae41648dbca0e30dec59b50658cca09962ec85db20fa07ac0f08264a0c3206c3dc85b721f1413683e9031a19e217c325500b948e290c52a89ff13920dd471e8d8f16d53f9620f89ce9d4f1c345298a6509be2a6454785af14523a9c0658709155e3f946b68eda9fcb29945478a990eda2ea451f82e3166b137c2d78b34975314ec7e844438a9615345d480af0a76012467d85a108990f0e5d48443078612a42124fd18eda13542d14f0d8b8a0be259acb351e191e6e022834b0f353a9e3848ea69bc337844784fbf85c620ec40c8c229f43137c7a9c97d1ad623ba7a1c4df1e2f35b44be4f0d89be16bc3db8ae707aa31cc7e885c70d223d4a06dc0ad02ba036a764caaf212e41c2753c70d1d4d398673089da9d4f28a454c8a53127625ec4dc8a8f155e299480885af212e3c5a0d4d0112119032e0d480cb0392309439184fd0a9a13e40ae803b1586427a70fca19148629644ba89ca9abf137c591c405098a2c8a61cc9f3144a2a545458a0d166243f2468cc2113bd1f868188a4e839306a438481a9019607243f087690e661cbc86b8b3c8fc3032c0d481c90e1a1b1e30686150c2630e438b84408c3b422c1fa85b70d8e23c47f28b9088831ccc30e8970839306a406581c911a21da4399872f0fc20a4466783670d12057c0b1854f0b52118422084d891a306a438688d091cb3efc53d48d183923adc06581a911a2087430f861b1682216c510892b12d626a45258a9b150e282453d8a5d146e0e0c26f8877066623c447988f7114621d4407881b0f7231ec3c983491ac605341398bc91d4e239242dceb716821b4c50f8a351522292453c8a5b07064452369c6d30a1a28ac5338a411be629545428073080a131463b8b2310b616243c98bbe96832a545278a8b0b5e3b22468c1c9019606a44688619168241847d04b4196822a52468c1c911a2288454d8a8713de28248078d5e8ff7287c5038a91149229e470f89d0807f21d442a8881113613d401f84348a1b16bc34c8c9f0a1a4134786900b0cba196c1ea84c51e86286448d899912b62af447888ef11461fea826ca01200a27f2786cf0d193d143649189a11466143452c4f0d8b5e402c1ea8e8b1e1a2962805ca15145e423c8324c9f9486291c6878c9e9f43017c5104ec994c240348018fa0828f051c2784b41839206a44688619144a2a2c50689f3205e16bc5a048d1819606a4312876711a21f043f0872e91a306a406586250ece072482685af157e017c50c902b142a287479884050ac2241c64541c9819606a480590c30392187c18d91070e7228845258a9b150e29ec51b8a5d201e0e0c1ea84c509be2dac47888f510ea2154440889b09ea10d479e803f8f12) (q (ReplayFast.packedGroup 6 0x21743bd84090f6a20cc23f87b1116617b42f4800d0d362ae23d8c7df0f62143c2af84548f6b10244408c2f0f6a2c5422a46e9807e294453184df141e0b7454f8a970b6e1ba4405889f154a0d2417a8351195202ec0e28abf1682193c1b784ec9683032c2ed4abf954a2a5c4da8977151a19448354939807e24e451346ad86fa1ab43a34939807e099403dc07b203a1a9649b8977152e29445408a63141e2ab486d84df05ba0d241ba897d11e223bc47a88810f72209444d87890b7216ec83c8ddf1c2636fc6b4407b807e01ec51345e18d4a082c81a42eb8ac233c203dc265007e0bac540803f152e298c5078a9f09be0b742db883b11de01ec6da8aac80f700fc065875f152e2a7c2db8a0f05ba298c26f883b10fe1ba4405882f069226d44bb89370d9e0bd46548d7d017617847dd807b1bfe2a3203dc55505ba0d2417a80bb1afa32a426f892103ae073c6de879f100e1dec03d84090b12143a2f0c1c5136a25dc1e38919151a19dc2f042eb807e294214dc6651859099601f8aaa84733adc3dc403f927208e4386803e84731da41ca403f8e1224e411c9117019609941758b2305362afc5a08a21149629ec52e90dd201e28dc5438be7098a137c82583d5063a23c401f88f49683445c49c82390e12099417580cb16460a6c55f8b410d322af44788c2f0e72389c61e90a897cf445c49c82390e1209941758abf01962c8c5dd4b41942e287450c8a15200a287a55fd10d15290a6e55f80fb1682327c2868a21125625ac5258a7b141243748078a37150e137c050904b098a0f54478887510aa220473f84f5086a391c14d450d993e14345248ff31b2628d25a0cb4114192c8e33685d9209a176a175c239222e24e40658b2310b60f0c065893904722c8c42d842704ca1c2488b82eb1776288450e8a192056271434c856119ee31225ddc7a510da412c5258a5d201e23c426f88811e7921b634c8abd11e223cc47b881b185e31ec3c9912b10da246c4cc895b14b2296c89682e319e637542d7834b069a2f9c3dc486d8d322af447a889b11e2206c7f2888109be30bc40d86990ac21e24660850f0f16102c20f90e485d729fc512893312e62a54527902f14c2275c8068a8b0b5e06644be88f111ea21d444087b91136358c28782e905d6165466884090efa21b2591c2650e1224e411c911701962c8c3f588e58cda17642ed81c5078e1e6c60e8bbb2016380c34c837511c9307650b8a19138a27ec05f8b4310f6205478e8e24977719b42ed81c520162af43d288f11c3e203c4408bbb22492c8e49c8239222e032c3f582650e12445c55fcabf0ff51f8616e87e0957f3adc7b287a52016412c70f88f111ee137c3dc87930b5e40ca3cdc5f1144909963848239222e24e40658a6714aa2a6c49f897f137a2a14554826510b62a442d7879b164629042ab8555080a01cc1ea8c770abe158c429885111422c3458585c717fa3b4c639479b819624e411c826510b6445c21383c30f35216e336822b0bb51e6e38489dd222e2aa46f98a8514aa299c082ca91033226f449f8a2b1d3e107c0758819103e206c59087cd1066358c082814d074e39543cd42658e1224e411c911701962afc6f087eb10b619b4132485b8e12445c065893904722afc6f087eb1536087442d47eb8786187633685d90bb60fac87142398e1a08e21b9c375157a3704615430994ce2a6c4bf89bd15462a145548a410d2616dc2028d3f098a3f847408c2f0abe158c466886905960b1478942398e120c2449c911d0ed2445c065823906e6422c30e8a21125625ac4d48a4b14f6297454a90dd201e2a4c55e84df05c623c447788f51102209444d87890a1e354c6ef80ef01da1534093832f066a0d2c125824d0f46266c20387808da732dc41d461da22e032c49c8709223a1da4184823906e6422c18e86d30fd618747b98c1d143a286451189e10ac2406260ecabd11e223bc40d88b9183918763f580cb12721c2488b911d0ed20c2411c8373199a07b430e4ccd8a9641f42ee4c1d863a152c7b9844f21f2317c3278ce7203d25e640d831d17ea3dcc4f247eb819624e488b8709223a1da4184823906e6422c3699121078715042a58ccd07851b4e5128a9d1e6e16dc21cc43911dd0dce5548373218618aa1b9ca2b05c62a6c55185b71be6299c548862b0ca239ac39c8c1d078e15040248e96847324e488e8769222e1c2475b83731d4e445c384911d12721da41b9908b061208e43d28abd0b8223c4477880f103620943698a09069202846ee8c550fd625e2369d11d222e1c2449c876906e6422c55e88ef104a1e943698e2b14011b4e88e89390ed20c24384911706e61e948458abd11e223dc3c98eb70da631d411c84df21162af447788b9104a23c440d854d0a96049c057844f065e0d1c39b864f167a317c0ad90f919f61d4a63ac81b1d6e27fc84a90c517e62efc51680e318e91b4e8178a9d201a35da1b9ceb714ce295454d8a2b127e25fc4de8aa3150a37cc5548e9f142616dc1a48c090dd21c1c2af856310e220bc414814d177e0cbc2c4837286131c3449c911d0ed2445c3848309225e28aa184c7090da624e488e8769222e1e9467c904b11e223dc4408793218e44a452c89cb1c3e44b472a834713ce07b418d8308a2531c2488b8939223a1da43d28cf9209623c440d912b09be0b8c20f897513a5) (ReplayFast.packedGroup 6 0xd1c1768ccf06ce058c0b2849b12ea1d4c26c85ad0a7e1fec426c2dd14ce29844e5869917562ce43a2475392ea0b743a98df309be40bc34c8745134623c47a8880f1756272a3a9c97505ba2354383883b101620844778753109a1e0c55890fc86430c84395475385ba3d443a9878304be2ac634c874892eb290c52a8a4f06ea1a643a488f111ee206c6178793156227944ba8b97145925d67a8912a89371da439982ed0e5e0a441b3816302860d1c32782dd19ee199c24d895712ea299c5178a5b1c460dd41ea874913a3085c478497589be1f6441d87df11de09a45208dd90e890dc626f87d910761f7c477826906e1255e29d8b4e89370b74521891712ae29545248b9906ea1d24478880f10361ee457284e509ce126a3f0c00d037215cc2ae87e08ff70b7426f8caf080a400c61e8a408fc334bc529479b82061caa3a9cbab13b914363b6861909aa2cca1b8c97d14810c265d589d084cb0b4413241b9801a157418487010e060dc44b58a7b149624ac52e8a2106921c2454d90dd12fa24e447888ef110220943c4850f065e0cb41dd8dbf1c2606e46b444978e022abc6c68aa686e31c242d787010aba0dc450c8a2b143e125c3f08a24892f33dc51443718e1225a42db85af05da31a44b6805f06e2296c52f8a650c2a19b41c0885f0c8d0dc638482ed18d2017c3808c750b6e16bc381855d18f20dc40be84970c2a2c8c3a98aa2892f2a442868a8a86e30bb402f84970ff61e6c4be861511e223d443a8881113623945a28e5f1d2a29f41b8897498f30bb402f870118ea1574665817d0f0631e453f8a8518de28ca63cc701155e2cdc51f4c698e1216dc2d7870118d233dc88c8cb698d30bb463a805f0c3633b40be8a8f18d22a8263aca171486291c52a805f20160dd40be8b37145913b65328cf913b50c26006830914ba292c26f8a210aba1c247a98a9a875f003c00984ec861300342ae83af061228648158a250e1228ac3f0c699131e243c16d837b189223c440d888117920c3c188850f0be3082c104909c87eb31e44904309801a0ebc63a82dd0aba0bb43848d2f00be17c40be8309145e29844cc8a671236256c52c84c50d32327c4be8f5306921b1c47888f311ea1384591880f185e31ec44d83f50bd638dc13b8ddf003a01ea184c5f101f6137c7a98a8515522904184807315221b1c591417d8a82012430f8d550b06061c0be8cfa8be30bb424b85f10d321f826afc00f002600444634d3386de302267cc3491365332e541893b13722994553897b06e2276a63ac55d05da293c3848a5506ea25f480588f111ee1e4c63a44ed8022238224dcc5505ea073c6b743af875e28a43848a2b0ece0bb47988eb71d4d0ebe00684ed0aba0bb4384896900be186c67c8d2f0ece341c3c19119075e20bc397873306922b740af855109561b34665849b0df934be5328fa1155d33e616e8ced0ece449c3998b91068e23c447b87b90f26137c8964ced9d922a0a276ca5319ee290c2ae870909da29546768c3112f933de3b38dfe99db1d9c1768a4900be341c5169119173231ca276c2ed06de443a17cc48909b5099630d86f6814f13942048cae812b02fc5a1809505f1003601f8a9703920bb4132800d0b5e16dc5468a9f0702389466790e2801b0034132803f144e0b745318a5109be2a5c0538a8d1f522a942768a9f0cda24745568d6b0d323d3a276caa5144e2a5c34987610f722ab44788abc814f0034132803f144e298c52884df152e072467684ed014e12bc55640a7954a289c1a482ed014d13b65528a27152e19443b084ed06ea2ab2676c34905ba137c3b58b3511aa28f440584d51756168c29e89d880f71e7c76a877a801b00fc54b807b0b6e2a7c2d78a2703920bb40068c2c999b03042ab84f2987b1a6467646e99ac60ee43d08dbd018213ca1dcc65d03ae1e3203dc03f152e298c51382ed001a28f42028a8114a2137c4bb89b5126e0724555807b154a1ba43168c2d07aa31dc6af8853164213d405d8155077130b65558b23151901ee01f807b144d307639d904a968304e45a04ae185b62b8200fc08f003d1ed617087b48f4b1b3c3d24bf3862203bc0768fdc88a341542284153968a054a0c8ccc10321239e5d688e697cf34bc0354b419a664332448c40b11212c160118ec695af428c27c401f803e3f124b3c64315ad24e62ab8e5081430bb4050410f80d2043a496c019160923ee16d8bf28f6b138c77c47b18d8223ea3d2c5e3222112d625a8ae88f070ca43d244af8ae61d82236c46d1fd51076257841c88bf021c22f464988da3b9230ec3c11259081e3d0879f1572081c3bd45c59c960f6a1c0c66d0bb5003649c8265007e032c49b8977136a2a5c5288a8114c6283c26f82dd06921ba42e2800d0b5e16e42dd8a8d0cda176c2ec81c5078e0bcc405881316b6208c44a8b2d106213d423f80bb0f061f5c096838120f1171606085571be1081e34e82070bd50036316861d154a0d2416e8a5114c6137c54b89b512ee24dc54683b901760bd4408880b10262d6c57388b1112a2cb44188b1509ea11fc2e2878d0cba00344b345c583ae171414c896687730d2426f83b91022202c4098b5b15ce22c444a8b2d106241ac58a8d6308fe19743cf87ab001b1a7400685ea87730d2416e84df05ea32a40eb81cf07721ec432d85550c911ec61a4879f0f42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab486d8a9714a2137c448897d11e2206c440850f08120dd454b89b5126e21b2053c1ed0bca0722006c095001a283c54b80a70b5e16dc5468a9f155619b41158d3710b5029e04a800d141e29445558fc3014e2a045528a6309be289c54b8977136a081c06585d10aba32ec14a88e713ea185c51e84dd08662a7c3368eac840f289c1718a6309be216c54f862313ea081c75489d8840f08740f683190bca072402481cd886628f20e4c243047e0aac10d40b98332107c40b8904814f02540068a0f14a22aac7e18a8d154a2a0453180a70aba072405c41058ca21a4c57388bd0532361401540b98ac6157426f8a27152e25dc4da893705c60dbc3ec87070f6e2cb44108793117a42ec20f89f513b20c6405c8a9f020a02cc06884f309ea2b0c2c483d50e6e28f41a382ff0092233a05cc6930ca22c0412480b8814f02540068a0f14a2289c5558fc3151a2a945408a9712ee26d449b80a714c504161818fdb12e1029e26f82e30fb21edc0538caf165a1f7c44d8ae71162102c6b188091bbe03bc0768af3040e026432e869d0f1a07344d34095807e157400680950e0204144b58a7b149624ac4d48a5d1442282421c8a9504662a6c54c897d11e223bc47a88f710362204412889b0f261e242878d531bbe0eec0768239150e2ac44f78f151c9e1e041a587a2847316d476287810f3e1f541a58e188467282439c8a98820b0254380803f0aba00342d785b7020a28644fd8a1f144608e45128709145631bc50a861310b628a2082c0950b6e16bc3818701007e1574006849b0e12203435281050d8e216c551823311e22ac483041059492296c5458a91213629e459b8a35020a42a2352ca650f061c0c380893b137225ec55786a51db5203601f8a131422017c8688a0b0d8e2c8c0be88e48e731d747678441196d126e01f855d0e12126c3738a650e061c043c1893b137225ec557897d0d4b224479d449b942233dc8684095807e157404a8a4b14ba288426f87091e2e2a6a21cc6e715310256006809513f6286450b8a1d131e243c815803f0aba08e4512870914561a641bd874711e2220461787890a1e102c204837195e617aa11cc6e71451071e40688f0812b003404a82390e1200fc2ae849b038e28045338a61172223c440d8bf513ce2ac45dd817d0e71071e384803f0aba0dc40e38d9f1509071e1b8800d007e025411c87090d4a137c24d87830aba071c363885b087218ac5c8889111e223d440d888111361e242878e950f161024436c2e317e510e655490fd18662e420e3c371001a00fc04a82390e121a9424d896d0aba42a421c81c710da2ccc32790d49667444c7ca486d8c561e9413c4371801a00fc04a82390e121a9424d855d156210e44368a8517760b8c0be837095630c6c01f89690d8e07b42f2821b047624a4180486d801a00fc04a82390e121a9424d855d08721ce4082c4df084e05f4436810513b910e6554843917211a9626f855d14263adc6b29086893708e4384803f0aba1dcc508849b0d4a0c740be8541155e1cac30990f092f321fc456880915e62b4a4bacc191852107a061c7bb0185239e1658bf5103a207c40d87f711621f7c4198b1511ce2f045c24239807e157438489750dce284c500908709be08e24bac55d09361a940be8aaf1b1627da352c78314ca2a0c5579115147d126e5328e61155d025601f855d001a27fc3848a5512fa23c452986e7012a2924363881b12f244aa04aca5506ea293c2ae8bcd0b8225f447890c5145a2eec0be86f08057265c5f28452801b06e4006849b0ae62ab40158a2705ba294453184df152e15741a486a50b5e16dc5468a9f15563ea43368c2d024a1cbc69c859b0b3a268c116844b10ea203c024809513b11a967a98aac893706e454b849b0b6e2a7c2d78a8d144e0b745288a6309be25dc4da8937001a157417686a5069215f42bf8cbb0d820a54555866d215642f47da901d11b62a9404e836f11d213b4417880b04e61de462a44ed958e22545e48ddd0a1e08244d3449b837229445318a27001a2a5c16e8977136a24dc2ae8d32837300340dc849b09da28842d785b7143e288c514884d8ed236523fdc9b313b913b638185730ae2157417684ed0ed21ccc39783470522333c1b3816316661fec5258a9b12fa268c478880f1756274c29f8d071f791fee3b487030e0216bc2db890712ea2ac426c85ad0a7e213459c866d0ff62a7259cc5af0e022a2c6378a34966733dc7988cb69563241c3b48957156219b44d18d070be52ac6831874511e2268c4078d07061125d6816866d1491241e548866d154513b654c855d0ae6294c2768aaf12fa23c44408a6504d228fa3fdcc6f14711f863a18b1304d113b62ae857314a61c0c2b885750a761f84557897d134623c440784ed0b3e0d245d589db063e3d5a0b3c13502cd13b668384ec8fc316dc17687530462199455042318a761db430c872b09aa143437f85db00220a1c11881f08ea716bc547449b801a06e42b9855d0936292c52e8a211f422a6a24dc00d037215cc2ae849b0ea628623c7c86f11e11d4e5158a1705da28a43b4872f0e660a441b381630ea62854134888311621f843c78a248fc3193c50b8cf70cce287c4838f388ea7193c3b48a2b0a76255c2d68a25096e1a6462e4239847223c224dc00d037215cc2b8855d0fc21da439787330522) (ReplayFast.packedGroup 6 0x220472b8153044e143c05d80bf005e1e5c3cc8ec519560ec42e5403394f62a6c2b0893912d624ac10e8033098a01cc44b88cd11e2354c2ca819301221a8434f899b059219745ff40918e8e0e7c36f407387aa137c451887510aa22045a184f5086a391c05d80430f2e3b143bd81cf161500ce53d8a9b0ac228dc01988f1180e2a4c3f5843113a500ce51b861f043a15844d4896b1256137c44086230f12143c4e980e307f6012418f8541172a005c81b40298d4a02543848029150a00cc478837b183900ce2d784df10dd00a60c885af0d4a137c38484dd006600a407480730ac21a6449c8099112e3a5414c40738122109c03940e9968a2ca45be409991461fd45be80991bda261a04cc81b0b5e137c2b086990e72322a039c5af09be00cc49f89bd13f20b2c0398833112e233404c855f0ac603a434e8ab902e2196c32e86d11b7a3fd43d04171859616bc26f8c4b1942227c45385870b16235459683ad05de304a074c2cb0d8e1b7c327858b1a4902661658073112e07542d784df006624e404c869d0d3603a46258e5707721b443d082150b2903a644f88a9112a1fe428785e70441026649c82cb00e623340ea85af09be00cc3638dd50dbe322c32e84bd08121e843cf879901321fcc43f88ad03a6089c4048ab901d200ba04cc83b1cfa2ec2039c1d50b5e137c01988a310ea1fd44078e5702a61ba411380bf115d00a62d786a509be064401987090052026444b80910ac21a6449c80731d2a244c14c40918b5e137c019893f137a290403980910abe158c429885111422c8458686e917fa0a9463940998b5e137c4518855110230bc5be8f45162a0244520878916ea14b45b64091880a31da014c5af0d4a137c0c88033012a1c2426e800d0652109c0488833112e233404c87eb0052158434c89391d2a0a643c58171120500a610e85af09be00cc49f89bd13ba02fc0cc849b0abe158c014869d15721eac3cb8045020e1f2425fc8a116421ba2014c55f033216bc26f80331baa05cc32e84bf0aae0d5401444bf8ac6157c0cc80bf0f3e1e843d58799058a011436f81070b0e3a8c3e441738db21b6c2c382c502e5126e4ee843181d605c61fe81711011026647888cd0b5e137c01987a50f7a02642b08c07127224bc14c4099919a1e943de8dd5117616bc26f8033127e2a8c328849a8123109c10e85af09be00cc451888116fa02443f580990ac21e2434c84df110216bc6178b15043a00cc2f48431198222643de4431985e188c8724099937a188c4ee4091985e16bc26f80330f4a17a41fd84310ac2026404890ef135902664408809185e16bc2f484090132137c58a88a316fa2bca218c8a316fa187c213821d0b5e26f455186230ca227742e380490a822d820c8c6a50e1202540c889f315522a5421888f11ee23072218c1d50b5e26c449988a3103630bc2e584c9079e18aa0c8c0950e121a9453f900d12722a542d789b112662aa426f821d101a20cc44b88f105d62a740c890031476143c1ea84bf10fe220c4508b2110ae171c5858b43086209ec7784191812a1c248068a9515521ab44b9893314fe13742138f710e8e1aac3f589d70332328c718835303211fae30f817d0fd520364d8893309be1ec640d88810ea7143c39cc40b0c711a9604a87091486292c5238a490d4a2952363ce8d18951a9652786990ac216bc4ca8917189223c440d8c2f16ea132431cc4090c570b6c1bd8bf2816f03ac26f88a30f96220461785c7120a30641008099079e02dc7f74173833202fc4a285910f920ff408381731f61188e43a87cb101e24322c4c2c50db500ce01a803100663aba26eca11012a1c245418a651532294c49d897b137242fc5478aa7155e404426f85af1272322c14c840b081222046178d310135126e36d86d905920b1425e84410ac624e464587a700ba1024401886508a618e41278e93000217ac5cf906a888312f434985af09be2ae410f87fd107a030449c8ccd15a211b44388639161a3a4c569443997be0e3c21c42ab855604f45ea443982760464041857f214a0eee231887285571b0413087b108c6193214cc5af09be322c2058897119a23c46a986ad06fe1eac726879e812b003404a82338ece3bb204aca110e1202545474207903622045e48ddd062242d42874095953216bc5578a651532294c49d897b137240441bd82db181100fe04a89fb007e08fc514403f807e15cc5158a17144228642ae8a1f0b5e28a437387690e5e2894399864f0d3225c41bd88ab1e72122c2448c8313c228541fd8bf8812b0254103823f04662a6211fc769088108ce01f823314a629942ae897d11e2220440d826921ae184c30a854284731db429d84d50e5601dc7884233807e15cc5574207812a00fc2b9855d040e292c52e8a9b09be2a643b48ecf196e3c5a103c095007e15cc2ae820704661b9c3b4872f1d9e193c65b823921161e0c11f874912b6296c5308a5f11e23a1417188a3185e35dc67a878d19e60b24582423f89be1e0c6b68748847332dc3b48aa91fc218ac6839126846729943a9820709be00fc2b9855d1e2e2aba103c03f0ae615745218a5514920dd452986e70ed21cbc5278ecf0c9e1a647388c831d0a23c420289e5103628b4683912a812b282404a85b721a2282c4268a10812b00fc2b98a13140215747a189fe801b0254513800d14c6)) (q (ReplayFast.packedGroup 6 0x1d667b8aa9201a3dc43a34021804e00a400388f1119a00843848c050c2a02344388b0d00e9023626f8ccd180a1014213861500ea22cc45a88590fbe20841e882691792157c0468cf7008902364de897f127e2aa456a886880eb26f449f8405013e17bc03a82690f8e33aa03ac883155e33dc55484c5114900860148027000e23c446680210e120234438887b161a2b1c44a8815013e301452082db179235f402289bd127e137c72f800d065233dc3f58aa9154616dc5698b1515e6082c57780750f6a024e3eb812e811b009c0148007119a23c40108709180a185426f8a410a822abc67b8092808b2abc8088c488043087426f8709013202fc0cc808d10e221ec58688950f9e205404f8e5f00420ff408380e7008a1e5c3bd85bb05be17ac0d58c3e811b02640cc80bf043a17040468883110e22c43e7809f017902365a2821d0b82026405f8199176e2d0c2aa83c701d2026c45987cd020e023402281910f321f146de858704ee403204dc199017e08742e0809f03220f6c08388490f921fa45ad809a81d333dc05a8aaf05d62a8204dc2db19e62eac61f835303b5026660289dc800f00a401380990e12001c50986cf185e206c04d89df1806080c7a0409b89be22045028561175a27f4309850f07f61e24071809b224902f65db8b43020e15540c8409b863e01242a08cfb1cea112c60883eb010a136a049c093078e13d405981528127012473a844d09462e2c26d400780521c240038c2f013e2a144d089231036137c448862a800f30bc04f802901321c24440885510ea009c0068329168a026c003840504d2347c04987c70bdd027e2048498800f137c4408e5f10ea2d146668c2f1036170416d8bc919e602f42aa800709ea02ec074809f04063b344de40e985b627e44c381d2817b137c4408e5f10ea2d1461784f118a602f407480550986392c04f88d313f2226c492409b805221d45a28c2f1102215404d840504d22e5c68f80930bde157c76e409b804e00a404c8709001a05cc19484df1102397c43a8b45199a30bc42a881b0b820b6c5e48cf30136155400384f50166054c7a28a4103a715841bd820682a70c7c024817d0a8215340578120800f30bc67984df017a13bc1ed8007108603b43e887a8813730bc67982db0c2a137c4408e5f10ea2d1440d85c109e2314c60983c7017a054c00380b3011e0634725809b1ea223241ce8a41163a2dfc5f941738f963e8c0b94191808a1e741ed417390ea2d14440881b09be27744c185610ea505c60218a1082a71dec42180070b8a130c63288d281d317046798006817b10241da85e88137203c6cb8c548133009c04d80290e12220440d887509be026401340b58c1a390a04fcc2f03fa206c1018bc90bde37741bb89a68137283467b8a1081332d1404c8cf713622aa48068752813321d45a288811036137c4dc8aaf20221d4a04acdcd013501ce16d8baa8053009c0068a4b005201cc4788099148e301404a4073804e00a4039800d1496026634c8095812a2952048c1bd043501ce013800d1496025452a881b13fe01cc3788f3280e7009c0068a4b0052025452a90c5145a294c36789ff0122291c4e481990ac21f2c2e08073013e02d404c8995122e1e9c02e88c3111a19842ad862d16c902d65b38e30813f250c3ca882e80e727243e58073013303ac05e409194aa30bc40d8a4b13fe265448b87eb205a132431c85e880e7291c2b08995122e27240cc809900e60d4c02e888d0ab62da2039ca470ac227240cc8099043a170404882c900e502662618e3111321b6204ac04314a5024636d8c85075901ce4ca89170f0e1efc3d387e71102206c40782db18aa0bd40ed809f0412031407d82ce80871d747c24029949e33dc5294027812a1c24013898b129e242c5048a0113fe281450390d1141a284c26f8e030ac2322c01488971bbe0a62014c4090816242c4c58028804f025438486a5004e2a445438ff320c633a452d84df134a249c3d88a86805322046178d310f11009e35280950e121374014891b1332256c52e8a5914ce29842d78699004e1314745864f0cb6197403988a31772010a039c897119a1b7c16280730ace159455c8ffd15a901ce47888cd112e02442ca404387aa13142d788a310ea203c42a8b0b18ee10d40e783ff09ee155c6de87370f3e1e641a3877b016a010a013c0950052298452e870914ce1a64352802704f2279a019c45b1cb201ca013ca5914ce28bc01988f1013215942ae821d119a225c4198a6114ba1a644ad899901d2065c2ab83550b2e054c4e5802702e5054e30f83c281d3296453385650ace298452e86991baa256c4cc891b15aa1b7c36d858b0cba087c1be83aa8133298452e8c6114cd01ce78d88e28067298452e8a670d32256c4cc891b11461fd44078c2f077200cc4f381d50596395c0fe8b1b044e0f3c7f187a10f3e1e643bd802f05c230fa019ca2f043a187c019817d078500ce52c895b1332246c31189ca80531a9404a870909ba0644014892b12d629ec54d8561127200cc4f782cb00e603a444b88cd0132354c5ff86a10d3e054a074c3d503aa228c75e8bed1bcd01ce4f78a9b0ac224e44d4896b125601cc47880e882a71974368899b03261652074cb911535026647888cd059615841bf87470dbe30841be865d043d01ce16581d509be228c43a87f5101e) (ReplayFast.packedGroup 6 0x3e242448af70b52168c87f853f03450cee4f58a1c85fb3c0451442cf8e6a0d0a160c6ff0dea0abc16a41f594a62a3c51f83d5202507260fa81c8854b2a3c51f8aa116162e7c5fd429b8896112424384da8533278413c8a1e814f185418d80a684ef0dec5e38a0484d314a47d742158e1a001a0fec37b03a506a6845877111e223cc6178c7b16e606a454941d3a10a0f620d4ca9513de1944610417383b6422c65b877111de05cc00588f70f260dec82a88f318f623c440788a30c1219444688c210b92260416d8d7d129624620b9ca9304f227c2070c16501c1054e1578240825f0a441b540f392821cba04bcc59004e154204ac3e50bb100ce04b8cf0804f04dc67240078e1200cc532803314ba025452f85b714ce003400386e706ba009c5308a5b0ca2440c1bd90150dae071460540958066001c0068a650dce3cfc0978f3f0dce06a2019c007012a1b9c3848a53000e02543738a99000e025437380f300662a0c65b8a8f02a6137c49d8aaf202225ec5508ba520ae22446bb88f111de21d444088b91ac6143c31a840908a605c64d5886082a72a3c26f893b155e40444dc897b15422e946bb86590cae23c447788f51102226c2878ddf1ec1025638480f3006602540a9803301e632dc006800706ba3e445c481710c9e2a6c55489f90f4a22aa0b8c03302a6001c006835d1f2207f407981db002a32dc5c4864f19be31140e281bf1e1e0db4605817082a703cc0198153012b43cc5418095174a2aba04ac77311e2220404a8d07200d05c62b081d282a70034003835d01e605c409e8f2315ea348414081530e6105c6006800706ba03cc019817102e604dc62281f3051e2e220feca7b20e629fa0edc5451521074e845874682e72bd41a1806900ca20ac3944171801a0d7480a81e901ce2bd45c4848b090a04ec2a5817312c903ce006800702e2074c38480f283a7098c1028fd30d66004409d8343159a3c0a079c00702e200cc0068205042a07f409e8e6d03a603cc13481db15d909a6782845b1e350856006800702e2081418d84d103fa39b410a90151e0a19a422d86ee842b04f4079821505fe349c7cd4215827a02c469d8ae881e7031c07980b083fb00340038171040a1b9c0fe88de840b1ad41308fd283fb118c0038171001a38cc00983971ed2019c81141718e1205c20edc13d1e060bf422d80b11a76154a0e9c82b03e60a34791417180660034003817104c6074c0e181db04320adc15c8b2683b7003480a835906b62b244b68f9a83a70034003803302e206a40ef90f28353098c00a835d1e1e3e441a181371586311481c891482e30034003812f035205c41808307063a036c1a1833f04c23d6c1cb41719e060d6422d817111be04f40c885530366437a0d4c00d035207cc415828f051a40e419e41a9801a07a40b888df027a06447cd81b30b06437c693845b1e05064657c868e82e3118c0b8868f091621f471981739a82160a0b8c46318b104be1ae8ecf025e054e38d8300825f04bc0f9828f2072348a097c1e9171219cc5f340338e1200ca074c67919cd02d62ae8f5e8087019c032868a806700340038027008600cc30680e9016a00640f38ad900ce0d6c09b8627067e09741cb808508ce410205ac0e9016a039a074c06503de2b62073cf0300d604dc57a40b58cf202d205fcf1b11b102d62ec848307ca36ca019c00d000e009c0198a528087003400380430c1a02d43328cc30bb6079c05f90231e060cec1cb8d27214902fe1f5845b07ca3c6c47088dd11b2231c44484df20e1010e003800d008a009c05e902306da010c05f8033149e29544f289c90ac2394c72a40bf950a3dbc4e782c11839010e18e8042817b19bc22d8c58808b185484740439e063c1418181ef01a201aa019c4df0ee62a6485f9011008a23c44408c190352276c309831d1a0900a63378626804f010c79f835d17122cf43408683026e189c5a48d2104ba2bac1cb40218bbe00ec2ed4007801a009c003802100862992010c00714ca001c53380271486280452e895b1332246c006832900420dec16d802914be16dc36b88f111de23dc407881b1bca22e400587931afa3774139820b04121e043ff87a3049e376a014c66d1c4a04940198f88800f009c0068029000e282405e8043153102f60068a9b017a2a643488cf7211619b4322845b1f1502f653d8a99153633dc54a8561127226a44b5892b09be30141bd82db11e223cc47a88f710ea203c40d888118f6226c3c98bc91bba0c442878d5304e603b43d180bd040a0b143c0809b0762307a05ec9a912561e8c287896b1336087c2038cd10b1e1e0404d83a10039026e1d283ab068e16345c68736800f1c240068027000e0084348802909be284485f8aaf2022183482b8d29016a199414d8cc30bb62adc3238bdf07e223e4153817d05b631ac4ed40218d2233dc021809b1552422c33680208137010c34885c10d261a643d2890700430084322864720fa096c1318aca804319b404d4007800e23c40138021001a1e445428043150501d674c826680431c240138021000e23c446680bd00ea3014557407580ea131460286df059627e205ec00711e20114010800711e2009c006807511e230144fc8a41119a3084327809b8c2602362ec83eb1f1500860108027001a05c4046409986ee0b141d5408d8042001c4788c051425))) (q (q (ReplayFast.packedGroup 6 0x44007811e812f14ec3b4873306c23e242678e82804f0854016853b0c260f9407c809700960c8401380871e2216745748204804f025c07c821507ca00b43098027043207d45ef857115d2094a013c21507ca009a04bc0f9042a0f940168613025e020c07b8097041e04f405880e1059d083e041808704ca01fc10781e120a109961f083a11a8e15741538aae812f09841328097170e01fa04bc463012d09967ae8b58825f00b410a80f907ca184c01381f517be15c45748265054a0784021812f0bba34041f58afd00d50a966628264825f010c097426588220f8404041f587ca029e2ba813b014d009e0878bdf0ae2009a087c57506b503e610a83e5005a184c07c839f03ea021c1328205002e04f41678e99068a0dac0338467021d0816152825d067a0d141028137025e176a132c08704c20aa415c8265170e0a92132c26519dd0a966d583e100fd0996102905083eb184c1f2839f043207d42b88ae904a63b7c0fa402788c2009a129c265054a0af41f083eb0bae094c04042bd993a1772152cc9d0bb5099613285dd0bb2010c4f1426587c20fac04082050bb6094e57e868a840b23e473241f58026004470a8fb9130a003c707801b03730dec16d819d84061a645ee40f98c26085429d804916ee0c7c0ce80830156167c57480f9206d06767d7821b03c234044948242805b0854016803e8317091415e410f8672154206fca5b146a2a1c84989ec805b037c10a8f810eda00b40dc818b021e1ad415a82bb196e0cf478184d303ea15741ce410f842a037c3b6802d021e062c0dc8f8104a60ab41598265040a067426986eb1e06189c4aa81c5196e294c54c8aaf13ee080c152419d81be08547c081b9031600b4087876d04a608143ab864f0339085e10b90c0833b2abc82b819c84cb346c37b8f030c4e3c8c032822e84a7085416c8f0309a6094c2ae8265196e0e765328a5315322abc51f90571b0d0b6619f833d026e04f44158c4485530984593426584c2191c5838137068906e610a80df03163e040dc825309a613341cf8397001e004c0088fb31abe26147dc902306f641b446b42538eda07d2117c28f0e5107d6129853f0b45047e7078013023e26120dcc5710aea2f7a0ceca6514a62a645478f39147d062e08780df042a3e0401681f4823f38d446b410f81be08543b6861b16ee011c08f855d0ae215d40dc82d1021e0c6c39582410b320ae437e410f81be08547c0876d0c362ddc08f855d0ae215d40dc82d1008e00b40c5836d1dae05fc15982651a3608f4147806b026e043a0c5cf810eda0b4430d818b04ca346c0ce8e9d068a098475841b99f66357c1d789851f720dec3f0411f842a037c3b6861b16ee011c08f82d103720c6c1208243041e07a4574822e8373037c08f82d1010608543b6861b16ee011c0168f8103723b5c0bf82651a3608f41478f9b0d1906e606f811f042a1db430d8b77008e3e04168861b0316099468d854d033b04dc035812f0855062e0418087056a26ec1a2833d1a8608f208fc21501be1db430d8b771f02047c5ef84cd04a50486097833c823f0e7c10a410f86860d1c07a41038206284a07aca6514a6284457089da814f2ba407a818b033a3a72016c21501be1db430681b90ae215d4053811f005a04840878ed7055a0acc5bc86f70cf6189a087c2a9026e036c343810f00d6134c56f8b7885530cfc1a28f0305522de2090c5750c1a1db4190859902423b5c12fc2ad0df9047e0538215037215d42b8855d01be18343b6908d1c72047c0908ed7055a2de437b8687026e154483e8467003236aa090cf81024204dc56c89e3193904861a2825d0aa241f46d540a7842a06e42ba857101be18347c0876d16ee011c5ef82d116f2048409b80a7068e0b3a053c0df042a3e040dc85750ae21db43068b77008e029c5ef825f0aba0a9c52a8a670ff6284a153c37b20bd097e3328cc284a716a40bb854c837306e406f423795d20974129822f9a8e01fa016cfb31abe0ebc4c28deb005a383a0dcc60d0a9a04dc34385d920fa152a090c2d10c1a1a1c035826503d626ec11e411f875e3ee4009800f00223ecc6af89851b12235a06fc21501be00fe0dc803e81bf0e741ed82a70aba0e747f086c3023e08542b884230aea1da4399872f068e0d841ae8f89090a3c6c4ae80df04be14fc4278551066e0ce409082d92085048618f872b024208dc1178de3006d0b6636183bb002205cc18f84d70e5608dc090425f85b2175428c88a3185e3d542f9825f1cce28bc4d989c6873b047c10a8585073a0ed63b480f2823f08541f283db042a0f9415385750ae2157405e809709b241f42a483b506da0e5c159829520920b3c67283471e063f7c0b183f1153629545338df3127e26f4509811f15c2277208fc53f0b5a1c6c38b811f0bba03e40e2809d09da202c62a43f1972223c44408d2a87cb1da47c243c387421764242806a804f21f457490f7004e153a153c21506b216141ce821506b20a9c1e183db94ca2a645578a3f03fa2a821e1c3c3072e41241e8c6711f350f0e05e8ae92036408c43e88df023204dc67289e319250eee46b88c71112238c46c81fd880a07f21dac11920463a641a2864315950e862ee828f0bb10e761ce8a52873f04ec59f439d8fe22a621adc35b02762ba408c807c86b7020c04283ba86b31da4399872f06c2) (ReplayFast.packedGroup 6 0x84e3848213003e0f7c1f48dcb04ba2a043848a27213e3f340938a0f003e345411ac9d906920dbc11a425d8afe15f478d88db04ba3e2455542138e122a345078a9f154a19442d88a8104261c2454f8a2705ba157400f8ad70a0214dc05990a713b2113c1a4819905ea20444098b5b117a226c41886350b2a1b541d642138e122a04555870919760e34507857914c6007c27c8501161e14dc05985510426276489181990e6e0d1c16d8b6312090ece1d98b090c910eee24a864886d7407c4b88f74866f10541e242158e1e32da09cc06707d224c2065c53709f5007e384801f0196407455540cb8e12032c19b87611555032e38482150e1e0cdc065801f06d60eec43e854b0a9a116c099813900d6339415a88da87771c3c3848a97151a16bc1b58a3d154a2a042628215144e0cdc00f854b0e2242645318afb080a283c16e83bb0d2219045628c73115a22cc5558b5b10b2140439b842f01660d1c78643bb803e0cdc43e87090a9a04e446d854b08b604cc035825903021d6c7b5877686d71c3c3848215066e032c00f836b1555085619b801f1f360aac10a839d08710ebe0998ac30e9642421cec675171d0dae252909907de438c1c043378e120cdc8578aaa866f1c242bc85730e1e15f4211855d003e24dc4da8a3d19762a0454b8a63154a0aac3608405098a0d6421783c7066e2aaa1acc40510a22c3444a84eb175a391c28a869b21110cde28084f91212429c2a3845b0192034c03f8ac3216d0c261558bde84a70594159401f84a6007c16cc7611fd90af6530841f13ad0ae620280eb179e39dc68f87010e0a139c34d85ed15ca0de45774235a0f238b4651401f8e122aac129870f0e120e543af854d0e2228f454b8aa5153e1a4c54084c50b6e26d44bb8a63046a101469f86550ca63a044598c2f10b2226c466842f0f66326c1e382c5003e2bec2808595097238a42b180fb1e2508f6023823c856b07942ed42b3967a01ac39b828d0bb50ab619c8adb0e6d094e12982a9a15e3fb212ec01104ba413c19e42a786323dca134c50101a643b2129c7091556094c132c74d1f95097e66f8e7284a71c2438785790ae608ee54f8aa5151a194411a42399a1a1cca11aca3d14c62a7c5408aa511da2a5a04bc097002508c60cb83a6841f083c055422f998e0a6a10dc57d0afe004a10ac57d0d7e3d62107c1a502c213f2102cf630a9907d670788e910cd054e13489bb02a507a65148a8313b628445aa8a64830b3804326417b82e61c1411241779b422882004c00909f105d60ba87330012352c2804173880a080c0758ee317d502360468a0682e316c488d412f95ee3c6a03ac075068904865338a13190e2772087c11700950236524808d0611041612d866b0c8d00ce557837b006503e615d86c881c31a5432885b1017b18d46d18740814f1c2c015409788361172046c2db140d00fe2a68137167a0232015c709005500b63b6861b16ed00ae3868027842a00fc10a802d0a76009c3b6861909aa025c01582390ae23f4204bc0a70aea05ec2d5402b80560854016853b004e18643b6872b1f02135405e8ba90ae215d478880970c3208d45ef86fd0dfe0ad47588120817b1db45d485710aea08c4343813712ae058c19f402b842a00b401386190eda13540158ba90aea029e76b825f072d00ae10a802d0a76009c30c876d0e563e0426a810f175215c4788802b012f0c8408b89568057186411a8bdf0d6a1bf2013c215004e00ac053809701c21da45de4097842a0ed405e809701f23c0c3478065194a08ba07cc45b21fe3b5c1cb82b30c9902f605e80970ce2189c130864321fe0e5a053c02b004e029c16c835d21e5029e0158027042a0f9405380e081ef16dc31b40e195322abc55389f71542223c6189044814f02f48114033955e2a3c55389f71e5e2a82015c027042a00b429d861f06361cac022876914a600ac1b680a701c2299454c8aaf137225ec5478aa713b6137c0758aa11da222440e9803311e610242b5810481c3025c07082bb055a0adc159823b0c9a07a422d868e81c30e7c1cb4097a09240e41cb85751f3500ae0138215005a14ec30f831b0e561da4529853b008a187c18d872b0ed2299454c893b155e25ec5478aa709be42fc2d7837b012e2a8476881d311e223bc204840b11461ee445c81710055025e30f853b06361cac3b48a6509be2abc811810f00d23e6c76f855d01ee03e2013c02d042a009c1b68097014e047c3b487330e5e3e2419b8af8812f009c1b6802d042a161404b80e0823f2a645578a1113ee42fc16d80f584062f72070ca6512762abc4dc8a1113b603d4643835506a620645909065163d029e29d8049063e06141cb808701ed009e0138215005a038404b8a53155e299426f80a7196e28443c7888e814f038410a802d012e029c55740f9972223c44408c1913b5029e10a802d01c2025c05382611a2203d2070c0a70106021c013802d042a038487980f78a76187c0248b77063e3c442d080aa81c3009c10a802d0ed20d64399872f01e6341c2ae83470c9e038454d8a91142632f44fc40e182e6410a053c215005a038404b853b014e2f7c2b884cb01ee0cfc0bb85a481ef0d1c55780f586f603d2053c097014d0386013802d042a038487982150c3e01245bb831f1f5e110c7bd821a81c31da41ac80f31a0e15c42ba8e151f72)) (q (ReplayFast.packedGroup 6 0x1ef45a284df007e0ddc55c81f50ca635c20fac7bd168a1b6c36c815115a9073630b8ae90a9a0a9409b8b3c839700d4018831512b506ee3d5877b01da08020d3ca3d07aa2a32000c70919720004555410d95b207ac035403f8ac63b82000c0b9204e1414387801f001a069c387829501720aac5408aa5153e06ec507800103762a5c1558a9f0a0a0a540868563007e27d48828a0f13ea25dc49b84df16422d6c66682cb0d260b6c82281d1185e087c607403f953e087401f81cc821b06ec50782ab153e16dc34989b512ee24dc26f82951916361c0868939081628f45ad803f13ea072c55c82db208a0744459821f1b7a366a0e5c6211791000654b8aa50d2626d44bb89370652137c54686510002158c2af8ab9097e232c6ea86d90db60b2456a8441199a2cb445f4001952e16dc55286930652137c6458001021906ee1ae823680032c846668000807f185c01f41a7803e29420d1c34b074a09b4195418ba0aa2b543d0834b0749059e1a587a081731c2465d801f0af202e4155815281731c242bc870f003e003481d80b882b725d44e040b98e121c3c05c801f0af20034555835d0e9a1cca05cc01f0af202e43878a9f1502283c006838d06522a9454b86930b6e007c528855d0af2298c49c84df136a25dc49b8427052a322c204810d164222e400085c115563e143a881670a22220c4438c7b1162208456981f902b6102420584df1d1208245e48843134e171439e41678b822c8434984df0b6e322c204840b136a25dc49b829505b62bcc07780ed15a6269c55c88b3116a30bc422889b104223342e28167183e091c6de410d8d26137c2db8c8b0812102c4da893712f100065528a8d0ca22a5c34989b5126e228445c8abf135e2f94000805d0f4e2194401824f0219059e2058b2112722f2407689a7157206ec0e58dbd0f4205442c7415b85c20b7c0ad877b0ca635ca0adc6db0c6e0afc0c540b9803e15e405c81538e1e003209fc73304be1cba086c63b0776260205cc5790e1e1d3455587330e5e0d8459e823a803f0aa400f857305b1007e00f80b907da0fa409f81a7021a056c0b3815303461a3a0b3c0152212059a0d3c709003e02e409f83e907be0434555801f0e12407c4b88be9158620d406b83070606077c193415b827e007c05c83e9021a15e42be857f02b6033c00786c11dea34ec0588549026a01ac6ab81a385220a3c6284167819e007c80f89711dea069c0b38ac282b715fc2be813f021a056c5ef810d003e02e41ef83e9027e056c2bf857d07da1c24360807f21561a3c148828f1dfa0954627415b8e9a3b3a0a9cb410a9904fe0ad813f003e0434384854d096a3bd405684fd0a42054a0adc10d0afa04fc2bf800f055615e400f87091dea054e5408a0f144e298c4ec836f16a904fe3848aab003e02e40a983e907be04341ca854d075e054c2a680b90e1e007c1f483ed078e0434384813f026e10fc0af82050e6e193c2908a0f144e2a3454b836f061104fe035839d027d054e3848aab0e1215e400f810d01721c3c1f6857f0afa056c10982ad064a068c27e843d075a1d4436081530e66261461c834703e90eb61ef83ed078e283c5138a8d152e236c855836f0c9e0c2668e8fe6855b1c242bc80b9042604340ad801f0876068c27e4213803e04341ef870f0afe15f42bc8537087e2b0c397803b0ea208bc85580368173084c086801f0e122b042a682ad17d23df47908dd70a0202cc18480b90e1204ec7ec430981060aac09f42ad84260ab212ac07f04aa1ac210ac6171f25084e2bc82130a0202cc00f84f90a6e1c2405c4213842615fc2be83090219084e2bc810d003e1c2427c85010a6e056c0d1c0b301732a045138a63017227620adc74d01e5043600f82130ae614bc2a68da50ec2152c3428215196a00ec04284cb09521694225815b0346043427e421584263ffc00f4213803e1c2410a8213075a0fb41f483da875b1c2410a8213144e1c2400f8ab513b22a046eb850114c602cc05c423595422a9c62f8a9884271c2410a8a27141e2a041d6909f0426007c2a68d15024e08d21d0c5fd07410eb610982ad803e086e2b68d7e842b007c384821b042a0fb47be8aab04bb2cf45c442158436084c384825d1556007c1f483c70e122a7c5468aa50ca22a0410a8be9113a27641b587110166298c59d8ce30f91097610d82130e12007c55a89d9153e2a3455286511502375c280854b14c602cc2278b3b0f921c3c45c8c5f152d08de11b8efa8437084c00f821b07da097210dc2130e12086c555425d8a9a2ba409b893084371c245468a0f153e2a9432885b1136a24dc00f854d161e152c5748139026e0f1c65a82ad1f12123c388833d14c61c3c1b68a9705b6171c349889f19662b1c2048bf284271c2410d8a810426007c1f685010e12381429b89d901660f1210dc7090426086c555801f07da2d1a10dc213003e0fb42808e050a6e38a42a8821b04ba0eb210dc57f0afa007c10d800f0272119a1d6c01f07da140470285371c520e34132c759067d09761328213875a372c00f83e907be084c384825d07b7427c555901f06d61a221d6c213003e2ad438489d915021404059870f075a1c241e2ca270af202e453143ad8e122a7c5528a970d261404059801f156a2764546865115561c2465d838d0af2298c7878245033224143e488b901ed) (q (ReplayFast.packedGroup 6 0x11c0df882b0ce6099c158824081a32ef401e8b890eba1da41ae8f0f06860604068830304aa3a94242848b0a963bcc4b4839681a30d0c393808989f213f424586c4807b2e245de835d00d21c6c12a401386ba1ccc1ae831d0606034475980a7018e004c18081bf05021d7401e808304ce2b0c5c4403d82820b3c7eb401b810201fc03e800e80270d747c68f0e80233f64007c70b00260044007803d070e237c3b4801b1c2a02242248ba308a500de101874117ba23c43818f18803700f41c3801b0ed22f7a00dc03705b6112c7dc837b1c1e00440078013089a006c385819d130900de176844b1f7200440078013089a006c01b8c6d0e162614044869908ba37ac18f903717be0024431445d88963ee41bd870d17b63eca229c011001e004c224886302ea237a044c03d070e14c4224403d889600440078013089a006c7dc870b130a1a6438589850e1a3ecc7dc856108a6357c2c2873f11e2228c01e8c2f011100f63868fb3089a0044009800f007a00dc38084df11c2218c29a829b0c26221462184f886e30e747cd40898e1a3ecc04f856108a600440078013105a022439f889111e2220428883711abe16143868fb3089a0044009800f007a00dc2d78dfd0c260a6c2a08c191bd5114e3868fb30022003c009844d00361c2c4c2844b08463ee2228c0eb18c61e220bdc17b0e020892226c4510026004400788df0ece1132228c70b089111361cd899e888714ec221444b8002267a224c02b133d110e30c8e5a8883019412d8f6a839b13940e6443995061c3421c443f880a343c5ba443d81c610ee2ae83ae812314e40248d07063e083c04280831e221bcc4df8091048510e62c28406886f14cc6cc443381ae3b0a0adc2e302b6279c6e28a5c82b70b8c635815b1b8a274a218cf111aaa168a05fc125017d10ae4ce80011379108e34c84190ac21c04637441b8ba2420a20ccf1f172d104e29884fc82cf0d340b344118b2206644e6440b939e107c50e440794ca276c5579011080d102650c84038ac2100c5d2440786f61d0c201c8f1103622041ffcd0918450ff66f9800105590fc61a1833d03023b5a1edc36d067a0f121e5c0a714e90f161bd8e9e8777254c52b43b981ae13f2156c2ad14890ec63c18d58875f2e441bd9028803f432c47888f7185e1e4c1d88783003e0ebc5038c8314190ec65128a1f16ea28821d7d0cb11e2203c75b8db0875b206c64743959b1e38ea1c7c65b08310e360158a76857330bc440881b05710de633b8fce86b70ffc2018aba86af0ec4206434b8b7e20ea19dceb501aa25c41f4850286573084192c8eb15790c560c382d8861310541f0844685cf01ac59e8ce685b316040008582855f2a9454b8ad3153d0a8e00082a2855b137c52b42ab8bfa1762154ca4113ba27e4385870d15361dbc53382a58e0205ea12fc2970bb2021c157825f0de90a5e2ec84a70dfe097e21b8da684bb1da439741018c3e423a003caad0332161407585051536001c29a8e4509f213f454883c707d202cc2d78f8902021cdc3e4864f19c508de5158a130a0a0d241b7823684ab0c0c78280d7051e01aa123c0a714ed08de09089dd103620cc65142138056286a102c001143508060b28b3c839b16f441d41bb8596053c7954153834e2942000c709000102e62ff8e90800300045554073938a01cc4fd40b78a7a168a054c7ff10c21bb2000c4af0e12000204ec80f18a9024e16e8349065500063888000803f0dbc8194003867629ea000c01f02a6000c05c809d0eaa000423090010c99000604e838f0126000204ec0031582024c05c800306b600060008bde812702e400180f31f361d3c691400d8f461e7c3c081bb01da39e2001c00315550016140826680071c3c00f800d00063e0c552400381720004387801f001a33242478a6314a2137c54b8a9f150226d44bb8937000a206443f88ad119600fc82289f50006283c1ae869318ae1784679809f0126269c0a1809d05ce3fc45f98d3d0825000e54f8a971502007c52884df007e02e40008cc9091e26d44bb893705b6000c43d88151afa024e349823b0bc2087c55c86d90ca61e82001c48f09be333416d803f0d2608040014005891e007c0068a9714c6228459080930152220c443888111621e4c44b8329003e29445408977126e00142f0856303260de46ef82368153007c52884df152e2a0401f8005941e1a4c00f8a51150226d44bb8937000a207463d88b1047634fc2f0809f0f5e2ae44238dbd0152171460f4005941e0ca400f8a51150226d44bb893701522a34109836d000a050c12e40058d26000c17382e5040a22d46178793119a08ec0fa83cb0ca60b141ab83a480071a4c5f9830f0006001404f820b079630bc466823a81530d7434985b7136a25dc49b8651115617244fa81c500c60c040598319182627642ab8199016e23340fa40939642123c54b869314c6007c5288a81136a25dc49b80931106221c63d88b1104208ec62b85e119e62f244d382971571024e531801f14a2137c5908a81199a123c54b800d065225dc05c803f012602a44fa8433039a28f2054c203208a2bc426f8ccd0d262b4c6ee8c2f119a0802049c2db11421b3c26f8a97136a24dc5468abf07722f9407680bb0f0e024c054423b8592195436d42379c620eac164845084272d2409b825c840b027c5778ad28403) (ReplayFast.packedGroup 6 0x4c0558719204102ae386853909fa0324055804702122a2c2d880011552004c506812f0ed22984806870b0ee22a5484588f111de228c61788b918e628ec09c8f890e6e193c625863513e6113c0be854a8213042429c810b89f213f406981748213004c0238a0d025e1da400089d720422aa42918a61201a03ac1d740ab825e1c640d6812f0ed2004c023800109f213f41e38fcd026e04ec71481a502ea1c2c05581090e1a33ec700854b0aba1dc44788c2f1cde405a084c1db0ca20e4c1bd8db717023b42055c4fd002613e47e68e290212042c0978769027604dc0d2870d015506b609780130002284c0d684f909fa3f3409b8e2902ea2a440e489f918e21e946fc41c98ed2011c386870b041d06b638c812e82eb0fbc59e8f8a825f029c00487330a723e24097817481bf037c5364179856e0862090c5e313be284c701803786f600da06fc69905b60dec5ee820313d101ce76d8a98809f017c4f040478e12037c02386191462013c06f80470c0204840098a6d14ee01cc386867d14ae2cdc534412181be011c300861b19ee29ac4f48a6d14ee280c16d820302423b32027c0df009e1c34156404f808e186430d804d19ee06b43868179009d06b63b380470c32180467b861b0466037c0b9870d14b628bc4f38a5d14322fd40908f8f140105ce3828701146227a44e6817314d9013e386804e8243207445887f7103222842d7820317d6075411184291635013e06f80470c3228c406f8cf714d608cc02386010c36013c50c8a0113ce0fd452e404f808e180406f8a6d19ee011c30d80df0466013c20285af17d627a2027c8ad16b6280c0278a1a81bf011c3008767073600aa058c7331c1213f2047c3c5143229644e58a01072a2e42042c08501061b32039c3751435011e0238be315ba1d9c399816319623e3c77686670c9e33dc384870b0e1a0f14039839b09fa14d429885010a720aa41e389d1095101ce75b870b196e1c241e2870d004e0b4c15687b90e0e20ec3db88f1102a20844568ae702ee0e1c25489570a86037c2e48b35136d011e5f18add0ece1ccc0b18cb11f1e3bb433f866719ee3adc384870b0e1a0f1465b8047004e0ab43dc88f100e6001c4ab84a880e72f8c33387671dda1c247c78eb719ee19fc3998cb1008e1c2c65b870d004e0ab43dc88f1078a01cc24d84a914ed01ce5f186670ece3bb43848f8f1d6e33dc33f87331962011c3858cb70e1a009c1568707104220543dc88f115ba0f141a38143024212a41568072808f1c2c27e85350a021c8429c8047126a00640e4408d816201f2039c3c51d6e193c58c808d00e612d43dc87070fb21edc41388210fbe2b9c196912b039612e40e281ad04de1ee4413832f0e0e2084419864f071a0c440fc80a3047a0afc1d1808f1d7e39aa25ac4b5011a16c44ea8bab149912e62e68ca91b8501ce0398a1685a7299c5008a4313ce296c52e82d314bd12d67038a06895f28ac16e8a1289531c243868d5b0e161d2453786a314d908f6016823c84bf0a5c12f85da88db093c401884108d903a630780e8894f0c647c341c7838e301a24dc76916ed126616589e888bb184c24d845d06ca126216ac18905b1097e12f828705a912961b68b4889473a6c1b28b3d1239126e341911e807300e43a04499863a3e7a247c6651b0512267c48e24864b0c9464d445d8c260b9a129c5c10c5a11742ec83ef155e13f41298e24890f11cc2ec85db07de0f9c0f581e100d601f406684fc88e71704316845d920e2aba229c5d90bb640c447c84518c3a12b432344258d661ad4008412b825638ca1fec69b204a1b621e6c5af0b6a08321cbc77d079a1e821c6c2e3184d08de323864d090a1192117c78f1721083e1c680070a72299c5208a9b080a2aa454284c509f20f1c2178851161a34fc5518a77001213f438b80d302032b0c62c848305663802003c61f0202284c1cb842514aa1c3429a879b0ece0ff438580070092083c042822f09f1001e30f870b0202284c3868a67072e2a144ee8a77000e08da1fec1030203187c18d80130e1a28ac53384510e16341c3958a9b13ba14d429d83fd005604046ad8a910b5e2f82228c70d0ed21d9c2128a550e1614d47228a9b003611365ab8970884b13a4123429b8a82012430f903719f6005c6088085084a0a6a1cbc7690a761e6a0c0c343067a06041cb444b8a623eb427e8d990893033403e4387953627e45fa8a2a84c7098c1a1421587da0852040c5db0bb207bc1f7806a80ff1a54552407d80fa020403f80108563019c4b88472854f1ae435b801084ab288420f89d28353000453940d1963a2b1c4be85091af501de30b82a6809f37d44f4401b8e12004c27e804f010a40fc00d404f8bc613f406b804f00d23ad426d8077060242cc147804b0e621c5c78840778bc613f406b804f00d2136c03b871f1e21006e27e80d7009e033c75a8013007a006c7c8804b03c60c042f187330e6e39ec392864f0cea356c0ed90470352340c2f190cb211623c44798299103631ec36c90fc809f01ac1588736807b0f7c27c4013977a1d743b48013007a029c3868a5714d229dc5228451139900f65c48bbd06ba00f459e868101ae095403187270bae140a01ec03d171203440278bbd17121d9c12086890563122c27c424187722b0a027cbbd0ece013c009835d0e4e1c8c29a830104aa))))) (q (q (q (ReplayFast.packedGroup 6 0x18643b684d507960444034848b058104461e58111076614ec30c876d0e5613544ab85a3022e067c0d08d55088600441df850d0d0e0fda1e5c76d09aa14ec30c872b07663aac08b85ac82230ecc29d86190eda1cac26a83cb09fe044475543cb8eda1864386870b076614ec39584d50796110c0888faa8797331c04384b11f6d0ece26a876d0c3214ec025870b0e1a10c21cdc39b09d20f2a1cdce4514a5067610e80ab070a0dec16d870b033908e63b49083047204fa12ec76921061ccc12e848b12e10e161c28a76872f2f2c533438d872e0e3455343978d2a0e34550439599b62c4c5d0438d81560e5453842d785ae02ac537838d05ae02ac6d443958d2a29ba1c6c70907190e4e1a48f96871b0b5c0558a7685af29d400082d715410e160558aae86970f544c0433b8d5e191a191c323059e15342a884ab00210c8e09d8aec85ff1a544cb42fd971210cc59e41218e760482169cae113990b0e3b685310e5500ee01d9082854f0a9c3d685f6857f15ec2bb8010857330cc43b429980be00e211ec2e50695084e3cf838f03ae173a102c05b08fa11d411e8dd10cbd06f62ed81ef03ce112a0bdc1bd03e100e63858038826b15a45a64039842600e44f0820514420a647228a15072227140bd8134840b288401c89e1057e28944fd8205037228aa01cc039026b1c3450c4039826a0c6c75b831f138a288415f8a250e1228ac1e28699007104d617e870d143204d43b1876d14560b4c50e413585321c3450c82fd1c8a2854510890f131e289409a8a1d0eca0b0c51589c50d321e4415c88f0826b0a6472282050a0a289409a8a2085a70b0c16942fd85321854395870d0e1214c429c8a1914560b4c50e4299840a0a62169c40313890a6614c82bf808e28a214cca2b1442289434c8a291436084c6128769143a288414c82bf0e1a10244e241358b0a04d2161ca1b057f00ac15b8a29051314e486c831f0156077427c84fd21ea2b0c097836700760a241c082430092380215bc39100550aa60b28ac2853b127414e87aa84df130421a42538fde083211ec9590b92171c0e78396846b3394040401f8e76007a047c73b011d02fe00080be8283000462c40cf85b63842013c001004d01f6067807c8193032403e40c7818e01f209ec13d00f902b6056807c802f005c0a0419d93d20674536411f846a047a090c121141108d61bd8aae844b08944e64233805219b453a4223943a273c4ba8a588387079c0e1421994e229dc53686990e8223cc63d8c2113d1072e5578a6d14e227a450d8699065506ce34c8a6c80e72abc54c82fd186601ca0becaaf2022425c0be8742805300a4336870b155500a63368665154e00a4336802b155500a6336866500522aac3868a9900022abc72280010d322a0c8088a65147e125c19141359456285450e8423143104061c282c319fd037609a807c81a307848644029820200563388029002a112c053402999ca0344014870b0056035c20940d18ce219bc3628413014d00a6672854d0aba15bc385802b1c1a104c01480010cda199406e853108361c2c12980cda1960f140be40298ce2339409b80290202029c0688e0d0826112c0668d4b04c503461e88ce5026e0342080c66d155503462a88e7b0c860d147ef818909fa146c16c402999ca04dc33880290c86154c67281370cde3c0c1678d2701a20042014c02916e1034600081b30cde3fdc81140b58e16072c068870b0a72086453890d9020200ec2e880b515862a9a080caa70a7229c486c80010432034438581010155086629c84f8841f38044a889350c89076e16d85af189903466ae8aa70e16076c0688a0c83b71504385833b039503460e5854103b60b6c3858a950a0a391454585af0a821d743b48aa9201a29c427e84f903ba02cc1f483471f120bd4512880b01a23d4a0eec539015613f4069844483b7002453841cb805629c205ac0b50c49069605a861b014e14c43b6872b014e0c7c18d81a4816b1c2c05380ab0d0a02d401d90830391039e8298cb701ce422c51f84191a322a5205ac0a7016a0c7c18d81a50156000405a831f087107260558a8320a632dc0e4413983ba090a073caa302722aa205ac0ab0e16029c05a870d03961cac29a80e68397000405580b50ee5039e0009006816b02d405384132106427c7e680ad039642cc7c880e707c601f20e5c0a70e1a420c055870b000229941e38a1105b6414c65b8aaf15422a3c5539057153239bc65985071cd502d600080ab0e16029c0e590830e1a29941e39053196e2abc5508a8f154e415c54c80b5142239bc659850705b639aa05ac0a7039602ac841870d08261c2c874831b213e4204781889d07d202d20e5c0ab0e162a0c8298cb7014e072654780ab00022abc27481c90e1a40420e4caa71532415c5508e711cde23c447788f3185e22e463d83fd046a1b6426283b2835b0a9c2fb41a5882635d4841417d91e2206c83a41759cba251a084d107172102ae05380ab184a042438c84f8827329044768a9a825f059414682ff06cd04260558c25213e1c6427e40ab8e1a004c05581090a7213e427e80d302ea2a2406483c7025e1da453e80011546011c54e8a5f0ac21c2c65b8771152623c421f88a30b8e28e432781391f1504260978769015629f40008aa30026011c81090eb0a4614d452f8d9d0ac214ac2ca40ab825e) (ReplayFast.packedGroup 6 0xc8c0b2812a83071c2c3848007030a060c53d8a3303fa29f20c2c1611b9d060e0b08709000e1c343858561153228fc82b8aa11b8e17ec640830d03a505d620189c681cf0584384870d0e16299454180e702c21c2c3848a830e1a2994003802702ea14e40c0c40313b505d60b0870d0e16009c38484f9041e380486941618e1a1c2c01380470156088c38c84f91c0205042a886750111006e00d85350899006e29a801a80830d840204149873a01aa095c50109fa14d4700408d803224d2043c08703d6078418a854900d6112404641238206191c2128175056a04aa026c70b009a1092042c02d0221013629f804d0eda1c3402387090d2202140cf816102461c7c2d387150a7e01340cf80070aba15d40c481870306047413283c500721d24478880f103630bc6a28543029208cc229414982ee31cc5da4123833e1db429f812302921caa0b0c19f0eda14fc18e908d0246052637281870b55026e1718a2680630cb419a81491c2500ae4bb802b0e1625aa015c02b12b61c344bb402b92be25dc2f1803112f6002601585310ed2002201ac76d0056104c29884d512ae05847414031800225fc4b18c63000225fc4b18561006200d428a407181ba0232037c6a303a60edc05e406d8106060202aca71008e29ca028c9b9030a26d4028898700aa2674055822300da260c15b81dd0a720a247c4872d09fa07ec72c80c880db01b44cc89b5133a015405582230ed22684201842a80db1c344da4055830a06444da40538a020fbc4b8830680a326d40c28191137201444d08769030a14c40ea4051848e26444dc8047136201b4037805300e2014402a81851336267421580ab0d3208ac19289a5131e389404d8f88848f10ac4dc8047043a1cec11589a51c8a01ca115c06d00de014c038805100aa06144cd89b9008e26c434c87bd182e23320eac00913390646015899c831b0e0433685d92062120c80f41858e1626d20bad0b9167d045e014819104b60d0a05fc02902ea2dea045cb5700d5010609b8322800f01040c68007048d003e04585da800f29dc003800f152202fc00a8384817f01040038021011707840f5844a801f001c8418531008217040d28e011dbe43d471990e7001e299c0c2864f1e0e02fa003c70b048e0e140458041000e2a4430a8486800f1c341238117070a022c02085c1155e001c53b84f91c02152c2a890f512da04dc58181d5027904e630f831f21b20124064813900d5088e0798c2481171c2c12385390446022c5094223955e0e1438c8ece831b001c557408b95362774542893f137a13a4291853516de29040458893105e06645df8aaf1456011c1c2818d0aba0dc46ad408b880a03ac563889506262f3c73b8d4d01163fe2110c1c51951072e4bb8937157506be13d87e50b8606ba0d9c13d0685021e0438020833b38cc16c854a82eb17f415140a78b6a0ba446a409b88b619cc3774093851a0594035408783c207ac03580dd0a9901ce1cd870d0082184c04380a7012601cc04d8a69148a295c5388a6f0776071a04dc0a70c26021c04980b513d206745014093870219b447c85d908a2192a039c6130ed201ca043c6130026021c42d80aa810f004c309808708ba01041c68013047e1c341e28a71055a356c0ba822311e623d447b8c7b11361e4c04984990135024e6ad8410810f0e0433690310bb218741f583e1010e217c08140418126010430983850396176c55781b3002608ac53b41b393f2045c55480930082184c1c28aaf0596072c2ed81c50bb20fac5098489007212bc0d941cb808211cc1c24041822e024c123853515221c2c54d89f90082284c55482cb03950106385809300822a144fc822113ba09ac1c383c510362abc41980471caa2aa2135c013155d088653b821997d200aa049c9f904322774520870d0e16024c54d4219822e01041238391142627e429c870d150a290453389bd127e2aa41c284c505961c2c54d8203080a072c54882330432177c01083c71ab60d64217421993f20b2c0e288f90442191c3fa8691119a326a0fdc4fd09f2034c0eacac312dd072e10181d503b633720d9c3c5072506365428b93155101060208aa9022f011c557409394ce0a94049404180822a441c2884d155d024e53380eb080a080c5e78eaf110e1c0c410839680830e143168117148227e40268585127e25fc5578769076a1ccc7678039068e284c16581d5124220444058b5b15ce1fdc563882310620f24020822113ba14fc38683c514ce23ec0fd81ff0746038c076818d023a1dec3c281650fb6200c1b3816d04d605141288092830b0f1c2e08a4104c2061434886bd20b1045e08b8769155d045e3858aaf0a76002453b41038c8e192c256846480e701cc397870b02221c24081802b1c8a43ca087cd490d95040e3848aaf022229c438581b3021e12dc4f4837b059631f2039c11100e614ec395908d021e133c384870b0206045c08f870d0e12002416083b51f1232dc344823902420a1415683db0f1e3b42004c0090055045e088839b02420f944d1803880e7193c08784cf0a760444384870b064212cc00b8e45046600ac34581cb04320a141488bae802f1a143478065051e0a14148830700e60cf41f881810686416c4808083015a259c00b410f8a761cac2d185ad021e045a160c0391346048208bcd550a761c2c3868f108223)) (q (ReplayFast.packedGroup 6 0x21e00489e8806f002401b400f8012003c01bc04714e9003e0bc800f0a6213f43b4825d0e5e1ccc1548238801f14c400784fd0ed21ccc100872e801f391438480070e1a1c2c01b8615001e08cc16b90fa806f1c24003870d0e16021c52e8a6113ce1a6401b40878e161c2406f811f0e1200242988007077213f47d68069194e07bc1f380871e0a0c0403e8039078a0a0c0e182e3020607e416b8bdc81bf39143858709001214c4003871b0e3e037c84689e914da080c0b940df8e3e1c6c38587090012001c090832101be02d20bcc00914e905de385800914d905ce0b98d7914e227345e786990ba5014602881ca82df01440d7402b80560144102416980a2084a0b3c05100560a720b0c05102cd0506028838e827300ac028835a825700ac0288ebe825301446f4400d8056014400641258056062a091c02b03e90466028820680f700ac028807a822f014431541118056014456a410f80a2398a082c02b1609033601580511dcd02ae01580511f310246028802b0251023e0288f78811b01444d34089805637ea042c02b1b7102060288dbc80eb00ac4ac40718056087a02ec02b0f09013e015877c809b00ac3c0404180561dea01dc02b00a22ae201ac02b00a21eba019c05100561eaa014c0510f0d009e028805c804301443d1401f80a21e7a00bc02b0ef100560288af280131c3438580270e12007c20990830a6200547e6909f02760024327808905220a3c142833d002e36647fd80ac802f420c1e38007034a05e457e813d20fe0f7c2ae821680131c343858027003e420c00a8fcd0a62104c0048709007600840d28017022238042a5855d07f100860ae8d991f5a0ad40564017802a1c2c00f80090e12069401940158e1a1c2c013801f082602cc0048709000e005c01a8a1105b600540108039045a0d246f74015802a007c014870b0e1a3b7c013853121060024384848b0d1e0a4402086cb0c820aec80d90f48083007c014870b0012005438680272106122c347828b05221c2400b8035082614c4003820f12a204e4714854d0646157406640358e1a1c2c013853121060ee418d803509163f2477e403586361c3438580270a620ee40148edf082600243848125028201f422d81df1f223c140878368802f005400f80290e161c3476f80270a62420c20980090e1200d41dc8017024a050403e845b00d6078c087834e802f1c24385848b002d00d600a801f00521c2c3868edf004e420c20980090e12001c50889a300720e7c00882611fbe0084245806b0522045c80d896705762522010c70b0e1a3b7c013839f00220984014841300121c24092814120923bdc323845b04ca024c08780ac802b007c014870b0e1a3b7c013908308261c24003801508360fbc0078021037a23e404986470d963bdc16040298e1a1c2c0138531210600a400a841b1b320fbc247800f037a23e409140298e1a1c2c0138531005200b430d82c3006a0c6c49e40298e1a1c2c0138531210600a486c8085009a37da014c70d0e16009c8418edf198e14c40258443127a38041dc8e33084a2caa00fc70b0e1a00a400f8709000e009c10c853500e22d5c0208a8303022992020c241203d007e028870d0e16009c014853516ae01c47228709000e013c03a804709fa01040598eb7078a429c1448c1d08c238a447888f70a9a203c40d87930aba0b64188830f2066023c00f8169163217c203ac04f0e1a00a4384800700ea2a0c3b98a651a0e060203ac70b0e1a1c240138029009e187c040404f8e1a1c2c01380290a6a2d5c0388e450e12001c03a90f100820f1460e812100721c2438588f111de203c40d8177176a076c02740418082052203ac70d0e16009c014853509fa01c47228709008e017c01c8105084a04ec7ad826480e300a4038861901561c3438580270a6a391438480071532404454790570e7e23bc03a8a1103b627dc040c091080d01d610c840680e31c343858027005239140e440298e1a1c2c384808d005202ac03a80710cf6401a038c075011a00840f2828703de07ac014870d0e16009c384800700e217447e683e7015a04f427e80391d6e1c6414b8d1680eb00a4046870d0e16009c3848007010201d401080710ba23f341f783e700d61b1406e813709fa078401c8eb70e32097c68b407580521c343858027015601d47e680890a721c2421c4075811a00a4040870d0e16009c05587090a0213e429c8d7f1c5225a42a88e7b002212142338189003201d40be40818e1a1c2c0138081023215447e6848520b90466386870b004e022438e87210bca021c7be8501078602b40ce8d410a95021e1f785d71df90206386870b004e00840f380710ba23f341f380dd010101c679685d880530234386870b004e00a4010812b024a0b1c0ce845b00d6021c06b81e700e2037418a854c810f1c343858027011a00a409582c7033a116c0928021010e01ac38481f105323e6c09b82d5023104ae046802900421c240f581ef050207941468acf03660a62046c08d0d22058438480070e1a1c2c54c8a6520222a3c51f873f01cf30c4639408d8306039c386870b004e0414095819d0a9619140b7808d131104ae0c180e7030a3f54386870b004e1c24003810500720e0c0b08e0102563df406981e8830b19ac48086471c2e09fc37d87170df10416386870b004e04147ea81370aa2) (q (ReplayFast.packedGroup 6 0xc15741538006054a0d3c003034d078600190ba83bb000c880411b8006046a0edc0031d1d07560018bd88397000c83c41c9800641ea0e1c003188106fe0018ba6837b000c19341b3800627d20d7c003150106ae00189368353000c3ba41a580062a7a0cfc003154906760018aaa8323000c51e418b8006151a0c4c00314c5061e0018a50830b000c5074183800627620c0c0030c5105f60018a9682f7000c5464179899e111a0aec35d05f904f60018c1914c504261ba8d9081f32f4c6c7897c800b06fc00240bf800e00060008100816b3a8408040ab827a040201cc039144d001e0038aac812f071470e408d8d2e1622029c50100a60fbc2eb901e80970234170804a81070b84026406780ce14cc069850303f60fca01ec03d02f101f601e80828097139c41d40439dfe0b94187401b900a0b3200bc0430bfa2dec025801700363392021c5fd16f6005c33283ed066e190404b401b842a112403c40178bfa381429a83ed009601e410a801b0892010c1e1801714e5006e0218e050a6e0fb40258b250742006c03c8e29042a0cdc623809700fa334c25683410e1e03e204bc04b0bfa0fb42ee8415016a08a42fb40438bfa381429b83ed00962c941d080791c523694710870f00860f0c17380ab0211010e2fe8b7b0036381429a8da5008601f4248401b8bfa381429b8da51c422dec33b868700fa1c3c05f801b1ab6025c19f8108812f057403c401b8bfa2dec33b870f1b4a3814025868707da2c9410a85371c420e8410d80790aba25a42248097003604265148a6513b62abc0758108817f17f45bd870f0d0e264c025821507da2c9470285370742177403c8449082a0cdc05f82a708d2062410d40bf8732117c05f407d82ca01e2025c5fd1c0a14dc6d283ed0bba2dec0258677132601f40f381bf0e1e40f405fc5011c52024c1a1407d8bfa2dec025868707da3df46d5404b8e1e17f4702853516f6012c59e83ed0a02035c6d287751f0a41ea025c5fd07da012c03e8f7d046902d66d283ed0bfa2dec184833709420be203ec5fd07da17740f38b7b008614041e1833700f9012e2fe8e050a6e012c1f683a10bba2dec0bd8dab11f2006405f8043016902fe2fe8e050a6a36941f68b7b017e05f42fb8417046d05f635d82f90bea111a0bcc4f909fa0fa4224806a82ef2cc485d417583da2cf44b884a682e7082c1bb830e804300840d58eee82b7033400f411f857235ea027c04f19f904661e085d8820701741294101800629ca06fc6a10201031634f803a816b036428040ab8aba153c6ad408790ba007a041c07d09f901fe86c8ac280e715742a58a7280ab035418c81ed0609011e09785de808b16dc34c84930e7e23c44778c2f117217a424a8c5e806f0b5c03f8a9e8037006404182671c66140476584591f12303200bc13d0aa1004e04e88f0801f06a486d4009832e064c58b801e8007002453a800900060b6c17180390026280a001c0470e121c34004800f1ab6001c3858b9111e2220400b82ad0f72000c52b85110f16006c0758a6d13860dec2dd81188037001c6ad8b9111e222041568a570a22038c3dc801b14da2eb4518401b816a001c00d80731ac2037a00dc31f0535000e386800914ae00243858a6d0026006c3848007001e00241e2870d055a356c3858b9111e2206c2d78a6b008a11740018b370a85006e01c870d00120ab4384800f1ab6001c3858b9111e2206c02a815b0b5e00da00bc7090e1a00240078d5b000e1c2c5c888f11036005c009839100aa006c2058a5880ab095452e401b91e22204023881b002600e43868391057a23dc3c988f318f630bc384800f0012356c003801b0d32015460088010c9e272c39b834717a501560ba8a2e8037011c007870d1c8a006a00bc0470e1a002452b8709000e0dec384870d0012003c6ad80070e162e4447880550f7213a447b87931036203c5388087124629ec50282770206321c0dc80ed0f7609cc00b8c5505ee0d5406240878f722204384800f0e1a00246ad80070156021c3c583ae810f1ee440d880f0e12003c38680091ab61c2c0438a6d0207220440d85bb0b72010407683170a2d02ae384870d0012003c6ad870b21a228247228bad13f9021e64384e9062203b43dd8273005a031417b8a6d15c6005a02acb9111ee1e4c47a889b11e2206c4078a0314ae139c2728a69123e29b41bd8a711e662f1c08b86990412142c139802d097a010400f892508de127a016c3550461003e0bb802d00121c24003870d14ae05e43b480550d32003c50182db037227a468389cd075a308a007c709000e00240bc805502ee1a643b4870d001e0ab4385823f00263b3c01c879105c61b4c4774037808a29aa016c0090e1629b40048037010e28c4386800f00120ab4016822514ad00de0168009001e00dc0558a4500122734384800706f60024007810315c229d41a38ee882071c3400482ad0e12001c5358a030b5e3efc01c801314e902ae0048a75008a00dc0168009001e1c243b48733068e2914003837b05a6280a01bc70d0012295a016c70d0012295c0048a31006e1c240bb8103080a00b405a8709000e1a643868009001e0ab4448874119ae23c448f80aa806f002438480070e1a1c2c01b811e824300cc00f411f816a29b41bd8a5713d21a641018d791621040e1bd800681bf2a1c4f681b9140d) (ReplayFast.packedGroup 6 0x28e0c4800f11fd01561f385d8802702040d280cd0296004c0be8003178623dc3c988f511de2094478881b030606740bd873b035e06ac32781db02ae00e45fa81b300aa06141b98ddd178e00b41a481731e4e11fc0518209074a0cb4319872f03521b3c7e78027059a064423b8805027200cc2b2849e82af1cec0ed819d02f606bc0d5864f02ba3e140c281a9005a3c9c367802708d63e2a009c14b03060674040817b0e76193c0098f850352024e4c98f8a802700e40ab818506920dd439d81af0c9e1cbc39b81a9199e39040e280930efe06240098b6a82af0354029414b833a02040bd873b019a06bc0d2864f029606140ae872f007206a40ab817d1326407a0abc375033220e436b834d11ea08dc44d88fc829706bc39d822b0296076c651414b833a08cc01c81a5010205ec0a58157035605640ad422b834a02040bd819d0296055c0d78199035620dc44d837b045623f40ad422b833236441154233834a06bc0cc837506920424115c8390465055e0d781990e761b3c0d48f85007238f41ba8349106e20e444d817d191a005c0c8414b833a1cec32781c3010203340ab818508fa06bc0cc819d02f606ac32786cf02b6052c013827b16ba250a0a5c1af0332069439d814b0e6e08e47c48993045508e60c280391c7a0dd441888250395055e23e819d0e7605ec0d7864f02ba00e41ba872f035208dc0a5815720d108de36781ab046e09f4013423786ea06ac367802717a609c4784422b82fa076c41c41ad868e1cdc0ce415b86a60d5401341598c9e11ac7c5819c82631b5c090c71302f9033616d8185033a193c5c4809a815311dc23e847b0c0e2492013c027118a198a043c5f9045502060548705010e06b40d28001000e196432b81af03b608dc16f82e1010223c443a80cd05de0bc406080251d7903360d784f30aae009427a408185da06ac3a0838b16a203340ad86a90242007c3e98081042203041aa813102b220c211bc64f033a021c11ac03917120612119c17d04631c4c0c4415b8e821aa40ad400586860b3c002422b992a05f20adc38b16a200ea054c00103b606b41158001000e056c001817d010e069432c81af015215943a488f111de30bc45c8f67000e1384271800302fa06940d58209009a1ffc7498aff092a0f62054c4e109c616c432c81af035608c42b3874911de22e41198209009a02a2119c1af0ace3d9a118c1ab011e42145fd422b8002001c0ad817d010e069432c85b10f7223c436b8007035e06940be80031aee15942b385b1107622b43dc88bb06fa00ec3fe822b049e06c45fd422b807620f42d88aff178a0edc1ec415b835a069400080070cb2195c2d881af03561c4c0c4800f09be1ee444b88f119b6377c0ad873e842306140d5874116a2033435481211fd2007a066c38b019a1d02043c1ad034a000432c86570456001c0d785650ace08440d285b103560dd4116817d00061b5c47888ef0f72379441288b909c6021c125824d00a1021e1968bc5069a021a116c713001d08ae0d2819d000206b4108822b000d079e1c181e7172108ae32c86570b62193c115824d070625f44778825182a0cb2115c38304561a9c35486311e2e06ac27184e1010a013400f8091069a42c2115c1af03563d1c3a4808511ea007c44d8dde84230ca404d41ad8b8206740c381a50002001c10b86590cae193c39b8347015e00e41ba80f90422140427e81ad02350846003803906ea06940be86d711ee1e4c1a381af0452086427c82110a4a08aa108c00706ea06940be86d711ee1e4c0d7818901ce064429b822a81f3001c01c83750e6e0d1c2e081af042208a410c84f901f2084c093871303122dac47788f7104a1e4c0e580d5045903e601c8347000e06bc2ae84ab04620b6429280f9030508c6059800700720dd41a381af041606245b588f111ee203c3c9822d01aa087a116c34704572f4c0c1422983e2428408042199b9632d483382128423001c39b83470a0213f40d6803906ea046a0d6cdcb0906380483b8213203e353c0af8cbe8237040403981271efe1d0a057c737068e001c2e081af034a2e247c483610432060c0fc8189001e086c0c880e7044a140427e8e0107c607c40808ebb083a04ec05580af0236181410881ac844b001c05981db04472d2c10fcf250309039e0d2817d0006039c175421b8a6e2d5a0fcc0070b6217040d781ab0a4a354427c81911c0207c403981f90416004414a871302fa33c447b8b8303b61e4c09083a68433076c0d780fb000e328c4178b1d0e861574039821309063352090c1970326048210bc1a5033e19440bd40578a6602c2015c05700550856034836a8203154408042138a9a040206ec0dd020104ce0998100826f04dc080413b82760402107c4590201082e2bd8100840f15d408042058ae20402100c56f020107f6230810083f315dc08041f588ae0402095c463020104a622d8100805711e401540b18ed602c2045c52f01150436308810c804b00940954023804604a20b7c02302dd07c62a5810083df153c08041ed857e04020f5d08b033e05f40d2817b19e2368c58041e99d6e00e40d7818512fa0d241d78c3711de23dc412879303960cb401683a5014609b40d8816a83cf0d2485640038006382a0bbc00302ed003e001800e80e7000c039409b8006026a028c00300a107960018e3e83c7)))) (q (q (ReplayFast.packedGroup 6 0x4f4029818505b6067c0c181910312321c0758819103a207c40d8b5b104a215c3ef883311e2051472e81a5016a3894336834702ba324401c40b580a6061416d819f032206ac0bd80b5068e0e9c17a813101fe0f4c13740b580a606142228733016a035401c80b30692087a0cace2920dd02d605a81371c023f04109418f82ca057c0b5c11f0a0105767c481fd15ee343466a8100827b3ae41008e29042504c61d283a7031e065206bc0d709f9047e0808dcb0425025604a8add0e6d046e0ff8b8881af08a410c84f8819713e47008228808f011c28040bf91960db445c8b5f1e1d01f601c8347006e2f4c4178b1d037e1d12029c0cb21d202fc06580530a5e01f406b836306ca022a06bc44501ae0c1c18181df0379014e05f8ecf0196014c06a80d7088a0d744b881290451035627e85010b3638040f840cb819602fc76780010351032e05f862d20123f0c333800703b6032c06a81af17121cdc3bf809b00720d1c0c48ba5023e23c447788f701da206c4128793061e338419683a7074a06c40cb826d02d5032e7e181db000e02fc80481af0cce060c5c4901f0e6e026c01c834717a620c4412832f024e04a408040bf817e0694029817b06f6032c0cf8e5d01c223c4451881b1102046c874844f030604c40c48c230e0a01cc09e4131803e06940bd851f02ba13e208dc0cb00a605ec0cf81a506f60384227873b03521ccc1bd834706ba046c01c40cb8cfa06bc0988189174a23c445184030306035400f805302f63e3c065867f15ba1cb40f9853717ee140c0e28dd283e703545d18501126a006415881f30841032e0d781310312100c0c180d50e76014c0bd8b89203e032c0c880f901cd04c602981af06f6069409888f70f2623c4451801f034a05ec7e3818303320e9c1a3873715ba035c280815d878e2602029c05302ba035c59e901f0e6e0fbc0234217884a3dda0ffc73315ba06a2065c3e9019505162b48144832b065408841fd83ba38a4080821309063f020eec4fd0a02166c24181f083a301ac27e81650e6d073e01c809b1e91070e0c8817b0d4618b400f85b7165e39ac0c483c71f4e054a03dcd2700f506fe2c2873b0aba06a40b740298ab600a4445416f8e5e1ccc14881f104262bdc8704161870625f478b88f10b66206c6ac8d7b03fe01420adc1bf0c8d0566094864a815704dc0ac8cad01550566095864482af433c008820703e1031635080c4813b1aec04e414b8c8a04a4035414588021452028c0ef01da014209cc4bb0d3e316c09a412d85b620ec46a87b71cd6232c477889f117a1b6c60d8abd0b9226bc31b82ff1cd2073c2364119826e084a072c1fd040a07c2066c12903e102a63488f6a813b07f4322409583521cca043c0ab042502060aa810e80f7081400840218c22020200fc087030a0b6c00081db034a001c00f8021030e00240d5864f033a3e040d6819f006e397432a865317ba23c44078de51afa01ea043c095003d020604381b2803f026c01c8021030e06940d5836f003e06141a48081033e19543298001000e00dc72e8bdd11e2203c6f2835100f7007403d4081833a2fc40044027973605ea00fc009003e067433e8216803f002400f867d0339007e01c836f013600840c380090b0a0694327819f033a195432984a3000e397447888ef11ee206c6f288250f26007c05c817d0b6e077410087371ace084a00fc03906de026c0d581b305963c547b68911029e0eac0b0801f0fba0104072816c80430024327802117de0672010c02700120694327819f033a247400381db1cba23c440d808109f20fbc80f80270c9e067400481a5123a001c0cf81db1cba23c4407881b010213e41f788f70f2623bc41286530caa17040c28f3309fa02cc39b818503560d1c7c483a7074a072c17d82cb028a0082040c51f0a6606240c1841f190e08d2013c0090c9e06745f7821680270d2401c4009817e020406681a50026061c0048027007202a40bd812d033e08b438981af0c9e062408c84df013a0f1c44982ab18760642096c081019a069400981870012009c01c817b0c9e17e42ec83c7015208b438981198312137c60f809d10e102a639d81af035606741ba814b104a1c4c4778ba50311009e0138185012b193c5c4819c8123137c11840278e7602040bd80950072009c0ce81a91f09009e0048081034a0334009809103661c4c0c381af0312003c26f80a9013a21c44058ccd0d9e06ac0e88026813b2c7446a862f0e7d025603080918e76193c04881c3033902463678009010205ec32780b9030a0874009873b03b61c4c0c381af0356062400784df12722dac054822f11e2056c0b7809c8013004c0c380cd010205ec0d2864f02fa000c09c80090146067402cc5b70e763e140d48611198a01642ae81ed19e20b4447788b9010a1cdc0808f89089e120431f86f9048a0aec1a2408581561cdc04a8f8880b318446628213015604640f84009810203340098139000605f40c381a500720e0c10e85b70e7606bc0d5864f033a2af447888ef11ee37943dc882500161e4c0a58c15070633841968059049609c41268653009a00240488565097a164a02cc4e3065a0cbc1258271049a0214026880511821f541668663075201640c9812c8297193c23e85570e5e1cdc0d483470d9e0cb413880268273000c0be80cd01eb06cc39d81db01e9) (ReplayFast.packedGroup 6 0x62455e84df11e60ccc63d80b10322062434a8039157a23c46178d3f02fa17fc34a8039157a23c440d8013030e026c0068c23156602e40c1848b02e900a6009819f003e001c0c38029034e05ec01b8981113e22dc02a8996807b004c01e8047000e004c0c3819f034a007c01e81a702f6260444f88b705fe01562278053840207c2023c201008e1cdc0f882131f120d8419c907d027607d410787130022021c06881810785003626f80070d2a06140d581db0e820b6c47888ef11e623dc0e68875101e206c440823d18f61e4c0a6827317922f1c006805102a2344c36e403d800e067c0c881890026061c0d284df0666007c01e8185000e1a540ed874105b623c447788f3039a206c11e8c7b178e3b64028404782322cf201ec03d0026001c0c4819f006e06440d2804702fa101402184a503a5011e00f835d1712010c3418af5169224b41b68d350365010e0218b88807b004c014c17b003e06940c8800703ca06240cf818702a6399c01b813909be39bc0ea88a711422ecc2b58155165a232c09140178526036c6904013800200a4009803d002e19b46ca8fcf0351005e014803d002e05f4003801f034a000c2db804700720dd405e844f045201e2023c029007a004c7c28379035100f60298185007a00e41a482dd002600a402c8d95035219b400380551c4a333c02383e700ca01cc0d9817d06ea078407a88190d22209470d40738cda18440868381198a037481882131c2e3e940f64065800e00e41ba8185069206bc0c48b6b11e2203c02f861104420e0201ec013007a01660038053030a007c0d2805900720dd4032817d000616dc1b980bd024e113c080406580b201940038013035e00a406b80550a4a06a40c1807d0e650196003805900720dd402981850692004c0d7802903122dac08488ef030620940e58127023e09a202cc0070322004c0148f85035219dc0328013005205f40018073034a014c0c280591c6a06ca039c1a50b6e06bc0c482eb03ee23c2033c2df010501960148677012501562fc867700aa39044c980170e6e0acc146818f02be074419d86af042610740e085f680530004003802900ce1484029818500ca00e41a4837509fa02cc039855d044501ce6eb83df0a4213f406b8d510426049c81f80ad0d8a04cc1b982590151019e029818500ca00e41a48375002606bc014800f031225f46c888f10306203c29b8053030a00e41a484fd0166087a032c007002600f4014807300261484029806500cd01ce0148013031206bc03284030305019e05a8dd680cb14dc10d84fd1f12034c04a403d81e602bc0d44029800e014c01e80650aba00a475b83c5030a00e41a4897d01fa23c40c1880f1a161dfa014c007002600f40298065041607b4033855d035606440c2817b003e06940f281af00e623c447a88a30f96226c03f8029030501fe02981850efe36bc06983c7012a17341a38f8903ae11ac0fc402989d206642ca807f020e02cc717850100520f1c0eb85cc80ff10b44c0407383b61d0a033c0f304c206a410b866702523e2a014c5911c6200a2032c065042607c42928194807b00f40648006807b01fc039801300a63cc43338737007a0d9c65f8283051a019c28084f90316044c08a8ac90dc6090c02f8038819301fc039801300a6035c0c58191030a06240bd8039035e003c1a4837512fa039c47780f9104a2b740e580d3024e05aa03fc07300fe02be33387371f1202ae0948101011702ac09d842480ff001c009817b001e0794029818500e6007c03f8add012a06b47c4846b015e075c1128501078e0c2c2e6407f826e047c28084f901a6062a039c073002606a403f87330e5e00f4561407f80a604fa039c0130352001c0798191033e05ec0d281af001e31fa021c137167900f60b2815f0a02380408040138002004c299803d00861dac26a85ad03422b743974043807a004c29980430efe35446eb80d307be032403f877f1bae0f7c06480d31aa201ac29980731586096432382010e26084c61a903e80ff035c0358f8904ae0cf41008ff708ce07c2021c07f00a60614003803d002614cc7d580730166034c01c844501160d24141821f1ed6010c405407f80a6061416d8189033e001c0ed803d002614cc0d280371cba2f74478881b178e03b470281a51cba23bc0e688b911e206ac0bd81e51e5e2c043dc829f0362142c2848c83020501ce10d807f1f15015e0398770807b004c02b803c80872c7464b403d80a6061400981db000e14cc021803d0072032c0298e25199e19b421b834905b614cc7d581d10166032412c86470d2225343c840cb8a66032c7d5403d8a66042c01e404385b6035c0cf81a51cba23c4451801f008636bc08583c7130205ea021c19f034a3974478881b062223bc00f8189039a042c02140b1984206ca021c19f1cba23cc63d88f11036228c0c8817b02720234021805080cf380432540659c9207c201ec53300ce07ec079844515863e2409481dd1e0e0322009c0b10a5e004c3b584d51d0616b40b187c0802702c402981db000e067c009813d0311004e0c282db030614bc611881910362d6c4788e5d034a13f4059803d00260bd201ece2900ca05941af80d900790196222826300ca00f205ac4fd1c52047a058c053016a1dac0588007030606140c480eb087605ba058c51f016102d602981db000e)) (q (ReplayFast.packedGroup 6 0x8c0c282db037206cc30b80150cda1d041c0873711e207141a38d2c8047067c003801902fa1a640ed8005001a008c3368741171223c401c818d1036078430b81b2804700640be81db033e001c0088015803e069400a8e5c80331c4c008c005001a16140098007033e061c0c481db002200e404d8019034a001433680070026061c0068737068e008c4b8818503922b8430b818307020acc29e8049025e058c0af811d087a084a011c4cf07d600aa00cc4df0356397400c88f111de23dc0c2881b1bca08f43c98f29083e03bc0768183008201dc3ed81bb03650046002804703b6004c0c3819f000e06ac0028585034a006400881848033397447b879309be23bc11e88f11036203c16d8bc9178e3ccc64381cd0f7235f4076804100ba16dc3ed87ef0046066c64c820c80230d740218b89067e0b3c690868116a63fdc00c846703dd00160bd819f000e00340088527000a00e4389817d1b7623c440d8c2f1e522dd407183fb04021472002c011007a001200bc3ab04ea0e9a008c007033e005c00881890026061c26f817b001a109c2c28039157a23dc3c988f318f623c440d87f506ea06ac04d8bdd0f723db461181b50b5e16cc07680750f321f74017802302060b2c61085c3044d008e1628099029e05b2008c189033e005c34f86a1002223c40c48013030e137c0bd881b01361ee47b685b5007500460bd8005033e1a8434f8cdb006603143488013030e137c0d5800d084e161401a821d0596072401480230286193c0258871119200440a88ca08097026c01c8ac7014e23547b6803b8b66014201ac03906ea137c0d58035113e21c441787e309be05340a0812500b60f5c2e384f50b9e16d403a80bb03b100d604d807f11a900a6561806b00d2407a00bc1ab02f606240298017030a00d4478881b185e00ec0be85af005100ee03c8004806b0614009818702f6067c002862d035601e40be85af06fe137c1c48135006600d401d88ad1196027c03388d510e2202c6be8082807700ec41e80350b5e137c4508e7d1076012c03383cf077a171c238845480a7067c002869900f205f2015c129091900a6264809f022d005e002835d1712111433a813700ca0b3c03d4005800a005c0d28007033e05ec01c837500aa038200bc007000a004c0c3803703ca062401c84df157a23c404d87b8800b001c00f8004802b00a44774005801a0014389908b196e067c2828329084e06940be804503b639740e9806f11e223bc479840d185e22e463d884b03c618dc11d87fd1d2500160028013003e0694003803702f607940c28189030e137c096819e800b004c002801f034a001c0cf803702f605f400b81b3002a2e2200bcf2f017e442a00accdf002a448c00b81c50f1a227c58e8056802f0d7400b401586ba0a3c00a8214802f018c00ac3010632005a002cb89001a004c003819f006e05ec0f281db0312061c26f81a50356178c1ae84271cba3cbc07088f111de06cc44087b9117200145808183036e03ac005840f0a2500464358072800b182c18c8bd700920c047a58005051e031c362841507ba05e2006c013001a001c0cf80110cda00ac0be869900fa00e41ba8abd11e223bc4078825002a061416e8349065a0914325907d012e315200ac02b000e0044009800d002a0624336805280fb00340238010802b067c0be86990322061c0d584df080a011c01c833306ea2af466b88f1165e220461785b90a2600542f7402b801a0044009866d033e011c59185ff039206cc165802380721cdc80f834702b20914785401183b600440cf8007001a008c0be8699005606141008213024e0dcc01e8038805705ec011817d033e001c34c80110026061c0d3800d0e8223c44518db70c9e014a011c7130023076c00981870322062426f817b034e067c00381ab0b0a00440be869918e63ce4456865d0cb62c8460f808109e90046009800d000e067c0c381a702f601e401c8011030a0284015865b0cba004c0c3818900f200e40c2834905ba137c0d5858510f2008c060810f028d00ae0098187031201e401c818505ba137c7358023802606440038187031201e401c818506920b7426f8879018216cc2da8039030a0d2426f833303562b8403f80cf113e21c44288041183e00ac0b4401180f200e47678023068e1cb44b8836506c60274094815900d6433c122869100222af410388ef03de209409383308047004c0c8819f030e069c0bd818900f2161439b84450c9e050c01180390366037c16584df0666026c1958e6b0b6a16cc0b080510ad635ec0628819103a20fc4c68c7b00fa1562011c21d09be0ccc01c809b1cd616d403f889f105e379c5e8802280ff16cc2da8039163a2b1c66d8389006a01443f683cd1e99008e10e814305da071401181d9094e13043f1818319b20e54062407d898211f4370405380b2014a03cc079088201f40358207040a0d8409b82cf002101e635e86bb00fe01e2041c141024501fe103801080fb01e4220806480f31af435d8011027607bc09486411f1501ce0a084c702221b82035cac3029501960f8812902563e240358087026e098a02cc129203d011e33680e50e6e055c0948f88807b08040298213025204dc0a4400d834a001c006803d033e1a5401c8abd11de007c09080299172015462f400d807a00a40cf86950026007c0c88039030e) (q (ReplayFast.packedGroup 5 0x3ccc16d80110366080c0be801d012220ea008c677198a021400b87368007001c00281af00222e941188002803b19dc72081c5182a3a1a00bc34718aa047c6d6400d802a002433b8b888013001c00f800302fa05ec0d2800500120034009818709c6137c3828007000a06bc0d580150d9e076c00880f504f223c447788f71146206c45c879301ee008c07d801d030a2f1c6ee8173041202243e1880701e2064c00b401d85da007401c8249049a04143c640238e0a06ac0c1819917ba05cc00b82090112201a006c007003e000c0f2800d030a001c3c78010801b00140038009034a079400f817d0006001c00888f111de1ee445c809b01ee0d741228343026e003200fc013030e02440028009034a079400f871302f6004c0c38005035e008c0c4800702f6004c0c38b9111e223bc45188810f7222e46c083fb000e00140d78013030e1e2405285e30356005404d82e506ba0d2c0c8840f0c0618f431a82450d223c3c036817f0bed008e0c2800703b60b6c41d88d5106223bc438880b04e6358c108401f800a08b200ec3191f39006602080c309e9005600a80050352365400281af003e007447b879311de2094478880f003206140bd8013030e005431681a901e600b401c82dd069230ac10f827305e60cb405d8c88803b00740038741003f0014003801503520dd40798038803b00140038019003a076c00a862d000a06a400380f303d100760cf8699045a05f200cc015000a06a47674015804605f400f819f000a001c01b81a9034a005400e88f318f623bc4788c2f0026061c00c85050b6e06bc0d581db001616dc600804518ae01bc679804e803b2af400e4019834a028c7c2809a802b0694011817d000a001c01b801f0026061c0cf81af02f605c402280190a0a005447888ef114630bc45c898118ae317c1ab884b107a192200cc17b034a05f42db801f033e06bc0c4800f05d632040f58cf51cde23bc47a81b10592226c00c40238e26005447a889b11e631ec4788881000a001c0d28037003e004c0c3819f035e062400784df1bbe06ac11d808d0db200fc038401d9f0a00e200cc187035e062400784df038e377c41d80a50049005600380370023076c3a0400d800a0d7408d4005800a4024002876b1bfe06940098187000e00140f2801502fa000c0068011013600e43b584df1f7e073c0e181830aba135405b40118022062200ac17b03ca001c0d281db0026061c00285e3001a08c404d803909be20ec46a87071032202c414867d030a0d245e38f3306a22484615832d003a384c1258eeb0fa900463b5820102dd00367c08005833e001c0088005001a076c00c817d0d32) (ReplayFast.packedGroup 4 0x67400080030012005433380050026003c0058185000e00e41a480610c22331459183810bb203a40e283e1021a32a406e880b04262c746e4400b8cce3b3c0c6805912c100260bd8013030e001c00a80030cce18b40ed8009030a0b6c006800f00720d243a181e711e223bc47b8245101e20943c9815b18aa35f41398ce100163222007c0150006199c05580031e6a0052006c009030a0b6c0ed817b0026061c0038005035e06ac00180150d9e157400785650ace1c4c0be85af001a00e40bb8349002e209c41988f1065a0e9455e82a104da059c00d400d8cce022c1094009800e0054001800d007205ec004817d0b5e026c0ed8013030e00140d781ab0c5a00443a18f1711e223bc47a88f709c2138c40d882511361e4c1d88d7b02e6377c104804d0faa1ffc0188e130346094200bc81b0f72023c1d84011802a000c333855d019a407a006c6671711002600a80030cce1abc02c8ec08007005400486770b82001400188f1101e003401c809b0022061402f834905e607140134011834a001c0098187000623c4006809b1bca00e4004801511ee1e4c440881b10ea076c00281ab0cee0bb45ce81b303c23c547948c670e260f1c0c4800f029a0ffc26f80ed003100360048015034a001c00188f1185e008440d880f11de004c0c3800d030a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2181496 : (runProg 6 (evenMask 217) (s2181496,get4 s2181496 0) p2181496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2181496 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4053,Z905,Z905⟩,Z1751,Z2678⟩,⟨⟨(R u71 Z310 71),Z3719,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),(R Z4144 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1935 70),Z2796⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3902,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z726 71),Z3978,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1545 27),Z2430,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3579,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4084,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1796,Z2694⟩,⟨⟨(R u1 Z373 1),Z3776,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),(R Z4160 u62 62),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u71 Z1988 71),Z2815⟩,⟨⟨Z577,(R Z3922 u45 45),Z577,Z577⟩,(R (R Z1422 u91 91) u96 96),Z2251,(R u123 Z3088 123)⟩,⟨⟨Z778,Z3999,Z778,Z778⟩,(R u32 Z1601 32),Z2481,Z3373⟩⟩,⟨⟨⟨Z161,Z3629,Z161,Z161⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,Z1842,Z2729⟩,⟨⟨Z440,Z3810,Z440,Z440⟩,(R u32 Z1168 32),Z2023,Z2847⟩,⟨⟨(R Z628 u69 69),Z3938,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),Z2269,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4015,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1673 65),Z2541,Z3422⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3665,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z4128,Z1045,Z1045⟩,Z1892,(R Z2778 u62 62)⟩,⟨⟨Z473,Z3854,Z473,Z473⟩,(R u57 Z1226 57),(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),(R Z3962 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1517,Z2388,Z3293⟩,⟨⟨Z875,Z4034,Z875,Z875⟩,Z1722,(R Z2593 u122 122),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z913 27),Z4057,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1760,Z2682⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3743,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4148,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1947 70),Z2802⟩,⟨⟨Z555,Z3906,Z555,Z555⟩,(R Z1321 u122 122),Z2183,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z732 71),Z3982,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1552 27),Z2439,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3596,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,(R Z4088 u62 62),Z980,Z980⟩,Z1803,Z2698⟩,⟨⟨Z391,Z3783,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4164,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z1997 71),Z2821⟩,⟨⟨Z583,Z3926,Z583,Z583⟩,Z1428,Z2255,Z3098⟩,⟨⟨Z792,Z4003,Z792,Z792⟩,(R (R u32 Z1611 32) u64 64),(R Z2485 u110 110),Z3380⟩⟩,⟨⟨⟨Z187,Z3641,Z187,Z187⟩,⟨Z1013,Z4116,Z1013,Z1013⟩,Z1849,(R Z2750 u125 125)⟩,⟨⟨Z451,Z3826,Z451,Z451⟩,(R u32 Z1178 32),Z2034,Z2856⟩,⟨⟨(R u6 Z641 6),Z3944,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1482 32),Z2317,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z849,Z4021,Z849,Z849⟩,Z1696,(R (R Z2563 u52 52) u58 58),Z3433⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3686,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1055 u69 69),(R Z4132 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1902 u69 69),Z2782⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,(R u57 Z1234 57),Z2117,Z2896⟩,⟨⟨Z686,Z3966,Z686,Z686⟩,(R Z1531 u96 96),Z2399,Z3302⟩,⟨⟨Z882,(R Z4039 u45 45),Z882,Z882⟩,Z1730,(R (R Z2615 u52 52) u59 59),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R Z4061 u62 62),Z928,Z928⟩,Z1773,Z2686⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3757,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1965 7),Z2806⟩,⟨⟨Z567,Z3912,Z567,Z567⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z746,Z3991,Z746,Z746⟩,(R (R Z1581 u91 91) u96 96),(R (R Z2458 u44 44) u64 64),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,(R Z4104 u45 45),Z988,Z988⟩,(R (R Z1823 u44 44) u52 52),Z2704⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3789,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),(R u71 Z2003 71),Z2834⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3930,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R Z1452 u61 61),Z2261,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4007,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1644 1),(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3652,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),(R Z4120 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1853,Z2754⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,Z1196,Z2049,Z2862⟩,⟨⟨(R u6 Z648 6),Z3948,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1487,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3245⟩,⟨⟨Z856,Z4025,Z856,Z856⟩,Z1704,Z2579,Z3441⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3707,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),(R Z4136 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1915 6),Z2786⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,Z1277,(R (R Z2138 u44 44) u58 58),Z2904⟩,⟨⟨(R u7 Z701 7),Z3970,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1536 32),Z2410,(R Z3313 u96 96)⟩,⟨⟨Z892,Z4043,Z892,Z892⟩,Z1741,(R u123 Z2625 123),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z949 u91 91),Z4080,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1780,Z2690⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3761,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4156 u62 62),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1976 7),Z2811⟩,⟨⟨Z572,Z3918,Z572,Z572⟩,Z1415,Z2201,(R u123 Z3084 123)⟩,⟨⟨(R u32 Z758 32),Z3995,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1586 u91 91),Z2466,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3619,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4108,Z998,Z998⟩,Z1837,Z2723⟩,⟨⟨Z428,Z3803,Z428,Z428⟩,(R u71 Z1155 71),Z2016,Z2839⟩,⟨⟨Z619,(R Z3934 u60 60),Z619,Z619⟩,Z1462,Z2265,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u1 Z811 1),(R Z4011 u62 62),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1655 1),(R u57 Z2502 57),Z3410⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3658,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z4124,Z1037,Z1037⟩,Z1883,Z2760⟩,⟨⟨Z468,Z3837,Z468,Z468⟩,(R Z1215 u96 96),Z2060,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z656,Z3958,Z656,Z656⟩,Z1512,(R (R Z2353 u45 45) u62 62),Z3257⟩,⟨⟨Z866,(R Z4029 u60 60),Z866,Z866⟩,Z1715,(R (R Z2588 u113 113) u122 122),Z3452⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3713,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z4140,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1923 6),Z2791⟩,⟨⟨(R Z526 u91 91),Z3896,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1294 u58 58),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2908⟩,⟨⟨(R u71 Z717 71),(R Z3974 u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2420,Z3317⟩,⟨⟨Z898,Z4047,Z898,Z898⟩,Z1745,Z2674,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z907 27),(R Z4054 u45 45),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1752,Z2679⟩,⟨⟨(R u71 Z311 71),Z3721,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),(R Z4145 u62 62),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1938 70),Z2797⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3903,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2169 u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z727 71),Z3979,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1547 27),Z2433,Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3589,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4085,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1797,Z2695⟩,⟨⟨(R u1 Z379 1),Z3778,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4161,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1991 71),Z2817⟩,⟨⟨Z578,Z3923,Z578,Z578⟩,(R (R Z1423 u91 91) u96 96),Z2252,Z3095⟩,⟨⟨(R Z786 u96 96),Z4000,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 (R Z1608 u28 28) 32),(R Z2482 u110 110),Z3375⟩⟩,⟨⟨⟨Z162,Z3632,Z162,Z162⟩,⟨Z1003,Z4113,Z1003,Z1003⟩,Z1846,Z2736⟩,⟨⟨Z442,Z3816,Z442,Z442⟩,Z1170,Z2025,Z2853⟩,⟨⟨Z633,Z3940,Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),Z2270,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4016,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u65 Z1679 65),Z2548,Z3424⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3668,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,(R Z4129 u60 60),Z1048,Z1048⟩,Z1895,(R Z2779 u62 62)⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2074 57),Z2890⟩,⟨⟨(R u70 Z673 70),Z3963,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1525,Z2389,Z3295⟩,⟨⟨Z876,Z4036,Z876,Z876⟩,Z1724,Z2594,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z916 27),Z4058,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1763,Z2683⟩,⟨⟨Z315,Z3746,Z315,Z315⟩,⟨(R u70 Z1099 70),Z4149,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1950 70),Z2803⟩,⟨⟨Z556,Z3907,Z556,Z556⟩,(R u27 Z1334 27),Z2185,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z735,Z3983,Z735,Z735⟩,(R u27 Z1553 27),Z2444,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3602,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z981,Z4089,Z981,Z981⟩,Z1806,Z2699⟩,⟨⟨(R u65 Z396 65),Z3784,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),(R (R Z4165 u60 60) u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z1999 71),Z2823⟩,⟨⟨Z586,Z3927,Z586,Z586⟩,Z1449,Z2257,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z795 1),Z4004,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2486,Z3382⟩⟩,⟨⟨⟨Z188,Z3644,Z188,Z188⟩,⟨Z1019,Z4117,Z1019,Z1019⟩,Z1850,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z453,Z3827,Z453,Z453⟩,(R u32 Z1181 32),Z2042,Z2857⟩,⟨⟨(R u6 Z642 6),Z3945,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1483 32),(R (R (R Z2323 u105 105) u110 110) u125 125),(R u123 Z3242 123)⟩,⟨⟨Z850,Z4022,Z850,Z850⟩,Z1698,(R (R Z2565 u52 52) u58 58),Z3434⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3689,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,(R Z4133 u45 45),Z1057,Z1057⟩,Z1905,Z2783⟩,⟨⟨(R u27 Z484 27),Z3880,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1235 57),Z2124,Z2897⟩,⟨⟨(R u7 Z688 7),Z3967,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1533 u96 96),Z2401,Z3304⟩,⟨⟨Z884,Z4040,Z884,Z884⟩,Z1731,(R (R Z2616 u52 52) u59 59),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z4062,Z931,Z931⟩,Z1774,Z2687⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3758,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4153,Z1105,Z1105⟩,(R u7 Z1967 7),Z2807⟩,⟨⟨Z568,Z3915,Z568,Z568⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u32 Z749 32),Z3992,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1582 u91 91) u96 96),(R Z2459 u64 64),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z4105,Z990,Z990⟩,(R (R Z1824 u44 44) u52 52),Z2710⟩,⟨⟨Z421,Z3791,Z421,Z421⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z2835⟩,⟨⟨Z610,Z3931,Z610,Z610⟩,(R Z1453 u61 61),Z2262,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z806 1),Z4008,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1647 1),(R u57 Z2496 57),Z3390⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3653,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,(R Z4121 u62 62),Z1032,Z1032⟩,(R (R Z1874 u5 5) u45 45),Z2756⟩,⟨⟨Z460,Z3831,Z460,Z460⟩,Z1202,Z2051,Z2863⟩,⟨⟨(R u6 Z650 6),Z3952,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1492 32),(R (R Z2328 u105 105) u125 125),Z3247⟩,⟨⟨Z858,Z4026,Z858,Z858⟩,Z1705,Z2580,Z3443⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3708,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),(R (R Z4137 u45 45) u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1918 6),Z2787⟩,⟨⟨Z501,Z3884,Z501,Z501⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),Z2905⟩,⟨⟨(R u7 Z704 7),Z3971,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1537 32),Z2411,(R Z3314 u96 96)⟩,⟨⟨Z894,Z4044,Z894,Z894⟩,Z1742,(R u123 Z2629 123),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z950 u91 91),(R Z4081 u45 45),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1784,Z2691⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3762,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4157,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1977 7),Z2812⟩,⟨⟨Z574,Z3919,Z574,Z574⟩,Z1416,(R u123 Z2202 123),(R u123 Z3085 123)⟩,⟨⟨Z761,Z3996,Z761,Z761⟩,(R u32 Z1589 32),Z2467,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4109,Z999,Z999⟩,Z1839,(R Z2724 u61 61)⟩,⟨⟨Z431,Z3805,Z431,Z431⟩,(R u71 Z1156 71),Z2017,Z2844⟩,⟨⟨Z622,(R Z3935 u62 62),Z622,Z622⟩,Z1468,Z2266,Z3211⟩,⟨⟨Z814,(R Z4012 u62 62),Z814,Z814⟩,(R u1 Z1656 1),(R u57 Z2503 57),Z3412⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3660,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4125,Z1039,Z1039⟩,Z1886,Z2765⟩,⟨⟨Z469,Z3839,Z469,Z469⟩,(R u57 (R u27 Z1220 27) 57),Z2061,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3959,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,(R (R Z2354 u45 45) u62 62),(R Z3261 u125 125)⟩,⟨⟨Z868,(R Z4030 u62 62),Z868,Z868⟩,Z1716,(R (R Z2589 u113 113) u122 122),Z3469⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3715,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z4141,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1924 6),Z2792⟩,⟨⟨Z527,Z3897,Z527,Z527⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2165 u105 105) u110 110),Z2909⟩,⟨⟨(R u71 Z720 71),(R Z3975 u62 62),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2421,Z3318⟩,⟨⟨(R u27 Z900 27),Z4049,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1746,Z2675,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z909 27),Z4055,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1754,Z2680⟩,⟨⟨(R u71 Z312 71),Z3722,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z4146,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1941 70),Z2800⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3904,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1319 u89 89) u122 122),Z2170,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z729 71),Z3980,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,Z2435,Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3591,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4086,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1798,Z2696⟩,⟨⟨(R u1 Z382 1),Z3780,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),(R Z4162 u60 60),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z1993 71),Z2819⟩,⟨⟨Z579,Z3924,Z579,Z579⟩,(R (R Z1424 u91 91) u96 96),Z2253,Z3096⟩,⟨⟨(R Z789 u96 96),Z4001,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2483 u110 110),Z3376⟩⟩,⟨⟨⟨Z163,Z3633,Z163,Z163⟩,⟨Z1004,(R Z4114 u45 45),Z1004,Z1004⟩,Z1847,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z443,Z3817,Z443,Z443⟩,(R u32 Z1172 32),Z2028,Z2854⟩,⟨⟨(R u6 Z635 6),Z3941,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1480 u89 89) u125 125),Z2273,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z845,Z4018,Z845,Z845⟩,(R (R Z1687 u105 105) u113 113),Z2560,Z3425⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3670,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),(R Z4130 u62 62),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1900 u69 69),Z2780⟩,⟨⟨(R u27 Z477 27),Z3866,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2078 57),Z2891⟩,⟨⟨(R u70 Z676 70),Z3964,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,Z2390,Z3296⟩,⟨⟨Z878,Z4037,Z878,Z878⟩,Z1725,Z2610,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z4059,Z921,Z921⟩,Z1768,Z2684⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3749,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4150 u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1952 u110 110),Z2804⟩,⟨⟨Z564,Z3908,Z564,Z564⟩,(R u27 Z1339 27),Z2188,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z739,Z3984,Z739,Z739⟩,Z1575,Z2450,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4102,Z986,Z986⟩,Z1812,Z2700⟩,⟨⟨(R u65 Z399 65),Z3786,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R Z4166 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z2000 71),Z2824⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3928,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1450 u61 61),Z2258,Z3199⟩,⟨⟨(R u1 Z798 1),Z4005,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2487 u110 110),Z3384⟩⟩,⟨⟨⟨Z189,Z3645,Z189,Z189⟩,⟨Z1022,Z4118,Z1022,Z1022⟩,Z1851,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z454,Z3828,Z454,Z454⟩,Z1186,Z2045,Z2858⟩,⟨⟨(R u6 Z644 6),Z3946,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1484 32),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u123 Z3243 123)⟩,⟨⟨Z852,(R Z4023 u45 45),Z852,Z852⟩,Z1699,(R Z2566 u58 58),Z3437⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3690,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),(R Z4134 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1912 6),Z2784⟩,⟨⟨(R u27 Z490 27),Z3881,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1269,Z2126,Z2902⟩,⟨⟨(R u7 Z691 7),Z3968,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1534,(R Z2404 u45 45),Z3307⟩,⟨⟨Z886,Z4041,Z886,Z886⟩,Z1733,(R (R Z2618 u52 52) u59 59),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4078,Z937,Z937⟩,Z1775,Z2688⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3759,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4154,Z1110,Z1110⟩,(R u7 Z1971 7),Z2808⟩,⟨⟨Z569,Z3916,Z569,Z569⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u32 Z751 32),Z3993,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1583 u91 91) u96 96),(R (R Z2460 u44 44) u64 64),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3617,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,Z4106,Z994,Z994⟩,(R (R Z1825 u44 44) u52 52),(R Z2721 u61 61)⟩,⟨⟨Z424,Z3792,Z424,Z424⟩,(R u71 Z1152 71),Z2005,Z2836⟩,⟨⟨Z613,Z3932,Z613,Z613⟩,(R Z1454 u61 61),Z2263,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u1 Z808 1),(R Z4009 u60 60),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1650 1),(R u57 Z2497 57),Z3403⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3654,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1034,Z4122,Z1034,Z1034⟩,(R (R Z1876 u5 5) u45 45),Z2757⟩,⟨⟨Z463,Z3833,Z463,Z463⟩,(R Z1210 u96 96),Z2054,Z2869⟩,⟨⟨(R u6 Z651 6),Z3956,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1493 32),Z2340,(R u123 Z3255 123)⟩,⟨⟨Z860,Z4027,Z860,Z860⟩,Z1707,Z2583,Z3445⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3710,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),(R (R Z4138 u45 45) u62 62),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1920 6),Z2788⟩,⟨⟨(R Z524 u91 91),Z3885,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z2906⟩,⟨⟨(R u7 Z706 7),Z3972,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1538 32),Z2412,(R Z3315 u96 96)⟩,⟨⟨Z896,(R Z4045 u60 60),Z896,Z896⟩,Z1743,(R u123 Z2637 123),Z3510⟩⟩⟩,⟨⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨Z951,Z4082,Z951,Z951⟩,Z1794,Z2692⟩,⟨⟨Z368,Z3763,Z368,Z368⟩,⟨(R u7 Z1120 7),Z4158,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1978 7),Z2813⟩,⟨⟨Z575,Z3920,Z575,Z575⟩,Z1417,(R Z2218 u105 105),(R u123 Z3086 123)⟩,⟨⟨Z769,(R Z3997 u45 45),Z769,Z769⟩,(R u32 Z1590 32),Z2469,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3623,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,(R Z4110 u60 60),Z1000,Z1000⟩,Z1840,(R Z2725 u61 61)⟩,⟨⟨Z433,Z3806,Z433,Z433⟩,Z1158,Z2019,Z2845⟩,⟨⟨Z625,(R Z3936 u62 62),Z625,Z625⟩,(R (R Z1476 u89 89) u125 125),Z2267,Z3231⟩,⟨⟨(R u65 Z821 65),Z4013,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1661,(R u57 Z2505 57),Z3415⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,Z1889,Z2766⟩,⟨⟨Z471,Z3840,Z471,Z471⟩,(R u57 Z1223 57),Z2062,(R Z2883 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3960,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,Z2382,Z3291⟩,⟨⟨Z872,Z4031,Z872,Z872⟩,Z1720,(R (R Z2591 u113 113) u122 122),Z3470⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3716,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z4142,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1925 6),Z2793⟩,⟨⟨Z528,Z3900,Z528,Z528⟩,Z1307,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2910⟩,⟨⟨(R u71 Z721 71),(R Z3976 u62 62),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1543 32),Z2422,Z3319⟩,⟨⟨Z902,Z4051,Z902,Z902⟩,Z1748,Z2676,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z4056,Z911,Z911⟩,Z1757,Z2681⟩,⟨⟨(R u71 Z313 71),Z3724,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4147,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1944 70),Z2801⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3905,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1320 u89 89) u122 122),Z2181,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z730 71),Z3981,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,Z2437,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3593,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z4087 u60 60),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1799,Z2697⟩,⟨⟨(R u1 Z386 1),Z3782,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),(R Z4163 u62 62),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z1994 71),Z2820⟩,⟨⟨Z580,Z3925,Z580,Z580⟩,(R (R Z1426 u91 91) u96 96),Z2254,Z3097⟩,⟨⟨(R Z790 u96 96),Z4002,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2484 u110 110),Z3378⟩⟩,⟨⟨⟨Z164,Z3635,Z164,Z164⟩,⟨Z1011,Z4115,Z1011,Z1011⟩,Z1848,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z450,Z3823,Z450,Z450⟩,(R u32 Z1174 32),Z2033,Z2855⟩,⟨⟨(R u6 Z638 6),Z3942,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,Z2274,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z847,Z4020,Z847,Z847⟩,Z1693,(R (R Z2562 u52 52) u58 58),Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3672,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1901 u69 69),Z2781⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2080 57),Z2892⟩,⟨⟨(R Z682 u110 110),Z3965,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1528 u96 96),Z2392,Z3301⟩,⟨⟨Z880,Z4038,Z880,Z880⟩,Z1727,Z2613,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,(R Z4060 u60 60),Z925,Z925⟩,Z1769,Z2685⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),(R Z4151 u62 62),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1958,Z2805⟩,⟨⟨Z566,Z3911,Z566,Z566⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2191 u44 44) u59 59),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u32 Z745 32),Z3987,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1576,(R (R Z2456 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3614,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z4103,Z987,Z987⟩,(R (R Z1820 u44 44) u52 52),Z2701⟩,⟨⟨(R u65 Z405 65),Z3787,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),(R Z4167 u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z2002 71),Z2833⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3929,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R Z1451 u61 61),Z2260,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4006,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1640,(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨Z190,Z3651,Z190,Z190⟩,⟨(R Z1025 u5 5),Z4119,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1852,Z2753⟩,⟨⟨Z457,Z3829,Z457,Z457⟩,Z1190,Z2048,Z2859⟩,⟨⟨(R u6 Z647 6),Z3947,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1486,(R (R Z2326 u110 110) u125 125),(R u123 Z3244 123)⟩,⟨⟨Z854,Z4024,Z854,Z854⟩,Z1701,(R (R Z2567 u52 52) u58 58),Z3439⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3696,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),(R Z4135 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1914 6),Z2785⟩,⟨⟨(R u27 Z493 27),Z3882,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1275,Z2135,Z2903⟩,⟨⟨(R u7 Z697 7),Z3969,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 (R u27 Z1535 27) 32),Z2409,(R Z3312 u96 96)⟩,⟨⟨Z889,Z4042,Z889,Z889⟩,Z1736,(R (R Z2619 u52 52) u59 59),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z948 u91 91),Z4079,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1778,Z2689⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3760,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1113 7),(R Z4155 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1973 7),Z2810⟩,⟨⟨Z570,Z3917,Z570,Z570⟩,(R (R u27 Z1348 27) u59 59),(R Z2196 u59 59),(R u123 Z3083 123)⟩,⟨⟨(R u32 Z755 32),Z3994,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R Z1585 u91 91) u96 96),(R (R Z2461 u44 44) u64 64),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3618,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,Z4107,Z996,Z996⟩,Z1836,(R Z2722 u61 61)⟩,⟨⟨Z425,Z3801,Z425,Z425⟩,(R u71 Z1153 71),Z2011,Z2838⟩,⟨⟨Z616,(R Z3933 u60 60),Z616,Z616⟩,Z1457,Z2264,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z809 1),(R Z4010 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1653 1),(R u57 Z2499 57),Z3405⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3656,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1035,(R Z4123 u45 45),Z1035,Z1035⟩,Z1880,Z2759⟩,⟨⟨Z466,Z3835,Z466,Z466⟩,(R Z1213 u96 96),Z2059,Z2875⟩,⟨⟨(R u6 Z653 6),Z3957,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1506 u62 62),Z2342,(R u123 Z3256 123)⟩,⟨⟨Z863,Z4028,Z863,Z863⟩,Z1710,Z2586,Z3446⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3712,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),(R Z4139 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1921 6),Z2790⟩,⟨⟨(R Z525 u91 91),Z3886,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),Z2907⟩,⟨⟨(R u71 Z714 71),(R Z3973 u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 (R u27 Z1539 27) 32),Z2419,(R Z3316 u96 96)⟩,⟨⟨Z897,(R Z4046 u62 62),Z897,Z897⟩,Z1744,(R Z2643 u113 113),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3578,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z4083,Z952,Z952⟩,Z1795,Z2693⟩,⟨⟨(R u1 Z370 1),Z3775,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),(R Z4159 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1979,Z2814⟩,⟨⟨Z576,(R Z3921 u45 45),Z576,Z576⟩,Z1421,Z2250,(R u123 Z3087 123)⟩,⟨⟨Z772,(R Z3998 u45 45),Z772,Z772⟩,(R u32 Z1595 32),Z2471,Z3372⟩⟩,⟨⟨⟨Z141,Z3625,Z141,Z141⟩,⟨Z1001,(R Z4111 u62 62),Z1001,Z1001⟩,Z1841,(R Z2726 u61 61)⟩,⟨⟨Z437,Z3808,Z437,Z437⟩,Z1163,Z2022,Z2846⟩,⟨⟨(R Z627 u69 69),Z3937,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2268,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4014,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1670 65),(R u57 Z2506 57),Z3417⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3663,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,Z1890,(R Z2777 u62 62)⟩,⟨⟨Z472,Z3841,Z472,Z472⟩,(R u57 Z1225 57),(R u57 Z2067 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z3961 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,Z2387,Z3292⟩,⟨⟨Z873,Z4032,Z873,Z873⟩,Z1721,(R (R Z2592 u113 113) u122 122),Z3479⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3718,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4143,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1926,Z2794⟩,⟨⟨Z538,Z3901,Z538,Z538⟩,Z1312,(R (R Z2167 u105 105) u122 122),Z2911⟩,⟨⟨(R u71 Z723 71),Z3977,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1544 32),Z2424,Z3320⟩,⟨⟨(R u27 Z903 27),Z4052,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1749,Z2677,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2181496 ok2181496)
