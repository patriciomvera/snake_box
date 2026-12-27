import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 210015244632158) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 10200743943) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 1558295504352788506)) (node (node (lf 647175) (lf 3162395) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 98967321215016) (lf 128105521160359) (lf 128105521160359)) (lf 117111478853827) (lf 6778806307)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 66527500754985)) (node (node (lf 10805813403) (lf 3473779) (lf 10805813403) (lf 10805813403)) (lf 170427658059798) (lf 941365585509941392) (lf 17114718443))) (node (node (node (lf 1597603) (lf 17249067257) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 15435874311) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 999919527894007962)) (node (node (lf 270353) (lf 3408169) (lf 270353) (lf 270353)) (node (lf 25841543503907) (lf 126455917625396) (lf 25841543503907) (lf 25841543503907)) (lf 56629748359235) (lf 8634112179769926238370)) (node (node (lf 86871553228934) (lf 3391829) (lf 86871553228934) (lf 86871553228934)) (lf 11879702701) (lf 129207314768067) (lf 16712016101)) (node (node (lf 2080595991) (lf 3441021) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 981901281160872082) (lf 17248936169))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 6912548903) (lf 12482723857) (lf 6912548903) (lf 6912548903)) (lf 175926021685280) (lf 8523604059)) (node (node (lf 82814444134824463330082835) (lf 3506485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 125357748158536) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 7969822186296669536392) (lf 3375457) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170899) (lf 990906280989769924) (lf 7181262891)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 121510330671253) (lf 811059))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 57727112241189) (lf 16912449553) (lf 57727112241189) (lf 57727112241189)) (lf 15235342531) (lf 139652943790286)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 136354072559706) (lf 11611234469) (lf 11611234469)) (lf 114912455614601) (lf 128108608643239)) (node (node (lf 120409073885339) (lf 3506535) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 16040730831) (lf 8389435469)) (node (node (lf 6644080675) (lf 15301640197) (lf 6644080675) (lf 6644080675)) (lf 8389107765) (lf 1540282755110715414) (lf 136904835801273)))) (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 12080021511) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 122610379350171)) (node (node (lf 1302673) (lf 3490077) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 119858042454056) (lf 128104984289445) (lf 128104984289445)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 7822230220957885309060) (lf 3162443) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11745452199) (lf 58829979607107) (lf 57731139051561)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 5704933443) (lf 16040911055))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 16643981319) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 139103053766861)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 139650057355316) (lf 58827831894059) (lf 58827831894059)) (lf 5302181955) (lf 55531981545509)) (node (node (lf 1261025489527685140) (lf 3539285) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1466419) (lf 5436448843) (lf 136904835899561)) (node (node (lf 6375596055) (lf 3359103) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 186922681647124) (lf 17248936113))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 14227767313) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4765294659) (lf 778271)) (node (node (lf 14161191059) (lf 3424567) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 138551887888456) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120453641) (lf 1892455)) (node (node (lf 32437673631771) (lf 3514795) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 6376005711) (lf 131407411765419)) (node (node (lf 2214846489) (lf 11274616837) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 972894631594852500) (lf 1859763))) (node (node (node (lf 1417361) (lf 3522835) (lf 1417361) (lf 1417361)) (node (lf 57727649128485) (lf 92369177608216) (lf 57727649128485) (lf 57727649128485)) (lf 1613893) (lf 139652943691934)) (node (node (lf 83417800140907063963435012) (lf 3391811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 114912455598217) (lf 131407143297191)) (node (node (lf 120409073868947) (lf 3195245) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 14966972615) (lf 1639378440795291692)) (node (node (lf 6644129827) (lf 15704342533) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 136903761928345) (lf 136904768684216)))) (node (node (node (node (lf 1204357) (lf 140203773386943) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 13422362631) (lf 55528894341157) (lf 55528894341157)) (lf 516127) (lf 122610245066955)) (node (node (lf 1433735) (lf 3522851) (lf 1433735) (lf 1433735)) (node (lf 128105521160329) (lf 136350717116456) (lf 128105521160329) (lf 128105521160329)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 2080579607) (lf 3342667) (lf 2080579607) (lf 2080579607)) (lf 16040452263) (lf 120410416455883) (lf 128108608659657)) (node (node (lf 14832345237) (lf 3473785) (lf 14832345237) (lf 14832345237)) (lf 136351858458792) (lf 679955) (lf 140203773485287))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139650795946142) (lf 1135028616763703500)) (node (node (lf 1543675923) (lf 3211569) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 125356808634426) (lf 129204361732267) (lf 129204361732267)) (lf 113812943986883) (lf 6778560549)) (node (node (lf 119307280507017) (lf 3473751) (lf 119307280507017) (lf 119307280507017)) (lf 3557187603) (lf 663629) (lf 15638012073)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 119311307530437) (lf 15638077617))) (node (node (node (lf 79791760605864921497911300) (lf 3195149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 15301640209) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 8523604059)) (node (node (lf 12013756563) (lf 3359035) (lf 12013756563) (lf 12013756563)) (node (lf 368683) (lf 126458065109076) (lf 368683) (lf 368683)) (lf 12101532526851584983048) (lf 56631493189671)) (node (node (lf 10404224882845128286226) (lf 3424613) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136125476) (lf 7449731147) (lf 130857655943338)) (node (node (lf 270361) (lf 12482723845) (lf 270361) (lf 270361)) (lf 8389107771) (lf 6376022039) (lf 25233924200))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (node (lf 10920940892388331929608) (lf 116558433779736) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 55531042021443) (lf 23623090208)) (node (node (lf 99516071190675) (lf 3227973) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 128658296356966) (lf 3288719399) (lf 3288719399)) (lf 128107668971721) (lf 1044962122311188646)) (node (node (lf 1286173) (lf 3244399) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 1712209) (lf 61030076833839)) (node (node (lf 12013838499) (lf 16912449541) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 136354006106264) (lf 141304224522429)))) (node (node (node (node (lf 1335431) (lf 1153061708313116862) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 4228341807) (lf 999920078253867210)) (node (node (lf 1695919) (lf 3211559) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 109963242962996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670172895966150788) (lf 15504007363)) (node (node (lf 253975) (lf 3244369) (lf 253975) (lf 253975)) (lf 3288719401) (lf 129207314784459) (lf 15638257833)) (node (node (lf 2214846491) (lf 3219847) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 14295916739) (lf 140203773485231))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 11274616849) (lf 2751782947) (lf 2751782947)) (lf 4228259873) (lf 1135028616360984732)) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 138550948364346) (lf 102816082649251) (lf 102816082649251)) (lf 927851487757353094) (lf 125909316706469)) (node (node (lf 119309428072601) (lf 3391835) (lf 119309428072601) (lf 119309428072601)) (lf 3959840803) (lf 14832738507) (lf 7449960547)) (node (node (lf 14966579355) (lf 1105925) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 117112149942421) (lf 140753461969072))) (node (node (node (lf 7379454313395251101828) (lf 3326221) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583015338118) (lf 15704342545) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624713411) (lf 8523604047)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 139652204838996) (lf 4094009381) (lf 4094009381)) (lf 119310502125765) (lf 13208337187768711561254)) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136010772) (lf 100949364644900102929465414) (lf 7181475917)) (node (node (lf 1335331) (lf 14227767301) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 1540282755110715414) (lf 25233924200))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 128653061865496) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 1859683)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 2214830101) (lf 3482023) (lf 2214830101) (lf 2214830101)) (lf 3422871575) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 15235080355) (lf 139271) (lf 15235080355) (lf 15235080355)) (lf 139100905971869) (lf 1558297154224275530) (lf 16980345020))))) (node (node (node (node (node (lf 155655) (lf 210015244632126) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 10201653272) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022027194524) (lf 12765570287405265141786)) (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (lf 125907571876035) (lf 7181492323)) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 50032947060803) (lf 57731273269289)) (node (node (lf 10537361557) (lf 3506547) (lf 10537361557) (lf 10537361557)) (lf 170428463366166) (lf 1728595) (lf 16040943823))) (node (node (node (lf 873787397950718084) (lf 17249050873) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 15436144742) (lf 125906229436579) (lf 125906229436579)) (lf 8523341871) (lf 121510733455565)) (node (node (lf 401425) (lf 3424553) (lf 401425) (lf 401425)) (node (lf 58826892337187) (lf 128654940913716) (lf 58826892337187) (lf 58826892337187)) (lf 5302198343) (lf 1876069)) (node (node (lf 1253401) (lf 3424597) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 981897982156300482) (lf 15638241481)) (node (node (lf 4228112411) (lf 3473789) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 1744981) (lf 16040927441))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 12483436602) (lf 3154436131) (lf 3154436131)) (lf 175926021586976) (lf 6376087583)) (node (node (lf 10134659219) (lf 3522869) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 126457259802696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 1044961022799544484)) (node (node (lf 7969822190145161576584) (lf 3408225) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824099) (lf 1695823) (lf 13355938164155175485482)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 990910679573217476) (lf 679987))) (node (node (node (lf 630829) (lf 3293455) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 16912621692) (lf 26940786663433) (lf 26940786663433)) (lf 14161633475) (lf 122610177917086)) (node (node (lf 46731190542357) (lf 3506497) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 13893198023) (lf 8389435437)) (node (node (lf 2886000675) (lf 15301910628) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 136903762026697) (lf 140754200363224)))) (node (node (node (node (lf 548883) (lf 141304358887647) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 12080701492) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 121510733439179)) (node (node (lf 1433745) (lf 3359011) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 125355600674856) (lf 128105521160357) (lf 128105521160357)) (lf 117111747322053) (lf 7181459491)) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 12175256455500821782594) (lf 66527500509225)) (node (node (lf 12684894365) (lf 3408249) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 5704933395) (lf 16040911023))) (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 16644104312) (lf 125906229502117) (lf 125906229502117)) (lf 105015844126878) (lf 139103053766813)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (lf 6912794691) (lf 7047258181)) (node (node (lf 1261021641035644936) (lf 3359063) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 434227) (lf 5167996997) (lf 128108474212521)) (node (node (lf 6375858207) (lf 3383707) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 1531270608053633044) (lf 16040730801))) (node (node (node (lf 40134926082057) (lf 3227913) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 14228267092) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 8523604047)) (node (node (lf 10403111059) (lf 3473719) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 57731273252903)) (node (node (lf 50031738724379) (lf 3309923) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 7449747535) (lf 129207851638955)) (node (node (lf 270367) (lf 11275378728) (lf 270367) (lf 270367)) (lf 4094124085) (lf 990909030104334484) (lf 1728691))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 10920688686960707141640) (lf 98966247473176) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 46734143692867) (lf 6376005665)) (node (node (lf 83418980732527781374738436) (lf 3490115) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846773498580123812) (lf 136354743648356) (lf 846773498580123812) (lf 846773498580123812)) (lf 128107668906181) (lf 1071984270166999238)) (node (node (lf 837756402579759250) (lf 3309933) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 16040714439) (lf 1957999)) (node (node (lf 87650737709102135901454371) (lf 15704563818) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714816837451367415836) (lf 136354006204616) (lf 1153058409375531192)))) (node (node (node (node (lf 1335429) (lf 140754603065566) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 13422878792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1040447) (lf 122610245066907)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 138549740404776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 2080579607) (lf 3490127) (lf 2080579607) (lf 2080579607)) (lf 16040583343) (lf 129206509478091) (lf 128108608659625)) (node (node (lf 14832607389) (lf 3506553) (lf 14832607389) (lf 14832607389)) (lf 136351858458776) (lf 6107586627) (lf 131407411994831))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 995415378645057692)) (node (node (lf 1812111379) (lf 3244337) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 13134550210374361710628)) (node (node (lf 119309428007063) (lf 3490135) (lf 119309428007063) (lf 119309428007063)) (lf 483379) (lf 630853) (lf 136904835670185)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 119311307530389) (lf 140753462165712))) (node (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 783718705347707014) (lf 15302008932) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644392003) (lf 6376087583)) (node (node (lf 14161240211) (lf 3391803) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 128657088397396) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077023240) (lf 61029808136231)) (node (node (lf 10404368998033204142098) (lf 3457381) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136125460) (lf 6375989319) (lf 129207784521898)) (node (node (lf 88521290514576) (lf 12483338298) (lf 88521290514576) (lf 88521290514576)) (lf 33539064504365) (lf 5570617367) (lf 25233924200))) (node (node (node (lf 1417373) (lf 3326229) (lf 1417373) (lf 1417373)) (node (lf 10920940892388331913224) (lf 119856968712216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 46734412161093) (lf 193520355377184)) (node (node (lf 117108257235091) (lf 3342661) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (lf 119311039013001) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 5436465229) (lf 69826438324303)) (node (node (lf 15235063971) (lf 16912523388) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 1794139) (lf 17181941980)))) (node (node (node (node (lf 1597575) (lf 140203706269886) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 999920078253867162)) (node (node (lf 927837191354318982) (lf 3227943) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 116560312827956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172896167501956) (lf 15504007331)) (node (node (lf 87421443301523) (lf 3260753) (lf 87421443301523) (lf 87421443301523)) (lf 3288703017) (lf 120410416439491) (lf 136904835915977)) (node (node (lf 2214846487) (lf 3375485) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 14295916691) (lf 140203773452495))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 11275477032) (lf 56627600613411) (lf 56627600613411)) (lf 4094042145) (lf 1826911)) (node (node (lf 3422740499) (lf 3391797) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 139650460008506) (lf 129204361715875) (lf 129204361715875)) (lf 1035937878814244998) (lf 128108474179749)) (node (node (lf 6789122479188201341064) (lf 3440987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840787) (lf 14027432133) (lf 7449960523)) (node (node (lf 12819095703) (lf 1089543) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 121510599237829) (lf 1153052362061512880))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 15235326147) (lf 8523603999)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 368677) (lf 125358956118106) (lf 368677) (lf 368677)) (lf 128106595147973) (lf 13208364209916567142438)) (node (node (lf 120407194837147) (lf 3408231) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447603) (lf 14027448523) (lf 7181475885)) (node (node (lf 2617548835) (lf 14228168788) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 188022797254678) (lf 141303956185305))) (node (node (node (lf 253969) (lf 3473689) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 136349643374616) (lf 101716705222823) (lf 101716705222823)) (lf 97926090784102505085681668) (lf 6913040483)) (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 4093911069) (lf 3359091) (lf 4093911069) (lf 4093911069)) (lf 4228177943) (lf 14027448525) (lf 13503516619794991923246)) (node (node (lf 12013887651) (lf 1187847) (lf 12013887651) (lf 12013887651)) (lf 851282596235411612) (lf 12765570287405265141786) (lf 140754468700348))))) (node (node (node (node (node (lf 286727) (lf 210015244501054) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 11274616839) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 122610379350227)) (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 109962437656616) (lf 101716705222821) (lf 101716705222821)) (lf 117111747289283) (lf 6913024067)) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819243183) (lf 58829979623499) (lf 66527500738633)) (node (node (lf 12684861595) (lf 3539315) (lf 12684861595) (lf 12684861595)) (lf 1396149972701069334) (lf 696403) (lf 16040943791))) (node (node (node (lf 1089541) (lf 141304291885304) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 15704342535) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 139103053766869)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 136351522422836) (lf 58827831877675) (lf 58827831877675)) (lf 56630151028807) (lf 6778806341)) (node (node (lf 18143619768341) (lf 3473749) (lf 18143619768341) (lf 18143619768341)) (lf 11879686313) (lf 1053955576194228418) (lf 15638241449)) (node (node (lf 6375596059) (lf 3506557) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 46734814781461) (lf 16040927409))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 6912532515) (lf 13422362641) (lf 6912532515) (lf 6912532515)) (lf 175925887369248) (lf 778319)) (node (node (lf 10403094675) (lf 3359031) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 128656283091016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 40136939708425) (lf 125909249589412)) (node (node (lf 7969822190145161560200) (lf 3440993) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824083) (lf 5436465227) (lf 131407411962059)) (node (node (lf 2214846493) (lf 10200743941) (lf 2214846493) (lf 2214846493)) (lf 846779546229620890) (lf 8117540287063797563540) (lf 203416228479026))) (node (node (node (lf 9887797121271134814212) (lf 3326223) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128487) (lf 17046683665) (lf 57727649128487) (lf 57727649128487)) (lf 15235375299) (lf 139652943790238)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 119311039013061) (lf 131407143526599)) (node (node (lf 120407194820755) (lf 3391851) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 14966972619) (lf 1639368545190641708)) (node (node (lf 3422871587) (lf 15435874309) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 119311307448473) (lf 140754200363192)))) (node (node (node (node (lf 548899) (lf 141304358887615) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 12482723847) (lf 55528357437477) (lf 55528357437477)) (lf 8523341883) (lf 121510733439131)) (node (node (lf 1695889) (lf 3391779) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 126455112319016) (lf 128104447385737) (lf 128104447385737)) (lf 125907840344261) (lf 106993846205060452603936802)) (node (node (lf 1677910035) (lf 3244363) (lf 1677910035) (lf 1677910035)) (lf 16040452267) (lf 12175328513094859710530) (lf 15638257893)) (node (node (lf 14832378013) (lf 3424633) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 745555) (lf 17114718415))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139650796044462) (lf 139103053717709)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6912860231) (lf 7047258149)) (node (node (lf 1261025489527685128) (lf 3408215) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959857203) (lf 630859) (lf 16712016073)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 186922681532436) (lf 17248886993))) (node (node (node (lf 79790579942186610048679940) (lf 3260681) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 14630469649) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 8523603999)) (node (node (lf 12013723795) (lf 3506487) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 119860995244116) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077023300) (lf 61029808365639)) (node (node (lf 50031738740763) (lf 3375461) (lf 50031738740763) (lf 50031738740763)) (lf 29140480991253) (lf 5302214727) (lf 130857656139978)) (node (node (lf 2214830105) (lf 12080021509) (lf 2214830105) (lf 2214830105)) (lf 4094124077) (lf 990910679573102740) (lf 15168323762))) (node (node (node (lf 1286277) (lf 3195157) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331929636) (lf 102264782405656) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 55530236715075) (lf 23623090256)) (node (node (lf 83418980840616371454885892) (lf 3178821) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 138553766936676) (lf 1433647) (lf 1433647)) (lf 119310502109321) (lf 1071984270166999206)) (node (node (lf 981871590655615122) (lf 3342701) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571348) (lf 16040845519) (lf 69826438324327)) (node (node (lf 11208532131) (lf 16643981317) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 119311240331416) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 140754603065534) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 14227767303) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341871) (lf 122610245001371)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 139649252048936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 204823) (lf 3178833) (lf 204823) (lf 204823)) (lf 8781505959783715651750) (lf 120410282221763) (lf 16712016103)) (node (node (lf 8117414157133615939732) (lf 3539321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136351858360472) (lf 6107586579) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 3293443) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 10200743953) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228358193) (lf 1135028616763703452)) (node (node (lf 3422724115) (lf 3260721) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (lf 127007486189767) (lf 128108474425541)) (node (node (lf 119307280490633) (lf 3539287) (lf 119307280490633) (lf 119307280490633)) (lf 417827) (lf 14027432139) (lf 9150634525732254580904)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 121510330785989) (lf 140753462165680))) (node (node (node (lf 6198790635083801870468) (lf 3260685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035920284480454790) (lf 15435874321) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 97322144410151951708749891) (lf 69825364451407)) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 136353669906516) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077006856) (lf 13208364209916567371846)) (node (node (lf 10404369013426501156891) (lf 3506533) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1387137825643986964) (lf 7449731143) (lf 1071985919098699946)) (node (node (lf 88521290481808) (lf 13422362629) (lf 88521290481808) (lf 88521290481808)) (lf 33539064504349) (lf 6375923735) (lf 3080313))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 125354526933016) (lf 97318121824421) (lf 97318121824421)) (lf 55530505183301) (lf 193520355377184)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769540) (lf 1071983720075411622)) (node (node (lf 1946378261) (lf 3309935) (lf 1946378261) (lf 1946378261)) (lf 4228276263) (lf 5436465225) (lf 69826438324271)) (node (node (lf 11476983971) (lf 17046683653) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 52232909905947) (lf 17181941948)))) (node (node (node (node (lf 1335443) (lf 141304359002361) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 15301640199) (lf 125905424130211) (lf 125905424130211)) (lf 8523341883) (lf 999920078253801626)) (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 119858847760436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1630279) (lf 15772442819)) (node (node (lf 83573018345606) (lf 3342673) (lf 83573018345606) (lf 83573018345606)) (lf 11215841098488869093392) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 4228128799) (lf 3391869) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 14698569923) (lf 140203773452463))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 12080021521) (lf 3154452519) (lf 3154452519)) (lf 1441185969645944864) (lf 778331)) (node (node (lf 5570224147) (lf 3424565) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 116561655005256) (lf 129205167055019) (lf 129205167055019)) (lf 1035941177416278150) (lf 127558718603460)) (node (node (lf 7969714099905612644488) (lf 3490139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550840499) (lf 14832771277) (lf 7449960491)) (node (node (lf 14966579351) (lf 1106053) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 121510599237781) (lf 140753059315888))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 16643981329) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 46731190509587) (lf 3375425) (lf 46731190509587) (lf 46731190509587)) (node (lf 499757) (lf 126458467762266) (lf 499757) (lf 499757)) (lf 110514274869385) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3424615) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740197) (lf 14027448519) (lf 8389484621)) (node (node (lf 2885984291) (lf 14630469637) (lf 2885984291) (lf 2885984291)) (lf 4094074925) (lf 188021991850006) (lf 141303956185273))) (node (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 138548666662936) (lf 97318121824393) (lf 97318121824393)) (lf 97926681079912863791333380) (lf 7181475939)) (node (node (lf 117108525703317) (lf 3375433) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 4093878293) (lf 3391859) (lf 4093878293) (lf 4093878293)) (lf 170428463464486) (lf 14027448521) (lf 13503584176538449985582)) (node (node (lf 15235113123) (lf 1105937) (lf 15235113123) (lf 15235113123)) (lf 1135011022429913260) (lf 1558297154224275482) (lf 2089087))))) (node (node (node (node (node (lf 548871) (lf 1720444884026638398) (lf 548871) (lf 548871)) (node (lf 29140078338083) (lf 11275395112) (lf 29140078338083) (lf 29140078338083)) (lf 516155) (lf 122610379350219)) (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 116559507521576) (lf 97318121808009) (lf 97318121808009)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 7822230220957683957892) (lf 3539273) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 58829979639883) (lf 66527500738601)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 6107603027) (lf 17114718439))) (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 15704580202) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 121510733455517)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 58827026554915) (lf 138550545711156) (lf 58827026554915) (lf 58827026554915)) (lf 6912811079) (lf 6778806309)) (node (node (lf 18143619768329) (lf 3490133) (lf 18143619768329) (lf 18143619768329)) (lf 797232803100295312) (lf 1679437) (lf 136904835899593)) (node (node (lf 4228112407) (lf 3539325) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 186922681647172) (lf 17248936145))) (node (node (node (lf 1630343) (lf 3178761) (lf 1630343) (lf 1630343)) (node (lf 6912598055) (lf 13422960712) (lf 6912598055) (lf 6912598055)) (lf 1597507) (lf 1040479)) (node (node (lf 12013707411) (lf 3408183) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 136352864600136) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 57729796874311) (lf 127558718357668)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (lf 837768498751226002) (lf 5436465223) (lf 131407411962027)) (node (node (lf 2214846489) (lf 10201636888) (lf 2214846489) (lf 2214846489)) (lf 855786745484361882) (lf 990910679573217428) (lf 1859795))) (node (node (node (lf 1286289) (lf 3424531) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 17046839422) (lf 26940786647049) (lf 26940786647049)) (lf 8338874188302428700867) (lf 1144036915530023070)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 126459138850916) (lf 12685025453) (lf 12685025453)) (lf 128107132035269) (lf 131407143526567)) (node (node (lf 120409073901723) (lf 3178861) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 16040714443) (lf 1639378441197944876)) (node (node (lf 6644097059) (lf 15436128358) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 136903762026649) (lf 140754200232120)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358756543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 12483354682) (lf 55528894308389) (lf 55528894308389)) (lf 516143) (lf 121510733373595)) (node (node (lf 1302663) (lf 3457315) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 128654135607336) (lf 128105521225897) (lf 128105521225897)) (lf 125908377215173) (lf 15504023779)) (node (node (lf 1677910035) (lf 3260747) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 12175328519692063703115) (lf 136904835916005)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (lf 101716906541208) (lf 680003) (lf 17114718383))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139650796044446) (lf 139103053717661)) (node (node (lf 1204243) (lf 3178801) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 98531217785703672605851654) (lf 57731139018789)) (node (node (lf 1261025489527668744) (lf 3424599) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3557187619) (lf 5436448837) (lf 16712016041)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 121510599237843) (lf 17248886961))) (node (node (node (lf 79791760533807327459983364) (lf 3178765) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 6376087631)) (node (node (lf 14161207443) (lf 3522871) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 125358553464916) (lf 3020251173) (lf 3020251173)) (lf 12101424440460528091144) (lf 61029808365607)) (node (node (lf 50031738707987) (lf 3391845) (lf 50031738707987) (lf 50031738707987)) (lf 33538661720085) (lf 6375989323) (lf 130857656139946)) (node (node (lf 270365) (lf 12080685108) (lf 270365) (lf 270365)) (lf 4094124061) (lf 6376022087) (lf 2039929))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (node (lf 10920940888539839889416) (lf 109961363914776) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 46734412128323) (lf 193520355377184)) (node (node (lf 83418980840616371656237060) (lf 3195205) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719403) (lf 139653278580836) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 8781695141208057757862)) (node (node (lf 981886983818403986) (lf 3162479) (lf 981886983818403986) (lf 981886983818403986)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 61030076833871)) (node (node (lf 11476967587) (lf 16644087928) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 136354006204568) (lf 25502392380)))) (node (node (node (node (lf 1204359) (lf 140754602934462) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 14228185172) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 8523341855) (lf 120410684874907)) (node (node (lf 1695903) (lf 3162407) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670170696942895236) (lf 15772475619)) (node (node (lf 188435) (lf 3211601) (lf 188435) (lf 188435)) (lf 1450033) (lf 129206375243971) (lf 15638257865)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 14698586323) (lf 140203773485263))) (node (node (node (lf 1105927) (lf 3326211) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 10201735192) (lf 1368103) (lf 1368103)) (lf 4228358177) (lf 1135028616763637916)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 128108474425509)) (node (node (lf 119309428007061) (lf 3359067) (lf 119309428007061) (lf 119309428007061)) (lf 417811) (lf 13758980293) (lf 1925227)) (node (node (lf 12819095707) (lf 57349) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 121510330785941) (lf 130857454665904))) (node (node (node (lf 7379382255801213173892) (lf 3293453) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583082487942) (lf 15436226662) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 1220629) (lf 3522875) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 138552693194836) (lf 401453) (lf 401453)) (lf 114912455614661) (lf 13208364209916567371814)) (node (node (lf 87421711769747) (lf 3539301) (lf 87421711769747) (lf 87421711769747)) (lf 11363464594523139899412) (lf 7449862223) (lf 8389484645)) (node (node (lf 88521156264080) (lf 13422862408) (lf 88521156264080) (lf 88521156264080)) (lf 68723570860085) (lf 188022797254726) (lf 25233924200))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 126454038577176) (lf 101716168335525) (lf 101716168335525)) (lf 55531042054213) (lf 23622975520)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 139653412798566) (lf 4228243499) (lf 4228243499)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 4093878299) (lf 3342703) (lf 4093878299) (lf 4093878299)) (lf 4228276247) (lf 5436448841) (lf 69826438291535)) (node (node (lf 12013854883) (lf 17046741118) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 50033349713947) (lf 140754468700348)))) (node (node (node (node (lf 1597587) (lf 17249067261) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 990912328639266970)) (node (node (lf 139273) (lf 3375401) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 4899528771) (lf 15772442787)) (node (node (lf 86871620378758) (lf 3375445) (lf 86871620378758) (lf 86871620378758)) (lf 97318524526761) (lf 129207314800843) (lf 128108608430249)) (node (node (lf 6375612447) (lf 3416479) (lf 6375612447) (lf 6375612447)) (lf 94902964506261946789871642) (lf 14698569875) (lf 9372022478413690945710))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 12080783412) (lf 56628003282983) (lf 56628003282983)) (lf 175926021685296) (lf 6376087631)) (node (node (lf 3422773267) (lf 3473717) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 119860189937736) (lf 129205167022243) (lf 129205167022243)) (lf 1035941177349128326) (lf 127558718603428)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170915) (lf 14832738501) (lf 7181459531)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 119311307415701) (lf 811091))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 16644186232) (lf 22542605918217) (lf 22542605918217)) (lf 14161600707) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 119311039013063) (lf 128108608643271)) (node (node (lf 120407060603027) (lf 3457383) (lf 120407060603027) (lf 120407060603027)) (lf 101716973740181) (lf 14966989007) (lf 8389484589)) (node (node (lf 3422855203) (lf 14630821978) (lf 3422855203) (lf 3422855203)) (lf 4094074909) (lf 188022797156374) (lf 141303956054201))) (node (node (node (lf 647185) (lf 3522841) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 139648178307096) (lf 101716168335497) (lf 101716168335497)) (lf 112713432342723) (lf 6778806339)) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 66527500755017)) (node (node (lf 10478020867438799962132) (lf 3424627) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 170428463464470) (lf 14027432137) (lf 16040943847)) (node (node (lf 8338730055520019054755) (lf 1187975) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913244) (lf 1558297154224209946) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x262c4c88845107620fc4d489211206338462189d90bca338a672cc53022a27141c389c9005a009c43287d513ca26244c58991108a20ec41f89a91242253c4818c4313b203fc6708cdd19c7275438584d1182a127411b86f299c31dac3c389f519bf104c4014cdd805a00ac66e89e10e0e1acc60a8679046e1bb266ec9b9004a1a3c24786eb0d86172425982230b36008a66dc7070e0227844f2868f091e1b0c2e482230b3616640114cd987161f9a661c38b0fc92ef65de86d499472f844cd4c5393da328c6294c5f87921fd2629c115138a330c4e68c5f005600a41c689c906560d5445d88c110762104450892718a61f8c2f38c8e99af1e045c64c538056009c37b8c529947328c4f64cd5908a26a46454ca399862734015802906560d5445c88451352328c669c647199d33461f087ee999f104c4024ccd8c8e322c665cbb70bad33264c7892e998f2d6c2eb4cc5935624aa661c115138a0e2c6618c5f8fca1f9c2f389d91886248441d8c5e9987328c6618413191626a4422894d1981330e6518115138a0e2c20987e90bce27646218b4f1915314e629826e99831bdc38a872117a727945e989e0980f08a46034cbf87ee1fd265ec4a70da932ee348874e99731a443e64cb782d20352600c02b00520cac6004cb584521c94659c6910d7d31e62a48c78982f1b142e0837090cb090460b4839810e20e44324cb187ae0e8a657c35907920f843fa89f0995b163431e85fc99571f243a74ca982d21882653c921133e250a62fc8a10056009c37b8c5f04de1cbc4e44ca58eee2002651c82113e932861f887f8993f05a41e34c9d8dee1ef2453c843114d228e4c788a296372c6c3f74c9b935221144a686b299332fdc5cd4c9780f212443624bd3805a00ac5e94b1b963622f25decbbd12c1325658d892289db13b43634c938cf61b52648c67b0db1323e62189d8991b1d5c4f04c8b8c8e2012644c79b1025321e3388c859002320e5f0894099030c3c04d4c7f907a251263ec9270fde21044d24b4f969e26a263dcc7711bd31e62a5880098ef267c45d4c758dfe1f5a639c99f129d31c64c98c6f929221f2636cb9f1281318663087d298d71db436e4c698916170a633c8c518cb26ac46e4c63907a2632440c997110131864c6898f11c1317e38a872f13ca09044e44c5d8e662fb262dc1bf0861316640285571005315e19e83c098ab26644414c5384821c544f24c51989222e2627c647189b1f545f188049897175c2aa8800989321144d48804988f0fc41e04c4586d21b12621c02d005230f2620c2290e561afa61fc49100f130f62c285aa98770f443f74c39917e09bc61bc83f114930d63e288b9135625ea619c51f0c4130c63c38814985f30a43ea4c2d8c5a1fca615c7d718531fbc613c98b184b267c4ce4c23907626743f74c2197c222e25d7c02d00522eba60fc7150fc5307659788b898371cbc5f64c198c82201260bc701182b00ac0138bab975609ba5e8cbd11149304e1f887f498230df4607cbcb118930363478c0b84521afa604c85d0ef2021a461c8431185301e39286be980b16ac601cbfd124130061aa8bff91762ff641d8bfb93161f525fcc841124d2fde2d58bf592a625e44924bf3924e2fc64a488c097df267c4904bed87121fa25f5cb65117d2fa624786c697cf1f645f2c80317c726245f0c9ab13512f7e33d8bda97bb2e7c4c44bdb805a00ac5ecc6b317af2de43eb4bd5894a1b525e9c67b0d652f464bc8990979f200c5e6c9a9179721145e4c9890fa9226e4c3889a978f21144684bc5865a2f0e015802906a92eae5d588a49783123c27f4bbf8e1e1f8a5dec4d1120b21044824bbb8bc61f8a5dcc4ad0bae155c36a4bb7925e263c4d748f9930e23e25dac6830f892ece25384d08c9f163432784ad0bad2ec63478b08975f161c2d54bad92062eae41f89910fad2ea642289890fad2e9e3c387ba974b1f5c5bbcb77117522b6443897311592e8e19683d706a12e86195824106aa1b6445c8b9f935625625cec53f00f12e6e23b86b29733064c31b85390ea52e5e2c387c4972b14e43f94b8f8ad62e3a5c9c2bf0ea92e46126871d0de12e3e189809a971b20844094b8b8d36008a5c4c2b9078d2e1e4d5889e970b1f2c1d9861a97070abc1e14b8188d2169a5bfc5a7093a11a42334b7d8d2a1f325bdc78d103e204a5bcc94f16ef267c4c54b758232045c5904b7386fa1b5c5b8c8cb16df25e44af4b6d81ae16a25b5c0cd0f992da61e081bf0c352d9e0b4861a96cb20fc4a94b63822a0dfa5b0c4770b4d2d7e120837c96bb176c2d48b5b969e24aa5acc83b11760d4a5abc6970f992d56415800e96a7037c2d44b518b4e2d3e422891e969b1b1435e872904592d2e422892b0bad2cd6007821116692d263148078968f0d0c1a28022968b21745a1c065168320b44284b3f904e003a59ec69d0a421d4a59dc69d0d3e008a59cc0e7166f003c59ac065104e265c4274b3386fa2cc64c48b2f93562312596c85b132e2452595c3f30ff12ca628f865d0c312c9e20e8802964b12c4591c51b08cd2c861228247163f003c043882b1332217258ec85d010d2c6e41e89a0963325ec4d58988962f116c22c874c962b09343784b1386a22c4610086c4961f12243624b0d8f9616642cd80ff00462c2e10d836e9613123c35e4b0781fe1722582c2290d85) (ReplayFast.packedGroup 6 0x1abc51d8707041e28fc1008db7146e1f5c4c48993108a2104462887d1b4a0dac1b9832901ae04541c0825f025536966d98d9d14be1abc51d8a5b1ae21c1c100820f147e36dc6d28a369b7b0ca46ddc1151b73101c1bf4db78152029c04489ff01fe0dbc09d8341024136d66b88a5a9b67248452585851b631ac42d34d93826e364c1b84daf88d2172a6d6c2410db136ae06b85ac9b5316242c58b369b4f2cc41bf4da587920fc452181d10fb2263441e840711c211026cfc33f0682008a6cec6af1476083c51f897d124208043588d9b14b636746cf8a4a9b471c5441187e49b4323144d588749b3f296c33e875714c6365431285bd149e0dbc2c68d8e9b3b19f42c28d8f0b56035c1b74d9b8fbe1f846a74d9993f626fc04e80db01c62cda6cbc7151a89365641187f29b270fc45218d9186661f126c7c3290f89363640e87f29b1718943f946af840202ac05386af14ae362c52f871d053a1f7c6a74d8b8d5e295c38c8d4514ce02b405587d5131221144d48d898826200c6c3c76b0f6d36160e680e10251360e007889916ab2664415482d905a11c45aa4d81839e2d165a280869aff12742ee4d7d822a17726bdc2d905a611126bac86b01d935ce08a83809adb0cac1bf46af924208043578d6d14b635d43ef8a5f0fa2262442289a91ae635e63b68cde9aef072c20884429aeb19f405580a705260a7411b87db14be1f444c4884512b21b5c3b68d7394ce207c6b8c75714c535be1c4829c9adb296c05680ab0f721ef43b5872f0e6235b25d4cba912b135b652f8a4712421abc33e87d71ad726244228959197935a607083528d5f080405580a70dee1be437d86af053a297c52383890bc617a451f8a4b146e30f60728c3c9acf074433a4d65879611026b1c2970ed608dc36b4d61865a0f2c1a84d5f903e1ee26aec67d015a029c3598b9b08d2291c39884f8974f02b4055881f174d356e40f87bc9ab3161c2d34d578f0e1ee26aac84f00c9354e05680ab193935463cf87b89a9f02b405587bc9a9b19f405680ab0f7a1e1c37b86d514ad34e631d86411a71352e1f08c2e9a9324b42ee4d47984e1f526a2c0ad0156350e3c387b69a8334ac52d4d3f8bd228dc69ec5851a7703942d44d398c32293a69bc331167d34d624e846909f12cfe4148b3e9a67129c2eb4d3193262fe42d44d2f81ca0d4a696c4f9148d34ae3ab8a529a53021c3bd8863127e25d2693c2a5055617f42fc814b029e14242828b369213265c48443ff88b214dc24c43fd87fe01cc1fe4d258b2e186a691c67b0cfa2bcc3bf8af89a431fbc68fc99b108a26a45934d1d8a761af268dc78b04a21bb25cacb950a45346629f84929a2f14fc24c4d158f161eea685c0ad0f793426565870915dd338637b8033006a275c381870913ce278c66ec68f0d8532be025812e982b305456187091519305637d86fd15092d263158b48975b12d437548a58f8e1722432cc5310ca2eb44e48c1513aa00ac38580270fae264441f88a504e600b448184d50ae22ecc4f28317131221144d48ce10f7130566298865182a27340158029195e1f5266dc7170dd930566298bad139204544e2802b004e34244ec85e501fe30543eb898913162644422883b107e26a44a788a504de09044f2871719b930564dc80250dee336a5d6cc53182a04544e283871a1627544328c531a12276407f8d0913b200b401387d5175a26244c889e5108a20fc4d489030e3234544f0870509aa15c467087b29a2b26e4012868f04520dbc3618341067e12240114d13880e1102688c4830d8532be4c5883b117632ba685cd0b139a30046294d0f843a343634a86be9a1704544e28d0b0bca27646848c529a17314c08a89c50216014c1c3814101fe2764684cc031885341e490883b128619c2682c7c70d7d340e4c587d29a0326bc67fcc630fa133f64bc8902975b2ecc37f8bac90cb314c4328c15980227325edc68f0d792c3638c87b690cb2c3437b8c53022a2714016802710ca1f644c58991107620fc4908903188627642f289d5176613444f2849d0e1a1e8438c89e113922f6c60a8679046e1bd2432cb0d0dee314c43289d919f733a46214865961a1bdc6298115138a042c4df89b9004a03fc3e9898d132220f441f8945120621940a0813f19f613bc4ea805917661c644f24cfb838617242cb89dd19f318f433848658dee314c3e98991107e240c08a89c5005a009c1c389c910ca30544f282370f421c3438b89e113aa2f6c268867919df127437a4ce384461afa586cb0d19c6314c08a89c5137200943ea898913162644422883b107e23144d489211206310c4ec80ff0bca27545d989e519de1f1c3e5859b0b320dbc0118cd303da27d467bc7870dd933be67783290f920cf44e88cf113ea1e1c67ac6ed080e33ce11b837c99e310746454cef99a627d440f89f10f9a2d5c3478c8d991a27a25d9c02d004e1bfc5d94ced85ea110a675cbef131533a64938ce78fa621044c94b0d99c6314c08a89c5021626fc4dc80250faa262c41d8921133a310c4ec80ff028204fc6738059161a17242e3853f031a01e4112837307920fdc3f789f099cf338c08a89c50216314c3ea898b107624844c488451352310c4ec80ff0282253c02989c910ca279466ecce119b93396174807899c7314c08a89c5005a009c1c389c919ca21943ea89e51312)) (q (ReplayFast.packedGroup 6 0x2e2a6aec585094e2ff623b85d716b6169a5c5c0ad014e254c230845b09f1254e05680a7011a27fc03589c3097e126427c494f903a1bdc37e87e5147635441c6838912a628dc0728a3e9053292c3e785eb0bde1f543e786790b0a02b405480a713fe01a44e1898913162634422883b107a24ac4bd8921129e25142ed85d71bba169c3368671021602c424e80d708d2112429781cf01aa13e409d8b3b0dee296c41480230d26294c5fe8d5d045e364c1c8482994b627ec4df809d03b21a540078a53104e20a4427875b00c92d764ff89c30d322e2a420ca4b1082297c5ae863b1bd1380670089889bd302a40538e27146e04f406b8de90fa9389e0e887d50ce231fe63f898c90830234044806b00ce2104334881d0c71210642087e69c4b0f243f74cc7998e3772420cb5d1496161431d808d011201ac03386690c7220744208a3f0716388e51b8e21822a074470fc5db1c3b24ac4228e1b928219c2420ca4b0152029c70c8a37027a035c6ee832b124e21044608c5f06a538662c28e049c2b07443384b5d949618ec046808913fe01ac03386690c72386452f881d16ba385408f4e198216385e2c285db17972f2c4954e15947e042c52585850152029c04489ff02420cac00e80c3019603340a2838d1476385446688411266176a70ac08b00d20e041bf8241080a104c2038a5714ce290c40a83c70f220b0a5aec0a9014e02244ff8b5d1c2a297c08f838b028938560858585015a02a4053808913fe176c4958845123e26242d38469023e05141c387d714761bdc3858e1389fe291a5aec10b01ae16145ae4e1180d6019c30286329c1f33144c44e0d8e161f5a705c5851b35382619583529c0f13f45234ce799ce24ca6fec845021637f2702c0e51bba380e48f8e01822a37fe4228dfd9256176a6facdf506a537ce04580891b0f0fc42154d51815a02ac6a6c7810f71301652d843d180916be05680ab1b0e200221ecd5114b635c43ed843d14b619f46fe87f30e5a291c5cd8a4b1a9a16bc6f9858d149d37f64a688450e5a342c5234dfb8b0a169a6fcc63d0cd9254e4a9872d1bcd37de3b586d49beb331445c4de7980a296a69acd350bad254e52d8de712a635426f8c6250c31254e5238df10b1a293c2c18a5b087a254c5258df38bce28dc523836114b6208433e80ad01561ef43dc872f0e2a1dac51d8a570096129c36a8959108a23f426884690eae172c3128a629be3296c21e89531a9a292a6cdc1150bb535366a68d5194b602b4055808d011630143ed87151aa135366cd8a5b015a02ac41087e50e2a295c25387570f72298c3b58dd71a9a18944af8a4f107e18f449885d69a1720844ac8d0a980b1d5c60249538cfa161423b85ab124a20fc4a98b9b1bcf1d5c37b8c059bde298a1b0c43d14b619f406b8361146e1d5c5318de7149630142f48a470b0a11dc2d58925107e254c5cd86f71bdf208c6a74ded8e0a2f5c5cd4c0594be296c21e8361146e379c60285ea9b9f26ac45c4c0594b610f41b08a371bce292c2c280d7026e1a8c05680ab014e27fc03489c31bda1bdc38386f91b9e28ec52b829b03da08cc0788023096613e42348c049bdb292c6f5c7d11bd3262c41d89211bb9379e06b875714c6179c07f85e50b7a297c51f8a470e0a1f444c5883b11760d646f2c3c90ff1378e1c487e49a17296c33e80ad0156342c3dc87150ed6377e65e8a5696331f1458c87d69a5b02b405386f70e1234b21b0c3610246296c3ab8a631bbe208c3fc85bd0bdd378629286209bbf0d8452d87570fea298a6eac81f0fe90d8606b8a5b07920d8452f875714c637541b4836507e2373c52187d71316263441d883d124223846ed8a671bae16f45258ddd8b0a16a26edc40d1bb307442204dd7903e1fca6eac36114be0f2406b843d147e374e5ff83589b9f02ac05386f70e0e0a7451d436182461a8c05680ab00ce270c6da88230f7a365438a85bd021204141b0801d003e032435087cc91cb26d42208843908623926e5c5250c3d371e25386af8eda1b5221eca5b04021abc41d8877118e237c5fe8a5f1b9e372c51d820f147e10f419e836b07e235c221ec67d0402372c51d820f147e290c21e80d71b8e28dc2f385e91496291c2c284770b56247c6e8c84512f636426e3ca3b1486371c21e4caf83a232ba21ec2010152029c1b7837306520f24203837f06fa042c12e813b087a074451b4dcf97fa366c52f4dcd86660dfa6e5c0ab014e1cbc14e4bfd97fa1aba6e4c6f90fa136ce25386d89b4b1bdc6a24d9d8dee1f426c7c76d0dad21f638387d08d5f296c4be86af1476367452f8da510fa0e5438387d7131a20f44708989108a23141078a3f0cfa35c41ad83c90402364c1f887c31486101c6bac37d04ba10fa43ecd9d14be1abc51d87070fae264441f8903131221144628db3041e28fc4be820114b619f443e8a3701fe17941b88a4706521f2c19e8d8f148616342038757149e0dfc1be8a630ba6097c3128daf09a121f66ce8a5f0d5e28ec38387d71326210443e8989108a23146d985a3041e28fc102897d0402296c33e89fb137e37241b883291b1e163c2c881150702003c6db825f104e04b441481791ae937266ce8a5f0d5e28ec38387d71326210443e8dc781ae371608a8db69b8711b424f84d09b83163c59f4dbf8c7618626dbc1d1025136966d98d9d14be) (ReplayFast.packedGroup 6 0x3ade25385dc984f309c3e84e238d1e256638686bc898f293c333806700d618cc31b89590bca291c2c6863d098e299c64ec81f193a204a263c5e714be1794523858d0c7a333c4d789a9131e26ac497898d1282175c3ec84c70cd925664ac8a5f0b1a18f47114eb5928a263c4978d9a887b1c3c21e8a52993b1dac05680ab0f0e3a4452b84a70bae24c44bc895f193a1b52755c1d10ced25667558a67146e2564759c989135624ac758c58d0c7a366a4acc81f015a02ac75889590f0e295c6e48a530e461ef2758ca471d3e1f62755ca370c8238544a3894913661904756898f131a3aaa757c72514753ab64a28e149d5720043b589589d53320c3384e4783a2391c3384e9f8dee1bfc5d38a569d3b303c1bf4e8187e2375260bc677107b25244a3480d80d6019c406863690773a7c52b480d94c63a74202866713fe01ac03389c30c72165c40687cd06522d1c19e83b9147e18841f084590fde26744d0883b107a237c4c588bd08820d4c0e880d7146e17242f38e80901b3a744068667171a297c3ea8a630f92019c035863913fe270c4c5883b133a3aa452d87ef0eae0f245298c170d2a1a4c1e2816900453aa64c5883b133a1f242cb8a630cce27fc4e18b3b02d218843a58e2507893a9e00f81691bc13a8e27b8a469d3b208474e866700d6019c52f881f14c618e47518ea58f02206a751cc17077e0cf46a58a3e982f296c0458069058607f40fd81ef0faa262c41d899d19a21d5c51f8c1714a53a861b6837104520e5274fc68f14a53a7641087f114c60f246178a5e9d3702a4053838b0bce3a1274cc7c90e993a5e2c187cc9d272c6c1a84e8f93421fba422c92b108a266c3f74e238bce388a695c70f0d1e1afa636c3d70fdd20a62cb87cc8ccf3a3c5318667011a0224414880f1042198c52f86090faa262c41d899d18da30ec5218e2518ad31b65318cd1147d256605680ab1b3a1eda414c8290cce3a3c31d80ad015631b452f87b914c61dac3c387811d22295c52d8d4f0dee36744c4884512b21b542538e9298db298c72d87870f023a4452b8a5b18da28ec39787e30bce178c51b8a47022a074425386710bbe33144a04c6d848234ac3f185e70bc628dc52381d1094e1c0c3388c6d0db134ae3908d2a9d2b1cc451d4d4d9a9a296a749c757148e1c8c5294e918f0e1e0452b868314b53a3e414808d011218943314e8d9bee396a5c3c7c504de2e1c4bd4e8b8ed61ee26d6c67b1b593a261f08e829cf31fbc10789a711860d42333ce790c76023404486670c12298c743ca67011602242188ccf135221144cd87ef07920f841e88a3f18ae290a742c0ff02893a0e65187ee9d031f5452f4e13815a029c37b87051c2539fe68088009cfb19c43f78e7b984a250a73cc829011a022431286669cef1a0c36a4e759c4e28da5c9c69f172539ce19583509ce3101440a4e6f893a37da72ec0d71cb939b61078e6b865639a662f83509ccf23144ac837d0dae10143b588149ccb03e41b84e63872a0dba730c4370ce1397e1c880ff0729397623485c89cb702b405587b89cb32d743e64e578fae262442289591c79395610786b29ca71d1c1e34e51979a393e20988069c9b208c38a87bc9c9702b405587b69c931c843de4e4798fe1f42722c8311281390e70a8a369c8303941aa4e3f8cf638f612086d69c772d3c6674e39908a25ec19587c49c6f0df471ac9af1193263c4644e33935e38be4c7895c97d7083c1a88beb173538ae4d98bf90b4d38a60728e11980616a2698cd310fad34fe34b874c96ff01ac03386389053023404488290cd123463ea8841931220c642289a9199d20a603580670c72022404686630c0e17cc52588411c2218ec4ff89c310521f2469f8a5f11a220c41a0802316fe1f52418ca5f0f920ca431d89ff13861f545bf8b4710612dfe2c289891316211441d892b12422dfc2eb483194be161431d808b00d2290c16087d5131220c4422897b1c521d4c52d4e298d163642468ca4b14be0ca4044808d0cc617cc31d81d906860cfc52187d5106328fc2c289fb137e26244c588451076234449589210bb6175c2d38ddd0162046422480e7001e20bc418888502a628fc2038dbd87960e8a69fca4b0b0a02a4053808913fe019c4e1881d1b7a38a400e833f020e28fc090813b146e34fc2f64e29903a1f943e489ff13861c84529843d1c561e4452b8d5d148e138c2f484eb08ce28dc71480229c571f240458069102a1d541db82c09b7b1f24525808b13fe1f846de85e919860e345238e2b1c5e094c71986bf14a538ce2c28d5d08ee295c2d386f1123e38c624e8b4a9c5f291c3e48a4b011a27fc01081f709721afc3788a531c5b357452b4e2b80d2270c0f8822c9b7b292c2c28a370bda38ac51f833d1486366c6c98dbc9c57161469f4e298b0a0d0451f8d3f9c0634fa6c9c93312922332414ce11011202343318609108218ec4144b8b826e04cc06a4b5d803a007c350483f925a267c4be48298f9a02244ff882914be207441f8b570d1e2d74529836101aa10f43f28133023d10f637b843c907f19e45258585011a27fc4e18a5717161a4c34a84bf0046364c52385ed094e175c4958931108a20fc48f895f1bba035c06a81330fca1bdc39486d91bd3090451d4d93815a029c2f48727146e13e40e884691a0e169a5c5ca571496294c6ae8a470e5a))) (q (q (ReplayFast.packedGroup 6 0x38f2150ca5f14a637244c6898f128a262c4cf888d095612b409186470bb619b433880b10396073c260867b13f602744df87310af228ec48a8917132e2664413885b10a221b4007808700ca03a411d8209065e0a840f54d0b865a0d425fac5a717ea1aca5bfca53149619ec37c858513f602744df8dc91d8626444c4846908e225e44d58ea316a3257c4958bb91e561b6259dcb7106f926a60928ddc929f2074409443d898e26a43128a4b087a295c766882314a62d446a88b3b129e30125a8c4c7135218945258ecd14a6208c21e8a5714ce353c323872d1aba291a59dc4c7135218945258ecd14a616144a386f70e5a291c23b8b511a1526a65bf843d14ae199c4d485e70bc628dc52384a716761bdc3ed872114a619ec6028e8d19ae299c3238e149d1b25144c7895d1d192cee59d8a671dd3191c743c1d11c8a19c259dc0ad015620843de49a9898e2dfc21e866716761c844d48a67168f20843f149a98cce131c21e8b7f16761c8452b8f2d148e129c05680ab0152029c045808d0ffa191c3db876b0f3e337c34889af13521af44c789ab0b8224bc4a085df0ce2042c0e88ee89677298c5298b4714ae19ec7968a47094e2cec74386d49e5b1cb46ad4e8792ba263c4d78cdf14ce2e343c08ba6968f295c37b86fb1e592cee3b58a57015a02ac3db876b171a299c3b68a5b0c8e165c0458069138627fc5a3872d171a165c4e189ff00d62cec34e84950b9203147434f2d9ab6291a751c0ad014e12742538ea29e572dd42ee4e4994a602b40558e489e53182c3e64f2786f6200a792c2bf0ea53c8e3bf86ea9e43337c533443d887a1c5478fc0ad01561dfc3db4bc18bc62f0278ec98f1246169a78dcc950b4d390e4c789229bdf14843a645af8f22204a21ec715087a019c035894714c61f8c410863914ce191c2d789ad1352267c4d5899d1282334451f8e9b1c8516be4108a670c8e16ba4a3c8230fc510f621e8def00ce01ac6a786390bce28dc4108a670c8e07443388947129226cc2d74951931e25426f7c43d1bdd21e64c788789dff3bfc4d84f19841e2e8278bc44118ce0dfa78ac74b0c413c1e1958f0719a13c4e3e185a89cab19ec37e8e549203263c4804df7893a37da77bc08b00d2270c4ff8ef69e231e843a64f0f8ed6337a786c0ad01561ee43de877f0e1a3502785c17b0ce13c26341876d1c793c1e4d088c906fd233e47388ce9e0b104c5e74f03931e26bc4014f018d221af25a3c7cd0e9a1d3c29081fb168d3bfe5b786d49dfb007c0658de09df71f444c5899f133a204c6e7cc3b1b9d350e6a18a569df31d2c1e34ef783fa2cec1614ef58112019c775c0d102d5395e1f083529bef37dc3a64d9f938627fc6cf87cc9b9f20345214c9d931a263c4d78cde974f1d5c52d488381960f02263c06700d618cc6e78a5f1dd6199c64e8ef314ce293c72b8a53098e27ec05480a7013a163431e8ba70dee1c6451d8e7f0fa2262c4c68989133e263c4d588bb127225144d78ead125617e42fe8671100a28dc2ed8551017206840b982ff0216021c09e885d01fe266451f8883041e35840a84ef3903e381e3c38812974f373c52f8eeb149e18f42c68c9d1cae294c26380ad014e392c5d3876b14ce20044d7898f125e26342eb87d1093a1c147034eef894e3b6e2eb86d51ccf2dbc4984d5b815a029c4ff808d09fa13fc24084be993b3bac64e80ad0156356c6e78a5f14ae395c52986f91db6293a64eca57193a373c52f8e5714a61be47758a4f103e3b6a6c3cd01100932766e78a5f14ae395c52986f9149e199c64e8d8714ce204c3b58e669d230d1c3e64e679b9e297c72b8a530cf61be42638a4f015a02a405387d1132225e44af86d5093a129c7598a47146e13dc2e081449b0f19047788e7e993b373c52f8e5714a61be47758a4f0cce022c0448ed914ce205c64e8d870fe937ce4d78cce993b373c7758a4f0cce0e443988c9d148d373e7758e5714a6131c3338eef1de6299c40b87e310261bdc3c38e910e5e295c51d87f5079237cc51f820f065609041a88dcf1ccd3bce52786411dde395c52984c71de2307c52b867b100226bc4c7895d1a9e37a637b872f1bd13bc605680ab1d153bbe4118eea9ddb38cc4004eeb80ce01ac31b4ee9827a28da773c0ad01561d5c3db877f14b5395e033806b1cae18da772c7d313163b8e4cf899d19a1396e37b86ff1cb53b861e48c289207264402589791206134276fc33d19713b766138c3a97831c9c5e04e5b9782291a72bca4f1cae3b3452f8e5b1c96207c37b8edb94ce3b663208ed790821f6276ac58d1a65396e72b8e5a978302b40538bc09da714043a64de99bd21b5a768c33d0f992d1e5a382c0993b163431e8c9c9d970d043e64e578ed6293c033806b1cae1e043bf869114ce295c7668a5f1d9618ca767c72316113b3605680ab10463922765c641100226bc4c7898d0fa21bdc37f86bd091e291a72bc76b149e02b40558e570e1a1e1c3de8a671046297c728c6411ca13b264c7898d0fa9395e52d808b011a295c3cf8683015a02ac40f87bd0e42297c3928a3b0dee1dac72b4ec78d1e08a438986c297e3249c5f883529d8b1c1423b8ec399d2169a760c99f053e234c1d04ebf822a366c2098d9306fd168600e80210b413af61bd86da9d770dfc5ba837c90bf217c0434eb98ed61e1c6efce911bbd) (ReplayFast.packedGroup 6 0x1a322acc9130ab11156474845490cf23ac22a41eb911e07aa431c89103d5218644581ea82ff22240bf40c190ce030242cc8690181021e431808690ab2184043406590b20192429c85300c920de42a8064801f20dc0074835906a003a419c833001d20be417800e97d71c245f54b7580762dd2590c03d16413d3e0238f4e9cb3034472c4efd8b3e3bf2753c59f1d4d3d0e33d8f429f931a447e44f2d8bc63cb2635c68318d51fae1c687ea9f270e347c94c47867a311a6a9c81f1aa5346e34d8d1a863b028c18e40eb805203aa076c02901d9084e0158212842f00ac10b421580560852124c03d049112be01f84ae88fb00b423e447b805a11ea5c8c69b1721013e013804e809b009c02640ef805203ba2bcc0a50af10146013805081d300a40744fa185c23e8278fc70d1e3d346601a8d189a2f00d468b44bf808e12fa25cc047097112ee02384ba897b011c25e4497806a125a02cc04100b116060568580820700c4081410580620412083c031020d0c9e055832683ab02a40ea4055808201520ebc0a903ad015e0208056971f011c5c7411f8086047a08ec0430239095e022825684a70114129412180860482249c035092504260188108846b00cc11a41d38152074a12ac04504a909660228258893300d424c4495806a125224dc035093508ce0198232845f00cc1174231806608c2116c03304593e8e0188fa2924314dc49043ff806a0ffa495c7290fd1231608a87d5131226ac462892b1aff0e0c1bf82370f8635fc3794fe5843608941614fe3832618e47f0c07708053f7e28f8618976b147c3a9497d933e25f45da4fdd8a3e1d327edc7b50ac21ef27ecc76b0f693f5e28f86970f261d324c6c98f131a37227eac51f0add3f4e22b86f09fa3108c4014fcf80a605127e6c9950fa93f2e1a888bd931e22f24b2c2270d7d21764cf896490a33ef43b9808710ba2664428875f0eba01927e4c74d1f8f14dc35e4fc583720f027e1c2b7077d216e42d80869f83129c7b24fbf8a7e1b1273bc4a71ced3ef61f487ee9f770bfc17e837c9f7303841f4835290af019449f88569f6f19447dac58d0bad3ece19581150702364c2ef4fb1984a24b27d7c45d0e993eb633d8ace96ab2d540074b4180ca2d044584cab99560efa478c98711e13eae17982f106f93ea615e83be9f4f1f0c6cd4fa5922e23be4cc88ee8fd71ccc2f487ea9f4703140c181069f4307bc1194f9f80a604ea7cec1f703ea0efa7cdc7c90d221a547ccc2c3077d3e5e26c86bc9f2b1dac24e86ea9f27014c2f481429f2304545384f8f976e366a7c6c5e90fd13e2e17083be9f131dac40d4f878eae2b4a7c2c2450d0e1b5a7c1c48d0d8d1b0610e86c09f0315fc3de4f7f8eda20027bec579165b2cb40434f7b856e0f0a7bcc6411cfd3dde15f83be9eeb0cf41df4f7389061af2441c34511053dc643a812c9edf059c0e04f6d8ae21eda7b2cf650da93dae39487e49ed315f43db4f678b1a2b327b2c7bf0bb93d8e2bf87b69ec326bc4004f5f891a1af27aec3090e9d39660698e589eb7021c42d88ae91eb265c47a4f59866610741d14f578c4a19c4217c63d153910b62178095085931960e88d9b088231944954f558dfe129c3e88e0f0bbd3d4e4d089451e161fba7a8c4251e07196c402495d9e0625727a7c4b90aba15ac3db4f4d861a0b0a7a5cb7706a13d26317862d00f13d1e32286750a8e175a7a2c07500ee0fea7a1c6f90fa62f7436c4f4186de0dac0c781049e7f0f4455a4f3d806a1b0a79dc3331e73101c1be4f378e5e378a79ac97d0f893cce261866c96e709043418b729903087435f4bbd80962ef25cbc0451901249e2c385a7124e2e5c4a489829e631e3c797c42710293cae01880350b913bee5568aab155e2d862c38b609d47083c23b8bf49d1b1c843634da58fe61ef40c98d9185ce0fea6a8c42b1a6b0c143da4b7f88562d4618287b8933b28ac04d496f803e257e0108e90925f186c30e84630a49248e33d867d15e120fe6c8883f1b35216e4cb885a9243116429248f795c2178c55f48bb8f8a20fc2eb484f806200d42e54827909e295c4138a670542298c21e8a5f0cce1e1c77d484f94ae209c6d28a66904f0a84531843d14be295c529809d137e191c41387d1131626344cf898f133a25144d787ef0cda19c466f8c8b02f60b743ab876118f20bfc032877b109e20ae4cb896e904f298c37b8ee6854310f452f8a53098e199c05680a70c4a292c2c282a114ae209c37b8705148e3bcc7258a670ed6191c40089af131e248c4978d350b4d209e21e8a5f098e18945258585015a029c3e88ec3104e26242348477146e17bc4d58a4709ee24ac24e8d7c904f295c26386251496161421e8a5f0fa23b0c4c5898d131211a423c847708e2267c4c789ab124222ec4a2892b0b5220ac323882714cd20ae523812314ae27ec05680a7013a26fc2eb85db0cda19c424e80b10a8e05e427c84af0e3e23dc51d899910a221b4415806501d2003c446c20b07ba0cbc1a848278cce3bca150c4c70c4a292c2c2843d14be294c4fd809d137e1be433d82a11b923b0c4c8898908e225e44d58b50854310f452f8a530df2339c24e84c70c4a10f452f8b7f0bd617bc529867b0df2292c2c280ad0156029c6e48ec3131626442348479133e25e427c892112be16a41508a67103e1cc451d87b90ed6)) (q (ReplayFast.packedGroup 6 0x37742fe85f9098211c407380df20ee224466289b3128220144008671033a154417f903d02a141de2eb85db20da06844898151065e41d64178884a0e72ab45578587148228344968943135a175c2ed866d0ce22014400854703360bfc41c8855123a221c82a85fd1276390c77d85a7098211e42bc5055833602e40b981508d5340d43548aa915362a7c4e68a09147a2a742c3905517de23ac2d385fd0bf211dc23c8471029a052c0a790710bae22444d988051002107c1ce8551163a244c3408b54a0e31534836891320df0ce4417890d10a61d6c286506d8cf61a0482c46a9865a40d43548ad9159e2b342c68a151492276482a88eb122619fc340867d0bfa17e40a6814f16aa20bc48690610bae22444d988051002107c2a88b1ca0c31534296850c8d530cb481a86a913c228745778adb0b1a41545f788eb1226169c6ee85f9089a037c29590670bae4184835c54d20d311f447688f5167e1a1c2575067912226cc80050618bae130c336894120af2f8480046a9865a40d482b858720c22a5451c89c9140a41545f789130b4e1aa48295065a002418e48989aca0c340d43e79042a0a30cb41aa90511a15410e2c3905b125a250c2eb85db0cda314c0528547007e083c2c390610cfe1a0447d891f1252239c46185fd0bf2342c0a5814f0a52410a47dc6810cfe19ec01f85a71bba11dc06f88faa0c3161c82fc32d20bb1f1446189dea0b731dc4ef5059807e153447dc4af001e23ea82bd03515ca2a242c2820f149a28644ee905320ab26b48005053865a2fbc63b891306aa342c33f868120a3039c06f83d3167e3554827c4790b4d4136286904b905e2432824c67b122533ee1968707041e1f5467d8ec3131626244c9847908e22fbc63b8913198a20f46ee83510d02175c33680e701be0f4c01f80a5166d40fe40b903ea08f18f4566503fa06a411481f8a9115d62adc8208aa4a07f411481a9047155a28345208a8315622a5c55787070b0e1f447bc898b1312264c5f788eb198a2f8441e8ddd0bfa17e42ed88050cda039c06f903ea08f411481a9036a08b40d45808aef13ea28c45328a951576408c56c8ae51552083c2c687d1065a262c7618bef18ee23ac489847908e216a41a885fd0d0202cc0ba904387a62cda820c40d18a2277a81fc1a102a2151417f903d98aa2c7281dc66d0ae21eca81cc58d0bb540de5e6900093bf0f2c4ef50358c8e18f4572503386660df2818c2b10ea140be2af856909f940b6203902b87a210fa814c4e509d61eda813c94b0eae25fa812c1150bbd408e577870715294086186831103fd407e12886f4a03b2adc8008b00a0372bac80cc75715f1405e15f874ea02b15943a650138e2e1baa808c7071c8d403e2b4856508cd4036038806d0c6e213a805c1bd023d40262b484be9b1f1a0c6c75007837205aa802c36114a5400e57e875715dd3cf60198f3ca00310744024fff883a0e826d6caef152a36b457b4ffd812a19a27fdc03300620dba332c69f067e1f32330c665012e19827fcc093011e19a27fbc5990d3a1f327fac48b09ed3fce0de81209fe31a643754fef867e1f340f9836a9fdb0db41b9833f045d016605380589fd7004400983469fd304545394fe78b9206442e14fa18682166c3e64f35811a02243314bdf85be1d3a519c0ff027d281e00e8341140d28be03a816a945700cc0188372944f011c02286f4944719ec50fc2411437244c36c85d38ba60e0250bc74f14271b144cfc1ef133d283e1078ba29417181c3a64a0781f2280e1b7836d05d208ba4ffc19b10b527f62f189f38e361fa24efc32d041e0d424e1c407087d26f629084669373178c4d5c7270fd1267e170822c9333319c21f4997887a36524c7c6f917bd008e4ed8022930b27cc4c2498393de260a4c0c9f7130125fe4f5897e92f7275c4bd4979939e25e24b9c9c712e525a64f389689297278c4a549499396252249fc9d3127d24f64ef893c8137270c04d4939938624e249bc9c1126d01060178040806f26ec01b48db804a236a4c3c0331f410166017805880ab00bc02a4057805e015a027c09f009d013604f804c80a3027c028404f8072013a026c0390099014601c8050813726f404d401b8036026a00cc0190135005e00b809a8047285c0114985945e008a4c1ca2b00452606519802292ff289c011497b9426008a4bcca0b004525ce501802292d3288c011494b943e008a4a4ca07004524fe5078022927b286c011493993fe008a49bc9fd004502460488022811f023c0114047808e008a022c045004501060208022806f00dc01148db9372008a049c0930045010e021802280cb236c032400f91b6003a439c8db10e5021e49f8086906b24fc41a485592e6215241bc973106d20ce4b98832923725cc48d490f92e6243a45ac973116921364b9884c905f261c4174895930e2252437c98710dd212e4c3884a926726644b4490b9332242a436c99910d922a64cb88a8912f265c44b488b931e222a060c98f0181244e4cf8f3488ab267c22a48eb933e24e2469c99f11a522264d5888890c326ac43048e7935624da431c8e710c52166473885891af239c46b487f91ce21fa2acc9490ab1219e4a4886682ff25240bf48e9929224f2448c949126507ae4bc81ea8f8b26143e2488f93061f12445c97f0f8922264bd87c490d326043e2468d9296) (q (ReplayFast.packedGroup 6 0x3de6341870d15ed1aa681a86a9206e2a42354d0351ef240044d78c6320e626bc63187d5136a210c35488d318ee0cb42d189ed145210341e58dd906a60e8c1d08d0b087e052c0a781dd04160c64075886b11522cfc34482aca0df1c4435e50578b321224233501d8b1a2f227bcc32d0d52244c2c68f57a06e2b8267dd05713111aa61cb898b135a1f5480e439da06a0e745458a9f15de107e1969001135e26d445e88c9108610341e58d751a150e7633083970d5240d467d839d154e41bc549439da06a421c5548a81139a282451e8aa5153a1c1c2c68f570fa23de44c5898911d6244c6628be106720cec2eb85db100a15540d3841f073a217c301844f105d422e210841f1689421e81a908716022a54844cbff13bd421e8208a91210b1f54206908399aa262267dd03519f54206092867099f733ec5728a8920822a7283ec0eb20f720cc43850778e2a1f9267dc58d19f62aa45538f57083a322c838c9af0666222a7abca3d141228fc4e689cf0b1a19fc340840d191626b44d988eb107a1fcc7ab8f490bf219b42fe81cf059614a4832c14f166d33ee2c6832d19f62a548328a0513920cb42d1867f0d0210341e58c8b135e26b44da88bd11a6210c1d18dd920bb052c0a78b3f10d6412e075835299f70cb42c687cf19f641745818c8b135e412c445505d865a163482e858d0f9e19e433e87f3087a412c40289f715fa3d244ef88b90fea239c17190618bf214043a9504b8cfa1a0433f858d135e26b466488eb0bae176c2fe85f9007e314c0a7904b20c141be8208b0299f70cb42c68cfb1112223c45c88e9041e16342fe83991a15416e437885299f7416c340867f0b1a1f3c49689430bae176c01f8c53034e23d4336854713be102445c8b1d11ce2d5405c85fc921b1c6c3f148f5814a028433a46a98d52101448688f5155a27445068a8315622a5c5578ab90b0e18f467d8ab70e0e1f54761898b131211dc2388bef198a16a407380df1df723ac2fe90770bf139a663b8e6899f7253c67d8aad155e161c77d90438656244a77dc94f19f62abc31e8aad0b0e24b44a185d70bb619b4338832b0a8e2ab455785871112223c48f88e91df6169c2fe84c108f2415448dc887123615e267dc67b0cfa2acc3c88ab491eb23d4823904519f610bc31e85852085411631e8ada99f710bc19684050b0a18f44ee8a19149a2a24571820f2089293e527801b002e006449e48f591ea33ec5678aeb13c2287454f906b865a16143ea898b1312264c5f78913198a414e41e85d720a341a43364cfb99f62b3454d8ad50b1a0cb43ea898b122641444094cfb8b0a33ec5408aa5153a1c1c3e8898b1312264c5f78cc5107a175c83885da99f7161467d904393ba28645268a8915c2083c3ea9053131533ee196858519f62a448218bc991122f22821ccfb20d6204a67dc58519f6410a47ac8f5159e2bb44f08a8b143a2a7c56d894f065a161483e8bef11d6244c2d485a70bf2114c06f852b20f6175c66289410cda1514837507f88fa003c479507b8b4e14ac2d480df08a628744f0854d20f62b9c3c8873f15d141f62c2832d14a228744f0892d1286175c2ed866d0ce2151c0cd907d1112223c434891f11d216a42d385f901be1124261852f08fa23b4484885b167e143411e8203054e07aa83ec66d0a8e28744f0845120d2247c47385fd0bf2053c294906fa0de41ee3438683209941be7798ae6a0d311442a385a90b4e037c261852f20d123d647a8a87159a2a6c56b858d065a253c82e90518cf619f4568879115a523d6202858511ea277450c8a4d15122a74571820f065a41164a7904511121f1448f88b90b4e11c48288239119e0df2822c67b0cfa2b743c88ade91eb16142029045154e253c3b5907b11ea0ccc48948f5947a28244e68585125a250c4ad85d70bb619b4338854711ea247c5fc88e70bfa17e40a5814f089e14a4837888ea0f719ec33e8aa10f222a8a47aca09139a16a42d380b1024a05e423b847114d603a454c85e910d61f8c47a8b3f0dee3e1425750458b0a1f3c19690431526253c8358913111e22ec463894317f219b42a39044a0d719ec33e8a8d0f222a3a822ca05139228e42c285a90b4e039423b847114d22a142f487e30e363aec546490da06a41ac4869045100a26bc4d689b31c863324631883d20e641ec2c685d70bb641c43ea8ad4a0e323ac5d785a90bf2169c336867102f202c4227852b08ee0294838507b8faa2baa838c03f20e141e61968912a0e71f54570506ba06a2ab455d89d1141a2ac454b8aaf100a41cc2c389af17de23ac6648efb1bf637742fe85f9098211c407380df20ed243681a906b15b22b3c4ec8a15159a2a6c402858d065a26bc4d68cc9111623ac33f86810cfa17f42fc814f105e243483085d6a0d740d42c2906b15ca2b6c4ee8a19149a2a2454e8805041e414c4d6506b8b0a41e44f08a1d153e2bbc1968805135e26b44d98e431992222c475883d0b4e37742eb84510bf219b429584c301be41aa83cc58520f22aa44e68a09147a20144d789ad1366390c66488eb107a169c6ee85d70bb617e4338847708f211c40bc80b120e141e63e79079100a410c54a5079865a161481fc9af135a390c664888b11d62ebc2eb85f90a9a23ea354d03f102e40d43548aad157627445068a4115622a5c557858720e62fbc4758efb0b4e) (ReplayFast.packedGroup 6 0x2a9c5408397081a44bc3839133a1061f42898c1d114d544be51f89cf153e1f544c48be110061dac3fa87f31e8a2d2417182e70f6a1ee4391870d0b022a842ad876d0ea22a8a896c6810cfe2d52895c64721fd44a62c4858b16a93e3e7c78c8aa24f11a436151258472448e42d885f105e11bc6aa510583ea0b02800d001220a0e72890c0e701be35544298b3f223b212c11d804f04dd4416882911ca23f0f2c881511d880e2a5488f8b0114ca28c44fa832d0be60f2c2c2912121ee40dc68583530402080c06f911d2246277c57751238cf2426a885c5e9221544761e5832d1116222446a88e1123e0e8c87e911ca2430f2c19688b9118231dc5978bc717f2237c1bf837d074643f4220843f022e08e40b9831b223b44740a9511f94ca28c44fa832d0be61f544c5899517de31dc469884321ee40dc1e58d6106a6080c06f911d080e43f40a983a2a23b2214443882f08de20da88dc09f014609ca88cc4770e12445e2d387bf1735445617a82fd04d9444e3ea898b17de216c42f8d5508de20bc888c58b01be3842237c58908de169a887cc6311a935d64c48995165e210c6ba4c7998f219b26fecdfd0275441688290d7a1ae33c2456c153115a0ab2886c7210f69442e39387e2a21306841bf490d8bd22432883c5890d12222a882c6470109440e0728dd9220331ec1a94fff8d3e0ad43a74085881a20144da8843135a234c4d788bd079610345028a390be6342c87e8fff010943fe2c285daa1fb0f2c87dc1cb08813ffe1e9832d059e3ffa81ec11514d102164d788bd21ee26d442189ad11a60cb420683cb207a10fc1d18353010a02cc45ac153110e22d418e50f98b0a222a87bc32d07aa43d60738352a07b26d442189ad11a626bc45e832d081a0f2c1d183a106a610fc059815305de40f2879c01b002e0112878c35302ea0e8a877c52d0e8543b64cf874ea12f1a4436250958d1e1c3435f4ba5841e1c1c5d28d0aa0030e742f990971606191c84a9000a1d7045453e5095936a210c4d688d3135e22f4196840d0796425284bd0971b162b6284bc647065a17cc20683cb212e2012874c5651241439e38786bca1cb235c4da50e388d22c4281bc32d206d16961aa87bf0b4a1aca60ecc1d13bd3c7623b8f1ca1c31c3c66e50df8b12162c59f50dd8e122e6a86dc595105d43663b3806512d9435e4d789b5117a2324421840d079610fc685825d2065435652a8a211689434e1078e5ca1a31c2c56050cf83a204b272ecc7318ee1acc72e8354a19b1db459350cb8d1243262c98912a18f08fc11d8b1ea18b15c433650c3839e19c2860c2011ac142fe3b68e7e99f733ec3e950bd9aaa42ee2bb866ca0d711a435e50539a3a1602828c7d315e540de1e989b184160d42346cb6f13622c9a20fcf490fe50e7681a839d0d461a3420f8ad7154e28b44f88b03065a40047abc585135e26cc7218cc920a6222a20fc6a3206a107c7ab8b0113ea28c456c906b15513d5e20f90351eae40dc5524f57a06a107c7ab832d0d4640042c689af1366390c6648c63111620f42eb87d5007e2b544f69050a16342c43ea4b4b96962622859c83d0cd942c67188988883f40d420f8ad915ca2aa42c2832d0e4242c457e90b30d0622ec4898889093a129c4968943123e2b2c2ed866d0ce216a42d38571024a11a427a85e914fd42ce56c858515ee0cb45328a3113ea101c1e590b91c8622f42d390b31a1542e646a893b1a4e0e8285bc8eb1d5b1cfc2fc441f8d4640d439090b1083e2a8c54d8a9d0b0a40044d789ad1366390c66488eb107a16a42d385d70bb617e42fe866d0ce202c422485050296130c092847d01d221cc479441fa06a3ab420f50b5883a40ca20fc41f151142ce234820119b93ab619690b1206a1634756909121322a3a858c6910fe61fd435e853f20cf064c3194eada06a419c2c687cf0d46175c2ed849d18a63ab434788350de20c44857c253215b07b435f4ead807e0cb45688ead200142ae5db88009d5b26bc4d98e43111620f4828468d873a40d43468ead15c62c0c2c68721200226bc6648d9b0fc6179c53e50a999163764851c84313694266800841d0482428a756d03521322b94554832d0b1a299c4fb87211d5a2bdc8548afd0d0622ec2538bbb159542a634886bf0fe61fd41748f489d5b1c841e5868f0fc6179c53f8ead117a342c853c2010d7d427e2ba8b44a13340d484c909f1539428e71a9032a13f16342068c8b135e26cc664883d0bae427c85150a5848240ca851c7e30bce428670a8a6aa13f1c3c3938aa1094e2a6284ec6831ddd426e39086bea13340d482ec32d0b46417420683cb1916425e4d789ad136a22f44698843212b0d4c1d18dd9088205cc059819902a603ac849c86f1109423620e837ea0bb0cb42d1858d211a2724502840d0796322c4d789ad136a22f4664888b11a6210c2eb83a10746376422881e920b94246341876d1226423e4d68800a11b163419685a3081a0f2c64589af135a26d445e8cc91116234c4218d0b06a6175c2ed83a31bb200ac10180b1007e11440a5907ca10f15ac25c4f798ae21dac3d948358d1e1c3c375468d873a1a34354caa9210a2a92346c6a3206a0cb43548b0113ea28c454a8ae50b1a1f544c5898918ee244c66286790bae176c22883cb1ac20d4c1008203016220d435f8f790d1a129c362848f1595))))) (q (q (q (ReplayFast.packedGroup 6 0x1afa4acc49112b14856052809f09aa2912909c655100148462c385fca41f030c081520d8b1e244a905c0e522d948165bb8352a29b23544d79204804f00a40138c53178645344e25209825a481e43f8934a40b0e8439e8802969716145a548d791ae269a901c6790d7d48065fc888ea3ff136c22b8494a3fb11742b184b8a3f72fcc2d551f9894e2af28fbcb6510d147d6107826ea3e711cc26651f18cfa22228f7c033006a1b128f6c03f007617728f5c847009d47a6032891ca0df1a3c83751e793be2b6a133c0e50b5504961338aa922f604928c3c40d230e20128f2c4a723c31b543df85d6a33b1c543f450fba1f62c728a5c3db0fdd42f64a28f53217926a66648e43135243fa354c691161104961338125154e208c354514583a2110a89dc68704761b5a6bac4591a2714dc24a46a984ce1aa25d8c61b141f46842e549c38e222ec2133c0851aea2a541338aef04d344245074267a2124584580826715b231b44d083d7152a2e8c10085851c860cb41a980df21ee299451889f50b4e222c2348679089a1b0c8a587272275099e8f08a9522c22c045d1820107ae0cb41a980d7114a2b2c5328a3113ea099c2f38a7f0c7a19243228fb903a209a42bb8c6d1cf619da134c3d5228a2c74204919c84cf47345d1820107ae0cb41a980d7114a2b2c54a85c918da11a44d089a71202210c4e1826904ce13543358d12a3c32a548b08b01174608041eb832d06a6035c4528acb206e47828f1c6890ec9456e8ad8c6ca3c30f5c54a8a65146227d4636905d134a269c2bb8575107a210c861867113862d0c0e58319163922962f18727091e22943614d75810a049458188231ae9477e0e880ea9f7f1a447df86910d8a1afc3d08723162e124a6bac085152a2c0419683cb0faa262c63b8d61080e35d28eec49f21ad476e08b882ea3b30bcc13851d78b2e18942e351d588362c724d5c5e91355474e5f08cf0a3a3309446351cf8d7e1b143938492a39b165c81a4eff8eee129477f8ca4a397123c2e450d78b1e175a82ecc6d1cf619b2693ccc511f927263b18d54810b435c82e8a870c8e0f2c2068a05139228e41968805135e26b446988eb07420a7c0428a890b0e222c2fc8d270cf214043a98a8ea0bb191c82e51c98b1a244a8e3c5850bad27ce2f489f2a38b08dc81951c3840234aa8e0c8e7128146fe3208cce87ab0f5481b8b42a347468c30c51bd90de03aa8ddc6c52373267c3a951b781ce37728dac19b06fd46ce57c867d15d546c64da8843235f10348d6c3cb1bb146ae34f87cca353052c2fe4cef846e33ba8d3c04b09a146960dc80d4a34706e430f5193a326172a8d0c183018a040a8cfc1830b95467619683cb1bb20e8c8cdc8d311bd46661208af2a32f10748cac70104821f4c598cb312065464e06b8de506a546263b59188a3233b2446a518f893a134a8c6c41d223d35a6101835487ab0cb41ea8d68a23f0cb488f518b8742462614f874e98ff31fc3ea5187a10226b21ecc3d905a20e828c2c5750946134a846c33321190e762069174824b04941ce917b1551460e07b8194a30314c45a2517f8e020904599cb330fa545f629a8580a2f7107466a8c3aa2eb0f446ec5141947e005c00d801912f144f63ea9135931642066128c3a8a07446423b8761040a36a42d34125873a049489a8a9507ae31b44cd8bc7065a101c57283a30296053c89e89a5107a239c4d088c9117a342c81b8353040640d4281908106fd140e5328a3113ea03ac4358871167e20dc2c685030bf127e60c68144801f1434488806513f2003a092d141226a2b642cb8a950be60e7420381252213230c4d38c6ca1e320dc443837f21c3068405c8152824b458458090f114ca27d419683d71a160d4c5078aef18da26844cd89a5119224045e3883d0746438409291092289438605980eb10d622041bf81a102a5049606b820115b245d42f18acb009615dc33b812521c211a426a8261070143868bd84d3094e438457b517b8dee1c0c66e8af6a2eb1724234848f1596012c2bb9174a2f315d425184cea2ef06ac3228b1ca2eb135437b87e2a2e715d426651718cf61bf4359516f98aa054a8b6cbff06a545ae00c8948a2d300644c1516791a60e8a878c32d07ae43c28b2c7d5145143c67de89a1133622f45e390f0a2c7416c07551618faa457e4c5915d984a31b28adc9a5107a19c28acc0b10b22176a8abc00901d545563b68af2a2a715d433a51518052009c08a812aa29f2b542cb85c6a29b2304637812aa297342c81b914984062cda8a3c5910172176a8a2c32d206e0d4c41b80b32287221c0a95141873a44d489e8a94a27f0674338513d98da268463188bd1c86299451889f5065a0f5c3ea8d0b21ee40dc1a98a0f1602080410180df15de16146fd888b08d2113433c86c3167e1c9c6aa913b88e62b2a89ac39d083a44d289cc8811aa944d66368cd599aa266a5a9c58b16a544be5b788689897196462550018aaa175a6d2c6591996329263cc64b18f10e761ce900115522a9c6d28d8b153536965538a81225e2a942069135153e191c40289af136a210c4d9883d199216142eb8e4312a228f450489cd072e369410687f50792110421f866d1bf6072c0e783190a8e11e45a251378cfa2a8a6d2c66d223215c454c87f50e5a369289ac3970fea191c40289b3107a1c848628da4a25f) (ReplayFast.packedGroup 6 0x26a74ec0150026004442789830652045474e52a1867a274c00a8013002200c40178405083a27dc40a88170f0e1e3c3c687810c7625a404d89eb0cbe06cc0de8683127a04ec2c6883f12e54a7e86f889304254a76375929b8de21e2c1294e8b8cf6090481988cb186e33f45b7827109aa1b5c18b85711d154a6633f8681167d47ee23b8b9b06aa1efc8fd529197e216b2946c38d0fcd4a2e33f8681166d49ce1079272a4db129c44788911af937d62c280e51bea366a7fdc38b138d3cae0a28141035e074a427d26d13ee0044009801525162614946884f0f963fec3128f2b0bce24f44b9858d25214a5e11b8fb29ff7208c4ed858500e201b4319928d002a004c0088ffb12e64a461948ebe9ff7276c194806f002a004c0088ffb24fa25e2939d1cf13c549b60088013002a4a2c4c2928d109e1f240368031005e01c440e929124e60cf44bc8ff324da4a5c4ed86331c32197432f89c70136109c9348815027a1e743f085e912d23cf44eb8d5d13c54a5e936884f0022004c00a928b130a4a4440e928d06521f2c3e486251e56178c2f3893d0fc2275c4b9858d1e7a04546cd89e3126a233c1c0837f046e101440a876b0ada12e43788969094e19ec37d8edaa4db49cc427801100260054945898525223fcc19e8979103a4a3419487e50fce1bdc94b896924da18942f185e7127a275c4b9858d094e34cc08a8fb3126a090446789cb06fe3dac20289e3102a19ec3b58edaa4db004c0088015067a25e40368031005e01c44ed86331c32197c93689c6a52f004400980152516261440e9076a52b1e4440a52738022004c00a928b24e62612949c09908554a46939881d102e0eac3fa528d8f96005400980110c76191c31e89f7127a20744a78817062649cc21483b90136159c3105273903a49cc3fa528b909e01b403887ed0c6e4a3431d864713ee2084945528d909e01b403887ed0c6e1f2c31c8f2b0bc6005400880130bce25cc94689d723de278c9488969094e1bec94989a119924092949c67b005e00540098011006640944988b6f0db208dc12089cb05320e24942529193c60054009801125221d5c3bf897ea5231f2c3e4806d002a004c00886ed0dd608dc24e84b9012e15a42b1862102d60cf47d98978a51b47bc3f087db0e2a1cbc4f180150022004c4b4867b13ae129c37b87ed0652252494689f70c8e22ec2c785910c8e19ec25389c11376009477f9291128a26bc7a986712176200440281c90ec60bfc5a25291938226ec0128cc91c5e177c947c6d90226431a946c06f00da4a2c32e865f01363cc42008a2b1fd54a2e3e5801500e22e3466b88170f1e1e34292809b251306dc31051ef8f9247ba5f9cbf30b4d4a1e073927988f211c459b503f987649e2427c0110026005481f89850f96213c4ed858506521f240378071250e26844cd8e4317c2169c669888b13ee4a244f184770cf619f44bd89e712fe1c6c3c886ed0e9a1d3c37583090ac6026c16085230852197c40d52898f9200540388033239d4a1e00a8013002230ec49f833d250b33444bc52838d8a278a940c889133540fe6c689f7002a004c0089281207e25e2940c7cb109e276c2c2864706523afc4e38031005e0e2c66789af1366332441e90ff021604ec93fc1c30ce140fe6c689f70f96213c4ed85850c8e0ca475f89c700da00c401780150026004481f893d24fe4a0409d813d0fbe1fca940c7cb1fe604840da861aa4ff1f2c0e981ad24d2186a93ec6470b0a26ec0128cd3135e26cc7ab8e431992222c41e85d70cda151c47d503f8c8e16144dd802519a640fc7ab509da13a27aa93dc5650c3d49ce0368015002600447f5835b24d649cc4b95279939e0cf449f52778c661fca93ac0150026004408a837f119a22446cd90ff0b1a008c6c5893ca4e73fac51589d3080e0f2419481d11e2f045478b52718362205a935c81d006200bc008926b1fe649be09d92698366074a7fdc38b24d20fe41f886250c5210f403c80330022005401780311ff6276c4e987c9239e1f9c4f185e913ae11dc2c285a7123e2f8467889f724d63fcc32f926d83a604ea935c94f102e0c4c21581bb036204ea934ca2b0fee10f45a4526784821a148ed8380a4cb03fc1b6526387920dc2930c5dd1ccf399c36c4439848204542538703009635f44988935186e21fc4678271025a10e41c1525f8e5a13fa92ec45f0aba12fa92dc4ab095a2c7a92cc3f707f201e25cec7f50fe60fdc1fc8b9c99cb1fd43f986bf0326339220fc3f3083d495e927837ea4ab161c69d525388ae12fa928c6452049493e48988c6a49b0c742224fd9862e3f62925c11514fd491e24e84a7248d2d661bf8b59118d49262038aba9caf0cac72b524789f62b2a922c3c105c60f1a0e6c3e5039a1112921c37f245e104442d52418f820d4291fc681065e222a59ac20916693c8e34b8f22a47b1a041978912a47700fc5a19232a4732cbc444837f06fa1a140868111164148de1a98bf30b5148d634c869b12fd48ce2a9923183562c72917c37f05f60e02916c58f093e1772915c0d906620d4a914c3e1117a25441ac835101c203643e0832f0d661d843b1846d166d30fe2e385c9032630fa913c05309f5489635d8540a447006400d8042a4431c8c5f446558caa329290fc77f0dd948762c78b54a43726846365219806200d42e6521785ca)) (q (ReplayFast.packedGroup 6 0x2614915837d088608dc18b82931292098c120812f13ce039401192bf127a389c31d86411de627da915c011002600547dc898510ee260c202841313ee389c31d9181903e205a7dcc0150026004443b89830faa26544218993107a262c63b81d106560f847dc83511bb235ec207841103a227044dd80251c4e19dc2a4918090ef0cac00a8013002221dc4c292d92456008a96cc3e125b148ae96e8411081e0044009801510ee26141f092d30bc6275c91592d4a5c319148a9522b822a0cac4e089bb004a22f44648cc924560d441c0922d03b62d548bb8b1d0946409296ec0110026005443b89851e2f0f840e8832b1e2d387e3f392dd0fc521de0e880150026004408a887700464afc49e858d0c7a387a43bc11503a20394094887717de34f296fc3dd24754b76397838e97e303945f88d3ca5b70f8419592d981ca4b5e1a988bd25ab268466852d380da00d401880710b9248642cb8636a3f7083c38491faa5a3094c37a52cf8ee6216a966c68f0d891096212837f259706a440252c981660542963c7d5258b383c2ee52c3806a00cc960c7250d8d4afe01a80310c4a4af62cb85ca91b320dc46c52bb893e2c7a95cc67b117549d64e9841d0666191c93a450b8896142a95ace2507814ab64678380a5531bcc4f352a79a6625a289fc649227d4a0e08c85daa4fb197c30c52399c4a0dc28f8c889131143f65b890329e07102c87e442188423c0a8f7c52f1bf5474e8e4844102f237728e4c17d1bb940fe00a8013002219f433d897f0f22279a806c20922513fae209876b100d3cf61d882c09d3b109458e49eb8f3a026a427c0df06a50be610883dd06a10a3e17c89f70022004c00a884f127e0a3c4ed833d12f20ca493e484f8022004c00a884f13061f544c482f923a627da147c015002600444278983051e26143ea898917c20be47f589f6851f1fb417c828f109e209217cce9d1316309417c477b857a1d3a17cc28f0022004c00a881f130a334481f428f9d3a0a3c4fb898b0022004c00a898905f226148f789e313d6205440981bf0f921dec32e809b06161d3c813477b8022004c00a83290f9624f4806858d2562276a17cc9eb051e27dc40a840506522cbc1be823706fe3314409863b002a004c00887c9138226ec012811702320be42eb849d0dea25a4123824524b50be63e580350062005400980110b1a161449e80230c4a172a147c7c9006a00cc94182f913d6005400980111d3a26245978f3d17c2264467e898b184a0ca44e089bb255a104c1bf837d051e0cf44e98ccf164e31640d48fbb163a20e44bb877b00464aa461d89848ef72cbc7dd837d137600540098025002247244a4824104721dec89491f0a39327044dd8015002600940088719070e25a44b98245225248e2147c9eb05f200540098011109e25e41c892a7051e1cc438c89db13ae25a423b87b90ae2133436991c8a55b0054008801313d61f2417c8e9d13122cbc95a86ed12d226544218329005e00cc209837d0482272c14b8317088610fc1e492b9070e4ab44bc52b9802a004c00892b783a225ca95ac32925693cf600a80130022213c4c183290f921bdc79e89e30df2279c37692b5846e4ace209837c93d73a744f589f70ed632728e4cb2f17c20ca4209837f0baa201a4f5c76b002a004c008884f13060ca43e489c1137600d401280330f0e1e3c3c6878112d2026c4f58683032e1b144f186f90fa6262c4c8898916de2cbc36b86d52392205c2028f85048e0dfc08b925aa393005400980110cbe472449e52b197de244c35285a69d3b00540098011109e37f63ea898285f30054009801105f225e474e80231bfa27dc953c0150026004442789830faa262c4c48c2517c233444c28feba552333a6fec2f925624a9c7f5803100220054009884f130601b4017878d102618ec32e9269127a16343ea8e27131237f44e352b18062004400a8013109e260c0178815102e1e3c3c6863b013606cc0de813b255f389c4b94e9d802a004c00882f912f23a741e492ad87c21fd44c252ab837e06e41e14feb81363cc47f552a788523faa74ec0130022005417c8979109e260c1948e9d241625ca74ec0130022005417c89791d3a4a9c4fb5271a4d249c40e952a7802a004c008884f13060ca40368031005e1f544c48995165e331442192a70276042c87f863b102e10141bf52a7838611042029269102d4a860368031005e3caa74ec0150026004442789830652482c4e38015002600444278983065200c401784130faa26244ca8b2f10860dfc2208a2b8216070c09d42f980de01b419e8a2b13a60f249508e9d13ee100495392a913b600540098011109e260c19489c1137600943ea898b131226545f788d317c22cbc4218f590742200c62c903306fe110421f81a505f2078c05c8173059a448a954c7cb006a00c400a80130022172c312864112794a9e00a80130022213c4c189d3005e00cc66789af136a23246318843206610fc11b83170526252413287d8a54b0744937c4411d92238274ed2a1002a004c0088a2b07920cf44e983290f9627044dd8031005e00940388e9d102e204c3c3878f0f1a1e044b4809b13d614940cb81b1037606dc310813b127a25cc2c6811506fe231c46688d311220e841d185dd05560aa40a7925a9d3b4a840368031005e00447f98e9d24de271a951c78f0f1a) (q (ReplayFast.packedGroup 6 0x1f544c58c77136243d44c48b2f25de264c41e8bef002200540098261127e27044dd8025163a444c5a18009047247bc1be8381094619b2515c585006200bc3228f47145643fa4d8c3dd1361226e03085eb13b60054009801113061f544ca8843132620f44c48cc5165e0cac4e58d83081e3eac1be843f048e226a6c1c9cb06560054009801113061f544c58c7700c2276c87a85eb13122cbc97789951086264c41e8cc51eb60dfc1be81171f12360c0ed824506a2226e4f383e1130a226c31d8ef2913716142eb849d1135360e2c287d5131233144e089bb004a444c32285d724b612a46c182489f130f741a882d385a610fa7adc0610bd613041958015002600444c187d51316276c2c28989165e4bbc4c9883d198a098449f89c1137600940aa811706f6128c2eb849d113625a492d86871225226e01a802f0e3e431427c4859849e1bca251c4050faa26445b7898b17de0a3c4e089bb00de005400980110c7618f42ea9177127a37ec25189e7103627ac3ce879102ce0b0c1e344a3937600942518687089a2d52251cf890db9055619587d5131631dc87a858513122cbc9778995198a2fbc4e089bb004a0e0487f85dd0c7a45dc3228c5510be055447c84a31bf6112459084ae8947037c42c4061802a004c00889830faa262459792ef198a21dc4e3832b138226ec2f289d704ca103c25180610012164408b83810bb6177432284a71136217a030c7d5132a210c4c9883d131631dc4e089bb00c245dc58e85750cd901862d189c1137621b482592e11eb60182825c1cf086e412a030c86d0b46270400a8013004a004403080eb06a60f841ee898516864afc2bb893d0c7a19d2030c06107be4932251c011002a004c132840f13061f544c48b2f25de264c41e8cc510ee271c1a489c1137600c4017825b072245248bb8b1d09464b8451585dea2930d2412d8391002200540098261127e099420285a313061f544c9883d10ee271c147806f00da00c4017886d24e6042c8a4813b03a606b41e090c32543100c31e92bf127949ce00880150026099420289830faa26246628b2f065626ec0128381245a090411c89e716aa16442ed863b24d71e1c40d51498faa262c63b8011002a004c130893f10ee271c195828f00da00c4017810b022e04ec07581d3035a0d4c1e483c084cb0054009801113061f544ca884313122cbc43b89c706560d240368031005e0dfc08582cf04ca096c1c8813b207f070c0e981b1109b06b497342cf87be073c937426586561f544c48b2f06fe045c1be85a325de264c41e8cc5138226ec00a8013004a004413283e107ba261495f893d0b1a18f485d85d71686214c251849f163a090c417426586561f544c48b2f06fe045c1be92ef132a210c4c88cfd131631dc43b89c113760d4c132843e84c321dc4e3832b138226ec00a80130022101c1e5826100460b3c2f385e51306275c3ea926f131626444c48995039e072c63b8cfd165e210c685835320660dfc21f80b104ba09961328fab01d621ac438885b109a01348c242cf802200540098261004640dc1678982a06f21dc4e3806d006200bc00892d3103a49c49784261880e21dc4e3832b006200bc00a80130022168c2c2826125420b3c4f7838d129240dc4c28f0724e6042c9758d64a06f098416789ef069201bc036839707f620743fa42cf869201bc036839707f60f2c2038877138e00c401787d524de26240e18b2f25d204f2130c06d072e0f2c43b89c706560054009801104c21f544f785e913ae0b3c4638bef184a31dc87a8d0b06a6037c636898524d60e344a48dfb08e611ac8a442cf90ee271c13087d513de17a44eb83cb080e0e5c195806d006a00540098011006640cc1bf8237022e0b3c4c2926b0fc20e344a4824113ce33744f18beb207e19e437642cf8b0a0f2c4e089bb004a31b44d0899b134e390c45e888b178e210c8e98dfb1a16079c1d0847308d60b3c59b4261880e21dc4e38015002600444c5899113122fbc6128c7719fa2cbc9779033261e17a44eb826118da2612130c3cb1a16076c195835301be43d4036839710ee271c4e089bb002a004c012801124d60e344a4903704c208f412f918522454c3e1e5898b18ee342c2038989165e40cc0ed823725de0cac87a8995108633142c285a3138226ec0178015002600940088033130617ac21f831705a63eac12e91131396191414b85d70e3e12b44b4530d851e01bc00983c70f020b0a973c28f002a004c00884411aca0f24973530b8e321bb2984c3c1260f207420153058cf2222a981c89504294c062a986d493d71e6c4f552ff9dc6237a97ec3270f71226e44d8248a5f70c4c21852f9861a026a97bc2bd084e0f1a939c3e1002a01c401988e1117a222c1a8867924e54bd61f08413065626bc4da92f3917a2324421835106fa09741f0843ea5e304f40908ff30376205a977c32b082204641bf5149938226ec012820b8416452287ac3df21e94b764dd802506f6076c96e4265862e08dc01780330dee099414b89caa5db196425185d6a5d7070c09e4d65880e3592974c32b051e00540098011021604840da837f0376101c973c3c1127d4b960d78120a5c71c743f452dda45a2d52915c471105d3ee620183c090ef0054009801110ee260c1a4812307260cac017803303a21f544c48993132a2cbc63788431f72) (ReplayFast.packedGroup 6 0x4c03089cf051e00c4019889b134226944d38c63107a210c3ea89ef06de0dc41c583c912e607442208671080a128a44dc061139e0a3c0188033247121de23885a680e301844e7828f006200540098011006601c4203893f06e20f241f889850fde01844e78011002a004c038828f006200cc1b7841313ee10144d089a518c620f43ea89ef071625cc0e88671094718ec410881680e301844e7828f006200540098011006601c446488cf11c226543ea84a280e30054009801100e223846318dfd00e20df403089cf051e00c400a8013002200cc1b7837107120f244a4824113ce005400980110fee2614426c823183d1fde61188de894727bc1b7837107160f246ec897286f7416c074407186fe042c03089cf051e00c40178015002600440198371079211040e1813d256d01b62c385a880c301844fb841300da01c41bd89b5108628aa1bdc06119a627da038c061094627da036c06113ee191c2098877138e0cac4e089bb006200bc012837b0fee1f544f785e70bd2276c4eb858500da231c46688c917de31dc448883d11c226bc8e990ff25da42ec7c48807021604645a1813b163a070c676406d865621dc4e3837b00c227dc038841300da00c4017837f021604ec0e181d3035a21344da884325cd2136036837b006221dc4e3802f065601844fb841306fe042c09d81d3035a070c08b837d25de1fdc3ea89ef0bce276c2c285e913ae01c4323828f138226ec00a8013004a00446788807127e3eec1e092e70792238445e8cc906a24bb42eb81db25751fde038806113ee104c43b89c7065601b4018802f13122654597884306fe042c09d81c3109a074a1bdc06113ee0054009801106f61fdc03089f70c8e104c43b89c7065600d400a8013002200cc2f385e9071a1f844ed89d71292161444d837d0482279c66e89e308ee27ac3b58807135e33867218dfa93d71bcc376849d0cf222ea44dc8cd119222444d78d330bae201c4f3849d0ed61bca3fbc06113ee104c195823706fa128e4648261935e334a038c06113ee104c43b89c7065600c40178015002600441308095037606c409d8071046e094c1be838d119e3f344c1407184c206c443b89c7005e00c40dd813b012a01844fb806f002a004c0088071064e0e341bdc98304cb1f540aac98901372f84669407184c206c443b89c7005e00c40dd813d0276065c04b806113ee104c323832b138226ec00a8013004a004404d89d702aa179c1c687df13b6252403885850ed6201c4d789b3117a2324664883d136243d41be92ed217608f45a2426180c221dc4e3806d006200bc00881d3024210c497d813d02760264182830f013605543ef8071813601c44eb415593ae01844fb841302a9026e03089f70c8e104c43b89c706560d2401780150026004401985e90bca260c1c889db0faa0a5c2c289890e3e2f845978cc512d2201c1be86d30bad01c603089f7082621dc4e380710982160404d89cb071a055613285ea81370d2412d83910fc21eea030c877138e0d24018802f002a004c0088261127e01840aa837b119a22443fb89db0946161421384290136048409e813b0bd20e343ef87e113ae094c95188130c7615a469992a88fef018443b89c70bce40da251c7f70692004400a801304c224fc030815510ee271c018802f113604f4251813a91371fdc04a8011002a004c130893f1fe606d4986881a89470a3c037806d0fbe205c25181b91f711fde1bd88cd11220d2400880150026098449f806102aa21dc4e38031005e048409e813b0bce17a43ef89db13ae205440b858513d618ec953437b8692004400a801304c224fc030815510ee271c195828f006200bc977837b027a04ec2f385e90fbe1f841c689db13ae25246708f5b0fee26141f0889b102a205c1e083bf0ada06e497c489b865627044dd8035004a00cc6c147f780da01c444d87f7080a109c214863306fa026c32e824110261e6c4f34f5b8692004400a801304c224fc0308155006221dc4e3802f06f604ec09e85e9071a252467089d70bce276c3f087df25de0cac4e089bb00de01b401a802500660f24201889b1b071014213842906fe0df404d8117048208f42a189e7163a33744f1912d17d5226e4ed8585002a004c0088815102e1dac2b6863b094627ac04d89690f324272251c06d00e2197c93b437b80c200441a4806f00da04847f981bb25d24c1c40b4155851e01bc03681d3036206b4984927080c3004400a801304c224fc43b89c706920a3c037806d006200bc4c187d51312264c4ca8b2f107a210c0308a2b080a0554011837b027a070c0e981ad0ce24a841e0437b80c2004400a801302aa008c90c89830faa26245978995108628ac202834900de01b47f992e908061fc440b415580220054009826113061f544c48b2f132a210c0308a2b113633144c58c7717de0cac4e089bb004a161487a837b070243fc2ee815522ee377406f8dfb25ba11cc96f835086f7004400a801304c224fc4c187d513122cbc4ca884300c228ac44d8993107a21dc4e38031005e042c08b837b027a128c93f4a2b90ee271c195806d006200bc1bf810b207e04f244dc877138e0cac018802f081e3eac917844302164baa030c015002600444c187d5132620f44c48cc5165e21dc4e3832b069201844ed889b04b60e445158d83081e08f41be4d838656)))) (q (q (ReplayFast.packedGroup 6 0xcbc6b4531b866a08e4959531989721baa98bc68f20d54c560a1814501860482757ccc517c227ec05680ab013a26fc2538d330bbe47843df85910b1e1dac3bb88050db2069c8638eaf0f6d4c4e36480ad014e023437b86ff24a6291a988c619149d4c3e32389fb013a26fc6e489891326318c5f0883d1ea6337c32c8c8b0ec61d843bc913f16894c3607f85c6a4a713f492984fe9eeb0fc47ba45d38f86174a689cb171a254c2655d8f091569466e8cd83a0a60f0cf41b592f987da0fbc03c52f18dee32ca975c83912ed4ba6213879910354b9e38e8beca51f2e7c66291e10bae177c3bb87bf0b1e164494751e1973e33148f052df87120e2c02a46a785b60d340328d55122625b435381e10eca1a2459f52dd8bda015427c52d3a4224b3647489b2a5871a5436250db8b26436a95fc33d24c944b647585f9242220142a881a3016605d417f885510be2c74443882f225a054419c8912a5770fcc3fa52b98b0e2c62920c951117a490435952b78e32093c376417ba17619b4338857502f62d12954c80318b200c417a8b1ca54f3ce455c52a393a60cd441752a180ca25b43b2527b8b2e49ec6924ca781ce430c6538ddc921f14344878886a4ff28dc00c801b002e25ca93bc32b257149d6195837ca4bb13fc92e84faa4e7063c081527186fa0dfc120811514ed49662758d18a1af02ac05382970fc20a4a5cec44921ad00460088b9c883f004420f523180224962911c011244533960088ce4987f004461f50f3802243ca64bc011192d024600880909ff300447fc408f8022023a021c0110085024e0088092808b004402240478022011a513c011144d3d260088f489e8300447a04b4980222d225a6c011169901e60088078a433064c0c383c2a3f7194440051938bca040a8a4c5e50279449629b85229e7b0b8c79e5113830a05aa884c64118994316341888aa13b0b84160504b86563d2e7a587d2a07f152491850378d2e1e4437a4ffb86da0dc41c4822e9f9b191c3364b3588f211c459a4fb98b2e464a377c011008a011c37b86f912d21a5c3bf86ee9cc719ec1068dfd1cc53d6e2ee85530bb5398e8638b1d04da0b5c5a14dfd847e445436b4d839ea2216a106c20d040a2cda6bfc5850b56083c676847106aa0d6419891c9105e0b744294ced84120cbc1aa4ceb822a04a25fbcceb0b5528ae2c280e51381279e8848ba293c71a5c3ca877a93b7207c40a49c18e1211dc5fb89c0939f129c4e5c58d0c7a175a329c1130ca643fa4e3c31b041a09b232cc65919490bc62c682f09383083c8fd87c1173526ee3b68802894715c427c42f18ca2176a147cb3f009a12842684263a5b21f0c69d4127882e2d12038c58d0c7a176a037c5850bb9018630c80358ada1d32019c7970cba206a018c19d033e2012017c81b0f42205a012cc2511bd004e17d8012802b07940ed835080270bc421f4011804a278c00892c31395004600a8011002600bc4b48061139e0a3c018803306e20f241208d7e805f00944f1803500664b32012c015002600440378983094601844e7802f00661f544c48995165e210c515843f062e049c4bd80250e62098c14e8237070e271a012c4a3002a004c008806f13061f544ca88431456110421f82d7132620f44e089bb004a252418c81cf039601c442f88530c8a14c43364071802a004c008806f13061f544c58bef13122cbc66284a3132a210c5158441087e0b5c093897b13ce252418c807113b6073c67685850e0e264461b806113760094425886f009e03a42d586b108e209bc11c882e99db161425189c11376009408a81c71b360e0c2ee85532249279e2518337022e0dfa4e9c3370b16244a038c06f00e201844e7828f006200cc2f28e6284c700bc0198731052d049e25180150026004403789830faa26544218a2b087e0b5c382844113122cbc4c88cfd00c2273c1478031006635fc67684750a621d8426a898504c6279c4e5836f13a60e1c1998973024e0dfa676c015002600440378983145635fc38284a30faa26544218441087e264467e8cec9aff0054009801100de260c3ea8989165e262c61284a300c2273c819893f0fde279c4c24ced839e0bc40e589c1137600946aa8b4310b622c418e8263230928ae03089cf051e00c4019926293ef074471389ef8cee15242bc49eb88d62cda251c061139e0a3c018803324c60054009801100de260c03089cf080e24fc4f38c2f130901be00a8011002601844e7828f006200cc1b7838b12e601c43ef837100de27dc251898507e249d2251c413002a00440098061139e0a3c018803306de0e2c4b98371079227aa037c071051e00c40198061139e0dbc3ef806f002a004c00884a3080a101c49f88151e62205c9518781058606e41e349eb83a21fde3fb8440894700540088013094625a403089cf051e00c4019836f07122524120838b12e604541c188c913dd128e038828f006200cc03089cf06de1f843c380150022004c1c58973022a1f7c25189eb13df23841b883c91bb127ae4648cc91afd128e2028c3080e30044009801500c2273c0388333127e279c4c2828f006200cc25189f708260dbc1b883c90fde26844d38c6310861f5422089ef03a23fea251c0110026005403089cf00e20ccc49f89e7094626124f3c28f006200cc4ebc3f106e1271e4b9889b822a0e0a251c011002a) (ReplayFast.packedGroup 6 0x384c69886e714be1a9c41d837b00d6168c99e8a531c261f1c0458089011a161c52787570c36296c7258fa28d4f1a9c51b883b06f61f1c2e38a4b0dce297c0458089011a01ac2c287d51c22262c0728bef147e169c6a08d631cde1a444418525262139be1bd8a4b1ac611a43738a5f015a029c5298e1308ee392c52386a10e2e13fa6b1c469015a029c349846114a613dc23b8a468d4f0dec3e385c70d4e292a6a0c6950d3e3502353c37b0dce297c5e5931e86f720ec3738a5f0f8e022c044808d00d61a9c34886930d2a149449c8619149e358c51b837b149603cc2e58ba717ba1f521bdc58d0d261a5449c80af0d22296c3738a5f0d1e295c04e89bf0faa38444c58bef184a25f46fd87ef0a6647241a5875f06f5366643780e89ac70224045808d0f8e20ec03586a70d221a4c2928619149e16343738a5f0d1e295c34a893914b61f54441898b1322292c4be8b6f174e172c07c8d4f865645025d3c6e714be1a3c52b8679091e291c37f84a70daa1dac5d348838b0e1b9c52f868f14ae1f2433c80ad01561f54708898b1322035c0728bef184a2dbc51f85a70fde14cc1e482dd06e21adc11487b714761dac380913b0daa11246cc46a78fda022c0448069011a294c4418d410d2e1a7c34e8a57127202bc6a791410466358c7378a4b0ec21a9a716c3d706a51a9e3738a5f1b92262c5f78ddd01ca1b9c52f8dc913162fbc3b18ddd01ce16144c88c3713f602744df86a708ee11c459a8e2d224228ea353c0e718e619e44fd809d137e1a9c3594e6f811a022c0448d4f228201a46a0869f0466358c3738a5f14a61a5c52b8dc913161a7449c883b0f8e172c0628d25149e19e42c690429ac7294c3738a5f1a821a5c52b8dc913222dbc4c58c730fda220c33c80ad0156029c035846926561acc275820f1476358c3db4d4f94a61b9c52f8d410d2e295c6e4898917c2262c5f7869d0d3e24e43f688830f8e02b4055806b1a9e392c2e5932b09d61edc3b587811e41392e34e869f1272294c3738a5f0d2e295c6e4898b17de353c61287c900d201ac525933d1c9608bc91c4e4b8dce297c6e4898b17de353c61287c91c5a080491c4e2d8dce297c6e4899116de262c6398679015a02ac0538b9b148e1cc427c8e6f0f6d353e41d87c70116022404680d7018a03e430d8a4b00da293a6a2c23b105d220e52986e714be1bdc37c8a571a8a20946a7483b8dce297c4418a471c5a1bfc382883a974f02b4055806b26561ad43db48839c96220c05680ab011602345d38a530d1e1c8c99c4ba79c962e9a372c6e714be02b405580a70dee1be43db84fd0dca295a73ac98b131223ac5f085f90e762002725c6e714be1a5c3488a5714a61be4716c88314ce1b9c52f8c058c763b5a4a9c0f30be1220e4a98c051c5a203c4418a570d2e1a3c6a048838dce297c26086f70c761b243e88e27131628dc6128c3b14861fbc37387c90152029c045806907920f847cd83c1077e28fc39a8ef7070e0314441813a9c5b254c37b86e714be02b4055808b00d21ee43c0881114b61f444c58c250fde1d5c1e48a531f3630ec5214c058dce297c6028953148e1c5c52b872314a61bdc31d87c71c5a292c2e185e51ce938b63738a5f0c7619e404e89bf0fa2262c4c8898913262fbc5b78cc5107a1d8c33686710b0a37748f78bb91bcf05e46b8d1e90af134e648b8578980b116c23486e714be1f1c33c806b180a294c99e849512a61bdc38b873109d6295c51d85c71b92262c63986b30eae083c52d8a3f0d3e03e449c4c058d6a254e05680ab0f6e202c3de46e78dce294c348868f0e4202b4055808b011a1edc3de88210f3d1b9e716843d0cf2022c044808d00d61a8c3738de714ae254c2f18ee7148e035c80284a70d3e1a7449c80f9228230143978f191475301605680ab0f6e1dac3c086d51e5a299a4a9cde70d4602b4053806b14964cf46028a470e5a254a602cc0514b6265c6b84c05980a38b43ed80ad01561ee46f38a57087a1e043a28a671a723572696c5851ddd30166f38a570dce38b433c8c050b0a129c725876b0f023b6c3238a668dcf1a8c716806b1a5a178c523932b0df61b9c52b4d2d8dee1a8c05680a700d64cf43738a570df6254c52346e78dee1a8c71680ab014e1a6c72586e70dca34b451d90d70fbe0a6a4a9c95308c213e2796c6471dd93b9e3e385e32656172a084c5e90bc60422716c7c7087a38b452585c3266202b4055808b011a20847738a530d1e1a4435a93389dcf4cc44118a630f8e10f47168a4b0b86116c03586a3092a1cb4773806b0f8e10f47168a4b0b86116c3518f2d092938b699880ad014e01ac2d1933b14a64cf4410925f14ce291c323933f1c594d060e88ea8a67f294c6f3c6970e2a379a99ec45b093134e63e38d38a6771a443479331015a02ac045808d10421c8499cc79f0f6d4cde0b4861ea66b096414b53339c5e38f2998d33114ce1f8c33c80ad0156307c52b87b90ed6104c6f4c95d1bd14cc63f1843d0e42294c6a6932f8fe6298a6a6c0ad01561d5c6a6532d8f02296a995c45b09294ca6639892ca1af01a479b823321ad4c9e15087f29aaf02b40558d56a64b0ccc89753239226231c5b150638b1a418c60c5321819e2daa98fc0a9014e022c044808d0b0a384406b813d021604842ed8071019e032c31d861b149d4c767738a629ad3)) (q (ReplayFast.packedGroup 6 0x2a46a6932e815301a4054882114cd220e0f7822e80d302a453389f7103e01a21f5c8d907d501a652f8d5714c633dc3ec898b1e6a01a2086c5e50b8d01a64fb87630ec21d5c52d837b1aa63c4452f8cf70fb2262c0868c250f421d3c35180690fde30ec1e48a43057e0cf41178370821b30945f7810d146e27ec04e808b011226fc04680d701fe03c45258f9b0b5201b46aa90df1106293a79acc2517de31cc0868a371aae298c6a98cf70e321cc41c38a57148e19ec3f78c3b0792290c95f8a4b173611dc10085ad1b6b035c1b94d5794c6022c044808d22820f8467b8c2b14bd354e0548a67015a02ac3ab932d0f6d33de52f80a914ce1bdc37c8d53263a295a4fbc9f71aad2c3607f837085430e1c2f280ff1f9d04360868a570152299c5868a631aae208452f86f90fa2265442182a114861ab6203917485430a840548a67161a298c356810d14ae355c4108a5f0df21d5c52d837b1b6a28fc67b8ed09b6b298c1f0904a9aaf298c6a6c0a91a9a299a698c4ad24a133de0458089011a165c79a8a4f0c7a335c7138a5e8d5b02a45338cf70f020a841bd808b00d20234035874f0e9a1ab451f8d310a4600847fb833d058134c61bd85971a611ab60548a67161a298c6a6882114be1ab43e889951086262c61287610ec6074404e89bf041e0f847de8d569b2f110422282f30639355e220844516860bcc458831c99ef36d4586c0a914ce207c4fbc6a3264d0a8635189f7054202a45338dd713ef02a45338a6313ee20846a649f79496043452b809d137e297c6e4898b13262fbc612883d0ec61d847cd8b43122e27dc281c4771bf504360868a470152299c05680ab0f0e1c5c3db446d86560e02033c0671a4904360548a67015a02ac3c3810d161a28ea086c46d19ee02a45338d9714be1f644c98c6f132230dc4c58c2517de31cc0e8881f14c61e1c086804b138e04bc137820f147e140c5258c3b0eae290c52d833d21ae2d5a281c9fb013a26fc071850299ef02a46ab8a6688db02a453387051b2e297a086c0a914ce0dec11b810d0dee33da086d31f148e08dc1bd93310dea1bb424e87190e2a28ec52f8239047a012c3eb8991132633f463784d309a215d423690cf13f602744df8111021a2c7a998c0a90f0e299a98fc37b0152299c11b8cdb8f0e336a17dc77910060bec64e4ee19dc21f42989c32b16c54c4600f8102a61f3a0c40151538bce467216bc2d705ba1112778c5310ced39363259152993b19ec36b436183da08ba054c36114763bc44ae8a570152297c64e887c92bb104c33d86fd0482257436b40a9815202b40558e4c9de302a41b08a3b19a626bc631887d14be208c7784de99bca412a054c3611476104c3fe80ad0156298c3ab8a5b261e1edc3dc86f7104a1f6c38a87dd0e5a295c523867b048237a43bb877904c2104c4fd80a9014e02744df88c91c5e4acc1c186d9066a0cdc08584a1028620bc51b811110bd37a638a8de914ad4c3e3b5877f1006295c4d7867b0dfa4cca1b0c0ad01560d843b5826514be1cbc3db49398b3e167449c40678112019c987801d057e05aa987c08b00d224e40b482c086c30d847828a5e86c3104c401872f082602ac053808b135e23246648647262228fc1c4829d0536086c12c930f06c2292a988c8c90156029c195927516c608dc51b838d05354c3e74d8a371f4e2d8a1b0ccc90e5e02a40538585261e366c2eb85db147e28dc24e810b17da0e24791836102754c3e46488bd0156029c1959275046e0a5c14d8201071a390451b525f9992098291cc0c70f9947a63238b631b2640925a0cb41063944862c686511a65435e046806b0b2e166c2cc8523172624e2802c805034e176a800c5851d853e6e1f287ee9e4311cc2d34f1981ae384277bd2f5199d3bd611b92749807300c6fd4ee796421b62769ced30bf13a76958847c9d2b129c94788fc9cdf10347c74e5b8b3a1f32725c5572001312e6628be118952d9e2cf8b669c2727ec04e84151d39373e11183709b3f10543bc88029ac7333c6afc9af1c8641ac2d34d5b992a01b2441c521110535061bd861b0f9a0cf477a4d318a42367a674c3e3087d2f5e2098b62974f148430c488383b224e241dc3331b7107260e486708dcf118425f466785ae10fa1bdc6e714be199c1bd8a63054209946eb8a668d4f10146ec44c78c4a131a333c37b14c61a3c34886670d4d209e4c887d48d4f02b4055808b011a1edc3de881f0f3d199e3738a5f0d1e295c3488a5b06f6298c33c80ad01561bdc3e8899116de1c8c52384a70daa1abc3b58d5f14cd0dee1bd86a70cce01ac03387ed0c711a9e364868f104d199e1bd84c70dce297c333808d00d6295c3538a530d221a4c34a89391d4e290c41d8a470dfe3b7241dc08d14ae1a9c5298693097e02b4053848f0e4613e2353c6e714be4c3c6e48a671316309435346e582d20f12353c37b0fda373c6a6437b86f61f1c035883b1496170c4418a5326561b943738a5f17ae01ac3e3837b1076292c2e188832656294c22d84690d4e19e40458089011a1acc3ab8a5b0d2e1a7c49c80f92282356c1078e9491071f1c2e186e714be1a3c52b8e5b0fa226445b78ba690771a9c06b837b10761b9c52f87c701160224046806b11061a3c348869314ae149430c8a4f262633a4036488386f6168c35380d70dce297c0358a53267a) (q (ReplayFast.packedGroup 6 0x4dfe3a9874d061a0b029bec0670032005c00d893ea6ef1d349bb8750a6f7101c75d53798f021d343a8881526ef1a7c9bac30b05814dce033862924621fd29b8c19106d94dbe0338f5f19c94db612087030db146963e487c7037a46929b5c56308ba148a9b4c0210a3a0b0a9b3c71d0dd94d961a2834312f14d8e3ce881aa0d706d483553618e1a1bb29afc7110dd94d760b083c4a6b70adc3a7507b8eda2a8a44bd07b01d1224e44b8892a6b311ac6ef52c98c0217e40d292c8a6af1e34409535586421ee29a9c67d16314d4619991f0a69f33844d0534d837603529a5c6471aba16144d789ad1366390c6648c25107a37ec6ee85d70fde3f3423c817d095a1d8c6b853498f664d1e2ad917ca68b045453553438236023a99fc2df064d02fe05f8150a663093414c52b7922626b440452a385d20efa92dcca3199d34a63b6895c8aa32f844738805100217e417f85511a5148d629084b8a4671d5c54f52238eae2a8a882c333152d43ce29c8524a1ab2ac41078a82a18f06ec215509d8c4218640c3816aa0db01cc31c506b819605aa834ca6b0d5a2a5a82cc067002e488a82bc20f1ce540fe568901f9542098c53b4b398b12082459c4fd385720efa79ec3ff0c4218640c3853f0c713c962388eba9b6f03946db4f1f831e100a786c58511761f1425684ab119e3aea77dc30b0e9d3b36195811501ca07445b18da102513ae65498ac90fd629f274fc0670032006c00b89849d3713ec27e853b0931393623484fa9c930c44035c06700d5288e37e8a229c271efc83448fb8b0a23ea6fac32b1be918d6033818300f118c631880750c69380e2c68efa9bbf1f04951420d8056083259ac02b1669362601f925a9a8700f48634bc18dfe3bba5d6c9e521a92e5e22790589637114c8364a678ada4052357c6830d5d298e3c592b694bf029481f4a5b807e48ca52bc69b203d294e34f8f2494971a4c82b4a4786124412521c1fb1e7928fe0f7909c932f1a5c91a44c780ce006400b801b12d110f65d6837b80ce005c00d8019144d023607980d48117019c5cb406b803243ca034cad722562c0a033c067148e01a4529872300d6297c3ea898b17de10f42638a4a811321fc494406b80d6265c531406b811a022c044806b228201a4529837b07c21afc1008a3b963639ca51bc4690d8d26fe63b8d0a887b01a45298067148e0dec584406b80d626fc525406b887a01a4529837b0d7a01ac52f89fb8faa262c5f7893988d237ea21ec06914a6019c3918a4680d701a45298067148e10f45e087271496161403589ab146e4cc411189391c06131a035c38b146e07440348a5300ce291c5e08a4b0e4e10f41bd84c717de1afc4a1822300d526fe0348a5300ce291c247837b0e461af2263c06914a60dec056d06b1bf502ae00e82231e8101ae49c867080cf019c52f837b00d2294c39086bf0402131c531808b0112023451f89af117a01ac8a080a787c239ca035ca431496019c52f80a7147628fc4d78e2f1c8626b44df80ab015a01a452987210f6e1dac4fd84690b4e01ac3df8e3d14ad290e0338a5f014e28ec51f89af10f23a6c51b81d1009602a24dfca3f137e26b251fc06714be39244108a67015602b40348a530e4236224dfc06714be131c5318c2519a228fc0538a3b0e0601ac52b480d8972027612986f080d7131c531806914a63c7c52d875f0eba019c52f8e491042299c6128cd1015602b439087b70ed602744df87ef07ca2d0c4068a3703a201ac43a887917c225144018e4d1c2520360338a5f098e298c6128cd1147e30ec521833d0fde0f245f789fb08d23a6c1c58a4b1b560db2035c09d137e131c531806914a63c7c52d875f0eba20dc438806714be28fc0538a3b06f61c8435f822313f61304045806b009604bc09680b101da168c1298fd30925019e26387cf015a02ac0338a67104a1ee43de876b0dee340466f406780d2294c05680ab1a861f444c8898916de331475c87b70e1a295c2538ddf101a019c36c4ddf9a861f444c88b6f00d2294c05580ad1d721edc3928a3b0e1a090452b406780d2294c05580ad0f6e1c3452b89fb09820dec0458089011a01ac3df86831a66296c31d863d162e1d3c5278067092524ce4998b1c9a8702b405586f70dfe350a406c4c714c602b405587d1131626446128b6f1876290c40687b91e1a1dac6ef44c793f611a40348a531d9a297c99f8a671bae3a7c263900114954cfe0348a531d9a099452f533b86861f3299cccd1228136060e58d809907320c7e64e4980d23922998c06914a60dec35f532f8fde19c416e803102f54cb65f78dfaa64f1afc100904a9d5f1d745a24d41998617b24fdc9fb00d2294c1bd86bc93f701a452989fb0e42297a49cc08b0112023431d863d149e24e46a049fb80d2294c3868a57094e1bdc0348a5306f61c9451d8eaf0d8a08043ec824113f626fc4c88989186e2dbc5978cc50db21b6c3df87c10d061a1c72591150efa499c4b84eaf80d2294c32387d9132226245b78eaea63f177c5db8c8aa63b00740814c39809630e472052bf9abe337a956c5a10f9935be3948f34814f01a452987290156029c6b750d781fe3f3e1c3836e962b12e458a4d6f845235ba79ac5e71aaf0e343f44d53882649d26a6c2d905aa09b267bc1f704a527de2e98d9a91b34ab44b140a9822a04b2034c069087a) (ReplayFast.packedGroup 6 0x32c2a56c6f5295707dc3e64dc79b8e52a604c809708552fde5fb87d0a94f1a0c36b54a595662a848d68a76a9472b4c3418ad0a913161455654658cba1872a2bc63b2931371e04c834328ae49ec1dd8dc70d2a1aec392870d28c9371ea2b927b075e1fe42cb8021080a11a437b94890e5a1c5424a80770a6e14ec52994530c3218ec6e38201290a528c49189511c5e1acca4e4dc78b2e18642b6863b14a649ec1d787f90686371aa51c9af100952864a88e2f293e52726e3c71512461cbc3968099080a1bdc19387b90fba0daca428805135e2544717949d293e2b2457d8dc715e9527e491949aa93b2ba45738ac1094e1abaa4dc6b30eae2a8ca4bc20f151d5226a2b927b075e1fe420286f72912525c31d856514a65266a428d872929525ea2b927b075e52242cb86f70c32147ca4b548fa90a523ca4a54978ff21014a429133292b2be4a49caeb29231d5c57f548f92461f4c4c5898918e62f84359948d100545568aa8af8a91b2ba43b68ae6a91349ec0b08597012e0084a298511092a13ac277873100f2074c2e38e5f262a468410f9306a8af026404b948928ae10c2a45cb011d862b62a2bc7230cba1e34a2b548980420ffca299468a8fb51f455454878fa22baaa39d47315e952168018b02a8a719743c69452a9072f64576548197b22bbaa3fcaf3151a51ec573547d96022a54577947b841e2f62a3cc75715d551de1939475904a1ee2a39ce6115e551c61208eeca8df0e241b5546d95da2bd45498aa7114f0cac453546b8c8e2c0a491c92315d21a0c57354698132519e04b8430a8cb095c0ff54639bf62b62a30c69b0f99517e1b58371070e0412a2ec67d17b1516e30e83af0ff15166195917ea8af1aec34a83430042124c29b853b0c3a15bc1dd84bb0dc607faa2ac8c713161f449898a7aa8a718642cb8499092e14ec26d856ea8a30fd403c544f89ca513629d8492a89705840c783c4a89335f4074544796420df2a22c079288714643a6535da5f24d720dac1bb036a0f1aa20c30f086150fe0da80cb024124162538585099a24144474ba98df22ea464e4ba78b3a2e9a8eac41923a950f611f943b8ee21b5aa05c01928152ce623b8c7317de1d645cd8b530b5a2ce42d349d7867a275a4fbc92d118e27daa1cc59724f6248430f5437a7da0dc28b6c5cb01ae45b2a1ac7b90f660c0416f8725064d4cc610d9330a8670ad43a9543186762222a17c791103550b63e6833f0682011aa15c7c906dd50a611487130d7d509e1128372a0cb052c8325425861e094aa11c81f27b950866aa941f91020542a0ec78f13b5506e24486930d7950660e883e11b2d505e2e48fe70205505656b8f879f0e2b3a985c787261550361f08440a8135024a0654139c921bc2a08c69b0dea1e243c58018a81f1afc577540d837e15b4189940b802e006c4c054098ada06fc1898018a80f1d5c57354058a424dfaa01c797103550065608ac927ff1d5c5624c7180961f64638812aa7fb012c5d553fb8aba12e29fcc22306dd4fde02c85eb02814fd63c293f386461eda9f8cc850ce54fbe0fb81f1052d4fb61a0833f13014fae2c288baa7d31d443a681fd05814b3e3ba92cea3e747bc8f94bc18eda1a0c5e052c58b0a4b143e84e618c8e351c3f787d51312264c5f0883d1cc2322a9f3c7af05d54f962c38e109127224c30d53db8b2e3494449c61902c2146403c421587c2004c21f83511f120974124889304291b3e20986cf27b54f8e464888b0d0a3aea9f0c59d0b3e25a263dcc7b06a13f0e1f98fc2a7bf178c3968b46a7bb1fd43f9862d24614f6e74488029ddb1db47768d8ea10f1bb484386f0a7b3101c1d042bb857600629ebc40723894f5619983a0a7a71f2c10f83f706e14f4637a86ed0e2212e29e7c989165e49d29e0d3cf07ee0fe49e053cf8f960dc42db87f8a79b0f140db816ca7971f1c36284910b6a4f263fc93c787ea4f161f98078a78714145a253c18f8e325a9dfc81f277b375c9ddc7f527730fcc7a4466786d6397c1b842d985ba199a169c2d905a54ede4d688d31eb14ed60b68079036e0fcc9d9c2b3077d4ec61dd9374a75f1e0c3c28016a75b4eb434e869f12914eb63a68753061a1e0c8b553ab81e604329d4d3a915161c0457353a98df21c1c54652df95da1c1c549406780ce4b7a983c067260d4b7603392dc8023019c008441f80ce107a918c067246133960338ce4987f019c61f4c9780ce325a00cc0670031005e03380168037019c00d4f4980ce3d225a4c06716910156033805480af019c02b4b8f80ce2e3a03cc06700f14e9e2c28bc8a74b1c5c3c484b50de54e8e033806b002e006c00c80470de54e863c38cdb0dd612d4045539f80ce189c3118078a73b1f2c2cc859b06de086c021539b81fe062c0c692650f96171a9c9c0ff27250526429814910bd4e661748232a72f1a4c34a8982a2d3019c00d9168933b019c32e865f133922365aa888d16854e565cf8b2f26da1f041c052f980ce4be29c9d26506de4e46174819308014e3e33690c31ae12df63e487c716fa1a4c4a4538d9fae0dea9c5c0670b3a01e45a485150c3145ae033801b22d54e260c3906a9f8b06fc7e24957894a15d426948a784821bf433d820f0d6625344ab8b2f114e230c1be826d086a0d429c3c7c90de23fc41888252a70b377c42953838c46187a9c0c6471d7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c00d863b080a54dcaa154bb842a28bc35a8dc7174e1c8c64d4fdf8b3e3f7c00b4d13836e023c2cf861a993754b464d8492945f52ec6e38215145e536468984329b0f361c8b44d139b8e085451794d92976165c594801b002e252c0458047206e131c33d840508d254ec408880f2a0a344c275945b2a8b1cb44c1545b8036005c37b8bd90fa2265442187b90e620c5c4a4820f22824c348a289729a27344ca2d8494aa77165c30c861b1aea53bca5754bb9b8e085451794d90b2e0c4c5bf8d1309d6139c2e394ef1a4a52ec216551b95d62a943598c7328a928be1ff94b916fe28bca80861914ce15b499e945b80ee4dda517c3ff145e006c30f84990f8e326e03b937e96ff0c4c8189376842b371c64d86bb2a362dfca9d82150fe61fe41f983f500f214dca2d880f0861085664d8b7f0d6a08542cb9509287155064c0863b2a81085664d87211b8e326c35d8b7f2a760852aa1c9831b0e2602aa0c8051a02260aa9fcb672a7b53ac30c42158dee1a8c35d82152a3610c2a9dc09906160c14a718921266e187c04883af02c2121ca935539802e159499bc59f266d2f064c0802312fe25ec5e08968842b546c2348427042a1974a9bc99d0036005ca9ad00100450856213951b080a11a45b394eb2a06186430e801b1d3e45a42c187cb075e008c4bf87d1131626244ca8bf718ee2cbc42180d706e2450419583e124ea25f400a8214aa670d047324bbd95f22b1c5798a9114f61a0c3b684a71779240e5808acb152a2bdc53f84a7120631d28d3cac5151e2bc48d38a78aa632bec57a8f0915252f062c28bc0a6132acc9848a82aa5f2aec19994c0aa5b14dc22c8492aa5748046fd4b7f96fe10b2a94cab7154a0cb41d1552785d601e2a92d11f14f9469e25391a6aa472c0457c8ac715e626ec2538e330d5d4a4e8a889c496ff4a4c408951b0cba54144078b7eaa4352246cd8a6caa3f160c2ce859f2a3b008c7618982aa37025c49094b8aa33459c4c54dbd865a36f2a76cad915762bf457b8aa916020cb4a6ec683274d52de0928abaa8830f2c9054c21984234ba5e2cbc513a14a4e6e392930b3a167ca71808f08554a4e30d8619036e4a4c4904c9ba9da165ca5b8dc7287205a4a7586190c760ebc3fc81610776536420284692a3210c497d9441060a024422b848508b601e417594dd0dea080437b872f290a248c4028c9b298d546621395032a2f006ca7c54eb9242116404954b7a9da53642cb94b728721fcca7791d709d635d4a758618a1ab435454b507ba0f62a8226dc4db2a2154565588aef14ea535ea6b8cceaa27501c578551188ae12e2a5bd4b70859543e57d876d15e953f6a8287b90fb62092a5bd4ed1b8e50e40db94b70cba2044407950516a253f2a86c38706d95416273853b0b0152dea769439036e53bc2cb86190a6e1164a5b54f18f5e1cc411883fd05d553b6a7683ff2a0a516c3f9880f29e252e4218550b95de2bf433e947caa0b371ca7694f12a0a0ffc39684970b3a116c30f950987721f32a82d505080a1bdca2b83ff16ce18642ce9507a04e2612a82c3ff2972540ca7e54f1a9da0ffc6e394e30c3e05a41dc94f1012153fe4648d6ca9e3116c3e654ed87fe52e46e394ed29fe10cc1ff94b92a0628bca78861ca9ff0ffca5c843307fe540c51794feaa07197430c95018b3a167c04954ffa8ca53f600d94fb802e53e68138e9ea9ef1d5c4a54a2f8036005c5178498a9eb129c9f554f3a2261fe2a78c80f0fe553b61ff8dc729c653b430c54ef818a52caa76c305062653443dc94eb901e10b2a71c59d0b3e0242a69cab9154e277c54954d189ce14ec24d54cd97b2531aa47c07500ee10027f7c4db08ae125a6e3cdc7291e536400c94d1299a534c7f754cd8d2a1aeca664fefa9a2371ca4794d90032109ca1c83af0ff2165c49086190c760d0c1828313080a11a4a7194611fde1bdc39794e4a9d30f8454f54e5a8da400c40294c7135e2544a4f4fef80423fbca7254e7843e0baaa72c72d0f7214ec24a4fef8fba3fbaa71d4d1291e50e41d787f90b2e371c490861929b2006421394e1880a5372a6fc21905d5537637b9456a9a3371ca4794d900320c2c189859729a21a5424784910e9e248430c8019085a0c14189880f29b716043dc54d9837e06dc69254d7a1460e72a6ad49115f15346a6894d38d3e3beaa68c095291e165c010801d287205aca598075296f52bc24a548f9b8e0084a5b948f0d2a1aeca66801902ce06fc30e89210a32533e3918492a99b0d0c18794cb857207faa64c42708520062a47d4b71b8e0084234849907fe125c03b84db291e1cb40df8019084e0ae4045834329923284a6581ff0e6208d2a65c7c70ff20ebc30f54c98dee10145299456a91f294c1a1840528b6187430c816707761f1c00c808b0626109c0ff8a5704021cb4a4754c795162b9c57489bb1c663c22a5ec87d152952de6e394b70e4652f2a62c1250fb22adaa61d17f14d13bee1898efaa9832a5457b917f160152f66e394b709ce008424c83ff297201d4a5e842ca97f1d5c57e548f8dee523aa5ec01d02d6187400c94bb860a0c4c40787b8a96f008424b84930d2a1aec03a8537296e52e60df81b70c3952de00e8019011605ac185861f0f9607faa5acab10eae2ad2a59c18302d552c60928ab89b672bdc6d98acaa95f13ac2e34cb1865a) (ReplayFast.packedGroup 6 0x2a9c9898a7caaef1bdc14887d91316309435a87cd19a24d925dac2152aea0a44313842903a6109c9cf86250b8210cc29f840508d21254277957705d20b843988bb5067a0db41e28395287e4522abbc429084e10145338bb49fab19743cb8fd4976b1bdc38b873128da0e440a29577056e2ed43c087510a3e55ee00b9141098e45aca2c8982aaef55dc55295799e2e29eaabbc7d1131631cca4f8ae71516516454f4a67867a299aabac2152a9f557468b52bb8776188292cd2bb16910eae1db83ab05d510ce2dd9258852310b4aa784330d6a0854aaf87210521557e30388110e99530e55b8c6d15490a4610a954f17ce10cc35a8efb2abe123c2e085bb0c4a55d4abb84050dee10ac86394c3036204f4148813eaaef553c21986b51df6101437b805929860e448638140aaeb0854aa78be72abe10cc2cb86b51df655c42154be78b3a2f9aab9c2e30fe955c63e686650682023a5f3c01f0a422f9aab7cad91552381453f556daa0a2d42aa7c42d2a9e1974a82880f037e2d4421555638b0a2b5aa9bc0912a6d553e10a9563003e1674aa7556995a655a456c5291956e2a941eb9290a973390c63194b8a4032b5455b8af915e62a942c28dfb0d060cb4900529195aa2adc53d8aa501ca0cb4948556ba0022b5aab4c9bb15a1559e0c8819306e12f8e5f18e0caacb04545365563842a10cc35a955f0d76558aa62d4c52329558e9cf86250c4e165caa5842b01320c2c182892105d618841fe8fa102d555867758620aabf10cc10a955d8e463462aadc1252aaf2ab4a448ec2a98b1fbc6e389a089b715b400d44338866085426d860716fe5312a97d0d517b153160df842a89b7136c2164bb5856a006434f8bb4a10754bc84194c491af0f5c63688d70741530ea618ab915fe2a9c53e83cb2549530ea618a6d156e2a5c1f092a4a9870f443f7954d184a515455254a581aa023a26dc2150866136c27384ef09d614fc2348781162e12642cb85c10c4a4e7c7ff8781171a1c5c39884050dee556c21590c7036206dc09e8395011e03545038329232a371c47089a1294a555c3e994c313122cbc5b1555b8e621c5c3c084050dee0c2c1828efb0f7219e43e4869f29e2371c4d0955b232b2ae457a8aff232a2a4aaadc7ef07920dc410090a50d662d944c887d32aaf30ec55b50a598762ac26e3c8c918c61f4c55b8a91214a2bca26dc53f09b6126a5a8c31316a1136e2cb8d751b8e1252219c42d042a10cc31284db0cba5414aab5559827a0e3aaabc65d1022203c0df8b512aab3a7caa9c01b2aa3006400b902689b710cc2cb821509b6007caa7c45917cd136e21985972a96085429f849509b610aaaa6c7d1131630943f792a514f9552e04b81b72a93248431044db842a10cc313859701320254490862102d61c5c72c4433842a14fc1ff8d17267a007c2ce843309b61884216859d0042007c40787f52a8f48c47485545959e4004575554192aa2d945fc899129731f446fd8ad489b7085429f849b1a2e53441ff84050dee136ca5c872d28ad536619993a6a973085468b859d07fe371e00f8be788661882517cad720022bfa26dc01f0866167431081bf101e204432e8b51003510ce0c381b702d5085620286f71b8e085421984db0d6a3bec517848929b255045f39539012652e2aa0c59717ce20443a783b70f992f9e2cb8d25077232e2517c21509b61ad477d84331b8e101437b8be7145e06fca9c95450e4e120caa05545945e06fc219821509b61ad477d8be71b8e101437b952d297615b400d94b98e42551a517c21509b610cc5178d878e4654b25f3c4db0d6a10cc10a8be7102252ec3a78611076e32e25f3c4330852085426d86b51df61aec6e3840508d21bdc5d38b67145e008c0498045008e1464a969037239e1cac2639169129216148bf8bf706520cac06b914114cf4be41b844db89b652e4a6c843317ce299ca9c82151b8e101437b954509021cb44c080930c76361aaa2d4d92a7218ec2cb84051aea52ec30f876b0ada50241dd801b0ea625ec33c8697098e20244d7945b9c5e32f226dd4b929b210cc5f38a672a72165c10a8dc708d2203c408865d162e52ec26d808b2a0a35d481b84eb098e252c33d954512961014a2d4a6797ce18eca5c8597086608546e3840508d20c4c213830b1df6278c53394bb0cf21f240b485191aea0f1427592f90b8e03dc03c83f30e5a1bdc398946d2a922c045528ef7152155263e9898917c22014a3e4be7a97253642cb8433042a371c2028469174e2d9c9ed8d250c3202444a58093056e0ebc6ba84eb09ce552c5f3874f0cf21cb48b4945b2a922d944134be79302024404984050dee1dac3968be722d1552e6e3821508662d9c5d380910126536469283af008e4f6c15b80450b2e186423486f7206e131c33d95430e8a204caa48b6513221f4c66b8982aa931bdc359820127cd550e3c0874ea97310cc10a8dc7080a0ffca5c9337145e299ca5d88110ada006c31d86f7092e1cb4aa154bb8e9a1d443e383bb0c3d299e1898b17012128be30c861d0f8e0eec3a94433945e52eca6c82150d6a3bec5338432aa8f005caa04a67a976536410a8a2f0d6a3bec6e3954714ce203c408874f2a0a0b0416f87b8aa8f3bec6928fdf02d601cc9ba874f0f0210caa5dc215145e1ad477d8dc708d21bdca5d81bf14ce006c64d8727037e)) (q (ReplayFast.packedGroup 6 0x443e8a784eb0e62085416285610f02205488787c906523c443a783ff03f6171c063927ca21f0854162802f0cbe1e0440a914f0e621584275959709de1bdc3e686790d3e546493495bd07224c54887848b0b8e01e4a7794f10e96187a887c46907fe1d4430f829f028e4a443ea898b11a63bb488794812a5d56f6adb85c7261a03e44b9893f130656ee0e883d1080e49baadbc49907fe01dca47861f045e5656a778370aa3301d424c85c7020203dc776927d92d2252449f898322e7101c8bf514f842a0b142b0878108d21bdc6ba8495092e568439a874d0ea2187c93e80750c7619e43e4829f028e401ca7780af0b8e17c4a47950d1dda453c4f68a2914ba2adc5638af3094e101ca4088bb11aa163c464890122e63aea8a7c7d1131626444c48c6318ee234c67e8cc5242a453aa5acaf51a662b228a7ceed229e520620383a8a29f3bb44e88a0d15622aac55c8a971566453c17c91dd23330914882cb3f21793bb619591048ac31c5c34b92951aea3c42162c4690dee1584aca87c70b061f2c2cb859f1a2e126424b94d107fe01d403b87170e6252d43fc83c9058a187431d948b1dda333c4d78c6320a21f441208a90858b051c0b58095011e0b14a8c82571dda07fc100948123322a42a40c92329022f64ad14eedab6e2be457986471dd956de3e8899113122dbc5f095ab1b1e2acc3238cfaab57563464554b580ee01d4ad5863b296956ae30e816b0f3f025c04a879f28ed5656aca958b2b5656dc27595bb09320ffc30f8075200e1c5c5ae80d10f9936b653289f514622bbc55d8b0115ee2a5456c833304821f5c4c58991131231cc4898b6f165e1acc2c48dad193a0df41028b550aaa4752addd43923ae56e60dc94eeab6f5654ac595ab0c76158437b8d75092a187c03a87f9028e401c1e495b70e323962adbd519199e26bc4d68c6311a61f647ac8ab6aa332bbc55d8b01297a0ccc2039518ab5f174c36c54b5a96a5212acac5612b5e5652adac58517ed56ce3b695b18eae2bd2a5ad4950fa226245f095a9296a2012ad7c6f7290a18eca4c959d296b1074a5a52e5828a281c9728140ab5b174448955ab8c3256441ff55a995722bd48668afaab4f2ac455a90d50cfa1acaad2c8d307a23d62ad1c40d156156562b095a10e2e1cc4acb86f7075626844cd8e2f18c62f84a4293092b2a523459355a19aea125429f8618ab3f1f4c4c8898916de2f846789308ab3b103455c558d881a2ad22b0c4690dee15842cb8d17092e375c38b87312b1a565aacdc20f154d15862b08dd72b17189468b4561ab161cc410a8560ab33197432f9554a90f005c0b545618ac2565c37b9486ab2f2ae42039194a90f0eac4d08c63290e56563ab959395f221f454755918c3254ec04b8920ab1f1a840fe801903f21e3c40a87af0629443e5588aeb153e0cb41e887d1221e0e9aac6d58d0eae5512ac6caf91e7e30aaac5c2150ac235d424a849700ea14fc9c1927d1cb205aa370d5770dc2101c8a7cab715622aac8a78ab2aaef2bb45648af515fe453e2538f428dc31b8463187d1229d1b8646a88e120d232c4a5a45618e2e1e1c6ba8495092e205440d807500ee4e0c3d7865f0cba05ac775801d002e0b1c18a86e10f9910ce107945c875742943f787571e7d0a464648c630fb240cc55b421588661c8414884332aee167422d82152b164e7c26d954908ae11642b084310e5e0c143e69483075515862139581299a2e342b0801aab1710cc10a853f2b131cb424d55778866085429f8cfea9070cf4abb4cff8e421cb424a443388660a442ce84db2a9233fc35d821529062d241f9956d1baa10c2ab6c30b060a0baaa41ccff042a14fc148843308b2115c2ce84db2a921224a41859d084e560400d855f2a3718840c3863889b7116c22c859d0ea63bec58b83bb0c4206fc26d54cd884e197400d4cff8866116c22c8291042a53349cf9587042a53343128469052210cc22c84570c4e17042dd939f09021674aa48cff29072094ab6843099ff167400f84050dee109cac0801b03a604843d887ad0abe3224310873512460eec1d782eb04020a34112813d2a36520c67f8bd9134253866688a9ea99b10cc22d845905220854a708b49299a561e15b8752a99b53841488215169214fc24d87310e2e5344219845708b21674234954907e6560437b8431080a0c2c18282eb040252045758b0115f22a446948af2a903248ca669480a9c30a44219845908b61674a709509aa121882ac2d00115b1560e2b7801aa9c30a44219845908ae5344ac0845b037e538477d8b170f06006aac0c4270852006c32e878d0add10ce10a853f086655d639287310929552e2189549837e552aa2acaf128b22a3a5dacaa906565302219c2152aea18941488bb50d761ad4219939f0b2e2094ab68431012e059c0df94552a9144ce8999522aadb0264ab6557f92962f644c14bb5842a14fc24a871709ce10ccaba939f0c4a17042cb829108d21bdc4128b51176a10c40dd8167037e552ca5287cd28aa55de1a18230a94b1f2434f94a4a8ab0adc3e6874f0f4a0eaa5dad39f067a4be4533820105c2087c1e281691296260c4b4867b17b110ce5da872505220854219957508522ed424780590c4e074c2e0853f0d76299c1c881450c4a165c20286f72aee2a9457f8ee328a955de20286f70fb2262459795772afb) (ReplayFast.packedGroup 6 0x47948ee84a70f7e16443bb8c9b9a861b6215dc0c702061bdc15d87230e1a1c9464d55a9aa6238ccad44bdd824a2f743ec4c9babde567c64d55e58d06129caf25605956e2be45488af30eda1a363468f08ac072ad48cb8a8eabcb57943eb5601956e2be45488af315aa0ccc78486830b0a44baaffcab515f60e7453c55fd99362c026b5c76d1ad557ee2068aaaabef57dc82887d115f22b1c56a95f98eda1a0c69655f7931626245f78be1100257d43b68dfb15a157d66fd8ad2abe730ac57d55f1900a56343b695eaabdf2bdc54a82412bdd2f765ee9308abdf2c0457e8af70fa21a0c4c88b6f1b6557b65f1948aabd7103455955278c8e2c0264dcab7083a548a5f1c58515b10aee64d81030d6a0aec2cb8061018e1c94391950517c5326e08186b50576165c0308491018e1aeca8287250e1a025412b859723461c8c37b88252b921dac3d287492a4e349431d8c9aaa4f0594a93808f07fa0cfc0ff4be397c62094ae44be38ed61e149d7801926fa502c8b5916912f62f8c59355c9a86a1d3a64dcc9b2523337c4d78cc91c5e318c3e88ac723ca2bca64dcb010fa257ac4c442bb82061c943868723018e1aec35a84690dee54b42498c9b0e9a1d4c3b58783057607ec8d1858329164a4432395c8aa4f33ec0ad87492a4d53fea7f89ae80c3147c03040358a3e00d2af5ce7f15ee2b2c25391e0818f375c06355e98c36187c32e892083470e9c1d081a302a5579e6cd8a76abab366c53c40c7a7b2031a17bc3a707460bdc15655bd9bf62a6a9ecc65f2b7949f600b815f2287569403c4bc3906e450a446cbc313990a464bd87d101a3129c8f08988818f034408186b50f021d3c14f95d50b2e2ca42b0848f0e4a016438686bb042a11a437b87cd005e0ca431d927d015e031c1a080cd002e171c1c882ed2b4a17c4acb813b192e070c0b8888d156e2a445798aa50482101c6b2829111c122363ec898b132226244c98c7711a633f45978cc5107a48549ec89d1141a2aac5418a9723ba42ec97092ef111a2c729ecc3d127b1034608195d5091e165ca1c94ef0b8e1ad406885f0abcb2644af1cb6f26d957861c8813a81a31c9402c870d29de1f3477580d1030250fc09d95df86520e4419f927cabb7129c9b655d58206085423486f72baa160c2cf95db006657743cc856129c557768b480191d86008aaedc583005e11a437b87230e1a18ecaed8ab715f22b1c57984a70d060ccc45d55db8fa226246628ec32bb32b446998abcabaf01cc0af8091058154de32e9536abab040c35a87232a5a124c30f80751dd61f32ae9c37b14ae289a902d2050fa539be2c28e6e8187030c02155d1872a280aae7c74d061a1d4aae6c9ad199d572e3cc9030ab8f0d4c54f55c395722c9c58155b783a64522ad2c79905621d3aac8d42f0d2e3f5c94a865f101640dc3a7830906f555c640d94810c3154ee112836aaa330cfca3054fdab2250e4adc85c6a903159c490508385c60dc2162d5912872171c32f94ee82070b14081958b1bae475c84195750e6201d403b85372b42187c8d19007275e5202a52c41d199e43941d251d78f8e165c3f983ff1e21420e16295bf0e2e13ac081958b1bae11a437b87f30ff21e84a52848b23ae48c40c783fb05c61d3c33c947d0826420aa52d58b09320ffc03b8619234652069f480990cd1040e16284690dee040c3e385830f96165c24c849707fe01dc38b87310e9a1d4c9bf878103de1dacae3948b2523523c1b880d725222adc5fb8aaca5232c9c20e8dc7135d453e87283a08ac31a7c15d874e8207158416284690dee040c29f8d170b824e7c24a957509ce1c5c8a792910ed652043a295712b8d5206a19808f02ca188431d81bd2b920d0406a54338d3e50ca948d14f104a33ec3dc82df05ca0b9c3a787c9294a0dc4085812529022ada8a7c825229e1e149d787830032261449f913d1305453e7ff87b905be0b9419082e70e9e1d443e4851f06e25712081c561058a040caba873100ea01dc29b84972b42187cae091a3200e00749d787510582171c04c832329f936b68d18519012a33ec69281bd01aa453ca3b4cfb82b605948a780788207158416295bf09de13ac37b8cfb1b5a1dac8d183ff0e8a171c72f81030c7655c4ae441038c36060c062906b035a050cab881029b5b33ec16295bf0e2e139c27585611b5a122c94885c69b5b025424c807728ed33ee16295bf0e2e33ec3b58785275e1e0c00c916b098e45a44a58241175133ee16295bf0e2e1584acb84eb042a1bdc6d6848b0b8e54ecae0863b0a3e33ecae1869f0e965464a97825500f20c8418a4dadab2e11a424c83ff00ea186430f874d200e18ec0a38eeb0cf21a7c05795b71b5a3bb466789af135a222cad29488ab93049455b8e7f15754a4623486f7252218ec67d95c7824a2adc5588a8321aa2acc3e98b7996f245c2ae1c74f19f60aecae182b12b8b54bc74f55c380f20b0407b809099f7040407c80791ffe260449f8cfb1305570630c95b90c3d56fe6ba8735221f1dfc69f4561858a443c29f91ff092a139c7ea82150ac21e0468b939f1ffe55d42e095972b7a197c50586070f921d4481882e105c60dc4a9755bd842a00baa97c01722d64df48b4914129e3252c1e88ba4a9033bb43ec898b131231cc5978db915622a0c86a917115654a4630d953b0c6a03148a7cfff011d))) (q (q (ReplayFast.packedGroup 6 0x167c391849300ea041c29d952d0d76160c23486f714a6375c39287a100b23e2c31d9269226604f40858dff13121f648288ac716022be4341876d1ddd37fe31d8dfea267240c20991329f1701642cb83c90b3e041c25d87cb0f8e18742b781672996074c11b8121027a240cb1b87d92c6a264467e8b6f234e363c6dfc1d114ed27fe15f83c68c27031c10a833d0c2627fc29f85c1273e4be47c58a6693ff184c2cb80c7067a27fc6df950709d616fc3f0849506de1f3403b81f30e5e08baa83c9ff0e2a184c2cb85c701f2031c4ff8dbf042a1cb46ba95a12a0e3fe44ff8469018e184c65085971b7e4c3410a872d2b4218ec6ba950714a61cbc37b9485298e3a543ab8a9328e22bd274aca59144a2b1457889e914f22a3c74a91a6a98f104ca6355078c76165c8d185c701f24c3419e865d0f9a19e4a83897b12d225cc35084a7204a24c45b7936d0e5e4eb2a83ca532b1d36fe19e962093ff031c65086130b2e0cf423489ff09d616fc6df8d75266e55fc5ab95070b2e5772b1dc21b1f9d55fe19e86f70e6a58f4491963b0402086cabf563bac761cd2b1fc76b1cfe5252b1ec33d14a6260c4a589690cf62f64100963b9f9e17c2b17c76b2be739fc4c055918ed639fa6dfc6bb18e3124453349ff8c26165c2e38101042a031c65089ff18e203e46df95a11aea468caee80470122261404986692b22554aaeec33d28c1553ea428413293136fe19e848b25f201e41df8c5705660adc1578167130a024caa94c718d7612443898e5f260d27fe30985970b8e03e408080d7261a031c650821513fe31c429b848b0c3218ec6df898312e6514e4b4954f12f536fe06386130b2e0854650930d0b8e040407c80d713fe31c429b86190c76122c02b8735234636fc5299453290a1bdc76b963698e30cf497c8079077e0acc15b950693ff165c19e86f70d6a1aec24784910e4a325c97c82cb077e0acc15b898312f600dc46d8937130a54fc4b98969129225fc31d87d90d06012c63889911326318c67e8b6f18de42f44ab943d13fe04baaa7c1151ea936fe19e821b00320ae41258323077e0d941494613aa9e184a6b5caff16062bd457d8ac90fa21a0c6b546139b7e125c3968dbf092e1c5c309479f93162fbcafa46139b7e031ca688497042a58bc37b87310c261e7aac9d5f315f14f66575948d1cfd1e7e6508469266e126429395b314a601dcac98a5319421e7c9ec87c70c3219a42b6809928ed4f666508a530f3e20942349545290a0cf49ec809928ee15b4b1d8f3ca7b30064a65902106061ee2309cdbf042a031cb1786f708d2328499b84990a4e125c39895b314a60cf4a2993d90c26563c76855b5aa8a550435955b39306008c4a489690122252c01b8937130a024c047867b0fa257744c58bd90b12162c5f78c25041a16b40be87eeab27248c99b82012b6a5214359894d16ca2f844c8963b0c3218ec40095b32b2558ee2c194951d8658e65688a871a522b4aadac92313c229445758ae7159e2a2c577894b15d256d4a4681d90fa2264473f93a716de196c05a943d1b121abaadacaeb2b6a2b3a6dfc7210d7642546df54cba99600626dfc6b5018e0854b17833d08d21bdc391849300ea01dc5c48dbf2bda191cafb551f8fa2262c4c48bef17c235e4afa4dbfa66e5114529876b1306260473f951f1b7d2f065e08982ac6f104ca915635882649ba5c4d3d90d6a031c99b821508d21f34309c6f70b06547c017865d0c262e24aee56338f025112b17c33d0a6e0ffc97c86bb077e315c53381690c6a0adc15994eaac332ac454188a715654e0ead194c6818f031c38a80c72c32165c9a793830e5a33fc6ba807500ee14fc30c861f2346401c334801d1cb202643c1962e9ffb02647fe5631a90a58ac669562f85821d42b16c5972b82171ab15d5a9135e26d47178843261257fc3ab841d298d58a671e8a80ac4f56a458156258b2e5704a1c89212c47025ca7756218d6a1f329c1d34f042a031c9c19618ac3f2b9c54689df15414e0e2cb872d19fe20840178d7500ea4e0c40a865f0cba1e3ca43561da3a230eab0dcb2f2c195866063934f2abb1cb424b534f8e42031a775c37106d60e2c08241038f96187c8d18eea818f040c063934f0c4a5572b0bcad12c2b5834543534f82061c349a7561393425846464960cac1f262caabcc252c0d44fe89f817a9a3f2adc68f8c3aa98b3b74aab534f82061bdc9a78ab715fe1c941e88407298958361208f3aa69f031c081934f0b821aec37b87252b2e1f444c58c251c4a581c1b883732bbf0d04aef56078fde55ae1e883e1152d36ee1998dbaa69f14fc35d84690dee18e49a78aff15aa37ec72189a12986559c19f834113054d3eaab87d12ad6262c5f78c2518da56f4ab3833f068254d215dd34f1875031e081870d018e581c08182bb16021a3657c8af30eda2adc37b87250d1a2a4215dc0c72c0e040c15d87f90dee583424892310e4a2f72b06c72308d21bdcac287d113122f84662960d19e25222b06ccf115562accb05c6471a65581e081870d0206031c15d87250fe61fe439183c90d761ad423486f70f423c443a785370a3e54b414f82e32462165c64b81850c3618ecb038ab716022a94206832d229e333ab03c7d91322262467e8b6f198a48540928aab1506581c559560988263762b03cabb13a218ec33481971a66) (ReplayFast.packedGroup 6 0x3bde3b88b449b5b1c5439793370dee25fc4c0896928e22522219c41f046a10cc521c6190a6e33fa219c215018e3e2c521841f046a031c390872d1aea125c30f83b50ea21e043d08d8b0865290e10a80c71eee107c3fc843312672084273c781102910ce20f8721018e1cb46ba93370e5e184c0498091046a56848d18ef6883f0854063841f12663e2c31d82350dee3d8421995750a6e4cdc30f8983076a1d443b587812be510ce7b08215018e107c4998f8b148610cc11a86130dee1cd42738dac9f17294c30a89fe9b5b0f246d68ef9266e260c4bc8f8b12913be63e486151df136b623490210a6e0ffc9e394cb2042185431d90bf078e0adc15e874900f2063c5bc8dad2a713d8652189330c76107c21980c7042a11a437b8f771ec255d43988537266e260c46d893712d225ec4a587d31322262467e8cc5094e3d548ee8f43099a15d45ba4f7786863dda7b0ca431266107c0638613042a11a437b8f610cf21f241df83c11f8a1d2c0b493ad130625e4a3d894a9ec310cc5218933083e031c30982150dee11a47b094cb9bfe2de27b0c63b08d23d8430a83c1068a2de2521c7250d761ad4499841f086608d406382150dee290c39194cb06860afc7ce81fea9970184a65863b1ec218541e083451ff1532e31d87810cbe37fc2b0898312d225244bd84a70fa226444c48b6f198a4db43df8d3294871ad4499841f046a031c10a86f71486408430a89ff0c7632e485fc3450762260c4c095910e9d408630f901b876a1d4a521c2350d6a018406387810cbe37fc3a785610122290c65c49ff868627fa6ffc65f068a05a497b9538926708d430c85372aea24cc309841f018e08d444982b70c36059c30c851f0866085423486f71bfe0efc65594831a8937fe5b38b8505d22de434f9017204200625bcc98312f2252c4b489490fb2083c5bc4933818e107c11a8893056e1ad43a786bb126635163d282ea9267107c0638235170a32e220fc433299642fc6a28923046a031c10a84690dee547431d90e90c3e468c80d87ed1bfe096c3989575092e149c3fc841f07920ed43d087af2aba00642a195372c6e248c3e889911312265467e8b6f17c231244219215293a2f6416d880105fe563c3b68a250ece105c499558f9442105c42d8bad115e55fe0e78d96aa6f54dc580555d84960c52a9bc7d3131233144c88b6f15962bdc4fa8a650c7619a46d985431eaa53568ee8b749bff406ca8e84332996351430986f70ff218ec23483c92a164f645528af915222bac6ff8af2a7b31f644c58c73124639fc9ec907b0d66083c546876d151d406ea8e863b0866532c85f81d91a8a11a437b94d50e6252146b59537203544fe49187d1132226244c98cfd16de2f8441e9215293a20045ec875705fe1d8c0158a25227e2b12a9bc7d1132226246318cfd16de331490a949d0eae1d8c5128af113d22b147aa91dd1a6642f405e8b3ea9ab532c6a286132a3a10cc37b94850c7611a49ec951f29a9547621994cb018e42fc1a18d45046a184c10a84690dee568490e873105660efc1e483f32a3a5212a8fc7d9131631cc49193d92936469c359551da98e51b43ab8b88aa0f161484854cb818e08d485f8d450c260854a658dd72bd205841a195990f1e0ae41df840306420c540fc87cca99708d410a9570a17f10cc11a80c70dee54fc31d90e9266e260c4b4897f217e031c11a8d452a7e43a499b80911bae5662a4bc63b2bee57b2a3fc1610805351606382350d6a4cec6a2521d8c32186c29b816100f1351635d86b5086608d4063861308d21bdca9f863b21d24cdc30f91a3130625e44b4897f02c21c94391894912f6351485fd0bf130135164c18683126e236c01b863b1bae0cac4c287d5094e54dc4c8899318c622ec64b8b6f107a3d4c2c8858f05961b6485d8d4510a510ce219870d2265475e0b383c6a2671c5c38c95be9fdf0d143e64ef78c7654e48a0940b1d3e3bdc8b54f61a66e1d34b178982886708d406386130dee1c3438b87191aea4cdc27584329ddf2c742c8921c9b1f51743ab91a697132be45748aa31dde2a3a219c469086525562b4856d0de913ae34d933a846b13ac2cb955d046921065778a95114e2aa2275c721046b167c2cb80c70c2611a437b8b890932125ca6883ff1fde01d403b84eb09de44cc4aa87f30ff20f246eb91d70e621e84491823528fa10cc7b087d11b1e059c30e863b1081363e2cb8f610b3e041c0e98d8e9ec3248ca3e8a9115d62a945798af92a4e37fe107876d24823d826c7c92328fa1f444c48be11b1e41ec66f4d8f8b2e1f444c88b6f13162fbc4c489230b0651fc6c7856f1bfe042c09e94c72c72412c61e820f14d1363e3e587c7299608dca63904b1b1e525a219c98312f2252c4a4843312fd51ce13c831492ab44cc2cb8b89092e126429383ff0b3e031c23486f70e62255452995b292ab2e2489985970c26125c39884690dee248caa295b5234e527c4aa8bf90eae57d28d3d59b152544ce2cb8b890e2e125a7c5c94b1ddf083c8254b89971213ac2cb85ea97131c342cf85970b0611a437b951d0b2e3bbc391952d018e11a437b8a53171257b4a3995f72a3e549a5c4c5970e4654b43e58b889ddf165c309859f0e46124c03a81070b0611a437b8eef1306010401189790086023c5fb80e503a604f44b94eef8b2e031c3fc87f30c26)) (q (ReplayFast.packedGroup 6 0x11a437b8b17167a00d4788876b056e19a40de81b3027a240c5778acb15ee2a5455d924914fe012c745490399be26bc4d988c9199238bc41e890317072aac542960d1585240e8f28dbf0ce11b865758d2915210ece3e8835bac362622141c3f3170508d63708103050618ac5a4835b252208d4304853f042a0eca370c10305062d2411a865d0cbe207ca82801b0f1e4d521d9c63b08d21bdc370849b0e2e1cc448183b32c022c021d9c7d113122f841d995849207248c1f98c5728fa4f64a638af31522229c55246e1803e18ec23486f709061c9438685eb24d21b8402c83f318ae041c1c8814512063b5c5de4283820614fc1ad8639032606340c89291046a182410a84690dee44fc24d87170e6228bcaa295410506315ca4f513f803e11a437b86bb09061c9438685eb00b228bc89f947506e63fcca41c13d072951d69009457984e581a89fca2f00b217ac31d8a671fe60e440a0913f154a2b5470c8a7aa27f1f444c58bef184a3344ade435ba522040c312913f046a12249cf85c10c4e16ec240845b0042007c302863b0dee49a43e683471fe651d41ad813f28ad51d637b94750e32016409e9456a8eb1bdc39a822506e60e1ca2bd4950fa2262c61283ab1c8e29f289fc215020618249cf9245067a189411a84890b82189c2dd84812522007c23486f71fe644fcacc878f06420abc9348315078608dc1e494570e3252543e88c292aed515e02c8b89027a520ca49513f846a040c312848109124a4422d8457004218ec23486f7290a515ca3a8095227e1c64a5c513fa90a35aca4a913f185552e637b873504a658fc37a5475820618949cf866928ea0b9c4129020a8eb15b42af81030c4a0854304939f07860b7ca3a5291846a116c081860708d21bdc58b80352b9e1dac00d9291297153ce78887f4a973197c31d95ed100252e44d75291846a040c303845b2b9e00d400d865f0c4a2cf49cf82b709022c5c3b5863b0dee1dfc7fccff925222c04a67d13d15753fe657f8e7f160508d608186090c0a085423486f7018e08d47fc958b16921894b1094e5068a008c80089829ff314fc7fc94cf09313fe629f86090c0a4e7ca729245068a55d4a4c8ff8a9cb0d0c15983c69ff30244acc8ff8a9331bdc24796210e1a0d0c4b4897f130625247c5d5e512f508d60818215018e181c23486f71f1608d43e483450ea6260c15b939f2a6908d63048605078e588415b939f1a2d040e11a859d08b2040c30c53eb95722b2457a8ad7094e191c19993eaa00f179c98642c5a7fe2b02140cac5151e2a8c5698a2b14f1040e1408d95046a116422d806129320a04396872f0e2a1c8431d859d0042007c23486f7058a126c03a8077291e040c803822f2bd2521477583b3024a26bc4a895a6858b085411a84590502116c03094990e2a1cbc39086f7058a179c3ed96312937197432f88150f1e006a162c281046a167422c845b00c2526438a872f0e4218ec23486f7058a52144919383199e56a44d7962b12a24c34a4d5499850236541408721046a167422c91a32942116c03087150e5e18eca4c54a18cba3f4c00d4df3a8da52846f9549988d21bdc3e6833d290a104ca724281846a11642ce82810c314ff6a4a87d113122f84ad593fd0c8e5262a65d1132b294ff6ad187572b390c7e5628a8f27fa29e2140c23508b2167400f831f0502187c8d194f294872be4579947115211b8637089890fa257f2370cbe1198a0ecc5658af717c634ca140ca430cba08d42ce84592346006c010845b00c20c7c00f861f200e01cc163818100ea444cae08457042a11a437b94cb05021204aa28a2f05071d5c79f959285031e3c0a386f70936168cac8871906460c5411b827905020a0c1b9943f027617c437055918e6a1bd411b94950dee1f444c58989184a2cbc3e683292b1f0eac953554f880e2ac2a65c78f00421c3439288150f5e532aa3dcab7230e2bfa1d9d5f110010c7e18f823508b611642ce861f07661fe29e2ca9b041e2a1a3cfc7f9090a4f12219d47b15890c7e11a859d08b2187c0b0845b00c2290c8d1865d003610cc22b801f042a11a437b878f24d20c7c38b87190dea08dc184943f2a9e1f342f5954500b20ca419e8107027a1e7c57f8af9158e2b545488aa50cfa0f845f5479f8fa2520c3cf554f8e3230c422c859d0c3e058422d848500f20ecc23f54838fa226245978d8f14ea2a7c9d9c11508d911fea4193e6863f10cc31d845b08d21bdc491831f2b6a08049d9847f2a9e2bfc56b87d10b0a262466294b4aa9f551480c8757292d4ece03c82af06420ecc175431f88661e3c22d8481090a1cd403c831f27660ece1d987cc8867121c03c82af0d7610caa9bd2f9077d520ea4183beaa3b006ca65c2550629525e5628ce728f72b4c578945b8b0a34ca9d9c2af28e60baa810c55f0ada1ee2521c23508b2116c0308a430c7608d422c845b00c21bdcaa74a4388d21bdc24184890e1a525a219c32105d60eccb10441f935e1a0ca2d40618b3a468c03095cf003508d620f82351486107c6ca84329fa720847984dad9bea29e2219c433018e184c11a841f1b5a43a430f81611fc233fa6d6c433083e08d406382150ff236b4a9f921d06864eca6d6d0e9266e468c6d6865d20420d0c7e98018a04325fc4c2872129ed36b6874863b1b5a0d0c1df81fd83fa1f327b0d223153d) (q (ReplayFast.packedGroup 6 0x1464116807929320d0c4ff944b27b606d40d89475187152664cf932f045a01e41a1819307894cbe1748221078a0d144c14fa9802e45a220fc0d10d221c8c01a86f7083e1b14111833d1f524a8e65c859d0b3e023a7d4c6910ef60cf452184c70036005c4bd87d11312331465c85832c153ade2c28eb6883f107c068477b8f0a1dea6b5cefb1f51107e37b8725006a107a64dcfe307852f96951822c883f1f444c48be1083d290e28f87830e99107e34886c5133e3c3c3a740d1883e1c8c565872515fa034457b86f7152a1a0c58087d113222dbca1e8993107a262c6128b03146227d4532863b0fde19c43af81cb02f5107e37b87250e46034431d8a430fa2262c4c4899318c630945f0883d1002201420f82ff0ee61db457a8ac31ea642ec338875f03962eb21f3c3e70fdd107e402880105fe23d451289e915f64cbc56240d18e461c9437b95ef17ca165c3918725006a1bdc20f949310a24e7c11586c50d261a544b4897f0eda03449cb48518b86172c07f85f081a34e7c11586c50d261a544bd87d30c8e034220fc6f710a22bcc5638af90eda107c66f48518dee35ac3e8898b131230945f08c9b14aa28844f28af11542191c62488010eea105c4284c9b8fa226246628be113222dbca4c8a5913d22b145478c8b0c8e129c32c8f551a6647740d387bf0b22326aa4cc7d113122f846bc5493867a165c00e816916ce03e489986230456299a9fec62314cd4e0e922939ea69f080c197823b10c14cf628d8092a3ff146c00d506d80ee41b25f2c7230e4a1bdcaf787230dee2f945798ad5158e2be4a9395f897831a4c34a864717812f9637b87250e462f927a6cf4d286944ce310853925f2414662b83c506160b0a76bc82f115530e65798ad515222b1c5528a7b0656090461c431f951e090418f4be58826309c5f28af515862bc456890510b0a3e6c4c58989132a3b5c5f78be11896210c32d8f2110061dd416c8bac97cb2f945628a8f094e38348bf89910f82578a745caf515262bfca2c8aa689370ba4201449992f225a44c194591291085617483c2820733445544035818e1c5401a8215005e040a15dc59d0036059c31041038206126c31280c70a7e0aec24c449b818e0aec24d91330dee4ff4a42449b8936031c081853f057608549cf85c11be61bdc8998719290a05545488aff154a36fe97a8cd282ab05543e846bb92062bea24dc2bb020614fc06384998e2e126a15dc70d018f0aec06386bb02050ffe9c18aee8577031c15d81030a7e36fc1ff849b093211a437b90bf103e1cc40088e8a88ff0fcc6ea43ff818e0aec1ff81030a7e12642ce80351b7e188400f862b08fe05ac04a8b49267a47fc59e82e329e547fe24d87310932008423486f712460b24aa091ff002248c49f382010d6655128ffd55b240111fe06382bb07fe040c29f84990b3a00d46df862102ce2d241f9849b29a247fc10a873108fe1fd27dfcaf31522229c5754e8b9246550472a954520024f143594e5595e62a445758e55154911fe3d08e8b08fd36fe06382bb020614fc24c859d006a3cf2694c3e115491aee29f8dbe8577040c29f80c71b7e0aea35ac64516e90aee0638103057634a49a786bb004211645a4801f0c56167401a862102d6025435a8fbf2ae62cf235ac6bb0d6a0b2429f8e912a8e4f9c008547d883a4922a3ac0592bc12f963e8876d17c90aee69480c708d21bdc51794c515aa0aec55b53d98482529a948d4c5145d347e68f8b00a27f45a400c95349a531aec0638035020614fc391952d0926167422b8621030e059c03c8d2907e61fd43d687a11d164f9a694c0c7020614fc391952d006a124c2ce951a99ff0904543490399a22a8a309caf920022b4a063c035042a00bc0638035020614fc3908cff003e1cb439780591aea18949cf85c10c4e16ec2cb821508d21bdc3108613120641ac0b581ad1a51240e6f98903290937ce533833d05c254da481c6471be5184e06387210e5a35d42cb80350c42051c081853f0e5e01649958cff0c4a4e7c2e086270b761bdc58b8b3d2b9e561c3b58783053e0b8c170801b20d606b409e913f06e2184c58186471205184e19492910c2626bc4d688c91c5e2e0c9ec8c2526aa42929ecca8d15ee104c93853558cf632f2309ccdf0c254a463f7899b17c22f1c66f83a7157544fea5894b72c0e328e6518cdea17f1e0458b40c7842a031c01a802e9ff31a0c36c4e8b855e560a063c1030c4a3a2c9cf85c10a7e11a437b80c709023fe449194851ad652543e8898b132226246128b6f17c20eaca4e8bd90402337c6688a6720f53fe622d8459162e561c3b58ff92a4e1f4c4c58989184a2f84ae18cdf16f31fbc309c3d11575031e08186251d1614fc10a84690dee031c309957516f25214a4a86472a3d2de69cf82b7217e1f2434f924502d22de2745c1030b2e085437b86b50e4a1224063913f1d1642fe9cf87530c1e539492283c3068a42fc3238980a27f1224392939f0b2e0adc745d499068a58826dfc7212b1108d61718752806b08d4081853f042a33fc01a8bbd9042526a01ac103046a1c8429f872d093618949cf85c10c4e16ec67f801f0e5e016438a8609042a11a437b8035177a3fcc9348d29827a58c25dec63b248a0cf46f99484806b040c11a87210a7e1cb424d939f0b8216ec3978059265633fc38a86070c76) (ReplayFast.packedGroup 6 0x2dbc3488a0d14822a0c54b824122fe0e042118a5b142f1dac50b4a5b9cfe1b5c89d86db14b61a145aa80b116220d52784c0d10e4a3c2455d8af7152a2c04866c33322e53c2606887250dee56a406887250dee58143e889911312318c5b78be1261243347848af1066610748a6898917c20ccc597898b11a610741ec83db22d13c267849602a19b2a348668a8ea2d3295451089e515e21d741998425164e4b3c6aa4b3b9dda2bcc57c8a91156e3c24120841d16753e2e2098b009dcb4e7c69247b1805e1c8c60286950d261f243e386790e4a1bdc31d87b102d249141e083c91f1621447724fb1894e34cc36c858519fd3e2e9cf8ee59dca2bcc57f8a91158e1fbc25389a11c5e4db2772d4970fa2262ca2c8c250fde547a3d8c65f0cba1ec2602c6790e461c9437b8c05080a3b9220fc429084e005c20f4ee59d163b945798a91154a3d369a78cd09dcb1f5c772899115422a045b7900f22fd301639187250dee00bc32e865f0d261f246028169248a0f042018075032630e62929336980b1a5434987b18122185a18fcfb119a10a4660287230e4a034401a86f70d8a0a44111831f084e10a43d88b25aa722d9a3d8d33d0c2d0c7e01a86c50522088c115833d180a034418f92f9164a1eb42a087b124b20f1a3d8d2f90a22088c0b48167076a1ec2592c0d1164a0f1c1618f4d29c614d430f4b2582d2059c1da933d0f631c8c39286f704aa185c3c78091062a14543d892248c2f006c263916922d63e2c4bf431f867a49641df4291806a1b141008c050e461c9406886f7133e0a44116801d0686185c592849b02c2512c1e38405101e10a474587cd1a4a0e442c1812127ee30e418f87d1131626445f78b6f207e1a0c4be900f86562a64aed8a80964b08b400e899f164a109c1d7841f064e51943c6855b0f712c961a18b25078d185e1a18035201e0f143d681610f9a01e430b854085231c944cf82010e46034437b82e505d208843728255267a107c10a802f052206e4405831529a2450474f899d07c2527220fc405084e10a420f533da67a540a20fc4c722d2107c8b54291933e1b9437b8215005e06e431d90211e622054263916900361dac148534f8482268446492749bd319749ab4bc197820f02602c7230e4a034401a86c51bd21e84602833d0456088c9cf934f06d20d8c9ec9523084e10a43e685830b3a167c9f0950112f6010c4a493f7087249faa91c33d078e182440d551f95ea54762538ac8863f0c7c578545993222dbc4c58c250fde2bd45498ac90d064db29ecc33d24b30b0ca7187cc980b1c944cf8c05045a4e7c1a18fe324b20f12602c725133e0ba4110906d180a1b942cb8405101e109c21484990f9a006c1dc851b0c4137a601a86c50e4a03449ec8de90456088c9a792f90a7a3d34a2c842708520c9c7d4878d0f715166a2c80d0a7b300d4362872501a21bdc6f4822b04464d3c97c853d0a723d343e8899116de51642138429064e1ee43b58b8f0f1a5604263801712fe4f644a45459867a2f041e3534f867a414492cc60d0f9937a639280d1133e37a4116939f1fc6403e1a183c5077e058421394c900f20c9c3c6857b0f7137a6392899f01a20b94174822120da1b946028405084e10a424c801b0f1a146c3dc855d1495301610a8bc18c1200ba20fd4592281034601a80d1083e1a44362950516fa2ed634887250f4243b25bed2590fe51ade2cf87cc883f034437b87250e4637a433c87c90d261a5435b8b7d1602107c65089d70c4a035c56c8be31c21107e5808acb0fb226445b78989130205a420f8aa9152a2bf457b943d130202bc51889f514ca0f1c14f934f176a09049b68411294e15542508b1e96fb37a406887230e4a1bdc5be939702d2547c62384052a452df66f486b70f92034439187250dee2df465083f113ae0dac3ec898917c22f0431d8609188e10144024bc18d2a1a4c5e0809301e20e525becde901a21c8c39286f7180a1a5434987c9201e2f045b38b7d12fe25a4a8e8978978318a43128ea71781403e04b8099012605a45b38b49086249126f4c0d1006a1bdc36282012a0a54d45548af715fa2c04341900f04422d246f4500f8dee03445808725006a1b14a828aa90fb22624662899116de1c8c5658a9515ee267c11682e90ff21fd437286250f5a1e844c08ad90b3a4444aa0900f2a6d55064cf822d05d21b944c0841f29a154de22389f514ca150c28d856f093a1b645f18d430c9234caa9ac0d1006a1b14a8287250dee53cca8fcaf315f22a44552951d84823c241958b712565546e1a183c7062a059c00c46e5868a1b92a82cca104562d22a79c6f702a95156a2a8aa2a9a308b4172899f042a059ca8e54b998c63672a58d39f0b9544ce19e816922662d9aa4ed04b12f1526e0b48b67248a0f04310939f03264a8e29c8638964b058424d46058b2e4e7c2e591930b8506d6592809281a300d439280d1036a1a44521877b28164a8c3488a430ef6502c0b3841f13fe526220fc405176906d606886910ef6290c3928035036a107c7d48167037e27fca4d833d18ae4914302549b837e52663628215933e0854116460587de4be4a2285190f46150430287cca65f558ca5a41b581a21a443bd8a430e461c9401a86f7083e3ea40da92a3867a1b1411192a2836b1a44521877b1f521b140b386910402267c59e8753265e))))) (q (q (q (ReplayFast.packedGroup 6 0x58e65a486070c1258bab1ad337004535de5a188b1163a0c746bb56318a3215043d687f28ff74f1c3fd562f87e60adcac387c9078958ae0e880e8a01b31cc489900d0d6558161e5843eabfb00d42cb86251a4a18643fc8ba70fe64af428c87a10c6a33ec1f994ee824f034409394f3292951ee253939f0596333c4d789ad136633247178c25107a47942ef87ef0ce21de40cd817a824f53cc093864728f5049ea7986f70dc21cc4563864715fe2bcc0688aeb0cf63bfc52e8a2913da049c2cb962b135e26b46648e2f184a031c3b096052bfa21448f28d3323ba2a943bc85911f7a1d8c4298d55105e216c0ec819713062c947fe8b66abfb4e7c3f78325079257f2b15d4f3024e165c32386e10e622004402876b080a56cc0b483452b3649147fe939f164a031c0de808d0be257e2b10ccc91c5e32448ee8b750bbd586e5ba86d8ac1716045a856058b2e37da269c0a5013e129c2694455894e4092093c7370c8e034437087310dee17cca7989ed145229745798aeb158e2bfc56a867b1dfe049c55295cd08ee19ec6398c2517361d843b18fbd04123554429890921be143c4898331105e128422a412795aa2bfc3988ac7024e24b4a2d41278dee1cc4563867b1dfe11dc6398bef184a2e6c3b0820105b6049c4d9883d0fde19c42d683c901ae0dcc0e89603870e29ea093ca5d145227b440088050ef2049ab00cfbd0412355486f8889069a16aa845c763211534863b58d209b5316b42d380e71b5157f615b86e52bde260aac0d5810c4157e62cb85c2abef0fb4112833d06d5517e112945eabe7024c29249c990b62722af8c69f148657c400c428b8322559c145836c9b6b08046da540580421a74a0255f18f0a15826fbc69d0a4237dc23355ef84320ad4175404d809a1352af6cc3b156557a661d8aaaa8cb0d04a3255e3987624faaf0c51914a54d361a2949b269a005aaeed35d0a321d4aae1c69d0a42290c3bd82baab7f01e497c819106e54dc69b88078a6bb0cf49ae8078ab7b25e46688984ab071a7c3bd8018a8b30fb419282b7044a0baa84cd0c31f7f19b45a1854712bb245cac446e181a253cc579895d0dc22be24aed459006a53cc54880d115d61cd4a58952712ba18943fc9477257a2a940c7904100f20fcc55b495da9e62bcca938a91213253cca2c80d10e6a00d4a589583154a549c2608a9115d62b545798a5d13da3e2c7df82410656257493a84790eee231c4668c77107a26c49c75583a46251dc3fa8b490f420adc7ff8b3d2b055166a7980d115d62bfca2c9018ab6b0cac44555b3ab4e260cacfc69d1bdd4aee95d8750a8b35164acf55a78d3e405aacfc0d129e65652acdc345293556565488aeb154a083c57f8d291475564e20a8126ab231ddc25686d4a8b353cc0688aeb15e6516439a5333a66626baac5c5790cd95166548952728b2426684c8ab6a8b32a4457f876309821bdc19e87612b164f8403b85190afe51643b587830f0a20047d489ad02ce309495a5459904a5162ac5ca5d145227b42028805135e26b44d98e2f184a20f411f8f9b00ca2d0c48e95890eee2572ac4cb1d0af2072c33955838dca260aac0ca5302d2260a9edd39f27b555d654f87d3131630946688aeca95f4e7c2cb9169020252baab9d13d1565556e28c857f0916188c2a0554192ba2a4aa9cc0a10146110aa59cd25174e108c95e8cfb29655346a68939eaa6f04945585535802e45aaa91c2f921b1534615b94d10ea1547e2a386d49bcf2d242d486710cda0b2c6f354d18c1e0f12a58c5190afe18a42a0549d8a3215fc2a05451a7b23f0ca285477a4621fe2845d14b211551960628370a8b351dc3dc944b86021d429f0d2f9067a4f661e083bf02c2465a9abcb3d00454d3e4c9883d03a23bc2984c5790ced26f634e89bca4b302940508676993b192c3268b1d1f362d0a11fc23f0ef23272912cad708f228ba8ecc24104e1465e15b8078a313262c6128f9aa2e700fc01e86d8a29b1a7c1a18f7714861dec1e281b7003143ee5a488929f8314642a04ce9863633a27a5cb4307d643ea6b4c2e11105049e7cd81269a6f1d9c4b3896b10ae039c6b48d3706a92f7607383df06b12dde71e8a8a96772ddc6b0442381f24af2068c423160203445ee468d96761a325eecaf70e4a2a5455d86f707652ed66c486d496770ba43488223246214649bf468d84562d243fc44238846031c0688b3b0d1a1a44362822b04462d249bf87f90a3248c2346cbb501a21a325dac0d10e4a1bdcacf4b3b8846034439280c70dee2cec34886c5176a1fcc3fa82e916912cee5ee8b3a9e1317945834ebd8d0a1b52583c597160d39fe2538ebd1f81283e772939f141d108e06880c71e121a442118e7f0d8a08ac111937f0a424fb435b89809cff2c0c55d8691018e2aa419683d70d8a2c0455486f704023d2a211cf090d22034406384230d8a08ac111937f0a42453473f8982a29b031c2118f090d221b1411580d104461c949bf8521229a45cc8cb8e7f129145ce9f08ecb12d145a62cb81012961453649f8e7f8b3e3b2a211c0d11e121c9437b842315fe2a9455b832d07ae1a4420e8dc7162323544d783a12312200a211c0d11e121c9406386f70845296e42f8a178d0e499a446c23f23b1108e3ec898917c222342118ab2911b1a4450b8b2688473bb43ec898b18ee22344c48b2f1322) (ReplayFast.packedGroup 6 0x2c0451889f514ca1bdc56c84771bda1f444c8899319fa20f486190bb05b63554429884b02fe2aa410490df17ee037c072828e82ff03440938aef15ee19ec2a9873115962c0456c86f7009a2de43e8898b0c76264c41e90bb1bda0b6c4fa8a652186214c44a8d551102234c12d85f3069205fc1098abb1efa3794b204553824e0344580804d16f21cd431d86f70fa6264c41e80c70aa6165c31285c30bca169670a8a7e8aa703440938aef15ee2c045bc87350b4a2aeca5b8f7d2c622bf43ac85529efb3df45bc45a5824e034458086f70fa62b640bf85a5155105fe5bc804d07e232845a486070c1258bc0bf4b79824e1bdc5818b010fa2262c612909916f14a8e05b80eaa1331bdc09380d115de013431d90990e622b2c58087d113162c0c57b867b018e2624662899116de31dc6318a3113ea29949518aa907c21d8c6d98d3323ba00542c89104a6131ee48be8750a5471bdc577863b0e622b2c58087d11316264c41e8b030ec24a8c2cb8851273e5164a4252a397de2c0458189f514ca2b6486184771dc6391c3b18853291616b443791578b1603a28a6c76f16e9426606887350982049c581804d15de2bdc58086f7254652f44a2899116de1d8c31d867b13ea29943b090c30cda2d0c48b85790a96547a2d2caef152a083c57b867b13160cac2d2500d8bca4c325eec6051aa922c656c8be32a55181686f9431167d0bde11781f303de5772026c12701a22bbc57b867b05ee22c43028bdd15760f2458086f7201a2aa419687d3240a262c06b8c77018e0be495e804ca01b049c0688aef15ee19ec17b88b10c0a2f741e48b010dee00d480692bd01fe29fc3e881d1132a210c9248440a01b22c417b9231024e03445778af70cf618145ee85272c622bf455d8b010dee2b642a98acb08ee56122a9caef0cf61d6c2a94bdd960218943148b4924620b2c026460591620bdc09380d115ee2f7417b88b107ea0fcc9c5812716922d9c4c093c7006a0fc406885971a4a181430c87f3076a0ebc0b387350a221e843d7955d28152f769e383f507e64e2c5a48b67130257841f88bdc91630bdc45887f91efb049c0688aef15ee19ec580862516920b2c84c804c8aa71bdc3e889951086264c41e899116de28c44fa8a6509821cc454a943d0aa636a40e783cf0cee3df42204da99aaa2d0c42d891703964c22026c6f715b21f444c88cfd131631dc5f78abb146227d45328aa9296e0f2c1968b5313be358487b873124162cd41048acb201a01346d450998dee2c0456c87d113122cbc1658abb15de2bdc33d8a3113ea0d2484c87351596096c23b8ded1d86492494f81db2065426637b87d113122cbc398960d15293df62058f7c91630bdc09388b102fe1fe25eecad916022bf437b87d313162bbc3ac8aa90eb6264c41e899116de30dc63b8bef0cf628c44fa8a6516722d4c5ee417f824e2bf40688aef15ee19ec5808a3113ea299437b86250c522d243158ad905961f444c58991132631dc61b8b6f107a1d640bf8aa922222ce45eecacb0e622a54a85820f287a11c42a98bdd19532d0c73189170c9256220bfc6f7024e2b640688aef16021f444c58bef0fda0cf40bf8c57078a10141708a6701ae16a42d687c308ee2b2c39894c082ff049c57b80d115de0e5c56c82cb16021bdc3e8898b17de1d641a48ca9067a19ec0a3816902fe517c39a417f86921bdc3e889951086264c41e899116de0b2c1cb8a3113ea29942608731152a50f42a99099039e05fc22080d7080a37ca84ccd5516863d2c42d8917035656222a9c76f0daa154c84c4ca993ea29948e483ea916345345a495fd11531e843fa42f7824e2c0c95189a11c4a0bda3d2ce2516050bde95189a111c223540938b0301a22bbc58089f514ca1bdc654963d15760f443ab90030ec21d8cb0085a31a4a051c8a58d5510a62d0c454886f11621e945548ba5065a4814a0c915705ed1e962cb86190a3234945d3803529661e943a492bd084618d4a738980ac0303440938aef16064a8c4d08abb0ec61d841e888d515ee19ec5808a3113ea299437b85f315b23e6c6aa885311022254b1f87351596096c23b8ded0fa2262c4c48bef2c825804109564180120ce40ee81a2ac7f1cc454a835b297958f60688127254626846548b03200645365b38ba713020afc8a64ca996062c0437b9485187632a455d52a3824e52e45804ca9ab864a8caf8963d1302147ca808ca8a547059c9518ee5056e1b941e2834313014a8e0b38b030fa2262c7718aa9067a315c1e281bb057e26042cf80d50c420644951563dabe2502c4c082bd0dc958de1a183c4abfb0adcae18fff0dca2602a79c3010f7140c618583c09fdf0cb44444fb9855e0efa5aec20f0b4a340a3d1c785206116966398c770b4a244a370cb5d1fdd049e09394f30dc21cc437b9636809b15dc424804c824f049c3f686e10e62034437b8737006a191ca798af315d62b1c33d95fd0f462adcb1e8ccf135e26cc45e883d2c622a94196963f1f722b52b1fc9512c7e2e6ab18c0352c6251dab1fc2db145227b419682091116437c4b390bb0ecd58f6312963d15a91e8e01a96392c7e14647e093370f4656cab1fd639279157f6370873129e62b1c5798647024e57f456a8ccf135e3324a2d563d88ee29744f687370fda2d241658ccf135e26cc721883d0b5a42ec338817921b1)) (q (ReplayFast.packedGroup 6 0x1e0413c874f05ee0d6c039940505161bdc44184f70fa2262c6128dc7003a0cfc1ca8f409b8f52ec1a08dc689ef1cd4260835b00e601343c082790e9e0bdca02828905161bdc9bc95f10cbe00bc3e9840513122cbc27b95970fa6262c61289951086264c41e8989198a26445b78c3717de4a44af690a50d6219ec3b193b0a6f303ec03982c12bae538c048861b068218ec06a810b0fa226245978cc521fe13de5689615155909e617b835b00e65014144804d05161e0437b87c70f921a7c59484f70e621f444c58c25297603d40af861b0c3e035432f874b002e0c8c984880f062a09e4a4d811e89ef1bdc27b87d113163094a5d8dc781ea574227bc073045e1bdc07d8371227e06143e8861b01aa262c4c889890c76042c5b78b2f198a43fc2ed8acf15a22a1c3e18a2286b70bdc1448035009a0d6c03c85191f821eb49bc435b8dee0134145835b0fa2262c61282f705121e047ff8dc70f8e1a7427b8b2929761cc4112832528ca00bc32f801705620c54175823707921fbcabb54658fa2262c61294bb080a100400b956d232b0f24aa64dc78f023ffc145951e89ef1cd42608055009a1e047ff82cb0dee0a2c3e8898b05ee0a2401a86790f8e1f2434e84f7080a3094a5d87d3072a371c4c889891326280c4708c3716de2cbc66280c50c3618eca9091952c2d13de026802f102a40243d684f68803197c689435b85ee0a24026828b0dee0d6c3e8898b184a5194b19807908021f1c3e485192b825432a32c28b0f023ffc112949b14861d3c3a695a505c65192a4dc3870d3a50ac07894ba86b70bdca4d8acf15a22ab4543835b10f9526e0268781006a0a2439a949d00f23ffc16582f705161bdc3e8898b184a526ca8fca430e9e1d34ad282e305c2519629094652977578c4c254658b3e519400b865f0c35526e37b804d05161cd43e889951086264c41e8989198a26445b78c37131630945f784c10cf2310c2c291952b2e101401795ed214a18ec5dc876128a723d49c7519597de20f461291952522429435893b18b0a47b462195ed214a2ee43b095391876474c6d48dfd150544fe4c28edd127d0bde144804d05161e0437b833d05ee01d40b8807302c24f849ae92f7080a10a4a5d82bf164a147c2908985004625a401b88db126e252c3e8867b131626444c4913f16de2cbc662858508f211c43b18bb910a6377c75d42f7851201349ab945905ed4d5e01a878100f214647e094bb0f5a205217bc289006a01343c08735293a01e497c8fff056e50649ab86f7009a0a2c39a87d1132a210c4c9883d131233144c88b6f186e262c5f784c1067a0a243c080771ffe0adc1f6941927b21d3c59e933d130a25a401b88db126e252c04780911292101433c8761227e45fc71e84710b0a474c4c783370aae19247314289809a0a24145c81f0aa50a2602686f705122b5c17b87350fa2262c6128c3b155a514c14593b0a8a70cf403a81870326547c9ec92f714863fb621494c91fd90a2e83687812c660a2c34f869d1e6220546f480230852005a7f6c01b002e008a145c33d20da1e04b1986390f8e1a7c34e851900461d44a7380f102d2526c06a82bd0066197c82c4289a0da01343c086f705ee1cd43e8898b17de0a24a2994051fda064ca8f874f2aba0cfc1455585abd22b22aaec193058202441a0828aaa3f064c3e4828a9fdb41b4a0286f70fa2262c5f787812c6618e43e387c90d3e14649bb8751005e0b04304809120163fb406a5453867a4ec40c9828aa76341b43c086f72c6618e43e3869f0a321d4415e945308524ec4a7386211bd218ec723927ea8a758cc34e869f006600bc31d865f24fe005ca294289870e0a24a8f8191032606341b9828d0bd60512a8fd06d280a0e1c3c096330c7210043e4869f0a320daca8687512aba28fa144c33d051206440c9950c85130cf41c3906d0f0258cc31c87c70d3e146429e875105123f3c7f6c0d71bb90a26144828d0f72539c017865f24d217ac98a42f7a0da01343c087311fda0bdca8f8191032656243a78883072a0dcaa8fd06d009a18e4a8f92fd8a324de217bc73120da013417b92fd2a3e01d41ca95beaa3f1eb4398805520da00d402687812c6618e43e3869f0d3a14643a894e7005e402427bc5ef09ed3fb6398804d2a3e41b4a0287812b0a06440c98fed2b121d3c44195df06e156263e4869f045e559aac2d06d280a1e04b19863908021f2434f8519045e1d441b882c12abb03c4048551f8dee013439887d1131641b417b951f25fb0cf4ab3906d0f0218e42bf8f3125f9547e612873120da0bdc19e804d0f02559cb1986390f8e1a7c28c8751057a539c019802f1782197ca85c3c90fde3a7a4c7c8f5131e1d8c5dc938ea9cf203c9d88620a98333ec1dd842a821b03f4086548b81be2cd2a2fd5c12579239647289baa11f161484754318b8e57e48d09438a8330adc372508fa0f2423a9c5c169012542662cb8f7d8bca170a6f2c6290fe504362cb810c96f314649e34b11881a0f2c1968b108aa74dcc3f9428fa58e12ac590838082ff0afc0ff41278312062c1b640d194da30ec53e404d824e154c3988acb16f2013431d8b0115ee1bdc06885970c4a1fe41e480350fa22624662817f155245b43e18d3282ff2de40688625006a165c2a9873110a1034609385530e622b2c12d804d0c7603445778af70cf6) (q (ReplayFast.packedGroup 6 0x2cfa7eac65f0cba4e7c30395cb22d122d65a087ad0802165c01a804d0f0222d45d3861b1f82373245ac6f71682300413c804d0fa226445b7898b18ee309439a825b103e0ff43d684010b2e00d43c085f3273e188c1658fff255e3f5497e8af515da2ae4553867b07960cb46b08df7040252ec9f380af053e00bc0cb899510862624597898b11a6101421f8441073e3eac0e788b4a5fb1bdc13c8b4128ad3f563e8898b184a165c3c091691faa147c52184610ea21884a608032a55f10049cf86f7168209e402687d1131631dc40f83fd232a0804aab8ab91ac22a9a948d55b0b2e02448ca807923f3057c07b85c5032a17940ea519585624f9a82bc65f0cba4e7c3038a0b2b961a74ae24dcd99f653bc95e4c01809a207c13c8b410e621bdc6e64b41809a207c20082790f021bdc4de825b0e622d0431d865f101e57c43e8898b132226244c98c6318ee2dbc662883d11ea30046ff806112f625e44b480371296236c4c284a71a660f8419587630cf6477436c859106a2076c8824c01a73e182415b92ae9683207c3c093db25d2570c1658fff056e1d3c3a88ea50cf2147c20284291d3e1f448a084c7002e0b3c4c88989132a30041f0897b126e252c5b78b2f108632f43b09275087e0bf45a049bd8802165c13c804d0dee1f644de898b273e224c63b8dff00c2197caf88979129625244c283e120ad1fee5e0865d0b0113de03a807705ed10063fd8731009a1e0420084f71bd23e8e6eb8c29969218a45bfc32529b513de026840109ee1fec39882790dee1f444c58989184a3314ac28b7f17831e04409440189ee1fec3988279009a1bdc40f87d1131626246128cc52b0a10040178b7f8c76581c57a945b15ad018634e852100c1100637b8279009a1f444c58c7717de13dc40f83fd0f5a00d43c0880f16fe3f045d384012be21a7c7ff8cfb036258cc0ca8eed01ae377456b8a9b1c5a2ab2200c04d101e1bdc13c87fb0e6213dc40f87af16fe2e9c3d680351f8210143e8898b184a262459783fd080230a4a5d94e30616186c7768fa302be41ac03c81d305d617ac146813d16c603425bfc4050fa22624597898b184a1e048368bc117ce52ec9bb93750b3e1464307874f00f21f240c880d502163bb41bf44f78ff61cc4026878116fe207c27b88192c72375a27bc81f0f021bdc21384292be21f444c48cc509ed2dfe3fd873104f201343c086f716fe1f444c48cc5102a1e0421384292be213da5bfc7810dee1f444c58b7f2522569c8fc935702c24abc15e802f0cba197c6ff801b232a3a7a8fcc7812b4e3f8c65582bd005e197432f801b002e47e2948c4270852203caf895c325222c948fc52919fc647e42cf83451e2a1f328fcd19513093c563e381691e2a1b928cacee312f12dfe3c082b70e9e1d4428f8293084e10a48a08ee31d3d1fee13c804d0dee1f644c58c2518ee2dfc3fd8f299692375a5e0c69f0e9e1d340fd8f288ff709e437b87d9131630943fd8bc09b9b1f644c58c251783581cacb47fb84f21bdc3ec898b184a31dc5bf8735006a01345e0881f29622d243fd4bc184f21bdc3ec898b184a31dc5bf804d0f022f049ab81612522373432e9195009a4a446e68dff0cbe19743c091f9101e0f2495782bd003645048b5905712954abe3a787c9078d4a46af8842913fd47e602687811b9a197432f880f19560af499c8e9e978301343c08fe3178237a48cac41f10292f060268781232a01d428c95e12c661d443e387c929ce2f028cac04d00f205848ca802f1b9a10a4af85195901e181c9ec87c91e213736026802f083e147ca80862096ff01343c08fff137a373440f8de91026205432f8b7f0c0e375a5bfcb7f2282006c00b937d275a277c4a54dcd809a26f43c08fff04620ff46e68de91026205432f956d22d3006c8ca4dcd809a41b44de83fd0f023ffc11893e7056230a432e865f1d3e006ca974c29974e00bca5d8d131fbd26f602687811ffe0adc59e874f0ea2147c1498405084e10a4abd42939df200ba13cc2790dee00d44de87d105260d7e039916885271cc401a8597009a0a4c03b85190c464d5ca2f42938b2e01e4428832528b21e047ff8989165e262c612859705160a4c1e482e3167a1d3c3a894bb0f92181c30780f901aa3a9408584051852373455c4293844a3ffc17582b104b20a4c1b883411d321484a5d429381fe03e402b94bb05260d7c7fb49bd84f21cd4aad89bd1b8f52bc03c49bd809a0a2c13c8735006a36744c58c252ab61e0437b8fff137a4a446e38815102637a4aaf865f23f14a46784955b0b2e1e042e584232966570431d8521255d371e02687811ffe00d41458dc7006600bc32f8a0b23f3181c34e95cb232b005ca5d4dc78e6a3c24026880f17ce52ec1ca8a06937b3ffc784833d27c24be415b941929a210142138429167a4cf48b587d312d225cc08a824111072624597838289ef10a44098de90c7653341adc017098e008ca2d897a85ef4bf403c42898b3a26f213cc289009a0a2c3c086f705ee0d6c039940504f21d3c27b87310fa2262c4c48995184a3314421888305820cfc10d95f10cbe00bc2028dc715ae2ab48ba8a709b8f1f444c58bef1bba035c8ca8370858352ec07a82c0910701cca02828b01f60b0419f963a858301cc16095d72976538c1a0861b01aa18ec08590ff0bbe47e456844f7809a) (ReplayFast.packedGroup 6 0x31bc0638d3709821cc47848a8f23f229e4324864503a21d8c4ca8843132620f49a786770af2245448b885b16860c640e64d378b2e1cd4428939f0c460894afb8a67070e035c7ea4ca98032006c4a54b398eb62d0a50fcb5d16721cc46bf84c1143e013413c89230dee34dca708ca915d935fe23f804c99531f644c9883d131233144c88b6f186e262c63b8bef29c2363c4f88a2d14c22bd456b8aa71526489423885850eb650f46bf8bb901be039c6544d378dee1f644c58c7717de31cc5748af11546296451289e915a62a3ca57820f0b0a1fb46eb9171209e2d2423882cb1a6d2ce60268b5d167211fe6eb847f16912e8e5748ad3158a184e23b861296731bdc50f87d1131609e459c4a1f8dee2e8c39884731b1609e450f4ba388e6362c13c89230dee1f444c9883d174618ec47a919928ca1f444c9883d0c7623d44c48cc513222dbc4c58c7718c6501c8b9875713c22b0454f91dd094e34cc1f086d90b221d7c00a9104a33346643e84ba38dee01342398d8b0fa209e44918ba329ce506457654e7931630946004ba38fa226544218989165e26445b78ae915e22bec56293550ed61d8c40c8405233219145d153ada75a2b029c1c609270553863ab9574a9832b0465e84a723ba3d543b7961aa8cb26246628b2f13222dbc4f88af515922a9ca5a91e5094e4bbc8ee85910ede3b9a8ccc993107a23d44c48cc513222dbc631892315d22bc457d8a2513d22b14253876323ba34cc36c85912331288e00f852488e7013440f8b5d04f2248c37b847309821cc451194651b3a262c4c889891326309461b8b6f198a20f44c794c113c2294450e8ae715162bb45678b77287a09042c287ef1c9635347cd94d18eba36a2a60c04d132620f44c88b6f186e262c398881f0dee1d5c4f88a2d14c22bd456b9225152650f412086d9138e12ac9d389d3066a377c6c488530c92430a4c7c993107a26246628b2f13222dbc4c58c2512462ba45788afb14b227a45698a8f0ec216143b18241131e1b642ea83831f36103c91d547396ce41b48995465867a1cc401a881f1b3a3c244c9839518de519477bd2bd14060dbc10f939e944711cc398804d103e09e437b8a1f9dee1f644c48b2f13222dbc4c5892314462b9c5458a9f0656287a511c7d913122cbc4c88b6f13161d5c57a8aa715260cac5114ef795f62a8c35dc3e1171111ce026881f006a09e449186f71dee1aeca3984729d6f33145738ac1159e129c2c28eb729631b641bc8888a8e7165c42846bb809a09e435d5419a8321f4a35dc6f70d761f4277bc04d103e09e449186f728e611ce6ce898b132226245f78c2516de3314a588a2f13c2294450e8ae715822bb45679545275a1fbc7cd8473197a192432282dd1ded52ee3b8885a945f1d5c56b8ac908ee28baa59c24506f952c65748ad3158a11dcafa4b399246526c59c94af95f652767718aa2a9372bb47718a9e96731d5c4f88a2d14c22b5c5648aa70eb62ce2a39c735009a207c5ae8279273e188c6ce899318de1aec11295f714ce0e1ca32c0d728bf3f5461487571b8a29d2614cdc514f91aee4c58c25103e248c37b86bb185250664c48b2f13222dbc4c5875713e2298457a8ac9154e4d54253832b25de1dbc36c93b19226163c2c88b20985353845764c018eae53825d1cae915e22bec5518a59144a27a4a06876124ea091c6c04b5d98521cc40268c011746362c37b87d1131631dc13c89231bae2d2465f8eed16ba4e9c5678a9b1f47277c5434b5d9dda2ac45568a8316ba2a5a614c04d18022e8c37b87d113222dbc39a8c290cba197c9ba8fa2a75b2b9ca2d8acea6f32acc55594891a654dd63b5878f098e006400b801b12f64d544a54c29809a300439a8ba31b161bdc3e8899116de09e44918dd7169232fc776935718521dac9ba8ae7197a2b029bac7d113222dbc9d38ad126aa2af29abc09701321e342158818a673007c01084651d213786a43801b1bc14bf619983a2974709e45d14eef98ee0cb41e58f031226005477752af8fa248364c58c25075530060268279103e2e8e4918d9d131626444c48c2516de2cbc9068afb18022ae42038ba2a41b09e41d551f99c4e29e26e8c5851ba145aeb068a8a9fab371453c4c018e62565a5d1cab915ea298451689f1184a1bdcac28cbd0ede0ccc9068eba96ff2ae45538b4187960cb48b649bdab4e024245ac01726fa4504a78916a8803165c17bc61b29de172a13cc40104f201343c086f7116a362c17b89bd0e622d0403088130c76197c6ff95f10fa225ec49b8979006e252c46d8985131626244c983e1065631dc662883d06a2481417c876123ba08248619159166d2d063c0939f0c461fec19287b885ef013413c8401116a2d045bf80610cbe57c432e863b09ee1e0401a8ba30e625714af8823107fa01842cb8091180247e417b4c0187fa1e04ab6881497471bdc39a85810fa21ee44c589891326318c1918c77198a20f474f88f517452dfe32f95f10cba13dc3c08625273e415c3988b7e968301345e088b5880200d413c804d0f021bdc40f87ad16820ff46008735116a18ec32e865f101e57c43e8898b1312264c6318c2518ee331441e88f51faa01847e0919517463a7a8cac091232a01e407b92bca32b1ebc8ca82b128e52e8e00b937d2282131c4bd80371296236c5d191dd1a661d8c85e82090b22)))) (q (q (ReplayFast.packedGroup 6 0x1f444c58c252c1e286c36287ef0f920f2433342c18cbe1974348874f0e9a158429086110c0e35dc3e8913f1316262400b8c25198a0ac4b1982c1142535de4288a128593073439180c7009a0b2440f8bc11bae37549ab8b490c5218ac17382e90b021b143dc87c70d261e3c0178de10a4a4a22164c04d059200ba0d6c1ad0302521a50dc22b273e2142164c1cd0e4a031c02686f714360b2457a8ab915f62a4c3e88683131d2ece55983d125f90b26164804d176607326a2c5390c41309e5568cff20652ece0638a1b0dee1c8c3e8899119fa09e44c58c250e4a56143e88989198a26445b7898b184a1fbca6295ed05ba3cfc01685331cee1a0c3b8876f22e63ec48c4864916890ece8a083d726f90b2602683b3080a07343918725018e37349cf8a1b05922bd455c8afb15262b242538683048243f49b642c9809a07340638a1b0dee1f444c58c250fde0f24b03822b0d8a55b434a88130592351250dc78114350ece0e687252b2e0ecc37b81cd018e1c943d0872314361f444c58c252b0a2624662899116de33f45f795ed0fde0b7479f875d0d0645cc6bb82ed04f2129c65e8bb31f621b643b78649184e33fa6bbc6f7039a1c8c1d987d113222dbc341917313163094ac28cfd17de1c9413c84a7197a2ecc36c87710ede10ac67f8197184f47245a243b3839a1c9437b8c2715ea2ae41d98a92984f07340638dcd273e1bdc6138d7704563b84ab64d77ac1e3672613c1cd018e37343d08a1b0dee309c6bb4dcd9a4a4af40db94ee9aef4e7cb0387ef04560f2436293e70d2a0b2250dc6911df61d3c51f86c4839b013450d847f039a013450d8d77133a5254149c2bd0f1e109c3bd82930ea1371e4ce878f084e56cc6ff8d8f868a4e0a6bbc04d005e01340e68a1b084e10a47d48aff15d6406450fca430f8e147cae19580943707340268a1b156e2bcc575867b1aee287ca0e899c943f207c6c58ad50b0a4c9450f4d77839a013450d881f1b162b542c28ab715e62bac33d8a5d13da0ccc6bb863b133a20446bf8af91116222445d8945123e129c25687591bce375a6bfc30b0ea2181c3f94d77809a207c2028d8b0dee2f046eb8b49197e2bcc33d8ad50b0a2adc199891312b624b44638a5d145227b49008bb91e492f0640f8bc097bb16443248b209437073455b8aff07a22bcc575867b14362f7456a4d37956e0f445eec7ef1ba2266a5d1c67b0fde26844a8876113362f1c72184771736169c2d687630f8616241d183a102ea07745ee4a1b839a2bfc57587571435287e37b88190ed632f436b8ac704821cc45484a1b839a2adc0268af90f02286c5e08a1f10292d761e88a2f91a6462a50fc1cd009a267432e878115e60c141858a1f118e583454887312611287e0e68a2e943701340e68af90f02165c5798aeb0cf61bdc01a8b5d12b6286c32f880f133a57c450f87352ab62e8c6e38df72b96024430384229747197caf880350f020ff4118905700c24a4250fc7af0dee1cc456384a7192208dc18a82b1273e501450f4a1b809a073457c8ea5039a2bfc57c804d15d62d744ad88c7006a1eb43c08ab715e6286c5d1960d15212e8e57c8be7273e3ffc4c180350b2e19ec37b8731158e129c9aa8c9105fa2e8c112834101f23f3c2f885c8943701847e08a1a97472adc552832d080a2be451489ed273e2f9ca6188d705963ffc4c189a103c602bc44582ad0b1e3b5a5aecab7145f420457f4a1f8f5a00d47e085970e6221441fe919494373734692498f93122cbc4c88b6f131609041998a1a8ba71dbc36c83331226163c2c88b75164219247aa44d38eae3a7a239c4ab270909e652a84d3148907365ae8473143e34dc0e6827912461bdc3e8898b132226244c98b6f198a20f45178731131e174c31d88f51746278450e8ae715162b3c5bb9545287a161487f876f173a25f408c8ddf10bd2e8e31d8757174534de65f8b4919412e8e47a89f1145a2bd456b8a93244a161487f90c3287a1d6c5dc81191689174e4c78a2f0e6213040e686f7009a11cc3e88993107a26445b7898b184a287c1a48b5d04f2248c2e98ba313c2294450e8ae715162ddc576943d0ede1fbc7cd82dd29a12e8e02686f7072e1d5c3e8899510862624662899116de262c5f789f1145a298457a8ad7152648942c2943d0eb638f45dc876b103210148e98f4a931f28bc39884c1039a1bdc02684730fa2287c13c85d3131d28be0e686f70fa226244c88b6f04f2248c75b86f704f2013423981cd1746287c51785d3a6e6375a0e6c4731b162d7450f833d04f2248c37b81cd1aee18ec6bf87310fa2262c4c8898913262dbc5978cc5107a23d469b89e115ce2a2c120943d0db2174c4be85db066a0cdc6c74d7f8dee1cd43e889911312264c5b78cc518de20f46bf88f513c253045734d77839a01342398d8b16ba287c19e827912461bdc6bb87310fa234dc4c58991131227845288ae715162dbc597943d048238f436c876b0ba620644be8405066a0cdc1c18d8f8232362269bc6f70fa2264c63780c71e120e5477b87571a6d35de37b873504b61f444c58991132626546128b6f18de210c6bf89e114a228745738ac115da39dc3b8876f23121fbc16e875d1aed35fe2cb80c710a24e7c3118757044a57dc53383871a6f035c61441cd88e6362c50f8b5d04f21bdc5748a59144a27a457d87d11326) (ReplayFast.packedGroup 6 0x44128e4c53d0f7941063818a8a9cb3013408981070b2e362c31287db2521041e026872f020d1f8672c9372820f4724089804d2082253c40e881706261cb45e080591bae18a4315842b218e06c40db9373020e4f8c3f09558a7c71f9c09d85eca6e7007c2cf8fb10c414726089804d2082363640e93731b1941060268721009a1cbc026872d27c647245598af715ce2a345508647208146365588a9f15de2b3c8c68a74a0bf19ec82f51c9a7c654dca5b812523914f8e02681132713208c2a94999933249d2897d12f197917462e893e2a70b0824456537b802e252a997cab915ae2c0c53e8aa7264b567488f41cd839a29f25f8cad917e229fa97ec08f012602446f052c384464b0a055c33f015545ce23b8aca99534f8c4d74b9b802e32a2089c04d0e5a1c8439780590226335c5cd8ab3151a2bdc8b98647024a3974667841d066626bc4649270a5d337ec64a95eca2e72e6c0898ad1009a1cb45618cd715ee1c845738e3b88ee191c5d1ce3b1bf52e6e026811319ae2e6c5818abb0e5e2e8c74ac9a118752e8eb088a949737013439787210e5a2e6c55c8ac9094e2bb433d917315252e6e089804d19ae1cb439780590e422e8c5cd8ab10c8e049472e951497371cbc390872d0cf62e6c5418aab094e191c74a8cce973701640928e5d1736191ca6b8a6ea3d3319cb064b9b883a129c5cd8a69066647a2972c64729ad397607f838b0bce4b926dace350705326672e895a9737129c33d82c0929b11dc64c83291112253448f8b9b1b6a16aa64cc47706da0dac06b820119314a3e0f68044974701343968ba322f64722666c4a71999472655692e9155545ce6788e959c664db25d1c04d0e421cbc5458ab12c264292089c04d0e42465402691c90e5e1bdc089962687ff35e4ad54113a392013439090030dee013439687210e5e47245d183ff0b2e248c9ff9173156a27a45128a590c8e3bfca3d8125200e191c2538a8f14b228944f48a791d2a4a3c23a899b0ec6422c8a58c8b1aaa26bc6648e2f0bbe08fc089885aa2e71bdc02687210e5e47243ab83fe974701343909195009a1c848e4872f0dee5214ad4804d0e4247243969485282a248c37b83ab1342266c4a88e2f17c233048b992fd17462b14afd89ba97471d5c55a8a591e7e56345d152fd95d2568c4dd52e98c8e3572948c0350b854a261e58beaa4fb41ec5545267958a1db45655225a91a2bba8fccad30eda2b628e4c04d0e5e1c8439686f71042204c3b591c923294796ad88af0a393248c8cc913f13420eaa89fc8c91c5e44fa8cccab915920d6c549519595e2501c57a518b90d21f145b788cf227f32f45c15105957a0d6c54350fd802e006c81350578c324e24310460b9692182ca19501981ce522a5acc11701be2d627e0c2210d893ec62b38524988b31143fc4f2595e258345474efd96c629e277bc1d114f13b5e01086931d213ade6e28a6c8a37025c00f851b02d61882732c7f90c360ba40c280789bff45046b0937c915b10fc22082ef033222b26fbca9f0cf62a82065c0cb1dfa188429c861a9ba32e9c83694049b3b285c42945618ac249f40484c05a73e425c170874e943f1f44148898894271e5c7ee47b186664dea0a1c1b10376050a149c51919f50a4655c8dd115ad073656b8d3d154d013602681cd018e0a44509847f143e267421382930f61287e02681cd142611fc1488a1f1bee11fc34887811809287e0e68291009a287c5094c05a5d2570c3a78fa9057e35da50fc47f143e3012509c291039a1c8c0268d9d0cba26743c78a13103e375c6ea8b490c520b9ca6d4de7a10224b26cec291156e07343918ac70e4a2a44579804d14262f0457c868306b5284e1488aff156e07343928a91187626844648617ac1a2bca308c81f1b150d6e25382c1ac1a2dc49b64291839a013437b82c108fe284c31d865d0cbe18443e88989198a0a4439182932b06006c1ad4611809a197c32e847f0e461c94063861105233674148804d0e461c9437b86951e62185a6cec04d08fe031c40787b18f620a42509c1cd0582284c02687230e4a1bdc6ce8de71bef01343918725018e1bdc14886930d2a1ec46bb84270c2f005c30b4de78dee01340e687250e460b045098d9d180b284c02682910f8e1a4c34a8c0528e6024a6cec6910f024ba4ae1874f05920afc6bb8017098e1f4449b803712f6252446d8023094e09044c889890b0a4b145b78b2f198a34cc0d4936d0db61f0434392671f76155c42f4d778852023c525c59f2b35284e026847f009a284c3918725018e1bdc1488695180a1ec45259493084e10a430b4a4b809a284c3498695180a524c0494a138d221e043fdc74f056e4f6a164c69114850b060e68723009a1bdc164863b0cba197c160881f1bae37545a4862905ce16043e887b9132226245b78cc51aed0b0602682c9039a1c8c31d8725018e1bdc1608a130fa22624662932f1b3a13de348878109ee1fecae44a138c22292c5094d778ed61e3c00b84c70032006c8f2897a94971f444c58c250b2e197425e945710a2286c30386c50fde292c3e4869507923994af146118b2e1a443c0874f141635da160c04d05920734391863b0e4a031c37b87a10582284c3088d9d8fa2525c4c58991131230945b78cc52b0a57b43418fb094272bd457d8a932bca2b22308c1cd0b2e1bdc06387250e46)) (q (ReplayFast.packedGroup 6 0x36f2a55c9231225128e24e84a2a70336ec5385345957629fc5f18333249e36ea3f0c9af1c862db2305c56309f90ffe1ff8e590fc213ce41187f324ae4d1441187f30fea2d249c4925705ce1ed43c287bd05d21f943f1838f09e60a5c12c860b0d3e52aa6cac8230fea37943f9869316920ba41738e8d289e1ef23f0c3ff104639643f08d9524ae4d162f487e298cb248c7768c6513a229045598aad141a2aec32384131e19495e3148b490fea447e1738bf098cb1fac0924bf18f7a3f6c2c047e187fe4e2477687e11046396488f947d17e21fd43f98b490fc60b9c17485ed0f7a13947464bf1a712208c6ca8125235e248c5a483250fea1ed41e4876b17e229ac55485850c8e31925f8cbf11006462e87c89aea23f522455d938114d92f0e54d8a7116b346b463393128fc30ffc9c48bc11cb220743f187e5129e205c18984050ed61f3c2f9842b032e06dc3f087c70b0637945ac838d0bd22f0c88f8ab315622a5c54188a708ee2aaa6f2cde519c9447e4918eed2316447c550518b92463bb47f788b92c3e447e8c587c5182a233c8b54bc3a5222b425acceed0bda4dbc49188d5155a2a5c7668a6c91ab495c6298f91268a0f2c88f8a75146a2d647f7888b123e237445c88d5209e474c7c48bc31b793b5e44081528fc337a45e087f30c423b5c31487e10a4a008423295471ba956ce5b886daab3b567456c55b183a22392acecaa916062aeca708a7eaaf7392414d4dc18b223702a97c2231a19519621c8a92920b572c48251b984520e2468690a7853a0a6419182589a0b429c73949058d221af435f952d23710ffe1ff8ab915ea2b5c2c28905160651acace8ccf135e232466485d7095612b45308a2d13e20ccc75d4905920a0ffc6828b8d0f1e1e341ae8e9e9a0b0ffc56b8a2d13e22ae448286a3154e0cb46828b0328d6449e7ab8cce9ba3449c6fd4d05920a39641ff8af515722a9c1e58cd7171a208457d878f0f1a205c3418e9f052206dc45c8d0b1dae080468243ff87fe2b44af6899b2866161455989051cb254bc5508fef0cf255ea1ffd5d72b6237444828e592b66519455d864707fe2edc9bc54659cb22414ad895a928c956ce34886bd0d7e54b4115822326fd56a6ad986912b51575e6e895b1120a3964aeb948915762aacaeec4131999575e09295892b971a4435e86bf2a5a089c10e937eab1b1a44ac655c5968e20846a055b1aa5e56c2ad9d5b3187554be72c8821198654baae1cab519a256fe3419280ab63374448295b12a5d56ce4d08e43015956c672c8cd7171a20843c7878d102e1f94215838d036e3b5c3e3859f0b3a414c04786bf04420c9c3de55a39192222c3418f24ab1b1afc35e952d2a8b573c51f87529e0f057c06a45d1865a581c82e8f07134219142e854f1871a1f926e8ce5909825514ac695a31ba22aec9c7c647291229044e88ccf135e26b44d98e431992309441e8dfb0bae1fbc7e6852f095a0f8c9c74dd19cb25634a788dd0984f309c61d4dd19cb22414aa2958d2b46560cad486910d7a1afc24182231ba2160c2cf8d5f19e226026e8c6911ba21f3497293ecab5330ec19990c4ab47568ca78c5e929e1568eaa68aacab1b5514ac6959b9576581cac8c64724b55636aa289051cb20494a6285e91aad56267769607218b26844cd8be107fe2f8c8628afca98b46bcac494c50d221efc35e84691e355626b0394c513361a0c5f095ab15f9560e8bd8a7ea35f2b6454d8a71214710348d790a3191556061c589aaaaf7279c78d91278402449a78dcf1b2c0d55dea54881aaaeb06540d881d4aabb1f340f886beaab30e344d5554d880e5492aa2ce59168e17a4a97c821102e241472c87e5171a1e343c78cd7085606dca97835d9042205c72c87e5171a1e3466b835d0f8e167c2ce8ce3011d0d760db95490c36188429c85250d261f341ae86c2aa5f0e3c76b87c70b3e1674640808e9daf186c31085390a4a4dcc76b552594e2547e8ba8c671b7553c61c587e8a7c712742b884f49d7319ec46388cb1192244c5b789af0b1e1644ac88c911ea22c82613c9a710861ab2482d3e31042205c72c840519ae248c6138ab915ea2b5c5768585066621a43e28b6f119e24145b1960d1d71309e9f18821102e2e3472c87e5080a1dac66b94f10712309aa8ac333249e5832613d51312460eac4d0899b119238bc613858511120ccc5418e3d0dfa2ac2a78d3e319ae248c1d58eed29cf268444585851f0d423e581946b211d521e2c29079999e41e44d6541999a219ec940507185d201e27bcd071199d241633d84770df64d547bc8904820b03140c18104a7c74f8ca194b6d86521f0c5b6836ca7d736242eb53e3a7d6535ca0c94d7290e4f8a9f5d3eb29ae5064a73838b071a0492a73ce590fd14faea6b93eb28315316a628b0314fe2aa4a70c32d25b15316a6d832d29825312a6dd17b154d535ea328aaca9a32c0cace9524a98b51ac70c8a7ca983581ca57d0f91341525e6ae8ac8a917492453f911f15514faea32943327c64fac2f49486a7c74f8c5815487a2f651ac737ce6f14f94faea32943306664fac5778be3159651ee33d84772a554faea19917b15da19ec9f5546595ae45ec56c541993a22904a0c543395662bd48bd8af6a8332aec55c8ab1280f4d2c66953ff86663c329f1caef17c630ec33d833325014a465568acf0cf6) (q (ReplayFast.packedGroup 6 0x11dcb0c48bf9b2a1cb42798c6484bf2c445e192910c760d2412f81250e5e22fc46a88230fd6495c3f948d5a90e2c0a45fc32d268a462c667425f96222f0c948865d0cbe208412f87211b2a2d1c3f28d430bd20e348cc425f96224a445e1832d0c762354a73910329e218ec948832d1786197432f9103065a0f2c45f8a1d275a2b044f08a511516329c4968931126a129c3818bef18ee33f45b7884306a226c48f986d91e063554009825f12ae216a45fc821182a1fcc3148b491aba16045428dd513be0b9c45f87b916de4dd2881d4f5159123562c285f3065a0d247f788dd1e06101c46a4d43865a29f474f83cb22061e3c7384bc3a5222b5c6ca863b1a862f0c56c95891c66333a6cac8230e4236543f1558990460d2456781250e5e1fac55e84f323f24d526a1cd430e4236545a34d438cbe197441189d914920cb431d8acf1786539c55e84a70df653c454389df117e22e463b8b6f23c2237c3f98dd526ea3244781860716920b8c6a1875115a5350eb0088bb0b221dbc6a154f190461cbca7854e78e5a17a45a34bc38692101c5e1529186924a44a448aad2b36530631d8e1914da197432f882126fa1e3c40a83050656570ca6084f7156153066ae8aab0e5a1ed2948d2912c2218ec8c38ad8a523539c32f9291065a0d24a60529190421e0440a954d08560c1494884f7a21613da948c7b50e5e1cb494854e78692562441094e72c1e58462c2940eac1f1c843f2954d22160e3488256018b1e12ac45d54e7865a539c1d546d188da1b442ee484f9aaa213c59f55fb910e438259ac40b1b792c461ff8af3166a1a0c57c867b020e0d2458895faabfb039c2d44b3587fe2b542c28ab7281e0ffc1a48b3515fd57eeac68aea966b17cc1ff8ab724162b545e08b34a25b161c89654538052514aa7ec59729f939fe37f8e7eab6f014cadb53b5803a4ed29b7c72326dd4d5637d9354abcb161c300544786fe046408b94469cc71bf47314eef807a3bba7a5d5391e9544b6014912c8cd70284335417b91ea05eaa7ed4fd0b85263e380898e9437165c50d534d82d24d32954c0a32551384e01f8e12a01f1f0480748d7865a235aae4c6912b914ed69da816ea93f1a8ca4f52f184524bc26d2c4ad1b494a7e015929ea0a30cf482854ad8d3652b29cac2412729572e37c82fa980b1a446025357903e4d5a0dad501036908fe37e823eaaff18ac3f94df380ee37caa76c5c12c49344e0df8d12a87b1a0ca1e538780424e1a9d0c717274136e61958db8821b189c08649bd8f3226f25f3cbe7174d53360df94cca757166c9d5535f8d1e4d7a046c59b011951f61cb947c9f831a547e054dd8ad212e29fcc33f27f14da604c93688a1714ac28549598d1e2562a04c81128114d9619e9364a24b1164892540f865a4a0463653eb8a6611f29c0c40b039649ba714c0a101461112335c1cb0cd64faa5d2c64910cf072c338450f9122219c2eb86450a1d2c461ff8e591c522e945e08b1113a229045598ab7155a522454b8abb0faa191c4c5898913262fbc63b8be1198a20f42eb90c323e24e0419783311916105c6c453819482274439b87ed2a462ac434880aca3e310543bc880696230ffc7148ba5178239642f9920b024a2c449c04e658cf647c46e44b1196222a845548647199e26bc6318dc9153e1a4465986bd043a089c241848d12f22d242cf8e6496231f544c58c6318ee35841008b11065a4e9a588c67916222bdc33d940ea703421456c520b93da28a45798ad5154a2c04a938585065a0f2c2068ccf135e26b44d98cc91116234c41e912b0d0a1a1ca9490c321c2451c83a4ba59c520ffc72c8ba513a229045598ab7155a2834a448ab5152e1f544c5899113122fbc63b8b6f17c22cbc6628d791576207c77690f525de482c55887f50fe62d246fd82e9146d482e34186f9209e0be45dc8d5510b648063b88247294d2e967148ba507fe48045508aa30d063bb4ae55201966a1f544c48be119a60ffc72c832d274e53b433c8923103e379259ac3ff1cb22bcc57c8683154a0cb42c28fef11720f2c1a98d0b21ea037c900820114ba28a42348b350d8e2baa5d2ce2907fe396456a8a9b29461f54196898b1312244c5f08ba515b21034ab44ba58faa262c63b8d610402160c19683cb06a626245978a1513b2207c9ab938102462e94567936f0d8e1a4c34a88132302008c3c79549002d2e962c887d5131631dc6b0899510860f2c1968ba505f208246e0886b115e55fc0754e2987fe537471483ff2416579439b8e59065a57ec3ea9161131627c45308bef18ee16146b090f50402548c6598aecaa47413ca9155fb865a39645798aff0b0a31b478d89a108d243e433c867b0d7a2baa905cad515ae352c54d4e299c520ffc90594dd956e2ae46a58a96a417048c1ff94dd241557e69409606a9bb53745508aa715461a0c2c295e9ac0e2684adfceed1115537619695bf22c22bd4a6e8afaab7f0cb45798aff15f21614adf8c6ca4172b5456b8ad113b2292454d8ad30faa0f44196898b0eba1d7c6128c7712fa452c1a9859122c538a61ff8e292416575eaa68ad69c532adc556948914da38a454b520babae482caf2caa52bc72a9caefd60f0fa9482e196920aabaf29ec53e916114d5482e96c83cb24162bfaae5d3a71549522e56c948b1575551e348868d0d7d43962068b2721ca) (ReplayFast.packedGroup 6 0x352416c95d105a28f44e68aa115362a7c5539407155120b64ae882d15da2bd433d8f0d160520b6882895d21fa161441686471c0a334453a89a1134a390c664883d1bf64eb42eb866d08d21cb42f493e2905b161466889a11336390c91f8be1189637ec5a98c8b08ee105441651af90021dacad3466b8cd619c2882c95d1b59396e34e8e5aa1fb2bdc577867b21f9440e80c8350a1fb2f8c582ccd12b6a26824aec7cf018e3f4c4108de912ba18ec32f94a12282005c26388d50032252c1958d5d2206539c6a1495d90423f4c40b8429160a3a7a416c6470b0a33444d089a51c86332441e904f1bf6310c8f688f5105a2572786caf515ae27c45168a6128d6104c1958f0ca18b3a7c00b84c711aa006c00c894b11b624dca035079812a059c30d86210a723f8c8368639078a06449a690750a4a008416150758a420afc0474dad95ae2b6469bce8919a52c164108fd3102e335ca64842921f9097e08c8117163d07a63948c0a815b2fbc05640c784be2adc0638b012a4e2bcc56a85851b4a333c4d788c91992175c255840d15e629744f69074820f08a4a9790a6818f097c0f48aa515e634dc33c867b0d062bac57c81070d1a551c06386c4820f2bcc33d8aeb0cf22adc56a8aff195230ec31d89a1020e390c4648dfb0c2e11a45828a909a6f097c0f48aa51a6e0a2c57f4d8d83a236ec6d08cea9a6f097c69b8ad4962307440e780e887ff390c2d4425f83d2097c3df8b1115422b4455983ff0c764e2457a94331876208497489a1134a269c79b8e43199220f44218a8d080e37742eb866d19d23ccc8f78c658a8e514a588c1e91622097c0f48c6499531a1c342867b0f7e0f443f789a1134a390c664883d1bf6310c6ee945b23da43fc33680b123de41fa632c3ff0c763634632938929ae19ec6d687c10f7e51f439095a913e229845168b03199e36946544dad95da461c5774c6598ca36546fb4d8d8d060ffc31d865d0cbe36b46c68beb90423cdc341907910421c8466187bf0cf243145f58ecd14f14316766927ea0f319ec3e0867912462bb4545954f0f0258345ae88c69b1b19e45518beb2281097e1ff863b03d2097c5688ab30b0a36347bc8af69b1b2b4455983ff0c762a8427b8d8d15e9097e0f4825f16232a5c556948907fe18ec9c48ab91c4229b45888abb082633349c74b118c76197432f882126fa3e4c3c7830529ce44345558d5d1561097e0f4825f162141d619994469f1b38d46674f2994ea3b366cd8d931b752ef65f78c25122638945b644f78b0a30ec4d089a51c863324445883d188637ec6ee91ed173a0cec19c90c30ce22cfc0e8886b01d1097e1ff863b177a097c9c48aa9199e161427b425f84be31926a8c2750f6d097e31d8d5104be39be1c58d7f8e5a3e3212fc33304bd35466a88e6f16053546ac18585107d3196a6d8aa8977b0ffc31d865d0cbe2ef49c489cd147a28248a08f93080a3bb47864bbd90420ffc32f865d0c7635fc79b8c65177a208479b95c50e422a2c1ad8ac0977b0ffc396865d0cbe20843fe863b1aa23e4c5de80170032101c49b803711b64ffa6a8d4091aa131964108c6523323b343c0881508563c6e182830b26113b3635183ab134223243ab8f2498cb20843968c650f02354440a4c659d9a27c45308a2d06663192766c6a3075626842c283332b4535fe2c295e9154d2c460f48a9b16224e24a6b4b119622363456b4b1190423cdcaa694e7220907a60f48af31afe1a0c57c867b0cf22adc56a8b110c760d242f9920b133a2f0cad28f2897872adc5e18afe9aff07a456a8ab716222bcc1968a2914ba27b431d8c649a0b35fca0e46cf8d9e4aca47dd5b5135d13deadf89ae84bf16144478913112226b4a2d825e89e7045453744518d22341212fcccf159507a6588863b0be6097c3df87c109e6288456889e5156613dc1e58dad15ee57ac6678ca7135e26b466488d32256175c1d183a108a2451c87081e920e913de2798ad10c762bd455989e50f7e33444d0905d1786390c66485d70a8e23ea279c4f70cf60d242798ab11b2a566c55c4905996628fc3a744f389ee1a0c33d87c10f7e0d244828d95124654dc39784f2920b0d2476681250e5e3c6c6fa9079120a43148c5cc6d15f541e6576917b15dd3c6e1a4918d298a5342766caad15b204948d7840d1bea333455e4bc38f7e0d24b038f1b20ba26840168e431992384c2eb44f7a0f2197c32e87bf0c7636b427b94c1157113de41086830cf61f0433c8bc309ee1e3c7c98305221a19e477d892289ef208400b801b003225fc27b894a9b5b208433c8d9512461e047664bc3a2062f0c1e88beb1b592f0e5e18a7ca20749fc96c8e9ea0f3197c32e8679294623545f5cefb1f25097e588825f15a21614559863b17d641e457b4beb8cbe19742638ab307960cb45688585281e2faa766c8152abe1fca5f5caf515a23e4c2028ecd14ee3654a7894e715ce2a345f58ac2a0fb410c4964d3d9a7a29fa817cd9b14fd235600b801b11a93e4e410878f102937d62f480530e6640bc33481bd03663e4a6a1c017003600644bd4c65880e3c325e1c3cb1be9255e1c68f6a91ab006401148bf9ce60d4c104907c84bf2c44948863b0692097c55c8aad1046365455888d512ae29b445f8d5d1555255e70c8aac91ab2ac455c865d0cbe4df4a0e84051d9a29b4a7394f11556))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x32de08784db0e421f3c06386b52a5e32dc5688ad915a6334c4d78e2f1c821b1c114958119fe2af42538c6a9c8314dc243853f2c6932de3e780c7021e1ad4390838b2a5e136c2a98585196e2bdc5818afd0d062ef44ad8df50d8e08a4ac08a952bb62b2a6fac537090e14fc99b8980996f1f3c063810f0e420e2c2a98b8b0cf256042c28cb715ea36de6698d95977a26b265bc5850826334c66689ad177a2b225c5c5851abe334a5bec57f09f120b6983848d1d19136e3e780c7021e154c19e86910e420b24875877b0d7e088c115882d27c24be403c84db08623f14047859f01ea4d32416c48d0a32121c29f9337004626044bd89690b0a577235ac38b067a4be4983836d045603ec03c4553867a154c1f88b7d08a23284314862b1692541477593070b3e05a437287dd188e0abcaa586c688a31a44a8281398d8a00d435f41338c1e0f0a087c82d0f9e031c228810f15421ad45be8af507c21fbc4d08e43203e1c845a38fd310421f946f481330272131c32f84291edd1ad657b8d951a6e2bd2087c7cf018e20b40878d950ed6114435a8b8b290e32dc31d8b8c996f0cac1f085851d1e33242eb86cd1115328e975877c97171dac7e98821171a37a432f8e9e8d6b1144416810f0b0a1ad45c58aa907c21c841958cd11342390c45e8dfb1ce611a465b4b8b8b0a191c69b907b0d221c846b146b58f9e031c416810f1b2a1dac2288585154e2c0ca3587212a1e3f2434890eb05921dec35f8b170e9a1d3c74f8493133e41d42cf834520f237d41958ebf14f9098e92282c2821f1f3c0638263290e1f3c063882d04c62df40878b8b1342114435a8ca3065633442538b7d0b0a2a4c21c824114fa1b6c4b089630e422d1c7e988211122233c6f487e528b60df474f8133027218ec2028f6e8d6b1f3c063882d04c62df40878b8b0d69328e668938e8d6b26846688ac90e4e2084a73838f0fc9098e5c589af04c62e2c4d789a10d6a36da365ccd116051ad66ca882c821f043c3e780c7290e043c5c589af04c7337c554410f905a2e2c4d789a108a21f3c063810f1c82098ca048bb484c707440728585022a33ac9848875165e33142ee86cb0baa11b2087c82d0e5211445c589af1342043c2608f470bda2d1c66f87290d6a328c1314f47a812390235ac91f173e1ad2720cd951b6f334461e46b594ca27d42538ebd197a1b6c6db945b0d6a3d926dbc679015a24b2131cd951605043e3e780c7105a11445c58945134226bc087826319be4bda61ecb0328d6393a131cb7d2ab23344564410f84b616141318f4701ca074461e891f12522e7c662887f11863af48f691511b6e04bc0878051108e2cfc343832f0dae076c7204c3d99463d1c61e84691b2a43ac5818d7915f53d1e66f8a7e84c72df47a3892d126a2fbc43f93ff04c62ed27a3cb7d1e8e24a443f93049e8f2df47a3896118de4c1666893fe9e8f2df42c291ed0d463af45da826303a230f49ff8a611e8e4fac43a832b022a23b45979242a5ef55645654ebd89563af2850c83d1f9932de10093050d852e2e6648e4308a2161441687cf018e2e2c37b90a125ee2aa4895810b19be37746af80d70f8e1f243498695196e25e297bd0a117161144416937b105a4bdc228537b87c21bdc72185851bf611a478087ef13362f8466f937b15f94bde721858518864bda850cb8b08a220b43e790a1018d4e3e37b8a9310421c0c3f28ac929ce0e3a850ce43290e16146fd84690dee1af433c95b4976b3f4c4108de9286649fa5c5ce2f08a2161441690a117162ed45548a810e42337c6af86791c792ed62288b8b2142390c2c2882d18862ed497bcd951992232497b4bb59c86310c5a98bb4a1d71c847804bb587c21fbc4cd89a717c2210c7148cdf21d62a525c5c7cf018e521c3e780c7105a11445da8e2f1c8637ec2348b8aa1d738bc89d88c904824bbc36d9275081e36225c5c721168e2084a7387e50d7a19e43e387c90d261a5465e897b02d22e2a5dac7cf018e20b48508e4308a2310c5be887927fe38bc72182631bf62d4c51a8a6908d21c847e9882122763c046f48a7924fe1a0ca1e81971769428666484510b0a20b49c790eb1552191c6998cdf153226ccaac883d214143ae9c7882d08a2528487546cf86561b3c58254a19b2a390c6218cc911921614a5092f794c22c0ca3592f6a9431ca47178e431bf611a4aac8f0119a2266c5f08cdf159639dc57e50eb88a24e3c4168d951c86328c66490eb00d1328e1318ca314fd4e3e228882d0f9e031c5be938f290f3f4c4108de9228250ce32f8429102d4e3e9c794099042255a9c7c879271e4ffa697c32b1a5d4ffe53e80e518514e3e3948e430b0a098c6fd84691e0229e49bdc6832b69114641687cf018e2b4454d934515b209849a28d9515ae0f8439088bd26f611448fc537b9b2a2b5c9a28ca315b14d167e988211bd23fb446a865f102d4c266db920721fd4bde2eb84ad09560cac209944696fb20745be4ca399463342974c42924ad4aee9489257173626f64de834502d24bda92bc16713fe495a948c427299210a400d937aa4af025432f920b1aed48fe2f48d578e66355a905c521057526f63cc82bd137a1a748f7c5210ea94416019851f0f2e2e4ca8092ba9fdb109c7f6482d8f9e031c41690fd90462df2786c51f0f06396c5c9809292bb0d147e292451e3e) (ReplayFast.packedGroup 6 0x1e249f5843d0dd612dc0498343049a1c549828f4ea8cb51ac92f85d6a8a31a6434d868f289f265ca7b8984a3af43f4525810f0e2a475c01083431a362e1400c877f02ce49141e083c703de07d437884b9289e01d40c9892ea89f100c7a0838b282704740eb81c09e8335fc7a051d7a1fa292c087871523ae01142ce94131936117415d86210f1605843768639060614f43db4045808a011c37854138c32186c0b394071c9311740234c9ba1fa41b408787150de21bac022878b1c92167416181671da2326a591c4b71645449e567864713c228748938a9e8d6f1adc56754098132025c2ce91ff0c31495e1958a9ea3af292c92b89e30036006402391d69b5b36b454d51d7a826574a80dc4b3270d2e16376825103ea475c9d141338c524f1c5a482b7026518765c287cb28a214643fc901b0c392e163e68b850ff1501e3788e490dd54ffe2b385630dd54fae376856b0de13f1e30e8fc7125d4ebe2539276a4cf499c561538faaa23a7a9bdc56309e94dc61a1951b077e0f1c173947ea6bb14542a05345a03e1b941a18090a0831a4c34a8090836b292c0da8c818d261a5404941b5990206d42418092993f0d1464f4c15982a4104560533b95822b9caed8a8a85030a045745041a0822b9a515cad715da2b245538a93145629f2982c32705be0b9c1df52f780621102975c32b25ad4b7657a8ac928ca29f292bd20b02ce292c4ff808ea417025404b920aa45708ac1b8492b871a24aa8fcd1f915a148a64c0897b129225fc4b4870328e146ae4f48a2514b22d128a8c9e1143a29445a250f3abda2bd2862ce1501a142466679557135940c634a933aa03f40c41e250038f7a1ecc18383269fcb1a4c34a80229f9b48a496a4f81984a240a7b7c34323553d1e11990a69e2b29d496d8a9e9e1b24742bc490399a248cc4814e3794f21d5c53a4db78e5246e26cac2c30785345e31090f30c35344e20995b098fb1fe428a93c6987b25945a4482d88ae1af23eece83199d1dee3f893c70a324cda099c1332b0d136e71b880288e73f946b4411b9c86222c2d38337066a48aa087c10f09b6046c9c49415021e4e2426d811b0f9e031c2398fd3104237a4a1995548aa70064a8b44738aa6136c087938902361deca89877b08e60e2c35b8757200627a452c94068ef72c0ca878f808d6f2bbc3238ebf14e9154e26d810f2712046c2bd8553282915ee4108f368aa7136c087938902364654087938902360e2426d84738aa6161449184731b6e400a239c58513e22c0ca358a61145a2bec66990910eb61d644d789ad1366332441e85d7218611ca2a9c58512462bbc57692251b2a337a143c337105d046e26d87cf018e043c19e8131023626f49a2882119ae1e0472d85851bd2205431d865f2522005c2638d5d1c4225eca738bb482630cf434f82bf0ef61d3c3c1801902ce0f14af092f88237043c9c484db0f9e031c19e86b71a260a1c7fe87cf018e043c19e84db27121adc0988d1302364ebc143863b02d210c400b92450782157c19383c90f721edc7b7872d0fba3c3450180d718fa377208dc2870c7605a43e3833d032e046c7e291a507924be406b85271ede30f42c28cc71bba129c48f8cc52bcd0a1e0b487c71e2a20b431041318d6e1f1c087938909b61f3c063833d28b2344c0b481311ffa0af4310851926b904c63e780c7021e0cf426d93890d6e344c0b483890e5e1fa434e87c70aa64ebc2188017164a4f8452583c11a2e149c2bd863b20120f243db8f6f050e429ca15813100ae035c2608ddd187a247c662811921fd0a1e3e3867906d20a1c06a84f90216161487f892d177a3c3657a949715d9154e3e780c7021e0cf426d93890d6e344c0b483890e5e1fa4a2c87c7012e065c08d85531e8e17b4a3790a7260e035c26083c90092149c28c86210c7630f456c8f9114e2104c6248875025530f62c28c3d198e377401f8555123e2fbc6628943205e23d4af3877910b624542bc8fcc8d6f043c3e780c7067a1adc7864cc78b0a331a7c0caf515da55045814f6f95b22b5c7b2ce8319a530f66ee891f1c862f844d08c3c8aa705a42cf833d012e046c7a383690dca3f142a94f4782d2167c06a900b2699046e078811b01a93c363e780c7021e0cf49c484db1a2530f63f78c3c9a27396c78689810122023c8624cb7937a0064a649256971735a411782e90dc920b628c92f88aa705a42cf833d1126292c31083ad0a324dc2098c0f10262035226dc7cf018e043c19e855309b61c849a28fd3104257146f48cc31e6e2ed44168b8b0d261a5465b8e8f002e344a747c65f1aed344e34a869310421c844b48949022a3afc120863b102e10141c188c717de28dc6fd4cb78d2a08ac1938f811be92e2e19e87cd1c8216747af8df500f2149411180192ace058432f861c905b20843908b471cb643ac3c0944f2b9105fe348833d044605fa26dc7cf018e043c2a9833d09b61c8465b882d17161f1c34986951e8e05a47479245045641b41f68d132ada2c927a3c6950d2626044b9864700463afe2c28e209d1f0cf48998169201641441b280d49717338c7208b8b1be9390611586be9beb4be403c816120a120b665b810f09b61c843e780c72a5e3a3c03b8b8b0f8e1a4c3f485ed105a12342bf822925ba4024899804697171af46fa8b8b1c813a3e19e92f9260e0db4115810520a1)) (q (ReplayFast.packedGroup 6 0x56a640d81b71a2e1884ad1c45d1fe1566e3cd9576ab131a6425c5583904241da873c68f21cd55b6379869929b9557e3c38b8c9aef165c00f834502d235dc08f8b670b7a0352aa3c42902ce504a507c597141d550632e865f0035044e4108112aa6f0f8497555059b823552928c115245a04549288b2108d94e2e2cb865d0f2e147c7ee86210d3a4e2aa7cc01700360102747c1d3031206342e34c998cf60cac9b6820f193130ce4de8e8f12f245040b48c32a90f35541048dc0a673101c9be51d181e617228ccc5e707162c1c01a87e893ef26846128cc913ee4092886d1d11b7541a62f18c5c9e373bb44d089a7117a210ca82906896b32ae453e8b59154d3c5e6ba87508dc30a2421180908227044c6c58de90f02335c40a865f080a1b842bd872f168e1ed42f3832324fe3a7c78b914098cf0cac63346e182261e0440a840519ae197c9ef8de91b16165c02c86e11fa63a7c6a184c72a6a129c12087031e3645041f092751332232c18b8b6f221a32449484f1baa6a0cf43e68cb90cf239748ba927e8dc3044c9ef8781102a37a478d9546822737a4089435d8bce4a32089d5410b2e362c1ae85e7168e1c8408994330dc2154a5dac01929f1044e1ae85e7168e1c8449186f719b24a349ef8d8b2a82551c08991990ed6197ca9b92d522810d769ef8d8b2a820d74a198bb5098e006c00b80191d3e350c08a897f11b624dc0e884a70d0645d4a9a857b290e0cac63384050822205c31d85df1f66580445d8cc90b2225149708b2098cf0dfc633940ca2eb23643e1843886bb362caa085972a8e0d742bd8eed17d6205c32f927f1d3e4df4203913f96c6319c8ba4beb885620440db86212672345a1aed5412a8e4f7c6c5913f0e421f941c7835d102e18ec32f84c726fa2facaaf435d885620441ae513faa82551c3b58d8b27be248c60a9199227e0eaaaafc4c724fe350c9be95352aa30ccc46c5547971a205432f842aaa834f7c798878f1f260c14aa09546aa9b29d46c68ab0aa9729dc6c68ab2aa8f1ed42cb87b9006a16042e585352b8144fe4d089a7227e210c53b86ad15655506311960aa333466457a5537924622f489f951bac3e2acaa82c3e106a153d632e8c8897771c9c5dd4c338cba30caa6dc8d9094e1efc6be48d9894e090408a88d926d951c638a9470a9af41e49ff8620a9a312e4a0354c58d7e1af41168077092552869ff845d280d1e563ca87548a37188430c81870a35525e03494a1104250ca6cac1670852197c04a80971d1e098c2ce833d0c36525c8368d94a94301a4087871510423f4c6f494718f0e4e8a52bc021003212e43ce8a56a8cf0e2c4f94b858d360d0c00c94c90f3a2e129a6c79d012212cc7f84127824e074a7f1c42726c525763cd84b70dd501a6087806912ba1a6434d86971fc6059c0df8dcaa1fb0c9c3db4fe3a1fa043c4ae86970d361f24034945102d23ff47a04c399fc23f8c61c51d78d32513a8e7cb491fc53d0621882629b970254047834504c5326e741880092bb01a431d810f0e2a43f483c895d00420d0c68d801902ce06fc7e283c713fe2e141e481f50ed61bc424e8c9b0b06372c56c9485015a37be49685d69b9720044d68c250fde519264dced11fc63f846e5495d821e01a438a907921fa51bc7688c9b0efe3c8c9ad944502c23d044ae8def00893d065c78f412745326e087871528de3b4487e8069239e02540b3895d008a326c22e91a320da3f8c16192aa9937043c03491cf02ce06fc87e871528de3b444ae90790c761bac3788c9b0ed608dc30f90e921ce521440089af135a232461289031aa62a9a8e7c7150cd241e62b4856d0dd525760de81bf12b9098e13183c69e831e5415e8755193e14840234eeb860e0c0c376430d86120c343764dad953e35269898a749a8b2aa49898a7e9a7b34f456c4069821e43f403487c70d361a5ca28816916ce07fc310906d01321444a3841ff82d235145b34069821e1c548eb8dad1a36519c9a6810f0e2a36b468d8343004243f48eb8405072e2e3c0b390790b06473ca50849d09723d04a608eeb075a4be41f685270afe0c9c03486e90f6d01a61e4834903b21bb43b581ff06c601a44f98ad915fa2c0c5778a7f0cfa04545de8d489dd70d0c00e83c503de3bac03a9567125d53067af8fc7044618e40c88a669e8300741c4821b1e8152861a4834303b21c541cb86eb17221bc43b581ed03ea0f141e492f90a4e1afca428069900626bc4d689b3136a3324612883d10861fbca3589f114c228b454980692186175c21f811706320c6c7a58d5509522cfa8e7cdad23ae43f41a1810f0e2a2e3c83c858302ce4d340108405292e0f140f781f50de21bb424e84b90ed6473ca428803135a3094a42890328c9473e01087151ebe473aa4bcfe3125e3f8603a8fe0a69b36b408791278efe569a6d6c10f0e2a51bc6d6878927fe1bac31084b7271536b687e91d7021e1c545c78167269a101476890792a9218841948345011e1174375876b1b5a439ca428803224e26b4a3fc58525614d3687e810f0e2a290c087934d171d51c631c82c303261b92753c2b3078935166a28ea6a0f33b4483c546f8b3a167c022534d82ce482c047859f26992e3ea03808b171e1bb29a6c10f1da2186c3108fe30a72148431c804503220d1480f934ca3af43f4525810f0e2a51448eb80970132) (ReplayFast.packedGroup 6 0x1af24b4d541271d254e308863b047a165c7a390e928724cdc0b0895309121244818893700f225fc4bd88db006e25a44c282cb0dfe129c813cf550faa04644c48c6323c242f43b794ba92a708f4089804d0c2218ec2cb9027067a1f344a9932b0f1e14ec3db8323182a1f444c88cfd04f226246628b6f12464ceca19914ca04f058411e8113009a184432f865d0c761f544c8898913262dbc662883d25a223d48a690270b0201e424a93752a81409e2428fe127ce409a7a3c23d02260134308859710a23d1c81892bd0b86035c2f880f30d7a1a4ca27c98512f625a44bc86ff065657229bac3210f6d4b463c7937517361be4263514d92462bd44f88ac915f62bb425386ff1eaa32f48ee914d19213d1e089859710a208f402686110cbe197431d92bd0b8617c407e8137026a48cc7a3858100f24b449d483252af657b2968cf470b021f544c88b6f26ea57b49684f478faa26445b780771fc24f9c7a38c1525a150ce3ab941195e22b14aed8a8ea7cf0d0c00c82b929920efa968c92308ea4cea919caf513e229845648afb15da1be46e484a71eaa26248f08f43198a1dbca6a4f5d95420f5c57a4a43844234324a9c65f0cba550400c86a08f2b2bac57f8a91156e09a455242c782ca345a11ec2c70f221a5c11e8795285e2f9c52184b9206e1bac045830f0e3206dc3a78ee5056a094a3cac2c70f221a5c11e81130cba197c15d8a0b14c615dc4a994328aef1e4434b85770a4212e47ae90368aef1a5c3ca8f1106164a52163c7870aee0b1c11e85972446206cacd92330d322e3a919c81b0856566c18784b90de5488e04b95a8962b427c58a808ea13f1a6434d808e8aef1c342bb4a278b2e186404c8095124210022bbc2c7047a044c2cb87870c2200bc38c80351b9a4e7c16585770856025c0db8d170c42008434c845d25a115de01784050dee15dca4a87d1131626246128b2f07562bec5768ab90cfa0cccad6837e8607373440d42c7858e1c3451342c78f0e197c32e82c72746571432f865d0f0e0b1c9d181130c223f7452b823d12a612e437983032ba6125429d87b692a701642cb801f0d3252847f895c10c3e115c2e2816b287e21441c885f1030204ea163c6110226197432f8a570c7608f437b82c7273e0b2cab6857785da15dc3e889ed145229745638aeb15fe0eac4d2883d0ec219c43368ba5039e427a2bbc98b1326309441e9585075623d44f88a2d0ce219b45d281cf0aee427a3d7cc77184a0eac371d4d315d90b1e38c86110cba197c52b823d0226165c163899d2a823a7c01a885111690b1e01a865d0cbe295c1638091022608f44a994fc858f044c3088035292a1bdc08987d113122cbc4c58c250d32007c38c87870cba197c52b823d0b2e214416388151fe60c3c37a845d2b82187c2e2816b0be20604a3a42c78d3218443c3865f0b2e1ebc40782c70dea3bb411b958e858f007c22e86e30c3e0c540b58073058d3f763ce824f0dda2e26ac486f2944f1a3c5ed84892865254e4a992bc8dbf36f455c423d847a1a5c3c889bd05763f74a17842906f50aee32e865f06f508f6089859705761bdc3c3870d0e322e247f1802f1de6204c2028429006a289c9cf862305962c8c91986790d361b7c30785252be6150c911823d2929488e07c95b0847b1f444c48b2f1316309463987ad047a1aeea7484758d76488a11ec9f114c228b45648aed154e2a4c93a91a70d660b3c977823d08ea2d123d6c7ef15da2a9c8d3904a8dbf1b7c3d6870d0c4215bc0b48b9b1d3e1d5c4cb52338f0e2e2415d802f08523f8c38c859706f648cc2b186f5295a094a919cb89057600bc2cb950896471a64591801a944f1c342cb86190c362d9c8ff8161075e0eec5138f2f8d36513a513d1ff06f6289c2b18511282201e494793e697130aec38685970cba197c52b8b89273e18943038f2f29f6363e2138d8f01213cbe3c38699299a55041578321062a00d437184669713197c32e8a5705761c346eb8b8929f6375c089859701220d140b49337006a407c29288511fc12e266eb82bb0e321c343c38113299a550461887af006a165c42886990dee1f341948f2f0c2a117437a8309078652541e48b8922da48cc5534f2f8d32119c30f86e3077a0c526f4cdc1217925767a995049017254c2e142bb8b2e25745c2880b05752e163478489206257a43e642bb9fc656846ba82ba9017257432e865f21d22e14a8894070d321a3c6f4933701224e8c40587f32b3125762cb8f2f1fc61e1c40d842927462574b07861916ce5782b07d3a30b2e4e7c275960a8d771d5c35d560b812605a4310855b0ac61bcc12995ed864a1eda4aec69912b9134e2698b9aabd30d1402255e1a7fe1a6c99e4f2f8226197432f8b8517b61e1c79793a3103e5714ae9c59710a24af42e180d70be203cc04886990f9a298c19494950faa262c63b95d32b8f2bb4a7495c6aba7574caeec7050e0e2a12ae9c7d9131631dcae98aa7234e0d52ae9d2232b930f8490255c5a73e188cae1c3212b7f16043db556daa8253eaa7ac3dd106d044e9ef8112a0d7415c2928d1700ea41aaa19c65d0cbe534215dc69912ba0aea6f4c623265600d4a034113822637a441087150f0e53d440988150cbe10ac187956d171d37a608988211bd21c543c394331e5d56d60e784409e5f3cbc9d155b1867a299c1f682e10789))) (q (q (ReplayFast.packedGroup 6 0x3bbe3ea898b184a45a2773cee70faa262c61295849dcf1bfca2b4dff93e2298405e8ac894ab17cc4f28a2114aa2b0c5508af515663d7426387d5131626244c98c631ea657c463b88d3198a20f40488d6123ba42ec05782db1aaa2204b208b3e92a7197c32e863b137a55044a94979875e19743c0823d022601345bf8611097a197c31d8597051221444a9897896ff4e7c31186070b02289e3a882df0f6d25e625e828912f2350c405d5f1101525e60268979144e4dd43e8899119fa09e44c9883d131233144c58c77184a12f4144859716fe57c4405937d002e45045cd8dff229642ec46d80371a661d8ca43480b901602426f4c3010f6d202e2cb880b2579289e2cb8a2595422d045594953937a32dc00b8d43098e450474f832b126e236c01b86ff094e1f541f0898b132226246318c7716de33141a88d330f7e1b6416d81db1bd1174e07f950d1f9e523c11484948a974df45a09140817b1bfc3e88989198a26445b78cfd094e3d548ee8d33099a478405e81190f7e152c77345d188222c822bac22b0d8d0ebe11e8113075e18440268ac715e6129c57f8af90d06174c55b85750ba24e7ca4a8e4104561b1c3e494ed06de289447082c10d5a254a512cab71192286e30b8dbb12a7580c54845d192a6044c2cb861910a2289c4908097085710acab8457582260ebc2e98ab7047a184457c8aff15e61a0c5638aa5065a530cafc89a10b1e232455b8aa5065a297451489ed080e17442ba94468ba70ebc089823d0c22013457f8af315f22b1c4a985d3273e188c50d875715d63904a49939694372be457f868314ba27b42cb8aa51a52334419592eb1342222c05b88bd119238bc2c78e7325de080450d8aeb0d7e1b949cb4a1b894e1bec9aa8c910ede2c822e9c3af022608f4308804d12a6165c30c8a251e8e52521d7ceef047a254c50d8e59075e174c6a38f80a50b0c94112829c9f03188c9cf86270b2e0eac3f78e4104561a5434983c92a664bf22e9c23d075e189450d8af515922bec34186ff094e2ae453089f10fa2262c4c88b6f0ba632f2777c3af0c4a286c11e8e77abbe2bd44f88a6115922bec5538ab90d061bfc3ea84a7131626444ca8b6f108639dc36c87711ddd286e1d78623273e189c0898a1b0b7617047c0833d25f237ccad88a6706da10a4a1f822503a60164a414f81875e286c08986250c464e7c4a9823d0b2e01347c0840518021f54244898b1312290c6128b2f25a24a14372c16903fe4dcc310855b0f6e0b7c17386e4a5a32a9c4c293131ada0d140b48a7d021602327c0c23d022601344a98a4b18021f54244898b184a290cade4a1b82260ebc3128623273e189c11e804d1f021014213842925a24be499a8a1b0d8d4cd619e87d512460b2c4c58991132630945b7883d267a544c9ba938f12462b1457484a728224cd47a1538f8fde1d5c1f28ac117361d745d28e770a861dc48a8533d95ea2b2457684a726da3d0c5499335846e0c94a9d8225052e0e1c02b52d1847a044c0268c010d7a1b1c349849b044e0b8437286950931300660087d49f0308f4089804d12a6165c5258f81067a4be46f983bf01fe0abc17082df0566015c99a86669f034b443ea4c0198024cf43ea8f8113154cf64918989165e262c57a89f114c22b2457d8aa715da1dbc97784a706564ec47a152d19316309440d876b18021af481886932b7930064c88b6f13163094919951318022b149aa8ae8a4672bd45648afb26ea39da906c05902750ebe1d7920d0b2e254c30c8921295255c236fc6df154d46465538ab9080e464436f520d822618442cb8851047a01341d7897916fe453690687d4875f08f4089804d0b2e254c30c83af144b165c6ba953f148648721d7c59712a61864512861b02ce47fc5b3823d022601343088851075e4af435e80d70d2a513a1d7c1130c22165c42889530c32289430d816723fe05845b3823d2466453420283af07762ed4288933d00f24b4419294dea6eb1be437f8ac0a5a31f544c88b6f12464cec745875728a948ce3c68bb4a29b254c40d502780f21fe417486be944b165c4a986190132248404a840112d31e3c213881a92a719744a986230b024e7c089823d0cbe01344b48a251f5125a611e8113009a19744a986230b024e7c165861112d228963c7937492d3197c32e863b2a82131c00b8d4300323a7c37f84a712fe236c01b8937204d254e308865f0cba08f40898597009a254c7d494951e8e50e424484911449254e11e8113009a254c2cb896912f250e424484910cbe197431d914d098e005c6a1801926fa129c37f897f11b624dc3e88683131626444c48b6f0ba647828a6c65d144b16043c787b7064201e40af90412aba02424bcc59710a24af42e185f101e61af43498695127e2d044bc496992a61844089865f0cba18ec11e8a2505da25a2512c597229a11a4a1c8147246628945738ac115d22ac425386ff07a21f444c5898911a633148f08d330e7a1f0c1d34a258eae2bc44f48a2514b22b1455a8dc90df2129c4c8898919fa2cbc66291e1099a47742a587b0a29b21448a688512bbd45364918af513e229845648afb15da2ae455386ff094e37244c58989132a3d0c8f088431ddf1dbc77749538c22044c4a994950cbe044c32e89531f5208f4026859720623d1c8748489266e02427a3c597257a170c2f880f3272e) (ReplayFast.packedGroup 6 0x109c9f381610572100c9349371006a0c8412587b7072213a498a42c98cbe197431d8611017a044c164899d2a823a7c00c897f008e53e43ab8b9b0e4613e42b88b598faa257e8598992859302f416485c58e46410458442c98b2e02f416486070b8a044c026939f0c2219745bf94950b8a0c843c78b4112be0e4c3ea8e91131608dc6128d03075610145ac4bb1ab6e0e4409f495f8bca2d0402984fb20121b9c4af45c5880217125bfc2c9273e0c8430386090f1e184405e81130b2e109c157938317620f0c18a87c906522dfc23383c9046e013424e87b709be172406b917d1e8652528beca9f25ae2bb27a1cf4323c93df66dd8a7a9d231f544c58989165e30941d58f7c9a070a544c3831496831ebc9d48d0291af495cae345c591ae336c12880908593197405e85970b860b242e292bd0bca49cc0c1861f0a4a0084232917d1d2128965128b410df255328bec597257a035c05e85c30bca044c308901f065252543ea898b132631dc63795c7185330a43ab8fd4a2bf0e4c14c480b90162a7a266c079099a05aa505c65f0cba1a7c00c8799141542fe6dd8ab8a10725e497480169f7317948e84f7d94fa4ecc5534eb787260a526a4c11302ce35247d44e2d92a602f2360c72b0d8108f6776823d1d6e38b46144b4196823d7655b8d8d14f52d063e8899318de3adc5a0823c9eab014c1294ee781ae363274cc575273d39562b1845d1a2d37fe03a8515011e05aa4a9c5971efa254a6f4c4271f7135de05e85e5003a35da6e6c42902ce49126a4cd4924fd370e34787cc9a931f54675c1d1132631bc6754cbba5f24f9a5d9c33d27052ec6304939f29ca363a5bfc40111ad2cae22e9008964b14bc336498d95723fbc553497595f619f457648d78966119a405d54f1a91171603a848b0591100634c869b01210ebe07985e50b890b262cb85c323264af211ecdc514d502f61d78781047a02f45928e5908021a4416490530e9e146e35f87b7060228fa200c11308020ebc05e8bc115fe1e045928ab7047a39642cb8aeb0a36025c149898d273e188c55294c30b0226843db88bd064a277c548451b822610041d780bd17822bfc3c08b25156e08f472c880b273e188c4ba851f0a361d44552829f0066101446b4975ab863ea2405c11308020ebc05e859716522e9c4058fa88ac34ba47d44401817a0ebc11e81130f0201345928975131a100434882c91e0239047e486bf0e9e42fc7728561147d26362cb809705264e7c3118fff0b021edc16f82e705ca2cf4a99808e880325d459283af0f0202f4200939f131a146e7ff85970132147c28d80930ea23a6407c8a3f210526365928113047a01345d88b7f13422e6c4c684c685272e9c1494975875e1e0411e8113009a2c944ba86910592414c35f874f0f6e28fc191899e92eb25d45928b2b26ea515a5d8cb25047a044c02683af017a2f043c08401273e3ffc8b48b7f875e1e0405e8b7f103510062cb8ba72b4210025bfc59717ce0c14ad08dcd0c4656fa595c975164a08f45618aa115662b9c382915f0fa1202ead0880a92eb044c1d780bd17822c9411e804d0f022bd456486ff094e1f444c88b6f12ea0254595869112092cae1d780bd178208f457a8ac90dfe044c0268aed19222dfc04b83af017a2f0411e8af50f022cac1208a9296ff0ebc05e8781036e206a595c5970c423b948be95ec92eb044c1d780bd178208f457a8ac90dfe1f444c9883d13122cbc4c88b6f19fa262c63b8b25157201343c0897515da1a4416490530d7e1d3c74f93f5133d25d65e08ac9094e1bfc5168a610e6e1ff49aa8c91046e0bf45958e9f0a861df44ba8ba5010d2cae56486ff145a29844f88aa71ac208048d38323052e01246e191850f612c9611e8113009a0ebc05e878127b625e403b935b0b021edc3e482e705ca0c9440d8667083d2956115909692f31e5c28f8b932715254e2cb8bb085271864149861a8ba7080465944cd8c4a2caa144c6852c0108e63e183a2817b044c1d7865d0f0208f402680bd133a371c3088aff16fe197c2cb823910a20184af8898305121a447d042899aea12543a8853b1bd108e60268af3099a2b1c25384bd051208e2266cac70e061bec5488aeb06461a4482987b6851311a4563804d0512268ca61428996ca33f426685710f6e4fd41808cbb1ca908e6144880a817b08f41d781130cba01344bc846912a6197c31d8b25047225ec3e889910ba633f400b8d43003209e405e497ba6ea1bfc380869118162a122e9c2390ba61bfc5d945d393122cbc2cb83af0cba197c089823d0c2225e42348953164a1e040268b7f14aa57c44bd834101f2171c2f885d317052ece089899119fa165c1d7865f047a25e4234895304722c943c0804d2be202441a080f90c76129c7aa84cd021615c406a87b70c2a512a11cc953075e08f456182390fa21c2c3828a8d25e22b9a11cc611047a2bd41d781130cba1e040268b7f12f211a452a865f098e2c944a9863b0e6e165c2f9898b1312265463188d3165e210c7a995f1012202bc1a080f90b8e17c42e98a8d15660f442038333206608e45d983d9115a0e82592c23d075e044c32e8781009a2dfc0304a558cbe197431d89bd196e2c94aa08d43098e24dc05ec8db0179254e4bc8469075e19743c0823d022601345bf86110cbe18ec4a9806114aa3b9c6ff4f478032)) (q (ReplayFast.packedGroup 6 0x165ca54906b0f29088608980bd0432165c065861b028e05ac24782b882d702f40658481091e0864308859702d652043c7878d0c4207fc0b38bb482d702f4065848b0902123c23481130c2208645ac816b0c4e4e7c2e087ad04421e5440d8405084e092c05e8597087a4e8c34d960a8443165c372812082d7086405e80cb091e11a4089861116b2165c30c861b16ce24842b195e102ce05842be943f02d6468411084050497092c4af8aa48497248c3ea898913262cbc6378dad2afa544c37c875717b22a8c7ea834d1df908862cb921d2a7e0acc1a180bd077e0b9c748416b8bca1e5427e80d700a651b4a4a93a90fa6262c6398c77293e235a065c2210196086408980bd16b2165c1258627273e188c0b58a430d7a1b1c34982e525fa0ebc3c68f68875f0b1c6f0416b82d608841644025954a2adc57f8a7b298600948d642c98c22044c350416b8496188c9cf86270442086408980bd16b2165c0b58a430d7a3ee434992fc82d702f42f28221019608640898b590c22165c0b587870f1a0e4c02984ff0f4e2fac40b416b817a092c31186270442032c10c811316b218442cb816b012e488c1c982c9075d126672a86208593044c30882210432165c25f845d0c42051c804416b817a17942cb8de102d63ee484e42b98c224022110c2190572044c05e8b590b2e254c4e186c716124e7c31182e1044e0ba411087c90d261b941df840509310ae60658219022602f45ac861105922dac313847505721e34aa385528573044c05e8b5904322dac23a82c9019618443d682b888eb184405e85971aee11d215cd39f16b2154c2be95ed00aa13e425a84b1008e0d0c159949527520ae41e486bb077e10147454b6b8196086430885970c32186c5b3816716d6159c2a94b6b817a044c5ac82190196165c30d816102ce2d9c30c82c90c22154c2be85110ac601e427c8b41abda01524afd57915fd0b2610c8113017a2d642cb85e508ea0b240b384290f5a188440b8e550f4e13d223ac1ff02d205ac31042c9843202f40898b590196179416486270c2211d23d6c429103511d62f281d30aa615f427f84f500a6127425a84750722035c090813e88eb248ca4a87d5131631dc46b93a908ea2a9c57a91a717422a4a164c5970c32186c5b3816723fe05ac00c8525008e53e42bf8ff482d715f49bd40cb8226184410c80bd16b2165c04c80950496189c9cf82c902d6007c0658d1729de1e54350906f0d8e080411395971e36581a3cac1d30bca2ec20b5c2c90496188c04a80990432044c05e8b590b2e427429284650d7a044c05e8b590f1e02641258623012a08642cb82c9213a1494313816b1caa3fc43088393075e1a86a4a87d5131626246128b2f01a20eac85f43af8bca489a1c9cb4129290b2610c896885731f549d4898b184a1eb2125ce2d0433044c05e82190cba197c00b83af0f1e43a412586a10572123c31d861107260b22350c48b28724cdcb16815f09d301e419090288727086412581130c2202f41d7848f0cba197c00b878f0c762d642cb900d273e0ae419083930f6d092e08980bd0432197432f8017075e092c00e801f1b1e123c31d86110592092c31392690c22086400e865d0cbe005c00f8d8f273e0ebc2e080bd091e1e3c31d811316b2165c3ca86a116d613a23cace7b12be1e5273dc321049e30a43794d0380a60a5a4afc3210faa3db44af4c2989ae1eda5acc717009913a624580790642452427784d389d21eda125c65d0cbe086400b80bd075e122ca1c815f00f20c8412590e90f1e40a4b1643af843202f41d7872309a63a6421144d3822602f410c83af0e46197432f80170f1e007c00e863b0c2230a49cf8d8f06421edc2b88b5909a530a605e87230f1e007c00e859704964af4ae085250d8e01dc2bf93f304590ebe10c80bd0b2e0ebc1a0842301f23c243048bb3a0160352269caa5156e417457f43af8cba197c10c8017075e007400f8d8f0c76184405e81130b2e3ee416443af8cba086432f80170496044c2cb80bd04320ebc30892bd01ae0a52125c01f0c2205a499b8345084e0f047f085248433197c32e8611017a092c2479555017a092c2458481091e086432f865d0c761844089878f012232eca7684d30c4e4e7c19080350f6e49a47f984e922920b22269c65d0cbe02f42458481012232eca76833f0226165ca1c900d2226532c1b6821b0729092e10c865f0cba02f4089835f049655040358019008e53e44bf85c5009a13e42bf80790aea197432f861109a517163c387170de5092e05e85c5043202f478481130c76184412582b905910e4e2b8895f0faa2bfc3368e7b07550b261648ab715fe29ec88683aa85931f544c58c251c4e034215cc4271765092e10c92bd017a3c24089861104950a56aa68f5d0faa264c6378c288497035ca4a87d5132631bca2f42198cbe197430880bd0592123caaa80bd0592120424781130c22024415c8627273e18242e08f4324d2340c1c982190f5e231c4c587d51efa2ada10cc3210e62092c10c82949e87109ca7242b9859250e40a380bd0902024424781130c220ae47a19009a92a45348c84f43a87246843c780bd0cbe1974308859727ce058420183211d2340a42e342b9859250e405e8481012243a42f282b92c59340e2f28ff316ff04fc8a4805307210ae605e85e50f1e197c32e86110226) (q (ReplayFast.packedGroup 6 0x1824141408d88b6125a021c32b2409009610c939f01961e047ff959f021a02f4aad8597004a010c0478cfb068203e406a81bb1035010e02180bd01961e040898b5904324e7c150808d0c223d1c7d44043804a02f4065878102262d6410c939f0c4e0a847ff959f011a556c30892e92106010ca7c80470b8216f427d402584324e7c06587811ffe567c046810d022602f45ac8611047a0b2404782b3103610140d890c705d60092159c81b080a06c486382eb0faa262c1598c25022a0342175c5e501e62dfa164c0cb022602f45ac810d011a086411e86110f024e7c1508fff1dde3ea2150c57d0a3e289a149c697087908f69cf87810c4e3ffc308811312f21fec97482b727461f2403594f90ea2206c307841f078a0c9424d82968433165c065810d0f020a4c0468b290032044c7d486110faa262c61291690b2e02f410c900d019604340468b29174e186caad93db02c2352406b80428433165c0658b29011a04343c082932282184474f81131f52186c0a387d51316234c10c937d267232c210cc59701962ca4089808d021a1e041498fa90c223a7c8a083e11fbe2e9c00c832b20b21f544c58c7706a6035c1a88201008201ac05e8b592746186c0b087951036457c20f408d821a044c05e8b590196556c3c086110b2e02544de82950432189c9cf81d32286567c3d182b1064257c433c87c90d22183c048881b080a023407c80d5023e3c24150939308d2565c11e8ab72c3a286a11ec7d52752262c6398c25214a1acc1008e252a6502361fe82eb040208f4046810b05661f545528ab713ce2bfa159ceed1b4d08f6012811f0faa03544c5899301ae31dc637823c843302f410c8597021a186c0658ba70f0226f404a94ef2ab6165c2e384e902be0aca14ac095013250bc34b8b8e8433032c4de80950b2e0bdc086c65f0cba18ec08980bd0b2e043410c899d20b20064a7c8e2724fe03fc2f28e8f0279086606582950b2e043405e900d0226032c5ac955b0f02199410c848101220d0407c85c709d2057c5d942198b2e19944de80bd0b96108c37095c1269a2caa086c0cb0432043414ad39f0c0e1e8a10cc0bd0432120424784690226184432f865d0c762d640658781133a45049d180171d3e00642638b9b06561bbc46d8037126e1f5433d8bd91316318c3b0876304122574489410d8c220a541fe80bd0432120432f80cb022604341a68ab7017a1204164811314f61e042cb90291dce171a1a6c65f017a032c10c848105920754308829507fa04341d7834d01221a7c1c943af817a032c32f821909020b24308829507fa123c234955b0f02165c03c9029056256942e382eb0cf21a5c06b82012a9a552c37c8bd885934eac159410daab60c84af88079012204340ea834c852b02f410c8481091e11a432f865d0c76044c5ac80cb0f021cdc30885970be6371c4de8cb721064aec61993a31d3e131c46d8037126e3724377867b06560f844c48993240a412c662883d0ec21d8c8619159041235544848b3f1b8212ac28742198cbe197408980bd16b2032c3c0861104320a549cf8a0b180a181cacf87a30ea226740358e9f29f228fc16f829711690a5610c81130cbe19742cb82950a96267214ac219017a032caad81130b2e0a5416480792b4a1a5c34885cb01ae28947ae439387fa1f544c5899318ee31bc11e80d7032a1854ae7434d82be460a164c0cb0432197c2cb85cb2b8203dc29082b3abe2024214ad0990179088607b85ca8433197c32e863b022602f45ac80cb0c22371c4de8cb721065504a7c80470faa13e427d89930ae2179441e8d6724fd06b600f83ae8197032c1108627273e188c05e82950902170402181130c22123c350821901960884313939f0c4602f414a84810b82010c0898611091e16ec5ac859705661e1ca40878f0f1a188482b81ad14660a84acb8f811342232463182c906074ea43e942c994362ada159c21901960884313939f0c4602f414a84810b82010cabb821901960884313939f0c4602f414a84810b82010c0898b590b2e0accaa4881a8567165c240906b0b82188c9cf862703a637848a4832109a5010e05e8113067a4be453395b11b9a0db4112821f02d2074c1ca80410086452214ac221273e032c08980bd16b215d40898611052a02f40658f090d410a5605e80cb1e120884311939f0432044c5ac8611067a4be46e68de908ea15d414a878d067a4be46f482950afa0acc53382b985ca1eda159c5bd168213fa14accbb2a2d088610c85970c3208844908097013210ac0898597019602f410c8619044224842be948109162d6419e953f243a4be410f95ed0ccd08862cb80cb017a403410c861b0c32044c5ac861108464af406b82210f1e1e346a482950d7a1a543498dff2be5088610c8303019602f421185970432186c30c811316b20cf40b382210d7a32046e186950d26410437394f916fa57ca110c2190196165c05e835f0846403430c811316b208842be94090a22158c04984f900f24be410f82b300aa092e19282ea8443165c30d8167257a035c05e900d0226206c21393a324fe2e6c7d484c719d637220b5c57d0f65032e05e80cb091e086430881130b2e05aca7682210f0e52043c7878d0c42415c0d683930592014c8a4422182d602f4065848f0592032c110862702d653b405e84810432044c2cb881b2a92) (ReplayFast.packedGroup 6 0x416a05ec65f0cba267401288d508fe4df419993a70cf21e1c1bd408d817a02340c08f9285ef2d7446f4181804a043c34b87990cbe1974187830b171e40dc3aa871b246902f601280bd030218ec04689bd018e17cc0e942eb905e25c20e9c73703a60bb41288291022600fc25684ab0faa262c4c4899317de2cbc41e8c4311ea1ec2148cd4721e509465068a4115661f544c5899316962fbc41e84ad094e37ec5d2866d10722c9478641d395ae2ab41e884070faa0ccc8c4898b131226544698b2f198a210c1ec83a1074640cc0f19147115906060e9808c817b009404689bd0c76074c05e8ad5156e2bfc2c28c3b0302266a05ec08d04a2127431d81130179094634b87990cba3c8c8098576817b1a5c3cc89bd0cba009455687d513122cbcad2874f017a50141848cdb0971074e3cc881f1a0906066628b2f0bae101c24e91c5206d02f69eb9036811b00943c7808d021e3e4c41087151a6902360468025017a031c31d85f303a6060412887d50692262c4c489931696309441e90f311ea0a4455a8afb195213da148c4ad17de310c01f8c2505da1a0c1488dfb0fde2c948618ba510b60f8c6aa425193b2292450a8ad329462b445568ad70faa0f444c5898918c6234c6628f530ebe1d746aa81a31226175c19d83390591068e44087c30b22370415581a2830300940e9808d017a031c31d81810b0a1f544c58989184a43cc1288ab523162a8a128c6832c0e2632066c98913162a84559832d1fde52ac33c8de4817b0334046804d004a0bb431d80bd05ee2be45798ad515fe1a0c1758aa504a251e2175caf314ba27b466889a1134a332487c883d05d6471a17bc025017a0334260808d009a18ec17b82510faa50542c282ed131626244c98bef198a20f462191c721fe47b447a83212a2612b41a68ae921861d843b18fbe869b30945f787571f3637ec3f78ba5164a0f8c8a8432185da2bec57a8aed21861d64256811916722c72128c2510cbe19748208f5f1c8232ec6fa42f78faa009431d808d017a06042c280cd09820bb44c5898913262fbc662883d238e43fc8f688f51bf619b43388b250a8e15e40cd8b2c85d70cc41978ba51b1106064ec8a49142a2b4ca518ad115362b5c1f087d5131626244ca8c630ebe1d7463b8cc510863d4c41b88571aaa21c445b81811112175c198832f059312ac59f41818f8616446e0835106a6080c07581d11b2d05ee34184f6819b0604145808d05da18ec06682c913da28a45798ac715fe516c4968cc9184a25143f78ba507c605ea164c0cd03020094145808d0c761f542c2898b1312264c5f78cc5107a10cc8e394b51bf619b46ee8b251e661d7c63242b3a6ea2b0c11ec70515cd0336012808d0c7603320c0c08d004a06040638e7703a70234026878f103e1ed4182941c8303023431d8025019a02f40c08af3158e2bfc694884528b506063ea865d03a60604012863b011a03340268219815a262a0c0c1812081074e05e9495017a023460040bd884e02f46eb40cd95aa27645248ad329462b4455e86ff094e1f544c8898916de2cbc66291e10db234cc8ee876f04790236012878f0cbe197431d808d0d461c343478d1b171e501c376941d093a08dc0668219269a06040e98eed05662d2c3ea8aa517860baa159cad51536101c9e787d48503575c55640cd8cba197c046870d0d1e032ca03408d804a18ec066828b011a2d6468d934d04a20a04575914d15d90a06a0a834905022be457f8ab70cfa13da140c3490f1e0a04089849d202619e415983ab1342318c3e8870709ee2a0a159d2df143d0a06086849d022509463c7842702d2327c62b83011ec64be2046c0cd0516009432e82b3011a09445758a8b15822bb438592ae84a35254aee87d10317262c4c48c25075625d4148408d884e507432e82b3004a18eca0a808d15d62a2c56085850e161f4c76189891326331441e8f33238d0236012865d0566109ca0e9415011a2be456295dd0c25023601280cd0cba0acc213941d282a197c52b878f04a20234a4895dd03150236a88808d280d094601280cd0cba109ca0e94150cbe295c3c786f7006a52540c5c585067a538c31d87d11312331487f91c7021612740c5816901aa035c5fb84772801062ea71840101221bd423383090c2a0f1a066c65f0cba18ec01280cd16b2346c9a681810502062c3c78eed05920bdc5758a9f22c216145768251283a19e49d042f785ee2be45519089151d0bde33e82eb8b0a0942164ceed03162adc55a8ab10cfa4e9a140c78f0646093c0868281052e13843db42818f1e261c18a880f0f69074e55b94891796175a0c0c01f004a109c0b48345283a30e480f40cd804a197c32e8a5729c60acc066802503160b2431d8eed0722060414081d315d62a7ca208a7483a719f42c293a7107e29ea0c0c059004a17ac32f865d262a074c0c0818900ea06349fb861f14463fca164cab7156a2ac455590d50cfa37b20c5cad5155a2b3c54d9089150d0336213941d282a0e44066828114561d5c78a40cd80b217ac98a81d3030206240c593f7019a0f02159c7191fb90a867668a68850716144648cc911160df48e3867919dd094620388bb0f8a12744678cf30de508f62c887c30ba2511a066c0cd1fe50866347935f0e220944a0394e3096650b2089cb4b0fa9043638f88588197544435e40bd9692))))) (q (q (q (ReplayFast.packedGroup 6 0x374147442b984a2fbc4be92010eae1fbc4e98f9b066a29441f19122852b1f544c48cc500de262c5f78c43132a210c4c88b6f232a16141cb808d14c22bec57684e9069a1be43ac9201163a10ac55382950f1a206c20291d30eb63d2a14ac33d15da1be44918063011a009474f8d9502ce10a400e83c1078e0fbc23981f52826206c40b876b0f5238f49198d0315250a2e0268025011a2b4456b828b052a1c0437f8a87157a154c2be878d004a352c54d8c0b0f6e1f1c6408695064a44ca2a9c063011a00947f688d5149636540b38fe5068649141e094c1239e3f1a14ac02515a2528c14a854315a62b5c3ea899116de48044c9883d1316309450a8a4913b24624269c7ef174a0f8c7574295804a2b4c56b87d513222dbc900808d1fda292c7f2829488ff1d744298247081e1dc4167418b804a033404685f308fe1e1c40d840503a61f544c58575031511fe066847f09a61bdc2a9868f043308643ea455380c61e1c046881b08521bdc9d184050aa6182457487d5118a1c1c382898b14f22a3c5628bef00a612d42be893909f118263c38063011a206c21486f72746150c2c284050faa23148c4898b131226545f78c25165e33144218c432a721d5c1a687ef1bba352c1f1875d106e454443880e9022e0cdc91745538dee02343c3881b080a009457692df118a1c1423a8a7d1592540402984b50afa3cf427c44d3804a033423f808d0f0e206c20287d109a6262c4c4899517de2cbc4218c430aa6296457d95f51bba3b8c8e98aa30ba22ba4190c70d064117465f78585209e1d8c238883710a621c46ef837f16c6045c07445538fa2262c23f85530aeb1c3434780ac86431a3c19045538fa2262c5f78c43132a210c4c9883d13122cbc612808d0f0e206c214840500c617cc2a98dfb1f361d5c3f78ddd174a352c9488a5107c61d742a18065106e214c8a8891110e2142c17a82ef0f821a2434591db245d0bbe4ca8843131621744e9874301d20bbc8a242f58aea0bd419b962b0885154e2c28aed1d863a7c202878708d211dc5648b5927424e9425a857d118a1a6c27c8f5514f911fe0468787103610143ea8989165e0a2c3c380250e1a1a3c05e823724ea2a6c190c5531da10a2e012941483470b8416140cd86420094066847f018d033619087ed004a018c04680cd15a627a452c8585051601343ea8aa313160cac5f78c77236e11fc2e8952315d10336190847f011a39640d180cd0d060a2c77693a68ba34d5c145881f1bca1f1c8c08beb102503362c2881f051603343ea45778d065362167c6dd06fa12ac6ef41a3804a17cc4ec8a1515a2528c1458a9b0faa0cac4c58989132a31dc4698b2f108611fc5568407206658347f783cb059e3e24b028247063a068c45744e9895a13a22bac739274d01be01f803b00dd154e671946e8a97216c59f81171eb5143e347942889d319148e344e1880e2ad2269c03f00764b1225fc223027112c623b87051bda2fdc10080d713ad11d634d824d27d510f633e839386564e9a031c02500c6043c3ce808d171909465b78c9083a727645248ad7155a2b4c1e887d50666262c4c4918911a62cbc3ae875f21e20e8a05ec68f26c1018e0468025017a018c4b480c680c702f40128393011a17cc21e8e5903a6116c1488063227a0a4417689d1141a290412887d50c8a19244c5885f17de37ec23484751e022ad223ac7d513162fbc6fd85850d0610cc9ac897c80c716141768a6113e228b455c8333080e1f544c58989132a2fbc4698b2f198a210c6dd8f3906fe0d348e98245022e3624089864510b6215403188871aaa0e7e870837a83a702f421e802507260bb43fe85f308ea125c39b81d305220e7c1d7c3af0df2126e89e8ab0875f1f444c58c25214a1f444c58bef1bf611c423c84771bba16144c48cc523da19243228c43132620f4597899116de309461d8763148236a441c885f01ba2444147cddf075e0a3a1cfca6113e228b455c8aed0c8a192437c8ca3073d125e0c587d488eb10f4012839308b72b5c89e8aac887b02344b444338faa264c41e898b184a2fbc0c093a70c8a192419b8335163a2d543f78f9b08de0f8c6d4442b8eb21d6c8db8b42861f1afc1138078852b1f544c48cc5165e26445b7898b1492276414a8a9b061e244c19a8337069a362496383790db10d363249282861f56bc6058cfe852b0f8499340bd804a0e4c04a8099011a4d8c7f1879d061e0d3405e829503161f54a4a4295a6c60c3c04c8697052a336c2bb441f95ae2ab43ea8333282a262c34b8b5c872702341908392875f192433d85850baa045c36c83af16410e4e3c7804d07250ebe238850e8727207c69a8392873f1f644c8898916de2cbc75e87b087271e3c40f881886f70f3421f82cd073d018e42a88710faa262c63b8bef00c6384489180e903b635821a6c01f0d321bd42ce845d21390c860468ef2817b1a3c9e8408d8cbe197404680bd004a51c408742bb8e1e1a3ca0340bd8cbe197404695410c76267405e802505762352185c335164a41fa15dc4c70032005c02380410faa262c4c4899317de331441e8dfb28b619b42348d430ae2013427c40bd811a197432f80192a82005c023806b206e02f474f878705761a3caa941818b0a389c6a587d51c22262c4c4899318c62fbc6128cc5107a3d4c6fd87ef22b219b4074852f07c6) (ReplayFast.packedGroup 6 0x2b92308c20f17ea270406f80e72515182630492e3021d18265f6838d0fc62aa41958a7f15b24b644118b028ba340d4710457781ae15d4094920700e115d657280690b2e03e476884eb0d322602124c249113222745aa80870b1e191425485d68ac3351453f88c911c237622a9c3e10826334496a92f3134d152e1a496068a17009455744d397ae125e46492d488ff1a44362822b04464dfc29c807888e718943208aae88b754bc129419d833a46d2219cad922e62bba215cbdf0f69107e3ae875f10a50f4e00d8017003225fa1d7c3cb21ee213a1cfc78f10250c863ce8812861716146e4898b13122fbc63b8cc505f246dc82784e9069a2d1217ac2ab07410a563918580811b07d43a74033917a39ca012c033004a043c04682951c0d0bbe04b811d2826070403a818d125d0a9622e84b8852b20840194291802e345c84e80171bfe1492145d09301d108660b38d168267309446983ab0dbd0336347870d0dd5031e19e836c80c709349854033804a03340998033018e3f5c0668133011a009401980c7285e2f9c20287910d2e2adc031833317822bfc5ae828b118e33d20e9cbef18ee440c2d34033826603340e9821900660a443e38a128523147c3cb8025165241b49bb4219819a0a440e98133052a00940468e5908b61a4410c4295819a04cc148869100c61e443868904852300940e98133019a1cdc03185f3052a0a9414842c986663992152c45b054a16143ea898b131226545f788d3165e33144218c4300de13a41a68333080e3ce4a9c91d306fe091c1228b1d022e31541cf9122854b27445068a4115724df455887d5032e1be44c5898913264004662883d08f21d8c2748ee3054a103c58e8b43075e430a14ac02503a604cc0668063011a50bc3c88697080a2f9c20f828b0dda08dc14a8349054a2cc43ea42a58b0a27445068a4115722ac43ea898b131226547088bef165e210c1478dfa852b3bb4608428b8d2e1e4438b871909721d3c81b81b583ea094a0c5cb3b0fa904ce0668063011a00940c581330ac21e5c28f8b932a02540c310906d02c205a403c828b130504ce0da8fa9241610a409987ac85171a74a21418b819a0234882828b03a6023403180cd031610a474f80251fda1f544c58bef1bf611a420289951086474c4c48b2f0b0a384400b8019003624dc01b88db009a3b8c2e88f0125750a2e0468ea5019906d63cb81b48267059c4ff8133011e1d1c64f4133826618720e9c08d178203320dac51f1726540487d82b70ea1062ea1787910d2e10a49c6418190a63554417854b022e48ba06ecb3f105e355444282a507a6054c1d340cd804a062c06e8ad5011a018c0668181125a2bcc2748af90d06031c4ad8943118e2bfc52e8a2913da074c5529495051626847218dfb08d2013435e80250f8e06d49cb428b8d061fbc7cd84d307c61d7420782470ee22d0c36e8917094e15e433685d50705074e668832b295d062e0468063004a033406e8181118e2bfc57c8ad524d610140c5834903a62adc1e88c3b1342266c7218bc71bba28a44f68dbb06660e8c1d0910702ea02cc155889683a7062c06680dd064252520c5c02501ba2b540668aff154a33444d08e4316a61614afe88bd1a520234031818112862e9446f88c714ba28a44f6878710361014195927505063e2400a80130c8a448a0c0caff004a2b545f78c251bba37ec66887ef1876035c2348aa50792525455b833d06e20a2c111822b1f5254048998dc3272e013435e40dd804a03342f9818b009a03741488295030244f455a418183a6125c14882950faa06044c590811419074e556840703a50a5656b8ab90aee2bea145c16708520f020dac69528e50376066818b009a0a2c06e85850ffa17cc3ea898b1312264c5f78cc5107a01bc0da8dfb069a11a492c818115e213a414a8701151e3b8c55182290d8d0a562c28e1101ae1f544c58bef188626544218989198a2cbc4c88b6f1dc62a8c14a840f048e474c1c1837d022a045c3e0833501d21b64164886a852b1a8c58e885f107223bc4bb877d1d7a3e146ef882f1d76045c73f838108fa09042938a8f0452299a0c0c7d5132620f492c85851c222624662834d13162fbc6fd8c43132a210c61287ef1f36352c1f1875d0302214c0328b430c8a21bc4888b1d0a16103c17a82ef0cf202b20dac7d51312331403786a3011a298457d8af5052a10ac38086ff15262b240da84050d061f544c58bef1886264c41e8989165e26445b785851c2237ec21982470ee21b741c1837d0956175408b830a88671f544c58bef132a210c8e98989198a16141a684e9163a21b4219442b8faa26246628a6100de262c5f7808d085610146ee87d513162fbc4ca884323a6262466284e90b0a0d344c88b6f24022c74436868308671f544c58bef188626246628585274e274c19a832b1b125122215c78d10350a5603180251d3e36540b3842906861a541e381ef0d7d03768ca89230be61f544c5899113122fbc6128b6f165e3314621806f052a037437f86f915d229443f784331f360f8c23f40dd8faa262c5f78c43132a210c4c9883d13123314597899116de16145dc834d1bf638442158a5915d23b8c827876308ee514c06e828fa3a6174206ec7d513162fbc6fd84710ec616148278a591c222624662834d165e26445b78993081e45dc8d5885f1216)) (q (ReplayFast.packedGroup 6 0x3a1c6698e4314e226b46fd85850d4a2ef2060d15313fa015c38a80c126624a146d19583018e40d4a3585f3273e18ec3238a7f0aea282a063d1531b46560c1af82ef14fe07443388945128621e44648c251b8a36ec3f780d715760f24063435f943629f2177c71522a627f402b80c1266202747228671199e26b461287ef079230ec0e88a6d14ea0cf43ab836d1dee03e47fb8972818346744fe91531b46560c1a487cf05de1b8481a85a3109a40d42c6897119a626b44d988eb107a17e42fe86710cda14a40b980c085df454c38a8da32b060274177835f0ed61dfc200869910520ca419e880d12ba200c4d68c250756286c068495d901a2c0c53f913f157510065038f2f0b2e281c200435f8b2e281c1af839d08035464022435f8b2e008434c8ff10dda115c25b835f12ba198c414833d2ac10bbe04e8a0713fa1c5417795a3073a4ffc98c439d8d36427c200809327450bbe04e89fd1aea0d7c2cb8a0722a6368cac1876b0f121e2c3bf89bd085a0e7406b92bd0c1e188c30382ef1bc126f65038a1e873b0e744de4a1f8b2e0cf4a3091d71da10e7666f89af136a21e442195ff143e1d5c53a839d1561287e53e8a93195e2b2232fc7c70b3a167c022824d210d15d632f857515ca487495e4a1b960651ac7434a13960629fc505c80d2a3e2aea4b8ca7d15262b8c56481d11d62012c08a920891eb1bac3d384fc81df1a644b840c18826334c32389af136626d443c88c9199220f4421929311ea282c5348a0114de4c6c67491dd10a63554437882f1b8203bc19b8117228e0302505cfa717ad2706a7b8996937b29fc6c68aba92e3115c94e484d95ca104c47b8ae514e62a247f4804b189207447b84281a37e161c140482d97c246fa2e8c1d10c823aa48df428f8e2a3c8c34b86651d96011a140cf1d135d04ee1409497206a0a0c2e8812702761c5404e8ad914fe519c2198dfb290a247c7188f2282770274093834919a6104c4d789ad136a390c46488430276280451a89c514e229d453e8dfb051e16a209dc9b3107a26bc6648e43013a049c38a838b28ce01642ed85d70ce2042c24e81c31e4604ec06b845b00da50522e8c281292e049c2e842839046304a140c09d109a20b4a3382812712174481a880d14fe29b45388a7514e60ccc6699063135e19f4141877f14f10a0604e884d105a519c1408a7f14da45ec53e42818502203435b897116062aec35683332562237a4b8c6471f1d213609393892ac652248bd8978905b027438a882d0716368c4268983160521364068647191626bc4d68cc9184a175c24e8f23075625d47bc8ab8905b027438a85ed109a203435b8971093a3c8ca428647191626bc66495212baa19f44164971850220344b88983133b191c6458bb7238d260e2198abb28c6325461d497f8ca2471a4bccbe3004a049a4b8cac914fa2a4c56b8aed03d2012c6be87091a4e13424b4c3c5077e06dc97d40cf89724fec067492f95b23e4456682f1176e200a416c80d06661f1444588cf135e136411b8f0f0de52036209924889b340ccab2838288b72b6c571875715bd07a6564847715d9027604e82232129033e3c487b2813b1a3c38a80cf013a20b441a409d813a033a093c5851ecd034ea3e9032819f1a3c38a81e9019e1f8c06981270bc6116a093d3fb0972049c12993ea88b71c5434781e9019e034c3f18cc31f2e17b2093ceeb1a29034e347929b0199033e347871503d2390406780790d7a123429d892f0f121e2c40640cf88b6208c38a868f008a3e841a087cd0b3e18c441080d3019e03242c181e909b2049c0ea819507de25a2093c38b28ce049c9064969a06a1a3c1408d630ba229fa26cc7150d1e01147d083410f9a167c06980c903d2025c04a84b904a656044118631104240d434787151c821bb43bf90950d7a11a426c919d06c6065482881c3050219c4670894492bf026419342bb819a1e2415d495d812a094a49cc089025d027634787150d7a1e2c60584570139116e06687150d1e302c378878b08b524be37687b71dd6094a46ac32b11a924169228f1f078123f6667841329fd23be5548e571605235e4d788c9256523561e591011ac922d680f8430913b0d0c75348998bce166c8e848979c862b64260843317c6169a436c7050fa5216657b824108d921561158078909f08041ac483f917a34bc56c48198bce492a407c4a1094a2c7a3fdd29923c51ec691e832f0eca1a2e34589128f5b4c4c6d08dc48f471c743f2479d893a39323cac1bd0cc51c7e7c180788cd3377456a44678f921f2c23346638cc6009433444a38c7a128a372c31908124512251c98b1312264c5f78cc5107a37ec4e5866d08d2128a350c0b502fa2cda32ec1010cba178c24788a51fce088c32fc5990b36260232ec65f06be00d4350865c8cbf197c370ca7f0d771aec57246df8b1a388235dc58d0ba1197635d80730cbe197453f46bb9612178c24787c71fcd19760918af71596197402b86791b6e45d454a46a18e421a3c35e86bf0912088c7d089808cbf35bc02c81448cbb2b2c25386bd18161afc234849109122a5402c822300f24fb44c087030202166c0a28a7f03a2012c26888fd120e331443f89cf025a2b940858f06828b04041c585e72736051230ac7bf22e90c1e30e86bd01320c1c30a87b28c3b1af47ed87bd0c2b139482946138b0e) (q (ReplayFast.packedGroup 6 0xd7466c9535228209049b68b7124e9077e0128a4f027616340ef8b9b0e422d1c2f3927f051f18f471041df804a293ca3884c7002e006400d813b094e163441086a30cf6077c4a4835d0af649fc8a0907d1af9077ea3884c7002e006400d813b094e0094527858d0082096c8ba936d24fe256c72e8d4f122504ee00d8019002e236c01b802308d6252c23b813b0dee1c5439784c7021e54d433d8a4f0b0e0a3c1488bf50b4e51ec3ab876103be247c19b83d3173e239c66b936d0c761294250904d0bf10a4600d8019002e11ac4a5813b0e2a131c33d872f2a6a008c23b8985094e0b0449f88a705064502147c0190036005c011813b0e2a043c527846b12960a04a05413b8032006c00b802308d6252c23b804700d604ec41188211d3e502c133893d021e01a4379828f127e0ecc69042678b0e38ac8df413b8276099c79b914084cf04ec1488a4f0036006400b846b1296008c23b8267098e19ec2c3832b2a55099e2c380190036005c023806b0de23cdc33c91410fca0cac1c6888924fe247c13342918032006c00b8023008e01ac012810f00d2502c3798f230de224fc99c8f370ed61f1c19991410fca0a441e5838d0c7649fc61088088277006c00c801708d6252c01180472a6a124c49e8025021e01a409d929d127e450477686792511124e00d8019002e11ac4a595350e12008c23b84c10b0e117c3b585a7123e2f845cf91bf281651c471f84c688d7006400d801700461304023804105761c84263810f149e161c5159141237228cc74f849321d60f4c58286832a6a1c0c260801b0032005c49b88db006e117c3b58e3d12b62fbc61289d31226169c7cd833508d620bc20f4b058036006400b88212816190491444938032006c00b8023008e0aec0878a4f1456450439080412372161c23484930a76169c03b891f20062f8441091bf281528ce39088231466124c29d8a5780ee400a519c6c70fca0d8c3fa4a2b8032006c00b8023008e0aec0878a4f0b0e1c845158985104628cc525c32b0f8a54ac46184690d8e08047354a33803619e435e8d190fe528ae00c801b002e008c02382bb021e293c2c384c70e420f8458286790d061afc1e9820121d639cc2348bf2944f1c547914a2584820cac08a94db1b2611b2511d5372281287e3ab83d294371c4437946ef8036006400b86ee8d13163c3448912941704ec503c389013527f61c689c18e5e1fa24dec5e71aad265e34b877f26b5260e95383331571117e3da845f0f65260607185a892e744b440049718d1e4a6c41a495d8a7e0dc4ab385c10c6523d626c88c90ff726bc64547b194fe3b3455d423583261a7429f8459046a01e21a5ca4d004a2992005cc2517de161c3f785a705ba05f42998d55106e019443888f312da23d400580e906961ec43fd89128017002c05a8e9c91eb2fbc2c385a70a6623ac23b846b0eca1ec407480b50166244c39f95e48f632fbc2d3853316a61ec459f484d801602ccaf292111063153c28645d1a16626ca2bbcf2d19790e7629f8636808b01143f6809b07160e2404e839d0c76557c09d8a7f239a074408a903514260cf42bb8ed128c21a5c34c8981171644cc03b8a6688bf160403b8326873b011404d838b0e2a0e7453f88210f0e117c4d2883d2075117e04d838b008a29fc3c38715168e208404e8a750fda1d5c0688a79067a335c7918b570f66137c22f94dc873b011404e871503a219c44a28cc90fda4094758849d1e460bbea42802508b5011604d838b013a191c0228e8714e901163fe809b07121fb409d804507161c5492d87ef0eae0f2466789af136621e4464883d0ba21a5c3bf86ed046e0bbc40684d885df178c60f809b00ce0e2c1c4809d0e2a0bbc19e801d01f2166c1ce85c90b8e3fec29f842380e618da177c33d132e1bb447a84b3251e0dc406b82ef1fa90aa631d8830808b1c5404e809b07121ff409d828f05520e2c21180451a361a6c010833d0ffa3b448e6908703ea213404b84b90dd61dac4b483c9193521360fa833d08623e741e383ef02d9108e2cd842310531a5c768442388461fb422d8641199e26cc41e87570ba33bdc338442394ea174456d40458e2a027404d83890ffa04ec21180450b3202741478ed108471a644e042a9867a165c76894610d320aa44d68c250fde0f244e0839d971654ca154c5971da20cf4a3084130d32165c40288030c761dacad0839d01f22e2c9fe8422851f026c1c487fd02760aa42cb8829013a1c541d58f230d2e1dfc7d7828e90531ff44068cd48553026c1c582a914e629b435bc641230d0aa6743864125ca2aba060c2a90741026eac186b71b46026ca35809d018220a4a338647130520a66d19583013651ac35b8647157630ec61288c72b06026c35b864714fe36ec55d46b781360304ac186a5a92e40d2200cb030c822b8a063cf230efe4dac3a6409b813a368c0609583018e519c04d8ad7160607a45d1409b818e519c04e8da30182560c04d8ad9086625e44c18dfb292e247c57288e70bf2140488794848137564438a809d0182031ca33809b07563c8c24e9187080115d6996892c88032ac45558aad29122ff204dc715013a368c06087ef0792031c19e836d01ae03c4a2882ef01363e1a177cf230efe569c724874c8137377404d891e818f02746d180c12b061adc1af80c714fe3afc56c40c784c2) (ReplayFast.packedGroup 6 0x4ec7d482138e0230aa0f3c01b002e006449f813b1f521f540128a4f008254d449b88db006e262459782412066106420d8333198a193c52d898e834f2624597824113222dbc38086d70f820e041be81a70d0a1b6c89d8cc5186e39fc08a81171b122cfc8f5888c83530104a9a813b1f521c0400d8019002e1f644c48b2f2c1a4efc49f40418032006c00b804700d606a45cd81e7098e04ec7d487d513122cbc020846b24ea09141238d6d198a0b04a05801b0032005c0128a4f126e236c97781171b12272a020c1a9173604ec7d487d50e4a265442181a91736450411480190036005c235804100d60a6414b8387062e451493f41e78e260a3a0d4c46b02763ea40d48e9f0faa0b04a058025149e462400b80190036352c4ca884313122cbc4c88b6f1316096c023893711b600dc035876105b21d5c4298d5507a640dc37784c703ce0cd4a5941e78cf620ac44a88eb0426436c5ec8913066e2cfc224844b0db21b542fc82470aae1df20d4c0190036005c0d480230582502c09d8fa90d460094527804100d6207c9ee87f52732079c7a482e7052e1f5438c87311312131c6a18cc5139d079e1608dd7281506a600d80170032090c49f83330582502c0128a4f02763ea40d4858708d624dc46d80370faa262c4c48bef11d6244c59785a70bfa17e433c8291089a40cc280852b098e079c341906507a60b2c9bf424382763ea40d482c128160094527858704b6006c00c801711b600dc1cb824306560cdc19a8e110faa035c4c5899317de30944758c6f0b4e0b542fe85f9129605d422584771bbe20cc59f888510e2211c0a880e900a2071c0d0812c8487006c121813b1f520b04a058025149e161c00c80171c221f5406b898b184a0b544a5858725610b5600d9365228208a44eb950b06e1090e09d8fa90486352c74f424382763ea4160940b004a293c2c384a50582502c09d8fa903520094527846b0036006400b88db006e090c1e9881f0f02009440a8b951baa0b4e1d687508487161c341888b0f8a223ca9589131276233c5fc898b0bf249d45a987d71b92141422582450dfe41fa0d4c0190036005c160940b004a293c2c3813b1f5211ac49b88db1c221f544c5898917de2cbc2d38243127e20ec1999033035202c44898291089a131c31f8b20848704ec7d487d5132a210c4c48b2f131631dc160940b004a293c2c38e1101ae006400d801709422614235839705aa110421f8179033e090c1698e7322824d941f8846e84870b04a058025149e161c5f785a711d611ac00d8019002e24dc46d803707d6090c6aa88531102216c9648fab0896377a1f5c2c12816009431f8a4e85ab0e5c09d8fa90faa265442182c12816009452785871c22035c16a82c128160094527858702763ea4708817d0faa262c4c48b2f094211ac00d8019002e24dc46d803707d618fc12142d5879211ac00d83dd05aa45049b2844308df54340e8927e8487161c5f785a711d611bc2958601259202cc0d2888518aa20bc58e8ddf04860df21f5ce1102fa1f544c58bef0b4e2624597893711b600dc1f58d55065649d4888891303ce113459f44a18582502c0128a4f0b0e04ec7d4801b0032005c49b88db006e1f544c58bef184a23ac03685a71f3630ec3f782dd0a663554429888112124b24225854f1bbe143439f891288d71014160940b004a006c00c801708d6261425093392282005c623816d030e3282250c40f08220b04a05832b02763ea40128a4f0b1a1284252c4c705222f22250c2c12816006c00c8017065604ec7d48025149e163449b88db006e1f544c5898912262cbc66286850d0e193c58e8b55022e1b42235d33902763ea43ea898b184a0b04a058025080a103c208846b19a2006c00c801722824d94131816d00e60fbc7cc446b82763ea4160940b0faa2624662898b11d630940128a4f0b1a006400d8017008e24dc46d803700d640dc263864f10b633448a0846b07920f8c1f28c571aaa051c296860088d704ec6178fa8858304ec1328fa8852319e400c801b002e011c03590370de20f4c389867d12950a3e34786f084bf0bc432890aa830718f436f413b8032006c00b8047008204ec6a1872d0cc60a3c2f193df09f6502c218848b04be24f42cb8e8f0522060ca9e42918036006400b804120b217048a48ee924fd060e2cb80171a4a171c0c180d729de13349f08a231d3d097e00d8019002e0a3c09d8d430e5a010402385e327be502c27e857104bd0a3e00c801b002e04ec6a180230b0a0a442f4927f03be502c012828f149d0a4600c801b002e011c020813b1a861cb474d84fd057615c40878b47149e502c12fcc83237d077e08a925f225504ee00d8019002e04ec1488b9b08d649fc0ef8d6f1291077e09d846b24fe179c00b80190036011c1488b9b0576131c253872103be502c209824104be0b049b6893f12c2258c44888cf224249d449e9141160e124435a425f84821c0c253801b0032005c49b88db006e19e43df87c10d0e1a1495988cb119a30dc5b788910d7e1b6c2ee92ed0402445412f4439a2ea1efc21c4291852211ac93f4493935e46fa235c1df1dd2502a1d9c32b09a50a4635181df281604ec2f3829110463a7c66989fd002e006400d813b03be502c02095351cba4bd48a042918276179c60f84c70cf604ec2f38c1f098e129c0ef940b0826)))) (q (q (ReplayFast.packedGroup 6 0x502269c4d315b21ccc2f1894689a7134c55485a30bf60e3453f80e50f5a045440686a5261117ee2d184d30bf6043c03489f3291517ee2d1897909a640d42fd44d389a641a456c44d389a64e2481a44d3871216141418abb09a61ec42d18af70b0a1ccc02985e91b6e2bbc199867b116222ec23492468bf7168c2fd810f0cde208c3f5466f8b4622322fdc5a313e655bc269c9f305061ec2189c1d11a0d009ea4b86311046009a133c3c5077e06dc21841df974a19b40a88545121d009e2fd83130e5e096c4a594970c620a0c093802714d62a740ef81151d620744554892d126a33245a388eb10fe25142f6812d0cde13044b180511546212c48c85f90a52141c2bc4027a92e18c409383970f9e0cac70c802714e628d4500826709a61f8c2f6896314f2261453a867d111e2fe44488b53069a25aa4c2d36f0cf2292a4b5c67d111e54ac4448bf911d211e445c85a92bfa484480c815106a253d444349638f021fd43d9857f278d099e19591bf04ce329c47e89af135a3d5c2388117199211dc701494ba92e53c43184949a27241522fdd4970c620a0c18981270e5e096c1cb8a9b159a53c41958a49142a29c47c88d9b03a224b449a8cc90fc623ac43f88cf128a17b46e2812d1b0a4bbc917866f0982036402888471102216c0a885450bf524fe9a091be927b161c702493797de377462f81d291b71684a30488d95ca161cab748278852109c00b43138c76525c31886a51026205c189842916f6005a3bdc4c50b5903de07b808e8ecb2e9c5b3808e8ddf2bdc54a960d15751b7e2c3806d0b4e3c8407180db13d51b4615f96368d831a1486446b5891e1b022dbc4b3090213d22cecd1f15fd0f4e35f86bd0456124403c42f78c822b2a0abcaef018f190456d40938b3e167404740918b1a0f4a047c08f0126024400b4047808e1c643bf86970f661ed418b815716060bdc2db80c685ef2aec406833305ee40b2063c77f0e32011c3da832500f2055c5818b0106460c5c3d986970e9a156c9a3801702b21f544c5899510861ad406383c107de3b8c55440c78d2e1dfc3a6874f068a41d406346b5880a06ec0d8843f08860f840e88aa914fe0e1c07d8f9e82af1dfc38c80470f6a0c943d986970e9a14d403c86eb2afe4daa023c7190efe1a5c412874f0e9a298c25286eb27fe093422e8017008e055c03b85c504fa1ad425c41578e32209434b877f0e9e1d3425286eb049a298c9ff8017008e08dc580807926b62aec1998c0f1e71011e22e80470d2e01d4039815726d6291ca37862b0ef6186c1a28fc48d6b1d345808079288a14dc29a8ae5206a13e42c690b08b8b1dfc34b87b70b6f14d43a6415b82b6187a063c697018d15564c382968a9f168ca318e432435134e4bc8d3d16b640ba266c78b0f12005a263c4b52025129634b921e89432acc6dd8a7688df1c64129446b9a063ada226c97d1315106e00f9416883307b412943eb98322edc17843d38ca2332c60c439984120024676835102fa458a17fcb55225211242d542eb91ce266a16ac7bf216d0b0601d803d08d90a4640082ff10090a3e2c6912e848728d451c8a5d0fd62912035d1e7151101067948ab0806f52a440a856d102d008e7a485b727a5006e53b8af703be2b4200cc33d07e24f347ba40178582502c0128a4f0032006c00b8047006e131c03580412a6a04ec7d485c50f0e350c066870b12961f5c4c58bef18ee090c4c2881f051e45049ee8b6100450a3e40f8e6c848701ac160940b0032006c00b8047006e131c3c380cd129640dc50f41e7964a169a01bc13b1f520104a9a8701006e502c3ec8989165e2f844c88b6f0482104c1c192b30f82333c2ea86d88353090485a4037804a293c09d8fa9008254d438087d71316163409d8fa9104e006c00c801702763ea40d4894b0cf6079c74f891318e61ff4020953511b600dc61b8b6f04861d5c8b8867b0e02090471e8337066a37f4648855508920bac3be42438036006400b813b0352252c33d81e71d3e244c1959141065201046128bef040236c40118e250ccd079e63b801b0032005c0d4894b02763ea402095350e02079c8a0832b0fae083c1a88991131230dc597824124ea10d413641e78036006400b81a912960104a9a813b1f5221f44c48b2f03ce04ec7d480412a6a005c00d80192c1a24fc1f8833d13ae199c06b8e110045079e00c81a9008208bc1fb8dd48353006c00c801703ce26141218e810032006c00b81a9004600945278587008254d409d8fa90e023b0c23487d113164504195897d07a61a4414786c50a4601dc116428f8d2246ea121c01b002e006449f813b1f520104866953483cf04ec7d480412a6a1c0400c801b002e06a401187d113122cbc4c588eb184a2fbc0128a4f0b0e24dc46d803700da1fbc761817d05ba14cc5a181e7127e0904819839923aa57942a785fc83cf006400d80170352008c0128a4f02763ea402095350e021f444c58c250fde2fbc036817d05ba236c49b85871d8614cc42b896b1aaa220442988eb0d4600dc1cb92c90896377c4be8764835306a474f81e7008204ec00d824307920a3c1f0820122824d94333428f87ca0104a9a824102763ea43ea8991186e1c046a68993107a2dbc00d8019002e24dc46d803704da09bc18c8435087645fc3e08e3d0db219dc2aa8ef1099236a2121c0412a6a) (ReplayFast.packedGroup 6 0x1cbc37b825105ee19bc55e8a8715a229c454d93c519fe19ec025832b170d0bde15080270e5a1c5417b8ac300820424335c66b15ed0bde013872d04a219ec77685cf0e5e0bdc542926d14d10bde013872d04a219ec77685cf04820bdc5378115249e0e0217bc2510cf63bb417b88d914d50bde01382510cf63bb42e786f7041e0bdc82f8a6c85ef09040258b8684a3009c39687150e5e139454f8a8b15822b9c5128a74805f094401382f70506010431d802f16f6210621484d88cd7173c01387150e5e1bdc27280411dda18ec5c68cd70ed6248c44488b9225e546a17bc2f704a2173c15080270e5a1c5439786f709ca208c01b84d909be1dac3c08923108211dc2d3891f0cd62e7c9aa8adc908341145a0466b88ee54ac31e8d2d06662aca17bc5cf004e1cb438a872f09ca2b045428ac30cf60bdca8a8aaa8927101c48742f7804e1cb41508abf05060a0631e804084a3009c39682a105022afc565871509ca1cbc2e7882305ee124c141825089272b0c560867b150a27545558ccf135e26cc6648e2f111620f42e8823f06760ce433542818b9e0a84013871510820a0c1408add15ca2cc466642819082124c15080270e2a40d4140892889270a0c15080270e2a1cbc2728aef15ce2ac456d849322d5210627280270dee1cbc38a82a116960104420864115ed210627280270dee1cbc38a82a1169601040ab88410c822aa2420c0270e5e11dc37b84e51082190454a48418656090445392b310812d2e56d8a8915ba2b9454e832b04822d2a2e7c2a10b9e049a5a5c8a7256525b63208acc92972b6c2c38ace8b9f160c15080270e5a1cbc02c87150dee13944a585e71cba16340208adb157e2a2454e8add0b9e32624a5c0270e5a1c5439782a1126f1f0c3df858d157e2a2453988d915b924a66ae8af6919746fc54a48a791962dbc61b88c718e619ec120936d041e47d4262917084a32b0454c8a8515862b2c195820f04824acc73488c680830a84013872d0e2a1cbc27280410cde3bb41288ac1157e2b0c5c1858d0cf6493a128c0410cde0a8401387150e5e13941288ab115b62b9c8b588cd0c2322444e74251808219bc77680270e2a0a8439784e504a22a845598add2a36101c2c683cb11722f1c4738889074219e4491829f20c1094627280270e5e0a84020866f04a2129c33d936d15122a0413cc58d275d09464ad8c7704a21634035ca9d00d62aba128c961112234ca020c0270e2a0a84396872f0dee13940938041159e2af45438ad12bb2090425382511261010641180270e5a0a84093804102461c5439784e504f228444ea8ac115322a145228ac30656229c33d8c3508f2083c4d890f506aa24dc06f88a1129509e6013872d0e2a1cbc37b84e504f2278450e8a51153e495c5458ae7275a129c4968931126a331c5f78c7719fa2dbc46780e723e626c46ce933a84f3009c39682a1024e1c5437b84771bf6247c4928929198a2d9467e88c300de09e46998027198211dc15087150e5e1bdc4118aa1151a0cac4d886110a4e25b25a0cab115822b9c8b58d931a652cee5548aef15762a5482f8af696732b0454c8aab150a417c56142a1804e1c544118d8b021d0106013872f071e208c3f380270e5a17b4013872d0e2a1cbc27287cf0cde010447b8a8914e610e456e404180820a8430ec58d0c390a862c682a1085e3b3482f8a768cdf208c33787f4808301042c68ada966310345574b2d81aa023a3ded1a5213d187654b8ab115662abc555863d275d10be2178ecd14d5184e89b8a9e83f31bcc37581f904a5137e40a81bf1025136600b86630f1e2e321a3cabb065a2aa20fbc1bf102906b63098ad88213194456e40278212208c3f987f503261f943f1802700f248c49e382e70f7a1ed47ed876b17e217a42f184df12da043c791878b0de206b40fb87cd28de2e441c741f783ee0d1a0d6c237004a00742cf81ad04a6203431d84d3101226bc46484d88213208c3f987f503261f1c3f1802700f248c49e382e70f7a1ed47ed8bf10bc6042426f896d021e3c8c266878b213e46940d640279046064c03b862d0a7a400c0138f3707f51396411872109ca1f943f987f503260b9c03c853f0a7a3a34142900289cb1c8441187bd0fc61fcc3fa91c903262fc403c84e505d23a32183c61d060e1afa595c7231ebd2ca6547875715151a1e343891303ca1b622e8c5d1199d2c7e2178647004a2aa246dc1f711b527e607d89f8960f4b342fc4b05837e198a531c7291bc5296e1208c3716de09c47ec8e3c92db1fcc83387f4860f0c1c172832692bb0cfc1a0808e89272324249476992ba1fe223fc96d0ed1004660987f30fea00440c9847e81eb03d40474a4f9a3a400a525c4d7289925c634786bd0fca0e3c4868971298a12dca884a33846e032a2b6c56d0cc528ae348909a944718f476641fba68a407c0fd8345868a023a50fc97928fa281c55483cb0ac227ae1c69152930f15a40de8016930b008434d908692d70d240924963970a1af23c2c72d0fd103b6096812f016203b2065d3eb01961bc23c1c7830f0a005a4a5c6fd10a6447493c446b8e6211aa4a3c33d0789243e199924f206523ee4d0899b11922f844048d4491631f1c3a785670ea5223647d8cce8f63204c40a8f31037e005a3d6c53f0b911a9607e81930b8d19be9e38823185917ee2f3838b01fe)) (q (ReplayFast.packedGroup 6 0x3cc04740f181e2023a0b4c169011d0326064808e82df166c04740c5818a023a057c0af011d007e00f816e82db007c0b6411d803e047200ec01d02d9202e31e8ae28f570d1465c47a981ae01b23d3c41316051e16990811c89e7579c2ed8d3309e51ba656b952515591a167d08ff7011d057e0af808e8cbf54bc07a836c8c6b1704915939e868b0d0c1a245fb8ff21b1c1e4884e803306447a4862501f20b8400c45b78e0e4d4a2cfc9911312069c5b78b2f198a4e549b681190f7e1f0450b8e4b1f76217a1a0ce931342039c06f8e4311163c84342820a835f03f431385c6824303fc1c585e700b2051474285fb035e167c0908e5d06821244932907106dd167e2fd838b0bce3a140d7889902411556ac3939e8a230cac33d86fd21a513764598d96892f125c93a44b7812a099a1acd28706b112d62fe85f902ea112c59b44999c6a33c223acbbf12ae1c3c347910b0bce330c4b890ad019511762f387e688370f841958e78870b4b541f08fca864706fc5c743158b2e4e7c2e185c72872122c31a428581fe3caa119c0251596043c8cc805704660094087919914fe2bdc6db8439152909fe2f187848467009ca4242218d92043c01280270466178c11092248467009c01289c1071a0e241af94850d9249f43b68ef708265034a4e88de8443499c37d9485004a03549338647244a248c3b68777094e29644f4822120f6104c19596011d72511a110c76d00d246647748a7883ff360c85e40d5940e01a44f580d50bc6015c38e8027004a09fc4c281ff0fbe08cca428057052e0c8c4c2832505864e7c012835f0b2e08847f082850f92099c18a8d75141e18ec84843158d3218648d194dd058f13343794221a73e165c03c82210dda421c37884cd08ba468a110cac126560882142c6ed210e1eac242935c84670a14119807717e107fe38e81fe84ff035403489eb046e009413f829b821a2aa213fc027004a09fc46489af0533334ca42427f865611b4959881883ff0a6c14c8985064a08ca0b2c413155104367748a6a81ab01a406a810d0f161e240b2410d81aa1dac034871d25ce27ac2cb8027004a0d7c3c484cd021a07fc378841b210d07fe012823703fe18ec481899b17c220044fb8a7e83ff09340ff824f8b2e0b1c31094eb282d07fe0b3865e821b035438e87e325c61e9c086827f0dd213f2086c71d00d203543f187a70b6e1ea426689eb25ce1bc408685970f9a0b1c047941709ba4fba086c71d00d203543f18027004a1e9c2db84cd13d60d7c3b592e70b2e18ec0df81b9021a13ac6e5410d901a23ecb0340d580d24b8c38e80d5021a07fc0b286ed0dd6093413d84b31852023c2cb92390b9107fe25a86f304fe15f427e416582ca005a086c0d500d21c7497389eb0b2e009c0128099049e04349b387c915820d7c7fe832303fe10b423a831509ba155206ac71d01aa01a438e92e3004e4b9c4f58597004a0d7c1c287c90d322b040b2843108ea35d424a8623266e58b223ac5c901ae468448296071342266c45e88c917c223bc59d880a82cb2b0434d87c90cf2009c01289eb06be4b9c0b282c70c7606fc1318eed212257e450f8aba870b165c37686eb04f60e1404b84b90837544420d4385802e12dc7a74133871a4b8a034c10f0b3e0e344f9810f167201a438e80d58132093c5c4936680d32d04087871d004a01a40138017140e3bb406a863b20f219e4a428ccf135e26b44458c250756558a06ac02500d2043c38e8b41002e281c77684752a02203459c80271e7a2c8c0478b4b0f9204cc0a386210c36126428886f30c7208dc0c88b1501aa26bc08588c907092d2e01294d7028e04ca5a0c025021e1c740348027140e521432f863b199e26b461283ab12ea2ae4ab18f78962b52144b7c80d191504cea42880d026626b4645465f8cbe025c1638ac112de2c5259cc10f004a01a4013876b140e521466f89ad184a0eac59c459f804e2c2c2cf802500d22d023ddc6ed04f61eea5a0d18d265e0eac4cd8be116771d5cad5459f804a01a4ace42c78b3e007c04b82c6967325d456b8ab9211e2a9a585ca07021d174632385d095831a6434d808e94770e245854929831e0ba41b483fa921f165ca1847a3871a1e8a190c81719120c8446cc429002d208e75a86748f33207433746df878a407c161466fa7761fca335c721168d184620288168b9f23ac76944e59ab6334217bca7f0d96325469d42a187c61b7a140c3e1147509463cb8799002d01ae0358ad2821319047bf406b94f22b7c92a8aa28083141c9e1402f894e399c69940278b9e009c396872f00b21c542728251005e19bc72e8b39005e009c39784e50e5a01641288e5d00820a84822802f004e1cbc272872d00b2094472e80410c761c5433781090b9e0a8437b806b26aa1dac4a78b3b0ca22d2a035c02f004e1cbc272872d00b2094472e866f0542256c63b806b005e009c39784e50e5a01641288e5d050100be084802f0542009c396872f09ca2b3c55e8acd150e19ec253936d050718444b04109805e009c38a8ad10cde1cb456184e504a21cbc02c8e5d0cd600bc013871515a20944150872d0e5e01642728e5d02120102128c02f004e1c54411825105064f74568428384a20a0c41193dc85070944141802f004e1cb439784e5159e2af45438a71155a19ecaa84251805e173c013872d0e2a) (q (ReplayFast.packedGroup 6 0xb3c60d925682af1fb4a4a87e7135a1fb4a4a81e515ce2ba459d810f059e4a34410948502ae3dfa3f3c95b118e2b9c491838d071630545bb8f610ed6489493a88211ce10796573892315d21d743af8a51143a1fb42f385e91f0e043c1628b370b0a129c22d89c9141a331c4968931016a2fbc4758b6f1bf617e425a873b03ca1b72167c7ed292a2cec087894b15ce248c5948241059e521441087e70bd241141628c15005d0b3ea468ae716521fb4120949516763e1c4918a5113c22874574841313764c3c4d789ad07ca232471782cf083d2cee8a987ed08ba2b0441086f70e5e531ca424069804a043c505949700d22ce6092800c966f191c822802529091a2e19a868a96472c54574876323552c563af875722a1296e32d9004941b049ca95888f08ee22444e4d045275916de19985b6938f1c5c0b549bd8c8223424d1c66d0ce214c46c040b7816e477a495cca50eee4c02434c713009910961958424909b1ddc5ea46578cae105c402454b893a272a0ccc2011d2504ce2b28b04801b003438a80271572152c099809d152e2d1c0cc8abb14da24ac6df8a828267009c55c800d0266011454b4133801a06645368ab10a96009c55c841b02662a0a2a5c84d0bd2152a426c00d0e2a21345568aab0a9652244348ab10d1e11d44108d5f1237334c55d4869909a2ab423b8dfb1c86268401389a28a9729b40ccc02710d22a5c55c81d10a96269441e86710c8e18f40cc484d9236213453649a390d22a5c2a58ab8924b035c74988a58402229248dc00d13d62a0c4348a971dda009c55c841b2ad63a4c8e18ab091eb519c0904869801a009c0228ab8909b3ba40c181988c3b199404745ab8bce4c42150c1ed045902262d5808902550036006861d021e2abc55689d114822834013863d15720a8409194e71576333c183c00b13590a8630e8aad14da043c557811b8c7a3afa006c61d155a043c557858702362acc0068a971dda009c55c956b2bf22134749400d91ea2aec555861d155a043c5578ab30b0e046c4e88a41141a009c39088210af62ae46618a8314da1c0c0258307001a18ec66b8ab50d06296c4d188690fde0cd4150430790421c845a3892514b619e418348f58c3a2ab40878aaf0c8246fc4d78e4300192136341820114562ad230ec61d1506046c5598721109a20849ef8b4712362aac2f38a97144a29b2426c61d1506213454b880d1576046c5598241137a26e41c588f4937b1874541884d152e203455d8ab30482048447a491b82362acc30e8a8317762aac090843914d921360138ab9156618745418241101a125a30ec61d07122a5c1c68ab314da009c55c83b3157600949ef8aaf12362aaa30ec11b156626e4555861d10422aec4068ee9199a29b42c6884d155d18767b5811a847f1a4c047411b937a08fc0128aaf023615ec9ef861c937b2a0c11f811b1562009c4108ab9137a179c66c841b152d26f611f8025155e046c9ef8aab156629b448dc1d1114718f470e89ce8aef09044b8423f95622aec08d85771556246c541823f04c22aea11fcab304821bf455d864713a229044648e2f047e228c98d8119022e3624648491b937a3ba453645779576191c5598ab10cf6274452086fb094e3bfcb108abb1566009c55c8ab10df619ec2bb87790c8e3bfc4e88a41141a25144d78f5321763d444e441ff8c8e26bc0ff48a39566090455d880d1b6a333a08dcab3021e2abc4518abb15622ab42c3867b13a2290450680271572246c7cd87630ec2214c5a1811b135e19546678cdf0cae3022451cb151146208439687e49147009c0878aaf155a2ac455989c70712228c54149c79572043c557891b2c0d228e55886fd0b0e19ec4e88a41141a0e2c5368241114625144d0863d2189228e72188a30236413c2d489c701c6214a58acab1021e2abc556802715722aac23b85870b4e1d5c48f8ab5198a335c31d93789583179c3f4484d871a043c285c5e7138106662858aba801b168c2c385a913a229040138ab9008a00345558f2126f2161c4968cc9184a23ac4a28f530fde17f433882dd01660664a10400d8b0e009c55c84c113a229040228ab3001a247c5f78e4311ce250c4d08f530bf219b43f7852d0a8a0b746b8400d804e161c2d3872d09822134006899b134a239c41e85f90cda2c94225854511e711f47d28578801b2ac455c85870b4e11a403684c113a2290450687ef05ba05f429980650d7a23cc34a869308fa5604057800d218a470425a484d804e2ae42c385a700da168c26089d11482413c238891b0eae3e6c3b18d551102242404188eb128626b4862945329ce195455d40838b0e17f42fc884d02a2020c286491b955a161c4d0899b134a390c473883d00da169c23b84790c7a17f42fc80b302ea219c33681510a8a246a52cd3c1044603e251dcf9b0eba3554ac992cf1005287e3b095cb1689285e32680310ce1002e5f7800b00d9283e19880df06a90306199882f16aa217c8ea80c093ef130c2d349f3903a20524f4c0f90f9925c633d802e927324e42d444b5805212d21d7c32d075d23ee3fe94648d4300a435048a78c8e4c7a44cc709114d1aee77486ba81df00840774609804a1822149c7910525213e0b18dca9033024ca9f41af8b2e06ba2cdc33f147505be3c88d3e81f316640b7408f81f2023a0aec15d011d058e0b1808e81e7) (ReplayFast.packedGroup 6 0x289c57b4b45952a2bbc1078d09033229fc5658a6513ea28c47e646158c2a2bda0ccca95168a048455480271606106c5a2812115522a540138b0306562bbc39083e103322b2c33c868f15ee1c0c1208db31dc6256a0cccb0303321afa3cfc5990b8e170c07e879e968b048c565802716821c545058b0315524b545658e43112e4c5ca314b41804e2c0c56c8a6513ea28c457b810f15ca273c005892c921b03fc4864341aa6e33441f0832b06812cee35f82819552080414043d7801a0f5c96b4b3798da2aa2594c43915ed2c8e07985c6961f12243d546158c2a045425382411afa498449a87c1119e35ca574c2e30ea129460db801c941b0cf480b86848acf1d3c3a985670a45277e2f48727168e277c1f087270fde3a4c4d082012406222a492c3e1124a54da4f9c099012a198c7f149eb804e2c0a2bac575238d277eac08aa8929f253c19189f28ad315a44a749c9811e0db24ccc14716591a668d891be850b1a6434d808e828b0e2c2f38145050926363bf874e81eb03d4596496b8d461f3c81186f9008e2bda4a5c94b203e186c30f8565002d252e0b38b689293195c42d92cf2425243641a822b187e17241b6848912b920d641a836e8263165c9f081310a32188c30f806102d123d647a85739e920fdc2b948f5921a23d4622823f8d2a08fa486ca591207172c47ac49128ed15ce7a4822b0ae60dc441ac7c9161e25722b9cf49045617042b94769867a32847a4862504561da41b885738d8a3f0411f429b8c7e15cc336411b906a2a74540811b154a0a6c550870114d6236675987d6906b0a6c550811b154a2a0401281650e02090453587d313122cbc44d42fd999e2aa214dc29b14d6163458f8e208537046c5528a81153a303c5358115154a009455488350ed6059451e89cd14122f5c98d83830f860cdc11b82fd0faa26245f08cc518963d442ee8b1d093a2d54379922d16b22a6208dc38f0236560c14d411b91b2043c54e8a9b023629aa46cc38f04fe2a045508a6b08722a6241ac7fd02ca2f3a3f3c18f07851ef67668a7c85df25d49918a7c84ef1a3c3878787261620d413b951119b90b6e85780ca859f29cc0728acc858b1e3446c881682af1fb416d949500d20bbc71b8157059e0b143de8f61083648fc59447bd8fda0b6ca4a82ef1c6e0b3c73782c485df1fb416d949505de3e1c16782c527be3ba4a4242ef8fda0b6ca4a80690b46043c22d858705de38823d7c38705091b961f28c2a859f1ebc3f69485098201a4110949503ca1f444c48be11ea21b943f68221292a1ebca42898917c2367c260806903ca248c4c88b6f109a262c61282cf1f362c8a3d7c7ed004a116c2608069044252540f28923191a0b3c0cd87d08dab1b6417e86d48e7f105c97b4299935a46fa110c6e500d2248c3f684a70e7e116c0129485053226bc717936d16523ba41108e3726aa055a14cc7ed004a0a6239fc7ed0dca129c034892305de272c101893119923d845b789af26da333c594857b29090bbe323863d05dd066e31e898b1312264c6128cc5107a1fbc16e88eb0b1a176c785867124b2244c2fe819b017635541cd941e8d5f1d7c7bf89bb24761aba372c0692a25033e2c68b1880d31fb40348787290a1dac2098803135a309448187ed05b60114a4a40698fda033ca4280691dd238da270c169165901a63f682db292a01a406794850e2a27ac5608b29071636fc7b040698fda0b6ca4a80cf290a282c034890308b60f56416899a875f179c60f4321871e41da067c7ed05b6525438a88210f660c7c00680cf1ec2330c6138e36863f2084190855f0f610c1618e844285b71fb43ea898917c20a648a683970fda1f544c9883d131233144c588eb184a0b3c012845b0fde496416e83e50c7a163403886710bfa21944a442cf8ec21d74574423d860a005a045c4cd01161bca101c58d063e175a0f2d3750479033e3f684e116520f5c19687bd08b61fbc74989a1133600ac16d820f040622f44738ae9143a29443ae80cf1f0e07941d78509208a17e2067c0cf07aa179c5a3873e819f13843f687bd08b60b3c1a48e37019e1cfa167c349059d0f562708b29065a0f5c1cb87ed1d26083c574875d14a228743f789a1117a0d243d7894311be00ac38a81571c6e07448d68eab0dca0f5452f915a8f7b13841a4802502491cfe4b584e18fda13848bd948489c3208439783d7065a0e5c3f6802508b61fbc4cd88e71342163431e888b0bf219e4491873f0f0e4c2c3da8237062e13844cc42cf9ec20cb41cb858d124657e2067c7ed004a116c7b08715019e1e1c37586ed093a08dc31e8fb2819f009c38a8679019e2a4c16787bd0bce2d1c09247bd824a0c1e1c79582859f009c57680272ac62a9c1cb89df131a22e2067c68f184e38dc0678821024a23d450540cf8d1e309c71b8699072e1c546619077183e24340928137019e1e1caaf8c31006e1bcc3de808a83cb01a44a541578f9e048c52889e1143a1fb40f28157071a4a3459d88211f0e043ca42845b060e46fa0abcb290fda525457382cf04820e2c0ab8f610fce539ca4247e78826125a0abc7ed292a07945738a5113c22874574815718ee1f9c1c6838b29d22ca460a8f6124ae029c1a994c712fa080c06b94850b06009422d894b21b6107c2e485c702e20e723f3c1570fda52540f28ae715d22cec087894b12fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc08385e30bce015c1c49285159629fc0e88af711462b942cb81eb0466309c55d889302623ff462d410780ce2b6408385e909a625e417b8aa9141620fa083c10708da268401386ca88db2b2c0338897097e27aa083caa91596041c0918a0b1681041e5548acb00ce015c585806715520e2456c8ae5035a009c3978a0b15ee041c5778b610df619ec721894d13421e921a7caf714fe27d453285e3159603644a088dd117221d41a780a713d50d3e53f834900ce096c5188a6503a237146bd92e1069e1584222840f0822021c09cc8b7063903662538115165e33142368d7d245a11546988bdc80e712fc2f3848715960d2439483e10ac2104453f86bb0b2e01cc6138abb07c21fb41a489f514ca153c57b80d911de39cc06b82010b9604e424494391a1a05a206cc4a7117223045978cc518de494406c8dc48a9f2e1487344bf890e2b2c3948ad9065617b409183e119a22d044d08e930d1e390c6e844878bc617a456c897914fe538469e8abb123e525c6629035205d04e63488138886b080468543db8d22550a191d07906450f5e5af82412b650a5e34b898c8503009450c41eb804a019c03980270e5e2c0c0f58ad9021e282ca4b860915522aec14085e90866153a140c0251552009c5819497068e2b6453f80e507ad07ae2cb862703d6178c0128067273e09641c683890502009c5818aa907c229fc0398aef184e158455d8405068a1f3492281690d3e52fa140c4812622172212cc02500ce178c4e042178e5e466402b928483d700940338073273e165c0138b0303d60e341c48a7f1552309c08a81d118ce2aec20294851ede0adc59e8345042d07ae0128067064a009c581872f1582015c9428281053901ce012889f15ee07ac0398b030c4a2d242438fc112962cdc087822b044e1f243498b0115522a54195917f296e101410bc169248907ae012804d144a019a039c89f004a10d434a807300ce043c9cf86231ade089c1928e8d091e015c14b825901320c44adf4073804a2c043ea8989165e26445b7898b184a009444f8af7086a1a4457e87ed16021f2433c86a313ea28c42f9834b0fde1d7c3ae83c900e64e7c56c8a13097e2aec19983db1226107c6aa8b430b12225430282ab048a07ac1be821723aa1c043b78e3c80e730943f68025086a1fbc1e487c900ee01cc31c8103045618d43634a3388d236aa21ac025113e2bdc5198b0116262aa4720939f15b21f544c5899117de30dc60381390d7a2a5410084690e0209041368c2b0b4e1f0c21a917e946700940338a33021d2c4e01283490fda227c1f08b13021e2ca45804b3b8e022a52589c025113e2bdc7678a330d7e2b2c0338a9504022c04381904a913f0094347889f0e1a2cdc5818b1316752cde24386bc9653277c581489f804a019c3478729187a2c0c04e8a33113d2c4e0128b010d1e1c34720939f0faa262c5f786bd08d2518a51fc345078928ce4b2939e942700945818b0122c2284c55d4a258e5201324a5c4870d8d227e0128139044e08745a6949708d2227c4d08e4328c5121e23480250c4a2b64243868f021e300c5804487806a2d245218025027230f472082e905c2019c54a8aa9160252dc1958487078a0f0c202834522fe115c9c38af6890f05a42448025292e2c0409c8161090e01e41138a9515b2120c565870b08d225e4761481981262064874861e897f00945098aa9290a252c34a84be9297525c5128025104a024c519869302d2252c83690509467301c72090031a3a37d2512c70d0099284e01294971602352c58149df9a962aa2433c64310cd26e63408339111108d62e385c9046a125249cc7c906522c4a492c83710a6221c417844b2591056e0498193031e056c2908b2c920f03cc2e4489f966e2aea42ac0210d3e159a357c75d0d5d197604981690c3e2de44a540c7818e382c53a448d8e4e1a442464615947e0264892448d8d7e1af44cf848d0906159a157cdfb08d219b49f191c681971a4465995450d7a44942468483013228fc2b3406781960abc39386151552227c2f1848f1372197403384ff1d1a15fc42a489f855e185455480cb2b020abc30a8aa9013a20fe08786e08c2b009c58182af01960f8430a8cd1134220fc53f832b12f2277a30ac02716060cac4924359841e0f846688e9313421d8c198832f117a0d6492042af804e2c0c1578aa915de106c54a44fd868a1f32157c2af004e011458142bba0362572157c0cb055e0cf4737802714250abe0658e6f152a2bdc12080cb00aa29fc0e881150dc2043c2f1802714260aec2b8857f0afa4be415784050706305c46642afa7b20efc1e08315055e059c00b42bb8e5a043c2f1925309fa0264a34856b03334c143db40cb81962aa40cc8a7f15962a5415d809d16510aee0138b0301962aa40228a951a12066453f86151595032e54a8acb033229fc02580cb15b225e407281d11271032e5a280271606055c0658721113e2cbc51240cb968a1c840138b0315fa2a540cc8a7f06922b2c0258a6513ea28c451989a7120e10e457b868f21ce032c84a8469091208dc0f6820122f208b413582cb05ca3d3c15d8fbd032e0c647574a338e42233c512ca95033229fc5658a25022a0cac57b83810d1e28ca5a5c98d15ed2d165a28691152a066453f8349159628ac4cf874f0efe2ca25a2c027168a2c0a513c49d094e) (ReplayFast.packedGroup 6 0x19442f0893116de009c516803d18d624b44758c25136e090a0acc2311432163401e803b136e00fc0ac8a2d0c7a17844968931184a23ac5b78c910db21a0c121c05b0fde17e42fe82dd0a5a05dc950415982b2009c5144159846228642c6815884630094518925f004a28c4323803b007e177a0d5c03d007600fc37b8231143a32444b08891035628640128a310c8e177a0d5c1ab14521cb4508803f007a1bdc1188a1d05063242118c1ab0e4228a20d5c6c90f9e013450c858d0dee056667391ec825f1f1c34a8693120d02a619a8286814b1e043a640a3857e0adc0b181590a2e01e2050c02715c1026e488850c80ff4d243a6407daac623ea02fc05f071a560a03dc80b15ae07a42ba405f8e3a1a5c3c8805f004a01ec03e818315c501f603d871d0f221a5c375849d0dda08dc012807d1fd201fc5038a9c80ff07447d98c670c761014a17407d830601ee38e87910d2e1bac24e805f004a29cc53e863d140e080c535405f8dd615a44a7405d822a0e041c187c30356366a02dc05d06963ba402d405d80b60284052812e80b7028c52e80a9146a08c40878a4d048629943288a4900f601f402e807f00b6017c5d6809b147202840528df9114625145228e4319921ccc2f480531bf61e748e34243946a08c40518a5d0152043c526809b00f601f402e807f00b6017c5d680a11146208412142318146297404d8a39045b0e3428540a98146297404d8a390152281c51e40a9815208b453080a108260f843fb422d814609c2054c09b1472028c52e80a1014a29941a580a914c220743d18a35025f04bc2c68822815329940518a5d2b06028c52e809b14720e240548a3c81471f54051899283e308fc2e541ed8e5608a41b587c91a2225720f5c15d00f104be31e86470695027e86b821b01f1026e0978a5d00f601f402e807f00b6017c04d8bad0e021f444c88c3700f601f402e807f00b6017c04d8bad025e2974380809e825f0dd40548a3d025e38a4a9c83c907a21014520833d082629944108817102a3f142b6412f91c6028e41e9258813f028c04f91d881530f8497f8e28813701fc03e807b00be016c02e81eb235604bc194809b147a02a452e802714c20f84714830d11c208047e540a98152425404d8a3d025e0ca410081ed14c20f8463d8e2883db026c12d812f03e208b41748dd505722992054c09b147a04bc12d83fd03e208c204dc0a9013604bc19e81ed148102a6097833d148202a4530802714ba07b60f680a30142101c6308442815301140548a3484d712042e140a994ba07b43e9899318de027c05080a883db04bc12d86f70e160aec522412f83da09ac52e812f0402017402f807b00fa01fc02d839d22a109ae0f5805d00be01ec03e807f00b607b48a8805d00fe017c03e805b00f646ac3ab837483db0c0452e812f0402027451e81ed069e1c3c522868f0146027c13582370de2127404e8a3d004e2984387868f013e029435e83e108d238a44708901099d0d3e0138a611dc62282180c1ed148a1c2c097820106010ae605080a50c8e31fc33a41ed83da096c097868f0e221bc4809878b083107b62598711025e1a3c12d834f14ba02744e18a4908561bb435e81ed14960ae4116442b8b0a1a3c3b58787257e29921a7c9c31492161424e868f025e0804051809f0faa26444c48c3717c2331413585dd046e02f466d876b1e4e2992097c12f147a0d3c52e83fd80ba01fc02f807d00b601ec84a9151041e0e763838300869f0d3c1bac02714c10d3e02e807f00be01f402d807b03d646ac186c07f00fa01ec02f805b1a562c52138c02714b904be0978a5d004e0c3204dca5d0716026a097c34f01ae017403f805f00fa016c03d81eb2356028c04f80a1073a4544383867d10fa26444c98995186e31bc4218271025e28d407f8a492a720dd420992b906950e7634787d5132233f436286bf08d21bdc3889214869f1f544ca884324c638a218ac23709490c360228a6083d70a5c0f5869704b6129418681b486031f4c5e8911a819732cc1808e410d7a551406585372a5a3d24a3b430188a21a3217bc69704b31dfc119c74f0f6a10ac180832683d707ac38a8a5c83d707ac4c88c37046507ae02e805f00f601f403f805b03d621f48a842338dee028c04f8271046e1f5c4c88cfd0dee1a5c04f80a50efe1c5c37a918f1489085e24085c883d71c3c3888a450dee297434b809f014a1f5c4c88c3719fa446c87184d4835f144c3a841ad8d223902083c9ef0ce1035671c898880e740d4157406780e6019c013872f01aa2b6430481ad020e0bdc60d8aa881ab019c03989fd01a904c61c680ff24ca4c348cc85c90d4a0e7206ac0d500ce01cc0138b0314fe04c497383890dc208cc61383152bee2aea098c07301aa1b840f5890e81ab0354370810780ce01cc4fe40d580ce01cc0f585970b8e035c06a8abb2c5a1464290810714fe074446a8aa9020201e41c48259042d041e0139199035e03cc1fe8079064a57ba06ac07300ce03544fe8a7e81ab07ac03985970b8e019c039812301ae07ac0138b0318363dbc55491a10eca0f8430f88ef0a4231dc27e88df0d4e3be2039c067020e179c2f18a7f159604c438e834f1552009c5818073184e1aec55d81eb0b2e03542758765094a289c31d9296869f019c5038131820e179c098834f155104c60138b0300ce)) (q (ReplayFast.packedGroup 6 0x55c1af82190902170409e813f071a01622aac1fd004a06c401a85e70a2b055c1af435582ce07f40d88025006a013401080970b2e1884490846513d20ca40ab821980ce51ac553835f0f4e2bb440285e7135e172445e80d706aa27f48d341b1836207f602685970a421a742aa91a28363009401a81b102ae51aa0d8d49502ae056e3d38c4d1605050e5808aef17522bda026c16702b6349431283451dca00940d8882502860adc25b82e70b2e18843e686970e8a01343da41b182ce056c69286251dca00941a2924502860adc25b83c90376165c0338f6f165a03cc7b2835e82b7050c1a28597037e06f49c1815b2345050e2cb8345012e08640df8167078e07f442740358b2e050c01a81b1049d056e0b383c1248a14644ff815b00f106c60d88b3d00c20adc9cf41b189121a4c0108143006a059c04a8263067a1af443494988287059c04a85972062050c9cf8ee5234606fc0d885cb049e145429080790586063c955424fa0621eac42741b18b2e12243d594388287059c2cb814309120d143d595492489050e2cb903102ce050c92287c9067a1af439494988287165c0df8721112900d60df8597028600d444a804d0b2e06fc0b38ee5028600d444a88690b92349444981bb036241bca3a824e806b059c0df8ee50376165c01a8489068a290c596424f8b7641bc2f8414382ce06fc6928ee51126165c2de85c1112a0134388824f10d201641c88142849f165c0b38d250b7a189c98e93110f56093a44ac0970d7a3c0434982189127188cad8822b260e397c2e0823f10d21b0a43fc09302d2187a019c033135d217e3af875d064d216ea93863d004a2b8242bc1cf03963b5c1934853a9621772157c83d055d144628888c68137019404d483f8a2e1d3241ccadd1a662afa229c453090e221a41bc3df2b6920ce2c68a9c905f3eb4568482388560c9a407c3d7064d0366a87823c815316344464003800602a202dc05b01b11e9602d92a08f3b000c02d89248d5f016c357478b8006016c4d147658006016c4a4435980b6000c1ac43418006016c1a040c18006016c060404180b6000c02041ff80b6000c0ff473380b6000c50f44b58006016c25a459f8006016c2cf400b8006016c00546e18006016c51d42ff80060bfa1ccc05b0731082e02d800304151b76001805b101d069e001805b034d1a86001805b0d411b2e001805b12e51a9e001805b24f10926001805b0491037602d800301b90606001805b0301074e02d800303a50c2e001805b0615107e02d841e8d1b000c6e04675800622fa32fc00320fd18e602d90d88c6b016c001908a8c13000c02d8eba8c0b000c94f45d98006016cac9457580b6000c64e45698006016c832456180064a622a9c00300b64b3a0a4c05b000605222a8c05b2695142e001805b0aa113d600190da89ab000c954420d8006016c10644d380b6000c73144d18006297a267c05b0006490a25fc05b1b11129600190de890f000c419446d80062d5222ac05b000642e2228c003105d10ae0018b3e8833000c02d8b1c87fb000c02d885e87af016c001885a873b000c02d8838810f000c02d80868703016c41b437580b6215a032c05b00c90d3e02d88528697016c5a1432780b63552186c0031ead0c0602d8b748583016c59042b99c664d52143cee914dd0a0e7178cc908aa4d5453a42818e420f4a138c4a7198d08f65498af51592547438183d684632a7c92b8a8b0aa62bb210bc95122e106aeaee90d1151505663ab8aed15ae25d40f486b28257294c29c885481cb1ee45a883268113016c00184a70b3e1f5a03ac333156d01be39884f4807f01d42b3403d87420ea40bb90e0807725743e585e501fe085a01cc95d0cbd000e01f803d00760e0c2098a31004a28642c6800314522f2c8f6400f9a023062003cbef1b61000e0018cc50071000e43a80071422000c510803d0076003c500946714120cac1c0803f919a224401cc03b007e177c03886470111003e01c803b219d001e0038003144200e401d803f001e28c4012882114320ebc2c6863d140217640378934801f00ec01f864724be177a003ca15000e287423b8585007600fc6fd891f198a1764895863d0111001e0078a09000e28040018a2108ea009c4108a2d1a6e28c2044c281146102063878c0c800f28540018a21010228740038585007200ec072812b10ea33148f64081942a16140018a21007200ec23b808901ca28240408a071409020650a8477007200fc38484d1265a23fa037c87f219d003e001809d1441001e04e8a088007000c5188007104208c450c858d007600fc003863d0bc224d4467887f000628c40ac81ab0072003c50287031422539c8678a00801f378c1608a08800f28a40038a2d02b21be450e8701140a1bfc5088231143206ac0078a1516122fa433c8229141201bc2c691ec80df08c450c858d20f9003e037892d17de30946fd84690d8e08a46688a08800f056437c8a1d0e02281437f8a11000628c40d5803d007e207c3f9936f0cf2001450a806f12622dbc36e876b10261ecc40a87b509be157c11e400597d2089c7a44003846228642c6803b007e19442f088911326459401f803d046228642c6803b0ca217844988b6f18d624b44758c250102001c0028003136e009c51685f90bfa09c43f787630ec205dc0074271846228642c6803b007e) (q (ReplayFast.packedGroup 6 0x9402d858d101615dc57a94b5125a24c467e8b6f25ba31dc5f788210fc62b2454987032a3a009402d858d101627c46618aa70bce2b5c807868713621b0413891f30c8d15de3c3955f0132117a1c2cac9004a016c2c6880b0dee1cbc390871515262bb42bb8af4849f208461841cd804a016c1278ad70b0e202c44e94b5125a2fbc2bd882112ae0732127c24f21ce009402d858d10161ca479a94b515ea24b44108a63154e0cac3de8ab9070a25f457d424f804a016c2c6880b0e523cd4244889d296a24d4467882114c61f8cabe85b10f7a10143088ab9102a093c2b6489d8e5209da3f5c09910351ec604a842904c51ebe34984590d791abe19f8dce8c8f037c07388228b73156caf645038c8e18f4033802500b50e7e40b881308521e341cf44ffa40212fa276c2e11e9111fe2dc86c486b718b47a48625278e4ed444e412f891e04bc76742c58c5a3d2431282b510a90abe3e385c684ff1cc42bf84fe84d3103483141ff80a60e1c4fc87ae80e70dd445b405b80b6009c22d8073151207fc54e805b15b6083c0138ae3014220843c08cd704d200343d8855f0f660cac053871511722b7459788ee83ff0abc006827f0e5a2afc02d8adb03fe2b7433d807306b62a22157c27f0e5a2afc02d8adb03fe2b7433d80a1104201cc5448397058a18ec21c88ff19b229ca13fc05b15b607fc56e867b004e2b8c050882100e62a243e78cc30fc629cc13f82c50c7623fc75f88f684ff47a435641ff804e011457140a18f9e028457181ff153a016c56d807308362a220ffc06702662b340ff827f071611fa0ffc133159a01cc0ff812114e507fe774806682671f3c0508ae300ce01cc54481331b7e2a72099d0350b46019c571805b15b627745058add0aa2333a040ce4319920aba039c073159a04cc1ae8a7301022a740138ae307c21aec0e88c27058a18ec73e413381022a740398acd004e1cbc4108ae300ce0f8466889a710863cd4b048a7281033cdc0398acd07121cbc4108ac10d7629ca039c07301023cdc54e408182662b8c0ff806700b62b6c0408a7300e61fac55f84770b46049c6fd891f1c8633144d08c6d08b60b1402f863b107107fe02d8adb010229cc03987eb1c762afa039c13315c60204539872f104207fc56e8a07153a33444d089a51c86332441e84ed157e17a403944ed82662b8c0ff8add140e2a7466889a11c86016c2818ada83ff208402d8adb03fe2afc81a8d5c83ff020491f8a72810302040998ae28103020454e857b03fd125e02f815683ff020454e81ff140e2b720ffc081153a40d42d181270712016c56d867b177a250c70a40818f9e4b6c0508ae280b7016c040882100cd02ae3938c5d071208a483480ab09da07fa1c2c6910e521afc35e821d09120d144f4408182662b8c0408a8908260e1404e8a9d25ea125c40182370ed602f21c2cadd0d5e11fc0408a8902662b8c44f83848d5f1ff40998ae308fe104c64589ad184a26bc6649035024e334441c9581153911fe7748a72870b0e1454e43b3933e2f921c2c4131e990b3ea1e86ae83ff08a439483890a1e429a040c3b3153a08a41c282cf157e04cc57187fd13ba02040938add206a34cc6668da51456332420a8adf0ebe07fa1d9c1331a6e2b8a1c2c2cf1ade015c0998ae3070a11fc54e4385876629ca167c13315c648fc4838a9d065654dc1c280d7114a0b3a483d23f14e604cc57187fd071207b481a83c91203074473e405b920229cc02d86ba9203240423a8adc9203255c544805b00ce104c120813315c6125c54e8721198504ce3e780a080b7016c0138ae3026629cc0e882c507a2101c3fb434187ae217a162c00d1fa60b144094133804e2b8c3908b4713ba255c8858cc30bce2a2455f8a9d159a049c23a834115b9016e02d868f0e1e0c8c618405b95ba18ec3908b4702662b7c34189dd12022afc47f8a890af6255c54e8a7300b6074470d48ff848210e4381802f14e6179c09348f791ee2b322d7c8ff0b5d04ce66b86910f0204ca480cbbb22162b3475f8a7282672054099874c91ff0c8c94a446788ce0d1204cc099012a198a2d0c5a10cc90fe60c883f906d9214e3e18b9f198a214a47dc8eb12591b9e6138a6e89f7123c27d84ff0aba1b9c584445f90422e3422f855f0f6523be1208b5f256610144998066913f179c1c5889e906b20d428648e195d24dda46ec40900811cae3168f490fe2447a002c72b0009235e07f8f490fe2228a46ac0f90b95008e01180f8919b090438848c181321e3487e442380ee108a45fc69107a5228e1c39426913f03fc48693f901f1225e04c809529a122569a18b2c912712241a2439f8cc60e7c00b414181fe0e1c2f28053201a4e740a048698f96027a427c63b0c8237c457048359216106240cc0ff070e08a441a47bba0062fc44af85808aab155407c4139810e04e223fc47f1b6d1d1653b818315b91c4646b91be84ef1a3cac188210f0e09dc066855d0f75155612689848a2b485c3db447f84524b9c1c48ec70b7e20d21aac229258107f649486c48363019423f413f8bca1732026c6930d2a03c201ac025012a059c01a804d004207f409f833d04c606fc6928ee50c4a188cad880ff0a2904fe0268597027e189463e91a2827f07f40268021006a059c04a8597004a06c41aa81bf036606f413183290aaa04fc40c85c2827f) (ReplayFast.packedGroup 6 0x1ac28194e70af60d24034800d02d605d666b8781104200dc0fb84d882d73a544648f2502f61282077c821073e1cb426c856d02d501ae00d88210082168c035866b0e423502035c157003601044108cd70f0220540df84d919ae157c2b288210f0220542bd875120420b7c07240418082048c034801b004a016c03585030036009402d858719a20f840e682031342266c4d28e7d1c863324473883d039637ec2fc85fd1bf23ccc592854d039215e4a07891511020bba035caa1139a01aca738a9880d7273c005892c8083140c75f80690036009402d858714ee29ac1958041283229d2020c04114d60cac0348a770a06006c012805b0d461ca41018cd107c2129c74985d300d5010653589c500d229dc2d185030036009402d858714d2027453a80410d0629e418a80ee8083009402d858714ee27145358a69013a29d4120832b0512244c3e2888b111222eca95892d1276247c25384f3069a17e45a995fd062a14ac32f820b14f2218c15382a30081027619582890cf649dc10789130f8a2224a9584ad114224b44ad88c3123e11e41a68a0f2bfa134a034c71500d2090c2d1801b02ae00943c8869703e605d43764069813a090c03483070035090e03485030036009402d85870e3a090c351868f0a1e0e1466889a1134a0cac7218cc9107a07b44454243892e006a0f9c0250fd61bb41298cf7255901a6034824f003505d646d942480d3006c410801b2abe06fc00d8175084e005c23a856500d105d60df94a90cc501ae2c385a31342266c7218cc911ce310c2d485a7207e01ac2fc85fd016614ac225847d0d0605d432f88ed11162204197833914d6194c0a841eda38e310c7098df88393471c6218df9228e2c6c70941338e123a8a00dc5a3003604cca4b810f00ce282c2819090803707b44d9883d135e390c4d685870036169c3908067184a19042c388eb0bf214b43f782dd0bfa05dc351802d08d20c9c1218e8d0d7a220416a81f30d26222c057839b02a2072400542ef816605d40a8401b8036019c2d182ef071204cca4b896e871307b4177c9ad184a0e24177805a8713168c3f7810f292e282cab542ef8b46019c4d68c2502ae1cdc3f782dd11d626bc72185870c8217e42fe852d02ee0e245b083e11532282c177438993c21e92177c067135e390c5b089d50aa22b0a00dc01b00ce168c087805b0c8208c666789af135a26cc721883d175e02b633881d10015006e38d80670b46006c3478a0b0a0642442c280ad292e357c496805b10023e544bf401b8e36006c28180670fda168c505823121221614a4b805b05de25fc24e8f2302ad07b68df80668037168c0f6949700b6006c1ea806683db003400d806722ba26b4063c503199d006e2d18067247e006c0878a0b0219006e02d923f00ce006c320893f14d5006e033805b247e07b42d18a0b0712161c2d1801b237e26bc4d68cc9177a19ec06341ed80ce168caac8401091a07b402d448d821e027408641edaab219048df89ad1366309441e87ef1c2a0f24535838903d90f561ea8cd0880334dc033438594d602b44968e0a862b009424641cd89ca016a077c5ed0cd501a60b78068814306240eb4081804e01ee03d81cd28d501ee03d80a114fa17a40e68b0301de1cb456b8081199d02860e680ef062a282c5538ad70aee0284200893c862b03bc08781cd080201ec3968b03062a1e9c6454315936620f44d7807b01de2b5c04086710bd226a453e42ef925a33245f789af1bf616a423886ca810326bc04089b283d3058c1e0415988f237ea06cc9ad11d626bc72185a902ea17f203ec6570522106203dc0ef039a01ec0878a0b01de01eca4b800d00fa0734092407b839a51ac077956301b22bb4564807d15261c2456b807b1aba127457a8a0b0e2a2a9c8d38f230656056203ecac901de2b5c06c8aed039a51ac03e8d5d15e901f607780d915ae07a438e80ef2ac607345818a0b154e0cac1778f23093a01f2177c0ef15ae03644ba952a82b32bb457d897523ee0562077c0ef05dd0b6e2a983268243126484640ef845a0b6c07783150e5a048218aca9315ea09040e68b0301b22bb45538d530e5a226456442db8e2a03ba10cc32b043103be560838b154e0cac06c85e7039a1e9c5498aed16060b6c571859701de2bd410cc51116bd03be560838b039a2c0c06c812515722a4c3d38aa706560b6c571859728d613ac10c88fd01de042c1a280f309c10b6e46690630e222bd418a897481b307341af81cd0e4251ac58183851592104c16d8aa701b22a4c79a9563199e01f4666888d135e127457a867911923bd437842db839a0e145648b03113e558c04e8ccd15e9036612d8721070a036457a868f17b603bc11ec89705b50366553832b04b607345818413070a1b2411e80d90ed61a448768a2a8aef0734581857715ad0e161c2809d0b621a8c0e6946b154e0cac56b8b0313e20c3466945b193860e122bbd497264a00321c2caf5039a2c0c17785e9247e56045498aa704820cac3888ae3025e043a177c1cd06bd09c62918750839b07341388a7c839b539c0e641b5861206d2138c0250306016a0e6cac9004a016c2c6880b10420e1413881cd0af62bb41778af5296a547437d867b0fca24d476d838d119e1dac738957c85df09c42bd8aa7039a009402d858d104230c402f84050f460cac1774271870a)))) (q (q (ReplayFast.packedGroup 6 0x20a40ab40638d36018a046c6a303b6023422d4139827203e20edcae502f2508c54e417995ca076c557837f15c60cac23f82a302f219f456f44e58ff20f248b6447f88fe2b7456d8ae506fe2b8c147c68f1de60a3c094447f86fe2b8c572847f0d06076c557832b02f3016c57093bf02f112663fc849799560adc7a4447f95be0dfc57181db155e2b94151c781103e0a8c40a43d5866211421bfc05b1a962b821adc2370dee2cca180c3010dad0cfe34e874c8437028c3a6413980b62b8409c8ae30faa262c612808d0f8e055c3f78cd107922a74357822308fd04e602d8ae102722b940d4d1cd11a1037e317835a811b023434f802109fa125c557408d8352037c046821b1539023604694230351086e0ed821b155d023602d8ae10faa0234571421b857e22c4a64408d8352037c34f821b15b602341ea8aae811b2624597898b00b62b8406f8405011a2b748ae8333153a45fc1bf833f04462a2486b8fe884372624597898b00b62b8406f8405011a2b7433d8499155e457454e833f0666263c1bf8a891fd2086c86b44998352037c34f83d5857e53243cb874e8353126406f41a180b6313c57040df83423a9402d8ae101be2b6c0468add0df206a457187d313122f844c58c2513ba2b943b0865907aa2a7433291cd191646bc31a8aae87ab016c57086f90fa626245f0865913222dbc4c58c2513ba1d8c8ae8fbd155e1ccc32691ae835304e481a81a900b62b840468add01be372456d41a9835204e4572869f13122f847f5874e835304e40468add00b62b8406f8adb0df20a7c15f8aaf056a3d2457287f90792103402d8ae10fa6262c46993d48273207c33793dd0271037e0468add0d3e016c57080df155e076c54e87d51312301c597960d1511037e06f87812b4d037e34f802100b62b8406f8aaf057e3ddc4ff83c9030a123409580770922124c64b8f01153a080437b904a81bf2b940d48ae301be0b1411194770922425a0d4c08d15ba016c57081a913161f4c37b86ff09c906a602d8ae1011a2b7434f915d153a0f543e98989165e301c0d48a8887ab023456e805b15c21bdc23e86f912f62a241ea8ada89cb1aa455f44e3a2ba573226ccf7713fe06e40c2801c834306843c08660892f199406f41a18d3e405433095a7155e1a7c3a7833303de1d3489289db155e023456e869f00b62b8457187d51316457454e86650d8a160c8248ada811b125c046816f092e1e4434f80210ac64dac3a784b9224a14e40fa86ed0342138c2e6408d892e1e4434f808d206d1266202805b15c2313c572449795ca016c8938aaf210a2b820d0c1a1155e035c0ed8a9d01fe363453941a18f22569a0a9c1b90f6104a640f8c308223071c088812881bf076c54e4015880e0f2c195898b131231dc4698b2f21ea36e479d8353002a0e8c06f81a102a6244c442858908a1124e97c84910d8a088c1b488d48713012c076426b81f209ac1c4413982722a72246d1970acd07ae02d87d315c1028e15e82b70146005c289936903d511f602d8ae10e161c043838abf15ba270c56d44758ec20d2a0ffc67b12561cca0a0c5e503fe0502235c22904863102232c117097d0926208841883b70e5c09cc13902fd05e69d38acc82732abc4c5915d15c626544218989165e31dc1e5805b15c20cb40ed863b02f23bcc56e8407033a091c8bf86451f1204e421f4179955e0cb41e5898b18ee0d4c4ca884313122f844698ae51662196c21f84411b7a05e426a80b322dd076e557805b15c20f2c1a48407066627743ea9381131626244ca8c77165e33144218d6106a63cec7c4843f0402456411b81db04ba004c18b8a89063a092423588af0d921a3441c417f80b641ca003c58500b62b843ea8007131501a6034817f0d0911564d0899b11922f844028d44880318ec81a939f12a50f5634a86b4871303e42e185c7091603dc03c4061806a01841a28169078e49ec15e801685ab189416a83450cb90e16a11881f277a3bb218ac98b11d63ab40cd4311912624e2183c6970b5d0b7e02a87270bc613ea16ac62500c10a963df86790b9d04be2f2812e851f1c341914219a7ba0a9455b8f451e920b9c174821918622bcc2738af90d060a3a160c88f111623a422a91a911ba17e2153d02126ad0a3e9ee8c3115e62a94196802515c2276c3b582a7158e2fc437b828e854f48840128ae1154a2bac1538a9108d608dc2c68492854f307430b42199e920b8c17393dd054a3d141e48025295208643c088e10e9e11945ca421995f2101455b94a90432005c0df8ef3054e2bcc3418aa5156e0cb40128ae113da222c42d8454854f00942c68ae084331014552878f16a21ed42c087310e461c5c2788a9115d646cc57982190b065452152d3b91bad0a8e2148427002e1e345bd85650ea20eb43fa42578f0e1c343d942558fde3e6c16e85330f49091e123840f06f906764ca884313122cbc208819d0881093e380824111061f4a121c04d2855082e195898b18ee0d4c4ca884313122cbc7c48d6d1bb20d3c05891bc8407021c45b41f78b96035c2fd41f3809a1afa0e6c993107a26245f08a1683930afc7bb8fe110a905ee2ca82c082d74ffc15240ef81620dfa035c74f267e1ee2034c25504ae0c44ad340418a02294a00dc041003620842bd806b0e5a01a419e839f01de3f1497c83ed0afe400a034c0410036) (ReplayFast.packedGroup 6 0x3c5a072c74f007e01e4ad380f90f921a447e1863705a900fe07283b9077606dc7fb803f01f205a406289e91972094416a81af0f3218b4a348270835f03941dd803f01f20ee47fb80c513d232e40db825105aa05740b482d3035e18da16ac2af0b96178c78b42d381ca0eec1dc8ff7007e03e40b480c5036e09443a881fb8a46449429c85ca807f03941dc8ff707763dbc34f8597007e2942072c1fb05aa039415f86d110aa009c7f0412b857e04aa072c02701ca3fdc1db869d0ea601ec0728ff7076e1a7407c82d503f6001c20284590a3a210403382d30b92035c28080072a6e20cc3288b0718310b4e033807b072e179c28184550e9e04343b583e70711039607c82d503f60d1427e80e50e960f1401384031fc2148c2b28cd681cb11fc41080e481ef388453540e588fe10a4213801708fa03e41a282d51026157c16983c5056e03dc2678b2d023e179c94680e4899f03cc2de8e1e81ef03e421d811f165a03dc03c85410b7e387a169c47d05a511fe23e84032c5e3d2416987f888070b540fd840500f6100c033850308aa33440864403868a03e4079843b165a108c0dd8403116911f607c84fd068a10143b5874704a20f1421483c900ce009c987807a88ef03e408f85e70f5a10ea16ac1fb000e101416a87c70b0603e4506876b04a210a40338803135a23ac52985010a0617e216ac33d1fee3dbc7688edf0c3a2cb40dd82d504a21d4415b83ad1ff5094612892fa85ab1d2c4a392f90a7214dc2e541fb806a0094202843125f6009403385971ede0b5403d959f03f60f243f7899b17c2140c402445b804e055c03d44038326100a21dc0f90bce2c8a1c4c6410b1a47ec4d988e90bf217f441e89af10f2097c94986710cda05cc82a852911020c9a14dc56f002d09ae4d78cc900e106864d08cc905e105fe2e185ab0b9503ae0068ab68183019c580407d8a121414411402b8faa26544218993107a26245f0898b11a600ac1088209041e232c03e880d18322aec02383cb1b7a2bf4781814f2196030414d856880fb26245f0807d111219ec57b95eb183101f64ca884313122f844c58c770b0e13d42c98595116611b4243887100fa2aec1e58d9706a607440e780ea80fb190460c88012bd61ddc03e41799e9209aa077d5a70e9e124c3a680a318ad02c61a58d38811b36641a740898d221d3c767874d268e50d202dc5330c71013e05a80ee800f001c20981a0800f013c044808d15c6001c56d8179153a016c57095bb14e62064544847d1db9013e0bc8a9d011204e4557804f1da10226027808d15c6016c5708179153a001c56d89dd159a1f544c5898917de30945978cc51f3630ec3f78aaf07920f8c19e808901ae0db41b88229072a048c74b85a70a660c9c1a7886f01d202d40588f5b099d022602d8ae11d2e3842027c08d15c6016c570800715b605e454e89dd0cf21f2434786910d2a1a4c56e8adf015e05fc4c5899113122fbc6128c3716de2cbc0448acd1f3630ec3f78aaf0792107c42f884b10de013c06b804d020a3c4c7088c57094a1014a59404f80b62b8454e836d06e208041148a89072a1c0412081230db209bc074877b009d02263478add02fe262c61287c90f8e016c11f80890fde0f247504273847e1ae4638408980b62b844ee8819151211f40448abf0bca472a046c179153a016c57089dd011a2abc13983c92462149c1c441f18f8e15cc24881f087131f540f5c333080e262c4c4899511a62cbc421883b07420e8c220843f059a02e442b408d95ca05e47408a9c800f10ec0468acd00b62b840f58a730faa26544218993107a262c6128bef18e607440bc8a9d15ca27745718f9b05ae0e24032891d020e001c23b8705222d10ee02d8ae103d629cc3ea8995108607440bc8a9d04e60f241f88441080e2aba0f5c08d159a016c57081eb0d56300a0f5c05b15c2023456687d1131607ac3df87c125610e26293876115c648c46ea41eb811a049c046805b15c22b343e889951086264c41e898b03d605e454e8ae513ba244c19989d3066a2abc1c4840f08760dfc0e790c31d8619dc238846d09a110ee3b18e8115c50e2622082d9039e0dfe3538ec283d702340bc81eb15c60f24139cdd515c907ae091805b15c22b344ee87d507c60f944c58bef0ec20d3c43781eb0b4e455c2d641eb8246016c57087d513160f8c4ee83e50ec20d3c437832717de11c40f5800901d237720f5c761094a4ac43508e1083b74464083804f087609ca046c05b15c21a8c0bc8a9d0272076c571808d03d62a2443e898b18e60e2407f845b07920f44557833d06fe0dc456e8201045e45c42118dae88b7016c57081db15c607ac544870718550e2602d8ae103b62b8c0f58a890e0e29cc61581db15c6016c57081eb151205e42d189dd07ca21f44ca884303a20b5c4c9883d18de40449a78677069e01942a4886f123a0e242bc41eb83b62b8c2d1805b15c205e454e89dd08b62b7437c867b03d6262c4c88993184a2dbc637883d08fe2abc19e87570fde1d8c3b083c907ca0d3c193806510de20ac48e84e714e6074472380ed0cee041c2a484c90daa1df464944e781fe543223fd13503d5116e0ed8ae300b62b840bc845b10da262c612837f18762aba1bfc13903b62b8c0bc8a9d0d460dfa22dc139153a016c57086a3157e050453987d5132a210c3568aaf06ff)) (q (ReplayFast.packedGroup 6 0x4ae09589a0826303fc1ae859b11ae03e4803411f806a0034033802700f6140c8c340fd80f6006c01a800d080e1ba2022c027008903de01a8b38818f0094003858d006a0034013807b0a0645746f7409f80c2055a04bc035001a0ccc938903d2119018601a817480bf07bc0d14035806a1a8c07e403f813e04c201ac03f004e01ec0ab802700f61f3c01a80c10a0601849ef8025000e017c33585e700ae1634279892d184a025c6db8cd101ed025e33585e710421c843f28fd3073e4f7c01f845f071e15b4408833d012e054c7e28df30d2a088c1f78c9680c3017c3e78035018201840128127000e00fc013882100f6140c00d8acf294619ac0c18a7112ae17a45438cff157a1c0c017406180c22b4201ac081018e26bc4d688c9199238bc612811f006a334401f81570826017c550810d1ade04bc540900f16bd00d606389af1192332408f803f02ae017c44f803520d20b7a01ac03f02ae031c4d788c91992047c44f833d012e0a1c01a80c7135e017c4648cc9023e00fc0ab889f000e1d14095ccc9139d047e01f81570036104c3fe805f292e2b44093896d0d9e2a6caec803f00be47e4a4b9581125d00d62cb80350f9a40c408f869309c1025e080823f0501017e04b80fd00be1c3c4e190e709121a3c11e40fd807e116a072c0591e5502ce1d78320814b0cac33a4045808a01ea04bc02700f600fc0ab805f0e3a270c2aa871d0a9e017e02f80618036020202fc08100be1c543c38821063e1eca02fd497000e019c8df89ad184a282c6688a9a807f009c03d801b007e2764a4b8007072e049c281805f15360cac66883e12a6e26844cd8e931192222c47392ef03c217f42fc80b308a60bba02fc03f004e01ec00d9497024e140c7108a7100c2001c19e85a1071602941e487ef1342266c66488e70bf2140404b80f101ca280c91f805f2bb103964d5816f2bb1029601f802700f6006ca4b81270a063884538838b0b420cf41b680f1012f1a747688463014a0186013807b003600fc4ec9497000e1cdc1cb806712da333c4d789ad1992309447587ef19a20f241f183e515360cf409385a10bfa17e435d81470a5a29c41e0901f064e0e2c218888112120db40cb80f102a2111c08b850d0a9a1782020c44b0a56077a01fc03f01ca1dac03085830b2e04e407c89ff028e025c3cc8067239a010204bc03f00c203e42cb81c90a0601842cb8139007e03e44ff814709b2160c072876b012e205c0338041900226b447580410c05025e01f806101f23ddc1f685030b2e04e44ff8185003a025c0a3812b0b321f2c2c187c714a6124c28086031276332407e85e30bce16cc3ef87db0972166c1b783610de213ca07ec03f00c203e44ff859714a63ddc0c2801d012e449409580e50b9a0d9412f406181ca3dbc03080fd02c61e0a07ec061007e3fdc34e83bd0ea6116407e9219233d03f60308ff7077a1a743a984590a2e14047b78189067a051c0bf800701ca1dac31b879900ce40d42ff92cd1001018601f80e5037a3fdc7b78061027606842e485cb01fa179c0c840fd81fa19ba0d0c485034201e20c8c5e30312140c34e87851fee03943b5803f0b7618dc28b84670ad612f43c88067038609aa0bbc5c70b92121431b413b9ede00fc07281bd0312001c0308ff7067a0ca434e84472622179c09d850303220adc3a480790a4e12142338b4d0f0212743b580670b1a01ec3e78801135e26b464d8cc9111623ac16e94e90bc217f43408c53022e05dc41141918d3a0f0c3a98b9908b2170a0c4c1af167904ee337879f01fb1fc47bd8f4880c300fc07281bd0d3a3dbc09d819101fa0624030878504e104ee01f80e5037a04ec22c87492432172a09dc0e50f0200fc07281bd0d3a09442f387851ede1d4c0d78ff70762573c3b580670cc240d409d81950387070c643413b8b76063423381c10ad604ea128cf6f007e03940de869d0ea606bc2e3818d04a209c63c0826b8cc207043c14251800e039408587810ed6094212fc7a10fd1094612f8066837b0d1472984fc83431f241a284592b0d05763a68b170a2e3f9c03c40e581ca05741de83450f9200fcad381af057a0adc07c874d162e145c28e807902763f9c2f3878504a219840e0818d0312172a0aec027007e569c7fb815d01f206841578b2c8343140c01f95a701ca06bc0038ff7034210ec085811f037a206c033826b199d068601f815d07820f24ad380f91fee03940d78007056e3d2403d827105a62cb408587951036019c0d087ee85a7039401f95a7056e3d240ae80f91fee0aba138c03f2b4e039415b8f4902ba0f040c9807901f23fdc04b8271055f1874482427181f211dc596415d81ca00fcad389e90d2e1d2c07c8ff7035e0af415b815d018a058c03c8017055e14fc29e85c90bc609c2157c03f2b4e27a434b80f91fee031407282b702ba01e415e8163002e1d2c0d782af0b96178c29d8271897615bc3308251904220520d7c2bd056e00d49ed939f002e159493d887f077a396a072c03f2b4e03940d787c923de0d120d7cff702d20f1a072c03f2b4e03940d78ff7018a0f1a0d7c1af01ca00fcad380f90f920cf41a2875508b2170c2f3931123421f9a0d7c0e5007e06dcad38cab0e9e4be49e387c90d3a031448240e5835e03940dbc5390ea1039601f81af243203920d7d5a701f2171c2e585e3161e) (q (ReplayFast.packedGroup 6 0x202c53e8e011b9101860bb880b00c1060626486d482ef18f471389c514ea19ec09340d1801a257457f80d1030629ea068c00d0282139c56383c9108a273a063c00d004a001c0b785a3018e2bfc575885b152200342c6867b13da05dc05781752b4e24b40688ab682ef16343b0876302fe0c9c44081770956272c4968cc9184a23ac4a28c3b0bfa2e940a84177869e23c437e858d041a114411d897108f605dc8b893290c9d05fe1f281cf1cf905de106834f016223c4336847b042e25120bad0390b1a02ec8a3888f11d217f2063d3a90fa2262c6398bd3132620f44c48cc513222dbc61b88eb004a001c0b780c715da202c54986710cf616344e58bb900e22e9433681cf0bf217f425580b90a52134a063c00d27522574012800718560f240ba80c72b4e023cae840c78c7a031a0bac95d01fe2c346b4874f0ea21f1c34f81fb045e144c21185cb201a12520b7c00d15e6279457a8ae70b1a18f46a58e27154229dc4ae816f151a4ea443e8c2b131626243b1876107ca23ac6628327033617f48a3856082df0034579814109ce2b0c1e481e5185505ae764893a82c716542c3832b2096082427a88b31b2e073c0e8867482730b6418240a79a52308c46f800d1a521fbc4d088bd154a2bcc33d89ed065639cc44582090422029c27a81cf09b9031e9d480c681031e0409c95a70d2e278c0b7808102ba47f438c8253206d0206006813913c61e04ad3816f0d2e04ac01284c719b61c5c80982930966209c892936b068a020440d85c51fc214d40cc8987036609f413d868504fe17bc0788f9e82bb05ac375413982de1e0434b874f004a04e4523830903ea01dc9b5846f1e45054e63b95570dc505160068aff156e02cc1758c3a827305bc34b8cdb23fa40da098cac9139622444c9886d15d9029e00685930b2a161c3e189ed1a522a9420d80a70cea082410881d109ea1372095cdd5103e1fcc09582a30f0200940c983fb05ce0b8c153874f0d3a2e543a8412b903e0a8c3c08cbf0fea1fcc91888150a724dda093c10d1b91047e28085fe821f02c4336410d8ec2066a07ec32b163103be57a82c915d9034647585fd184a0a943f7839b1225032633f8681030102ae31d8812814700345638aa504f22baa02cc0d10192048c15183db057a1e04ad380ab0d221d342808025000e016421480170a3a13f42c180f90faa262c5f788eb0bf2202c8238baf0015016600680d101920f6c3c095a70d221d3405180fd1e021b14391872500b2085462b836325f20fbc1b485391e5603bc2f540fd8f021a443a68025224a1594a0140c9801a1e0406895a70d224d6c0648ecf01f217c40ae87aa81931e04348874d01a20a8c1ed95a701460af4012863101fa206c21483ad076e005c0ea8cb90a3a144c0648195091903f601287fd12f202ac34887810e9a1404003863b0aca17e4892893b29723c02068c6910f021d341ed802501a21c8c35f86151e01034634887810e9a0f6c9a3851b0dee1e04348874d015614040688025000e1f444c580f791d616342fc40d1804a18f400340c78fa2262c6128e4701a102ae34887810e9a009405585350ab64d1c29187230f5d02ae00689ed0d221e043a685010d461cdc0638aff016602ac49d88e91d9e390c4d28ad501c709546fd40ab801a2b1c2808025000e216c2c680ab15e634cc47d80b2818f0f6c3c0881f286902ce0068025000e163442d85f881570334386816a813f0034a4a4097804a001c9088ad681030d140f4407b84361d3a033c77d073a25da030ce2714f9015e0068aff28d6175c7078dc8808b169c2d480e30d4d00fe00689ed156e2be40a7814b00f900d63ea80c0804f0fc43b4401b8ad217fa006c045023e560c013807b003600fc01a800d00ae2a6c8ae89e7118e237c07e8f3b205a0e3412e8a8680af009c03d80450e2a047c41083af27be0c1c01f8035001a02cc373827704410116013807b008a015c0338061045a00fc01a800d0a06138c086406180ae00fc07b4057808a009c03d803f006a0034012800727be015c2f386e70272163425380c7085d015e013807b0cd6027a022c02700f6006c01f8035001a1f3c54d810f1876001c4d088bd0d6e030407e8035001a009c03d915d125a043c00d80450bd2049c82395d8808b2084013807b003600d4006866b251a3e8c567403f806a003402280570716009c6bf807b007e006c0878ad1157a30ec0958006807f015c1c581451582179c07f919900b20a342cd8131007e0dcc07c895d0d4a05da02bc081008a025c05580571b6e01840ab413b804a001a09ccc2714ed025e02280ab004e01ec01a800d012e009428189371bce13ca04bc045012d02ae09d80ab027104ee09c8045004e0b7c07e413988b6018609c8061004e03f2030c04500c204e483493df012f140c04b4061804e01840a98f370275054e01a800d00f6208403380450a0604e402b813b1b6e333c4d9883d135a234c61289af11921034373833317ae42ec8a583d9138a0d2c2508cc9094e0a0c2ef87770ef2046420c413b8a06011409c809780ce00d44068f8d012d04e601a838b023e04e40a28ac10bce03fc44f845d103a04ec02c828d0b360dcc07c948f046904ee07f85e707162b040a28035007613bc932836f2722173209cc38b1afe047c0138035001a0094003804500f6006c5688abd1876) (ReplayFast.packedGroup 6 0x27344c58989165e3bb479d897d0d8205ea0cfc0a7153e067c1498aa6833f026c3fe93bf153625e47624193814e2a7c54b840b02760534551809b15421be44e687d31316265446988eb1086064c1e683cf033e1f0c2ca83a9055601f432185fe833f2a8c5508eed12f9064e205814d074a0e8c21f8441059a0aac3e1833b038a067c03e8602814f2a84053819285a71a0c009943a84971a0c3b78bd48443089c125419381360094551868302760b4c40f8dd51bae3d140c987d500f20a046c8899105d208845b7922115321cac2c086ff0e4a1ee43b5962885a7578c04d40a795420094551809b139a04ec1cb82d3154e1d743af87d5131626244c98c25165e20f43f783e510be107c1a58881014e1f0c27a8247048a0df42088437083218fc33840a791d61a2c4be833700fa029a116c58701364f943ea898b17de309447589d30d16169c7cd822c85a71a8c04d93bf15362c7c3ea8113095a129c6018993095620f410a866c8593273458f82a4855f4d0c00b42a78faa026a152c58d0eba0c52151c58725021fba149c02502ad03263df80c883db18f40f6428d86560c2a000c32f0001029e3e180a6850f1f044294283894e167a10bca59042d0a062f98632803f17cc00f401d8be600720b6c5f302d909fe2f9852284fb17cc33040078c3e001a13dc619000d09e630d800682d305a4003415f82be001a13bc607000d09c6311800684d7189c003425f8c56001a12ec60f000d05860b0800682cf059c00342578c1a001a12ac625000d09463148006847b147c003423b8a42001a11ac519000d024e04980068463165c00340c98f820322116c0290f39037619680dc800300041cc41d383a648da098c13101c503be07780e281b3161c06c4221903e0a9a08cc11908c9086e3ea806084331c9418742178ae6240a10ac52f11e5084629e8a56841b00b435341fb80ee56c20fac02d0cbd07bea5e80c083d3207c12b40cb8d22032a0f2c789138d07861c3846a817b1e1c05e40df8686037a0efc96b0181011e012804683ab408c06041c98c42001a0e1c10d0f6500ae1e5914e801b003401541bd801a45520d9c00d0431050e0068142835f003442d41a5801a213a0d1c00d2ba101d60068074834300348d9419b801a1672023c00d008d06660068616832b0034a3a4191801a3e2a0c6c00d1a510626006885082ef0034a94416f801a565a0b5c00d0ccd05660068d2282a700341ca4145801a2a4209ec00d13d904ae00685ee824f003457c410f801a0e42086c00d1049038e0068afe81a3003456340c7801a17c205fc00d15a9026e0068aa48103003453d407b801a2bca030c00d15d5014e00687348083003457f8ad5004a03044f6873710b616140bf918701d6010400387dd07c6014c2938519064e443c5798da500b226bc4d685511c86309407140599ea20a441eb4053801a27b469483e327c21014402899d135e26cc721883d1bf62c9433684c30a8e02c2020c02504620302012c00d0e6e0094003878100b204ac040804100c2014c4f68aff15d62bcc42d8ad5013635740bf876108d201ec6fd4053804a001c06380bf15da2bd456b813102ee372439880530945031e01689e113ca276437c9000817f02fc568882f024e2b3a05fc63d1c4e02b60058bfa81370034012800713da2bfc5758af310b62b543b0817f1aba2b1c398807b1bf611c4056894512863324475864f0ec6026c05940ad801a27b43368e150ae229ec0058053125a152c27c407b923e2fbc66289430c9e19b43b180b080c300343fe8979004a001c39b806113da2bfc5758af310b601ec56a8a910ec219ec0bf8d5d0dfa0d643b18327069e13dc440890910de03acad380af015a247c5f78b9f198a250c5dc810e815b003456a885b0cd237ec07484711c2a47040414061804a001c3fe93a90fa2262c4c88989132631cc5f788eb186e2dbc662883d17a60184576880b15ea2b5c04b8a9310ce272c32781592186451c25584d280c34ea43e8898b18e62f4c4c9883d184a2fbc39b80bf00c22b4431e80ac817f038c5674061a75230ac1f183e507921f444c58c7317a603446128c3b11d625e43b0867b064e2c644408329014e14043a687510d3e1a746b4837101e20182053c5f90c02069405f4041810204ac02c878100821a743a6850100f60094003863d0b1a05ac2fc407b801a1a743a6851d0a020084012800715fe2bac57980b3028a19ec2c6893b11d201ec413888b134a0ca495a4041801a020409580590f020094003816f018e029caca8025000e1cdc9d487d51316264c63988eb02a620f45e983972b4e02bc0688aed1016469c338867b0b1a17e42fe86b3039e0102068c98b184a1fbc66894e91bee0432053c0c7004a001c02c812b010205bc0538061001a2bfc42d8d29120229ea053c00d04b6031c012800700b204ac04080d115fe029c57540d18faa262466280c7004a001c02c812b010205bc3c080d10e62014c2f2818d03121d3434f80f30279062639881890a6e09fa0c6c7c724ba1d3424581898a46156c305413d8bca014c01280070b8e17242458637031a04f4085807081a304c46a589cf1531031e012800700b204ac040816f0f02257406380d1031205042739375079230ac098d51d0261062601280070f0204ac02c808102de031c03080d082ef0094003858d15da))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc36340b38012018407180b3013e02fc00480e303061f0c03081270a1e08a403d80750182275c06b81910b522d3c4dd41e586da0dac082805e830704ec04e8183010102ce03a8027013d02760f280bf00120184093807506560cd419b809b004e038c3af875d025e034404e80b3018107a611587ba816704f40d78cd302fe26bc1a78cc923ba114204ec0d101c604f409d81af02fe0d3c03e8451013a02ca0f2c1e501c60cac04d81e901823a0403a41e9801209840d787c30ba233242eb85471c86169c4fb8b9d042901665f08c4b00b107960d78127027a1d7c3ae817f00ca0e041a7891d10e20cac0bf8123027a0cdc00180e91bba331c5f7849f0952250cac5409f8656026a04ec8fb23b90076223842a803705a412b86930f9900260f2832b024e1d643ad86a3013e027400d800903ca064407580c10136328411c801d13ae035c3e183ff0ff50076075809b07e20ca4093867d06ce07a402f801d030e051c060822d00f2094432092d3237d08b60608df3044a10c4176822c803b061c00e821f04a201e2116c337066a05140c382010d46168c09e822f00ee0a040b48447000611b448c834f045a073c4d789b312a220f486e81068473002407586a3013e32841f8809d003607940c885a306520dac1b683f903d2017c082823900f209440b6801d01e1017e4a3901f00bd08e619b833506520db41b580c1027a0b8410f826701e20bb4223846d0fc208b67a88c59083107a604a805f096d079600d8127013a03043ad87590cfa04f40d78585111625144d78f5121860b6c40041499ea2154c4014009835e049c04e801b007e0024060402b883a00ac66740098eb61d6433e814905563de4004841d027a161c66789ad1366234c41e83a910ae19c20a4c41d03ca1dcc3ba873d1ef204f42c58589094a11441938149079e52920f2c13d256e202425289b3064e20f4861403f872e01d200dc6a3013e02fc04e801b007e065612a87f90d46065406b80c101d610341e48c8b135e26d445e884303ca03fc0df41e58792376c04041cb84f656e400341c5a1d22484b118278832b030412a87f9079208c42e585c7034a03ac2068194834b43a429b8d75290209e4a3b9029030a36420cac2550462001c0d28147276e201201fc2550ff20f2411880c10d4632849e383f5007e02040d7819f01a206cc0e285cb1aea121413d800724d253740b38169287e065438c824d058d071606080d7032231440dfce09013506ce093807b037a0ae46bc419f8bca31a201fc191007d05d613180f7813209e201fd0a90181006e351809f024e0274060875b0eb2190400d803f01ee105440389b3107a067c70a82ed002e03043208415100e02fc4da8843135e22f407581270cfa02040ba8ca107e20cf45868f4905c212da0cfc0c10c82105440389b5108626cc41e89af117a03ac33e8e15010202fc060946902ea32841f8833d161a13b47ba41758c8204f404d888d000220dc27a834e81ef00fc04e80c102ea049c2838641100203dc4d64175807e05d20c9c1cf0396203a0bac09d01821904093875b027a32143c5403f824e027406087750ee61d6c0c880c10c8204f440289b3107a1e2a00dc09d01820a6404e80c1081a0e5c32081270eb61d6433e813d11a623ac0ba801b0e82064c01f401b813a0304320813d024e1d643ad817510ba23ac33e801a82eb23ac3208174807f17f401f92b683271f0c2fb83a880371d0c2fc82ab0b26006a0bac7730eea1cec2ff814d0296203a099c8eb11a646a40a58238813b1a8c04f881f013a02fc055c7f50366375a04ec6a3024e027c0ba881f015604ec2c3881f0cfa204c26f8099002e157c3d9819f013604cc03d8d5d01a21cc404e814482eb049c3ad87590cfa06bc3c7878d002e05d409d858d024e04f45f788eb1226064c6ee85a724220ca407580b5096a051c0ec87b082eb1e3c3c6801702761634093875b0cfa06bc09e892d128605d40df86ab1bf654ac48f832911ce17e49088147007e1ec40ec90c300f900fe0758339007d06fe3c3807b027606bc4968fb5095616342ed864f12b61dac33e813d0601027609d81af0b1a04f404e4133903e3bcc0948787013206fc00b81e50abe03443d981330e3205120cfc13b0b1a207c3ad87590cfa06bc09e94230fea02fc1e483f101d6064c4a1886700ea0b020c9c8eb032614242fc419391d6244c90883390ad105ee3f88b6c82a31e6c066855d0a1e1c3472088c0814f2c7c04d8c7f02760094551809b0cda15c40538aa705921f52053c0a70f0e04ec01281510136207c0f487b30c261bdc06741518f86026c05389cd0276009455182a7131626244c988eb107a05ec54d93e5016a219c0c98ef30c76389c2fc85fd218619b407485090ae221ac0f4888108562a7c4dc8150832704ec0bd8a9b054e262c612802515461f045538c3b0eba1d7c116417b854e0094551813b070a0b2455340a7804a064c04d8aa1014e2a7c37c87d3132620f40bd8aa3033e1dbc3b8841907ae24543ac875b139a0d2c0e78106833f026c55080a7153e1be43e98aa30276264c41e899116de05ec4e68c930eb21d6c58f90c31bf212b4058419381362a840538a9f0df21f4c4c9883d10ce04ea0bdc17b16de264404d8aa1014e372454f417b814e2a7c0cf819301362a8455186f904961f4c54b813b1542) (ReplayFast.packedGroup 6 0x47660c85a4803f095413e8f490c5e0a140eb857305320474216801f03810a1634e87830e9a1d3c28e82b1002d07f6a1181fc844b10a40b641fd8ff215cc7a482550166003c07f827503561f644c5898911d62f840fe880d18322bf45778abb152a16342db41fd83f607c60a38cac83470dc410f81a2804315cc3168f4901be07f2007c7f90c5e075c2b9862d1e920954059827d050a07c42e084950042047422b81fd101a10b400f81c1099a18f47f886f71c8e003a0d1c1a306e107f619e8a67034708940d141f181661fe412a8573050a031c01185c901ae07c40fe42858faa2624662863d0b1a13ca0fec80d2a9a1f544c48be1198a30640fe8705159507c619e81f083fb2034758800e83e30a1401187cc83c72034884413f81fe04fa090d23107e2296424881f103fa172a08fc235039502ce00493dd0e6e508c0608191054e03fc09082551e921fc446b91bf0c820b2c0a289af135a26cc4648cc911a623ac41e931b023e01d407581990d2e1dfc3a7829f05c20ea40b580b30e2e0aea08fc33d056e07ec4b48147023e1d42090c0ff194251dc3fc807501d604fc1e481af19e204844d789ad136626d408b88c91992234c41e884306fa3d641d08441087e078c0e782cd016622b2153d42301820a86774808085330b149ee87f11e920cf4a2c816b0032068a007c00f14fd0a263c18750827f122c09f427587ee228a07ecaef0cfa03042c180fc8087010c060426f8c861062124c40f0491064e120870326da50f4137826d09920c6c0c9867684e719e40ac874e84c31f2434f869d1391095e11a875284a708e4ad38168849b0094004423984760cfa117c7c90d3a05a41e241b18d2e1e4c0d8422184421d32116c74d26b6088611a8078843b09543fc41e99a1e024a0d8c23d0e9905760ae874c833708d413d409d82d209e201fc7f9004f24a42e54009824e027403d8683004e030409d803f001201840c180ab01c606bc2c68889111e266c44888e919a230ec3f789cf0bfa026c07583c901a2051c19e805f244106361b683710452054a055c81f0155060e093809d00f61a0c01380c1027600fc0048151817e161c03d81af21f254ac1448945117637e425384ad0429027600480610d1e009c06081510e1a425405e87870d7a03340c1855d0139060e28a87b704ea0a820a8c00900c2009c06080e18a1e1a3c3869095017a1e1c35e822304a603340a88eeb0f6e027626b9052804f002401f8127004e02fc04e80610d1e1c3435e8469035e16146fd891f17c2222439c8800813b009c05f803f024e027403d40b98e4a343c05c816102d21a4c3d786bd043214fc13d40b98e4a09e40e4825f04a21ebc2928fb10b7201e204fc7f30fea09449e3409d835e541a025c2411ae500ce347871312c9009e0048127007e012c04e803300f606f46bc89b5108626cc4d6885d11a626bc464808100c21ff409e8191004e03acb0681451032026c87292751ada20dc1e5824705b23c0c05c8245087e0e843a0812f03620c740688531115e1b741eb864b0ab1009e3fe81910d06038c030813d004e026c41b82d916be06c40a2852721de4f1c14f87f904423d22019c09d0102012c071800900c21a3c01989590e1a4f1c35e87f90b6a2e12019c0eb013e026c1e5840d212a08040198c8a8167034409e91dd217615a204fc0ff042d027602580e30012018401f81270246027c04d802701d6027403d868f0a1e256438692310d7a0f4c24481530071027620681d111ca26ec1e789b3013a20f4778409f8ffa027c05981911bb102ce02580e3214603ac093800900c2074409e824d04ae14c411c82550b0619049f881bd0d1e1c344b1409f8012012c0e8813d11c620f420990a91de2093204ec13d013a0b740d8409d881a04f40d88ddb05a2466a025c1270eba1d7c00480610b4600fc09e804b0102027404d818d19a226844cd88bd17c236fc0a287251af201ec3478959212a086435e8201043a05c42448357015e46f41a7409d825e03443fe87ed021a049c40c809f028a01ec0de870303222dca025c7fd0fda0434093875d0ebe002403085a3007e04f40e8809d0692027c03d81bd01660f241f2819b00ca2474070804b028a0526392822c81c30cf409380d1020e123c767922112824b0c349805f17c204240b4404b8ebe1d741a7886f00961c0c076887b10ea2dbc5f082ce81671ff43f6810d013e344c03d409f9386143c0f4409d83a204f404d818d1cfa1fdc96b864d0c961054070880e807f0024093809d0102060c06080b3028a08bc04f84130692168c0e887c300c204f401f80eb004e08e4071875f0fee0f941a7832700ca21bc0a4891d135e26cc43c883d01da012c08341e9a12a256438681e884af0f241f087f901c509361ee83df036108e629385310a5a1d7407193c70ff209543208673238217e2117c00900c2027405f8081045e1a3c38686bd08d21f0c0d783130b4d08be04e80bf010202cc0a28183018207443e18009024e04f403d822f11ca26ec16e89af135a26cc4da8e43184a20f44218ef108860c6411c8981036108e62ba8e14845f060c0c840b38306030404e80810f8600240308127027a02cc3af875d0e4a08bc05f92db0136143c114807b0d8e11a42d3891f17de390c5f08943134231e42ec89ba845f0024030872500ea027c116c229180e)) (q (ReplayFast.packedGroup 6 0x26c03080eb199e10341e5832d0d3226bc4d69063117a234c099867f1b7a053c052403b801e099404d801301d60f2c206832d00c204f400085a3035e333c85489af135a020445e88d302ee00ec8318133029e19fc052403b8bca003c04d80eb079609542e380d7037d004e00084c1001e00ec11880f9239a076406f80a9155203044fa8aef0faa262c4c48993132a331441e88431396024457e81df0ff2569c1e4876b0efe1e0c021814315ee065c8ac8013097d02a601d91cd0b060004260800f0152026c03080dd019d02a611880f903b2160c3ea898b131223ac5f08cc518960a444008a5b1f6e40e420c83fd018e219423688f9017612bc36689128077003c0548aef006a264c41e8989198a262c63b8aa9000200ec4e589f509820cac17c8cf91bf2073c2a38531016102464e5858d11d62bbc4fa867d247a244c198809115ee193c255846d122e19b43ac8578812327d43648b970bf100ee12a809100761692079c805100210143b58498815302a4030800f013600040d780cf0146163406ecee9111a020433c81590bca4d6cad38178819f0024054cbcd237e02a2063c44f0bf102a600087d513122f8405440b381460954007821d278e0fd4245819f0b96468498e81748153024466740a384aa1fe40c793c68123095400787f907e64f1c24584008003003c0008231012202a42c180a301a203ac2068125199a01ec38c8554814726f411840918002473407c85830f8e003c0488aa901822bbc56587d50e0a26240598cc5057e34cc5a5409181460004007809b01a203e40ec91cd046204f40c88c8b07d602441958117135e26cc4da849f117a20f442184511f1242ec41b834e814706a4000401f86561392000c00f0002007c05180a9955203041a38abb15de1f541e5898b001a26fa051c01f0002003c05180a90136018407581af065a0f2c2068ccf20c626b476082728153007c00081e281470004007801f137a047a00fc001001e095400f80a3155203044fa834715762bf45778acb0faa0f2c33e87052702262c4c9916d163231dc4698689107a35d42c88d6104f608243ac863b2186037200fc2550002003c3f987f907923d1407e83fb1b220b8c174801f0b96170c06b81cb018e08ec09a813701e61a7c3a787a1053a049486a80eb1ba62a5a051c00104ca06540304001800209547a480a30152030456587d5131233144e7899715ed02a67a482b704aa003c067809b00c206bc13980a8819f09547a483f3179a47ec60c876b080a125a051c0011e920b2c12a800f01462aa406089f515fa2bbc56587d50cfa18f4382858d019e262c4c9832f066223ac41e8cad0bf219c40b9807c8147000412a800f0146026c0d081af0151028e00089bd04a9000600780010ff20f249e383f5031e067406081af0346035c2e58d75221e028c03d41a3801e06fc41688b8833b063c13e87d5131233140ce8acb0c7a273c2c68af70efe443cad381a3205e35d407985ca833b1f544c48be1031e30648fd84050ed6569c0d18345033a171c2e580c71aea14ec78b910f057a0ed425d8b2d0ade0aba0ced5a701e606720d1c69d107d067606380a123424c4490785c3038235d429d8f17221e0af425d829a831f08d4003816784a6059c3c140018012003c3ea898b1312264c662883d04ca2aa44fa8afd15de2b2c33e87050eb6000431e90bb00e2163406791dd017648f422890c3069d00061328afd001e2aa43ea898b15de2b2c3ad89f5132620f44c48cc518ee168c3fc83c9278e149c70480d70b8e172c0638d75024609ec000863b23ba430c8ac8822827f20b44c44121a3f61ffc667411f8182026c07581a1065a09a207ec18f030a03262e58d75000d02ce07e8afc8077067c9e4401f9aea4cac3a940198462063c0c2808f0b95003ea11800f246218b405981210a4e0fdc1f883c9101a006400f87d50043262c4c4899511a62f845978cc51086306421f89f515de2aec0ef8333033a0e842c6863d02662c6416680c8803f18b4118823504f6001c04c81b90f064fa200cc00f07e22034918862d003e04fc0598121003244245778abb15962bf419987050b1a4d4a00cc00f246218b400f80b301fe048429383f1079208c400c85cb034a09ec31d87d513122f8466789f503d62aea00cc62d0462006408f85c6803f508c00783f1101a0f2405987d513122f8464592a514fd006611881c50b8d003ea118019001e00ec273802101fe085c1b88d69016601bc3fc82551e9218bc31681d7052e4ea43ec898917c22cbc60c86ee803300843fc85731e9200640d1895d2846007a011ceb114d90066a1180188043508c00780b3004203fc2f2803b09ce2c3447a8d6904021fe412a80230b9211a4037910903f901be2028f75101900863fc801904aa02cc01087d5101a26244c98be1107a01ba0fecafd15de0754a2e411d8df22bba047c00721d209e200cc0b30faa26244c98be1107a1fe412a8019101a01be31e811c80331fe412a85bd0b82008c007833d01be0064047816b0f9a11840378571132620f46fc41c58462072c0e285c2801f508c3fc8f4903fa0b2c2b9862d0c5e0954059800f01fe09d40d581d7101a1f644c58989132623ac5f08b2f198a20f460c89f515962bbc55d863d0b1a2e9419990bb2352032406741d7867a3f0c15b81fb096e51a40b6827f0511) (q (ReplayFast.packedGroup 6 0x7200dc01b04ca2bf200dc01b0d06014400e826501462bda013cb811c45006e028801d04ca029400d8aa915ee1f544c48b2f0656091c662899116de27d42748027013e027487f811328b612ac08c8acb0c1207643918405012602a43e6869302d2098c1e080990fe20012054c7c91ee60d1204ecaf70c76027454a82410e0221642ea8ff8813b02e439281e880371f544c58bef003a000404e802708d20cf465092c304be094400d8ddd00f2035c0fd40a5803a028e4fd8e22813b25e42d340518002099456c401d8002060c3ea800104ca2b645778afd0cfa262c4c98bef11d620f400e858716c2006448985a900a20cac5544051816a161c1a4863d218638542fc809d0cd900fe0e7817d020e1114220891505e60f5a00ec265003a2aa40008ad915fa10f4577401d807e0074000826515de2bf433e805103aa2624662898b17de2b644bc8913205e0294013405195b22bf44bc8e1715de19f44c5891301762b644fa868b06ee028a00ec26515fa00740008ad915de2bdc37c867d13ea25e432480499316244c4c88b6f13120a1c4e9868b09fd0076000826515b22bbc57e867d1316274c4c48cc517de27d44bc89130d160e4c322802715520fc401f84b115961c5c00e81d501460ddc124806f0bba11b417f8d69088e035ca1b401d959625e44c98c6f131233144c58bef15b227d412d80a514fe04ac0e88115025a17740248051093a3a6c00e8846814b0e1c0bd8ca08147262c5f789951086474c3ad837e813b141c2bc80e910e62472048c8eb0b520bbc908408f86562f22043c2510335010e3a7874d133e54b484b403f8fea1fcc128923080771c640354027a9b22aea007cabb0196003c659401f8a8e152408940198b0e413a007d0c115510016049809c80030014055800f000a007c0008027003100ce463876b145d009e06080eb081a026c1e58c8b135e22f40928725086a32ca00fc00100321a4400280c1001e026c019807b003e0cac46681450e4a32cc35e822709223d249e4401f8462028a00cc009000b001400080191bae37547a482e9244100660078005014e00643ea898b18ee2f144c9883d13123314597801f027600042d18dd71baa0f243958725170618f44e7800d21762acc203820a803f00043478005103e25643868ce480334efc002c001001e007c00c848f1d9e04bc91087c7007e0014a5b812508e6389c5364019803e009c0008043001e168c00c89bd13ea2b2c55d94b7068e2bdc37f83cb04b61c946878c75240a506c057898b1322265463b88d30d822dbc4218d61007608046598afd12fa0b4c12583fd010e21bc22888b70152081c9264019803e009c0008043001e1a8c12a82310ff20f247a287d5131626444ca826518ee234c5b7884315962aeca5b834715ee1bfc6b08f0304b61c942728201196600640478afd00f2051c169824b05960e9c1fe81dd2605007e0138001001e007c048848f1d9e1c8c09792210f8e1f2434a87d51316262463b8be1165e07dc00283b3080a30646a24091803e009c021800f000218f43ea898b131231dc5f08cc5014a024405b8691100a47ec07991af080a1dac1e483f3278e0fd41888c971f921c941d94091814a1f544c48cc517c218f43378af713ca2b0c7a891fb01e646bc2c68e4b23ba0a449e387f101f20ff4248809109c902963ea8989198a2f8431e80a50166042405bc9cf159502ce76a8ac4814b1f544c9883d131233145f0898b18ee18f457b89e515e22b0c7a891fb0ee642ec00691dd05222eb41fe82cb07ba3d243fc93c7092202441a8916d04024f2a048c32f07a9007e013800104aa08c43fc93c70922007a013c00f155226f40488001001e010c12a82310ff202942478027244102965508a990dfe1f644c48be1163e0bf2048c001001e2aa402180910c82029454c8ecf025e1a44898927d190d02965548aa10dfe3b62048c001001e010c5508aa904aa08c405187f924fa2a8c1e4809115323b3c09787c9226202cc20288e481232aa437f87d913122f840b288028087000484a8201008600cc048818b011726f455d403380021c34a0d909512b2270c00793c7068a1fe47a480df00660b9417083b3096e3d3ca34808a808700047118959001e2aa40218a97081a4424048c70d283642544ac868f1386095411887f9204e0ba400c8185052e1dfc13c94dd148e1bca021c0011386003c9e387f91e9218bc2dd85c10066046c08780e48077053459a40018002093400080250002168c007813b014e00ec048804312462ac457389e12a9e02944c5821a814b0f2c1968c7711a61b044898d6106a636f41d085950bea052c0ee8e27090e21c495140918002009401d800f1dda010c00080a701221f544c58c77178a31dc09d85930b2a168c4ca8843014a0f2c6b083530412121c4388d650153073c05b40a5932a210c63b82f915661be409d8593103e1fd41e4904b041e058a048c9231791010e000803b006f207c6188ef3006e2c1201dd3bf0001004e3ea898b1246410a006c1cf19f100060078001002600ec55480c1068e2aec5778035131631dc6b08043001a08c2021c00f068e2aa455d83cb006a262c63b835301ae030417c8d61132a210c4c9883d296e096c0068f03079609542e385e514fe07448d686711b2e102432282028077004c00785a3007608c48e681a9027a) (ReplayFast.packedGroup 6 0x16a035c337066a12fa033c4f51165010e03382930085019e0008043014e00944ba813b06564072021c00104ca2c0c0218001021a0124027c1570d2e1dfc3a7874d04661c5c9a394f300d50126000946b02b5010e0238156807f1f54000898917c21e9c60c403d8cae154c7e88764806f0fa4615402b8cf624ac2128732804f1f4400fc00b1315004e3828abc80230004a424005822a0bc2000c0130d46001400880a70276000400f8025024e0cac147807b0d06054200fc013000a009400880a70d4604ec3fe80010faa262c4c48993198a20f400f801880431bfc55e401f86562fbc2c381ed1225004e0098001000a00940c14013800a009400280010ffa0044053801f12f2004a00fc005006e001400f86790f8204a47798405104e0c8c1ad8954803f000400287fd12f2004404780a6803b18fc137401b867a054c0f24011800a00940048005004a001409d801b0b0e004435187d5131626244c98bef198a20f42d3863d139637e47998b9d003e085200dc00502761ff4000801995a61f544ca8843132620f44c48cc5131623ac4ec89790d1618f44e58071001a19b42fc81170a8e142403e846d04920b6200bc683009100460028025000a04ec000881f182600445588017159d0046002881f182604ec000801115a62ad400bc7d50b0e0ccc4c58913006e248a008c349002e001409d85870cfa00449a887d48023161c762867d13a21f544c589930022384200bc005027619f440f800113b21f544c5899511a6210c00b8aad080e0ccc04e89130eb61d643fa834f07920bd427a40179d020012008cbef0d16274c489883d0032169c02884711232121c08388711621003e3208587131626244c981cd17de23ac5f0850b107a079c2d385f9052219542258834800b0014000800f0d46004400b813d018202fc04d8641237e0cac18640178022006c0078691000a000400b8ad91552161c3ea898b17de31dc2d38469212e3c0410087230e4a39cc02183c91151004600d800f0d2200140008349196a007406080bf0322051432091bf0b0e26bc4d689b3119223ac41e85f91c2a14043a6877f0f060664008401d8036003c65a80050e6e000400b8ad9152a161c3ea898b1322264c5f78c3716de20f42d3886708d2425c7118f0104022bdc37b872304822b2c5d5826d098a132c18c86db00ce19b200bc9bd0009005620c844908d9003e002801b00021fb400a800f003a030405f80610c8246fc2c38f79002e26b200ed47d072e26f456c8aef0b0e1f540ef8e11131226547618b2f1372210c23c804f013a08341e68020802b005406080bf00c2026c8df86410b0e26b4446801791d619e40ac8ed2802b1cdc4de89f515b22bbc55480350b0e4f940ef832b1316039c0e98ec307ba11e431c400f800a00041a4800f018202fc0c880eb0c82161c8df83f1067a26b44d988eb107a17f470a8147188e407c2188011832e26bc4648e43135a161c06c85a9003a013c145400f800a022c002801b00020fc4650833d001e004456c85871c4e384453f80d713ae54346b483c512d2061c0db828080232344007c01b067a0fc4002873700021fb400789f515b22bbc2c3863f0c86077c3ea8ec31c223b144c9899508f2035c41e884313ae0db401f863905b20b5c03781d11ad20e1c53f400f8c82001600d80050d2200040138011001e026c06080eb079602143928d0f2b1a32cc35e80931656080411384830432342c0af88b90552021a007c001003600140138011002a04943928cb31a1e024c113958d0d221af42418b2b0432057c043863b11a22ffc0074015901a313c55d40118d22004406587231e2208d4a96947714aa0052002c00500c2000405f80c100361cdc0c8801701360cac04c802701d60f2c402802b135e26b44da829f117a234c42182731ce643d47c48f5913a64e12013c01b0122006c0b393c70da2024c013803d18b60af41178efa807b4f1c1e182b7002a1fe2013c167278e021c0e482b7047628fa00bc0050182006c01380eb00c2005c03d867b00ea064400080bf027a1cdc04c88051ef226bc4d689b3136a16242c588c911a620f442180d3211a091c861824508a22214455803d21c20dec1564099800a06ba033c55700cd02461288235031e294c0494087810e09e400ac25f00f1001600d873700021fb413289f515b22bbc0ef87d5131626244ca8bef165e210c0028af70cf602444068abb05b2034cb068245013a005404c904f0c7102760e783cf0881026633d84a50c0a259c5ec84790ecd02464fa802715520cac3ea8989165e091c14640058036011c00b94b700361dfc34b874d046a08e40b389e32b4e08b41a293c70782316c12f800480a31f0c43b8002804f059c1f88ca1128e097c1289196802f006c3bf869703621d3411c874f046a2574918947704be09dc12e8221045a0ad417082b1085a0dc400b80f1018602840e0401b8002006c0c1401d8b0e2fbc048401b803600740008051137a2b6457e8abb0b0e1f54199898b12fa2fbc0138af680a3006c3ea898917c201448df8afc80a300743ea8993107a26445b78c37131623ac5f7801b0d46000404c89f515b2161c028868b15ee169c708868312fa11a406b89d306520cac55483f119420d544eb805f030e2a5410081470502180429385090a0e064c0fa4099937a006a028c587004e)))) (q (q (ReplayFast.packedGroup 6 0xe1c000833d24ca00d61e48c2e803f00ac0088123028226f44fa8ad9003e00d2013c587004d004600880488027004c56740118246039407480ef15de2b2c01a870513160044615804707ca010a077c157011e0004070809d00760aca070c02b02ce038204ec02b0fa226245f0800102ce0cf40498ee1128e407c62b840518b610c440181c903761dac04e40e980560e1c000833d10d2499497c807d02ad039e15987d1131631cc5e9898917c226445b78c25159e2af44178ad10ec61d844268f5105f61ccc2ba817e81cb00ac0a080e513ea2bbc56c803513162fbc6128f9b0ec61d841a7805128fd0396398808f02ae02f6015800102ce0384015800102ce0cf404980bd128e407c62b8c5b086207240dd8749013b1d2c11d809d0459038615f86d10d3e095c97c40bd805600041e492f90afe00040b382350f6607243b5863b1935009e761802d004d02de015853d0a76062204ec0f5005502363a6874f046608d411e82952869010e0658c7317a62fbc57b8aef08662b6433d876313a616b43b0808c80471c8c7b94001805600040708067016e008c021868f017a1c3411b809d119e26547068c0b00ad038605b804300461f544c48cc50d1e04ec3c3854b2025010e0008043016e0ccc01280a91792163409d40a593122f84052806e816f0004024400f8b0e19043ea8e75001d00060118001016e037e070802a800300ac05b800100461c3404f868f0a1e033206ac3812bf503360478a4f0f75031e04787ba81772a543858aca816f055c01180b700021dfc34b874d0e9e47f40da86f48173023c02740b7804600043bf87190d2e0572059c50f0055027e015868f1c8100060158023000200940708156800300ac0118717101a027c3ea898b131226545f78be11086323c48d80b30d1e143c7118e4116560004234807928c657d40b88c5907a2217c39f80ba81671f544c58c2513122f8448d899510862034047802307561dfc3da83172055027e01189c302ae1f544c48be10046270c406809f1916011a04fc08f009e008a000c7170efe0a5c78081b51436135c000407f810a02dc3eb402380fe008c04f407f804601fc0598087008604ec2c68a22816f161c22640b38056008c039807f004a0244341813b070e02cc11487251032090c0f98fcf0d8602141948469124d02ce011807300fe010c09d80b90056050404285870165008e05b807f02761f544c58989184a331461d8022816f037c066807f004a04ec3ea898b184a02dc06a8c3b018d035601581e1025e1c045418a8f07a20ccc06a40e3805608a4392838704861afa06fc07f004a04ec3e9898b1322262461288eb16de331405b87ef0b1a18f40388f3f12fa17e41bc873b294d034e0698a78819b0a4c03fc02b019a01bc03f809f196a028c78240dd80561a4411c874d12ba1f3404982232586361c35f40cda99e023c03f957300561f544c48be119be1dac3b695ab0d2232d43a7874d046650d43919346817f02fc561870b151901fe03f807300de016c37c87d313122f84052c0a5199d01fe03f8abb15de2bdc37c8edc80ff126c03f89e5156657ac1e887d524de26244ca9189006e2f8442184d5087d01fe06686f90fa6262c4c8898918e62dbc5f08bd300fd03364068ab313a21be406687d30ec6093c4c8898923122dbc5f092cb03fd036608e8af680ff1d8c03f40cd9566274455d80311561032e1a4802a810720c404140a78ed63c1203fcc25229610840ff402b8056093403f402b80fe04ec01580a70f0e033424e87d5131233144e540a780fe029c01287d51a9604ec04880730b1a032a06ac6830546084c54340d38c7a0a9201ec03d10bd033e29983e30f49032e34180d4818f2acc37f8aaa817f1c0437f8a8480ff01fc05f8e610091030e0208008817f277c037409b84d609c403c402b80560934015807f8116026c74480c10322322a01dc77f0d2e278c3a6807f268e00ea05dc5531fa20f5a000c0010385010600080408173000409840b7800243ca059c00101dd025e0008096815f00041af40ab80021e9a054c00112e90296000946a81470004a8740a1800254c204fc00102dd02760008982813300044f8409180022bea047c0010219022e00080e2810f000453e408580022b5a039c00115e901be0008b0280cf0004564405b80022bb202bc0011525010e0008ab8806f1d8c23a402b97f60004a4d8043005601cc000802b004a19ec37c80a70276010c3e9898b132226546398c7716de210c5e9815715f603543ad87c3006e0f7c0e782d306a21114107820900ce0c7201bc00102761be43e9867b004a03543e18afb0eb626445b789890eb20d3c27a8209048a3e1439e88608057010c0158aa117f600047718af48057000402186f90fa6262c6398c2517a600ac0818b028057000437c87d313122f844c88b6f00562a9c3b18f5100dd00ae37c87d313122f844c88b6f05f619ec4958cc5131631dc639802b1ea2106402b8d790b1e164402d846c805700ac37c803680571be43e9876313122cbc5f0899116de00aa02bc67b122648f4198805680fb09c40c7405780022c0c4f8805714b612fa039c00105262bd2018c6f90fa626245f0899116de0bec3b08763132a210c03e8031082e4624039813880fb1be4037c6e503fd016e000867b0df227c4197820919da0be41a886b302fa) (ReplayFast.packedGroup 6 0x33c6ac40138fa62654421899318de262c5f780050006004c2d18c430056007c57b8a7f15fa25e40168016803f1f4c4c58bef1886168c4c48cc517c2309400f80530fa626245978be108262f5c08a8803050e1b4c1c1402b8026000c3e9898b184a2fbc002800100e200ac049402d8006000403881c70822044422083c901ae0422015c7ef07921ea408440138fa626245f080130032004c3e98989198a2cbc4c88b6f000a000c000810f02aa27d457b8a7f152a2bf4a1e824100963fe402e806a803f000c53b8d7914f1007603b803f016d006656c84132ad1004e3e9898b11d60014000810100d21a440808ad90026023c05380a4802739442c686510ed63b4a006c00d0b9500160028003010e23640018005027602ba002c29302ae004c05c8004802700143e8898917c2011c8df80050026011a005c6970e2e0962002c29302ae1cdc00e800b00061f4400c898914e22b6466280048017002c0018303131631cc5e98993107a2624662899116de30dc6128bef003a007c56c8a9515de2bdc53f94631bd63e6c33d84e9174a4d3c9d38471016a134a00fc00b003d0076005800302a600040388c2b0792042c6b582671ad20392005c00b02ad00662c38001072e1f446158ec313160f941f1802d17de23ac036853300ca0e0448888872592112c041400b804a055c39b801904b600743e9898b18e62fbc6128bd30056161c3f782dd001601b46ac8f9b01b614cc3d28045066a4ac2015cad9159e00c4568401d8002006412d800300e2059c07087d1131626244ca8c7317de3094597884317a6027456c8aef15ee29fc3b187611f3630ac0e8834f06ea0f2402888b70782091c20281388033055c01287d3131631cc5e9898917c2006400e91bf15ed00763e98993107a31bc4c88b6f0b46000c09f8aef14fe1d8c3b0867b18560f9401b834f10de245c0e88e470196041c33b8181003900660ab82310002000c03880f100fa059c05d8079078202a41359574801b09c413580e7007e01e2003c0f3013608c4064400380320034003800301be01ca001c007027600642c6863d001a038c02b802501220264380868304821f6401789911312069c0338b6f198a1dbc3b8812f0db20d341fe807f0956000a00ac0990e0201fc3419201048238f419b86d90ede005200cc007004a04ec3fe81230faa262c5f7802b191e002c00c402b800e04ec000802500e21f544c588eb184a1fbc1e4810303e2017a00dc01b0055017e02f802a821f0524015410d86aa00aa085c261005504260c6802a82072c340154101996a00aa07fcedf005503f6357802a81f705040154039807200aa07cc1ad005503de11f802a81db22fc01540cb819603b207ac3d3005503ce0fd802a81e3516401540e9a0a200aa073ca67005503960b5802a81774be401540b7a60e00aa056cc57005502a6080802a814303fc015409786e200aa046c36d005501c619e802a80c70fb4015404387de00aa01fc22b0055009e111802a801f08a4015400d80560004003802502760cf4007809900b6024405487d50c7a16344c589911312264c489868b11d62dbc662883d066e01c44e5834d001a042c24e802700e61e1c4f9804300c61c6401f8ff10dd6025c07887c71331010e31e805b013207e43ad871700ce477485d8822807f00ac3c3833d028221a486b84e70e324be437980b71aa1009e37c84fe801f0a4c003c027000e00fc03740078002001c071800f015a000400380e3004e015c00780670e161f644c48be113222dbc047806f0156028440186910ed60232013c00701c6010c01380ad8d1e1c34056402780860394565800701c602ec3e98a9513ea009a072c00701c6010c0aa80bf019b1a3c37b80ad813e0332034c02b067a1a440344093812600aa029c0530b0a296a029cbe115a22bc42c28c4b00a5024e07080931dbd0296348808c80a71d7c370404d950e1c045684043800e00040978123001e010c4fa80ad15b1010e0008007137a003e015808f03c20cf4007869101c2059c011808d012603c444a8782801f00ac047872303c20cf400787c70d261a54026816903f62cb4828934325f23d0410880f6801f00ac3918b2b1c824be403c816101f61abc8284007800e016c0078057014a21f2003c043011e0004003803b02ad001e007804303561f444c58c7317a6001c54a8acb004f0a0c57b4007801e010c00381ab1db1001e00780430356023c00387d1131626444c98c7317de309461b883d004e048c57780e51529001e0158001001e010c047833d01fe014c027800680a700ac135827102ae01e40b381fa800f00ac0298231011e06246ba87cd04f6001c99581b90cc6157c52b4043801e048c00084c1008627d457781d5152a07bc4c5899113261d846398bef184a23ac61b883d01ca004431e87631bf2163400685f90a8a02c2072c76113ea2b643b18c2b1f3600dc1938849122e076c3588205094a3b0a021c08f001e010c072871705ee055a072c30313122f8409091088087023c0078027809e007e9d4815700270004070809c802300ac07f82310bca40342e4826b04e2120403c8a67043e05a40fd400f809200ac00883870246000419e801f001e2bbc56587051856009c1e4926515b1003e00f801100860394007801281cb007c0088043011e048c0008157004e00ec07340438056)) (q (ReplayFast.packedGroup 5 0xc00d40158016003c00e4005819a0012009c00b001e003400286f700060004038803080170a4c0ab800f000a06ac006808f0015003e00680b30526055c0078157001a001437b804701de023c05e400f801a26f4023400d800a0004009800d00e61c0437f805700ce043c0078084801b000400a8003002e009400680350035005e00a813b002e161c0098001000601c4015400f802a04ec2c380130002003c03880271e32025a00bc001002a0094009810f0006003c00286f700e200840138097020a02b4413878d0afa343c3db83250dbd00560098005002a01cc037870100ae040405180ab179d005600680130d46001400c80bf009a00542c3801d003e1f547088c2f1316262401483e517de30945f08016803f007c002401d800a1bdc00180010d2203e45958023017601e40a98038802b00640068013005a0004002804d017e004c03887d513162fbc61287ef0792005400e80050dee000c000807101ae04142d6805f146d00b6049800080571f54708898b01ae30947128108804300140108ad0804f001437b800100c6010c38f4019801a004c080800f000a1bdc00080710faa262c4c48bef184a2f8400c87ef0792025c51986c6803f2cec57b401d81fa025c0b4803f01d100563498022801b005400980050dee000c000810f017e123c3ea899318de4a4c00e800d0c7a389c069400d8462003200ec0a9003d005600980050dee000c0008071005e03b2009c0130526004c0ab8015000a004c15986f7011e26f405e401581b20012009c00500b61be403940058026005406f8004802b000c0138087003a021400980250fae2654421899318de26445b7898b17de0244039813b00fe0cd4002802d1ab211a400a810d00ad007600280010056043c00e80bb0922009c039801300ae0904001805501221a0c043813b0b1a045421c926100ce12743918b7c804f000c00080130056009c09d800500e21f5c4c58991132626545f78b6f18de210c9498ee10212035c082806d015a2b445388ad3104e4804372802d0a860d02013c02b000200140878ee1003b000400280130006054c00e813b00e2042407280a9004e00dc02f8225018900de09d8071077e0f0416180c5012a05b2015c02500270014009802b0006021c3eb898900de2f8405588030ed61c34462402b8006004c04387d713122cbc5f0807300de00140558d790122040402b82411135005e01e801715a5004e0098005005600dc0018005000202cc770801a806f000c00080710e1a043c018c959013e054c05d807901520232015c0050056004a017c04301520422015c68f0e1a04040478258803f03dc07a40178fde) (q (ReplayFast.packedGroup 4 0x1c047804f0009001e000800501f6023c003803b0011001e000800301d60f447418001018233c407540058002093400080c300020024000807b000e001408781450d223b3c0688703001603040088641119a1dac3e0800c80170004061800100120014005823101fd002e0008005018203ac0058101028a003c3b58015164d003e009800f0015004e00080c101d6004c59389ad184a30ec001401380020304002876b037a00460478088801f03740024007800200240018001018203ac20683d1000a01ec3488101028a01d40cc82410066136a002c001000e01ec00080610002030400180050ca216343b08da502fe003c20a877923e24c3c66689b307c602c4850400f800616346d286510ec2000c00287630f160c9c02c8940800f000406180010182003c150800100c20284008800701a2059c0d9400f8002002c03d8041001e000400980ea802b26bc46481988027000400181452c3a0662007c0010182003c000800301024b94075400f8002000c00280eb01821adc20683d100c203ec0688761035e322c2538ccd02fe26b445387c30ec603548b3400da666393a005c00100110016000813c8007022c000c001000a000c09d80871d661f52002c0490003002c00680df001e00340058005002a002c006868f1656000405d8013001e) (ReplayFast.packedGroup 1 0x10186001400180df00060014386809f12b2270c05980c680070004126800101820a84000824d0006))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h48 h54 h58 h59 h61 h64 h91 h107 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3943,Z845,Z845⟩,(R Z1531 u96 96),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u7 Z294 7),Z3441,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z4032,Z986,Z986⟩,Z1721,(R u57 Z2497 57)⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2656⟩,⟨⟨(R u70 Z661 70),Z3839,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2059 u112 112),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z3295 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3967,Z878,Z878⟩,Z1550,(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3509,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1005,Z4057,Z1005,Z1005⟩,Z1749,Z2537⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3708,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u120 Z1193 120),Z1895,(R u120 Z2684 120)⟩,⟨⟨(R u7 Z697 7),Z3876,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),(R Z2112 u107 107),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3337,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z907 27),Z3987,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2385 48)⟩,⟨⟨Z391,Z3569,Z391,Z391⟩,⟨(R Z1051 u69 69),Z4106,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,(R Z2590 u118 118)⟩,⟨⟨Z577,Z3758,Z577,Z577⟩,(R u121 Z1252 121),(R Z1952 u118 118),(R u54 Z2710 54)⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,(R Z1477 u125 125),Z2161,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z955,Z4011,Z955,Z955⟩,(R u65 Z1682 65),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z433,Z3616,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4137,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1832,Z2624⟩,⟨⟨Z616,Z3791,Z616,Z616⟩,Z1301,(R u71 Z1994 71),(R u54 Z2770 54)⟩,⟨⟨(R u1 Z802 1),Z3925,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1494 32),(R (R u43 Z2196 43) u59 59),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3237 u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3947,Z854,Z854⟩,(R u32 Z1536 32),Z2306⟩,⟨⟨(R u71 Z301 71),Z3456,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z4039,Z990,Z990⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨Z473,Z3661,Z473,Z473⟩,(R u71 Z1148 71),Z1869,Z2663⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R u57 Z2072 57),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3973,Z886,Z886⟩,Z1576,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,(R u43 Z1757 43),Z2551⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3715,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1216,(R u6 Z1909 6),Z2688⟩,⟨⟨(R u7 Z704 7),Z3880,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,⟨Z921,Z3993,Z921,Z921⟩,(R u1 Z1644 1),(R u48 (R u43 Z2389 43) 48)⟩,⟨⟨(R u65 Z403 65),Z3575,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4111,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1806,Z2594⟩,⟨⟨Z583,Z3763,Z583,Z583⟩,Z1269,(R u7 Z1967 7),Z2742⟩,⟨⟨(R u48 Z746 48),Z3905,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1481,(R Z2167 u122 122),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3410,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z964,Z4015,Z964,Z964⟩,Z1693,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z442,Z3623,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1838,Z2639⟩,⟨⟨Z625,Z3811,Z625,Z625⟩,Z1312,(R u71 Z2002 71),(R (R u54 Z2779 54) u56 56)⟩,⟨⟨(R u1 Z811 1),Z3929,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2269,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3257,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3955,Z863,Z863⟩,(R u32 (R u27 Z1540 27) 32),Z2313⟩,⟨⟨(R u71 Z309 71),Z3486,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z997,Z4045,Z997,Z997⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨(R u27 Z480 27),Z3670,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1155 71),Z1880,Z2676⟩,⟨⟨(R u70 Z677 70),Z3862,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1423 u91 91) u96 96),(R u57 (R u43 Z2080 43) 57),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3322,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3977,Z895,Z895⟩,(R (R Z1585 u91 91) u96 96),(R Z2376 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3546,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4083,Z1034,Z1034⟩,Z1773,(R u54 Z2560 54)⟩,⟨⟨Z562,Z3721,Z562,Z562⟩,(R u57 Z1226 57),(R u54 (R u6 Z1921 6) 54),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2145,(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z164,Z3373,Z164,Z164⟩,⟨Z937,Z4001,Z937,Z937⟩,(R u1 Z1656 1),(R u43 Z2394 43)⟩,⟨⟨(R u65 Z411 65),Z3589,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4117,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1823 u44 44),Z2610⟩,⟨⟨(R Z601 u5 5),Z3778,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1974 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3911,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1485 32),(R u43 Z2183 43),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u28 28),Z4021,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1701,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z450,Z3635,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4153,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1842,(R Z2644 u123 123)⟩,⟨⟨Z633,Z3821,Z633,Z633⟩,(R Z1320 u122 122),Z2011,Z2819⟩,⟨⟨(R u65 Z826 65),Z3935,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,(R (R Z2274 u107 107) u112 112),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3261 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3961,Z872,Z872⟩,(R u27 Z1545 27),(R Z2323 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3500,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z4051,Z1001,Z1001⟩,Z1744,(R u121 Z2528 121)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3691,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u32 Z1168 32),Z1886,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z688 7),Z3868,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,(R u121 Z2098 121),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3328,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z900 27),Z3981,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 Z1595 32),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3563,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4088,Z1041,Z1041⟩,(R Z1794 u107 107),Z2577⟩,⟨⟨Z572,Z3735,Z572,Z572⟩,(R u57 Z1234 57),(R u70 Z1940 70),(R u54 Z2701 54)⟩,⟨⟨(R u71 Z727 71),Z3896,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2152,(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨⟨Z190,Z3380,Z190,Z190⟩,⟨(R Z950 u91 91),Z4005,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1673 65),(R u43 Z2399 43)⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4122,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1827,(R Z2618 u59 59)⟩,⟨⟨Z609,Z3784,Z609,Z609⟩,(R (R Z1295 u28 28) u58 58),Z1979,(R u54 Z2759 54)⟩,⟨⟨Z792,Z3917,Z792,Z792⟩,Z1490,(R (R u43 Z2192 43) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z4027,Z981,Z981⟩,Z1710,Z2488⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,⟨(R u7 Z1126 7),Z4159,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1848,Z2649⟩,⟨⟨(R u6 Z644 6),Z3830,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1336 27),(R Z2034 u56 56),Z2824⟩,⟨⟨(R u65 Z834 65),Z3939,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1526,(R (R Z2297 u46 46) u61 61),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z847,Z3944,Z847,Z847⟩,(R Z1533 u96 96),(R Z2302 u61 61)⟩,⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z4034,Z987,Z987⟩,Z1722,(R u57 Z2499 57)⟩,⟨⟨Z468,Z3656,Z468,Z468⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1857,Z2657⟩,⟨⟨(R u70 Z664 70),Z3840,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2064,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3301 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3968,Z880,Z880⟩,(R u27 Z1552 27),Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3510,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1011,Z4058,Z1011,Z1011⟩,(R u43 Z1751 43),Z2541⟩,⟨⟨Z527,Z3710,Z527,Z527⟩,(R u120 Z1196 120),(R Z1900 u69 69),(R u120 Z2685 120)⟩,⟨⟨(R u7 Z700 7),Z3877,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2117,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3339,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z909 27),Z3988,(R u27 Z909 27),(R u27 Z909 27)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u48 Z2386 48)⟩,⟨⟨(R u65 Z396 65),Z3570,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4107,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,(R Z2591 u122 122)⟩,⟨⟨Z578,Z3759,Z578,Z578⟩,(R u121 Z1260 121),Z1958,(R Z2726 u61 61)⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,(R Z1478 u125 125),(R Z2164 u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3388,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z4012,Z957,Z957⟩,(R u65 Z1684 65),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z434,Z3618,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1833,Z2630⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,Z1306,(R u71 Z1997 71),(R u54 Z2771 54)⟩,⟨⟨(R u1 Z804 1),Z3926,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1496 32),Z2263,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3245,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3948,Z856,Z856⟩,(R u32 Z1537 32),Z2307⟩,⟨⟨(R u71 Z302 71),Z3477,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4041,Z992,Z992⟩,Z1730,(R u57 Z2506 57)⟩,⟨⟨Z474,Z3663,Z474,Z474⟩,(R u71 Z1150 71),(R Z1874 u5 5),Z2667⟩,⟨⟨(R u70 Z673 70),Z3859,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R u57 Z2074 57),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3974,Z889,Z889⟩,(R (R Z1581 u91 91) u96 96),Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z4078,Z1022,Z1022⟩,(R u43 Z1760 43),(R u54 Z2553 54)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3716,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1912 6),Z2689⟩,⟨⟨(R u7 Z706 7),Z3881,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,(R (R Z2141 u44 44) u58 58),(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z161,Z3353,Z161,Z161⟩,⟨Z925,Z3994,Z925,Z925⟩,(R u1 Z1647 1),(R u48 Z2390 48)⟩,⟨⟨(R u65 Z405 65),Z3577,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4112,Z1057,Z1057⟩,Z1812,Z2604⟩,⟨⟨Z590,Z3773,Z590,Z590⟩,Z1275,(R u7 Z1968 7),Z2745⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3906,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1482 32),(R Z2168 u122 122),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u28 28),Z4016,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1695,(R u48 Z2444 48)⟩,⟨⟨Z443,Z3629,Z443,Z443⟩,⟨(R Z1105 u118 118),Z4150,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1839,(R Z2641 u123 123)⟩,⟨⟨(R Z627 u69 69),Z3816,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),(R u71 Z2003 71),Z2806⟩,⟨⟨Z814,Z3930,Z814,Z814⟩,Z1506,(R (R Z2270 u107 107) u112 112),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3258 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3956,Z866,Z866⟩,(R u32 (R u27 Z1541 27) 32),Z2315⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z4046,Z998,Z998⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨(R u43 Z481 43),Z3686,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1156 71),Z1881,Z2677⟩,⟨⟨(R u70 Z679 70),Z3863,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1424 u91 91) u96 96),(R u57 Z2081 57),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3323,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3978,Z896,Z896⟩,(R Z1586 u91 91),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3547,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,Z1775,(R Z2565 u58 58)⟩,⟨⟨Z563,Z3722,Z563,Z563⟩,(R u57 (R u27 Z1229 27) 57),(R u54 (R u6 Z1924 6) 54),Z2693⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2147,(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨⟨Z187,Z3375,Z187,Z187⟩,⟨(R Z945 u91 91),Z4002,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1659 1),(R u43 Z2395 43)⟩,⟨⟨(R u65 Z412 65),Z3591,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),Z4118,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1824 u44 44),Z2613⟩,⟨⟨(R Z602 u5 5),Z3780,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1976 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3912,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1486,(R u43 Z2185 43),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3420,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u28 28),Z4023,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1704,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z451,Z3641,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4155,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1843,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3823,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),(R u48 Z2013 48),Z2820⟩,⟨⟨(R u65 Z828 65),Z3936,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2276,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3263 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3962,Z873,Z873⟩,(R u27 Z1546 27),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3501,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z4052,Z1002,Z1002⟩,Z1745,(R u121 Z2529 121)⟩,⟨⟨Z501,Z3692,Z501,Z501⟩,(R u32 Z1174 32),Z1889,Z2681⟩,⟨⟨(R u7 Z691 7),Z3873,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R u121 Z2100 121),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3331,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3982,Z902,Z902⟩,(R u32 Z1601 32),Z2382⟩,⟨⟨(R u1 Z382 1),Z3564,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,Z4089,Z1043,Z1043⟩,(R Z1796 u107 107),Z2583⟩,⟨⟨Z574,Z3737,Z574,Z574⟩,(R u57 Z1235 57),(R u70 Z1944 70),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z729 71),Z3897,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2154,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z4006,Z951,Z951⟩,(R u65 Z1676 65),(R u43 Z2401 43)⟩,⟨⟨Z425,Z3613,Z425,Z425⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4133,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1828,(R Z2619 u59 59)⟩,⟨⟨Z610,Z3786,Z610,Z610⟩,Z1296,(R u71 Z1988 71),(R u54 Z2760 54)⟩,⟨⟨(R u1 Z795 1),Z3918,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3095⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3436,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z4029,Z982,Z982⟩,Z1715,(R u57 Z2490 57)⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,Z2650⟩,⟨⟨(R u6 Z647 6),Z3833,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1339 27),(R u120 Z2040 120),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z835 65),Z3940,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1528 u96 96),(R Z2298 u46 46),(R (R Z3210 u118 118) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3945,Z849,Z849⟩,Z1534,Z2303⟩,⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z4036,Z988,Z988⟩,Z1724,(R u57 Z2502 57)⟩,⟨⟨Z469,Z3658,Z469,Z469⟩,(R u71 Z1144 71),Z1860,Z2661⟩,⟨⟨(R u70 Z667 70),Z3841,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1348 27) u59 59),(R u57 (R u43 Z2067 43) 57),(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z35,(R (R Z3313 u96 96) u112 112),Z35,Z35⟩,⟨Z882,Z3969,Z882,Z882⟩,(R u27 Z1553 27),Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,Z4060,Z1013,Z1013⟩,Z1752,(R u54 Z2547 54)⟩,⟨⟨Z528,Z3712,Z528,Z528⟩,(R u120 Z1202 120),(R Z1901 u69 69),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z701 7),Z3878,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2126,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3341,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z913 27),Z3991,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 (R u43 Z2387 43) 48)⟩,⟨⟨(R u65 Z399 65),Z3572,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4108,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1803,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z579,Z3760,Z579,Z579⟩,(R u121 Z1261 121),(R u7 Z1962 7),Z2738⟩,⟨⟨(R u32 Z742 32),Z3903,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1479 u125 125),Z2165,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3390,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z958,Z4013,Z958,Z958⟩,(R u65 Z1685 65),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1836,Z2632⟩,⟨⟨Z619,Z3803,Z619,Z619⟩,Z1307,(R u71 Z1999 71),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R u1 Z806 1),Z3927,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1497 32),Z2264,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3246,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3951,Z858,Z858⟩,(R u32 Z1538 32),Z2309⟩,⟨⟨(R u71 Z303 71),Z3479,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z993,Z4042,Z993,Z993⟩,Z1731,Z2511⟩,⟨⟨(R u27 Z477 27),Z3665,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1152 71),(R Z1875 u5 5),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z674 70),Z3860,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,(R u57 (R u43 Z2076 43) 57),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3975,Z892,Z892⟩,(R (R Z1582 u91 91) u96 96),Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4079,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u43 Z1763 43),(R u54 Z2554 54)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3718,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1223 57),(R u54 (R u6 Z1915 6) 54),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z162,Z3355,Z162,Z162⟩,⟨Z928,Z3997,Z928,Z928⟩,(R u1 Z1650 1),(R u48 Z2392 48)⟩,⟨⟨(R u65 Z408 65),Z3578,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z4114,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1820 u44 44),Z2606⟩,⟨⟨Z596,Z3775,Z596,Z596⟩,Z1277,(R u7 Z1971 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u32 Z751 32),Z3907,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1483 32),(R Z2169 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3413,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u28 28),Z4018,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1696,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z446,Z3632,Z446,Z446⟩,⟨Z1110,Z4151,Z1110,Z1110⟩,Z1840,(R Z2642 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3817,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1318 u122 122),(R u71 Z2004 71),Z2817⟩,⟨⟨(R u65 Z821 65),Z3933,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R (R Z2271 u107 107) u112 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3259 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3957,Z868,Z868⟩,(R u32 Z1543 32),Z2317⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z4047,Z999,Z999⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3689,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1158,Z1883,(R u120 Z2678 120)⟩,⟨⟨Z682,Z3864,Z682,Z682⟩,(R (R Z1426 u91 91) u96 96),(R u57 Z2083 57),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3325,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3979,Z897,Z897⟩,(R u32 Z1589 32),(R Z2378 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3548,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1778,Z2570⟩,⟨⟨Z568,Z3724,Z568,Z568⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1935 70),Z2697⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2148,(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨⟨Z188,Z3376,Z188,Z188⟩,⟨(R Z948 u91 91),Z4003,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1661,Z2396⟩,⟨⟨Z417,Z3593,Z417,Z417⟩,⟨(R u6 Z1071 6),Z4120,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1825 u44 44),(R Z2615 u59 59)⟩,⟨⟨(R Z604 u5 5),Z3782,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1977 7),(R Z2752 u125 125)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3915,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1487,(R u43 Z2188 43),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4025,Z978,Z978⟩,Z1705,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,⟨(R u7 Z1120 7),Z4156,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1846,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3824,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1333 27),(R u48 Z2016 48),Z2821⟩,⟨⟨(R u65 Z830 65),Z3937,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2289,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3291,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3965,Z875,Z875⟩,(R u27 Z1547 27),(R Z2326 u125 125)⟩,⟨⟨Z315,Z3505,Z315,Z315⟩,⟨Z1003,Z4054,Z1003,Z1003⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3696,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R Z1186 u56 56),Z1890,Z2682⟩,⟨⟨(R u7 Z694 7),Z3874,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,(R u121 Z2107 121),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3333,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z903 27),Z3983,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u32 (R Z1608 u28 28) 32),(R u48 (R u43 Z2383 43) 48)⟩,⟨⟨(R u1 Z383 1),Z3566,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4102,Z1045,Z1045⟩,(R Z1797 u107 107),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z575,Z3739,Z575,Z575⟩,(R u121 Z1249 121),(R u70 Z1946 70),(R u54 Z2704 54)⟩,⟨⟨(R u71 Z730 71),Z3898,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2156,(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z4009,Z952,Z952⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z428,Z3614,Z428,Z428⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4134,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1829,(R Z2620 u59 59)⟩,⟨⟨Z612,Z3787,Z612,Z612⟩,Z1297,(R u71 Z1991 71),(R u54 Z2761 54)⟩,⟨⟨(R u1 Z798 1),Z3921,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1492 32),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3096⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,Z4030,Z983,Z983⟩,Z1716,(R u57 Z2493 57)⟩,⟨⟨Z460,Z3652,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,Z2651⟩,⟨⟨(R u6 Z650 6),Z3835,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u120 Z2043 120),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z837 65),Z3941,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1529 u96 96),(R (R Z2299 u46 46) u61 61),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3236 u59 59) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z850,Z3946,Z850,Z850⟩,(R u32 (R u27 Z1535 27) 32),Z2304⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z4037,Z989,Z989⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨Z472,Z3660,Z472,Z472⟩,(R u71 Z1146 71),Z1866,Z2662⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R u57 Z2070 57),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3970,Z884,Z884⟩,Z1575,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1017,Z4061,Z1017,Z1017⟩,(R u43 Z1754 43),(R u54 Z2548 54)⟩,⟨⟨Z532,Z3713,Z532,Z532⟩,(R Z1210 u96 96),Z1905,Z2687⟩,⟨⟨(R u7 Z703 7),Z3879,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3351,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z916 27),Z3992,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1640,(R u48 (R u43 Z2388 43) 48)⟩,⟨⟨(R u65 Z402 65),Z3574,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4110,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1805,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,(R Z1263 u91 91),(R u7 Z1965 7),Z2739⟩,⟨⟨(R u32 Z745 32),Z3904,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1480 u125 125),(R Z2166 u122 122),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3405,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z4014,Z963,Z963⟩,Z1687,(R Z2432 u112 112)⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4147,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1837,Z2633⟩,⟨⟨Z622,Z3810,Z622,Z622⟩,Z1309,(R u71 Z2000 71),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R u1 Z808 1),Z3928,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2265,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3247,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3952,Z860,Z860⟩,(R u32 (R u27 Z1539 27) 32),Z2311⟩,⟨⟨(R u71 Z308 71),Z3483,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z4043,Z995,Z995⟩,Z1733,(R u121 Z2516 121)⟩,⟨⟨(R u43 Z478 43),Z3666,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1153 71),(R Z1876 u5 5),Z2675⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1422 u91 91) u96 96),(R u57 (R u43 Z2078 43) 57),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3976,Z894,Z894⟩,(R (R Z1583 u91 91) u96 96),Z2374⟩,⟨⟨Z368,Z3545,Z368,Z368⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1769,Z2557⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3719,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1225 57),(R u6 Z1918 6),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2144,(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z163,Z3372,Z163,Z163⟩,⟨Z931,Z3998,Z931,Z931⟩,(R u1 Z1653 1),(R u43 Z2393 43)⟩,⟨⟨(R u65 Z409 65),Z3579,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z4116,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1821 u44 44),Z2607⟩,⟨⟨Z599,Z3776,Z599,Z599⟩,Z1286,(R u7 Z1973 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3908,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1484 32),(R u43 Z2181 43),Z3052⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u28 28),Z4020,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1698,(R u48 (R (R Z2457 u44 44) u46 46) 48)⟩,⟨⟨Z447,Z3633,Z447,Z447⟩,⟨(R u7 Z1113 7),Z4152,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,Z2643⟩,⟨⟨(R Z631 u69 69),Z3818,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1319 u122 122),Z2005,Z2818⟩,⟨⟨(R u65 Z824 65),Z3934,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,(R (R Z2272 u107 107) u112 112),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3260 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,Z3958,Z871,Z871⟩,(R u32 Z1544 32),Z2320⟩,⟨⟨(R u71 Z312 71),Z3498,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z4049,Z1000,Z1000⟩,Z1743,(R u121 Z2525 121)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3690,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1163,Z1884,(R u120 Z2679 120)⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,Z1428,(R u121 Z2096 121),Z2846⟩⟩,⟨⟨⟨Z88,Z3327,Z88,Z88⟩,⟨Z898,Z3980,Z898,Z898⟩,(R u32 Z1590 32),(R Z2379 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,Z1784,Z2571⟩,⟨⟨Z569,Z3733,Z569,Z569⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1938 70),Z2700⟩,⟨⟨(R u71 Z726 71),Z3895,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2150,(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨⟨Z189,Z3378,Z189,Z189⟩,⟨(R Z949 u91 91),Z4004,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z421,Z3596,Z421,Z421⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4121,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1826,(R Z2616 u59 59)⟩,⟨⟨Z607,Z3783,Z607,Z607⟩,(R Z1294 u58 58),(R u7 Z1978 7),(R u54 Z2758 54)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3916,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1488,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z4026,Z979,Z979⟩,Z1707,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,⟨(R u7 Z1124 7),Z4157,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1847,Z2647⟩,⟨⟨(R u6 Z641 6),Z3825,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1334 27),(R u48 Z2022 48),Z2823⟩,⟨⟨(R u65 Z832 65),Z3938,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,Z2294,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z3292 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3966,Z876,Z876⟩,Z1549,(R Z2327 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3508,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,(R u43 Z1748 43),(R u121 Z2532 121)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3707,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1190,Z1892,Z2683⟩,⟨⟨(R u7 Z695 7),Z3875,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1449,(R u121 Z2109 121),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3335,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3984,Z905,Z905⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2384 48)⟩,⟨⟨(R u1 Z385 1),Z3568,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4104,Z1048,Z1048⟩,(R Z1798 u107 107),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,(R u121 Z1251 121),(R u70 Z1949 70),(R u54 Z2706 54)⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),Z2158,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z4010,Z954,Z954⟩,(R u65 Z1681 65),Z2424⟩,⟨⟨Z431,Z3615,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1830,Z2623⟩,⟨⟨Z613,Z3789,Z613,Z613⟩,Z1298,(R u71 Z1993 71),(R u54 Z2762 54)⟩,⟨⟨(R u1 Z800 1),Z3922,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1493 32),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3097⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3439,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z4031,Z985,Z985⟩,Z1720,(R u57 Z2496 57)⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,Z2655⟩,⟨⟨(R Z656 u46 46),Z3837,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u120 Z2049 120),(R u120 Z2833 120)⟩,⟨⟨Z840,Z3942,Z840,Z840⟩,(R Z1530 u96 96),(R (R Z2300 u46 46) u61 61),Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
