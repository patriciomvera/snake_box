import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457811 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224653533) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1187845) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 122060489179290)) (node (node (lf 385041) (lf 3260687) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 10201735192) (lf 101716168335525) (lf 101716168335525)) (lf 1153025970560958624) (lf 15504007363)) (node (node (lf 117108525703317) (lf 3178809) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (lf 12101424440460528091144) (lf 1117020816129425576)) (node (node (lf 981886983952629915) (lf 3309923) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916265447573) (lf 1712209) (lf 16040943823))) (node (node (node (lf 1335443) (lf 141304358887647) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 14362386518) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021045) (lf 139103053717661)) (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (node (lf 58827026554915) (lf 15302008932) (lf 58827026554915) (lf 58827026554915)) (lf 15235342531) (lf 128108474425541)) (node (node (lf 118207768879251) (lf 3490115) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 16912449608) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314768067) (lf 131407411962059)) (node (node (lf 12684894365) (lf 3457387) (lf 12684894365) (lf 12684894365)) (lf 1396149973103820822) (lf 51132995510293) (lf 17248936173))) (node (node (node (lf 319495) (lf 17249050873) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 1187847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341871) (lf 140202699612319)) (node (node (lf 5570207763) (lf 3309861) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 117657945423896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 61029808365607)) (node (node (lf 10330428900450345582600) (lf 3260747) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187603) (lf 139652339056726) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 68726792429613)) (node (node (lf 6375858207) (lf 3473779) (lf 6375858207) (lf 6375858207)) (lf 12416622761) (lf 52232641470487) (lf 1071986469257216176))) (node (node (node (lf 368645) (lf 3449251) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 14362402902) (lf 127005338427555) (lf 127005338427555)) (lf 17248542905) (lf 1859683)) (node (node (lf 46731190509587) (lf 3359023) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 1071984270166999238)) (node (node (lf 7969822190145161560200) (lf 3490133) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286629) (lf 136355146301546) (lf 33538930286629) (lf 33538930286629)) (lf 6375989323) (lf 16980484269)) (node (node (lf 10805829789) (lf 3441021) (lf 10805829789) (lf 10805829789)) (lf 11584825526706189451290) (lf 119311441764505) (lf 141303956185305)))) (node (node (node (node (lf 286727) (lf 140754468831420) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 10201636888) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 6241820701)) (node (node (lf 647175) (lf 3178773) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 12080783412) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 8634112179769926238370)) (node (node (lf 7822122132367603810436) (lf 3440955) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 59930565173291)) (node (node (lf 6241361947) (lf 3457381) (lf 6241361947) (lf 6241361947)) (lf 846777897163571348) (lf 14027448525) (lf 16040911023))) (node (node (node (lf 1089541) (lf 140754603065534) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 15301910628) (lf 95119098552483) (lf 95119098552483)) (lf 16980091061) (lf 1826911)) (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 15704662122) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 125909316706469)) (node (node (lf 963853893275631750) (lf 3342661) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879702701) (lf 125358553464916) (lf 11879702701) (lf 11879702701)) (lf 1053962173263995074) (lf 1071986469458690250)) (node (node (lf 14832607389) (lf 3309933) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 1531274456545656852) (lf 16040927409))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 10201653272) (lf 2751782947) (lf 2751782947)) (lf 12819325087) (lf 1004422578034032798)) (node (node (lf 82814444134824463330082835) (lf 3375401) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (lf 954875284410613892) (lf 13208364209366475784230)) (node (node (lf 119307280507029) (lf 3178833) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 16644784248) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 16980484331)) (node (node (lf 14966595743) (lf 3375481) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 1540278906820018198) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583015338118) (lf 15301927012) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12685090993) (lf 6778806307)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 98531217821735768159698950) (lf 1071984270166769830)) (node (node (lf 87421711769747) (lf 3424599) (lf 87421711769747) (lf 87421711769747)) (node (lf 93089501971846011145191444) (lf 139654620758136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449862223) (lf 1957999)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 119311374647448) (lf 140754200363224)))) (node (node (node (node (lf 548899) (lf 1153060608667254972) (lf 548899) (lf 548899)) (node (lf 24741763391523) (lf 12080685108) (lf 24741763391523) (lf 24741763391523)) (lf 11658617006051033448476) (lf 68725718556701)) (node (node (lf 9961593105864873607174) (lf 3211543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 1187912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 55531981545509)) (node (node (lf 1677910035) (lf 3162431) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 13355938164705535475754)) (node (node (lf 4093878293) (lf 3408231) (lf 4093878293) (lf 4093878293)) (lf 4228325415) (lf 5704933395) (lf 131407411994831))) (node (node (node (lf 565253) (lf 140203706269886) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 15704563818) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 8523604047)) (node (node (lf 1187977) (lf 3359011) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 16912621692) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 130307497435301)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 138552693194836) (lf 11879686313) (lf 11879686313)) (lf 7315497035) (lf 1071985919098699946)) (node (node (lf 2214846487) (lf 3244399) (lf 2214846487) (lf 2214846487)) (lf 3825541145) (lf 121510330671253) (lf 17248919761))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 12080701492) (lf 6912548903) (lf 6912548903)) (lf 140200551866543) (lf 6376104017)) (node (node (lf 10403111059) (lf 3506473) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 1026937276964839556) (lf 131407277777123)) (node (node (lf 119307817394325) (lf 3195219) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170899) (lf 128658162139236) (lf 12148170899) (lf 12148170899)) (lf 15906480325) (lf 130307900350669)) (node (node (lf 12819095703) (lf 3473785) (lf 12819095703) (lf 12819095703)) (lf 16711622809) (lf 119311441649815) (lf 1859763))) (node (node (node (lf 1286277) (lf 3195149) (lf 1286277) (lf 1286277)) (node (lf 31338833174537) (lf 15704580202) (lf 31338833174537) (lf 31338833174537)) (lf 17248526513) (lf 7181459523)) (node (node (lf 83418980840616371454885892) (lf 3506485) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906349229) (lf 14631206964) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 3178845) (lf 120407060603027) (lf 120407060603027)) (lf 11363464594523139899412) (lf 16040730831) (lf 69826438324303)) (node (node (lf 6644080675) (lf 3473791) (lf 6644080675) (lf 6644080675)) (lf 105015911276699) (lf 122610379350219) (lf 1153058409375531192)))) (node (node (node (node (lf 1597573) (lf 210015244632126) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 1089608) (lf 29140078370853) (lf 29140078370853)) (lf 12685107357) (lf 121510733455517)) (node (node (lf 1302663) (lf 3408153) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 14362484822) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 1603336999258325028)) (node (node (lf 5838659603) (lf 3350935) (lf 5838659603) (lf 5838659603)) (node (lf 16040452267) (lf 15301640264) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 131407546245347)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (lf 4228276247) (lf 1744981) (lf 140203773452495))) (node (node (node (lf 1613957) (lf 17249067257) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 16912523388) (lf 125906229469349) (lf 125906229469349)) (lf 4228341791) (lf 122610245099727)) (node (node (lf 1204243) (lf 3522851) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 98966247473176) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 1062975421309026468)) (node (node (lf 18143619751945) (lf 3490121) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (lf 6241755205) (lf 59930565189677)) (node (node (lf 4228112411) (lf 3482023) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 120960574849172) (lf 17248886961))) (node (node (node (lf 237585) (lf 3318163) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 1105992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819341489) (lf 193520355475536)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 117659019165736) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 131407143526599)) (node (node (lf 7969714099905612644488) (lf 3375445) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 16980484325)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 122060287959190) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 16912539772) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 855787295642878112) (lf 15772459235)) (node (node (lf 99516339626131) (lf 3424567) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 136351522422836) (lf 3288719399) (lf 3288719399)) (lf 40136939708425) (lf 16712016101)) (node (node (lf 120409073901723) (lf 3408225) (lf 120409073901723) (lf 120409073901723)) (lf 101716973740181) (lf 14966972615) (lf 13503516619794991923246)) (node (node (lf 87650737709102135901454371) (lf 1105925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221082) (lf 122060556427466) (lf 208915598770236))))) (node (node (node (node (node (lf 286725) (lf 141304224522429) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1089553) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 1810525)) (node (node (lf 647185) (lf 3293455) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 11274616849) (lf 92919941079177) (lf 92919941079177)) (lf 1153024871049330848) (lf 15504007331)) (node (node (lf 117110136316053) (lf 3309881) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 117660227125306) (lf 7449468971) (lf 7449468971)) (lf 1477220814650114056) (lf 1925227)) (node (node (lf 1286173) (lf 3375461) (lf 1286173) (lf 1286173)) (lf 101716973625493) (lf 5436465225) (lf 16040943791))) (node (node (node (lf 1597587) (lf 141304358756543) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1785861) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 995415378645057692)) (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 15435874321) (lf 58827831894059) (lf 58827831894059)) (lf 15235375299) (lf 128108474425509)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 17046683720) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 131407411962027)) (node (node (lf 14832378013) (lf 3178861) (lf 14832378013) (lf 14832378013)) (lf 1396146674166186006) (lf 1531274456545771588) (lf 16040960177))) (node (node (node (lf 581639) (lf 2105597) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 1105937) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 140202699579599)) (node (node (lf 1812127763) (lf 3211559) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 14630977560) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 61029808136231)) (node (node (lf 88520954929301) (lf 3293515) (lf 88520954929301) (lf 88520954929301)) (node (lf 483379) (lf 15302606948) (lf 483379) (lf 483379)) (lf 13758980293) (lf 13429720636300764741676)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 12416622745) (lf 47834326425623) (lf 1153052362329948336))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 1785863) (lf 783718705347707014) (lf 783718705347707014)) (lf 12819243169) (lf 6913040483)) (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 136350717116456) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 1071984270166999206)) (node (node (lf 1269787) (lf 3539285) (lf 1269787) (lf 1269787)) (node (lf 33538930286613) (lf 138554169589866) (lf 33538930286613) (lf 33538930286613)) (lf 7449731147) (lf 139104127590605)) (node (node (lf 10805829785) (lf 3473789) (lf 10805829785) (lf 10805829785)) (lf 11584834533905444192282) (lf 136903762043033) (lf 141303956185273)))) (node (node (node (node (lf 548871) (lf 140754468700348) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 11274616837) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 8389369933)) (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 12482723857) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 1876069)) (node (node (lf 7822230220957683957892) (lf 3522875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91277957943850287122169894) (lf 128655343566906) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829174317131) (lf 59930564976683)) (node (node (lf 2214830101) (lf 3506533) (lf 2214830101) (lf 2214830101)) (lf 828761849185206420) (lf 114912791199888) (lf 17114718415))) (node (node (node (lf 73733) (lf 140754602934462) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 15435874309) (lf 99517145063587) (lf 99517145063587)) (lf 16980091053) (lf 6376054863)) (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 16643981329) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530236715075) (lf 130307766132933)) (node (node (lf 963857191877664902) (lf 3162439) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11879702697) (lf 126458065109076) (lf 11879702697) (lf 11879702697)) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 8117414157133615939732) (lf 3342701) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825639465) (lf 121510599237829) (lf 17248936145))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 11274616839) (lf 56627600613411) (lf 56627600613411)) (lf 17114325179) (lf 1144036915530088606)) (node (node (lf 10134659219) (lf 3408169) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 136349643374616) (lf 3288703019) (lf 3288703019)) (lf 1026932878448541828) (lf 1612345298024710182)) (node (node (lf 119307817394327) (lf 3211601) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840787) (lf 16913219708) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 15906726093)) (node (node (lf 10671579287) (lf 3408249) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 1540282755446259734) (lf 811059))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 15435874311) (lf 1384489) (lf 1384489)) (lf 12685090977) (lf 7181492323)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 12080185396) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 1071983720075411622)) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 139654889193596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 69826438324327)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 1117012018962530456) (lf 140754200363192)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 12482723845) (lf 29139809902627) (lf 29139809902627)) (lf 11658900734477227884572) (lf 12839492372788570325020)) (node (node (lf 1302673) (lf 3227927) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 14227767313) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 59930162274341)) (node (node (lf 2080579607) (lf 3211583) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 14227767368) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 13355938164705535279146)) (node (node (lf 6241361941) (lf 3424615) (lf 6241361941) (lf 6241361941)) (lf 4228325399) (lf 5839151171) (lf 131407411994799))) (node (node (node (lf 1122437) (lf 141304359002361) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 16643981317) (lf 125906229436579) (lf 125906229436579)) (lf 9298010295745849426076) (lf 8523603999)) (node (node (lf 1319057) (lf 3391779) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 17046683665) (lf 129204227498147) (lf 129204227498147)) (lf 46734412161093) (lf 1062977070778040516)) (node (node (lf 13745439023113) (lf 3408201) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686313) (lf 139652204838996) (lf 11879686313) (lf 11879686313)) (lf 5436448837) (lf 1941613)) (node (node (lf 4228128799) (lf 3285391) (lf 4228128799) (lf 4228128799)) (lf 8120639529) (lf 120960776315076) (lf 17248919729))) (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 12482723847) (lf 3154436131) (lf 3154436131)) (lf 140200551866527) (lf 6376103969)) (node (node (lf 12013723795) (lf 3522857) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 102265856147496) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 128108608643271)) (node (node (lf 119309428007061) (lf 3227987) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (lf 15906611405) (lf 130307900350637)) (node (node (lf 14966579351) (lf 3506553) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 122609976533143) (lf 1851570))) (node (node (node (lf 1417349) (lf 3244301) (lf 1417349) (lf 1417349)) (node (lf 31338833158153) (lf 16643981319) (lf 31338833158153) (lf 31338833158153)) (lf 17248526497) (lf 7181459491)) (node (node (lf 86321931657363) (lf 3522869) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 963883583311200390) (lf 16712016103)) (node (node (lf 120409073885339) (lf 3277149) (lf 120409073885339) (lf 120409073885339)) (lf 11363464596172608667668) (lf 13893198023) (lf 69826438324271)) (node (node (lf 2886000675) (lf 3506559) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 122610379350171) (lf 2072701)))) (node (node (node (node (lf 1204359) (lf 210015244501054) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 14227767301) (lf 55528357437477) (lf 55528357437477)) (lf 16980091067) (lf 139103053766861)) (node (node (lf 1433735) (lf 3424537) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 1785873) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 13134568224772871192612)) (node (node (lf 5838725143) (lf 3547567) (lf 5838725143) (lf 5838725143)) (node (lf 12819226791) (lf 15435874376) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (lf 3422871575) (lf 51132995625029) (lf 140203773452463))) (node (node (node (lf 1105927) (lf 17249067257) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 17046683653) (lf 125906229502117) (lf 125906229502117)) (lf 8523341883) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3178789) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 102264782405656) (lf 129205167055019) (lf 129205167055019)) (lf 97926090784102505085681668) (lf 1062977070777794724)) (node (node (lf 10330428900450345598996) (lf 3539273) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 434227) (lf 128657222615126) (lf 434227) (lf 434227)) (lf 7315497029) (lf 68726792478797)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 66524279119897) (lf 990910679573102740) (lf 15638077617))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 14227767303) (lf 96218610196643) (lf 96218610196643)) (lf 12819341473) (lf 193520355475488)) (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 14631108648) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 131407143526567)) (node (node (lf 7969822190145161576596) (lf 3391829) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834789) (lf 136354877866086) (lf 33538661834789) (lf 33538661834789)) (lf 6376005711) (lf 15906676941)) (node (node (lf 2214846489) (lf 3375485) (lf 2214846489) (lf 2214846489)) (lf 11584834534455804051498) (lf 118761685827734) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 17046683655) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970829459632) (lf 15369789635)) (node (node (lf 117108525670547) (lf 3473719) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 138550545711156) (lf 4228259887) (lf 4228259887)) (lf 44535120453641) (lf 15638241449)) (node (node (lf 120409073868947) (lf 3440993) (lf 120409073868947) (lf 120409073868947)) (lf 103915996995749) (lf 16040714439) (lf 13503584176538449985582)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 122060556427418) (lf 208915598639164))))) (node (node (node (node (node (lf 548869) (lf 139104127525053) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1187973) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 6241820749)) (node (node (lf 253959) (lf 3326223) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 11275477032) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 15772442819)) (node (node (lf 117110136348821) (lf 3359035) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 14631256122) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154248) (lf 61030211084387)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (lf 103915996881045) (lf 5436448841) (lf 17114718439))) (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 1785989) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12685058221) (lf 1135028616763637916)) (node (node (lf 927837191354318982) (lf 3195163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 15436226662) (lf 58827831861283) (lf 58827831861283)) (lf 1017924579749298371) (lf 130307497681093)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (node (lf 1369121227842879504) (lf 117661971955796) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 12684861589) (lf 3195245) (lf 12684861589) (lf 12684861589)) (lf 1396149973103722518) (lf 1531274456545771540) (lf 17248936169))) (node (node (node (lf 1122439) (lf 2105593) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 1187975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732696719070832476190) (lf 140202699579551)) (node (node (lf 5570224147) (lf 3227943) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 125354526933016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 1612349146651181126)) (node (node (lf 84122774184073) (lf 3342667) (lf 84122774184073) (lf 84122774184073)) (node (lf 417827) (lf 15436824678) (lf 417827) (lf 417827)) (lf 14832738507) (lf 13429788191944845393964)) (node (node (lf 10805829783) (lf 3539315) (lf 10805829783) (lf 10805829783)) (lf 16711622837) (lf 1540282755446358086) (lf 1153052362061512880))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (node (lf 1035920284480454790) (lf 1785991) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 17248542897) (lf 7181475939)) (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (lf 98530627489893313900199942) (lf 8781695141208057757862)) (node (node (lf 10404224882845128286226) (lf 3359063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638464533) (lf 139653681234026) (lf 31339638464533) (lf 31339638464533)) (lf 6375989319) (lf 139104127590573)) (node (node (lf 10805813401) (lf 3506557) (lf 10805813401) (lf 10805813401)) (lf 105016045559987) (lf 136903762026649) (lf 141303956054201)))) (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 11275378728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 8389369885)) (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 12483436602) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 59930162520133)) (node (node (lf 7822230220957885309060) (lf 3178813) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 1486230763086635074) (lf 61030076801067)) (node (node (lf 4093911069) (lf 3539301) (lf 4093911069) (lf 4093911069)) (lf 846776247694688404) (lf 5839167571) (lf 17114718383))) (node (node (node (lf 172037) (lf 1153061708313116862) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 15436128358) (lf 125905424130211) (lf 125905424130211)) (lf 16980091037) (lf 8523604055)) (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 16644186232) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 130307766132901)) (node (node (lf 963857191810515078) (lf 3227975) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879702697) (lf 128657088397396) (lf 11879702697) (lf 11879702697)) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 1302559) (lf 3162479) (lf 1302559) (lf 1302559)) (lf 3825639449) (lf 121510599237781) (lf 17248919785))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 11275395112) (lf 3154452519) (lf 3154452519)) (lf 17114325167) (lf 1144036915530023070)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 138548666662936) (lf 3020251173) (lf 3020251173)) (lf 1026937276495052932) (lf 1612349146650951718)) (node (node (lf 119309428007063) (lf 3342673) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550840499) (lf 17047437438) (lf 12550840499) (lf 12550840499)) (lf 15906513101) (lf 15906726061)) (node (node (lf 12819095707) (lf 3424633) (lf 12819095707) (lf 12819095707)) (lf 12416524441) (lf 122610110881991) (lf 679987))) (node (node (node (lf 1417361) (lf 3211529) (lf 1417361) (lf 1417361)) (node (lf 31338833174565) (lf 15436144742) (lf 31338833174565) (lf 31338833174565)) (lf 17248526521) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 15638257893)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608782356) (lf 14027448519) (lf 61030076833871)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 136354006220952) (lf 140754200232120)))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 12685107381) (lf 121510733455565)) (node (node (lf 1433745) (lf 3277079) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 14228267092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570650179) (lf 1603340847750594628)) (node (node (lf 47830836387863) (lf 3277119) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 14362001480) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 13355929156955920744490)) (node (node (lf 6241624093) (lf 3457383) (lf 6241624093) (lf 6241624093)) (lf 3825524759) (lf 5839151123) (lf 140203773485263))) (node (node (node (lf 1220741) (lf 17249067261) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 16644087928) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 69825364418639)) (node (node (lf 1450129) (lf 3424547) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 17046839422) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 1062977070778040484)) (node (node (lf 18143619768329) (lf 3424585) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450157) (lf 14631485526) (lf 1450157) (lf 1450157)) (lf 6241787981) (lf 68726792478821)) (node (node (lf 6375612447) (lf 3309935) (lf 6375612447) (lf 6375612447)) (lf 8120639513) (lf 120960776315028) (lf 15906513073))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6912532515) (lf 12483354682) (lf 6912532515) (lf 6912532515)) (lf 1144019321196232862) (lf 6376005665)) (node (node (lf 12013756563) (lf 3162411) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 11274879016) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 128108608643239)) (node (node (lf 119307817394313) (lf 3277139) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550824083) (lf 138553766936676) (lf 12550824083) (lf 12550824083)) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 14966841503) (lf 3539321) (lf 14966841503) (lf 14966841503)) (lf 1116994424494424216) (lf 122060287959238) (lf 2039929))) (node (node (node (lf 1679493) (lf 3260685) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 16644104312) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248493745) (lf 106993846205060452603936802)) (node (node (lf 99516071190675) (lf 3359031) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 1035941177349128326) (lf 15638257833)) (node (node (lf 102815008776339) (lf 3318163) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447603) (lf 14966972619) (lf 69826438291535)) (node (node (lf 3422871587) (lf 3539327) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 121510733373595) (lf 68726792364093)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 14228168788) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 139103053766813)) (node (node (lf 1695879) (lf 3473689) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 1786001) (lf 1400875) (lf 1400875)) (lf 15235326147) (lf 1603340847750348836)) (node (node (lf 84023517438318590189256710) (lf 3359043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 15704342600) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 130307900334283)) (node (node (lf 14832345243) (lf 3391851) (lf 14832345243) (lf 14832345243)) (lf 4228177943) (lf 51132995624981) (lf 9372022478413690945710))) (node (node (node (lf 73735) (lf 2105599) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 17046741118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705583) (lf 122610245099679)) (node (node (lf 1812111379) (lf 3195173) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 10201137176) (lf 129205167022243) (lf 129205167022243)) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 10330428896601853558792) (lf 3162443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959857203) (lf 136353804124246) (lf 3959857203) (lf 3959857203)) (lf 7315628109) (lf 68726792478765)) (node (node (lf 4228112407) (lf 3391859) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 1761367) (lf 1153052362330144976))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 14228185172) (lf 127004935774371) (lf 127004935774371)) (lf 17248542909) (lf 193520355377184)) (node (node (lf 46730922074131) (lf 3309867) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 125355600674856) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 127008828350631)) (node (node (lf 7969822186296669536392) (lf 3424597) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834773) (lf 138553901154406) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 15906676909)) (node (node (lf 2214830105) (lf 3391869) (lf 2214830105) (lf 2214830105)) (lf 11584834534455804051482) (lf 122060220711062) (lf 25233924152))) (node (node (node (lf 918828892453732484) (lf 3211535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218145800) (lf 17046757502) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970829459616) (lf 15369789603)) (node (node (lf 117110136283283) (lf 3506487) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 139650057355316) (lf 7449485359) (lf 7449485359)) (lf 44535120437257) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3490145) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996995733) (lf 16040845519) (lf 16040943847)) (node (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 846779546229620890) (lf 999920078253801626) (lf 1711436585126035516))))) (node (node (node (node (node (lf 155655) (lf 140754468831452) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 10200743941) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 8389369941)) (node (node (lf 385031) (lf 3522835) (lf 385031) (lf 385031)) (node (lf 128104984289447) (lf 12080021521) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 15772442787)) (node (node (lf 6641530511650192507012) (lf 3391803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 1477224663142137864) (lf 61030211084331)) (node (node (lf 4093878299) (lf 3424613) (lf 4093878299) (lf 4093878299)) (lf 846777897163571364) (lf 12396576851988690042896) (lf 16040911055))) (node (node (node (lf 873787397950718084) (lf 140754603065566) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044227608580) (lf 15301640197) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 12685058205) (lf 1135028616360984732)) (node (node (lf 1187857) (lf 3244315) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 15704342545) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 130307497681061)) (node (node (lf 711652314142883974) (lf 3227973) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 14631469140) (lf 11879702701) (lf 11879702701)) (lf 1053962173398221003) (lf 129207851638955)) (node (node (lf 14832345237) (lf 3244397) (lf 14832345237) (lf 14832345237)) (lf 1396149972701069334) (lf 1531270608053633044) (lf 16040927441))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 10200743943) (lf 1368103) (lf 1368103)) (lf 12819325103) (lf 1144036915530088654)) (node (node (lf 5570256915) (lf 3309863) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 126454038577176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 1612349146651181094)) (node (node (lf 101715094462613) (lf 3457357) (lf 101715094462613) (lf 101715094462613)) (node (lf 417811) (lf 15705260138) (lf 417811) (lf 417811)) (lf 15906480331) (lf 15906726117)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 1540282755446358038) (lf 1153051262549885104))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 1035923583082487942) (lf 15301640199) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 17248542881) (lf 6778806339)) (node (node (lf 46731190542357) (lf 3309873) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 139649252048936) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 1044962122311188646)) (node (node (lf 1270031589472165906) (lf 3408215) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 33538661720085) (lf 138555109113976) (lf 33538661720085) (lf 33538661720085)) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 725166411895472272) (lf 3539325) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559963) (lf 136354006221012) (lf 136904835801273)))) (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 12080021509) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 68725718556749)) (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 589841) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 59930162520101)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 1486246156383649867) (lf 13355938164705535475786)) (node (node (lf 6241394717) (lf 3359079) (lf 6241394717) (lf 6241394717)) (lf 846777897163456660) (lf 5704933443) (lf 140203773485287))) (node (node (node (lf 303109) (lf 1153061708313116862) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 15704342533) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 6376054815)) (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 16912449553) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 128108474179749)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 1450159) (lf 136353669906516) (lf 1450159) (lf 1450159)) (lf 6241755211) (lf 1062978719843958954)) (node (node (lf 2214846491) (lf 3211631) (lf 2214846491) (lf 2214846491)) (lf 8120639541) (lf 119311307415701) (lf 15906709681))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 12080021511) (lf 56628003282983) (lf 56628003282983)) (lf 17114325151) (lf 1144036915261587614)) (node (node (lf 12013707411) (lf 3457321) (lf 12013707411) (lf 12013707411)) (node (lf 4094009387) (lf 139648178307096) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 13208364209366475784230)) (node (node (lf 88520954912905) (lf 3162451) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 126459138850916) (lf 12148170915) (lf 12148170915)) (lf 14832738501) (lf 139104127639781)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (lf 16711622825) (lf 122610110881943) (lf 203416228479026))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 15704342535) (lf 22542605918217) (lf 22542605918217)) (lf 12685025441) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 136904835916005)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (lf 11363446580124630417428) (lf 14966989007) (lf 61030076833839)) (node (node (lf 3422855203) (lf 3441023) (lf 3422855203) (lf 3422855203)) (lf 105015911276715) (lf 136354006204568) (lf 136904768684216)))) (node (node (node (node (lf 1335429) (lf 210015244632158) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 589829) (lf 55528894275619) (lf 55528894275619)) (lf 12685107373) (lf 139103053766869)) (node (node (lf 1695889) (lf 3375385) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 14362001425) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97322144410151951708749891) (lf 1603340847750594596)) (node (node (lf 5838675991) (lf 3309887) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 1785928) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 13355938164155175485482)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (lf 4228276263) (lf 12470386349580669698066) (lf 140203773485231))) (node (node (node (lf 1351813) (lf 17249067261) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 16912449541) (lf 125905692598437) (lf 125905692598437)) (lf 4228341807) (lf 69825364418591)) (node (node (lf 1712273) (lf 3457315) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 92369177608216) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 1044961022799544484)) (node (node (lf 31338296188951) (lf 3457353) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450153) (lf 125358687682646) (lf 1450153) (lf 1450153)) (lf 7315529805) (lf 59930565189709)) (node (node (lf 2080595991) (lf 3342703) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 118761551593620) (lf 17248886993))) (node (node (node (lf 756683911430455428) (lf 3293443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6912598055) (lf 589831) (lf 6912598055) (lf 6912598055)) (lf 12819341497) (lf 6241787937)) (node (node (lf 801725406134829203) (lf 3195179) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315267629) (lf 116559507521576) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 128108608413863)) (node (node (lf 6789122479188201341064) (lf 3342675) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 837768498751226002) (lf 139653278580836) (lf 837768498751226002) (lf 837768498751226002)) (lf 1695823) (lf 139104127639725)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 999917878962077846) (lf 3080313))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 16912449543) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248493729) (lf 15504023779)) (node (node (lf 117108257235091) (lf 3408183) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 128654940913716) (lf 3288719403) (lf 3288719403)) (lf 44535120453701) (lf 136904835915945)) (node (node (lf 120407194820755) (lf 3375457) (lf 120407194820755) (lf 120407194820755)) (lf 101716973740197) (lf 16040714443) (lf 69826438291503)) (node (node (lf 6644129827) (lf 57349) (lf 6644129827) (lf 6644129827)) (lf 855787295844221098) (lf 122610245001371) (lf 208915598770268)))) (node (node (node (node (lf 1597575) (lf 1720444884026638398) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 14362001413) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 139103053717709)) (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 15301640209) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 130307766132963)) (node (node (lf 87421443301523) (lf 3391811) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 16643981384) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 10805813397) (lf 3441003) (lf 10805813397) (lf 10805813397)) (lf 1396149973103820838) (lf 46734814781461) (lf 16040960233))) (node (node (node (lf 188423) (lf 17249050873) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 139271) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 140202699612367)) (node (node (lf 3422724115) (lf 3227941) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 116558433779736) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681115943859833552900) (lf 61029808365639)) (node (node (lf 10330428900450345598984) (lf 3195211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3557187619) (lf 138552827412566) (lf 3557187619) (lf 3557187619)) (lf 100344827939109294114947140) (lf 68726792429645)) (node (node (lf 6375596055) (lf 3424627) (lf 6375596055) (lf 6375596055)) (lf 11511308765289616048152) (lf 52232641470535) (lf 1153052362330144944))) (node (node (node (lf 237573) (lf 3416479) (lf 237573) (lf 237573)) (node (lf 127005338443943) (lf 14362001415) (lf 127005338443943) (lf 127005338443943)) (lf 12819308721) (lf 193520221159456)) (node (node (lf 29139004465171) (lf 3326251) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 126455112319016) (lf 11879686315) (lf 11879686315)) (lf 47834057990211) (lf 131407143297191)) (node (node (lf 7969822190145161576584) (lf 3473749) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 29140480991253) (lf 139653412798566) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 16980484301)) (node (node (lf 10625473221738958618640) (lf 3416479) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11584834534455803985946) (lf 136903762043093) (lf 25233924152))) (node (node (node (lf 253969) (lf 3244303) (lf 253969) (lf 253969)) (node (lf 10920724719606218129416) (lf 10200743953) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153025970829394080) (lf 15772475619)) (node (node (lf 99516339658901) (lf 3522871) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 12482838586) (lf 3154468903) (lf 3154468903)) (lf 1477224663142154308) (lf 16712016041)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (lf 99517816152213) (lf 8781650092566125297862) (lf 17114718443)) (node (node (lf 12013838499) (lf 139269) (lf 12013838499) (lf 12013838499)) (lf 855786745484361882) (lf 120960977551514) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2457811 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9403e40619932287c644843500c204dc0db8163021e00bc016802b073232fc5158ba9147610ec5098b81141e0dbc475885f119621146628cc784f6282a662c6f719870f3c3f54cc18c0e16a265fc43502c6017c4ff802f005a00044fb8ba9147610ec2208a1302ca2294426887d01221dd43188b81141e0dbc474886913d2205a5d4c1d91751322664c8c89143d32ee3c28828991304dc0878399146600bc0168cbb191132f630f8806997710d40b18cbb147610ec5c08a12997710d40ec81631753288c50089f90c7617ec30085dd03ae20c424f85450ae62ea42924cb9939632be4ef89dc9933287c64c8a3300c204dc0878cae996b177c3f74cb18bbe1fb2657ccaf141e32ac5058cb1145632d41cf87cb0f9a0f14018802f005a00ac13d88cb10be256c4c285a70d32286c51385df196f1bbc3f74cb5805e00ac64ec8f510d23272659c3c50fd532c6018802f005a00ac13d88c9119621a442f88f5131e256c1cf87cb0f9a1b2c2d384d31436177c2ed4caf805e00b419d836f073e32b65c788e899570f3c37f8c2a995316a4329881a994f112c5c04ca590be264264cc061026e3262651c6290bb1326664c8a0b194300bc0158c9f987a09ea628cc51119d3276464827a993718f42ee4c9997260ce43e5833b0686283c62dca130782105462d8a2704720e1a623cc4711e9325e19b8482905f28044fc882f0c861914052482f940227e42ee84f10dbe0294227882e992b1da43714c9398420daa648c5210c0123ce43388f2991f0f3c6394c8d8c8a1e340524c87990e256a645c7590f8d322661f8a0e990f217c642c9cb0fb531d6215807c987f1f744e589df11d60dba030c0611416091c09b81b7073630fc51986ff18e9320e4328960990321043f64c7f8b4e31f64c489b912bd31ee1b78c7992c231de4bf88f098eb04bc50089f900520f3c02a8c73866e0a62638c9df12b531be1e487ee98db0dbc34c8c6b978223ba61fc12f187d31a61e082390525319e3ef8c65903231864e48c5f93d627a261fca0b048e28044fc802f005a00a461f8c6114561f744e5885f11d60dbc50783c118c6289c11c8c5e98c7198c62d4c61806200ac50b87dd13a2218c49b850309a61b9c330867718b6289a61fca0b00be27fc00089f7187e1bd45158257186d317e02a829698bb304c4e44c5b806200bc34c8c5997ba1f7262bc63b0bb9315626d86c498a7198c34c4c3f987e285a628c9b913a1313e62389e8918b271c4624c4d98821faa030c11700c1312e1ed8c4990d2241261ecc3d119d311e4348c4593921f72621c837100d30a619e8851805e00b41b743698a0624e4468406180c204dc0db839b073a09441268c2910a228cc50b805f13fe00044fb8369186f024461b887c86d30c8c0ec802f005a306c498893310d2217c48288eb18860f6c1b48a13141e211420a83c50905310e19181d9005e00b42008845090631061e2836f141d24b637787e890a306dc09b824d04a2285c620800593fe00c4015800513ee024443f8851125a1f7c27489d30a0624e64328938988304dc61fcc1b126e30f64318c3b93a21f7a61cc74f101101861288060985f138c2e285690d89018603081b705fe30ba61bc84d114a059a61ac5c5103e30ce4b48c31939e27ba617c137022e30a2616c3c5185721143f54c2993fe00c4017802b000a27dc13f88d110ca24e450b8c1b0a060244274887f184f271c4964061836e017c000806102cd309626e850298471e143e24c218fba2f6e5ed88ea983700c40158c1a983f10a4241406185fe228c4248060983b1f7c519406191c601844ff83249837140c2ac850691b726cc46d4c19867a101c1b54c1786760eac128836f0d9630564748c1393d6263a608c4b70d31303e3318696981b131c2d7838d084e109403e4beb8a8a2faa605c5df0bb1302609883a0980f24f44eb8922980b1adc35a85510eba01f2601c6b70d6a15442644bf38af62fca600c79b0af602925ffc2bd0e612ff612e86f70dcd2fee3c380a497f31df43984bf78cca1cd43874bf593b6266e4f5899a97e70c7c0524bf19072209a5f7c683004d2fb60b9817b02f22fb401382b1056e01f428880a497db05cc0bc85150a3601f415680a497d7151c4034be987d617ea5f3c45308a202925f2c5a309a6129c2524be38d061f4a5f0c67d0fa52f7e3c58835104d2f764c28bdb93be272a5ecc11b02322f425ebc39f0d8e2f5647d8bd3937226525e8c25504ae2f3e5bd8012979b03642d24bcb86d62f2610786b8978f114c3228830978b03641b74bc382f617ea5e0c86313112efe08b83a0977b09441cf4bbb8b8e16945dccbb112c92ede42f88eb06d92ed633f87d29767168c5d8c86912b12e56009821f17292ebe30d807c975b0d4c1aa802697571cac39882f10a8e01f25d4c7970f2a02925d3c87d174b01a45d1c84d10e12e864238012973f1a14290872e973b1cc45cdc6850d0e009a5ccc0eb172f004c5cac069108e275c4374b938fba0e7c5c8c9c9171f27ac47a4b8d9066209a5c5c5c5171325945c3c8690eaf27243eb47558eae1d5403e4b858a3e2e0e31f85f897030d3420a83f896ff10ec40c4b7d8a3612925bdc0911096276443e4b7990fa02425bbc7f716eb21844f04b73937627ac4e44b71893a126c3944b6f820616da5b6c035019a06640be809300f9) (ReplayFast.packedGroup 6 0x126c2a184ce997b210c6dc8c750ebe32f26dcc80b101218846934db78cc619945ad877d16c136d63fd89db1b6721a44f48b7e9b63034c0934c75885a31d26d7c54d0a921aca6d6c78904c21b8a6d5cbeb0a4536a6413882b089e2fca6b7c4f11add369e2a784c89b4b009427786e10dce1e241314da38a9e133a6d0c7890f89367e023804b0bba29826cec06d00de02dc3b387c69b2f364c3b187651b2d366e33b86b69b33364c3b0875f1b2f2ebc03e8d95885a202a6c9c807101210ac5d74d91876e363e02781409b1b2d042ef8b32975f18745d74d8b8aee15ac3e24d8988520e226c3c5e10bb52fee3c48bfa80bf068c2a9805e9b0b0cdc23d4d8397ba1f5a482c3af12093606198829a9aff169c4ad8d7d90be35ee4e587d69af3206c6bbc9ef1aeb33c43eb4d73937224da6b8cc650fad35be3c386e09adb1ccc3594d6b8ed230726b4c4990b65359e12386ea9acb10ec68d4d63945e1cd45134d6198e2272a6afc661048e1b8a6aec3cb0fd9356e3fb8d5998be276a68ec5e30fdd33d65198cf51a393546434898f0d9534760008a071aa2287c1e887eb0fda34744af88631312343a68ec5e51a39355e3bf8bf09aa3000450385e31aa21fb26aac86913d2346a6a9c9eb1305354600083d1140d353e3168d1b1a9b30cc2e24969939e25a26a5c9eb12c9351660989829a1f1bcc37c8c408003045c0004d0d910226cc48a4ce184721bec35a4ccf8cd6331e26e86c4994319e43e94c5b82f6035a1b4c617101d0006000836914660eec482c02f005a233e19d8c3e905f19e43a386b4800b156c6874001821e0da45198a0f0226331c00088cf147600ac01683b5143e344c0a0812f0fb627244e8886910c624140028c5b086a3382002ca1f03b228044fc80291456285c002805514160f0419b86f509020a64226882e800b24dc60d8ca1049a001262dc1d9076a351462d8a0b192e100420a83dd1425233e5078cc7119d325e1e08c96919f00ac016836914660ed450f810f1a2605040ec87db13922744434886313d2233c49b8ccf1a1a206a667c02f005610d41ce843b1426105423f847d06460f046674cc7943e331c41e8a3a9a9300c40168cc09a8f0d3420a838698b70ed46a28a0b06721f2c1a18c5a9a8b09446504cc7941e00ac016836914660ed43ed89d310ca227c0a081d913a2218c49b88cf139221a44f4810f005e343440d8435073a10ec5098415198e350e1e0833708f13436018802b0c5219542ee84d31a192216048885d11090da608b83689a83101c1ee4d0b931e27ac4984cef8fa21caa654c17b0c0131065158d29144d0da61b4884507521fac37f8c40989b256c4ef897898830ec45054369943e21141b485df143631045008031005e00b401485a90c06181c51b880b100e1004214842d08561ccc507807d06e61d8c2d388ef144e1f2443189890d3531064ad896110be21944788ca90fd631341e28c409953232c017802b19de342a620c33b141d0da64228a1f021e32a451d8c41073a0da266fc6570a0d0da6018802f0056176c3f68a1709a60f3c505836904f532a6511863b0bb131066838a0f067600c4016802b19be310450d88e911d623c4434885f10ca27a444c89611952050269fc49909e934f619d836e9a7710844074d3982f60ffa69bc75b00f9234e214880a90cf219c4694d358e8e1f02699c775102d23364e788cc9a63317c4c14d2f9a4a1fea696cc7f1821000608b80009a5710a41c34d29806200bc6294d278ebe017a692cb7511d9348e33186c49a43137468fc6630d9534766658a1a9a3718b440d4d1999ee232a68bc57b0f8934563cc88269a1b140450b4c8d905232344154d058636029267fc86112f52ec65d889e880c31bcc3f44001943e0184016802b00020e4c1ce83991a0a343467f4d13913e21944e987da9a2318c432e8d0f8aba205a686c02f005a00ac0a08899113a217c43188eb119e3134685c27b0dfe282a684c90d0825341e1e287ec9a0b00b4015884519ff33fc5194ce593be23aa60ecc4f102d0006030802d0056000467283950736050444c889f10be219447589d3183a33bc626c02f005a3132620c02f005a31043f64cdf805e00b460586290fda0f1466f8a0e99cb00040308163021e33941d483b1076a282c5198d038dfe1faa680c93319ef277c4c24ce5805a00ac0a0889710d223d41cf833b0686283c5098ce5194e28ea02fc76100f9000603081b7005a00ac67b83950282225c44f886910ca27a44e98001147620ec60e400180be27fc00089f7103620643188307186d33de030810f005a00ac67b8a3b107628cc1da8cff8fb633f60a08cfb93a633e64bf889e99ef33941da8cf5908a28ca672c031005a00ac0a088971132227c434885f10ca23d44f4895b13a63392618cc31103133ce3b586ce99e321844e648a393ae228a677c6f30dfe28ac1288a0a99db21844e687d899d7206c2b4881899d3180c200880a99cf190c0524ce590360e7c3ed86290f9a28cc2d38c0b1435338e1a683f8914b27644524ce1905618ec5114061822e018266fc36f19bb33544744cdb8c5a33663ed8c611035335e2e28567102d33564348cd393d2206a668c3370901333e13a8a0a999700c40168cca999b131c03e4ccb8b1a169a664c8ef04f632fe43188ce993318e4644c51f0c012ea626085b2826f)) (q (ReplayFast.packedGroup 6 0x384c3648a85041e277410e821b042a2a647178527152a2a244ad8a8115522a4425b8e2d0c0610a471c452795022a645428aad151237c44e48869131e2a440278aa90cca392c29385af0b5a390c5588e4d096a12ac7224e438cca1cd43fb86950a7212ac7214527955219941c6852715621cd43fb86951c9f180c25385b88a4f2aa43328527094e16ac726c6951c931ccc4074527812e01bc2dc8e490c2e149a725c401085238a2724ca45140a1f441a78351004e129426984ef154a391e12886ca9c8b0ea45208a01014e16e406c87df13a6219444f81411c8a07745cb4e458752044409e4e438752290450080a71c8538be3648a851c262ab410a821b13ba26145548665148228040538e2f15621cd434a84a71c822a041de8e3d1522013c25a84ab1c8738843ef87f700d2274c301886f10ca16e4424889f01b2211c09e8111002539062f08e3d9522378454a4e2f8d922a1410e8a89042a086c4c2895b041e2aa45208a01014e38bc54085e115222a5425b8e311c7a03642d485a70c1238fe2c78591172d38f6214838e9c771f745c883a09c5f1b24542821d1512083c7178429071e16b471cc843101538be097821d1512083c2148e2e9c6f0d3c1a880269c63199439b84b90d2938be0358a05070e0e3c1a881089c5b199434a85a90b461cdc7184e138d922a1410e8a89042a086c4de898512b6083c55486651c2638b47178a990bc6177c5408a950d2a1ccc39a87371562387c30185a90b4638c62c78e229c5f2aa47178e31152938d609f8e3391ea27ac44b4e319552199434a87330e6a2ac47008e1e9c5f19942c688590b4e03641c54e2d955219943f287e70d2a38ae05b80b50e661f1a714cab11c4f1cd43fc4e139c262a42711ca411402029c06e80e7172d384e70c8693094e1b24542821d1512085410d89dd137a083c25b84b509562a541e28a990d16025c049806f00da01ac7098e23153a1d9c30b883f101616e4210837d01fa05f42ff852509461f4a709c68b15521994037806d1c2621643b38e1d070d38963798c229c47290450080a70b2a004c54e8847109221bc0348e211562185c70f4e218c1a1fda709c85907160e1c2d684011c26387e41f88069c3b10845468e1b86861f3a42cc3390f9d1b2610780b501621b245528859155a1bdc1e7829a9c33177c54884b7152930c61cf8c3111f121663648aa510b22aa44c286f50cca1a5405b80b50e661cd43e388431561212e4ec884a9c0b0ea47024e17879a17b25d3cba70121385620084789c271fe45584859841e1b2455280b501621bd414d83a90fbe272443489e910b1237e25b8a9090bb045c2e4485995521a2c6118ab50d26267433280b7016a216442e876910861f1242ec7110e1e205c40c8b7f059a07b418082a7091214b431888df0a1a21744a2485995521a4c4ee899d0cca1a2c50080b7016a029c037806d15621d9c3fb87f90c1a1f0429c82d90ed201a4388881916fe21dc0f68301054e216446e4c23816e02d4037806d0f0a308c708c7670f8138161d1833b1c09383e44480f09c17045c1d14e098c2e1922426c33b07411b261078aa90cca1b2470487e5155a1f5c4e48869131e27a47058a89042e087c41e8ab50ed6267452080a70d8e1b1454884d709b6205c40c83050382024443e884d11ae24fc21d82a71c1b1c5c38885310a19382e55483c11c13199405a80b105220a6c12387e1155a1f5c4e48869131e1b1c3b58e07907a2ad26fdc3c905351b2635e820f1552199405b80b50162025c04a86c90e661cd43e187c715621da43ce86ff155a201c6fd8291048e381a6fdcaad0cca0ea43ee89c910d2263c3628dfb1c03185c54e4dfd81ca0db26fdca9109ba2a642698dfb0bba05342f746c9930a083c55486650d1602d40588695152212dc54a86c9155a37f41d48291048e3804703c6c7170f2e1c4c74e01875202dc05a80b300de01b43b487c30ece0ebc60f8a889bfb2aa4332820f152212dc54a86c9155a12ac05a80b10fba272443488f5131e37f414882470d8e1b2c3b4876b0ede1db426e8e07156937f65548665041e2a4425b8a950d922ab43ee89d310ca227c4e48869131e23d4255868b016e02d4037806d1c021da43b5876f0eda1f0c55a87671bfa1b2c26e8e07953217845408829086a290450080a7073e0e940f7834702262f3a6fec76d1bfa10d41e083cd15122a0419d8e03074137f63b58dfd1569380636286c709ba13e426d8a990bc22a047018e011c0b0f045444e0394822804053811102262f42700c33b1482280405383a1027e04f40d980db17a11b2605b80b50162177c2f286ff15322a043e28295053613743b4824707520f243648a891bff265419d811710c623ec1d14dfd8ed220d44144c23816e02d441a8c229bf713746fcca991bef18ec54e4df58c5217ea6f9c86f00d137c61d487dc9bdf0ebc3ed4ded9bc22a426eec6291bb937ae6e787fa9bd32ddc4e64de7889611fa6f2c58d1bc703a42d24de1896e1a526efc3bb0fb537762fc8a9c974321245d04ddb886a3766200847e9baf13742e24dd58fae03a46e8cdd113a5374e4f28dd1990616926e7cced13c13736074836c9b971a546e4cb77130d371e3fb8dc59afa27726e1c4b70d2a31f42d14dc19032206c2b486331b7f02443bc888312ea26d26decc6b0d2d24f64eb893c9b77) (ReplayFast.packedGroup 6 0xf2c0b04ea3821e2a642c680b30162024c52285c712ca21a44e4812b1be337c40b04ea1821e2a6406c8e9f8b1a2eea74ecd4b13913a6e74289589d173a2c1b64e9984161f4a74bc0b7016a1dfc3a487c29d2b2aa433286c91cba38ac34b898310d2263c743868b016e02d441c8c230f8a2a943b486c51d2713745484e87956a2aa472e86c90cca1a2c05b80b50c5a38ac34b898310d227a474387c50ed23942743c0b7016a01bc036883f102e1d9c740c7690f8139763648aa90cca3a1c55a8e8115221a5c6a28e5c9d23181c2d14e878d922aa43328e91152230447434e91930621a43798a91154a39fc2c68e87952a3a1c54e4e8f8b1a168a746c7690d8932b665683a09d17352c4744e898ed2205a743c5e515022a4443186c90d162aa4049806f00da01ac50288391d0e1d9c30b85b91016132c24d849d004617fc3e983eb02f93a1e33280b7016a1f1c3e186ff0de61da45428aa5009e1374362898f10d224c44c185030d2e129c39a85b90c2e2ac2742c86912ca3a0e08b85c69d032aa405b80b5012e02543998e2b0fc21bcc3ce87c29cff137441c8aa90cca25944c785c50d8a18a4720c769104d38ae39a8e2b107e2ac2431c6c91552199406c88631502390454a8e7f0bc62a64548858d096e34b273fcaad15521b244318a811c822a543328a911ceb360c6084e4181b239045588665016e02d42f285e10b5a2ab454c87d71392272c434885f13d2261434b873318862ad431688170ed2395e42187c29ca70dcc200880e9c83199439a8e41152a17947368aac9c83181c3fb89e110c225744c38e791c822a62431c6c91cae218c73a8e53155939f61e487ea9cf316342d24e53955219943648ab100de01b43458767016e02d434b8983130e21a4430898f13d227843fb8607152a177c5488a991cf21f843e088391ca539ee0ed865c9cf301bc036868b0ece2aa433280b7016a36743e186f30ed239de6638aa49ceb2aa4739c6651cdb360c34b48639cda20dc4314e258fbe2f7434b48638d1604bc4318e6d1c4a202c2d685ee9ce31634737c7cf16e72dcc3ee4e2580d62814419880b0b5a0434084802100460d443e98e250d1139b67368a9c9cbb1bcc72e8aa49cdb2aa433286c9025e218c72b8e6f01b2025c049806f00d6281440586030b5a2a540848023019a1494300864f1cda2ab470c869b18fa16a2737ce6d10822ab2736cd831cae1b245548e6b8cca1a5a733c5250bf1395e55487351562210c72b4e598a4a180272bc8630e662aa439a8809156138a641a880890c72aa47148735156210a44318aad080203643648e569c53218c556840101b21b247148e5795120eec725cc2106e538a62008aa90cca1a5c4c3886113c238a2431c12f01b21b245548665012e01bc0358a051cae2a642ef8e19152a0434084837d0042008c06685251cb21a6c4c4886312be16a43018e4a9cb31a2c55480b7016a1ccc39a8ab1107e1f1c3798e669caf1004097868b016e02d40358a051cae3964399883f0f8e387c37985ad021a04241be8e698042008c733c6890fa5399629285fe9cb3100472b883f1cb1398e4c186969cc31e743e24e598d922aa43328e590d2e260c434898f152239843798aa49cc3137436586ff1cbf09445424e598d922aa433286971312218c4778e590fd5397626e8e5b8ed61b1272cc40101b20ea41c083731511395e3648aa90cca2ac439a8e271cab278443089870d2d394e3b48ab51ca318b440b4e1d90d226ec70d4d7d96ea389a364cd7d155a1b241e783c5150a087454446c99afa2ab4615820f1afa2ab470e8a85043a2a2434580b5016601bc03687e1090610a43b386f30d91393e08b8a809c9b0d0c1d046c99afa2ab43f08a850d92217c4c88aa90cca02dc05a8aa50f8638be3b48e2d84a21b1a70ec0b501621bfc14d4b7596ea261a6becd7d0d91384e26e86ca9c1f10d421d847f10cb106c54648598ed61b1a364caa90cca26144ee86c9150a08745448e1d1c5a2164200838108522ac439a86951c9e1ffa42cc6c9150a38b410e8a8910b20f0c54048599c262ab429386c9150a38b41d487dd13a6219444f89c910d223d470e8599043a2a2410a89bd041e2aa43328a41140239341c6833910b2164c2ca81170746004c717826f108e04fc424818b1c1d39367098aad0a4e1b245428e2d07521f744e98865113e036408b8e2e9c8b12d434a49738b262e8242ac53500d221d442a89730c2538e631485f89c5f0ea409e804f152138b670e8e13155a149c2de86c9150a0874544820f1c5a2a041de87dd1392274c434886511ea227c7178387071e0ce406c8117074609bc09e4e2f88021b24542821d15122774714c4291c5138b605980b101262914081838b02ae0d440964e299c522aa270ec5270d922a1410e8a89137a26141078aa90cca2a542c688591c3a38e41c34e1d9552256c4de86c9150a086c10a821d1512149c4c28a950cca163442c820f012e01bc0358a051c5e2ac470e8a811c5a180c722838d0212008c06685251c9717fc54e4e2d9c6238b42d284b11c45391655489850d922a1410e8a891c7338bc2148ab09c5f2a543328e449c3b054c70e838c8a4f1b24542821d15122a6471783c3153238bc70986c9150a085410d821d13ba26141078aa90cca149c54a8e391562391639a8dec9c87181c3fb4e39930a))) (q (q (ReplayFast.packedGroup 6 0x21a421a844b11ea3b667268a8c90c32ac405b80b5016601b40358a891dfa209422587c50f862a342198733080e120c3ff89e11dc621845568987079e1f9c76c8a849dfb2a2419d8ab1016a02cc240847f075210043fd89db1dc621a455688f5079e0f444148a8515021e1408b8aa504a20e8a777caa90efe1f0a771c3a91b9d38263c2877f154a19ac554412b93d204ac04b80931c113b4e4f48ed1812e024c32749e982563bbc76889e919622ab24f4ceef1bee3b4c5588ab5025618a43018eed13d13b467778df71da62ac455a812b0c52180c1d48ed113d22ab2622c0b7016a3b8a4f4c0b50166311443489e9103610d423f84011bd53b462ef87e91da2176c2698ef31df71be45504ef39df63bcc74d4efb93de21844c986ff0de62a145528ef98cc6391a768c5df0fd21be41e88ed09def304c4ed4ef5812629140a380cb024d3bce19d83a9016a02cc40d843508fe0f3c2008a850ff608744f388f306d53bbe777884515593bc65c08a8c9ddf37dc04b80930c9a17cc2f88ed315622ad409586290c063bb4777846108da1f6404a806d1392272c434885f13d2277440b881b0fee1da421d8733151a0fe41fd87d106a61ca41604eef82563bb46fb8ed315622ad431486030fb602d405989c9139621a442f89e913ba206c3fd8e15886a3852776c0b301620ea41d783b515122a04775c5e11dd3040c0b04ee7816a02cc2408483086a100440d8ee59ab21fea771c7c70f8a1ccc3b48ee18fee3b7e6ac88169dbb37a43ec4edb9aee205a76cc0b7016a1fa437987c30df22a94399884915413b5e32d87fb1dab32bc4bc4ed38256025c04986170c993b460498a4500de281409380230196132c2db4ecf86760daa766c43510513a362698e8c92b703644ad4ecb8ed220a26a9c0fd0719256e25385b69093087460745279aa623d2095c06f00d604ac293863b0c45149e2f5812b152a18a4037806b156a188c2f885f30a4e21243a480b7016a256c3e187690efa2a9440b89e910d2260c4e487d7155a1bfc37c880915222a145508429096e198c544821d0d313b2639183fe99a7178c6ae495b90921d2404a806d10061e9441f872d0e522ab410587d10fae0afc4e483f910d210d466948498e9202dc05a88430f8d149e5548ab50c06290450080a70a4e205c40d876906121dc43b58aa51d8a2ab43eb89cb139a217c430895b130a25ec32d81b3012221ec424886f1d8e1bb45508a910cca38c425b8c111bc216a416d818b00d13b1e05b80b50f8a20043e04ec5816e02d441f8c8b8de61f12293c0b7016a27a44f6886910be260c4e487d7155a20fc2938aa10df2322a293c703016e02d404b80950cca149c3798a910f3a12dc76187c28a4f199438185bd1c561fa42938e190d353b0e39986949d8333fc3eb4ebf81d20dba75ec6631c593aee12887cf0d8e329665289bc9d7327bc75bc9cf11f1386e4f78dd1939e264a5f2c21d06d631ac6084bbb9ba21f724ddc67f0e51211e05a80b30752307a2f5c06f00d6189a095c0970126193c037806b0c4e024c04b86490be22a5454c8bbb0c52180c5228a0502561f4475b8aad0bd63ae44238351004e04b44dd87db016a02cc05883a902ae0df441b8482908f2a240978aad0fa218a43018a45140a0ebc3ed89bb175a211a4ddc58d1392272c434885f12ca256c5f285c4908f2ab454483af0b1a18a4301809500da2a3415f87db1392211c434898f1376386c554872f0e9e2a8439887690f1e2a9433182550d8d386e3398e1a9d732eec2f5812f152a2ab454c86290c0607a41a78a89075e1f6c423ca890b1a290450080a71392272c4e6886910be21844b2895b12f6171c2e285a31cf202ec08d848701d6004c42388491156077c32d4eb7952a02cc0588093148a01ac5028eb11d6e00841a7810b025a055c2f44eb790661fac54c86030df22a8472e8eb70f1e3abc5524eb78fa2025403688290e620fbc15f4eb187a217a2754c06d140a07fc11e4b7392da25fc47e412b8fa6198404980970c9217cc54a8a991776163431480b50166291450288371d522a94758867b0cfa009c0958aad0bd63ad42408483089610a45468a891c360ebc5b94eb582a6053406b412b95322a542c68093148a01ac5028eb507a20f14095810d01ad3ad641b80b50166120424187eb086a112c21486fd151a2a24542825107560cf4759ce1b073e26f44ef88f69d632a9454a8a990c52180c5508eaf97722a42756c86913761f3a755c02100461a22754c8370fa6198454a8a990b1a2ed433b8bef1542218c06b810f18461b44414844b151a171c70d8e9f92ce277c4de4bb98b1a137425b85c51772168a5f7ca45140a1a045f74e8582be2a025ddca9515323a7c5568bbb0b1a18a43018ea915020ed43ed8e8513913aa605980b102be05641d48ea781b21f6c6b08e789d4b1f6c32d8cff99fe273274fc097012601bc0358e9f0c9e20cc3134e9f9d3e1fb2751c4010ff53a8620a84549d3f2a6454a86290c063a7c1e88a809d3f0f146f88a889d370f145444df18b1a03a474d8e789777043c54a8a990b1a18a430180b301623a845448bbb155a171c74f896501b203a44348a81139237c25ddca950c0618a47508a89021e2a642c68ea3150203a45dd4ea3816602c40498a45025a032c1e881609d4302cc0588093148a3a847518aad0256) (ReplayFast.packedGroup 6 0x185c5d68a949db33dac4f84bad8126291404b806f10823c543f68a8907a20f3c54081271b622a140748f6d0fa6198433c867f15422a9447cc21d182d17ae2f58801155a2a64035806f0bbe189a2f5cab115322004556812b00da01ac30185d9021e17ac76c8a891e9a2eb454684330ffa27844e788f91eee2ad47be84351eff20ec4154f7d86760e841d48f7b90761fb27bbca8d0ffa27844e788f9067602d405980950126204c21d845507420ea423c4bad953a04ac54c85d90baa02d40598a05148a2eb424f84990c0216dc1f583f11dea11e27a6ca9d02562a642ec85eb0baa291404b8f4d02421f4c5f784a109e93d8642280609e9b17640498a05148a025c0378127019616dc2ec80230fa63db433c84ca9db320045568dc1908a341a49ac9cf1269200654c88011db22ad455886031b823d343ec8f03816e02d405989cb139a277c4e789dd13de1fdc3fd873308021f0c3b48819086a11fa763c0b7016a1ccc3e187c70efa1bb47b08aa89b832ac4035806f1e9a3c0c3138ed9156a1f6c30189cb139a27244ef89cf13d627744f788f50fee37047638a8c9b831ccc35e8a41016e02d4053843b06862dfc1cf8769060e1f046e086ed1ec31cd45504ec78e662a7404a806d140a29147b08aa10e6a3cbc55487a50cfe3b1a780c4351e013d865028a450cee1bb43e986b3098a2eb2781cf4d1db22ad45588a9d025628145228603154a3d8421a843b151a1f644e589d1139a277c4dc89cf13ba26544bd87f70ff61ccc2008f7b15423df47bb86610cd61f4c7818aa89efb02540368a05148a1da43b58aa90cf23b1a7bdc2dd080210ec5468441088610d452080a71402198c39f8f770eea2054048887d13b221c40348f79831a196a7bbc0b5016611e436386c504a2134c54285dd079a3d127bac66b0ed638b27b0cf61021e2a9476c8ab515622a74095809500da281452280970c0617743ed89cb139a277c4e784f513ba27bc25087f710321ccc3b4876b1d8e2aa27b0caa51db22ad45588a9d012a01b40358a05148a01bc30186271dda1f644e589cd1392277c4e789eb13ba27bc47a87f70ff620641d283a10e6610043b4876b04a20ce419d8aa9150a2a241e08ec7071203f45cd4f2181fa0e2260fc0b50166307a400ca9d15323b6455a812b016a02cc40085d50bba043c7b08f211eea307e1d483af1512210c60f4f758d7a2904053809700de1f6c4e689c9139e27ac4f788f510320e941d08769060e091c1a18dc10dd62a343818f0517dd3c8676c8ab5025620042ea85dd1ec2210c5528ab51e7235c247fc91b11fd200676c86d9153a2ad40958095012e20043b4879d0e922a942698a45012e1f5c4e889cd1372273c4ca89ef0d8a19845bf87d309ea21845464801954a134c3eb89d11372265479088010eb23ce46918aa09e4302dc05a8e569d8f1f4c394872b0a42082479046d9953a04ac04a806d140a291404b806f09de1b643e98bad1eba180429287490efa1cac10482be8db31b4c36c8ec69ed72f4c3624ed982563dac41a8f41104e2a947048ed89ee7128c2924ed9904e1da442387dd13a227244dc89eb132a23d43628ed909a63dc608785dc9ed72a74095809300d6291404b806f0c4e1f5c4e889b9132a3dac3b487851c121dfc55286c509a617542ee85e11edf049c7b6c02301a239627b5c12b1ed320f44134f678e4e0ffa7b2c7d1153a02540368a05148a10d47b28ab508762a3420d83f907ee05ec1058b9b05813d9621a812b1ec720dc4154f61886a02d4059843b151a106c23c814d1e893d7e11c82909ebb024c0358f5b81aa05f27acc0e90b513d5e3c788269eab1da43954f539e9e2a227a8c4b70b513d3e5028a451c6e1f4a7a6c06b00de3bb43134f4b9b621f4a7a4c3cd08f13a161d483b51d093d1e21a88189e8b024c52281271b623d0e06883f89db320dc4158847086a112c76c4eff9dfe0dba7a0c8350f0a209a79fc5c50d8a3cf65e9896a9e77318440b4f39816e02d43b4876b0f861d245544f238dfe3c8a79bc0b7016a1da43e18ec50e923cd6552876b1551383e05a80b31c1d3cce70d88169e6305645404f2f816e02d439987350f821df45544f2d84ba1b8a795c251009e09ea794c76910313c9e1a68ca09e4b3a743ef4f239cbe1b1a790cbad057d35863eb8d610b453c7e1a887d29e3b1d6405b80b5107e3c6e37c87c698ef19dc11c86f10d6d25864b08c7706d93c6626e8d229e2f2dcc1d04f15816a02cc1e28c1e9e272e3c4ac439d873a1b32788c3a117b20e7a423c3af108e2a2243fc87f012139de3b487851c1239da787c4dd0b913c3637686b296f7004c1268b7a9e171bec5424f098ed21f0a783c9d30cbe25f64bf897c9e0b008c0bd8e589e0721845d64bf597ea1c42780c10f074121862908b9f07ea180242fc85f0e66218277fc21d15093bf605980b1079617947744d2f9a5e0daa434c96510d2276c3fd49e9878a27a2769c3a907a2393c1d049e9816a02cc23c882309051ff620387fa82573b4c41e860313d22a64769812b0ff93b8e3eb87331bd1263e42f886193ba1fda3fecab1016e02d405988611dc61204241882508021f143e187330ffa276c4ee886910be263c4e587d7155a1bcc37c86ff154a2a845428a9104a23482771c0b501660ea41e283c3155a2a0477181170ff61f6c20089c908fe)) (q (ReplayFast.packedGroup 6 0x5ec14e85f90c5218e440d80a50882110c15d82b701222cb4013887d0cca12144ec8715127e1432822c67f0dd5410e072840f06d941062208ba69a1b4104317862b1a19410632e85cb03b61364686503f83260db281ece830f9a0e8a81dc1fd07ed21de034897510ed40e63e48694a06f17bc2ec454d8f7e15343e250359fde2bb2819c1c9090140c619d8117075a0e8c5b985caa05f32bc4b3502d869a1f4a815c60b0fed40a637e87eea04f19843e950259ee20e8a811c4910d8940863318b289fdb3fb440b484b9096004a5d1c06917462392677ccef07ed407e03484bb10e6249e4e38926a03b0bec17c839ea037100406c836ca033276449250178836202280ac3550fa5404e0668199021540460fe8242a01f081410183f6a01b1f4433c867d20170b041fb500998663a0a803cd590ff14016200900393be27743fc500185c20fda7ffc78f10613ff612383a29ff7095433786c69a1b024468684449ff320a4415857d0c8a2f9c195847b090210640f34ff78ed6205a7fac2bd07ed3fce1fc8fe908f13fc61a683f69fdf08e46a34f4386aa3d0a7f6c6290ba93fae31d88309fd3070c0cb81e69fcf076432e4fdf9fbe1b127f2cd4715d93f8e37e87ea9fc310043fc4fdf8f9217227eec9ef102d3f6e289851d00fa009c20c816f07f13f661ff83f703362eaa7ebc41508f134de3ae8d369257275c4954fd58d2e1a7433384ba9fa70d0c21d83dc9fa3185c4058fcf8bf617e4178819b17d601f27e6c1d103aa302a7e4c4dd1f921f5a7e5c875136622bc43789d710f627bc40d8817061225ec22180911a22159c0ef83b5022e1f6c7e4ce9d0b953de64f0897b0c1a3de43fd4fc7888618dc40d4fc589e615b42bd87c09f87188430f807c9f831f6462e86ca9f7b0e2c1c381a50211300e6018fb780721ada6e1c54d0b15367e3318dc29313367c5328988991b1bfc73e49899f6e262441c8fbd191926f64de87ce9f7b11347de4fbf89ee19627dec9891f6e113c0524fb1845a1ad2680cd010a05367e7db8989107216f431d882b104e355c6cf878d014a07340e885fb0c02177430d8fb09a0b01246824fbb8f1a3ee622888289f6f190c5ef4fb5896e2c5a7d9c035007216da7d8c49f0a493ebe53280a49f5b1be435d4fab87562f927d4c6ff19853e9e2ef85b49f4b152c4034f2b8a961f0a4c4c8390b7a02d405b85eb1e3a3a5c621880b15421ccc2008fa5151a262476287c5154a1bfc5428f1515120cf41d58fa093131ccc554866510721e143cf8aa50fd61fa41d485e31c321b245408a910d3626144c489df1372232c4778e7715120f247958a849f4b20e42de85eb1f47106c4054be7814a2f9c322882a9f4308747c888489f3f29d40524f9d90563e6e0e885dc9f33198c3328b589f2f066c2ff4f959a3209ea652c4dd0f9e32943624f9393ae21ea7c8cc6b06d53e3e24d85249f1b1b146a286949f1700d40d28d269d3f1f3c74f85c49f1300d401c85b89f07371c5564eaf954a3abc55a8ef382563b9e3c28f689d5f39fc55886d9155a2a842f580a71402180c31687d7139627344ef89cf13ba25ec4f787fb0fee196432d8e511a36063416e87350e7e001418480690ef221bc4d6c9d7135939fe55085eb153a185c54a858d0db22ab430188df1ac139de19e836a908f20dc4234c458b4631f434c4bb387e205f25bbcf3d0b89264e5ea839e8db3264c41f86d91d2e2dda36cca9d1326185c54a8f1d154217ac36c8aa50c062ad43168eae96ef2a744c98617152a3c7455085eb0b1a1b645528603152212dc5d98e7e93272ac42f5812b0c063bcc54889930fce1f8437c8aa11d2a355c55a862d1dcd264e5588993156a21146224993956202dc05a883917e21f1c3998b77132639da779c6d90bd604ac3018ef30df23e0c55a8f8790721fa27c1c603025617ac36c8ef30df22a9455880b7016a3e0c7c2c8450f8d3e0e399874715521dac6ad8e509de72ac45508aa50cc62a4426e8ef30d8a26444c989df139e27744f78e51156a2fc43bf8f8195523df639a87f69de72a8455280b7016a1da45f88ab5108a18b43e28ee7152213747794f7784a21b327b7c7e709053dae3f48f4d9d621faa71bca05148a38da36cc6f30db219fc54e85eb02561f4c7a6867f0b7a291404b84f31ecb1df43704f4d8cfe14843008f5d07ea2fe269ac0b7016a1df469a4f4b8f1e2fc24aec9cf12b93c4e1fa87d28db31bcc36c4e5d98fa1a5236cc6d9175b21143f446d98bd61b644228bad1cb9261e4e789869cbb02dc05a87c50f0a2ad42f58ab10c0631163168c44975b17ac36c8f1d18463a1c550480186721f4a36cc6ef1cba2a822f5c12b0126291454c8801155a2eb42f186d90bba3d2c54c812b10022ab454e86d9175a3d340958a9d153217ac4008aad0db217743e88661021e2eb454885e31502185c54a8a05148a180c5cd867901962a8470c8f651ed630441078f6f15120cec07483ad07423c4c2d44f6f8bd63db6214838c9ed7260c4c489eb137223d44af85a90b4603a43e68a8907420ea46c44f4d8bba178c0498a45012e01bc7b746d9953217ac52280971e9a128436c4f4d953a04ac3e98f4d0c023d741f883eb10022ab42f580b5016620fc23f4f4d953217ac5228097093e1b6636c84f49137273c44d4bad82562a7454c8801155a17ac2ea84d30bb2) (q (ReplayFast.packedGroup 6 0x273c4f78d1b164a17742ea81210bdd336e27886ea973b336c1d483cf165e1f6c4e689cf13de2e72828c74910112e76437844b166610d45ce88189fcb106c02f848299b721bc2258b33086a3f945ce8cdaa06b07942414b9d965e2cac437844b1666297454a8447089202943b4876b165a35dc21a8a5d143a346c5ce8b249fcb26146814d0d8afa15bc3e249dd8f7e15c43e3498590de112c5998435108a2774594898519b720644f789cf139a1f5c59749dd90de112c59990350dea21145978a5d152a111c22480a5086a19dc6868d6f19b62c924c2c86f08962ccc4218b31206a1bd454a8a5d089211844228b2f088e029421a89851ade2c946bb8d1a930b21bc2258b331526286c52d86610cfe2cb43b987350fae272c4e689df139e26144ee89ef0d2e3fcc10788711fc9413e1238b92a09b147c2fc50498a3e19fc3c88728a06b21bc4228b2f1656112c5998a5d152a111c22480a5086a28743eb89cd139e27bc40c8d1b0ed21dac5928b2d173b2c9c28f8c9907e605ec5ce5003875a2efa4d0c9b91341227e44f87da9ffb110440c4ff9846e0a6a7efcc4f1ca13e4e49e850c9d971c7c2ff4d0d87520ebc81a48ed939e23b24cec9df1339339e0cb847c90fb18b48184871a0961dc4048887d13b221c4824873d0e7601a2475c7510e52150c359489fa006272a43dc1cf07f121be43d8a95143a0cdc673833719562cbc58988eb079a2afc1e08aed075221bc44f4ce79662106c23f805f9012017c4054be78e961d3403e4b9b8eaa20224cac1930ff52496278857e91d732ac597889f10f62c4c5498a1b14b62a5450e87d7139627344ef89cf13ba23ac4bd89ef066e11ec2408401082a106c20c841703b22bb4598807d06760ebc492836b0ff214ac16d8ff320962064688904092cb3e4c04848f585ca0b0244fccab165e2c4c5998b9b079a2afc1e08aed1bbe274c4bf889f139227ac4b288f5139a273c4bd89d1137226544e589df11d60ea443d833b1d96297454a8a1d00aa0f5c5498a5b066e2f9c592811707420e8c18282471a1a339c200836b041e0a5437a8b2b1f9713747ef4ce788fe0764415813f0c5213ec2e54be790563eec3218be6973732ac5978b9b15da0ebc3ec89cd139e25ec4e889b9132a21ec5898a5d152a361420d8b311f961ccc19b848103b2339c5928ff90ed21dfc3c28b2d199e2caa7fcc82d0f8618a47f0c5810cb9339e19b84811ff2078c4158fbb19cd3f2e6558b2f17362bb41d787d91396277c4ee887b066e3f8423d4b9b90f610546c249378ed218a4416487b99562cbc5898337107a210c5998b3117360ea41e683c1157e2bb4437c86f0fae272c4ef89dd20960cec4e689cf13de3fcc4e489eb11ea25ec4e889b9126e23ac1358a931436296c43d8819102e1104318809110fa276443888bd209a41443fd840d00d214dc29d865f0a0e04d409c83a306de07ac111487b86761f5c4e689cf13de3fcc4e489eb11ea25ec4e889b9126e272c4ef88eb13ba249443d86310aba159c32c85050fea04e41b6487b8676411c3b4873320962a4c50d8a5b012221f444189d912ea21c44da904d20a22ca43fd86fb081a1f0403485810a761cec32c84ff0ef22054361839e90df1f5c4e689cf13de3fcc4e589df13ba2a4c50d8a5b209221bc4eb887b1f96206440b84410c6202427e5ca1b15261f5c4e589df13ba412443789d710f61fdc19d89cd139e27bc7f989c913d623d44e889b9126e296c3b48925208e195c04887750ace1dc45958505165a1bd433f81351ffa1b8a5cdccab165e210c5988b130fae27344e789ef1396277c47589dd107a2ccc19b8a931436296c5cd8b251ca218b47bc8fcb209e2bb419d83af124a41240ec90511d4611e2827c83d1666210c5988cab165e2c4c3eb89cd139e27bc5cd8b251a3611045498a5b0c5a3de47e58e511fe625ec4e589df13ba261450d84151a863fbc0ec8b291a22197482680910b0a1fe4441806912ea0b644da8c0f0d2e19943bc4b9b99562cbc41e8b3310862cc43eb89cd139e27bc7f9897b1396277c4ce88eb13ba0cdc5498a1b14b6413c40c8817088218c4048887d13b221c45cd8aed06760ebc825904920a21fec2068069080214dc23c81d90cbd414630587f500d22fb616d836a97370cdc52e8a95082a0d346a18fef17362e041fb8b290632070c5f68735014a1e04596504f99562cbc41e8b3310862cc458987d7139a273c4f78ff3139227ac47a897b13a226e449b89cb13be267447589dd066e2a4c50d8a5b0ed22e6c576833b075e411c825892503b211e420087f90ff60db41b5860b0cae0b6c034886f10ea275c4d9887b115e02440ef856702721412492c7d71396277c4ee904b139227ac47a833b075e411c3b489cd139e27bc7f9897b13a226e449b88eb04d62a4c50d8a5b1a22024443e887b13b2275c438892510d64124399904d16521bec3e085810cba197c40a860b0fea12fc1d0836d0266014225fc5050a0e121c25f504d8e7e1d04034504b8c1a103c3fd50498ff21fdc207840d0c1601a2823c309060e0e7a7f9c4431fb718cc40d4b9b866e297454a8a1d082a0d346a18fef03b22ca46888bed0e661cd45968cef1fe62e0415a82bd0576078c0528fdb0e522e6c066838897db0d3420a8a5d1526296c54a8a1d0fee180c3058b271fe62e041fb81e317da) (ReplayFast.packedGroup 6 0x432648d89eca18f0cf41b78e7701d6038c2008403109e202c4398603217543160ef885b115d430e8568b4d15b62cd41d5858d043a2a6c5318a23217e43064f6906ea17f0cf46388ce512360dbc73b86670cd203ac0718403174237cc85ec605217712e42d150b98cc6246a85bc8ab03bd42d632d8d110c0a2e9a859ccf121631f64857c3b3075e2b42856cb4d215718b459a50a986860e7a853c2af0e5942963218645003d428e84284a10bb53f6615e8fd8a14332e4713509f820a109c1c4509d822e172a84dc3b507662ada84cc3bd009e09fa84bc0970126193284ac1c903cd424e69b807d098e1ae2848c2610dd5423e15e8be70e5542365f38728a117028c2ba90898e62277c15f508780ea01c43128f88a10b012c02385daa10741bc55d48598cd6216283ed07d21032d9439a8b56a0ff073c0be507d96ca41cc5ab507b90c62a8283ccf9920ef1cd434a5075937225d4839c6650d2941c604f864c9f6f00dc7db506f8876206a77ccb5715ce3be45af506d813e193a835c037006a0e2a834c6870c970d3c3e946478c9602843235067813a026432750658f4a1eb439450638d0a1f4a830c1d30259417e34086e0a0bb0d3c3e98201070d416e1c4838f069e08fa02bc0b100ad416602b8160a0af05f42ff5055802a005c1ab5053822e2b0a808c0250412148c3984da58b6e069c2d94a49825618545244a7d85be1caa522c02106a2291253cca4d14eb34943fc4a7180f205f2536c037006a0e3a534c04b00921baa532c66304a2298648d86cb14bb170c1d14a598e56295635c89d983fa2762528c6790e561ad410489d8949b087460c4a498be218644ef807c948b03f4521c38b07120bb411f4a39836225924fec5210a3217c44fcc4cb0b6527ae29084a493bf1ca4172873093b30b8411e49d78436303a4e7c6811b49271e36c8e1e804f288401349c3943a270a4e0ca39138126fe51a89be937b28f44de49b9946226e24d9ca191365269650889a4930328244c0497f945a25fa4baca2912e925b6506896c92af28544ab4955944a2552052ca050149254e502895292a3280c4a840458066011201dc9fb007524660148918938b00dc80840578066015a02ac03300a9014e054805280a302a40284053807a014a028c03d00a102964fe80a4803f007c052401d803a029200dc01b0149009e53080269387297401349c194f2009a4dfca75004d26f653e8026937329c401349b394b2009a4d2ca51004d2606524802692ff29b4013497594d2009a4b6ca4d004d255e52a802692ab29940134953948a009a4a8ca43004d026e04d802681330264013404b8096009a024c049004d01160228026807700ec013491993f2009a04ec09d004d011e023802680d3246403440139232004a048c9750121215e4ba8856928725d44a14875936621d242dc9b310b5214e4d98852928326cc4a048b5938e22d2427c9c7109d22fe4e388be9127271c449488d938e2232470c9d911c1253e4ec89a4927f276449f48d793b2235a45ec9d91179222e4ec888a9173275c45c491193ae244246ac9d711a9247e4e7891e9107273c441491b93be26f224bc9df092d221e4ef8886920f277c48348b193d622c2185c9eb061521e64f588789103246c44040c992360322485c91b1215228648d88a0916725fc459494792fe25b229fc9b90a7d07e64dc81f88f9f27143e7492193861f3a48fc9bf0f9d24764e087ce8ceb260433a459792aa165a470c9510b2d22e64a78596916f255c2cb48b592a6165a29fc9470a7d125e48f84969167248424b48b1923a125a185c8e1061507e645b81f8910f22cc0fc4883916a07e2440c8b903f121e645881f88193221c06440919106024243ac881012101a643c806890e721cc034485b90ea01a2009c85b0025215e42b801290a7214c009484f909e004a5ffc68717fd303601c8c0c9f1b198c7c64da5803e36925ecc03f17b12f460208bd080bf02cc02f4fc580963f12734c0d51cd136a60258da89b33210c6cc4fc18cc63f02475c67911d5367605a8d9c99e719ac6794cc38dfa330a6d6c6831b5930060258c00823b00fc08e4325815a0c925fcc67f17f1077e05581de81df00b407740f1805a03c2112c02f044908860178220844f00bc1134223805e088a12cc04104b1139602184e489d3010c27444e78086139a25ec031097912ee01884ba97fb1a0c5fe40538056014a028c02b00a1161e057858681db00b4076501185c24042809c841202d3fbe1e28d469fd30f047f74f1590823c526e1c0b71b8534d63768d349a7f012c69f4e97906a3a5a6d3c0391b4d368e01c8da29b63011c6d844f3809613ca27ac04b09e9133601c84cc80af011402b458b816e162a083c035020d042601a8108821700d40854055808a01520f3c0b303cd2fce0258bf2824f011c0934129808e04a2133c04904cd098e0248262825b011c09644c980721322086c0350219091601b824484cb01241324269809209a2267c039099d132e01c84ca89a300e42684243806e090a11fc037047d090601b8240847b00dc11e4fe581663fa27c7c035202536ee2a18f8e97f700e46dd4b9d845608d416049cd90863f924c2c51f0e5d21be437844b1666297454a84470892029421a8a1d130a2e7419b8bfb0dea1f142b6856f0dd21b8412e8681198a009c59787d7139a))))) (q (q (q (ReplayFast.packedGroup 6 0x1644427821306de39dc07580e90b3a100c0ef8ba50cbe161458b50fd95b60ee459387db1392317c40b90d316862d2c3b4911b168e1dac5a286770dda35bc6d79122a1a70ee43ed89cb19ca33dc3ea833d043a434c636c36f182f1f242cf8698944b2d2c19e8a2520de18cc3188b271446298c54d8b4918da2d0c8ab8b7912ca406487e8ac3076e03a460b915b222a378c10c895f12c635cc479836d080a37cc58b804f09661614283515b81d20edc19e86530c1218146f9840304320dcc47488f11d5a320c67c85a71b22123425e4c178c660cf42c78591182e456a87ec5e321f9456e5318a231096084c4528a9b067a0edc074836f11d223c46248c8319f22c5c2d48d91096607745d2816708063f4a8abc43d10321da43b9911b168d305e3e48a9b14c6288c31486530b3a1824302914f22ae2b0c2f187e90baa1bbc2698c171689455e1db836f11e22c5c67c8d90a29f084c10c8e3e913b35cc44e4c6d867a08746369157222a453a8abcc6d0ca6453c10e8a9b14c6288c1db80e9217e22646c88b1698db0cf4636914f043a0edc074836f11e2320c7da85a898db1f2410e859d0b36455c56185e30fda0ea4636515998d60dba8abc21d076e31b28aacc790b5144561db8c7b81d231ec6f14a25969227bc88a8b27144a2d0c37c8a9b14c6288c476889b12ba0cf43f487eb0bc60ea45618b1701d20dbc1b68d910426086420286531bc616a48a884b31be544565938a25168645545a386f92229455654d8a63144627cc4be89ef11da257419e90fd0bc62b0c58b83b701d20dbc1b6820f04260864202914d1be6454488185a7168a129c8a9c6ef1b3545462c7859117414536302912c944b2a7451289ef12ba45343e48665168e430c3018de3229f2b0c867c5e3219d453610e89ef130e304458b51418fd21fb41e88ac50dde44445634dab95e236ac8a0514b8d322de429d8ba4a2871d1403489aaa283289454e8b4b219a2d1a274c48709d136ae56d8b4d1b5624ac5a5833d2282450c3148b431692199410e85df0baa1fb426983a912b6264472d8061168945262ef87e8a287450c8605147954629ac5d35145864a09fa8a1d14116860874332833d19ee339448d8699091645141b780c1228545161d48cb1146a2ab465e5143843a199467b869900621a5c39c873719ca0cf44ad8e770bbe10145398aab10e6213c1528249110d450619e85990b7a0ee45a18a231536199410e87d9139633dc672891b0d2e1a641b5836f01821cdc39c848b080a22e46f9511f843a256e67b8ce50d32256c1b74daba23e24ac5a68adb15e22d2c6d58b48a27f1dac894c7d91b6736cc4e44dab944a2a746d58b4707721f6c4e48c5f227a2d143769128a27b1dac5bf513b83be197a89cc24f04962f3a89bc1db12ca248a89ac4a7226717842d951318ed63072897c7d7169144b62c28658a257076423f51298cee3edc3ac8d6f0d6636bc26387c718ea0cd47e18810a24f1adc359912585de08f2891c7590f7936be6d7858aa243100c10c836aa23f445c495511d97a627c45bf4dab8e9e36ac7e18806a22f177c87ec6f90fd136ae3b2867910120bb417186b90e561cbc26285771b5543de49e8df2925724ac87e90f71695435e2c689ef13e625744b490d7123d43de5a68af1215a445c87b511b8cf21d3c3948807223320245f59104a22f2d3459a86f915e24454856833d164e2d1c2c69103168a1fac1d483d1158603a483789ef12ba23b42d3836f094e083c6cd51158cf21d3c40388090d66153c882c1a90c4543f649590fd220a2d2a889cb5d222341bc21d83ab04a24442882cb4d220a2bc2888ceb92151443e335910d89ba3cfa885c6f90d69441685691051669441e1d58bbca20b0cf454e8a25219a2d1c83789ef1d6e25a46e891050f92441c5a286ef0fd643741d49053221310ec1d051078ed61b1426e8b16a20b171c86e9052a20719ac3b5891b13da205a880c57b09e543fe33b86ef0dc143f65788b4d215a43da87dc8d5174219c415450f9898a129287bcadb169243d61dc90f38fb643c64e490ef98be41ba876c6770d6543962b6858a92572d0c32383d721ca24aa875c69716f21cdc5d250e9887e10f45d350e787721f626aacd55139143968568b350b322d345118a63144a2b6c54e8af11696087419e90cd168e199483789ef11da3adc48f85930b2a10ec1d5839f074239dc1b78249022e101407790e390a6223a5d1cba30649438637987eaa1bf0d0c86450dd8bca433a86dc88d10e5436629e8df2a1ab02bc055865ca19b430c310861f171b1d5463a8808925724ac21a90cd171a2c127d7ca9d1f5d2e365c690d51685435e4be85c509ce196286acb27166a2bc42c690d39446298c54d8adb169208741dc87db217e272a5c6cb8d1685431e25e80131251139e24985590b4a168c07184f70a66139a5c6cb27166a10d42c68a2314c62a6c56d8af11696087419e8b8d21aa3ab43e7898312b223a486985a309620eac863824911fe0e7a86ac6630cca2d143c78b46a1a7180c403880b0e66100434d85a106e143368668b04a1a30cf448d50cd964e42b48668b34a19f0f443f650cd8b1a2d345a18a2314c62a6c56d8af1103608744f683ab217d24ae4158b0515e224ac59350c3900e202c21687549257430c5a144e7897a248c4958ba10cde139a865c89310fd) (ReplayFast.packedGroup 6 0x456c8a7887716f2246c3b98777060619d424683db06ce169a8caca03014e365c54f5193a306462c2c785a32323123448d518b90a6213c454887f02ce462a8c7ca35155a365c5a9518d8f92167c34d87331b25462e18183e2a3131f6c4e58c71177616a48a884b91be5461e3ed89cb19ca36cc4e48c5f18e2205c40c86330c6210f48c2c96510fe2de46f9915b095a460c42750bf99ca33dc19e821d18da42fa8c1c59101c62eea256c58f095a168a865c3a1208e432c08e51818b0a13fa8bfc8ab115a25948ad917d800a1962042cc09075602128bdc0e30b4d45e627b865ca2832cec8678ac8810b3024042917922fa18a431986310c5a20548a08f37067a45fc40584011cee23a4624917aa2ff45bc39986031b3228848678a0901d244541b787c91b79450619e8809100e4504200842b0c061b644748baf171e312401489fb14060f741ed830310ea21fc44a83a1073e030c08e8249109e163c88a517da2fa45bc8bf86d91c1e202c40d840113de23b473b517fa2fa41bc3999171067a27bc4f689f3130e23b44be88510d2e1f2433290d5217e27ec3aa8a6ea2fb20242008e7721de23a28bdc3dd02c617ea8bcc20f043a45bc404880708561b645d780391f5a28a28b7d16d1e6e3662042c08522de2dfa8bac665167545be4f788ed1cee100440588090db218748b789ef11da39dc20088090e66202c36c8987067a21444f68d9913f6280c8ba408596fe302410e80850c5a18a419e89ef13da23b4483914122da45c469386d9101610042fd81631c1e0f728b8c61d1b2945064048807080210ac36c836d175e03a487dca21219e2822042cc09067a205c4f789ed130e23b4428912122e201fc04290fb1cee0dbc20080e91016202430186d90e6645d486b91771b2e288450485e3228145de56290cf166d45d634b87c9217d43ee21f88170116021403f89ef11da44846d9833d10a227cc4be89ed120e084c8ba9177101610041b683dd07b6038c0d7865b0c0a16746f990fb123d45de10e86d90eb228a46cc5175887e27b448389ef1d6e0cf4404840107ba45ce0db83a0a2e310ec604881713de27b448388ed1b660cf44289173080239dc1b683dd043a084c0718167114e10ac216917114821b64550884f100e45ac3a78aa8a2e345d4109821d041e27bc476833d10a200e44fd8a29109e163c48f91710cc21ae28bacd27175e201a8b9cc09102e27bc4768db3067a214440588090c061b6430e917106de03a439989f312fa27bc4c3916f0d3a12e486a90c50cb545c610e916f9a4e45b63ac8a28a2d7163c338891ea2d31a1c159872aa2cf16342e351658b1a247a6d9c33d080a03ac1b64c09941a2a146cc4855925621546048db316d5457e0e4847ea1eb007c00d80489b6743d4137cae516ce36cc318863307721f644e58ce5224627245c789d11ae6241c19e915f102a09bc202916386da06141ee426f8ed233945728b67077228dc5578a7704de0dbc1d0839f208e02ec123825116f22d744458ba50cee1bac0778b2109a604cc8b1426f8ed22b945b383b9146e2abc53b839f208e091c128826f16f22d745d286770dd62c8426991638b0a14128b0c04f04f9457e5728b67077244a2861c13904f914c638885310e2d36ce318863315ca2d9c1dc87d91396339489189c9171e33dc51b8aaf14ee0cf45aa821d21fa10146d990c321a645768238dbea1eb43d45b351258d6e1acc0fd9124a1eb43d45725157817a059a875c6770e8e43aa8a5c5852227013c28351118cee43ae37686b49fa3365c5ab4c0998123f42869c21d0cc621243bb914aa18719943b990ea9813185c7c48c0921a60ee486150d39812185c4058401100e434c87e87590c2e3e245508d98a1fb08746108e76a1a7185c7c490c3955a366282cc7331f9f129c34e4cdd843a1a72604c6171016201c7c483d7150a3f3c2168c7517d615442ff90d30b7121564958cdd16622b945b588550c5218b459f85df2292302c0878c090df22d52604c3ab067a087421d83a111ee256c33190c290ab2b941d5885516aa41bc598833d13de3adc6048b3f08760e8486e8117159930268a486ef2225215657283ab15ca2cc487e8b3f1aca2b94598821d067a27bc4f988ed1d6e25f473b836f080a100c42a843b01b22ac40ec8c09159a17941e8905890ab28dc557865b10aa1972604c33d181143f68a4911121871bcc5ae4cdd87ae337455a8f971665337666e8fd0986f0c0c61b4fcf90163f3c4034fd1943a2a546cc4b8da186186c30e8b8c99bb0cf41eb86171016201c1788f9700de43f47d38cdd16da37d27cbc6171016201c1788f891fa23e5c3a7876300fa066c0d285ff0b72446e2ba8dbaa1fb185c405840115323b442fd8e0f02c6346c4fa83dc9f2f185c405880705e23e247e88f97034a01f45f585ff21a7033483f4f9785e2185c7c485b90aa2132c03e849b1f2d337617884011f12177c7d385b30fda03640d28551075201f41b68e0f19b924ae4958af09b5719b43378bce93eb242c4fa492b92562d32512c21d217d24ae6d5892b15b628941dc90fd0c6618c45938a2314c62a6c5a590d316861f6c4e589c913a631c46728c5f12fa455c5bc887f12ca22ac88d912322b6378c2d185a501d62e94299913aa2b718243028ba4a2470ee4890c33d2241446e5938a9b14c6288c1dc833d0b1e)) (q (ReplayFast.packedGroup 6 0x1dac5ad51d181b216d28e7c8ad16f2077c8e6c5830cb9472e0f18156a39318c46c980050c16431432e51c78e120aa2000c02d0056000409e51c58a32162a8e1c7710551470619e840715562a4c05480af0fb6272c4e88ce51ae60db406c85b9094e46fe2838a8ea37b23c467c813ca37739dc8908213172d46e626285b2a36f0cf4890836d10b602f48dac8a902cd46c600680110b2d448e6109122a34302148d08ae7075646c28d9c1b30cb546c630387fd13c233c4476895d156629ec51d833d080e1f6c73b8db322420db45b4821301c603a456790cf16821634747891f091a2e846f984b316454686042843b2341312e89082d1189623a28d0c33d080e181c3fe89db1892317c1ee83db1032206c18191a12229468e38682a8a343181c3fe89db18be206c31886331032101c19e8c4907b60c0c1ee89e512fa2784476895d195e35248d791a11506292c43a8b791152059c07583710b4a07b48c351a1875625748d7881b0c6620641818d1b11da0cf473b8db322420db410980e9234228948d151158c6218cc30387fd13c233c488a90b115c5445630387fd13c223b44ae833d080e352488a83b914e62aac5bc88a5235e059c07583710b4a084c8c351af8b22038c2d251158c0e1ff44f0895d1a9227944be89db18be33c4476833d080e1f6c73b8db322420db45398aab0426038c88a51ad97a624728d5c66317c9335e31a8cd6a353159c2e24d4d8c6a353469951a78e82469639f8b96a347297c54b9114a34329fc5239114a2fb181c6e287fca22b24ac6c9c63122f924ae4b2911516f1021649580851b2546663328af6a32f202c4048765175d465618390a881c325945bc915b230e2eec2d184b9096237cc070884aa31f12dc281518b8cc630426c9cd9315f545c64b28b7922b645c48c38bbaa2e3039c06e91159be612b44254d93951228446cc48558cd2199c425480d8c5a459a042c855010a2b945b5880d159a45c45b380e9076e28dc5578a77067a364c1b688e911e2312462f8c83222a084c10c906f0c6618c48c58b79087a0f6c1818818a317456c6f191878b1e1644425511581d20cf41db917116ce364c1b688f119f223a462f8c49155e29dc21d83dd07b6206c40c81bb060618c45bc88a5222a364459051158376077432981670b224452804c8f119f2320c4778d73178203a402784b7233e337e66f8d909b2703a41db8405230e10ec6c98b3f0c5a16348048d1a9b2708745aa86f9041e28dc5578a770b320cf45908d93231620644f7895d123e169c33084a70d6d462e3b4918b16ba1dac4178b62a31719dc87f84ef1805364e19e858f0b22453c6c98605096625642d45187876e03a419e836f11e2320c4748c5f171e100c2028a37155e29dc21d881b103218cc31883a1073e411c088824912ca2de443f884f1be6456c256517181d20edc5578a77067a377c4e58ce506de10ec8c9514584060afa406cae507562032512c5e321692036572880d16ce0f44512821d16aa42fe37c87ea944b42fc5128e76a17f2b944068b6711d2317c8678d65167d2896572880d144a2d9a85ac8f713da0e8440d8ca3821e328a6c9cb8f1892317c1cf881b10323fcc1248631231528962018405146e2abc53b833d219e2cfc316858d0876206c4f789ed1d6e25a448f8a250b8e171486b84930c0a37cc1cf824902322e82406ca37155e29dc0978675087609d233ac7db139633948908db313a625f44e48c5f0426464c8c3843f087a205485a408590aa24ac19e808515ce19d45b4880d076e2b3c8678d931fa316345a0480d95ce19d45b4880d1682163419e8d929cc7258473c4d9395ce2ad451e8d9722e2364c5ab87330eaa08745b2866518133ab4731480d867a2ad451e8d9722e2433c6c98b57159e1ccc3aa821d01d22d941b786651b7919d655a8ab314f628ec51e83b90fb6272c85f8fd0810b021433a880d215e2b8a406c3ab0ceb021419e8c090cea20343ed89cb13a227244e98ce5197e317c4be88511b6644841b780e9231e46548cb8275087e10f485a863112ca2de443588ab11c637cc8ad81df0cbe16140299144a2ff30e45188d970bd6202a85ad17f03be42d213ac33d0fb6272c672836f01d2038c8908db310a2274c4be89c918be274465f89071032206c3198631233a46144b28b7910d622ac4718df3114a456c0ef81670cbe0f8c2c281f300a60c9413a518f867a3394428918d217e00f4020827aa31b02a4056827e901b10ec33a91991036206468d86290c6218cc406918f231a23bc5e088f119062c7c8cfc4b70b461f24608518d955629cc19e836f01c603a48c688f72195467617e830704ed46368c78aab14e62ab451a8a3319ee4634512480d955629cc519833d0c06182430285fb02c620344748c4907ba0f8c201919b86062e9a406c603155629cc51991211cee456c2008b79101a1dcc3a48b60a333463c5558a73155a28d4519833d13de27b44c388ed144a46341b74675867a00bc10e82130432463c3ed89cb1392274c6388ce518be25f46d99195232e461c8c98815087e10f485a917f03be03a48c280051a661dc432c8605229e21dc48d85a7091a19d28c2c7db139631c48c2519793f629046cb8a66a3271f6c4e48c5f103618c43198819139633946d9890718e2084c017833d2326241c638821904260874017833d0c0a) (q (ReplayFast.packedGroup 6 0x102c39984ad1a36206440d8aef0ed218cc85b911721861ddc3b98af515ee19fc37691218e521ef46b791c4a1871f6c4e9897d13a232fc4e58c710c0e2de44b2809122e22e9447189b5001a004439d85370a760c943bc865f0b5244e48615117950e293c5078af319da2baa85bc7db1392317c4e58c7113a22f4c4e9897d0c0e32bc3fb8d930ff61004204840b095a206c3198819171e2a1c5278a0f232a36366c98965239222ac29b913a99db467c25b873f042a38fc2d144ad8e66181c5438a4f141e0f5c21a843f087a2de45d284ad0e7e1cec29b853b15e62bdc32c865f0b4619e440a81d90f9216448c3847f03d20cd419782bf0e561df457a91390d8d30863038b26831743546c9865b12ca062c85b470b8fb62d22003c00715ce0eac8d0800715ce2acc51d833d010a101c3859163184223a44798b8f1892279c1ee83db0ffa1fe4168860b10b622a41d08cdf836e030c0b34c21966606bc5b49163156628ec19e84071cee0db45268b57184227844ed8eb7126a31241ee8ced19be45cc8db4ced817a03bc44488a3074206dc0b34c21880e0cf41b680d922c62acc53d8a3b0ffa1fe4301860b1f4e16d42dc8b410bca129c5678b2301b6013c8dd859309aa466c890887711ba39dc109833d07ba0f6c8db808b0376471c74f41af984206bc459cdcf0ff906be203833d06da44848b18ab31476182c6768873121222341ee87db164646dc05e89d3036e06bc0778cf9009e04fa385d1a1000e2ccc573833d010a101c2498b690e1627844ed88ed126a312473b836d149a2d5c86e8acf19be478419e88ed06da2b3c06d8ae71cee084c8908ab314f628ec459887723760f8446e8301055219c448f8593222e2d0266fc0d9041e2ccc66f8d8d1646013c2c29153094e141a8a9c50509ba454c5af4cdf8b6e129c8a58b228e172ccc573849316d2101c3fe904b0ff2182c399870b11de23c465f8d7317a633e466f873d0e822d945ab86790df21ad48a489d916821cac59187690efa2d7c8ecc4dd1eed337e3018b33156629ec51d8ba523b22b3c66f8d8d1646013c8f191e7060a47a617d827ca3cf2de48f2c58309b214128f1c1bd036604fa8efc58309b214028eec1c10c562de266fc6030b6a16cc06c84a71646013c66f51d9956629ec2f285b3094e2c8c21c90cf168210dc5bc84d90b0613fa385c603156629ec51d833d1cee44841b6821310ee036446e8fa70b6a16e45a085e5094e2b3c59180db009e46ec2c984d50e1622cc1f0919b921224d44b485010ca21712459c1b9236d1c2e18082a9238e1c2c45989208927373c20387fd20961fe4301860b1842101c599833d19da24245598a7b147639dc890836d042621cc43b80d9111a23742dc84a70fb62c8c4e589d11ae6466c07791bb009e140c24984911235466e05e80c107c2246c18091c6986f064c5dbcc2106d9001e8d080850876001c56b8bb7075230dc40d89ef19e21f5c5718cad075a2ada656c5e50fd9312e00e896c986f0ea43168ad9215e32c45714bb794162a0c19e840722c62edc40d89ef13da23b465789071cee0db43fe83dd07b60b340f680bd0c1621cc43b885b117e2374454822302ce389c04582a8976f458c5258a83067a101c3198631176e27844ed88ed1892317c1b683dd07b6206405e8c36976f18b456c86310c6618a48b18a4b14162a0c19e84070ffa1fe4301860b0ca2236c3ed8ae30bbe3e9c2d985d501b2129c269836d15aa23bc6b984fe91b70cf44e589c919ca241c62f8e7707b6206416d919a800f0eac003400b803a26fa003d1e3067a101c8b191c1000e27844ed88ed1892317c4288e7722420db452683dd07b6346c40c881b042602f4181863302ce229c454888d11b603bc154876b0e1a247c45a800b23be2a5c54f8aa30dde4522003d163067a101c3fe87f90c16312c003881b13de27b44f9889b11da241c4be885106da0f7405e90d5174a479443940078ffa180c3ea833d080e18b46568007152e177c7d390b501b22eda656ccf5195a2142003c633080e1fe462587fd0c16458c19e91dd10b6001c01f88a90742059c47b890707b9458e19e840722c5470619e8407238227844ed88ed19e2312462f88511cee44841b683dd07b6346c40c881b042602f4181863302ce229c454888d11b603bc154870d123e22d400591df1bbe2aaa8e0c33d080e1ff43fc86030c16312c8e091d923cd47968db894b111a47928ecd1d9120a28ca8f3c81b13de27b44f9889b11da241c4be885106da0f745d2885b017a46dc4a5888f23cb02340db81af01de197409f804f0b0d47668ec91dd0fb629ca8f1d1db07560cf420391e322c7412c4f089db11da31248b151e39526286c19e840723c6206c4f789ed11da3adc657890707421ff41ee81b70c1646da8f1ca5b1526286c19e862d23ba477c5928caf144a2afa8f0d04b1a4a410a8efc6310c660cf420391dd13c2276c4768c4918be0db41ee83db1032036c61b51dd8c6218cc19e84070ffa1fe43058c4b174a21dc5bc89a923ba20644f789ed11da241c8db83dca3bb0cf4203877306060f6c3a1890911da2932625c33d1895436e86d80eea3b72a4c50d8b2f07721f648ecc33d080e272c4e48caf19ca241c62f87fd20960f7440d860b0c6646da896c60b2259475e5ba87f8a3ab02ec2ca85c6a3932e948e48b78a3a7) (ReplayFast.packedGroup 6 0x3b5676a87f685af42cc0d78afd150e293c5078ad115f210ec88b86290c6618c43168aef15d61f5c4e589d1139232bc4838cbf1ae62e3c62f8819215e0d0c1d090a9208e466c087824916f2259447182d70bb217742699221157212a42f08aeca44322f402790990222140c11284ab1095445e21d91171035487e16d87f885af0c9416b921d88121fe290dc27d04f60b4c19252198e7a1fe27bbc81913de37447bb52178dde1ad2859c1af21662bea254c3430742432c2c880bb018612a45dd521584a242a2909c66f04961b1a908c49b241f150c265520d8bf6124e13a85b8835f0214137920d15ce06bc4228b68835f0ee44598493035d483613790b316d5482e26a91faa4130db4903c0d90b71481605d811c978b083c5e252038bc216d28e3c6170b6907de0fb91c6a403132435c4d259a4a1ff26e6c3b71b9947fe692836ca3fb1dd426d8ed91a6547ee2c985c4a3f31ff476a8658a3ef352c49851eb821e459a8edc58d0b894706331891e84df09bc4228084a2c741fc2ff4c4f8ae6149246dd1eb0bf109be13788db15c60eac62751158e8e1aca627c407067a445421d8b2f0c0e1ff44ed8c4918be0f741ed8819189e206a88ad1c115c5313e181911491b70ebc627826f23b6292c5058a830876206c67586330fb2458c20389cb195e1ff43fc860b11b5476e13788b323ee10ec8ed48b38c0e22ca8fbc26f238310ec8b18599087647028fac9d90e5d47ce37686770eb21ad28f8cb610cca2d4a137c26f13de33c48598ae521ce2d9a8f7c6870fa509be137906ea3db013c28151eb839e17fa8f3c1df10ea22ba8f0c65d0a6a196a8e2c04f22a509d60cc80cd020d09be13a8599216609ba274c04f0a0a13a428351a18876464e12887d9172242a2859c843010919d619e90b284eb021413a8843169509d6042867504ea41ba8b8c74f101d42ce202903e84eb180c19e862904ea2b8c56b85fb02c6292c5058a830c6218cc21d8819095242cc48444a987c60f74167830322b62de213ac27522e20edc32980e9095202a4555814119f6439a13ad1710ca218b4314833d04ea02a45558a970772439c21d89d1139235cc5c783a1021e29442ee512389a61412528c4d3113b14145474675810a41bc19e86330c6218b433a8a831416292c5718ad7215e1f6c21d8b7f2306272c4e48c7119ca2e3c86590a9208e03a46f18b7906de07ac8c346758cea45c41db80e9113a12a689186310c6612a421e8a508ceb19d48b8c843166119d633a8275a2460cf487389c9171e10ec13a803f00820e9a13ac3b921ce272c6728c2904e9448e4218b66a187084c1b74dfd867a10146fe4a5181d20edc3188633067a377c25489cb010e33948c9836e913b02bc05580a90cbe050444d897a895303a41db833d1bbe12a44e589d318e2339467c8c2906de084c8b8803f007a04f233ac0af01562aac32f8cff21cd09d61dc867504e912a61dc9122810b001c5788007010a2bf42548aed15a2430c44e89ef1d6e29428cdc4090ff20b441ed5195887e10f45bc4a5194a24654577843b06860ec45df51958bbe1fb41d4843b215209440308af494a3437455c489d800e021457e84a915da430c528889d20dd454e00285670a09227630186290c5a194c3288aef0bbe302c7d385d50fda16cc08780d909a60ea40a384a715722bac09d889d09fd29462548aed14a2278475b915320dd45ce3a089d6a2a718a43168aef0bbe302c3f6810f075244261a1910894a341bc5288b7ea187001c861911793de33c43eb8af8a187001c57c808515fa430c88b906ea277206c21e843f0ff61fdc32c8d93081214dc5d3511795a20ef43ed89d1197e272c4838caf150e293c50786330c6244ec305860d0876206488b8b79114a2e9420487f905a20f6c1ef834b02cd445e1de9116a27718c43198ad1077a1f6c4e88d73197e272c6578a87149e283c3fd87f70812102c21d8819222e2de45d285370a76444c575511785fa0c1c13e804f15d5430e55c8af909522bb483786290c5a2bbc2f090af068610ec3ed89c9171e0e8408785d8a16f3b046c64b9384a22e4a254caf115a212a41d890c315f2181c5438a0f1572445c4f789ed13e625744b48caf12fa1fec3fb84090816433c577862d0b1a42da88bd0c308762ae457c8d1b219e2bba528c7fb0fee10242058a50a18742bc25444ad8a82162a254c607150e293c5078ad1095a2be421d90c313c2276c657895d1d6e317c68d8819103633ac5778633222e2ae41a183a12152411c088824916f221fc8c3884f15d612a42d151178bc60d0c85a50c395a212b457c843b0c0e2a1c5278a0f0ff61fdc204840b2186445c40d89ef13e6257475b897d0cb6196429b8df306860e848548131049245442d251219512006c00f801d1349445e56884ad15f2430c30387fb081610243fb843b150e293c50786330c620d0c528881913de257475b83a121520444124824d125529463168aef0c6218cc3998a87149e283c3b4911716f22e9439f873b15e62bdc37c867914a21f4a88bc7690eee1dcc57a8af70cfe1bcc89050c39572181c3fd840b08121fdc21d8a87141e433c577862d0b1a346c4f789f312ba25a44be90b79d1e171c32d853b10b622bc0d881de895b181c5438a4f141e1f6c4e589d11392274c67b8c71195e2f4c62f897d0ff61fdc6c984010812)))) (q (q (ReplayFast.packedGroup 6 0x25fc33186950e6646f263cc4b718220dbc3e48c78a5af0ce44c5898d190623cc1b68ce90b5146f69588808a357094413b51598032005c00a89b3108a0dd49578a1d25ce28a425b92e525ae46f42de83390032005c00a87ed235643ec1e780e912da4b8410e87f522b21a728d5c375255e28749738a2925ae46f419c91aa9f233e4466e52e78df246f2972d2d7237a0dd49578a1d0672006400b80150bc628644c080e90c0e4b84971c6f914514b8625b85a912c623cc1b7821d25b71bfc50652d7a5ae0ea442287eca5af0dd400c8017002a4b5a8dec3750032005c00a91bd07521fbc96bc5e3075a26028dec7d11f6e28a41ba92af143a286425b91bd11e2320c6608375255e4b5c50e51bd86ea4abc50e91bd25af03a450485e325a70f443f751bd8fa23edc5148339006600dc1b7821d141a0f3c745c337053529d653a836c9c8346f41b74bb38b1a03a47458e8286eb4b6c5108015002e00645d989c11c82180c9698a1d06ea1f4441f87eb25ae28a496c8a18a5bf1d2439452db9442005400b80191766270472092cf143a0dd43018019002e00541e8898125b60f141ab52dd92ce3a0a96dc019002e00541a68df113494b665dc86f314594b5e00c8075006e1a2c8b69200a5ab12dc10e8c44a5a7390400a801700322ecc968c9c1259f185c4aa52cd8c822552963c25112d94afe31f8954a57b1bbc35b43758c5218b451e88331056112c82a8375257d2ece7208a2100e201d43f98625176618a43168a3d10724af295dc44b1efd2ece5108e410c0601c403a87f30c4a189c7d98019002a005c2f28981258e286495d8a29176625fc26e8663006600dc84e896b17a61b2c1238251141a0f3c14b52cb932e251c84e4bb39452288400c8017002a2ecc51e92cb0ed239444f68caf0fee1cd43be89b8a59728843e880710032005c00a86e30dc2091c26984f3014215e42b9860102fa0d3481889a497671f440388019002a1e1437084f3014218fc2b9883117661802963d2bb0fc21bcc37f8a290032005400b897f0cc6286426e833912da4b1c51e862d1d3e164c2ca862d0cc6137450189fb005247f4965897b13c227bc7bc865b225a1fdc40b881b03b61d041848ba6a597280c4fd802912d237442e592c98d96045489c52c7a57a18fc32092c5814a4b0e3c692c1889a20a295ec01900ea2fc46ab882b0f1a1e2c29280a5039a180295dc7d1007200dc37c86b6a357006400b80150de61bfc4bf896d2356286295cc4b91ccb12c45cb4e41908a28847c48a1d002a005c00c92b91382181c95e84011cca28441a683c5142a1fac50c92bb13c2276c7208c5f1aca28f295dc6070ff539062c68019002e00544ae89691ba2168c25b8a290dde1bf44bf896d09ba375c12886291c821b328f5cead13b539967c48a1d002a005c00c92b913824af4200860714420d641ab83eb07ca47ac51e882b1cca18a41e88df1130147ae303862d0ff637c44f08a0912d247ac95d4e659f12287451080350066006403a8015105620a431490610afa37c4504815703c6029432487971cc94af63038a21006a00cc00c8017002a4afc4d28357257a28f4225882b105218a4830857d1be228241e8815708f6078c18980a4a57f0f1453652bd944218b43038017002a0d641ab8df114120f4495d812d038a112423e52bb8c5a181c2c68a0313f600d4019802907a2055c0ec8a190cb625ec4bc897712ba25a46578c5f0b4617143fd87f72096346c7f984b309b20b7482052b990824ade958880aa56b076432d52b38bf62552735c5750bfd0dd682a83751cd54ac600b80150852106c1ab52af8bbe3eca735d055085229b23a9c21f1cd51d463a9875100f94ab6128866d0746046442752ab87964aa60818388a54f01e403b8766a54b172479ecf3d0d95342e6858504a54713842718bcea54310bc218807ca53f246c4c886caa53b05cc2ff529b93c21fe294cc7470f794a5e4f089870d294a56315909ca52715842875291822e2b3a947c9910d8d4a360ce83fca5170fe417183fea5130bfc0f982a691eb338c1fe831711e94a1e11c86b4a50b261c476869725071f2c1b552818a5a12ea91ed23d0d292e5610b8b949ecb19fc7b2527f881a1d043fc527d8cd20cfc48d5279808649e293dc5df0ba949e65d2926ca4ef2e3c75683a1073e19b4088811317a149d61e18d46a4e720ec86752718396049a937c6810d0626e2936c56503822de2935c3a1060a0e8a934c59309aa1722933c0db06820db2666c5b50b6e06a466650898fa24222932c01d003e011a87ec3b921f9498e3be86e2a4c3176c2bc8d3ea4bf129c2d9525d898e3c328dfc0af015246fa92dc0d9176d496619a87c2a4af0c9413b52558b26246a8e8d1d106dd2f6e0748ddf17b60db2929c1ed059a0aa2928c1f10445493e2c68f250b8d493648489ef07b61c1c40c490b9216279a925cc83124149262c68ad6a48f1264265524596f2490e42a8eaca483127c2b984f2a47f16347414c7998f2169a91ecbc112391d8e01e804114ce087413d41378ec604da91dd18d043a2a7a91cc043007e172291bc86b00a548d613f923384f60be419252318cd6246a917c069129948b61dc8c84a4570c8c23c42d7810a211416b522989ba489e36287c90b89489637987eea4471834910c40b0ff53dde21d8f76a22f25ec7bc912d1be5) (ReplayFast.packedGroup 6 0xce450180290b4228441a68a15081241bc21d8b7f174a15a48549047135e09443bc45a199ba08742d0836e88b74adc147c6030032005c00a800707520ce450189fb0052116c4e589c919ee31c4657828f143a456451491bd13821fdc3fd82dd0e7e4ac496886930b5206441b38df3142245441e0821512d94b4600a8019002e1f24959cc1113654ac6638891b0d1a168a8dec0070752116c4e4828f143a46f430187330e920ea422d89cb195e45645148a310cca33dc6f08019002a005c4d951598fa200e400c8017002a00dc35c87330eb21fdc4e0445b8032005c00a83750fb626fa147c019002e00549688c1318be180c00c8017002a0dd44df800707521f4401c80370fe61f6c4e589d113a633c46578cbf19f225f43fb87fb0e660b7435c8a290e6a1cfc4dc845b22b2205c31487d1007200dc35c8a291f66006400b8015000e0ea45018029051e18b43be8781004e25fc2f086630d8e13d44c086c5060a177493c810f031a064409d515998be180c50189fb00522054184865b1b263de4843c1b3174d116e40d88190ed20a3e3e8872b0e5200e401b86b914523ecc0038019002e00541ba89bf00e601d4843862d0a3e009c2f08a190b1626043e187bd06460a3c197896d057e42641a6821d1349001e00c8017002a0dd44df87d1140600e401a8029006e116c4d28007138616e43019159147a4ac44e087d7139627444e489d3195e32fc62f897d0fee1fec3fe873305ba100420789570d7228a439a873f075e26e45d292b3086a0fbc7aa8818a567180c50189fb0032005c00a847b06460cdc4b6821d1b263fcc13b824d16f14ac600b8019002a001c8d2c9c3007200d4959515988b63edc97692ef002a006400b878b257e209a7dbc0150032005c8ac400788b6001c51e8fb720aa20a4415878d0f161e8c81980a4a0ab112c82a4fb7800e28f47db92b11c513ede7db87d1007200dc35c8a29002e005400c845b134a0dd44df89c1075e006400b801506ea26fc19c8a0313f600cc01480370fba272c4e88cf719ca2f4c1b5836d043a085c10f80e301d6283419b92f70dea0a4450c897f048e12dc33186cb0d2a135c8d24fb7800e28f400b80150032116c4d2840110122704203895708963eec414882b08fa1e2c0e480a49c4b0ee410e86651c49001e00c8017002a0dd44df845b134a0ebc00b801500324bd44e88bd3139633dc3e88033006e3edc00386fb066e1bd45148291143225fc12384b70cc62164363869513721da4399872b062a09a2003c017002a006422d89a525ea272c6728caf06721f4401c803712da001c200836b043a28a435c87330eb21fe44e04007802e005400c845b134a4bd44e589d1197e3edc4b692e713a633e424181d9000e26040748d911365001e00b80150032116c4d2837525ea272c4e88cbf1f6e25b4973847b0906071c21a89c9171e204c2cc83390fa200d4019800712ae111c13180a5073e09441d08a2d021e1e1c0ae86eb09e2179a973cce5195e31c467b8019002e005419c87d1140627ec01c8029006e0c8c3d786b9145208741b5836f04fe100407480e301d6305c40489c124fe246c93e866710aa2e844368df300a6183c8cf4fb7802e005400c845b134a4bd44e48b8f13a232fc4e58ce506721f447db8a2925ee25b410e836b06de10040748a0925f60c8c1978277048e006400b801512da204c2cc89a50fa201cc0388075000e255c1288a2d25ce1b8c3be857b0f460b0405285251012255497886270bf14bee00c8017002a4bdc4b6881308b6269419c87d108f6120c21a81e3000e255c22380a504c60e7c1288a2d25f31e1c37152f7806600dc74552f58032005c00a83750fae26fa979c21d1c494bc60ea81cf07f54bbe0528fbb20a94bb62299054a59f10d41d052c5807200d400c8017002a4ace96785b888b7116c51e92c50032005c00a8375137e29b4200834d142a10a44e08d7b0032005c00a8caf120e1fec7e9860325654b161a68a150032005c00a8a6d080218a421489c120de27b465787fb255f180c7c486071439116e22d92af0c86191496252af9056209c3c6878b089e029222dc019002e005403a845b1056209c3c6878b0efe029429281cd0c02255222dca21255e29b401a8033002a418496d8e3b1412055c22d882925d31e343c580a49c77006400b801506ea26fc19c8117076a38ea96dc019002e005496652af869a285400c8017002a10d421d8a3d22b320a4415878d0f164b34052437586ea4564508834d142a21149578435087628f4414882b0f1a1e2c32280a4a55f4ba48ac8a11069a28541ba92af143a006400b80150fd61fb464686f90de6178c50c896d145225fc4c083b125b54ace0b192b2a5d7454445d8220a5d345641e28a10a5cf1f44972c6e125c71b9c3c48262a5b7013c25b8f098cc6094485488f711f633dc65f8d7317a61a5413e85070d8e1ccc19185811e114b5e33386691741456600a8017003245644e0884125ad402610e900906dd4b5e1ba92db0fd2006400a80170bc626043f592af143a1f447db8a29075203a48ac89c1143212dc96b92e3079e2832971ca19067231e610e8c78a5b74b6c97152e1940627ec014836f1b66453a96dc3750b7a43ec97083b725b54b8650c8375255e28742de90fb01d212dc00a8017003245644e0833925ae31e410e8a0d0dee)) (q (ReplayFast.packedGroup 6 0xe7c2858a290eb2444435d897f0df64b1a285cc3f048e280c4fd80330032005c0148015006e07ac10f821d141a0cdc14a86f50fba28644bf89cb096e198c67b8c7119ca169c2d486951b66454486c4063814a28f400a801700320c0c4e092e7134a210450a8343140a25547cb8a1d00c60eb41d590fb141a18b42c68cc512fe286426e8e9f1986198c5144063802a005c00c8303138221040528a3d140a25547cb8a1d25ce269450a843b0686018c0748a0921f60f442c687eb05ae346c37e8cc513de28a48e0897e880b13743318e9e8807202c40486030fd618b496c916c85ff00d4019801507a2433c0b0808582ba078c09640639082005c00a801925ce26944aa8343147a018c50490fb0b1a286404288f718e233942d28ce906d9021651e83d110824b9c21d8343006600dc1d0839f021e091c97482ff08de0a4404242ff8b1a18b4420880b1012180c73c895918be352c756881f1bae1714330916f145a134c96c86e680c7210400b801500324b9c4d2843b0686001c031836d0802202c40486030e660bfc6f18959204e3ab217fc34306da100c1b78db314320bfc47b8c710b5212cc25b92e11452330c50642ff8b22163c1a18a0313f600a41d0839f022607ac8c3915110a6215c6f988a911ba12cc2c28cdf0b5225644af8c490a7e0f8c17f92530a162de2031c841002e005400c92e7134a255421d8343000e280c4fd802911de23a447889a118be2e3c6248c8307420e7c0898117022228643e986611d5a163c03184010806101440588090c061ccc2d484b3096e21cc514916f109e45fc0f9871080c7163c50189fb00520f741ed81f305fe461c429885716f222a446e863119be207c03191c28607029451e8a1508760d0c50189fb0032005c00a8fb7134a101c95787fd1b6a27844ed88ed1d6e317c6248ff31a3633ac1ee83db06062de4452906b146a46dc1d6884521f546de1b683a1030a337a835d06b25fd3ede0528a3d142a10ec1a18007140627ec01a8019002e00a400a803725a20e2c1c689bf075210043ed89cb139232bc4838c5f171e1fec911919b07b63fcc675839f0c1637cc17f8964814b006400b8015236e02947db53058716115c1c645638ac64b6e244850c9f6f20f47db52bf91fe0e8a052c44d089e4afc05251b7a5b646dc41352ff9b9e4c128dbc017002a006497f89a5107626fc83587d9139627246578ce5120e2e3c8db8830a61318bc8d953078236171a982c019002e005445987fd1386180c7c451b78032005c00a883713820cec5018033005200dc21a844b08c211941cf83a1142a091c20387fd24460a441ee860b12da06dc8db52ff800e00d401b838b071a4bfc22b882ca6071f744e48b8f07454c0642d890f08214bfe0038035006e0e2c236838ca5fb13d42ee52fb8c8217e297ac1790bf54ba601a803307a2055a968c007006a00dc96852dba5d2113c96d92ef907a20aa976c41b07ed4b9e0038035006e3db2835c00707520ebc8358a10a5a30f141c552cd9d5a1d5a95bc44b105546f620a83f69fb710fc7ed518987762f6a29ac5330a6a3a3a8acc195032239e2843c3cd212941561f482be9c77097c536c32b0641167e203889e86eb37143fc40dd8e3e0fea003c019002e005400380dd1086270206ec019002e00541ba89bf0fae4abc06e8a3d0672280c4fd8029139627244e98cf1195e317c5c7897d0ff61fdc8ac840105ba28a439f8d930b3e18cc71d8a15080e488c5088ba521d22de453688190752411a71dc0dd147a4abc67889c918be274c4be89cb195e1fdc3fd82dd22b228a439f859f0c66364c5c78019002e00541ba89bf0672280c4fd8029069a26941d7904b14632e94346cb790b43110482388188b3f364c40b881b08b7280c4fd8029102a0c247bc90870cb50a3e15d872a81bb20f4003c0070032005c00a80dd147a0a3c3c6878b014a113c966882a851f006400b8015104e20a40ea843520aa11341e180a51302190c71d8a2081bb001c1d48019002e00541ba89bf06721f4450189fb007200a401b828f1f12287422d89c10fb6272c4e48c71195e339495b86b91452037450683c1079a26944c0927f01d2410c1b791bd042e183c8c440dd9452006400b801506ea26fc1d487db13922e3c62f89cb19ca31c467b833914621c0c2cf8ead20ea03742d0889e81bb184430786690cce0ea419c8a0313f600a43fa87410d1e1a346f9836b0b4e2e8450880dd0786282283accaf25621fda2cfc019002e00541ba89bf0fb627245c789cb19ca32bc6388cf70672280c4fd802925a21fdc3fd87410e7e41d4349859f06de28441a68a15081610ec8c48249215141d63e48a0313f600a42d48699032241d2968c7c9140627ec014860f0c22166c34a86990e8241d610a8e3e946328a46578cf70032005c00a8a310e6a19943fb90750b36246a95bc019002e00541ba89bf07521f6c4e48c5f13a22f4c4e583390fa2280c4fd8039005200dc95b8a290d6e1d1c37d86ed146225b44bf88590cd61dac362824f0496246c40c8817230e49b295bc019002e00541ba89bf13820ea4399889f0fb6272c65787f7032a183c4e48b8f18be33946388cf7067201cc03a868b0ece1c0c8de85a112d946f61d48a0313f6006400b8029002a0f041e689a5130249fc0748df306de085c8a88ead0d22169a2d0c1950c1e) (q (ReplayFast.packedGroup 6 0x33a63bf882898f3103c07283728c6b18d46994a3d88fa1ee423c4a35843a31e43e58c10945b1dac40c4a298956199c34c4a2589ae140a510c83b0fd528763038e8e943316342e44a118bf228362be8728941306cc0da881a940720c43d2882a93f7198436383f7200a26424b0c6030fed156e944850d0e2d07d60fa81eb06d5100e1a3859112350bfe32f855b0b0d029630387fc80e317842db406399d6432a01cc5650d8900de4628258806b0aec3984033857611441ff40298c6a13642e240198cce213a00bc6f70fdd005607489611bc9001e0318015002e006401489c1006628d44209013006e3fbc4d280a5147a00e401a807105fe26042db83ad0e660cec0038019002e005450e80e90fda1fa43e983cf0d3e19844b68a29043a36f41b740718836210440586032026005c00a8019006e3fbc4d2833b000e01c401390fb0bbe0eb450e8a1901d21f4c20187eb079e25b48b6845b81d24022201c6610e661a7c51484b71cba16a2038c41b1082202c3018017002a006401b8fef134a01c450483d10bca28742018a1880e3006400b8015141a4692014c017002a00640318033146a029451e807113863e2400b8015003200dc7f789a51f6617944c083ad0bbe28843168a190676180c674896d005225ec4f089ef225a364c3fd8d1b1ca2103422d4029809e18b408b8a0313f600a444d8eb7126a25a409e8a05074649ac8f285c724d203041248bce861704f471983a28317094403ac4dd206101ce0ec83231bb501c600b8015003200dc0318033146a3fbc4d2818b13020eb41858a290b321fcc0528a3d00e201d43038627141a009c03980070032005c03a80150c5225542fc8ca10bf6149493885730bb901ce3038017002a006401b8fef134a0cec0038a0313f600a45088c5f171e3fcc40b881b208e1da421a807312f232bc4388ca1137101ce2cc8073003200dc32c8581108a1be43e28c030fd611a4197900c9423181c01c803713b61fdc3998fac941b18b46f8418b861628a400b8015003200dc0318033146a3fbc4d280a5147a0cec4fd8029025e181c50685e3143228842c6862d21ae3fcc68d8441142225644bb818b0b49284601c80371a963ab46eb8661257a28b2506c033146a211417f430b802e005400c803700c600cc51a8fef134a029451e833b140627ec014830b1306262c4c68bc119ee317c641897d11e6278c674896d075608741b7836b01d603a42068a09143212dc3038ff31d1e1fdc6c6802708822892185c017002a006401b8063006628d47f789a5061628241e88a191aaa28445064d55896e0cec50189fb00520eac10e8c1118f23374334866701d6038c8d3430b802e005400c803700c600cc51a8fef134a0cec1d680e9061628b46aa896d18f226ca6aac3cf0dee4bda185c30b141a33a61e78a118dfe4bda185c6630032005c00a821d256500ce0318007006a00dc0198a11082a0e32029c2630dd500ce03180a5147a006400b8015006625b4029830b145125c63b88964861700e401b830b145a184e3768d9a86170ebc3ec89d117a600e400c8017002a00dc1288859137219e4064c7470d71014e1eb8019002e005406489c108360c2c4b8890d115608741d7833b0fb2272c4e889c913a633dc6728cbf18be2e3c4be836f06d60644209806705aa0b7413f92f319ba199c5ed8053213212dc27e81df0c26197a029c92310d6014c07484ba8617005400b8019138208741d7833b13f600a43ec89cb19ca0dbc18592f30cd2199c5d080e323490c2e00a801700322704399816590862022064c21d075e0cec1eb8a0300521f644e589d11392275467b8caf19ca32fc62f8b8f24fe0dbc1b5840f14622e946f9887311ca228c4938bdb061603a406d816501921f2434c848b0976426480e832497b7110c1d081bf103528c639f8cdd142b14e43fb430b843a0c2c1d787d9139632bc93f8029067633941b5840f14061fdc39f8873111a272462f836f13a625f45c789fb142a03bc05d926b1b19285667b8c1725610c2e1d7821d06761f644e58ce506d6103c1b78caf24fe274c4be89c9171e317c67b8a0313f600a43fa92f319ba19a43338539174202ec93591c8806700cc957830a81930cec4fd8029123649f43338ba10222036c0644a058886044c1d048f18fb614fe74e85c8861700cc0528a3d075e0cec50189fb00521f6c4e589c913a632bc62f8b8f12fa1fec3fb904b1fe6364c2068733061628a439f8a308a170d9c60b430b807200dc37d86ba80670ebc19d806307ae029451e8019002e00544e0841b0066260442192c5143a03a440586031bbe2f6c5dd89cb1392274c6388ce518be33e44be85a906de3fcc6c982d9061624344a4841300ca063432f814109fa161a185cb8f140627ec014915112ca07ac0f68441203a411c18544a98826216c4874033879a018c20d8033002e00dc19b92f706060a4437a844704d10c0e4218d8480c7029450a830300c6142c5048a3d0032005c00a89bf13824b9c4d283af095214fa429c4d5179d12a621d8a0313f600a43ed89cb1392241c62f8b8f1a363f6c40c8ceb095114fe00b801500324b9c4d283af147a10ec1a180350066270c13783cd188e0e84087815d0bc21f6c6aa8a208a17006400b80151382469451e8015002e00644e089bf076a4b9c4d2843b068600e401b80e9188e) (ReplayFast.packedGroup 6 0xc240de8a41014e00a45bc8a41140204641cc92428dcb2e240878a9116da2a9405b80b500de3a143ed89cb139233dc62f86e50cc219dc3408aa11d5e132c31685b3102e2a543b493571bc11b965488b6d154a2e240878e850fb6272462f89cb18e216f404b8e5315423abc3168e4f152a205c3b486e51ad213ca372c10f016602c404a806f0dca16cc2658117004a2a0413183cd02bd393e08780b30162163425b8e4e9ca72a445b68aa51712043c74287db1392317c6a589cb195e290405380951402394c5588f310c5a206c40b8435037a1da418491c70e66227c3fb8401032a46e454a858d0c1e00a42e28b7909a62e94372840d08122a245469359a01e3fa413151b9a37218b42de809709e61b942da811720de2a0454680f7201e254a8e3c0b7016a1f02798ce5315622e240878e850fb6272462f89cb195e02dc05a86030fee1ccc3168e81102d394e3ac8b89021e3a143ed89cb19ca31c404a8093012e1acc35a84a7041e4d648908f31152a471c06c85b11ca53cc605980b10b1a169c06c80e91e614d6635a86b3094e043c05980b104664d6454a858d1c9f169c06c81591c9d4d66262895301fa471e8e38a9c9d0b02cc0588e849adb129c6b687f6a6af1ccc3e04b89a6b22db455285bd0c5a2e242e385cb09a61f5c4e48f3b171e4d5c9ad824714b94d6e3b486e8a6b32db455286ed15222db4552862d0fae3cec4e48c5f1a9649a42e585c722ce1f242ca8a9510360c249ac86f515094d665b687d71392317c75789cb19ee16cc54884d9154229040538a01094e1a6410a884b1f8e2de29abc0b30162024c1d483b515024d460af8161019604b25b6c62d0fae27444e48bd316da2a44785cd4b18be290405b80b5014e280426e8dd70b96489c3e485950b261da43b5877510361b2c55481bd0e8e44e478587c096db2a845b686031cfe4d345584b6d8c5a2a843eb89c91a9627445e989cb19ca025c0498663016602c404a8b6d15024d442da80d9020644849ac810f02be0ea46de9356a6b31f5c4e48d4b1d26172a9abce931a96317c52080a7140217142e586cb244e16542c983070eea346c42781bd10fd2db655087d71392352c40985bd0126025c32793510b6a497c5b653558bf63eba5b6c12f0fae274c4be89c918be272c67b8cf10cc6290405380950126280404b86950d321ccc16d8faf16da2ac47288f790e7e18d468d877700d22e944a68b79037a28247e493538b0e19725b6c06d00de203c2fd8b6d084209d29a8ca950b1a3a4c2e2534f8bf23eba9a6c62d1482029c50087d7139627244e98cf1195e317c4be8f790fee394431a8d1b0e821cfc3bb9309174d4d2e08185b4a693097414a53478d321f2c1b74fd7816a02cc7eb5345866e1efa7f8c4211fe129763e68a5ca41f2dc4907534396223dd45855341857a1cba99cc38b070e069499c533f869a0e1c99ec41d083e01f299dc34f0cfa0e2c1c386b50d6e06942a8933985e201f299bc3090c5a20342c681bd0b8a159c6df533588a21e5c41853338dee31ba964cc131a96489c2e285cb0eea1f242c985952591489e6098d4b244d4cc620c817303554cbe16d835f00d237cc48d89ab0d1e07c43a1867117414cb633e86b8a65718f40bb85faa653177c2d953278aa606a403e532588462022218c7550862202a991c6f52643097c3714e458e7e391298fd12d0cb2196c2c1818d174d4c76322931b889e20aa98cc83725831e6c96053179076331298ac843066e1f1a989c3510cfe0d3c534834d2112127c37086eb26231bd4131530f806200bc34e530d88060d14427530b80d226ac3a14d6788762dfc1cf87691acd39ae73585faa5ff2a0400e801f0036260297bc6090cb54ba60d28106a5cf4b841cf83a104a2045c56352e19672485458152d98e3a17fc7d752d1816a02c414a87e705214b1e1238291150947ee24391faa543129c2dc80d9028213e45484007800e4a82932c00724c904de00381368ea3001c3a84b9b800e2e6a866c007219933360038ccca32f001c8cb4b8d800e2e3287ac00721e9424e0039092a11f001c8474fd9800e3f6204dc0070135419e0039066a11b001c8464a49800e292204cc0070131011e0038046813b001c04e4049800e0122842c0072109012e003804a94d3001c53450a3800e428a02fc00700bd273600389cc9f87001c7e14d37800e34da5f3c00717cd3ef60038fbc9b73001c6dc4d27800e349a65ec0071979365e0038d9698eb001c63a4d99800e36625d7c007175d30160038c0480fb001c03e4bab800e2eaa3aac0070ea94b163318eaca57b054c23c52b3907a32ea957c1a9033a0fea804c7d12011407e657891b0fee412c245860b0c0e407a8e1c5510995470626585b8a34f001c8d351b78a86148a82ac2e320a9469e2ef9084a34b066c0be517f9aee2dfa8b7c2e1057d45b60cf847ea1f7068c0f350d9833a05fa835c00712a636644aa5027875e0cec6494f5f87823d7a804c78f0dd540161c4838d079208fa7dbc34d08a93ece1f181f304b13eb63168658972b12e42588b949f2f185c407901b0b713e2633f877d0dc93a762e485650b8d376e60789d71bb53976127919d0d8d38ce10d8ddb842a2e5a6dec217067e0dba63fc0e918fd363637f87f09a4b349460c4d858cfe1e4c1474d558f1e20a263fc4b718fe28d2512c04f1449)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33dc342868712a61f443308ed91e460e2c1078699094e16e454a8f3598222a42791cbd7012a024c04b80cd26a93b6655088f9155a19fc55287d713a22f4c65f89cb19ca33dc4ea86850d0e254c05c87030cc20254049806d012e44841218ed90e7e1d047918a850772293410e86991cba0dcc44084871c8d220650080a710e6290444089958496213a1b9cce5195e103c4ca8372910329040538a0110e637cc42788d5067e0aac4404f23816a02c404a8f1d84d20a4276cc8f9155a19fc55287d713a22f4c4e58caf19ee1a14343895301722f5c3308a41016a02c405380950126280404b87f71cda1a54424821f042e129c29c8a850522091c3658487174237cc3088a951d8b3ebc74dc5b9019a17ea6fbcaa111f22ab43308ed897af23e4556866117ae37dc74d8aa11d8a19fc76ccaa90d921cd47364ec591f22ab45eb8ab50c521f4455287d71392317c40b881b0ed610d455486870d0a254c84b906f1fda2a3274dc8f9155a2ad43148e951db537de54888f9155a2f5c55a86e5153218a433080b7016a02c404a80971bee272c4e48cf718be205c40d8769086a39842d98a951d2a2a846f08c110e661cd410787c30f822aa433f86870d0a13d438089530bb60484134906f05222a342368f449d2b19dc33c8f349cc302dc05a806f1ee61a8435287c09bef23e46f4c7d7155937663eb86071bd12f5e3f98bd71bee2a946ec8a909bef01b4037867f0cee1d9a6ecc83d17ae376405b80b50d3e1f143b488f9155a18a43eb89d113922f4c6a592291bf1376647c8bd70e661fcc330806d00de2a843b38f7323721a1c3428a9512a637dc2d985b901ee17b25ebcbd7107a23e455680b7016a02cc3e188250fae272c6578dd90ff52f5e5488bd70c5237dc3038a950b6616e447c8aad15321f5c4e48d4b13a22f4c05b80b50bda03dc5f78aa524521da441e87c29c2348bc2c34c2391f235d45564bd7893a01bc26586a1016e02d43e088210f8d23e647c8a90938f18a49a748f991f22a8433b86790df2271c3998f1d15623a6c6118a990bbe2a5430387f713b6317c7088ab510722f5a708c06f012e23e455086790cf614945548677154a1b643b58ec4984723e455086770cf21be45548aa50cc202dc05a84dd18461f1441c8ab50ed63b647284c2391f22a8433b86790df2271c78e8ab1012a025c3ce87a117ad271e05b80b5012a025c3e087c710721e7247cce9b0db2198404a8093012e01bc3458c23154a271c2ef91c315322a4406c907b09ba1a1c342895301fa44847308e110dfe23e45424e61812e025404989c700de1b6474d868b238641ec343868512a6033496c4e11816e02d43e087690efe1b1455a8ced97a627c472849c7952a2a4474d866119da2aa43648e9518222a644c18c5f133638444e38ab10e6a46e2708caa918462a9434586d90cc201b403787330ece262455a876b102e1c3c2848ddc99db384474d87e10cc202dc05a8ced1cc21f0a676ce110dfe2a1474d87e1096e308c55286d90cc229040538a010ed21dfc3cf8721156a201c55891b91bba181c3a0881717723c8c4f78a9912ba178c2d48ced01ce2a02715c58d221938466118aa51d3619847088a991d2a163426e8e2b0ed21dfc79f862d156938ae05b80b50f821ccc3a48d9f0c0e2ac2708c661016e02d47088e2b0f823986399874923722ac2715c0b7016a1c647c24e119846198405b80b5012a025c5548e2b23722ac441f89891cc1308e3458e9b0db2198404b806f0cfe1a043798aa90d92308c70885251c562ad43b486971306317c762cddd102d384605b80b500da01bc7628e10a3873dcc2dc4e9b908a3a6a7f6c17b1ece17fa79bc17b0bfd3a6e3f486f915421fa43f686d90cc202dc05a806f00c21bfc5528a8515223dcc2d98a95096e3cdc55891b90e661f0c3b48f230d32087474d4f239306304c7914f37a3862ad40308aa515221b6433088071e6e1ccc7c6869509a613744c18a9918be3fb28e1c7e90db2198403780610df22a945508a911ee616cc54a84b723862ac440389890e661e7c54c8695104e16344c186291a96375a8e1c6611dde46e63038dca9ddf02dc05a87330e6a3bba6e5c4b71b95430e06c81409ee712742654f31951a379e05a80b31bcd3bfe67b89669ca712748e14bd7954a198405a80b31d0a2f5c54483c51a0e323424184810fd62a1420a84350df22a345508a910686394c54085e50bc62a5454c858d09ba4a7a729c3430762013c1cf8f0911f638645e98e1315312f5e5528e5317ae2a62769c481089610ca5ebd27315023a1419d83ad1bee1984413882b0ed210d45eb4e53954a3a1436c80950126025c0378e530b1a2a547d790dd15222a0426e90310c52355c7b985f89d0b02d4058824704a22a141e786ff0531394e19d8661016a02cc7298481105620a41e8877f15022aa4918862925b9394e19d83590fe602d4059806d00d610d422584330906246c47b8ed29c9f403c1314b898b7a2e241d480b30162025404980970b1a181c5dd80d902b2043c09685c701a218a49aa4d698c062eea5c4c0b30162024c9a84b6d867e430a372cb6d154a1b943768b89021e02cc05880950126025c550862d0fae272c4e48ce518be206c6b487cd0726045c540815f02b20f0c1e680d91dfe44826b4caa10fae272462f862d15222e246a5881b102e) (ReplayFast.packedGroup 6 0x10a405a903923ef210c23f5039902604ac72f87d29f6f083c7364e5f812a024c7db4e498d1639fc724499393262a5436c868b00d601bc72f89f91d4316d442290389d0f43bc4ed4c9d993a0e8a72fc84513262a542ef8a991cbe204c7508e869e7347dc84e4ea1816e02d4379877d0f89397e4c98a950db21a2c095806f108a4d3c72f8023099646a42dc4e5f9cbe204c05a80b3012a024c1e284811d42120a72fc5e51e72024c5528a990c5a2a4426e8a81012e1b6404a806d00d601bc89081070b72132c0128243154a0254134903125a2397a801c33b20054d3e3458993152a211479c8813012e024c32786d9012a01bc2d984cb09364d3a81cd0dd1a0e041a4fcc02313f13ce636c806b00de3e9c2ef9329219e341c2658f158046041a60ad0cf024d207670d881c9327264c5528c1515624d6c30387f713c2261c4ae8a91096e3a1681c85a2982b264c5528841198a2a1404b809501263c548908813016a02cc60a848308360b5c5464c1587520f44540833b08b62a424c9c097012a024c60a8ab11e2a44844208e0f1e72204c05a80b313261204241841b08a9264e1d48e850676264c9af4c159e72025404980970c0e21149b483a9078a0f3c1e89121150a2a0419d821d1d0a3afc60a935ea6d302d40598481090610d420093679dca206279cc663016e02d43b48f39156221143e1873323722a42912c5e5244940be316858d0c0e171481787f6a6cb025404980970c523ebc9b085faa6c714f429b865ea39b18c48e653618a424a7a9afc6630d8d4d7609587d2a6b71bcc79753518e6a19947138697269b10041078386a65f07ec11f4f39907e3ce296ec0b501620a6c0fd8298a5b30a6c14c81fb04854a7e049806b253e008415e817ca53f0254036895302f60afa921c49f09e948be41f91c78e92201a8e1c6f71e3946a606787d2a21b18b45df8b732139425e06c836d02062a227f6c0b7016a1ccc39a87c10dda2a827cbc02102f93e1640d81bd0b8d3e0630887fa9ebf183c25985a29e8b02cc058806b02c2057c065810a9e7f16346b04f3597a21b2a792c4b71ac1322e05b80b50f0a322a76cc6ef0fd53b1626e92c912613a562b491a899af352c62f8cd69d2708cc1c64e2393de27b44ae8caf1ada168a6fbc7c90cce19a471185a69bbb04ac2fd87d3069a3d72611c0d51eba307e1a9895297df04241c64bd7869a0e3247cc5210bf11a7e3e28c5f1d1111b63958aa882571a7c54a846d15422a4425b88f9155a04ac5588e7f0cc22f5c3ef89cb19ee1a543998843100d2f5e0958ab111f2307c5564a9d83b6196a478c4a109e921963eb8bdd0d311a7e037846d1ee61a7a38ec73318851a7e0498095012e3ebc0958ab108da39fc2dc8aa10b66218c343868512a603dc54088f9155a025c04a809301fa44841dd87d71396339406685ff0e3a3e5c407833d10c911b633b867902562ac423680b7016a025404b87590f821f1c41a879c88db308c4f788f9155a19dc5528679155204ac5588661016e02d434f87d713a22f4c548846d0bd613743628e5b0ed22ad441a87c288db01bc04b86790cf614940958ab118862ad46ee8e95102d04ae236806f00d61fcc478812b0c4d23c635e86771d5d04ae2368a9d11f22ab42f585bd0256180c3e8809700de2a944788aa10cf219ec33e852512a6180478280cd151a1f5c4e589d1195e2f4c3fd87fd1bee100454485b707120f0c2f648f191f22ab423685eb0c064d343eb8ab5139632bc39087f691bf05ec1fe4721907a3bba236c06f0e4211b454a85b317ae3dcc2d9849d11f22ab404b867709ea17543eb8a9913a22f4c6fb446d97ae0254049809700de3b6447c8aad11be2f5c3038599154235d44f080950126025c3fb8faf0e6a17ec554846d1f1d237e39088f9155a1f4433085b5152a181c4788a8111be0ea41dd83bd15122a141c4838b0802083c11c8aa10ff611b44f08aa9130e2e2639a869691bf2f5c39085b5152a181c47c8aad012a024c04b806f17122a642c687db139631c42d18bef11be19e476248df91be2a525f7c67b11bf237c5504b8991f22ab46428bd70e42175425085d90b6a2a5430380950126025c6578e9312a603449aa48f197ae02cc39085b5152a181c47c8aad016205840ac83a9021e2e245f78aa50fb6272c65788f11532175425089531d2719f43438f81154123c647c8aad0b1a3a4c4784b898e4223e4556812115323c945c4472197ae0254049809700de1c8476cc6790cf63b16292934e9ccb22340764e61816a02c404a826907660ebc5428f5f151137de33b8aa50cc22a4426e86c50ed23982390cbd711f22ab404a8093012e2a846fb867f0d0e1a144a987d70172272c6578ce51db20ea439091211d8a2a5479a8e6515323cfc54080e91f5e2f0c546833d080e0db279fc12125f93cd63078f238e7e1fda732c8f9155a1f5c4e58c7119ca32bc93f8e6501d6163452080a714023c8c5ca8f349e4703ac67b86611482029c5008695265e1a62732c58d1482029c5008dbd1cf2169c308860f1cc904360a9810c9d8b025c04a80931bee1a1c791868512a62f5c7624f2380de3dca390cdf708db1a1434389531e463b645eb87d1016e02d404a809300da025c1e0823f071a3ebc2fc871d0e4211b43e14f3591f22ab43eb89cb19ee198479a4ed9954223e455687d71396)) (q (ReplayFast.packedGroup 6 0x2445d2884b122e086c0888347213204f41d082d5059602f41f084449103045c84e8655027d1a3633481eb0d2d11b600c8785156906be1d883b5150a4c5c5564019a6d2274465f89cb19ca025c04a809308da44844c98aad014e280470a8a8107761a34542821d00321f243e692f310ca0dac1b78ebf05ba14ec24580e500d221dc49488e70976013c91990988033025c04a809308da44843468a85043a4da44e58caf19ee29040538a01035e2ac4825927f146249f443980190682213c5148a90803328040538993155a025c04a809308da448470a8a8107764da44e58caf035e2ac493f904b19ee1a345428a3110e649f410e8ce514820dbc48d80db003106be34588811d5e264c5568097012a024c236912110261a340d78a8d150a087470a8a8107764da44e58ce519ee106c701836f1d7e036454a880f20b216e2701c993155a025c04a809308da4484409868d035e2a3420d8a851c2a2a041dd87cb1c924bca440c097012a024c236912110261a340d78a8d150a4da44e58cf70d1621243998881156239fc4eac41b101d22064409369139633dc04b8095012611b4890868d150a212410e8c530a76198c70a8a8113a625f44e88bd3195e29040538a01209649fc93e891b1be601a41a08ba1129a121c51486c50eea434c2c381db0c661972440d369139633dc04b8095012611b4890868d150a212410e8993155a314c29d89d1197e2f4c70a8a810776198c72e8813035e33944ea87cd09160dac1b7840105ba039406d88811c921cd4558468d93262ab434693691396025c04a809308da448419e8f010cc6246c4e48c5f1c0a38545408ce5077637f47ed8b8f120e2904053843b16fe0e8485490470ed6380c5bc848b114a235c4328cdf24a60f8a780c993155a4da44e48c5f0d1a381470a8a811396339404b8095012611b489083bb1bfa3f6c19e826b171e241c52080a708762dfc1d090a9208e2de443f88a5118a337c7d94e058c6241ba346c097012a024c236912113262ab470a8a8107764da44e9897d13922e3c62f89d11ae604ac05a80b3151a3c04558868d0c6233ac6888d33102e10d455287690dea3cbc44f840108f21b8c548824722a604d4702468d93262ab404b8095012611b48908e1515024da44e58caf1e022ac493f904b13922e3c62f80a714023f5c39f8ba50d1940e63bb901b90320c149af468d87762904053868c9faf412c1dd8a41014e28043fb860b174a1a3619d8a050d193c0604b8095012611b48908993155a385454083bb26d227245c789cb19ca1a2c05a80b308363c048fb868b1cfe11844054f01812e0254049912108360cec73f80b5016602c4036806f08f210d41cf82470522083c121836f1d7e009406c91c11529385604b8095012611b48908e151e020cec54a812f26d2274c4be89c9171e317c4e58ce519ee264c5568a41014e28041d78ff31fae0f34542821d06de03ac0718c171236215444888ad023a077c9358d1116f13f5e4c98aad012e0254049846d22420ebc19d936913922e3c4e58ce5016a02cc0588ebd041e08745428291048e0e7c1d18435021e11e480d81569e032a549b489c91a96317c31691671a360e642c6862d26d227246a58c5f139629040538d1b102e246c3318665266d385604b8095012611b48908993155a0ebc70a936913922e3c4e58ce5012e0254049846d2242264c55680b5016602c419d8ebd041e08745428291048e0e7c1d18435021e11e40ab8401212d3af619d80b5016602c4813836f0802036423c8f0102ad385670a85e1153218b44c98aad26d227246a58a912416166409789d312fa2e3c4e58ce5012e0254049846d224229040538a01079a2a1410e833b204e0dbc0c891d501de22244458ba104920e7c2208443239d38569b489c9171e272c6728097012a024c236912113262ab43728a990bd63bb419d8e15079a2a1410e91d09c2b02d405980b102be058408790971c2a0e82236c993155a35ec75e903915622aa439a8665269e2a54236860319ee264c5568e6d0d2a1b2492f4ebd93262ab43eb89d113922f4c62f929f0ed23af440c8b7f150a10d454683c11fad4a7e0498095012e11b47d78603025601ac9b687310bfe4a7c011902d02f94db60498095012e3ebc778c12b0a423d3a72fc12b0e521cac9b09365103641bc21a8ef088db32bc81c8ab102561fdc3fd8f7d0e661cfc3a0840115524da44e889c913a63c0c5e98c5f171e25f46c9846d075211841e08a851cbe2a345c08ebd069a0fdc9b087289cbf3fcc52080a71402488c5bf83431be6411c4b2446da69e2a5481c8ab1102602d40598095012601ac04b8479086a397c68d881b071217ac31480fd08da3ebc9b5c17d0bf54d3e4c98aad1aee264c55690391562181c037806b0b32189c09580b501664d3c20a834d08da11e46a183a9150a1f6c4e589d1195e2f4c3fb8f7d0e662aa41fb8b8126c21ca475ec7690efa3af45525361812a024c04b93611f5d11b64c98aad012a024c04b84351032206c3b486291f5e17ec1f98dc502561fdc7be873308d94d3e81c934f15614da64c98de8a69f264c5568a8d1fb6181c40980b5016602540498b7f20de1154318934f075211e4200935b9b8a1fea9a7c43b0686181c4c98aad1482029c50087db139627246578907171e1fdc911919b208e1cfc5d350398166) (q (ReplayFast.packedGroup 6 0x1b2c55a8a5d0ed237e44184c8b82561f4c64580c980322a84095806d06aa0d4c1a68953047a131406446538ca62ad43c280950256006455087d3040a340e37686e2840b08141314c8b951a3d7420385ff1de22a22329c2cb155a2a141d987d9139632bc3fb87f90126025404b8faf0802180c5568a8507661f644e48c5f1fe6272c657801915421bb469a8aa91a06322c54086531521340e00c8aa11a6a1bb404b806f1ca2205c54c8629139e399a645c0191542290405b80b5014e28043b4877310e21f04544810319160f0c358838e8ca7183430583b30fb2272462f8ff313a633e44e88d73197e29040538a01009e194c3b9877116f22e9416c886385aa4262329c603102e194432985052542141a165ca8500322a84095809510c6340c55286ef0596134c3738e0504c5357652e8e82906707ec13142cb950a218c6818aa500322a8437785df15322a444198a81009e04ac1658ab50c5a357428184a70d6e083c1d8909d12d625a465f89ef04f639441238c949abb18b479c4d0380322a8454885df153213744198a81016e02d404a8093012e1be442287eb0f8a0ea41e2876904a2045c89086cd067631ae95f899893f330cc84e486380322a8437c8bac9067006455085e50d931be4969437d907643720d7c663237100669ae86c90db2006455a883318d60df40d78733101e2ac441c89f8835f20cc00c8ab50d9206bc540886310763572431c833069e0254635837f1c06098c06c81af15021b2477e8a951c6e0d3400c8ab50bc6218c54c8a910b1a12dc2d3895f17821a543318aa50f1e402424f908898d706bc54086c910660f2c1a880b30162024c0ab816113d3178c096483380322ad436486d9035e2a0404a8093012e44844f48833100e202c399840121ba0f4420d8a95151a2a4425b8c6b1a062a12635c3ab043a33746358e7693d31b2400c8ab510761b240d78a8100322ad41e889e89c071b240d78a81016a02c404a83d323860a6a6f3c1fd047d377620387f913c233c46f746c98d9200647034d9d896e083c2d480d9071d322e3018607152a040c2dc4721857a1caa364caad035e2a0405a80b30d922ac44fc87210786120c20083748e43006455a8097012a024c89083af156206bc54089e9079a2a143908c8493d302d4059806d00d63b4c241472199ca32bc4fc8019156a293470a87f88e3b31c467b8e848d932ab45488019156a3a5c3eb89cb19ee2aa4332868b1cfe201c39986951bc2129c3648a94835f1c840d78ab10e3a2f044e887d7155a006455a80950126025c64584011f5e27a489084071e6127a636c89e91bb9322e39081af156227e48eb871c93f300647778ab4835f1c745e089d10fae2ab4390868b1cfe201c4058e0308021ccc0d78aa5012a024c04b842922420cec7d08fa915091c8638e8bc113a2006455a87d710762ab238ec1af154a198c00c8ab513f21c7441e8ab100322ad477786968e3b27e45588019156a02540498097107a3bbc6ce871d2242087454286ff155a0eec6f6471d835e2a9433189f91562006455a883d1dde1a5425387210e3a379c7578aad076a322a757c77f0256024c03580970db24ca45f88f1f0c9241fc77885fe991727e45588019156a20f46f38a8d035e2a943318eef0d2a02d40598c8b155a1f5c4e589c9195e2e3c3fc840108fe325c21a92151509379e20a8de69c93138c94a4e3d8efe20f470cc44b105137b62cf889f151a100470c472193f22ac45548ded0e41386641e8de69bdb1cd430186d91f051c864fc8ab115521cd4345871d035e2a943318695094e1b2238ec68b0e4239fc5488a9500322ad439081af154a198c38e8de08e432a540d78aa50cc6006455a8ab10e4220e47778dec9b3b006455a868b016e02d43e2877f1b391c8654a8019156a2ab43908dd89c2b2a342008de69917083c05a80b301620f147f78d070902120c5468e19086a0d0c2008a990ff2045c4f08eb707420e9c13692c693f3006455a868b1cfe322c5568833100e37dc39981af154a198c09780950126025c8908849181e1a54542820f1c2a1a2c035806f25a22a4425b8a950b6a27e40834e15835e04ac04a82691c0b08143e94e03812a024c04b8429075a4482645c019156a211c00c8ab50d1639fc6458df7906e234a645c019156a1a2c73f871d012e02540499121191606bc55287d7139633943318695094e006455a868b1cfe20dc405840108362a3419e92089917006455a868b1cfe1c740d78aa50cc638f20d7c1af152120064e48b8f10020e8a4c9c33b074522064f08eb707451b262d9907b0b7111b6089813e835f006455a883d00322ad41658aad0f0a06bc345812b016e02d404a806f0f8a1f0c37a8733150a0ef402786c90dd631641318025040a1f7426589cb13a231c465f8d7304f6086c2368a951bc212dc8a58df688db1a2c35e8eaf08da16ca364c4d3009e0ef40d7868b0d7a3abc3ee89d11392274c65f8d731a9633e413d85050a06087444084a7096e2a2454c8a9509de16cc71b846d976a1b22165c839191506be00c8ab5035e2a44123812b08da1bac37184d30dea1bcc5428aad0492093402787dd13a2274c6b98cf90a0a140c2c185850956264c165813e932729040538a01022604445e742cb8fba274c67c89c9171e274465f89cb120e013c00c8a41014e28040ed81dd16f2) (ReplayFast.packedGroup 6 0x17e46dd93650e55308e036873306ee0064550812b012a024c04b87690f4a394440c88170bd610d43148faf0bf217ec6dd849b26ca308c1fb84010d6a3326107902698b72ad43eb89c918be01b4399837700322a8409580b7016a025404980970df61f043b48e51102e17ac3148faf0bf217ec24d86b5045a254c0bd8b7f151928066dd85f886ef0ddc00c8aa1025627a4359437780322a841bb86f915590dde00c8aa10dda0dda4d8c62d1e150dde1bb8a99154a137400c8aa102561bec4f48a8507662f1435c820f0fbe09445208a0113a2272465f8bd3171e352c36586cd0f921f2c335866f1d2a46743bd92ad13612f1600c8aa10c5a1f7c4e889c917a63c2a400c5cb1866346a1bbc01915421be437d8aad150a0ecc00c8aa10df22ab43768aa50df62a145e28a8918b609440958377021e20043ee437780322a8409589e90d7202cc05887d306fe0ddc0ab4c5b80322a8409589e90d72083c5568a81009e094464f4bc580322a8437c8aad0fba272c67289e90b7a17ac095833b18b62a5435c8bc50b71316e00c8aa10df22ab43768aa50fba27245c786fb150a094419d83a3073e06f421a8c5f13a22f4c4e58caf0b7a17ac62d8ab10c0e332441e8bfd105133265568ab100da10d41ac8a410166029c5008ab50882412c3fd840105ba28f485b812f07a9316e4f48c431086383c55a49e980322a84399875913d12ff63b48e090d8d29d60278cc91d7d27a60368ab090af008c0be46d98df230b2036c06d26b90b2e3038edc80db01b455682cb1bb22a52069c40714e901b619c82cb152a181c04a8093012e1b640108023019e0d540698351151a448420387ff13c223b40368a8101d20eb41b6406d80322a8409580b3016201b40ab815907a61f9c11e8c028db3006455086f9185a27a41658a950c0e0064550812b012a024c04b91211d521b6454080e91bda1adc2539155025627a4754801915422a1436c8a8105962a5404b8095012644846f686b706720edc0748607148228046e68c5b2086101c2068213151a0d4c4a98263090a2ff44ac895f12c62e3c65f88a109322a44373804f154a04f41288111073e09f442b82fb11ce0c926f6c0191df52ff60748a41014e28046f185a9229e12cc54846d985960f44035810b016602c404986d893d30b2c54a860700322a8405a80b1012a024c04b86fd17fa44841e7829b041e1fdc4f088ed18b627a45404c5b8672307e1d68ebe93d301ac5fe810b016602c404983d30db33d144f4815686f313142dc42cb80322a841bc8aad0596025437e86d9016a02c41e7829925ba09a25fec01915421bf405a80b11bf50de604a809300d6025c1bc9121183e2a046ef8bfd139627246578c5f1f5e316c0838275019e1fe47018401151a2f0c1fc8629086a112c40d8ab498b7307c36c8aa5012e0254049837922422a045fe8ddf139632bc7d785b90faa16d42f68d3f13922e3c62f8c5b024e315c55a87f9081a3f5c6f4c6311a65316e0498095012e307c54083792242377c4e58caf13922e3c1dd833b0126025404b8faf0ff2380c2008a8d06aa316c08792cf1e85307e16583cd00322a841658c1f045a1b64730820f012e0254049837922421f6c4e589c919ca2e3c75e4c1f85960f341658019154202d405886fb0535233e1e3838a86f3006455082cb04720de471b87d7139632bc3fc840118dd0de636c82cb00322a8409580b5016202540358023004a131446785bd0bd616cc2dc85e1020e08e43e983791e39233e00c8aa1098a1f5446785b30b72307c645c1030bd9307e00c8aa1098a233c2dc80d90b662a6401186d9154a0b2c04a809300d6025c890810702a62a4426e87d7139627446728bd30df61b6455282cb00322a8409580b501621adc14c820f048e1b2c3e583af06dd2ff64b08de913c1233e3018dc68db30b2c00c8aa1183e322c01184c50db23bcc5568097012a024c00c8aa118ee448409586f10d6e083c2dc80d9119d1b6636c932917f9322e60f82cb00322a84378812b012e322c2798df499170b2c6458953025616f42f58def1bda2ab26fac7850dc137be8d48fa69bdb307c776812b1bda3d4a645c01915421bc405a80b1045a4d2260fcab505960254049809726ba381c8908c1f0046009464583569bd333c46ef4c8b80322a8455a935d012e025404982cb1c0e448460f84c500461bc46fa83eb07e238544f08de919e2322c6f78aac9c2b0b2c05a80b300d61fdc30184790b720f340834df580322a8455a935d012e025404982cb1c0e448460f84c5004601ac6fa8de90fee180c2d985b91f5e041c2fd85e11da137a6011801915421bc409589e113b633c462f88170ed21b842778bfd1bd137d604a8093012e18a431685eb26a9307e6118df5151a0d5460f4df5812a024c04b8e030876276c62f8faf1a36206c2f58df49c0f00645508e37098a31da6fdc2391bf5380e20387f898df0f041c348cf875e233a5fec0191542025c36c8c6f0b7213144a984f317f931be00c8aa100d631bc2f285af18ee041a637c01915421bc40358cb718de0f4c0834df98c5a4272645c6d90c5218b454c8fa70bbe1fbc77a8c0a8ca70b6416a827685970b2c5568653154a2a141d987d913922e3c4e88bd3139632bc128812b012a024c04b87f90fee1f4c30183391f5e0e7c21a8c8b155219ac42c92310d8e)))) (q (q (ReplayFast.packedGroup 6 0x300600c8c00980b00646024055803201525f9c01917e501f600c807c975700645d5475580321d52919c2dd260143661fe83f7039a4362904c58f0b222f42903c21f181e0b741b551f780320ddc00d801f003a012c37451e78032186430a807ca3af040c0d185b4971319945c451d185da090a8e7c67b0cfa26fa8e1c019000e2024177838c8017006400f800a9f3f006431f86411f3d372e39a8dcaa38315442a985b8a373006411c92870d6e154499c51a998262e3c72387cb074545be00c933ca2ab0bc4177838ea2a703fc1e1905a9bab1f5c4e9897d1392317c4e58caf0c5a16343038e512096196c6ea8d93103628241848d34a29f181c7be4c4b8032007c625514b8aee180462b85f9228f067474b51458196049a43dc1d510f53e567ca8c52a26f12fc89b865c9a13136c2c1850485ab0eac1288663043a1a644c1898d18262e3c43388f326be1b2c1cf83a31cba09dc1b5836f0ace06f416a819112ca342289cc7d10dce417c18e8262a1f3386c9af50f58c2a17fa859c72f0e520c6415f50978252075a848c019003a006c00f8956a0f71ca483d872ca11700643bf908d0e5a20a483dc68720f30c5c15f50778032186c30e8007173510c600c8431100d41660d38388a0ab00644208b8c8a6b27bc4bd862d1ca2181c7f986350eee19647bc87fb0fee2de429a82dd174936361e788451b19410e2b9849f0a451476012851d058140460b685faa0130d541a989a49fdb1e6c4184e9783963a5a7c1c1d51f053f5e25b84fe9f67199471387351efa1dcc34b8e45032a0b645d2863316f13ea60b983fc9f431dac57b4f83839a17ea7aec25104aa08827a9c78b104d3d3e123935e9cdf19947374f45889e11348904f3b824a026279cc1d101ad3846303862d177216344f789ed13e625744b48caf12fa3a3c73c85c50fee1fec7d684b90322138c3a08e109e6315ac2564f2f93da2dfa78bc43b06863c5a78dc43b06860e9a08fc11f01313c2e16b8ae89e070a743884f018ed23b7a77ec91b13da207a76fcedf1ef93bee17683f69deb37cc46a82a69de713743b58f8c9de3199483b4eef89ba3e32776c58d1b3d3bae1a18ae89da715142924ed18b1a3b1e8f587f69d7b2c1c10e8ad29d5f18042fc819d02f93aa603b86269d2f03440be4e858032006c9324e7f8cc61a525ccc58f042e2e62733c2b707ed39865fd86010bf206742a786269cbf163474f87cf09c6138447f8f109cb7190c3ca88269ca71e5c4144e378032007400f801b138138ce10e8c7a9c2b0c741bbc01906ed359e1a18d6689cf1f24273445b876e116a137c35904dd2ece19d8bb29c1f1c0c83c47538e721d4a704c019033201f2703c7cb2619372e3318dca9c0300bc7194b95805e2e526fdc043254537d61ac82d69bdf00bc8a7426f902609ba6f6c041227137361dc92f297670eb45d94d358156479a682c7d12021316e515914698471d6c92e4ab58afa422a558c66b1cb52ab63c493229553010c9364aa58d064242550c68726812a663c790448913122494041f785a207da54ac67b21f12a4618a9144951b15cc9214a898d4a394a542c20920a92a060fe916e93d3034493849c78cfe49ba4d8c019003a006c00f897e908f006400d801f003a29a2372c0f701ad17ae00c8d0486ef007487a412b8c0e37aa064cb3116d6203459f40b7847a1ae205ad20706dd02c63038c7a812f18a4837401980322a4204ac3430745024e21d90a880df03642d4406d929e2de2035c3530fa5006603589e9108a01ac00c8aa1016e02d478d406b86ee0064550812b01922a2403584c51e9d01ae55680b1156201b41bb84a7012a024c035809700de2a5426486270c0e126c6b0858d15323ebc31d85f8816301b44238aac80db27a40648a8900da029e214816480db2ad45568377012a024c04b8ab10fae272462f80a7155236ec058806d138e205a036c06d0ed21dac7f68aa4816301ac03785eb0c4e16ac37240a7955a2ad43eb89d117a6272400c8aa11a6a2a9462d8a85014e26c42f540a7955a00645508d35154a1f5c4e48c5f139632bc0648a890162029c40b87691cbd29063fd865b05ba02ce504931e814f001403685370e0600640958a41014e025404980970c5218cc3288faf0ff617e416e93650e861cac4d187691ffa2592058caad0fae274c4be89c918be27446b98cf101922a241bb84a7016602c404a8093012e01bc27f911309b613745408a9907863ebc54686290bf2126c77584c8951b290405388170cba3de43bb8a0923cd0326556835901922ac442389e91562006455080b7016a025404b88430f861f1c37d86ed21661e74546841b18712ff63168f3a908f0ddc253884717fa27a46214bfd8c0617ac70087db152a272c5e2cc711d1d03265568019154202dc05a806d0e66032441e83af0f861f1c76387df0df62a944e88a8517a609445fe4953875e0db2064caad156a1f5c4e48c5f00da1ccc1ac837700322a8409580b7016a02cc04a8093012e316c1378a8d01921da46118e511032205c78187c71d8e17ac21a86291f5e181c357879d08fe17ec54a8be90bf24d840bd84c504ce08344a940c986b22ab455a826f151a2a141dc806d0e660ddc00c8aa1016e02d403787c10dda2a945e285eb1b9a1dac5548b71099203246504dcd80da1ccc09580950126025c40b86291f5e) (ReplayFast.packedGroup 6 0x18a437d8c61a856206c630942ea8871734279544186220c7c411943f8b161f0aa1ad3fb286950f601085b5283a4ecaa1dd43b0d0e50b2a1dc09f004a00849d9942582fa01e426553d9848a0094a1293d90cfa1abca1d801d02f207542fe8dbb0a321322a1dc353063650e615b820ca86f1144229801ca86b2d5c5b293d516d150ce56e8b4f16a250c65168e1b1ee950be16b90b1161950b618f83170e5550ae5738b6915fa0ee45738b5f17262da26a0c9071a81501ea038b68a853260c5e08c5f13a2206ca13c7d916d148f61a1923ca84b009426480790a86415e82b942383aa07342fe50578042415aa0ec19902f9091605082450146507422a542185ae2c3aa0fcb4116be384c591541d8c7e17e42bb8f68a8370cf46a04e059c0a1baaa0cc66b0d8d505e2c68b3d22fa2bbaa00cb2d0cd62caa9f3cb030b1a2c029e7c7d716c14aae3038b289dff203c22e8806848b028c1a98e6b07e6091433e86af0df61bb49f34245a80239ac1f3880f06a6009421a84a7279e1bfc37984cb00f6150c5508b830bf218a431c8eff041e09149559417282a3e644c38dd10d32503aa0bcb2315ce2d945b58b5716822d7c56784dd1c1e094408b83b12352260a77fc5f90c721bcc3148aa10dfe39ac1f3880f07ae10d47f7884505aa437477f9291282b27bc40d5291930e3744a0a940e9dff2d049488efea82b3e649e8540f96a22cdc5a78b1909ba2ac29e8c6991c1e2bdc10e8ae09dff2c8c5b58b4116be137483e8eff0b954f3e73583e7101e10d425393d1279e18a42ba8aa1280a503c37a8d79280d504e3eb941196c22d4c7788b66a81f1c04a06c68300d5502e230845f0f8550261e192a8a80f2d845a98b5b16ce28b46988e0ea80b2da45b587d717ba41f29fdcf9927f6500c43291d3a3a62d82a01cb510ed62d3aa00d3e527b14ffe5b48b6b27c22cca9fec7d716b54fd69fa8afca7f720644f7898719e21a643eb8b52a7f34fcc5ae53f796d221945ab53f596d22b9c5ab821d10c94fce5358b5b16562bd46ea8b38a7e31bf49f353ef84a24b7216acb5514ee2abc5ae8ae515f60cec16a53ed96d618b459f53eb8c5a2cda9f4c62d16713e667cc8b510cd62d3a9f3c26704194f8e9f18b40a7cb19f403553e3943a2cca9f0c6071ac14f7e3168b3ca7bb0cc417953db903634c434a53d9804a13329ebc387071a0f1c08453d58cca21929e9c33b17254f4631f93cf8bf2009428884caa4ef15242644daba4ee3ab42208daaa79b2f441cf53cba6f626c400d8e37001625d448c895100761f5c4e589d1139232bc5e98c5f0fee1fec6758ff320724f2639f82dd174d4f1e03e851921194f161a6872b0e962f9c7d4d16f1f514f0e0e580d102594f060b0902900ad4eae9d5935ea77f10dc21c8b78a77b08e49ddc3c1071d4ee633b85db0bb215e447841db83b6196c0df813ea76f093c3b786c6a4af092c92b537b803a4dea9dac3370dea0a625cccc11235e16a45cc85a2885f10bc3b088089abb259c47b8d5ca76739ac6dd85fea7634d3c1c6525ba4b616e29d7ce6b0bfe36ec2dc53ad9d1e2cd299cc07d264e4ce29d5cc5d0fb90d2e1a58eaca7531f4c1a7835100954e9e3e8838aa74b19dc37086eb0de2098a9d1c6770de24e861168c02a73f17849a5539d846a0e3a9cdc10300e14e6609085dca72f19dc37886e28c3f20d430f539585ba4c7a9c9c4071c06242c1ee53919886202c2168136a71f0154148538d8b6e3694083538b8a421ca29bec4ef00954de69bc937ca713385437353878d061bac3c3878900394e1627786eaa7070cd484a847ea7030c443e1537f9f8620429bec1d50afa0c7c9bdc01b003e26f29bcc57d03aa0c7c00e5377917e21ca9bac52121654dce78183f6a6e313bc278801b00954dbe00f801b003a009a9b6d1f7108e1b4c2ee53698d061a040234fbd9f7a042403b823ea6cb0ef40278cfb8fbe33ec09e49e79142279a9b0c3bd009e327a9aec56d09e54d56119838aa69f0d441a789bca69337c475f8bb30c0e1824302821f09514d062c68e9ea67f154c420933f08fe11ec0d183d100fa0b947f283faa67f154c175807d033a4abc1fc830d06a61d24160533d8e5a1ca410582be92e31dcc4b8533b889e20a2887c76b221d14fe2c6853f0fad4ce607f8388a66f1ee43d682f2a64f109c212807ca6473e9c99481a50aa201f298bc5fb0bf205cc986c51900f94bce4ef8a908c3f36e49678809100e187c00342c385c60b0a1efc3e307be0d241a5840b08122e5a96ec76b1e662162968c22b070d4b3e3af8006a2031b8c88086e6a58f1e2c00e52a385720072950c419082e01f294fc8351f452fd63328e270e6a2fd2940c4dd1d3d49c640c8ceb1b7d49be15883f6a4db1e043c1801aa4cb4994342868712d94996394872f06321e04625401980324c9a92fc0192671497600c933ea487006499d40078032001a09bc019026d1d4600c8750973700645cd50cd80324332666c0191999465e00c9196971b00645c650938032424a847c019211d3f6600c8fd8a11b0064846401d8032007200dc0190035007e00c801ea14b006485249cd803227327e1c0191f8534de00c8d3697cf00645f34f8b80323e2a6dcc0191b71349e00c8d26997b006465e4d978032365a6d4c0191b5131d600c8c749b3300646cc4baf80322eba606c0191819)) (q (ReplayFast.packedGroup 6 0x2cc42c68b3ea93f0d3c1a890849dff026c77f424581aa527c1225497965a525c59954b99f422dfaa5bc9e113b633c462f87d710322da2a4bca2d165551560d381a9071948f60509454848b525c06a94b50b62133c357854f086a1bec37686f918ce52149828245069e48f2633c2d716162c245868ad316222ba43b583b918cd526658181171575525e06a94b5292e515c2b887b7104d525e8f3844d2932525aa5acda701a952ce5808b3304de2bb2a50c8371b2d321e6438e8ea47b518c30044cf81aa48f4a5081d50be2133ca4e8b71296315f400f4985856600743438984a9573c7c8348098a8cf035c04c52159d6e33c43ec8b0d15c648545ad523da95648f40ea9467290152be9938388a8cf48f431c81d501aa153c92394910b56519c2ed8e85063e515ca5691e6a8cf48f431494ab01aa524430b9466a7030c7c9c0523da95648f4a4a84549ce71cd4739523d81aa028c6dd923d293952b64229258a95703542a794a103aa18fc226801f099552a671b8f9f294f007c00e801b137225d439a94a59b0641caa51c6610dd63e62a50c0d5293a527e011849b241d527606a949b8a9e132aa4cc83d0f164962a4bd4951b76006c9075495814207346dd8600a9230354a47c54f09a15206327945581461152a14c841219d508e19a8e56a6f31f5c5978e8f167948f6011920f848a18027c1cb31167e3cfc5b3481f8b1a48f2122c19d039a05f206ac435048a0354907881f0d4250b4a1184c51f065154a1493e1013a4de2a2ad429104a1cac1f787d2a85317ec1f88ca0a84752040ea920f01aa207c350942d2846091421a947f292615f400f93798df252425fdd16f0719207ea118bfb241e5154a1480d5048a3e0c9f08629086a4844a4985ff0ed215f49bc83f3003e1cbc4d994910cc219fc4d8881f13de374466391a726dd50a690780d5063e4844a4954238896483a5fdd20f01aa09145fd94231e6e17e4a4794930afa50a2a49c72d07e617faa47c31f16e2026a907d20f1f060354350942d291e1152a48c01b2911523e7c180d5241e1a84a168245291e2ad441188250e56515c15f82df0f85523ea1685fb209a05f403b90790e561dfc22a4eff8036002c00f89c30c763bfc013504da09a006aa46d47f291a1322907d4911f06115406a8f8329222e1400f9455104a483ca4784caa923035418f920f099d43be3eb886513922c1c8778b56a91f01ec83d548d80f642ca267c31f214e41ea06ac4cf01aa1a84a2993b2a91326f43149488a917386c5165489903635dc4df54879786518c2fc53e1803615d479b4eff8b1a4f8206aceff01a952169938d5386a2354aa3acb1d15c22d6459d9475159151b638383da81ab133c37c80d4a8832d8c5ae8f7515c9318619e9392940317742ea85e313d1035606a84cf048a10d450094410c521bec3768c6105ae0cec574544181aa51b422a80a31b760c7c26786af28825214a2b940aa21f16348875485871e512c2ff547ba1e21f5a500c6a114014d0e584934315a50356267824528f6131c9d9946d2896133c35786a1048a28043e9863f104a0354a2b8357264e520ea05838ea8f71134350947aa90317e4a3fc54309361322970d2e115b151f6993838ca8f751b42538a010fa618fc412863b0672007c00d8e37108e4dbc4dc897f1386181c2c6866b28f3492c747547785e601f2a3ac4dd23d951ce5b48b61163e2cf45ad8a2d09ba51c670d8ab080030004503546fa7ce2c0c7418abaa8db02846dd9422a19319ac8648a2ca8d70b5c5884c299852284a500c7d30bf617e406a9462899f091421a84a71f06133c9d9817b07ce0fc440794630bf2111c2258a0128d3504483354658c525192500c6290c724dec00f8a00a8cf10d4a32c4a72825518e6dd849b0139133e77f84cea8c34d2c2da914501fa4df42ed545f9d7a2ba2a1ac9871ba21a54a074fa19f422bd2a12cb5316c22d9c58f93db967a2d6c779c7351de530961d78afc940338dc4ba89b90cca1cd49ed44cfa84a133c7c18435094e1154051831f06360c4450094570c9e502c3e1884528be16bc2e685e1184a01543e886eb0e020a441079434a8bf3e0ca2f5413a80a206c4f7898719e2504aa2fc5b528964eca500c0a314014fee24c84f2984b10d425394570f86502c3f0845d0712389437a94070fae272c4e889c919ee35cc62f9447103620649fd820f0522013402a85e127d21dac58e8c251675389616b8b0b160e2c3c5868ad315d21cd4712545d96c6516e3b58b5ca84b4ecc0e694550c7e113400f801b284951661e38388a8af15242c55455a42217e29facb5716ca19949fa44cf899e2fec266849d0bfe514e1f887d2a88b1f5c5ee8e0ea853007c2665411893a1f4a538d429288e206c4f78cf10fb25042267d44517f6508c22a8bfb170617fc00f801b14e2133aa28c4dd2681513e8d2880ea88b027c5fd94450bfd51361078290a8970334a0e544996ae2ccc5918b6b16be42040d75447a0fa2daaa22c4cd09a2008c538544186220c7c993845d1edf15243e142459ede09147c18447003950f611782f2a8771f0c2a484caa7b32d4c5b48b611036415e6988b889edf09149ec8f83003a0c4418b831f287619f435784c70e5650f46dd93b30bf2415c0cd819728821f847b754418bd6007418b867d041a0c7c0129443154a0d3c19c84352882) (q (ReplayFast.packedGroup 6 0x49b4859872d0cc20a7454882bf01460bd432785e100aa34c4107802f05220ea41e08eeb27ee2c345b38b6915f210ec837840713ea0f6a9fbceeb0fae272c4e889c919e232bc4838d7318be2e3c8df93f7103653548378a53160e2bfc5748b0924fe47f488b8bdb12c94fde5888b6b15fa43be20383e09a634fdc8778b0d16a61a64698906ea9d716d4a74851f29e653ac157801b26f626c4848896d137e0b5c9a5909b234153d621d8b92a9e71a1c951872aa9e31a1c159872ea9cb05b40bb94e500f953bea738244a9db09449d554eb80fa0afc07d809aa9d317e4a6c85fea9cf4844380877d137553968b48098a9c7091490884cb00f201ec41e908aa9c32cfc5ae8dd71641537612a8ba1222d3bae19d8eeaa9b3073ca254245848a530665e84cca8b7272c4e48cf718be383ca2d8816903b2c845ae8b3f29aa20746635407961a2d4c5b08b670e6a41bc6989072948b29c43ec94d5139633dca604245a96a091431484a72422132c266940500f243d483f8a450dea501ca6e87d6948b536471283c31489537e1d98ae0a9bb272c4e48cf718be534ca60881aa9b750947cc87d7139627444e48cf119ee35cc62f91bf1036205ca0188650d2a00bc16d945d1c1e29bc5858b3b16b218d47bc90e8a9b35014a6c8b0d15c62b2c21d83b114e153663eb909b139629c467b94d7a982535621d8b0ea98310eca60408582c22914042544796ae2d945b5944716ea3df2a68d4d5172253444c1898b1782317c5c78c49127227444f191bf0fae28cc5868ae315960ec4a674b91961e2d9c59f8acd068610ec3eb909b17222efaa68d4d116a63bc45b054d18fae426c4e589d11392274c65789071ae6317c5c78cf9237e5342a6acb69288e2b3c5e083b51875534e5878b5d227a2d8aa68c001299e5306a608b06a99f0d0c21d8fd316fe44245ed919b19d6102c823803f174d53067788b0aa96b4844265854f0bf1501e586843b280d52c610e8afaa953185c6d15491865e1f0aa34c63f0c8252a29e7c01b02f92ad67f2847e8f77261c6788e0f279d1b56344820b003a081c3c688290f720c822b8c12b1659091606a82452422132c26680790a9e43d497d8e6902f909163c2921109961334414883100f201ec87a87b90c8218fc0be8f5b0042006c16283210daa1f4a0e3c21d27a903563dd86f9038e1eeca5a80d52922479c2d880250dfe105c122930504820f9e1e28388848b0354a4891e7038e1eeca5a849d2962525424d84990ae22ad419a85ab28a60094011824528d20f9a55ac6ff06221f4c98282448ae3114455a94cb17e215c400f54b581aa153c41287baa8a749eca6085daa60b0d3498248258df2132a3ddcd9910490f9e30083f307ce0bcc3dd94b4904b514c37680d50a9e071c412849b093252c4a4a84c5299e1bec35784350c4e05cc0d3860107de18a4a1584471036007c4f7863919e242c4a3954cf88a22ad400f856f299b18040ce8626a963127424d872f285a2dc41f9860103aa52c2a65c4510c7e007aa29c825093a126c0e380d52922479ca6388252922035430b849d0936071c21a844b28ca514c30054c9875e2bcaa63c2b50e5d52d699b82f327021ea4a4ec57f003d2ad62288453003e18fc3c5857e904b071c06a94b523ce2ad4a4e86a10d5e0cc441254c58df6132aa61c62d1675530631c8e84a92b0754a4a54bf8fa60d541a99084a2eb45d459b4ab581aa52d430b8ab523ce0b242d881c70a9e180c21a949d0d5e1bb41f78417066a0bcc15a942b29062d84571943116b5520e85790b1139627444e48caf17a6317ca208819103633ac3fb87fb1f42103ca5e8633290552f65ac93d315c1520e516873b29031dcc62d542b95fa0ceca15546792ea21944df530586a609027e6c7d10d0e519a5fdcb3f15f6400c5664ab58896071a412c2450fa5133e31d85d487df0d345fd43e5975e108c8cb424587de0f9417941c781aa153c26786a10d5e0914a168825156a4f0498286ef0dfa480402b85b108aa07440e38fcd2956056416b807595a62c445748aff16122c0c55d82510c5a01d255ac02518ce2ad40ea801ea78316ac6d35305904a091426786a1285a035421a84a71b4e16c42d5845503a2071ca5586fb00ae0b5ca17815915a62c4457f89d113922aec6b98c5f009e140c68d84d30bb62c0a4c2c2d72121209612284cf0d4203544c285f1104a1ca2644cb0d0ffa2be24c2c0d5048a319c26786a1285a52d430c91e7260a113c4c287d306ae3d6c644801aa60b03541228c67296a479c2d884cf0d420914357877f0e521cac28f82e328ae520a907cc871385365e1d98b9298cf008c290920e848b133c37c8244900721046cb4245a7820914a4084cf260a09140ea80d50d5e18e400f9457062e0c446338baf05e6200c9c04c67a78252f42678435297e1bec63354bf81aa133c98284c50a9e091431381a9034e075431c801f063e515c3579482a97b4f0426793050932091435094bd29030754a4054bd83aa18e42f5801f063e1baa9e0d305048a075431f844d003d4c1612281d501aa133c35094b50b6216aca5e93050dde52040ea86390fa613d42ed8db107a2433c23393c0a60b52f4a5f80d5296a16c426782450d5e153c0ea84350df6319ca429305069e026c22a54bf8dda133aa5ec0d5296a479c122863f28ae20944119258a977) (ReplayFast.packedGroup 6 0x1f4aa4fd0e716555236a918b3ea1cf181c5ae4d31871a0e1c1e58108848b17fc46d8f5a80eb01d412286171b4d091612286ed29a601d49e0854f048a1abc25386fb1b4e16c46988b0d05ae5214a3e834f137d34c630191e71a6216f41648599066a527c16b946b1426294c5458aff15a62c3c5848ae921ce0ee44e589d11392274c6578d7318be25f43fd87f72096364c20082f31dd652341598ff31726255c22080b92a9242daa4fd49f28f934c616487d7139627444e489d3195e35cc62f897d237e0cd469882d728d6284c5298aff161e2c2458187fb1ca2346c316877727634c2498f4d31a90a4c9ca3e93b105e60d3c04c809d1a6253aaa80c7692a01554e1dc8c1ca9a7035403a93c1048a369c97d91e70c32153c30186af2ad62c7c5b38b5b167a137437d8ae304a2554c3b494d30d9a4c9c4c88caf191155ae06a8075278209146d392fb23ce186430186af0df61f5c4e589d1195e2f4caa987690efe534c751956996ba2cfc5908ccf16c5534e19a883d08fe11ec17994d32a36078c1ea5553907a4964416856f28ad546e3c6877f0f16007416354d38786425450152fb899e3fac2bd84f480eb091403a880f25f6131c63a52fb8d4251fc2ff88db2a35444e10487d29fa31da45bf4e399bda1b2a03ad2fb048a129c03a86ed0df638e47e895692226526aa40d4411c36534a889c4a71fa255a4a46939f2aa6426c5848b5d16b22c6c56f8ac70fae10ec1a189cb13a2272465789071ae6317c5c792232336444c5bf8bdb19d61614a40548d85ae52348585553894e3f44ab495630ed6554aab4cab3147629ec5888b6916d62d7c5738b2305ae4e7c1d9825106861f5c5678b93139627440279361087210dc6578cbf1ae6342413e850716f2488c169858517493f46ab28fd129d71f5c4e889c917a6317c9a194eb227a558aab3c117221155965b48b6516be2b9c5918b412ac319acaafc3b309ba558271cc2450df61bb403a92fb0d5e557c71c949b961a2d845718b5b0ed6447688e8f749c73557ca3f8e392aca2c2456f950508760ecca4d5565aac61dac76d5563961653d4570555f894e2da4a35934f2abd5586a9887dca8ef2c445b28b5f15ce3f341a182510cd651dc48e555f96d62ccc30387d7139631c465785a92aaa1feaaadc76b18ba331a9fed55b27fa1f5c5b0955d963e2cbc8878b3caab7272c4e48c7118be205caac876b16ba2ce450e8b2aaab32d8c59d8a1d165915c62b8876b16ba04ac59545718ae22d8aaabc57909e931be9938c6eaaab100406c838caaa71f5c4e889c917a6317c5bf934281a3034402354eba7d25412a46cc5d268551de5e9941ea85f2c3c3038b00a7ff3f349ff53dfa7be2da27e8cb0d087651ca7e6cfd1166501d697d82450d5e1a8425386ed0df652342638a1100ea3f3439594f32aa617ec508864f0b7a18a47e694f30e561664a7585e10fa60ce4a3b942f05ae0d5c4e889c91426294c5458b0d15fe2b4c5848b1121222aec05c8d7318be42bc60e8ff305ea4714aa4ca251b56550e45a887ea8ef5214aa44fcd8f0649b400e89b121224dec62594f5137d01d612286a1291a131c97d86ed0df61abc06a809f035a51dc39594e50bf618a40e4863d03a61f4ca558339150a0824a1782d7147a02647e689cb1392274c5098a5315162c3457f8ad3161e2ba45848b1100ea0ea41648caf18be25f40978b930882412c89691c8a8ef236c50884f50ed21ea43d294770bf618a40e4863d08fe120499383a9285e0b5c4e49543161951de0e581c328ee120499383a907aa0b5c6c38b0d16223f7c5815553aa4e424c15793cea91b0914350947f291a1ca4397878111b64a8aa3bd4e502da1c94a3b5551832e3d6aaa4d0692a924d3aaa7c5e12a9b27a42ee4a118a3e2842aa5c2af064f0c9c17954f586860ecca7a554992ae10eca444a0d8a3e2832aa3c62d160555161748432aa8730745af8b4116461374913554183363d6aa8dc19b2a3554fe2fd85ff0c7e36eaa9ec3e107b654ee0dc8166aa730f841ee8301055154be58195230ff94beea97864101424bec2fd85431b761dfca725537803605c4a7e807c90a3214450755358fae54ce26e9227139154bea97877f01aa20f44144ce78336339a143c28708f154be12293b30d420354a97553193a22f4c723552f8fa63d6c0cd81972a5b20f423f87a9105154ae26e8e46aa532cac5928dd7162545b60d2916caa4f01dc0b8809b057d54960748d7eaa47181c5924eff8c7e3bfc4e055218d421f4aa8fc47b08fe0f347f2551d9b76538c31f882caa373d6c3e95519a6ee0882a8bcd7f03263582a8ac3431235544e4238aa514d1544608c8dfaaa1f2d04599923f159d54360658046aa170f041c555098e520c64397550796fe2c1a7e6c09f00fa0afc07d8fcd0e5554168378b08aa0708a41065501961e2dfc5b554ff98be3592a7ec797055e1caaa7dc177013120867ff867f20923554320882115321cac18a8846a9f308d41c354f787120a341c654ef869e2f8aa71c5771b750916a608244a93748544f74245a93609129fbc47f08f60f0c87d4d31a64e0abc170801b26f626c4848947d071e26fc4b68339075253d2122c2452422236a4fac10501fa4c9c03e943d01310916a718245094e53bca6286f5066e01e403d8543099a52d42ff94e90c52058c83f85b50042))))) (q (q (q (ReplayFast.packedGroup 6 0x40e45ed948992ca412c6f94ff586a63fd2932c8210e022a1637d86af0d4229b44ca882100ea1b4406a8a8522e249941a982bd201e0832932ca11298213d431492650bee51fc1fc8355201226fc023803b123225444bf896d137a26cc4e090af216252241288443088233c460e877512ca419c6c38981222e08649b052659e6e236c3949265137e26944de87692aa55306314877f0c8218eca6094f3004e26fc4bf896d136613743eb89d113922f4c6a58e470f92375a542c6a114da265403a86d101aa2a14a7385f70daa18a46508d6b86aa0fa44df89bd215e35ac39554e78bfe0fb43974a858d42284403a877f0c82530439594f301362a1465046d586a61b52a60c64106aa05ec01993e094db17e42a194c514da265403a9317056a035420b83f719de4c14a604a6d80ea265498b82b50d421cac3578a6d29831ea41794a6d932a01d420b9316932b2654a608a6ca827096c19053db9f92482c5ec4eff95be1dac5704a6d80ea55fc88d88db0c5220845368eff06a607a44ca80d5094e539c1fb82b7003a18e4a0294132ab64f6c3eb93b12b094f6e5b08b1f27b62d4a9d8cf990fae272c4e889c913a633dc6b98bd318be25f48df940f102e1a544328e0f06121d043fa802f14de2cec9d88b1ca9cf539c4ca8a6d00ea55fc88d85ff11b618a44108eff03d20354253840107da0cdcac094b12b0e18e400e825b2b060c82ac3d5812ab61f5cac2c9cb13a227246788caf1ae62f4c6a587f9237e503c39a874114de2d645178b3b163a3f249058dd7222e03145d055838ed23b6aac0cb5716ca35f45b5557f932a52d2a9fc58d220529b677f899500ea0354a9f817929ce48445c1801d0f1a0adc12d8a6ca9cf26544108700a9231e3441e9490a9632d845b38d7d16a53bfe41080750da2521c314911b1e6e26fc4d2897f13720ebc77f8075132a521c88d8f370136129c6219468a7fb18a431c9131a7fa4ffa2b8c571183941262fc85fb0a8605cc03e499580ea2654350806a932b1abc350882100ea1b4425394870c52446c79b85ff11b626fc4d2897f137205cc1d786fb12da26cc4ca8effa26226f24cac9bf0cd6254448c803b0c524a7c31d833b1382009c3ed84dd1dfe27444e98cf11d3e424c5e9897d1ef216542c982c90d9644b44ca8872904301d406a94b1209236144108353057a00740bc83fe9fd71bd4a734821a962208437680750cfe1b4490894b51e6e1ca431489bf134a26f43b483af1839208682480d510421e3c7f584f2a96301d436886ed0dea484479b940d296155f63eb90af1396274460e8cf7195e35cc8df95790886542aabcd3d520e655de39a9000aa171dcc5138a6715e621c45aa4e6996c22d4457b8e6915c152c625381c6a8eb15e42be86ea838f26fc4d2897512da071c4dc52fb850a0c82800d4b115c93b1619d891a9cd3087481348cf933a1c4236ac2bd07fd1b4603a80d5069a39a4368854f0b62479c8b7900107dd1b467348075069a233c36886d50b5e1f9c265838b0fa601ec10086ff047d1b5646786f31cd216d407e934b00ea233c36880d52422132ca5a90f50daa4bec7629066a5f718e427a89e90bb53b164678075205a08047f74a39954e29bc58e8b59145e2b245708ec528e91b5631488db0b6a03f49a5834d25f618fc3e986610daa26cc4bf8981004e1a2426e909d12d62f4c72386ff24c91b5655086d4919f01d4734834d01aa129c51c85af2aee484426594b521ea3cdc03d88cf176a55e404d82c12379519e1a684152811233e314834d0e02233c7cc950b041e08aca33550baa161c02467c34d154226fc025804712ea25fc3318865041e0e341c588cf07da0ea42f6872d18ae1da4abdcc1d137955de3579461898e0fba778cef115c62d9c58f8b53167a2d84565804f0cca1cd408b8695027a22844c64ef18fae272c67b8ef115ca2cfc590957715993bc6a308ef1158a2c6456e9577166d518658e8b3b159255dc5704a399cd216d406a80751a7628e436880fd296a484446d84a72af226fc025809b13820274a30864f1042529aabcc34d17c551168429066947301d473484a701aa34ec9a585b5020a03f406c8a39288a150c87a8fe50e0210546a15445869a45bc03e83f705620ad44df944512e928e61a686a10d5e131c37d909324ba45bc16483a907ee0ac415a89bf136600ec48c89511382521c4c0897f12da26e431487df0cd6013c9b289d113a633c46b98bd319f2445c68493b714720502abbc11726c90e061a6822b003a0adc12d832d07ee0e0414855759e7e009aaadcb6716d62d7459f8b6316421f5c335955a9cd339a426655738c0e2cb26becd7d1c1d51164dc9445138155c681c8ba6a87303646bf5201a87200725f7c34d082a49d45f74e6980ea1b46350902c80eb01d43798075240253ac3688825242201e403d854f2ade177c2fc85ff11b641fc32780211cd2028c3c09570a0db028c8365549868655220a1c14308f155c615f872caadf53a42da5433887650caab6ce2d15a155aea7493b31b760284a25554987624432368c07501aa55ac37792110996133403c854f048a53a43e985b50da25522ab5c0d500ea4804a759211099652d403c854f21ea190431f94e920fe4f3c2da8e690f2e55263f08828a9d71be403a5201a4021332a69c58d1889480635086af2402369ca3f8079048a) (ReplayFast.packedGroup 6 0x5cc260807d1d42177c3f0864f066a3dba750c107093617fc0b9857100463a82a27c63f099a007a779cef31659504658c8b29166e51445a74571820e126c2b885f8a34b2c745709361159115c6083849b004615c48d285ff11b6513a9fecb612aba2d6a9fac9cb139233dc62f94d710354bee25394050c525194a1294db2ab61f5c9d889cb195e1fec29e87f89c17382c55f51a5a34a18fca2b81070936236ca48801ea34b129c06a81070ae2126c46d849d0a8617fc01191a520fe065c97d8629148b291451e53d988fe0cbc00f4a45875250145229406a5f713140128023093617fc83f8077058a065c46d91a5094e1bb49fe801f17c71bec376832f08fe1e945f14571820e126c2ff8571093a55ec4074f9395da087456b4ef1ab0a2c722b8c107093615c446d863f1ccf007c5f2d457292129c608b899294db45bc1fb47b9882e0c9e15683268ae3041c24d849d0a86236c2ff8a6d0ae2126c2ff83eb282115c62b886f50dda1ee43d28173093a126401280d514e20d341fb8be500f60b0418a86ea97cb0d34253807d09a20b841568387003e0fbc1d4863901b2040c7784a718d7a18a424e84a70f7614ac26093f529ce0bd45388a3314e62aac57c8b6716c22d4c58f8b2f15c6087419d866507562e249ec8be51306110c206840f18be37cc4b8881694e34fd485889d312fa272462f89cb19ca32bc67b8629215e29c43e9833910a2399c7c9866520e655dc34c4f9395ee2a9c5378b63163a2cb4734927f0c0e3fcc98f4e67aafa2d423ddc025048218a424284a700fa0b24179829d055a007c2ab863928ca50143dd8a3315562be45b38b6116a62c7c57187350cca33744c1898b130e266c4be91170e2a44b47c947bb8fae272c4e889c919e233dc6b98c5f237e205c18487bb2af228bc5b18b1d0ef226b488b47bb8fae272462f8817139632bc5a88b371f8e542a2b8c17301aa1eec1f68e67082a129c2009581254213042b887009ccf1ee43d28025094e131437d93fd003e2f8e13283208f7703542538be31cce50141a683f7053a2f8c7cc84a70f762d9c5b08b5b16a6383c39a876b1306266c38847bb869a0fdc5f184a725f613043dd87009de72cc45928b131de62caa3ddc62910de350c0ec95870f76516c3eb47bb96c6181c3dd897b0cb54bee1a6807d05c231bc3804e6797c61ee43d280d5094e399c9f8801f25f601f426085712809561ea018edaab0b2cb45ac8b3b2b0716346eb45718c5221bc2b88b6716c22c7c5ad8b532aff1cd40d745718ae255fca6483af15ee3e8457d87350c0e3b82abfcf990fb230744e594031f4233dc63886990d2a0d9ca2e943b8fea16a22b8c571075e2bcc57d8d7d15ed4bee15692fb05e54fc67cc8629094e18e4a02942528ca1f5caad89cb13a227249d88cf717a6317cac3940f102e1a6410b8fa09ccf1c045f1c4a70d5e131426193fd00fa007c156933694db041c24d849d0a8617fc0b988db01aa2f8c37a8a6d069a105424e83f727e20c3473353f1804a4fc41604a6d97c6041c24d88db0bfe05cc24e854314da1bd406a943b2af70fac3e9543b804a090424e8499287601f42a494e70f121f0c18786eaa9cf009400f826328e950ee24e93f10652399c17953f1803e3dbc16f83f7040a51d25f1c107093617fc46d849d0a8629b40b98629094e1c04a028be3080252c49f8801f28ae0cb4ac187c2a7e3129c9fe8f6f09820ccc03e4be3894e29b4380817301aa2f8c03e84c127fa007c196951e97c70ccc7b7801f055a2f8c1794f6f8ade15f43e14e67855a0c647b7807c97c70a3423d4a6d82e6129c35784c50dda130c03e93fd003e0ab419482f307d65482508c9ef0cd620866e88cc68a87236c5089509003d041e41080750a86399c08385f90bf6521c8248be91b760fb45f182ed014652d435093f0820f208403a901300ea150c88d88db1042035453681070c7e133400e526f9c5a2b72266c8391f75041e2a180750da220847338401223617fc0b988db1e6e18a41eb84a70df21bfc37984cd2b022114083863921ba0b5494889e113de1fe440b94030e6a28e459d4107908a43740838fa70c9d29b688d8f37094e26e44e08a6d0c76539a536d11b0c5229b2733c543104201d406a880f1cce521c824835324dd399e253911b1e6e236ca1d863f0c7655ec1a98e67003955ee4dc89c129cf009c37c86f3107225d44d9897f10521cd426e87691f1950ee88d862914da0d4c74c83f6a4cb3fdc5704a6d8de61bfc79b8995937226f44bf93ef12d9150e41089950bf2150c412499581aa01d47b38a6d104201d437c92110bfe0fb4396877f13293c4e1fa872e99d33c4c3974a6d81aa01d47fa8821132a20e4674499590421be403a92111e6e25d437f896d0de625fc25386d1134a0874629898d10ce260c62f94b50c5226f440b876904a20eac4228277064650ea410c0d500ea26545368f670c521b444109265298a150c79b85ff137e26941f683af0e5a1da43bf957a9ecf2a842fb86d4950b1f442fb8f6690432a145368629132a208403a86d101aa129c7fa9265298a14ac2a18f3711b6203c4df89a51232254404d897f136627044ba809d075e198c3ec89cb13a2272467b8caf1ae62f4c62f8b8f1a961a543a094c1137a18ec9b784dd1f92482c7e084ff0b062f62a60c33b0cc6254448c803b23fa)) (q (ReplayFast.packedGroup 6 0x180c25384d10b5616c4a0286f500ae38940ac9327147a29141d493df27d61f64a688b9113961cfc4c743279e7e48447b385710c0205e40e381070a9e3cfc92380d523ce16c453686031fd61bd4a5a802504824a8419a8327003e1e1c2bf85810f6e11fc0ec8f0715c62d4c5b38b6115f2087432f8b89130e25ea783cf070fad3d9e7b38f3f8dda071a350cb2b1e7e2ce20e3c1c70d423d9ea4781069def3bdca0c46a19b321a84a75849b038e15c4083854f2999399e56c8b391676387e12894188f771eec59d46a18d5e071c2b881070a9e51fc26484990c0206740bc807d1c3e108c8cb87b70f4a1a8499b4e1f838e041c2a7947f0ae2533260ac25115ad1eee5b08f3f1659071e2b880d5038e3dfc0e38571020e153c37c8825004648448f3861901aa18043dd8c1502fa028404f94570f3a52b2536c3ef069a0b845364c15908a0cd4950847f08f60f447f247bb838e1be490885710c02041c2a78f73104a479c06a8b71173e54243c087a905c6007c0e187ba8da31dfc5b841c781aa071c2b88a02893b19ac36541c7820e16ac2b8854f038e127492385d48d430ab4a4e449d838e041c8f385ab0ae21a8437d84c500ea1274a638e1e893b2a342ea41c7820e185c73391e70ae2180c06a84a7038e126c24e86010e021b44a23955b284a1f5c4e589d1139232bc5e98c5f0fee503c39a8b3b0c5a4ec468d46d1866a2e7c83282e32a3d071e73381070c2e479c30c854f01aa129c03a86d1298a4a847b38c1507f20fdc0bd82b1038d30561eb930506a60d5460a809d05aa0264a5389be9ecf4a8415a8ff504823a82733c1070b56035435086fb098a01d43688e671c3e479c39785f529ae4a2c1fd83551ad6009c31689bc9d430cd495082f29ccf131437d91e70b560ad470fcf6706aa5482626c6ef09a12f8e37c84d0941b094457047e3989a3a3a3ddc47f0fc611e22b8c053020e153c06a86f90dfe20949238f7309a2008c01285ab0c321eec2b8863d28a61f4c5068dc106ad28369828c148f7720e47504571820e014c37c854f09a2185c8f386190b56209401286ff0de60354253906d0ae21eec1638dc104820b5c19a82f32842100470f47bb908a4a8486e93828ae3041c02986f90a9e13448f38f73104a17c406a8b71173e283483287a905c6457c32744cf88fe421c23d40539b32041c2a7805309a2133c9bc8571289e041c2a780530c4e06a40d18077030600942f9860301aa129c37d86ed0f760b145f147bb8c760bd431483fb19c60fe4186833908f20ea41ea812f0f762d845b48b5b27de2b8a3ddc6292162272c4e88ce517a621443dd944116d51eee85889cb195e1fec3fb82dd13a625f44e48c5f13a235cc8df87bb14f62c8ca15865b17cb06cc98f47bb983a1eec39d876b0ee23fcc62d47bb94de3fcc85b44cf820e153c02993790ae218a4267863f0c82399a267c4d1094e1bb489840538f76041c30b85ab0ae213149bc849900a6133c31484a7280a501c9fa87d680a74de408386170f7615c4262854f01aa129c5f28052a7832dd45c452fb95f22d9c58684072961014e262849d0932009431484a725f61bd47129327148a072432780a30afa014a3ddc0d5020e17cc8f3854f0ae21eeca2782ad20c34a841fd47bb820e185c2b884c526f2129c3dd8be58c7e2f94a3447bb8ae2008c06a81070be6479c9459061069a153c30b85b10b5613149bc849d093200943148603094e51943dd809f03924ec437a92a127814ec6a02955b284a4ec49ad53c180ae1c0413181590dd60f543d2847c8f77041c2a7864f2542041c30b80d50be6479c945834d0c3215c426293790a9e0fec16f93f10d7a1bd43dd53798ae2127401281070be2153c2538b71173e2834a848769289e007c9e09379216601dc171862720ca20229bcc6410c52180c15a8baf27fe205c4f7895d19e24de29e0c571020e17c424e9509141a007c5cf91e705be0b8c0e480d520ca11fa907cb67183a2daa842c81716d115c608385f30c0603542538075278215c490794a9175e185ca9094d706aa270c4df90852ae9483e2a784c90a9e17cc9e091e729ae4a2c1aa94c5094e3d9c90754d786a60ac41ff520f813651a4a224f67aa421bb41a9897f137226fc842896d136619acaaf80269b4754c43eb4571820e035403a93c10da217c430184a71ece15c43e8835520121cbc4df9085075e0ad401391e7241d15c62f983ff2a420ad48f38da2820f041c24d85710bf14d065878b2116ba2cfc59884dd0c5a0d0c9a05291a5222beaa2dc5e5269550d67cc9434a89f18e431e801ea7a3177ca29529196422cc45728b5508b62b328b1c34d082a0f14779507fa0fe41cc57b507fa0e633745704ef387ee0c3423d4c15a5420c9c03e47e1865e11fa2b8c10709361f842b8802301aa3052750c63f0c8220a43c6801e982b1be44228c1509a201e48b14e1f961635f45834c15aade1f9c2ff8ce720fd1f862b88e1f0ae21bcc37f86f90c52041c24e849b01aa129c1eb85ff11b6150ca278ea1182a1f4c1a683eb05aa1f9c3f094491de6178c7f2847c982b15c437986f9020e126c24e85431d42236ca2786ff004a134403d823f0932008c25388451fde4a4460a85daa52351241eb862905aa3bce7cc929113c227bc40b94031de64f444c58c83229e5562750c1070ae2126c46d944f0bfe) (q (ReplayFast.packedGroup 6 0x16e492d85ed02a610040a88a3c864f1f5c4e48d4b18be27445e989130bf214241938aa7145e2c7459d8ae11a3618b426e86351f92375c9058be9837a1f242ca8e38864f1f5c4e5899d0cd61dac387873d064d244e3eb89d312fa272462f89cb195e33c430191e70fee0b241938aa714de28bc58e8b3b1a3618b472893090c6a445c2d6c77712c90c9e3eb89c918be27445e989cb195e1dac5588859145a1cec7288817060a2a5c50f8aef209649e205bc06d00ea244c7a183270b5a17ec2fc85b917d202da7a1c34d004205ec5e180fd1ece185411d83ee8b5b0c9c2fd85f90b722a347bf86b9047608cc704851512fd0c9e1a6861523ce45bc11d838d0d7216b41934be980da01d4489939b0df6426c3ef8be9163a2b84564825126c2083c35c867b0cfa26e45e180fd0c2a0fba5f4c9c918be27445e98913069a2ac451684d3086a2fa4010817b17864a2c7b34be980da01d49cd8f7f0d7208ec8f385fb0b723f941c183851479244e03685bd0b321bec4898a7315562d6c5718b1f16c22be433583ab067609447ba92dd1322265c4cc86310c66246c49c88ff13260e7c062844110fe224c45a811d09162892489c06d0df601d485790b1139633944898af506763d0c2fd8bc31fd62fa27a1d0b11392317c7f989d117a651044e58caf15ea412c5ac89d312fa180c8f387f71b260b2439d8f4329053fae03885e101b20dbc10786b9064f0c9c2ec4be9a16227445e99441139632bc03a83d504ea3f942dc860323ce1fec1648401290610d451e49138fae272462f8be9145a244c21a835502f62f0c5f7d28b23cd2fa63eb89d1215e27245c78c5f1ae632fc5708af7297a0cec1288ff308820e8c0878be90bc217625f4cae1163a29bc5538ac9234a013c10c8d0904fa2dee4b288e30649244e4e48c5f13a22f4c5588a2d09a610d47bf86b913b213f4aa685e10ba913f62fd83fb05da479a05bd1cf0d7208ec1198e090a2a26fa036c6fb00ea02dc27e806d2ac913f6ab293f91fd61f5c4e48d4b09fa2cec3168ef089fb1f5c4e48c5f13a22f4c4e58c710ed62ac442c8e51102e1594a468a97143e2b645928b1515de18cc8d784d71bd902de37d83d700ea02dc1ac806d156628ec5af8b3316ca2da45738b2316d60944303866b0fae272c4e889d318e232bc5e9897d0ff61fdc365873b246606440c685a909ee197a036c415069a0d641eb806d146629cc5558b5b165e2b8c5b38b610c0e19ac3b582511eea4b744c88bd30c6218cc6388caf133a27c472187fb145a1cec21a844124660fdc5bc8191053a24fc2d492db0e2d01b63eb89d312fa33e44e48c5f13a22f4c65f89cb195e31c41ac83d7288201b45518a6b14562b7c58d8b591656439c72183b31fe61fec6c9873b246606440c685a50b52197c2c7859109fa05045639275041e09ec1248b7a80db1f5c4e88bd300da2f0c2fc85fb02e62fbc11d823300fa14544b68f75137101b63eb89d117a651044e9897d13922e3c62f89cb195e31c434586030ff61fdc6c982dd00da10d440c9497103628b43bb8633154e29bc58e8ae116f20ecc128839f129e1f347af874280db3aa44e48c5f13a22f4c20a834d0d162e041fb817b02e617d45f7900d0c4e08cc29582c105ea026c25284d315622a9c53787431fe601b205bc6fb07ae02dc5598a3b16be2ccc5b28b6915ce2dac57e866b0fae181c4e589d1139232bc5e98b8f20961fec3fb93b705ba1cec5d2891316d22bf457383b916be50ac222833b04a206f41d140b78df602dc0a5ca3314e62aac5ad8b2f15c62d9c5b08af907560cec1288f7525ba26444cc86310c6632bc47f904b1c860e7c39d873d208102de37d8075016e2f0c2fc85fb151a052c7bf87d282970fc45f485d50bba17bc0a5814d1479123e28d809c816f3aa430187d713a22f4c4e58caf28821fec3fb840105ba520c21a80b70fa240340bd83f8816f3aa42478353016d3aa603d8ea8891f180c3eb89cb195e27445e994410fee1fec16e9483086a10041fc819d0c4e01ec29584352162272c65786030ff610041fb89d907f205e42fa817b0fee0b744e48c5f210e07a480792010aae123c57a840f1fe63d0e2208c5a891f180c85889cb195e1fdc3fd82dd1392317c4e88bd3215e123c5538a6f145e2cb457b8ff30882103c8c2448f886a32bc30187fb08020fdc14e899d18e21dac3358ab110b21c5c02184d3182a123c2ee8d491e85421e85889cb195e1fdc3fd82dd13a625f44e48c5f05820bd404d84a509a6421c57a840f1fe6364c62d5087a162272c65787f70ff60b744e9897d1392317c4e88bd318e242bc5588aa714de28bc5708b2d15ee391c7f98d93081e460c337892aa01b19ec33e809b20193fae5978b1f16c22cf49ef910e9eff0c9c2ee4f439e8626741fc83f70bea0a742528717008e14340f489450806004a783cb5f1e0e2da27b3c6010a8a45bc79fcce307fa0c5c1604f0795ce2c8c567825126c138961d5833b04a229d25c8ccd718b529b60bd8b80948b26944bf89bf12da263e1d993d28ae30bb41fd43278cf619f402340d596b62ac45b04075838e1bcc06a8571140601d20acd32705e5041e00f81790c0101d608380750c2e153c79f84d080eb071c2b8810701aa3cfc19380751fd605622bfc43b296d05662a79247093618040ce8e97004605f464d81c302c6) (ReplayFast.packedGroup 6 0x44847cf89b100364dbc3b483af0fba26e44d98c5d199d3dbe3038b12948b4f845e1498fa05a01d435c8a450df6263c7f54b838f1a0cbc190498f8df6276403682e705da08c446f848f131e20f47b7498f886a1144229800a891f123c5c1400b9362002c625898f22413dbe4ec88df0ae2280c0e786291ede18ec7dd88291362002c625801f26de1da41d987dd2a6626ca806c63f1ea5291603680750d7240348168a44a01f2c8426e8b3e948b1bec5228feb80d608f2522c6fb13b20bb41188feb11be10d4411845108a629143e9851b803e0fc428d8600a01b01d435c902d0df601b44ec900d047a0d4c80781a900fa112c2a583ff292217cc0bc92c71059403e1a9844b07ed403637d89d900da0b9c17682311d52237c7f5843508a2114c522801f0f16146c3e1856d15293fae2b885f314050f961f2880680db36640364cd598be33549f48a2d2985237e1aa88de9ab7356c40c4f7fa3ce16e27a1c5fb0bf205cc28a807c8bef180c28485f889fb05ec5e1928b07f218048f381a90a8a189a036c0750df601b427e8f270cf20c9c147937b02f217dc36a8f428bef10d4a1544fd80da19e414783270df601d427e85f71df605e40ea86d5205a07547a1c6b90ae327642b8823c8bef13f403686790df601d481685f69e670f0c99c45f78cf20a3c1938a550bed35aea5d94e08bef18a45cf872b0e5e1da42fb8f3303aa4bc436a8d6b07fd3cce314801d00364484aa9896c89fb01b437d807509fa3c9c33c8327051e3bec35c81790cf227645cf872f1e66146498b89d91e6608f403e835303520ff2799c2ed04620ff41aa89be9df7006c00544fd80da3c9c27e4c658b1a3c3a27ec06d0cf20a3c19386fb00ea3bec33c87d70d7227445e989d9173e1cac397876918ca10d428c89d91e6605e42fd84fd255e189a799c9b1003a006c9b7896d23b226ca147c783051d3bee3eb89c918be1bec03a86790d720c9c4ec872b0e5e1da43c18519103210d451e817920c1322e77d823c97d32a342ee4a3d803e3a1497e43278a3e1e04394406d947a2c8c37d8b6500da01d452095650b322d7c3358b6b15ce2da451d8ab30c5216f431c863d26f60bd43eb89cb13a227244e98cf1197e2f4c5c7897d1ef244b41d982511c8e50642b384d7064e4e6c567804f26c209f41698ba297cb180c8f387fb0cb60b245f24a4196be2b9c3358b3316d21f5c4e88bd3276e274c4be89cb195e33c45b58a7b14762acc31483d71ef244b430387fb0fee196c39e931f036648cc1ac942a947b01b431486fb00ea290451e8be919151f8622387e097d318a405b8be9154629ac5158b5d16361f5c4e589c913a632bc62f897d0166284205bc3590c520f5c05b4a3d948201b431486fb147a322e5ad8b1f16c22cf43b58f33199d28f603a86291916556c3eb8be9139627244e98aa314d628ac58d8b5915ea32bc62f897d102e206c184843510e202cc0d685b30b72193c2f681530ade15d40a88555254228f25f4c7d713a227245e98c5f1a96205c40d8d330ed62a9c5178b1d16762b8490584dd1f922fa46eb4c8ba7fa1f5c4e589c918e232bc62f8d4b1916205c40d8ef116ba2c6c5958af516720c243b8858d22ce3d7c0de8f430c22316c7b3c40d24313d0e73c87fb01d6103462d4c8b98be352c40b876b1de1290603686290df601d431c863d14820d347a18c8b27361664314868b0fae272c4e889c913a633c46578d7318be33e44be8817103643541848f670ee21dac5358a2b16ba2b7c58d8ac71ef244b41de804f0166478c89b85b918b6036439e81410cae1fda7b3c62921aa29bc5178b63163a02cc2dc80fd0fa619ec33e89b89e8701d437d806d0c5218e431e8a4106b20f5c64580b78fae272c4e489d319e232bc62f897d102e435405b876b14562d7458d8b2b1ef2439c721914d1b2348cc3fd4a419482322e5ad8ae327de2d82520c91314822a8c5358a2b16ba2b7c58d8b5915ea26c41dc82f50fba30744e589c913a632bc62f897d10e2206c05981bd0b6616e42f080d926ca2b1a520c9130d1616643eb89cb13a227244e98cf1195e35cc62f8cf912fa205c40d8d3321aa0c247d0876b14de28bc5b18b1d15c23de489680b30b6616e42f080d915924d940278d91037a44dc5bc8657174a10343fd40b39036205c184860323ce1fec32d82c90165244e4898a3314e62aac5ad8b2f15c62c7c5b38b6115f2181c3b592dd102e092c4f789ed13e625746e88caf12fa46bc06a8e432096453426b873d172d244e3eb89cb1392274c6578c5f12fa205c40d90d506123e8405b876b14d628ac5ae8b2b10e2439c8d940b79036205c18490d514de28bc5b18b1d165a181c5208e4280db1bec03a806d016e55945af8ae716ca19ac5b487d713a22f4c9db89c9171e272c59185990b7a094472384d309b6135c193939b1e862b3c7bf8bc926c10c9e5af8ae704a22da41d98a7b15662bf4a15833b132648c40de80c52a8502de03686fb00ea02dc1938f431422479c11d86b90cf619f44bf89b90ed6244c8e74a118b66322c2dc49138c2a479c11d86b924ba19ec33e83a91366009c3ec862d2a650c9e1938b5b163e2d8459e876b14223942193d55b0fae272c4e489d3195e317c6a5897d064e2a8c5358a2b15be2d6457a93e916720ee466a8817086a1dcc43881bd2612171c30187cd0b66)))) (q (q (ReplayFast.packedGroup 6 0x1f5c4e88bd30cc64fe44e58cf71a52272462f8caf18e218a4a269553057a0aec6ea86270a3218040bd89a5138626cc4a889c1075e18c43198e75207249fc10b80e09bab069c0b986010a3e2a3427e89a51386270404c80471baa17749b744fd86aa13f479c801aaaa71f5c4e88bd30cc64fe4314944d2796189c28c8aa10e5a1e043c1860102f605e44d289c3138228f46ea936ea797180c0c1817303524abc1fe88df086a1f441a98327051e02649e55059a95a18a43eb89cb19ee31c4657850b289a416498b544d8d0a1484193828f020d4166a5683370cc652b431487d7139633dc6388caf0a16272462f83c110de1054a9982bd20b2146465489b3008a0124a268e74a0b310541a6905900f954ce1a68fa907ee146421a8f290e59540e0b986009f530d347d4807c8a173aa4199953111f2540c58d8b2b16ba439c57a84b70b461fec28585a8aa070ad403d86632a653d3e8b495030ed23d3aaa6c687051e0072a99d2a12a6621baaa1c0510a6e141aa99c2f311be083c1148e75136554c620e8333056a54b611a82f2816f0d348b780b6aa1717dca7ac9911ee953ae5ad8b610ed62aac519855f102e386c06a54e78e6a198c7ba899119ee32bc2018e0f27063df425886111bb5536e9458feaa7173f644df86852715535e0bd835509fa32641ff863d0576006a7ecc68706a63f6273dc35509f925360348ba5129a39eaa68c77509c61b1273dcb790b0e39eaa66d1730e8252c2a62c44708923beaa61caa102f626fa7a3d4251e8e2aac5398a330ed21ddc5bc8ba5030601f43139169178626faa5ec73f270652c65ba8e42a95b01b438054a9a3ce4c5aa4ed06f160d526e7bf807ca91f180c8f387fb056a1004677541d8bf623e48b885b929ca5072a41c2d7160d520600d8c4a8973196c32c8a0912ca25242c384b90a6e1a5235fc6bf0b8951ce69990e9103551a691190e8a8cb25242c35453819a0e32a15d0e9244318449105425a2de0d341fc83f702e64ff28ced19d10320bec182827693d71a144f5424f849e1ddc9af540f8a7a1a52a03c0ad01524ffe128827ca7fb0ad403e4a15995e33dc39f8a151cfd4fe602180410d954fd63bb8ffca7e314642aa53ef8a761fda7c0c40f1f014f861d987d89e47182c79153d380d22e944a68b790b0e282432e4ec3894e3b0c0e353b185c2379a6c8ce430c0e3de489d8d90a70712e439f8694a6f3216c487881710361dc48748410a1ef158496d455f902e27b44ce8caf13de261c76f8b891c1e389c5fb853905b206542af90f725b54d4e4e589d1139233dc6578bd318be2e247078f7d1c4e2ac481c8a2d05b214e40ca9278a67335ec99bccf7195e4d4297ed2890e2d4b1e4a69352a1a71dd48695219843a2e222fbc99d195e3df42fb8bf6a42b2c243b58b0aa2e303f42dc4007800e08ec5d79170800f0bb43a786790466001c28c90b2a3d30ea48e7909aa3b326844f8406d9b3201b28e7c0ff071d3f2e33686c4979333946578e0318321ccc5e4439d89ba0e747e551b39c1216e2649c7331c851ab61d78aea8a630ebc576406d80da443c29886790e8e1ab464986b9047608cc8598521269e1f4a7aac04f159d324e5b58b110df61d1c33c910f15fa0cf420386b916d22b9c57e83b9041e324a356c5310e8e19e4036910f0d5a1ae411d8233216614847aa8f1f137d3d5688786ad0a621d1c33c86b9047601b411986fb216614847aa91b329ea3c7c4b651b39e3e25fa7bfc1051efd3d5678f89568d5b01b429887470df61ab45b38af9161a0cf4203867908763d5457183ab24293d5648489ef07b6206414e8f548d5b01b429887470df6443c35641b5837e06d28d2d4d51779465e203833d07b544de21d92e0972719bc9564a59849e47a2356d0b11392317c52c86ad1611296633c8a5916fd1ab677590af2162272c672885113922e3c4e88bd30cf2294c5458ad315d209445c983a308821ab452cc76914b11ab660e86c724261b34554866d109602ec5e4836e836b06d409f453180da1bec2988b1116be2d943358b2315ce2da453d8a3b156655942de8343076609445c987d9087210dc4e589d1139248c465f8bd3171e506472383a30eda135c06293bf012221fc42588e711260a9443c8211023a0c948b0453180da1beca40806d0df61ab21ecc40908160f6429890e8a26324fc8ca46ada9361ab43eb491387662b4a356c9cb13a227246788caf17a6317c9a18913226e2d641a1843b0d5a49343fc46ad96b2272462f8b7f14d62a8c1a1891307662e3c5ed89711396241c657843b233628ac20586ad1be6182c89851379eea558a887c6ab038d244e56f913d15c11ab65518a6b14562d6439d834317b62dfc4b88df282972bdc57a8f7515a102de76583fc80db01b435687330e8e1bec3ae875b1a6e1eb43d781732542052c489834d07de2e0479f887b020a10d4223801d0c72559405b947292274a840b98a4103aa111c48991e70bfe39ac00f852482974a840b9910f02e63fac2fd8a41086a180c0d18483075250ac89887d9029544c64e589d1195e2f4c3fb9440948311ec23f81e507a9244e314891316ca2904591510f869a51542fd4feba3ce17ea351cfeb0d46105493a8b811fca54b285bcf6f1641421e26e8dd70d96163460a50419ba2391a7f5c44b0cfa19ec501863f0c8218ec41e8fbb1052) (ReplayFast.packedGroup 6 0x376618281eb24f22aa427ed1872a2d0a3667b8c71195e3df43fd8b1d165a2bdc60884b706ce16a20acc62900da0564399874d17ce0a348268b551bb22ca2146c15917ce1d3439984fd0c5201b4a56826b051a41368f38feb0bf2066490885b8851b060c3eb89cb19ee32bc146850b1e531fdc701942e851b1f5c4e58cf7261e272462f89d117a632bc8d98f1d0ff21fdc20486310c66181c3058b2b14b62a4cab8415989fa18a4036815925d23ca414691e7209a3faa146c4fd00da3ca45838b550fae272c657828d15e64aac3fe428d9e5213f40ac92e90c5201b414685fb209b17e428c807d02da05c41578974851b52b403687d7139632bc5aa92ab07821fec200904d06a20a32826d2e912ea08ac1c781a720993ca60ac807509fa1c0c31494ad04d640447948a3714ee2d745908b31161e198c73a87d71396272467b850b05b646cc1ac833d042e1c7475691510a7a268c3a251b396622c845ae86631cea1f5c4e58cf70a160b6c4e88bd3120e31c425b8b0f155e29dc51b87030c6218cc8c090bd2a2e450a8c0c7cd0b224bac0f581ed26be20543bb83e307b621d40c391b4a023479c7f585f90a3246ca794c7d709fa05649748629139627444e48caf17a6317c79491810c0650bc80889c918be27445e989cb195e554c15781ad0c62488c303860b1656296c5498a1b15da40e44b2926da4fe37ca8c0c7fb0fee0b749364f2982b213f431494ad23023ca4808c5fb0bf205c49864f2986b23c7497486290c6218cc7949553055e17ec2fc81cd038614649938d429e53272c65792e924461fec3fb840105ba1cfc794904d20220abe3438327055e00729b5d51710ed3c764e58caf15fe2c04a178b09035e3c743fd5181a95a13f40ac89cb195e4ba4314860323021fec1a88401051b4dac28c807d034e0a34a2a536b86a2180406694f6851b0a341c452e9804a1a149ba518189fa272c65786030ff652b41ac87f71e3a102c39f82dd080218c43198f2904560d3ca2a904d869e08ac9eb4f299392317c4e88bd312fe00ec4a889192ae13c7639f89cb18e22bfc5808a13151612dc2d489f5832248ca157c78329e5056603a84fd0e0618a403694ad05920ccc1578a27153e2d5458393eb0c621f5c4e589c9195e317c911815913ea2bcc3fe8e030c164c2a4facb0714ce2a7c513807b05924e6c02a89f50c06182ca0e94691e5127d611a8ea3134e552c1e08f1c82b301b45838b55255605643fe8af2855f01dc164807509fa52b415789f516ba2c84331862d0c6218cc3eb89cb13a227246728d7317a6317c5c78e8d209a2bec97489c101722c3c19e8aaf14ee28dca6a8b7f075e0e7c86587771bfa1b0c5e88b79095646045d252e9a2d21da4a6a8818a09b01ec11a904d290a2702746c6850a421294746908ca09b54048b449f58c5213f41578075295a41342fd89f50f4a03342dc47a58bf623e4199807700f601d40be936b29ca07340e189a70f4a12041e692e90b7127d62fc851f0bf623e4199807700f650743c187250b7227d49e7504d8c5213f415782c9295a180c82687d7139627444e48caf17a6317c936c7fb0fee1cfc318863317ae1ff42058af5150e283c527957097af284c5748a5315162f5c584504d8c0608d43eb89cb195e3a8c6a9860306663a8caae86850a42319c832951f0c010abe03b82c909fa18a4a56826b1d521f5c4e589c9120e317c5c782af146e29dc5578b5d16422cc49f68b0f0cc639d431686310c6617ec2fc81631d2e2a342eb85ef29aa04bc1a18b7f08060f8c8658ead03da0ebc97542afa95a1f5c4e48b8f18be272c4838caf1d5223e403b81592abe4dac2fd85f902c63a5c0bb8a8d24da4134157872b0cc23bac75685dd27ce505c9f98a93143614c450a94ceaabf0ccc8b489a70ed210043fd8b7f285d056675488f9295a0ccc03d82352abe17ec0bb904d055e0562aafd55d285e554c7e89168aabb08d475189a72a65550e8a889a2a6d702649b549a784520acc179471d946e29dc5ae8b2116622bec33184b71cea1f5c6b08217139627442c8858f109e4544638871d1ae6269c43585a90e8a03a4aa1555b8d0a14844ef545386a2514aa99c04500924f2e1e0829089fb18a403684fd0e661d34a5487d7139633dc6578dd51e73142c5aa4dd58e661fdc30193168a172d745908b31096e39fa27ec62900da52b4a26850b16aa13f4a5487d7139632bc79c8603178617ec2fc955b12e913f6036850b16aa52b45338629289a1f5c4e589c9195e317c27e92ab0ff6100479c931727960af415d89751baa05ec31385190c014f2e9e588df0c4e25d482cc51915413ce603d82b50ff6100475088df045225d227ecb550c525134a9892ab27d61fec20093172a660af415d897502f6180464c84fd0a32069c03e450b8c525134a56850b29520ad479c8b5d0fae272c65790590c062f0c2fd85f912fe556e0bc851f2a99416603d87fb08023a8446f822912fd3ce631494a9056a01ec79c82291d413ce631494a92a620ad4164944d1e72105c46f4f39934a00ec48c8951138218c431987d7139627444e48caf142a2f4c62f8bd7a09655c2285c7d7139633dc6388caf0a162c6c5958b5d21ce12dc3fd85a30b52100406c8c17041e0d9c5eb8af48a1752b403686290fae272c67b8c71195e142c82c8f39262d554e30389c29e73)) (q (ReplayFast.packedGroup 6 0x52f46578c5f12fa36420e0c06d03822c8459887d713a625f44e48c5f16aa13f45ae86631cea0b6c5578a77146e1c0c06a91fd102e1ddc8a68745134626a44b2887714124bda0e0d4ad11620354036825b03822c6c59584b70fae272462f881710361da421a8fd9284a01e49e3868512fe439ca6b86a084b70d645138a9f14ce2ca43eb89cb1392274c6788caf18be25f440d8435284a14ac6c841c181aa52b40e087d713a625f486a886f0cc60d6473a87d7005e272c4e889c913a633c46578a1517a6317c4be93f91b21070606a87d716262a3c52b8663139627444e489d319ee2f4c62f897d207234cc0acd0b70971035603694ad02b229cc5558b5b16a62c7c5b3866304b62d8439a876b051a2cbc15c8af903822c3497d8e03096a12ac4f089e313b637444d08c5f01aa1c3c40c8565226214320e0cb6107be2d6c3b58663163e2aac5398a3307ae27d44c889ed01aa216440c8565060a0704048896511ba0e021efc75316ea49fa1c0c73525122fd4388840f133e37cc4c38e4485732d6c3b58b670c520ae458685f71e5d0ae65ad876b16ce2c7c31489f5132227b46678819167a10d473d83d923ce3fac7a190490bf216e40bc89bf2736382402a851107010a365ad8b6116a655fc5b3425b82b22d9c31494ad04b60a3457c83df161a0cf42bf91e71fd623e42fc81630a32147c03e816d02e23bec4df8783065a0ae4a0982af086a1ccc9c9457f961a2be40368b5316b6198c58f8aab14e628cc16486310c6615fc4f089871c8a31bc306890898df276c62489e111da18cc31882c90e062d6c5558a731466242419e8407087636d47e991970eee0614048837111ba494a2bfc63115f22c3419e8aab14e628cc3148c890c06182c2fd94690b5a058c6a089ec87bf18a4a54874d06665134637428d84b618a4036828d23ce23e42fc94b50a32526a146c159295a18a412d828d161a2d9c0368b5316b6198c16480770e9a08d403a83df13c23744746857f0ed201ec8b49485137d24266f990e912ca1ddca5b43df9e46488c3198631155629cc51985ad1be627bc4b28dd10eee095c9af428d916252a212dc15916ce01b45a98b5b0cc62c7c59784b704b60f7c57c828d24fe1d0494b428d946629cc5558b0d067a198c14689e1130e257448f8e45182216442c78217109e21cc30880eb1ea10a36586833d080e12dc33187fb0c1e0a3434c8983131a3ab4479859d06e10a365558f81146637cc46a88a3067a101c25b87030cc629cc146821712b2454448f89092a7206ec8bd816687bf056412d8b0d165e2d9ca568b1f00da2d4c5ad8aab14e628cc1358359096e198ca5e8607035e1d046ec85ad13c2276c4c3895d1ba231241ef4dd9896e198c4f789ed130e25746e8890707bf30442d192eb0b1e07ac0f6935f102a15a41ef81bb2301096e0ac8b2f16ce2c7c0368b5316b62aac5398a3304b62be45ccc4b70cc618c431994bd0c0e06bc6ec874113c2261c4ae8b989bb3198c93f8f811be625943bb8d83132227b480d4d83896e33dc6388b9898df105c28549a78b52168c0758e3e84b705645978b67163e01b45a98b5b04b61ccc0d7425b869a056458f806d16a62cbc25b8b6716b6198ca5e8607035e1d0412d89ef13da261c4ae8caf182216a43fd820f2aa922c63a695308b5b18c4319922328d237cc2d688188a170ad446f89a7137d0a3625b86631f02085c6f99151127a3ab41a08ba109ae4a4c458425b8c52513431886331e8e1464a61860082b301b40ac8f9904b62a7c5a7940316322d445aa87d7139627444e4899d17a6317c42c8ab1145a0c142b28aa909ae235c49f8e0d08760e44944873d059e227a12dc15900da3e6412d8aaf16ba2d8c590945d0fae272c4e889c919ee26745e98c5f10b22ac451683050aca2aa426b88d7127e383421d92890e720b3434b425b851a056403694ad0fae3e644e58cf71d86096c4e589f5139632bc585850b0ab71d0490e450b9392317c4e88bd3139632bc5538a6f145e2d645858a15207218c43199223174d096e4e48c5f13a22f4c4e58caf0c5227d45538a6f145e2d6450a90390ab6479c7f58bc30bf23d0c0b98179137201f4288801d065a096c6378af724fe142a637c22b0b72040c02a93ca8ab7272c4fa83d90ab527d66578cf70c521cd42fb930f0ed61dc45518a6b1f662c6a2adc2c91392317c4e88bd3139632bc5538a6f145e2d6457b8a152072142e318863329110f6603d8235069a31ba146c15900da3e641468a27153e299c5a7940316322d445aa8b290fae272c4e889c9195e26745e98c5f10b22ac451683050aca135c55488d7127e181c72187fb0e7a1cec1ec855a89fb360c285428d80da05647cc89f50fae272c4e889c9051a33dc5e98c5f146e29dc5578b5d16c62c845988b0f0a1621645588a2d1cea12dc718873909f90a367cc89cb209a0a347cc89cb19ee41349c189c918be27445e98caf18e20d6478e86310c66488c8a78e431a922a9c5378b590e8255c24fac15900da3e643eb89cb13a227244fa8cf717a6317c51b8a77155e2d745b18b211662142c42c8ab1145a39d425b8e310e7237624fac9cb209a27d4146c607051927d64e58cf7209a4e0c6578c7107ae0d648a786071c8635245538b1d0ff612dc4fa943a89fb0c140f5856524f213f48ca504d96562cb45498a1b26a5) (q (ReplayFast.packedGroup 6 0x2d6c0368b530cc6071c4f78dd1130e3b0c27e850f29ae26fc38e81c08a1f52b4036815901662d9c0e389ed195e2d6c5a9866313de37444c38ec309fa142c28787810f063bec0ea92f48a1f01b40ac80b3038e2d6c5a9866313de37444c38ec309fa1a844df817b19325312285c60323ce1fec3a683330802142a0e3c0b302b20354036881710361da421a81c102f60d5473d94d7251641b48f38a45038e074c37285ed0b6507067ec938b137e1d345f3852123ce4a7205bc9691ba2347c9058bd90b9502ce06a806d016e1f5c4e48c5f293a01b405b8b5501aa52b458c81590fae272462f881b086a205c3b489cb195e299c54f8a2713a625f405981c70aaa3f64a6b857f12e902de6bb80b70382056406a881710360c243d387d7139627444e489d3195e35cc5e98d4b12fa435428788b114d628ac5ae8b0916723f6c911855b225a316c8e4856723ca344409a85ca9163274c4be90d5139633dc40d86631d862844a6a8d330cc627445e993f9139633dc6948caf1036285415c8ae9160649fc7e481bd17ad1e9e05b80d503820564a5687d7139627444e98bd312fa143ca8289cb19ee206c21a88170ed2198c76187a729aa34cc33189d117a64fe44e58cf71a52274c4be90d5195e206c50a82b915d249fc2218bd68f4f4e7c2dc810529d22f9c28c941d264e42546a1450fa1aa32bc40b881b0612143c5358a2b17ca2d72287c81719ee206c18486631a524fe4a6a90d5195e2f9205bcd7702b20354a5680b716ba198c3eb89cb13a233dc5e98ec309fa143a38ec6d50f3e05e415746a18d0e0af45ff8353211e1cac28f80770e6652a4607863d041e17ac900450f902e206c3b484351fb227040bd835529ae4a2c8f3855489fb148474681730c3217fa05bc0b70382056406a806d295a205c40d8769086a1f5c4e589d11392274c6578bd3171e25f428781c709fa155619b85550b6617b41e692a108f205442dc44fd902e1da440d8435195e143c7ec94d709fa25fc2bfc6850a4223e401a944e89fb206c21a94d7102e1da4657850f19ee3f6418486631a52285427e85b30bc215fa2aac74b0a3243d42aa872d07da1edca8f457fa4fe3f642dc83af04ea17fc29094c084b7096c88b450fa3ce1d34a4744fda7f243544d28be50a424a7474640b782b252b403688b1016e479c03c874b0a3243d40e38a1111b615549cf81e70f4e1cb4a4983ed1a85125e05780a9152e1374282428d89ba42720e3c1c724224a745f340b7916202da0e0c0d51642070457f8b1b151e295c50b8d7512f627844f7855b1a66206c91194690c1644ea0e0d4ad16422c6c0ac80d503822bac3eb89cb139232bc50a8c5f24fe412c50b8a8f14ae34cc40b87770fae33fc9e941c1869a22c48f380b70e9614645508f3720c626ca05bd1e7284a3ea403e83f31efe02dc0e341598e06035403694ad02b228cc5398aab16b62d4c58f8b67165e198c8fe81c115f20a344b389ed102e206c3b4849720de2c3224bc435165e2d9c58f81af2b061ccc59e94d727150a3625b866319ee32bc608938324fe3e0410b8df310e624f48a8850f12360d0442784d7092d07065b38b2f03822c348608b2f0cc62c7c25b8cf718e232bc608820f0c0e1fec2d4840101b24eea0e0cb67163e07044b389ed102e206c3b48435284a1d2c9c5958329ae2cf20e0c3d706b22c7c33184b7155628cc67b8caf27061a5439981c113e625f430387fb0cb6063491941c1902e206c3b4843514da4e2a0acc70301aa01b4a56826b038215fc0ac828d28f62c1a146c7030afe198c1468a3714ee2c8459884fd161e2bec73a82db067a1f5c10b871d139614f448d95430e890a3633187030d4247f41468a5b1526286c5808aed0fae0cf420389cb139232bc6728907142a317c3fe855b1036465487488d7032606241b88909842e54e2146c66323fa12dc73a87d7005e272c4e889c919ee31c46578a151ae62f4c62f8de1237e4fe440d8741051a50ac57446a1942e295c5478aff16262bac3eb89cb139232bc50a8c5f0ab63e04a39457f954628ac58d8b4f16562d7457a87d7139627444e48cf718e232bc6b98c5f24fe3e0440b881b06120e046f989ad0ef2159c2ae8fd6870339143e48f5e82b3056458c8b5516521f5c4e589c9195e317c6a5881710361da421a8fd92b062cdca6b89750d0a14844ef87290e620aeca278dd482b31c0c135866302b228dc53b8aaf16422cc427e8afb096e39d410f82170e3a14f43a289a3135245449b541598cc61f5c4e589d11392274c6788cf717a6317c4be8d2920724fe469990d502b221bc62f8a15195e31c467b8663096e39d46f082db051a36420acc15916250a367c082171be64544756835f0b4d096e221896483831c0c06a806d0382096c53b8aaf16ba2d545908b3109fa2c3c33191fd1cea1f5c16d89c913a6317c4be881b232a253c8a6874484b7070406a806d051a096c5518a6b14562c6c5958b090fae272c4e489d3195e317c4be855b102e206c184843f21ce4c7c3fd428d86b2289c54f8a6716322ca43eb89cb1392274c6788caf18be25f48a68d9084b707041ac80d50cc6096c8fe87d7139627444e489d319e233dc6578a1517a6317c4be8d2927f2206c86a828d16020ae62ad9468851b28546578d9084b7198c1ac80d516262a3c52b8a170fae272c4e489d319e2) (ReplayFast.packedGroup 6 0x80c1344d9d82f602726c8cdd110b135063e685a49a532f6427e4cff8cc639b2654c1731d963ea2218d077086131b64ef94a8909b32bc3fc835b203d1e968aa91e68e4b0d7c34c44fd875e2132095c2bd041902ce0cf81a1071101b66cc812b0c5201b40598b5716be198c5b48a7b14762acc5b594ad16461f5c4e589d1139233c467b8c71195e33944838bd31a963b0c6548b3309fa2c447bc872515fa101c19e927f1c4e246c88b88a311aa1e945a0941f1f92482c2ca8cdf174207cc87747a595fa18e431e937b05ea309419e840718320db410b9253018254e4a9d91968e4b0cdc5b48b570cc60f046368a11273616e431c863d00aa041484a8725210239b43fc820f08020a442f58d428e4b16e40828be70e4913f65b48b5716be198c5b58b230fae272c6388caf19522ccc4e48d4b13a22f4c67b8cf10c5229ec51d8ab30f4a2bf427e8b41283e375c905859524fe53725fac255174113f61eb8b2316ae2dac3318b690fae272c67b8e4513a22f4c4ce8caf19e218a451d8ab30c7218f49bd82f5088e13f48408b65280a49fc73684ab222e085c46a893d17e913f627e878329ae3f644de47a58cc60f04636834d1a8e4d448b8909f04561e945b24ca98c0e12dc73a87fb0b52083c20080d906ce4eec57e47a7818203ba392ca110b7245c431e81050e491e9674689bc895b1f0c256872c8e4b3a3415789bc82573664095434b9086204424181e51a4d04ae03680b316ae2d7c3318b6916d604ac588834b295a1f5c4e58cf7195e3b0c3928afd1c061ff439990810c06404474d87a48e4b01b40598b5716be198c5b494ad0fae272c67b8ec313a22f4c657834b02562dac1e08c6d0b722844082824526a22d9439284252021091612285fb151a1e9a636c3c10cc6180c30c91e71efa1094a7c8b651d1a4d3a392cbe70e490d2e059812b16222dac0368b5716be198c5b48b330c0e1f5c4e58c71195e1ff43fd834b15f92ffe1da8ace845308a46f94be596662d047e694788697100438083c117fd08a68a8834b174104ae059806d16be04ac57e822917ca17e42848b2316ae2dac5b283df21020f5c3318b6914762acca0284b50fae39b44e58217195e26742fb904b0e2a1dbc77a4be597862f9447c92a1137a29b63a59058845302cc5b5806d16d2180c6548b3323ce185453684170e9a0ad4a2688df1d4231b44de8229260a0ff2654c603016604ac5b5806d16be2d5c5b487d7139632bc3318cf727062bf453d8a3b156649fc6c18b22825702cc5b5806d16ae2da41a68415025632a45f2908116ae2d7c3318b690e020f047db838699532d7c33186030c32479c3eb89cb13a233dc6578bd31d863df45b284fd17ce0ad463683fc825710541ac83d701662dac0368b5716be198c5b48a3b15662ccc0958be521022d946bd8cf7195e4e0c34b8f7d1c4e0b643089300825702cc599841516d601b45ab8b5f0cc62da43018ea90fae272c638812b07522ffe5918d9d1ce904ae059860300da2d5c5b487d7139632bc7be8b6516be198c67b938306b22c8c0d7874102560f5c51d8ab32602060c5f3944d030601f42a2905917fd31be40587ad101d31b62fa817b29e226f25ffcca913791c962fc85190bf623e403a941d0f521c942dc91711c1250f44de4bf5854e1c4438a876d0a192f965e188f9137a0af41a98ff507fa07340b98be7055d2f5e6ba8b6894db42046e34a4586a60ff24fac1d522bd26fe19d8663043a0eac7ba86a1132126a618b83f8929f185c6dc91c7100e349c7c5819b275d22c63b0842b10211e9e74b85dc8e3b2f9c3c190a68dcb4a84223847e8d4333dc6728c6d123515fe1e082350521157e75590148aab2354944425b91ae24fc0e3d2891c1907061af8d7e8167366405941598c5a2c5206ac0af0156197a059c06d01aa02cc0ac8b5329d62d9a0acc0d5016605643eb89c918be205c40d843b242906de50b8a8f163a1dac40b855f28e1056605980d500da561c036815907ae3e640e08aa314d628ac58d8b590e6a39b43eb89cb139233c467b8caf133a317c7bc8e451c1e06dc713881726f212ac88b87730ee2085c46a893d054e143438a41c180da05647cc8d77102e206c699876b0eee2a9c5378a2f163a1f5c4e58cf1195e096c0dbc7411cda0b643fc4159a8ba3b6a059c0d500da05640598a3314e62aac5ad8b53163e2d9c33191fd03822c340e38b3d09ba143c83789ef13da261c4b48dd1195e241c2858ec31c8a48a42e5855b244628443bb8ba515f22de40db941a8a1f137430191e7059241bc4f789ed13e625a46e88caf12fa48a42e587fb0cb61ddc0d8931e838f02cc0e08b0d295a2c7c06a8b6716b601b45a9866323fa2aac5398a3302b2166438185bd038e41bc4f789ed130e374465789070a163b0c722855b244621dc42d88dd0a1e2be42dc9171020a53a4746851900fa2f9c4df82b30d0e0d3c7a7450f91520cf4a0d9197123e031c0b3859701160044154450b99ee32bc72282b8838f2c3430191e70c2a18643a6833300ea41bc4f789ed1ba232bc7468c89046a5214aae41c1816652b458f80d516ce2d6c0368b530cc647f45558a73146605640e389ef13da261c4b48dd1195e3b0c72284fd0a16070459e8a112452375c9058af90eee1654825927f10e637cc427896503d206b44df8a4520da2f0a0e0c1590166))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf744c8457f81c201b4227844d1df6158e41e900c899f16543178bd089632f9c19343dd8afe2d821a4c1cd1d3508a633186070ff627844c3938313b631244ae84b7182206bc2d185a90e821f342c783dd07b606140f68228855f20b43b48cc7163d038603682af1f3220f479b84cf01c231943eb40e19b3201b41a4844b099e20f43eb89d312fa27246a58b8f13a22f4c4e5899d195e31c467b8f37055e3e642588fb30f7624dc31490d50ac628dc53b8b5d16622b942c6916713ae4edc61783b3023629941a280e08ac7158c5c48e0f1efa0ce41a68f930b363ab249bc83d0afe2d746ee8ae48f773ecc225883d10de3d7c87390b72b0624dc66744b18fae27246a589d11ae61eea1a4cd99099e01b441e87d7139632bc4e48f37055e3e641a48fb309622c3c5428b3089631f5c4e58caf1392352c4e88bd319ee3df4713942f080e29021a4ccaf18e233dc5538a6f145e2cb459d8b631efe556458593830b1a1fdc258922320ea1d041a48228899f01b441e8f37055e3e645fa84cf169e2cdc7618b0708962c643eb89c91a9627445e98a9f144e20f47094ec38fae27445e989cb1d862c62530c9c9171e27445e989cb076609441a18a609d872a7c5138ccf09ba385e3b686cb0686246c2c9859517b22f443178fc89bbb38bc416457f8bee1da441644cf8e022fd4036883d129e3cdc1578f99066e1f5c4e589d1139233dc6578d7317a6352c7618fb70afe133c2258ddd146e2d745908b3f1c27333c26e87690eda1b2c416862927b537767be8e270c06100423d8e170b6515fe508857f0c06091c7be8b5d1642384c59f44cf855e01b441e894f1e6e1f5c4e88d731f6e27245c78bd313962fd47cc84cf146e2d745878b2115f62cfc66784dd067a1da43b686cb1236164c694862917b23f22694ca37105a10d469444cf80da20f44a782af1f323cdc3eb89cb19ee3b0c4e88bd3195e0cdc5fa87351efa389c30184011f0618fc3208ddd1e72113478e84ce9f0732bc7be86030bee1da43db8e9a97eb1c04036883d129e0abc7cc8b511e6e2cec3eb89cb19ee3b0c4e88bd316c62d6458e84dd1e3239143658769048e15fc57b8bf5089620b43148f8297eb32bc5b18a2f14de2a9c585904b17e915fe19b83c11422479c21282350afe325c1c7814f00a92fd6657833d24fe246c6f985930b2a2fd27dbcaa3092e2a3a7d9cb25229e2cfa7d4c01d003e25d2005c01b001531964e889c917a631923ddcb5116b22cb458e8b3b1de2137425b8fd70ca21eea4ebc73913ad158e7be8e0f1c4e1cd45c480310a7210040ca82d907ee37cc14e893d0e22158c38a4f8b9e9e2c625f7c5f317dd3e0e4e9897d21aa27246a589d117a6272c6578cf11f322d445ac8b6315ee29bc5178b1d1676137493f920b1bae1b2c2ca94dc94833d7c85b948d1482383c7138b891c8a00c425b819505b22cac549887309ba22fc7ae86ca98cb352c5a78b1916522cdc26e858d18ca0e6e365839b1d593dfeab98b629ebf3df45988b21096e3e0a7a7cb4f1652560c59b4f4796122c0c57f93e71bad3ce63b4878d1362007400d801f26de26cc78c89749cb34f3c00f8e589e6f18ec171900d14063b6e3c68a3d0c7638760e881cd17d21802542c58d1c3929065ae8b310b1a30bc5aa8e31155e29dc51b8b211e72538426e8cc7096e1ce431786cb060e545c5d342af80da1dfc1578a850f5a1ebc3a48be71c7a01b43db818305c61ccc41386290c7e3b6c6ee844d1e3a1f5c4e589c913a633dc6578d4b12fa435452084010ff229dc5ae8b5516622bec59f916702323752520c47b08fe29040cb82890bfe1c7c1904ddd9bba38da78ec06d05c645b42da85ed0e02079477ac3cd090137768488ddd22413b6e0d181a9090611fc1d4844d1e8a42442cf8e369d5711447ec809a950b2a14036883d1bb23aaa765c01b212244846258975080e43f2755c06d107a1dfc3808ca9066e1f0a74dc5fb289616e2654cca90c7e162a6ecc07900f63762654c77f104d150e34285210a852a1671e806c88632a1450142af80da1dfc15784310f5a2f9c3a6874b0c32379c6548a892422132c398802520f220a2218c06d055e1dfc03a87011bce20f43db8e9b23ce10c46ec4e9b8782379c11a8425192e0e3c08181e69bcf01dc7bf42af80da1dfc15787ad0f5e2f9c3a6874b05c61f5c4e48d4b0f6e109c6f383c1192e11ec0cf844d071e08ac413900d0c5238fe00d801f1c7d379e74d877f0f6e3aac997823f0402379c398851f003a2e0e2268b829d57109c3db8829201a47a421a844d0036312c848919313613a6e22594249c7f4dbc4d889c32b0626ca171c63b104d0abe036877f055e20f438083370f860b8c03c8b850b150b8e3bf883d0f6e38f46ec842505c6079c64b4dd99c7e01f23dbc44f0c8220b2171c77f22d208d41998dd9064e1cac39494fd05c614843db95329bb30f1c34293a701ea54ca3dbd453003619042fd443180ea1dfc03e851927e2524c3db8828855f01b4218877f1d5220f474d8eab0352068c64b8dd90e561ca42f8882d20f2113c1574eab9d5238fc3134e9b889620b42f98b80886320d42184e9788a650dc00f801b13853a3609080469c7f14648454dd98fa21a1c11f9454910f09544434db9856a36e45cf89bc872f0e5c48d4dd58cc6303c5ca86949b730ad446f4db5862a) (ReplayFast.packedGroup 6 0x1be437f881f048a1ffc784876b0bee264478c8e66998f33b46634f098bbe49ec2698f091616370416b4f098e6a1dac5588f8d1322129c65789612651091600586f9048a2d3c5ac8b2b16362d7439a84b71dbf453c5ba9072848b207c00586f91f321bfc1228b0f16d62cc4590945d1dbe4fb47158b3e9dbf2cc45908b55096e2b945b58eef219e2b32122c00b0df2207c37f82450fff2d5c285d433160d091600586f90dfe207c76f824515aa285c52b8a8f163a539c591424580161be437f881f0a163b7c25b8245096e16f43ff8b0b15c24504777c04f08760ec478447ff896e1cd4a588e0e848b002c37c881f0dfe2c44840907d13162f043038c8313c616a43ff80d90802101c57e83c520b60e2403b8ea904893b7e5968b2915ae2ccc788950a8a17142c7778b1d16462c647b78f3902b23b7a777cf991dde2d5c59b8f3727d638aa777c4b720223bbc59d8f7f20db18b45dc4eef8e6a1daca1a8eef13c252343fb5011a7c631f483e450b9f322c945808a1b1526296c5898b2916663c443168e5123fa27b42859010a0b31cd47078f8d13061dac6098ef8a09b008c093504988762c0280fca8d1c51406e1a18b06a02b2d043b58b3aa0233e64663899117a633dc4f88819292e12dc83e4f5f9f422bf279ccb1d0ed62c8a79bd40316ad3c46596876b1665207e005883910564034413878d0f3e01d440f8a410c2a18642278e58903f002c41c88270f1a20ac8068f370df2113c157881f26de007400d801f2aa626cc4ba89b913861cd4776481f9f322c245ac881f16b93bc63b4878b198e38dc1578bd313a21f741d483b50902078c566481f969e2cac59c8b1b0e6a12dc40f4ed187562be271fd1ad1c8d38a62fc91470c01382e08b83b107453776226844f1df537663038ed09ad7459459e4bf596024f9c2d24bc79656296c5498f1116492e360cd807c950b20dc5c64a558a72503a2bdc57b2295263e336866f109637ec8ee85c490bf53cca9b809a8d47147c4ef40e18fae03844e4453f863e113c218d0911362007c00e936f0036270c4ba83430b1a4b121f2c3c104560e3a179c3c1295d0abe226844f1c6d03865878b31150a2cfa005c06d01c20bcc5ad8b1f00160f945b3853f0c5218ec7cf8a55167a11442188b2f2b06181c351898f10be259a005c2f301c201b429f863f1f3e1e340058759106a310c7148baf0c360ba4a1f400b81c20bcc58f8b5b00da14fc31d8b3d09ba3e7c17a86410c7e18a458686fb15c6443c5b3883d19522d8433583431c8e26444cb8caf12fa0abc226800b1422180c80a4a65906a253a29fc2f300da14fc53288231df6113c50148238f1a1134416453f80da299480642f381c21bec03682f307ca14fc314863f0c8218ec52a87d713a227245e98d4b17ea208c7788bc7131e1e7c7dc801d003e4dbc00d89b11e7226ca5fac7470862553471f4a5580da18ec1f286fb221e29245e3898f0eba34dc8f38da50b7204042f6482380da0f943d688230d46263a1f2c75907c914fe07082f314aa01b437d853f14ca2f1c4c7879f104d2f1e6b5806c8a7f19e43bf8747266a51343958327057a2f1c5fa936f003626c43eb8951007626cc4b689191386137412883b313a227242c6853f17a62e3c6a58dd7037e391c36687cb0cde4ab4823856910fd2fd62298e7b01312f1e5e38a3c94ab01b45fa8a5507cb20d41f24a5580da2fd452a898f1ad7112c3514bf58eba34dc0b98fea94ab19e43bf87470e560ad4a5443278cf20c9a179c0e100da2fd4314863f0c8218ec1798759106a310c7148baf0c360ba42c587d70f8627444e48bd31a962952179c06d17ea038431d86410c7e18a437d910f14ca0bcc3eb89c91a9635ac3eb89c91a9632a47788f4713a235cc7db89d312fa2e3c5e989cb195e3d7c8088ddd05ea382c80a8dd9216d405619787fb0fee1004399847f08f652441e1858b00f2079a705ca1f14be523458a8e0b0ff61fdc21c93949bbb37749b7501193922e3c21a844d1c16377600d89b11bba312a7afc7d71392352c77889d312fa27445e989cb195e3d7c85b948d1bb33ce4a4f4ca98cf21dfc3a38dd919521caca79925929220afa179c63b14920bcc5ae8b6315ca2c84ab08b3e85e718ec320863f0c521f5c4e589d3195e25f40058a111bce3c748f386151a6e0cd4212858b05e6546c3e1400b80163d7c30185b90b6617b40a9815102023e0e240954508f93d7e3fd87f70cb231943998581292129563b4878d26de006c4d8801d003e48a44d9400b886a11340054a498c7619e43bf87470e56292452a4f398cd6421a52aca1114a92fd60368bf51405065e0e18197279d3c7611d91e7142137763358a6097eb01b45328f3701c2443c3eb89d117a62fd4227844d1bb93b0e2a286009c272c0460a90a89c174b841d98ad89bbb4034413936f003626c400e801f0ed226e466789b298db2cac60a8e0a98cb4484203909097eb1dfc3a389d694cb20f40364a418bf616e40e6944a93af19e4a16872b15021ae249bcbaf0ec24c92218c4310f5a3eea218c2bb0f1a114414784310e591eee1aa8bee8aff147c63640e19b320382157cb2f0b1a246c4b3891f12f629cc3038e9f1ef2138c32d91671d0606c469a40e181c201b45ad8b5316ce20f479b8b3d0afe0abc7cf806d107a0f763c68828855f198c41682af0efe)) (q (ReplayFast.packedGroup 6 0x1fac806844f07520f44632801f1e8a4dbc00e801b25fe554c00a89c2a14f429c898c6790e8e1acc35a947f23e943f61e987f0a1d3083c1c750b78cf21d1c35986b528fe08ec11990b2a14f19e43a3908b8d661ad4a3f8237045a42ca843c2331805407ea3f8e1daa122a043974c7f87a61faa625c67b0d6529361db8c7e91d3198c47b88fb1d6e246c5e989ef0b261654a688d1f1f8e2f4229fd01f1bf220e45f8882b201a1e343f583a91c3a0f141e782af089e3d1429f801b003e424400e88e9189629344ba4e1d9c3a28f283cc4b71af941de176807ca03f407c83683cf07a231166ed8eeb29664a443038c44a0db37e46155059875a397a80fcdf9185904260668199021140468848ae6979b0ce43e68bcd07113eae5aa8ae5164220745664e618cc63982122c245160d3ea67c78fa90c4d3e3e2a98f8e9f5306a40d184829f1f152c3e34f8d9f1e055a7a7d3ed29c1398625b8d4e9c532bf45918ae708b62b3a6fccd990229376e16b8b08988b3114a414d4fa496168a622c66305ae3c2c5808ad315fe517c55d84b708b61f346224d2d95fa2c8c5738fcd25a9342e41f842f175e234a676d2cf10152f962fd85f9151a28025ccc31b04d129e6a838b56903f342c36247ff887616b2287c4b71645076e00d8fa8822b002c37c86ff00ae04546ab81db16122b7c5af87ff0a1e4fa416b80852a0a10ec1a18ac713de0ec475b92e68fff076c00581151aae1ffc584800b0dfe0b5a3ffc1db16ba045400586ff0df21ffc595800b1636355c5af86f9169e12dc9f48b39143a256462f950483b704540058d570dfe015c37c81db16462c4440f850f16821374a358b4115ce021477c834304a22b3c4cc83b1022e4afa40fc00b0df204546ab81db16ae2c8c599866316d62c4437f8ae7103e2bf419e84071f55207e00581151aae076c5998b6b0c0e2c8c37c8b57096e198c58886ff0ffe0d0c5f241db80161bfc37c81db161e2c8440f850f167e13745aa86631bb62b9240fc1db00161be45aa8663161e04546ab86ff05ae002c37c81150dfe1ffc9a0408582060f2c2f2808483b7002c0ed850f0dfe1be4422881f16322c1c56e8b3709ba4374562843b2a91207e005884503b6143c37f881f15aa2bfc58a90dd157a10ec12881170762359475c83a4903f198c005884503b61bfc40f8b030c5a29e24adc95b132129e626e8ad321ba2aec4fcd2cb1c8d207e005884503b61bfc86e881f15b2287c560843b1dde0ec425a92e111ee23ec75b8cf7195e2f4c4f79173244629e240fc4dd103e2adc31689f91ac9207e3318e28903b12dc77747ed896e0e241c380d9041e34b20edc00b108a076a2d6c4dd1a9d076e00581db103a0564122cb0316022bfca17906c82b3091450b8a8f16262c540ac8e1120dd091633186ff0b5a09143f689e11d6e25a47848ad9076244da3f6c6ff0cc61fb44b38e608fdb1bfc33192230ab633dca8a8d0f1c8a33b453c881f173227bc319948d12d2421a122c6ff0cc626444cb8bd319ee32bca8a8939128e25f44f88d0f1c8a33b47db804f048a523426e8df8848b488c2ad87ed008609122d6c6630dfe16b44f089db13ca261c49a89691ba2317c4be8d0f1c8a3edc9fc8fdb1e122b64592824f22e610ec8e4840b045116b633186ff0b5a259c4c88e6193da3984a468f098c5a421a730d2230ab6198c3fb873f14f200c40178a1f29a6286a2d6c6630dfe33dca8a8d0f1c8a33b42d6948d1c5313746edcd651b07386c72345ada446156c2d68b9899db492456c4b9994f227cc4be89ef1d6e207c319865b0362094478d4a799fb6207c457cd6515b1207e33193f9049e391c26e84db152e2e9a2d6d223132e2f4c49c897d13e23edc7ed885b115e077c32d862d14be16b240ec00b0df204546ab86ff0ffe0b5c5098a8b15a62c04529942f15d2517c57f81b3a99a198ca5e84b71732360c6088c4523fa25e44c889ed130e1f3432d824f10363de422d81b31a691ffe1e290690ffe2a3430085f9033a3aa45f3823f25d242cc02580cd274d1ffe8348e610bba28044f58e290bf6543428c8ea90c4e06a482d47eda446156c2828503015e12dc52d82458b5a44ea0edc00b0df21bfc5138a6716322a7c58392ab03b64fac7a7896712d232bc4bd89ef1ef244ea0edc00b0b7a2b745838a9f14ce45dc027843b068609441d890a911ee23ec47e8eb7195e241c65f8d7319f225f44f7919b04fa34240ed8b7b05fa541a08ac00b108a207c00586f91f321bfc122811516122b7c5a78a6b15462d7c5ac8b1b16ba1cd43f693e9167254141a189ef13da247c4c38caf0b2616545c48e45244638023f6c5df0fda0ea41e28af5080e29e208ac245103e002c37c8f99022a2c3c5b58b6328ba1ffc9f6881c8fff2dac2ef8c0b24f61fb408784d307522ac44cc88ff22110456122881f00161be47cc86ff0ffe04545b290810a1e2d045888b2309ba2acc53d8a3b15ce3be482c834313222f4c25a84ab123a33dc65785952446376a51cc5f71321143e605901f24f5045600586f90dfe207c12287ff1f323c247c68ced161628bc5378aa7167618b48fe850f05ae516c59d862d09ba2b845538a6f145e2b2451c92c9096a260c4ed91730572488c68d8df313de25a46e885cb049e04544b24ced80161be437f881f048a1ffc7848ced1f1b05640db4ced8016) (ReplayFast.packedGroup 6 0x1be43ff8b41291a388c83747ff8df242dc58e87ff16c9320e59b8b57087616b458c4bb38cc6500459489d78df242da29ac66b0cc632a429f424593ae20a20acc53f0c5205645958b390b1a3b145af8b0921be54120accbcd1766342c0ac86d9048a2c420acc53f1766374c327857d0ade3a8c4228d0b0c521b6429a8b41167e2cdc837815913da1ef46578c928a6b342c5d98f091d4616345d9853f0c520d0c4908ead1d3e247c641893913b6010c26e8fb70a6a2c8a6e9cea3108a2ecc68583c50a7e18a40ea81d3039211f424084011ba62d0459f948d1d0e1fea6e9cdd31e134d045b54dd3866e14fc314858d1e12015c30381570ff603646e94f098b1a181c3fd89e113b627944ae896918be25f473c91672646196c09890829d472ecc685853f16663a8c3278b330a7e18a4824881b13de25a4a94853f0c522ccc824881b13de374475b8343164a3c2459486f9064e40cc5968c1519e6170c1d34f09966218a45999049103627bc6e88eb706862c940ac9033182a0e9c2e186ca9d472c9442283c50c5207540e4848120920cdc40d89ef12d237447848b12976714fc320863f0c52400c5d9930d26de4c142c6834325012f3629f8ae9179a0b5c37f9032979b18fc320930d2241248e6388caf12363a8c5e64869a1be41ba34fc7330f7d12f634f8b0d16b62cf459788691b3212f2434d2e70d3f248c34f91eb10d22ce45958b090f9218a48738b5d23f21ff44f08b1b12ba25a450e84f70b8921a61ac86630cd621a45838b0b0df2429a434c66325d23664314835910d21be481982d690d32d549558f8b080e21a2819c845079e0cdc686864f03aa40ca974c66b0cc632a28f5c80320aa3e62654c6410c7e4c3465450598f8a370e6e187be995320e400d801f003a26e465489748d3f248c314869f14d62cac5158b391612163419e8ec516be434448f892112f227b44f08c8325d63664873913b16b93b1631f8641261a26c234fc69f1245394e2268e528d3f18a434f93e71e8e3b144b34bb38c7e190498690908d3f0d646cc88450c520cf45d9905925d21a7c19e91eb25ed4ba682c86290c7e1904986936f0b1a3a7c26e9304a0b30f44422900305ae0cdc37f8d0d0c9e075497450038c7e190498692fa97670d646cc862917664164801469f96822cfca46952f23f20b5c4ed8581066e1bfc34f5059a0b22d0459f8e872a5d416619e91eb146e2abc53b8b6b159a535482c53239d062b3a801d00316492ece314863f0c824c349b792ff25f62ecc203931f9b3238da986c44d26194bee00d801f25f54c3641c83dca60b006c00f801d13654bee00e89c2a5ef514459052f585d21f0a63fc83f0dfe31fa96dc023004a0d5a8f5c58d23d547d62c984e11d3d248e29f8b2f161a2d6c59e8df925ea198c3358b6125b612f65398aab14662d9c30384070cde19b4331858d0ff627844ed89e512ba25a4624897d143a4bac8d78ba1109e212c4558923114e47d429984e7097a17242c18cdf277e506a97ac53f25cf2cbc9738b0ca5d703ac30485a4a5d3078c24052e7967a16348f58d9916cd4b6e80f8b52909b00bc426498f8f92263a438c77310e120164029012a2a7109c8a950f7803243da96ac3a1023604649e6513ba1aa44ea4a6d0d512994b3e1d69348a597435498f49fb8fa227ea29acd490a692f1e50d8bc699530c9c65444e78086139a7ead30f1fa935362718d4c96f702b45bd4ef3888e3bca79fc34d1e7d38163418e04a5933a149b64805900a4cfa8e1c07b238546a612891a8a2a701dc8a948f5869a23d28b1c44722c547a68f490ae9d4301ec75045b18b6255aa962c02527454ab633593b6a273009489c40d3867a034a38ec0770e393aae3cb8eaaa52f05cca9352938ec2508a877c33d21dd319e63388f8a5230754a6550f785e24c8a5b6c3b916d9423e343908e9163210c4584823907a208a296c52d21ed49662bc9442a4930d3c9aa451d81461472921c52d25b5308e33b8c22a43b0facaa0520183865542804c34d201146de24d91b680330bc400c51eb867a181c8f587fca3eb16346f186590cbe18bc0ef51b58cd642f49038c2f1be625948d9c76f04ae50628a1c62d1fed0c9e3a383269bab481c8a18dd4a35b02f4a9c501f8cf21d3c359901f0d69469633c874f000e1ad28cacf99123541b625186889e8b3adc1cf4e299c522d5a76dc2e913bb1f1c4ee858a8a7f3664836853f1e8a3b6c1e883cf078a0ea46fc8a759bb63bac8538a7516d62b945b191a517aa3dd253acddb1dd63c2ca3582d715162c04529942f15762c2c57f921515a603a4335825114ea38b44c88c71195e48c42d4904b096637ba76dc83b1db5464e75c91089db7209c415900d1db54606238829aa2f7459411c832b85360a5c1958268a2ef0a94706516d9c2a0a624b9c59512e5459611992429e8b37e46168f44a2bf153c35950c9887643228aace47156d45369738ab69e8b3d1429f8df9229a2dac8538b5d16c619ac9a0514d908a20ac80682aea007400c599514790763daa7a2ceeb0a7e1a2c6fc8f45214e451c5848a2b14d62caca4f8b3915ea2d7c31690d71ac9400e5769049157e359475c9002a28f37e47758f45228e2c0c9f38b11161618b488151479bf214fc7758f45228d452e1e887eaa28f44dc16b514191ee400a89bc84519853d16422882b1046))) (q (q (ReplayFast.packedGroup 6 0x13ae2758b4f16b241e458d44eb9f32512471589e11ba21b2c5588a0c89432114867896d09421f4c2758449088e146a275c96d108a3d3c87d812717d2177430084eb243a4f624c0c24f108a433c5f286f90fd63ea422f8449088e3e3c51e86271b16540a4b6c04b008e177201acd991956093c65488451bc600d4769896c92ff51142f18ec492db36e486789c312da26cc4ba897f13023b1412883b1096e013c7f7820f1f293b4e31e863929ae111c00d4ec5938625b44d989751302116c4d24de3849e3b4c6dc824f1d8a14643a58de3289a012a654cca9049d3b161278ec517c9400e57d833b15f6307c5664fa9849e4f947548e7b1e9e049c5f485dd0c02012c0b984a10932189c2a986b29e9f028404f81790132041c160854520c13b4ea6b817b0892111c64c8a3c9d8b189c0b9860117d21484023480590822012755cb5d23162d524d4cd591c55128e4d483fc806b1a14290944f0f0600d2250c4a30942378a22dc33b08b506ce10e81b285ab2cc45aa8b21096e0b5274bc73515ed38ae3fd87f91efe1cd49554de3940218026e9c32d053136e61a991ee8657090c1954ced96ea1a6a674cabd1592372c56244d18baa176454684d0995319e4676874728fe0a3c67486010bfe513c6d34bc79a6e1aca5d9c6fd079245ea5cec6011da617ea406d44f0d11200e5958b33165a1a7ea458ab089a327a430044b98baa2a342fc42ed8aa21342127c7d5000e12e46e984b916722c943ea80070d3e2cdc6cc8b3f049e2bbc4068fef14da200c1768027276208fc3a68b9e849f12e46cc8b3f16721a7c59b8b25049e203659d8735035e2c52127c4b91682366459f8b390d3e2cdc3318b2514be1f54003833b10062b6410e94cd0756094435088cb132227b413b935f049e3fcc3ba8b7a9007366442283370dfe0f3c8198fa9178623e4013868710191a7e36c84b910062cfc5928aef1d5644dc34f4a17a3fe1fea3f6d24b1bc51a7e59c8ad904a20eac59d866b202a0cec5a08a5f152e399c96e8991133218cc3188caf1236219c47f8e4320960e7c39d873d1bde11045bd827689731f540038ec509720d347f784150d3e112c74b93b107ed1a7e25c83c50faa001c1a68415071203646cc88450d3e2cac5af8b5d293e4fa473c8bb118e210d44bc92b508f91a7e25c87d5000e0d3420a8fef1d8a1a7c4378b2915ae2ccc9d8866307ee10d468d8b1313de1374820469f8b1a12e41e287d5000e0d3420a838901b221148b18fef1d8a366450b8b9d07ee10d43f686071cf2256462f8bb30d3e2ec45914bb39e6e39445ab4b9d973a4ec250bc58d078a0d3420a838901b23fbc6cc8a6d0fda181c6558e79276208fc4ac83f70e9a36e462f88e9886a346a3f6cb5516421a7e33187ec897336644228ec50faa001c25c844b17664c34806882b195226c471b86292006076a25ccec51b321a7c7cc84b916562bd45a78b5916ba1cd4841469f9d8a366438184b90d3d20366cc8845066e1bfc1e790331f5212f498b807b0e9a162c3e3469f94d62a8c5958af5169e2d7c5ae949f0b1a0cec83a88f712ce25e44f6880d1b2639447f98d1b0726457225ccec51b321f5400384b910de2bb45948b3115ae2ccc19d862d0756198c52d8a9314362c4c8fa84dd23fa23a47238bc713222f4c6e8844319ee27c47bc917321a6394225ccec51b321f5400383d70d3e181c6558e2b0cc612e43168d2c8973181c5dc860714ae2bac5918a8f142e12e2715c6070b1a289c5338a9f15e62d5c56e833b0c5a0eac6a690d71ca23f1c3bb887f1f1650444b788ff17251a7e2c6884516aa4fb43318b211e9e12dc4b382d51c5633dc19b86ff0ed21a7c34a508386763762836c44b107620164028fa29c672b9c7198acea007181c7e5cbb926093dae19d858d1d06259c67292ce9763181c316881b176239e2784c51f0bfd3b1642286f91ed53aae37c8679064e1d1c89888450df20cdc6d787c69d47305496e4e97907232321f6c3ed0bfe41b43e94a6d869a1a1c15e8e97278a1e0400e817907fa29b48b74e978f060aec9e242eda76208fc17688de825719e41a6823302553a1e03b823b180937761a6916f24ba0e2411d80ff00f9374e2668839201a32a49b74d6da5160b02685c4e11f9533b637c853499531904229882a992707ec1344bb3899a20e48068bb325f6190441547978c12077432d40338f2e0d540bd80329907148408347978f2e0aec7558685179b14843984bb388a23a5a49bc83f126e3e8a35fc81b102e10d43b48fd88973384468d862d177216346a686630676247c756844112f6260c25c44bd8a3e540c258415982365442003c4bd02b22cbc59e8b5b15f216345d98b6900da4f7c5e686610cc619ac5a98b61000e2d9c30388351c46259c35f8816979b05645d98b69161a4f7c59e8b2f0b1a21a25d9c15907b920d63038c71195e35b450e43dd907a20d48068f9f1bba0f7241ac83d105640346ee40078e9e001c8d2910f0d711ffe41a842f175e33b462145358cf244520acc4bd0a7e18a40ac86610f921f2c8f5853516562ce48738b5d1d8a2d7c3ff8c71195e41d450e8e43169e129c39986f90d651ffe4f695048a6b12f45e6815923d6198c335853516aa275c5b14535897a05645e686630a6a1b645834535897a05645e68bb30a6a19ac33191eb0f92198429f86291906) (ReplayFast.packedGroup 6 0x15cc374826306661f041788994821b1a040864ed386aa3112247c9b30d06123a762c1e31e9139ee31f86410f0a20f473d4ec38b161f02751cb6116a61cd45b34c83a0020dba600c6410c7e009c33b83d30d6e33a44eb8f1d047a37fc6008a6984be4e5a2bfc98719e21a5c858821d15f100ce5da878f0cfe36e401983550afe29a46ff8c8299d318fc3208ce89cf73ee48fb441d869a0fbc20e82e107f9385634087d29bff18fc320801e849f17941274d9d83d22e5a2bfc63f0f2a147c2bf86010d0a36724adc6630676391c10e895a9bc7008c012835720c5372e24586949b5b03dc2db47a58bca4d2c08183cb0f4a2dbe2f283cb16de01d43f74d6d93c232bc4b48d5d21392a26908872d24222a2439849f9951201d2344cc6b09ba1f2442e40279ab20df441d900d261a32ac00e9481003e006c98292ff00964f4401387991362137434487d3067227e437c89750cc631ae26e82510762045c6358e4693f330b41ab89a504a24aec31490308d134c343cc89f90d111e6637987988d13198400d801f003a26c434484dd0db2391c4d28251076237fa4fcc661261a19fc6ab89b10c5213744fc4d599076190498d4d398f264c82674c4f313ad13266019127047a01ec2644bf39366127c4eb4be9806a2fcc03a4aa59f7a290a4bfc7930e61133602484cd0c824aea266c049006a1bcc41c84cd201a1e663c291f68b9f009400e84f30f362a920dbc4511fd904363cc84ed0dc1012601a8049036e1a04341867f021a05e40ea8ca8821b00d437981b7009221146558c2d0fd61fa41e8897f0bd218e42e7810c92ff19dc341868112fe419a0dbc035036e012431e8be89953027c04c835513792fa642286f31e9a01820dbc03500921bcc62681b7101b36b400e41b7806a1bcc4228049189a275c32785cd125a06dc277846b185a2fa4406897e99233b9440b4a019f9a2802406c319101931362bc857d0dc127ae59989eb16c92fce2a88c4c97d3193c9b889d6937b35b41ff493786260c3c3714319862a0c6437148df896e2c546f28abc8a23087456a445982f22e72035c2b50e9a1caa024c0350de624dc03586830cfe01240bd8bc308b2180475480a30a22237a024ca75009111660bd8be9178501ae01a86f300d62fcc010802506a626f405087871ade4be4370825d03f6080c9ae8057025a3fbc42287c508c6117c22c87f107fa3e342f44bf3806a1bcc4de878713661b8430084ed1b3926f603580350de626f246fc627058206a446f4be99d863c124dec44908d7275c2f58bf30dc50b5638791d9103101ae01a86f3126e39ec0358a751ade503416a406b926e39ec01a86f3009211ac3c386e109da01ac04e40498d021a0c33b89c7137a270c0248027009627044ba86070c5a3c04374446b926e39ec01a86f3108a0b541a98dad003a05e41fc87eb07a211ac84b42d5908a24dc73d80350de60b546228be91d523d3c00f832f0f124162622c04900961b9a5f4c5f90bf605e44eb849f00950b5673d82d50efa2f9c534817319212df62768b7c97cb2cb459d902f16c52f8e4208fa2956b007c00e896c94eb1a04341896c941b0cec5794a0196662c8c57e8ae7159e29345ab42d59cf60b546c2801f003a012c4fdd3892a2527ae5ab86651a59275e3738e150dc126ce2bb85730dc126a679c8b1a932b0b9446f49818cd61c42406c3551a71200e803881a8dcb0094893455f97860adc1568f43013514fe0b985fa8a173dd455b419f833e120a275c679056a1d4439744ad80aa0a6a1f6cc5f1f8d0f4e35b82ef0d650b5616a81791cf61b5404c42d5813e0284641424f87a640a201ac24f006a18ec95d853e836f21141e78d8d066e1bfc2f1905900aa45b201ac2d5049e00d429f8629108a366465590cf095a0fb4a2484eb0c0e142c0db8b592a0a35647be41b78a1633a40db8dcb096e2c2c7778ae0895b093c42290cf1956366401a86f90db21fac1d48a7485ab415412780350a7e18f431c82d5108a32ac8678c45078a41a46168dc10b9a146c25687d106a2026c29089eb2a1215445f144ada0c612b4521451b8a364bea256c783065e026c07c8be7212a12b418b84808a374244982937b29024bfc4d8881d03b50fb65988b5d16d63eac58742d5806a32ac4eb86f9226106ce18e8730824f3c445954035806a06cc422824f0a36049c1a68415078a458c3e9905d1019049e1278cab1b3200d40d98629108a433c31e851b0abe049c31c83d705aa26041328995289e111c1978803064241641f690fb0dca154c79543ed888e0fb41f483f508f617fc3f38a8d0bb50fb62af87d307da428c3f38ef29007111c3b483191006100455a83fa93030d4c00e87d3088e0cbc15b820706420fdc3b48401100751244d488168a37093c6558035036618a442290cf0c7a18e49f286f90db21fac3f485cf021a2654a27867b088e0cbc8938daf0f8a130c18c86e51fca4182086c35502f6006c06b84a3034a0432275cb2b1d462cb2250ca2f14de2a9c5d3420b944e299c54f8ba6836721146cc824f17ca3aa4301803519560f5c86789810abe12841a987d30402082c7f782d509d610d422481270bba134c40181b3169e2b7c57a8b1b08b62b1a0d9d4490d3e28bc5378aa716a22bdc57081b3163913ae1eb82d507ee0ffc2008a0109a613ac5958b2d1e223054594873513f5)) (q (ReplayFast.packedGroup 6 0x20d46bd40e196c619ac0704641980a08dc03e463f8c5e4c1a121c201048510ce3328e9e8653009c31f864108660ca43cc80348c771bbc33b89d68653190431f8433003a37fc00d863b26de009c3148f9f06521ffc71b95531362009c97d801d0036002c41e8fcb03b61f5c48c803b139627244e98c7112fa287473c86590b022e146a591fb23aa26e4ac18a98970b1dfc94c4a998b1a272c4e98c71246225f450e8345064e431a3ffc4330c7e190419489b11f3e1fcc013863f0c824bec31d936f003a37fc00d8951123200ec2c686290ffe44841d7833b0fb6272c4e889c919ee31c46728bd31a964bac8b38119023652840ed90bd236a3752194c4331f3e009c31f864125f600746ff801b00960ddc54c8b851c6e1e1498283290cee076c25b94a6970b37fc320863f14e3007400d906a8ab3181c2c689cb1392274c6788c711a9625f47bc8e7923b6459c91c86590cb6156453841598b1a272c4e4891b1a9619bc8ed815922cd10ce0138433006a20ec960443387ba123c31d844d0c5210cc6cc878d107a0cbc0058b3f0a9a1efc3e28733034216041d48b850fb510ce2478027089a0bd43148d990f1a20f4197800b0a9a1efc3e287330b0230040d083a9180e1f6a0d0c47b09024a8499382f1034210ca603c58d1392274c6a5897d22ce48e48ed8b850b1a2d7427186590cba3a0c08d86091a69300659887d7170b272c4e98caf12fa1fe432e8b7d880244aa538c1b1026234d2532ccb91f65292609f8a7e8da31b443004a41950e48ec5414a3d8bd6491c3754a0396aa348c5ae485f967e2b3457d83bb14e11eee1d783b515711ede11b82928da315cc24f8b9c82fb01e428a809902f9158e119932c85c70b8c58444898912301c92143278a7214cc32c42e996c619945aa415380d652a2019cb21167e34845aa40278f6e054c01980270efe002c3dd8a0305d2158c33c8747064e14d474388eb0d6a1cac3688feb10be2a02174c0a1147a18648f3861517ce45a42c587c105be0ba41738b9f1aa60262501c1530efe1edc5018830947b23e42fc85fb0a3205b45f394e49407054c3bf8033004e002c3dd8a03089e158a501c6790e8e0c9c6d786b50e561f04540832d13b1158e2b187bb0066009c00581530f6e1dfc50186190c2a2f9c2c5883d0f79280e47c94b51d351eee50187b78c7e00cc01387b71f3e002c3dd49f98cda47d23dbc153004e18ec01986410c7e18a43bf800b107a1eec82c8dff00364c1400e89b126de0cdc4a8891909ba1f5ca40846313a209442538bd31a3e29240ed46ab906e43322d8c29d2a791576a9d83e0861b4844265872d0a920c343e044638fae27246a589d117a635cc26e8fc92416375c27f9227018a046c3e4855d1e69054e01383dd02a61aac0198823107a20ac806844f14790bbe1988ff882a7118c0a98615264e185c52080330d5637e48f386190c06208c41e833513ba1ccc17794850b621da43c58e59089e11ec1d487db139627446578bd30fee55a22d8c83d0f8a41643db856b1d5d0cce1998235053512e62c08e8088c7054c30b8a4100661aac6fc861523ce180c41e83351dd6118c77189dc88c720f44118b5d155e2cfc5908b6315f6137433583af0fbe3bc44e589d11392416448d8bd3171e155c2c98d290d95054e35580330bf217ec54684b90066009c00589f90d5617ec2fc8a41107a4f0c0a985b11b7654746c585b508be0cdc23185ed0693015c0ab41538d5617ec0138a11069220f453285fb105a1e2c0cb8e9b0b7216cc0b6827502a63e0a520c6ab140720f495b42318cfa08c435a49f98d56208a25cd54f09712696081838e8d57190431f8033004e002c4d28033004e002c355863b0c8218fc31487bb1bfe26c49b7801b260a007484884dd137224644a887d70cd6272c4e889c917a6385c91346ab8c8218fc019802700161aac4d2cefb0f771e3441e832f20b11aae31d86410c7e18a4019883d08963eec41489b126de4c143b495348be30ccc14d82ef0f81173e5ac8b3b163a54ac57042e395ea101c5ae403380661e1441e82e282ef2d5457d8dcd15c904360bb8b9c8067173c3dd810d0be2173c019810d1ffe319c3c7867f170a290427986ab0dc11eee2e780330f763ffc63394b51ffe29042f8c78f1ffe19fc8f386a30be2265622788468f77173c3c7867f091e0ca22e7c5cf1dcd1aae35580748be311347f645cf8b9e0436376810c8b9f190431f87850b9e123c8fb45cf94ca009c31f86410b9e17c4301848f1f3e37fc3dd45f18dea299431f86410b9e00cc013848f1f3e37fc00d8e370be2284476545f180ea4ecc953817c891f20f4960410d8c7e19042e7867718021314674403380660432194c63f0c82211a086c10d0652112c50144518d022df400f4329821a1bb4013863f0c82173c247860323ce185c2f8832908a23e7c3ddc01b03b638dc4dc8dc51ef9114622887bb01350ca63c28681252237fc65d82ad06521eb419080750dae1292247c6410c7e173c08686f50dda1e14013929f091e13cc4ca8f9f00360ddc42381db290238dc4dc94a313f21cd46e68a111349265641e8fba891f4a4495944538cee13149f28ed30fa5043673d81b70f0a20c422991f7021a26542fc8bc3091d26568fb91e7281a26522bfcb6116a62d9c5718ea30cca3df42bf89e0932b02740bd86010ad6) (q (ReplayFast.packedGroup 6 0x469c28d900915492dce4d8866304a2007c00e801b09ba347c4cb894712aa00d486e92ff18d61f3442e498586ee007c00e801b008a1a240c58c2d22411a2637f8c8e83174dec4c2818b00923eba31dc25107560cec08b868916e6264a0c5d305108a437497f801b003a007c8d3936f2902012c1bb862d031626c431d86f30dd23d944ba876909c6087465e8e3720ae39424c2c35913093d2e0038fae9e93210c82847ff8b261ffa7a1c7d7139632bc6388cf70036007400f89c32aa612dc3fd8d610b52100406c8c17041e0d9c9dd91209e7344b47bc9117239247144b24f358036007400f8951123200ec4e195531aee206c7f984410fae272c4e98cf1195e25f47bc8e430ff6364c9e444d18af213426e1c5b70a9e3e9a641cc8316a9324e649829a9b432ccc3038b6a808f048c090880d008d29d6370939914e924de6d089370f12370a2e9c5d303a6275a3d2c8410f493cae33b92e321fd0596214875902c93c7626285b900321ae25eec7dd17ba2e224adc8450bca0f4486792250fe236345a08b2316be1be457384dd12b62d5a788ca9b000e2aca3d2c5e502c21e949cd934b0a9e1892782d28525353c0674e8ef5800e3a6a778c0770c493bbe15183da978b2f144b34ee58d0212649724ee389a64432769cfcd000e3452765c85d15853abe13186e89d3b42045b54e9b96862d2c39a8b469d03414c59a4e7b964212dc5aa4d159a2a2c9a73cc6f31859368649b8da08c770b8c3c3863a9a7f36b469f80a12289399e69491449cb353e403e4dad8bbe49846054d298142074c69f927a819716dc9c680cb004631fe60595570bb52f5e2f28dac802f2f5c2878b3316ae257472c821d042e087c5738c7f16662acc53d8a3b1f9a45445a680170bc62b3c0748f510c1234a272cc95d16ae2ccc2878e59130e304263fc5a70b4603a43038acf18fe2daa72cc7c90cca168c5b286030c0e48bc5b54e17806a2d326ffc247132537565af82511325374e26b84db179d04ce19d8983131a2e3c43388f3132609ec099836e9b1719cc48d487d96222c0c574887d157506ce54881b29abf2ccc7e685a69ab31f442524d53906e113c23e464f8fae317468f46498c92001c3274d318aa6188a68ac58d1669341612f8dd298d31f5c5b34c67907a325a62bcc2116953006993939d00f92e760e88454972f083c70e86610d3102fe05f8191172d058608283cb0bca475c0b04b85885221044044ab582424da49be86ea802f0f3c00b8034950b13345a644df84b2230c463884b0122164c31584df0b8929f610487d11a0a1cac2a3873094cb00d458249b9800e2c12069cb0d01a62be24cac6770fa5252e12386e890633f3431f8b408fff19c448d4799a486319a287cb330a1e2d5a3cacc01165d1d5e3a68a7d0f7d15ee37892868a4b1cec39e887289c7007c00d801d13710ca648d8d5f073d05f633b93a8804f078c77a4007804e0ca400380351e96001c6ac817c874f091c1d34431a8aa34c21eec49f09e505f61ee8007004e133401a8b850652345400f801d02f90f7641d800682fb006c5ce8eaf003605f429241b1928e1722003c329000e06c46ff857b1ed10b8e33b86ed0dc106c600381b106522e1427180e083630ca40038b8501c24bbc0e881cd0da2315a070c01b1569001e194802701c20b8c0d880070f1e209c15780e105c60ca401381b1000e19fc5c28430855f147c33f8bf90d46419454886e2836306c407083290f2a3da20d8c0e1170a0ca40d884e326dd06c601380e105c60f740d882af06522e143ab8679086237e43cc42af86520abc0cb4757a5f6138e227819688633ffc3c789948363009c1718b8509c606c422784310ead138e0708b8506523ffc3c7867f1329080e101826287bb2a1407042e3889606c619480e1032f1dfc41840e187ba354c0138d99170a0ca46ff8df901c22c9459f8b3b16722c0c1a1917d107a2bbc0cb8c6915b20ecc6cb87db086a27444168bd30ed2399a0cbcb3714ca1f5a070cd53065237fc6fc8d99004e2e140cb858d01c2362c0d88b0b068645f457b8c6915c20ecc3ed8e711396198441a41b18fae16344e589c913a631c4657899d1a9625f46658a1d0c0e035450c8e790fee1fec39d873d03222e94034894b128a0b8c335923109c606c419d924316f248cc151876f0e2d0b8e303858d16120b8c6ea8c690ffd362e7cc87d71396246c6c583431615362e657891b229e406a0cbc3291bf22e140138b31165a2caca008b01032e2ca46c58c6915ae29849f04c69866e0f04634916504d1362e013883d15da14c420387db0b3e272c5308733195e339456b93450ff63064301820f0bf2538c35d4197804e2c0441e8b8506521cd43eb89cb14c232bc56b87f70ff2380c19b860308022bb42fc85fb192e362c0cb40e181c22d726ffc44b06524bba6eac3430fb639c44e589c90ce219cc6578b8f1a961fec3fb92230c7e102439d8d029af70ebc5774d0390e637cc4278d03023249aa6a9c3291dcd161e3418a42836327246a5862f0362560c2c34d298c0a37ca690c2e1058133a611c83c7070d138e2718ce894e3007c53841b193a625f44e48d4b0c5e459c0d8865c9433010c01f8a1914bd340e4b28ba102323a72674c62b23b5319e1538714980f12dc6bf4c01963e12dc5a94b858652208a54cc6771a051ffe1d98ade8f33) (ReplayFast.packedGroup 6 0xfdc1608e271efa0b240ca8a5526010d5e00f801d0036255c21d818b1df61f5c4e48c5f1e9d0cc640c881b0ed218a4964862d26dd08461b7836b03220b7425441138ed2006c00f801d007626c40258377208901b619385a28077007400f801b007629c44e0406387660944049403b80c6007400f801b00da270c0c58efb008a52047a5937b0fae27245c78c5f13a22f4c4e58c71123200ec089881b076609446cb83a506561f2c703839b090e3a42089cf4b26f6062c77d804529021f5c4e48c5f0226205c3bb801d003e006c03689c312a224641d98211249e0e640ac421183163bec7a5937b008a52043eb89c918be044c69988170eee007c00e801b12a200ec2218b7904a20ecc0318c27112601b44e18b8f13a22f4c65f89cb12320d5c365840306621f348c3858f0746139408e804f26c209f41088b7a8663062c77d804529021f5c4e5801d003e006c4e1825113a22f4c36589190076246c1988e0686af270c48c803b0f921f2c337866d0746213c05d95531775044e031801d003e006c03689c303163bec02294811e964dec3eb89c9171e27445e989190076205490983b304a20cac71687cb0cda0e8c42780bb0c0e2eea031c18b1df61f5c4e48c5f13a22f4c0318f4b26f60114a40801f003a006c4a8803b04a21104221839d10fd018e7a5937b003e007400d89510076018c40d8ceb0eee18cc43f406d83163bec02294811e964dec3eb89c9171e317c4e88bd3003e007400d8951123200ec1d98251073a01b43e5833b06860d1c1a28e2d2242255c3bb946725fe0d5c427887f0886044c1d2435780da062c77d8045290209443eb89d117a61f2c365833189ae4c12036c18b1df60114a408f4b26f61f5c4e88bd31392317c128839d076601b45c789cb003e007400d8951123200ec48d8d9717b619bc3368441066221fc1ab884e873b34cc3ba85650d990d5e9b780452902062c77d87d7003e006c00e89c9171e09441d983a300963a140888d8725fd0cc65ed8b930c6a21fa195c7cd0f9238b440a8d9680db1f240c58efb008a52047a5937b0fae272462f89d117a6007c00e801b12a22464036936f0c6a16542c9832b0c6e16fc71c432b9e96062c00d801d003e01b49b785930b2a3bec9bd804529021f5c4e48c5f0c6a27445e987c912a2246440d930509ba3f2436581bd1bd901b60c58efb1e964dec02294810fae27445e989c918be0cac27189d312fa33e46b989cb19ee33c435e801d003e006c0258951123200ec7428d8712da4c1497f86290c9a013c1de8817103601b43b48777086a478c79c82c922e6076c47586790e8e01f439587d30d6a4a5c15f83e919c608f2195cf4b26f601147ba948085c327245c78251076627445e986c70f960e8c1cf81bd0cda1b349098d4b197e0e7408b81191bf62e8491b8a5885231bc433b86e6817b007c00e801b224240244de817f00ee107c8054063831635c477d40459e964dec148801f003a006c031804512ae3fa44ba83592012105405e818b1df63d2c9bd906b1c6e1f5c4e48c5f0782206c79a8435213e079c6a1404583163bec7a5937b0036007c00e80630fae272462f83c1008a0ddc5bf906f1aca1da4314936f12aa4b240368c72817b062c77d8f4b26f6006c00f801d0fae272462f80bd12ae10ec7a740bd80c64c1400d801f003a41ac71b818b1df63fa4a338f4312e9018e0c58efb22420ebc8908063017a3d2c9bd818b1df61f6c4e48c5f102e0a46314862d1ed102f67a5937b003a007c00d804b06ee1da405e84e30ed626c40a9c6f50dd102f60c58efb1e964dec3ed89c9171e0cec823801f003600744e58955140a3394678804b12a2011448c803b06ee02f440a8337154a36644d8806d1c6e1dd414a8965041e0dac2069117260902f60c58efb0fb627245c78bbf26de317c40d862901c1018e890818b1df61f6c19d801b003a007c4e58ce5008a3a141bb92ff00c60f34200836b06da083c06c829108de055a031c01d003e006c03189c122424bfc1e6830303163bec7a5937b0fb6272462f8ff31e9610d49bd833b03163bec3ed89c9171e0e7c1d08c5f1396007c00e801b12a200ec40c8d1b103633ac3b4936f0c52432c96480c513621b0448d4063a5fe062c77d8f4b26f61f6c4e48b8f18be272c890801d003e006c025895100763a1403184351032346c40d8ceb0ed24dbc31486330bae4b2419d839f219617844d886c10806270a031cf4b26f6062c77d87db13922e3c62f89cb120e3394890801f003a006c4a8803b06762f6c0a9895718ca0d5c5bf843b1aca0db405e806282a7054c97f83cd003e007400d804506ee0fdc19582c106620b841484357803e007400d895718ca3f4a195c703003a007c00d815325fe0f344aa8f4b031601141fb82b50fa619e44e3806d0655054e00d801d003e44844aa818b1df63d2c9bd87db13922e3c62f89cb195e254448c803b0fa20ce41ab931f20963d3c5ed8441191e03849b7862d1ca215643b488711386054c2714f6981c24dba7a7c01f003a006c68d881b26de18a44b64c8fa5fe274c4be89c918be007400f801b009600ec74286290c92205c40d8d870612554c5bbcd9316e734d432d4aa58dea3e224c2cb770d99146e7a5937a83173d2c1bb801f003a006c0228689290221140c59121078a39e44c286f9260a25d45b9936f19a6))))) (q (q (q (ReplayFast.packedGroup 6 0x116c56d492195e224845708ab70cca1fb2490c21d18f62b0a276ce2916650d563f487eb0bc6053468a8e150fa20ce4490940d06aa4b9404c84d309da41643b4878511ea42b432381d7086a27ac77e8c3522e9385670a87d30d063ad404c49218fa24b6c49091010dc20c741024d2d96ae2ccc5af86631a590d261a485e89db720fc403880903523da476d807c9ed320fc3f584691f1d3d3e41f86f90eb23d3c3f5846910113d3e3ac86f9107e201c7c789dc9e9b0c7418787be9e9720ec70c4943854e23744a1852c9e87001c56d4f3f82ca454c69344718f8211c43de4f3595c21cd456e4f17898a1ae26f3c34f1bcd3c361e391ce9a63202c69888089df72d5c0038b429d672bbc578862d000e2bf2748c11707623c5c7414e85804a19f48434e7d88761a7a72cc6fd1cf9067e2148d270ec21ebc0cf905a9ca7201c88288089c7319dc7864e37869e0d4404c40f981f20262703c2470dc937b62be86489bcf0d341a890b3093602626c3c6790e8e442a68bc35501312486279935d1a2d06c60d889209b030094341910099b7114c89340bb827e050405d80f08dcb4be4373910127f61b92668c7810f06006a496c6ef1e9a24b2651cb5716be2b9c293c3ab0a4d12be42584af1749149e19d88490a4e2ef264cc34d07f9324e1a18eb2991f1e4466d4c738e561cc42a3852289a315cc39844b1869a3fbc20a83c527620e241fb89c707fa111c00d80cd033204244f4817f0bbe176c25884d098cb04040d485b4988b17941e5810302b9307e2f292d297ab2f5457a4bfd8c8a006a5eacaeb2b062bba07dc0fb01312f0e95083f897370cec60f48f991f22a965e180988aa32ca46078b2a83cf19dc6cd86b50aa2497a059c0b303cd291615e8a4494e31ddc21e88188077113c226803a8ba7176c2e985d4949b1ad4359823b098e01f24ebcc4d13ad0276378809c947b4df4278801b082a11240ba8ce293f74c3c51349c788920fda3c9c79300350a1637082850dd5270e224801a92c3272462f8d4b103610eca37484183aa3e6a25ec4351af1027633b91b881370f0404e82970aa2151c2a99171013610a41c3822b01321a0425285b326fa12f45088841196512f61e0842925521bdc2f642f38dea0cdc149409b81361054200809d052e154c2a382f302060e1402a89610e6653a425e496187821bdc8c08cb2897b2d243eb89cb195e1fe45a5409b813a0f041c4838701fa08ac25e80998132026a25ec09d1c290a5e1e0909f264e396204ec3c10fa20d3c1a886f5188a0a5c65e809d098a15449538c0102060dfc4e1409d8dea0f0419b809d0aa616e4081837f0959027665e86f5052e31dc95383c1180201f408180550665026e04e809b00350a5e25e837f069e041408180fd0cfe0f0462289c3052e25824e1c55112c301f402a8d80852f19fc69c85472626129436f8055052d12f633f86f51a7247044b042f387820e24179801909792586179877d262512f62a885b8855f19fc5b4877d055e12f439987470e921d2c5f38b6b12c22c444e19427139632bc70187f90fee2d3457e84011b420cdc64b83c108f6379c0f0923d1479270e1da8c25159e07949938c9692c312f41578b690fae1bd43be83370f8a1d245f38733139632bc5a681731e622d342df86030bfd16fe3fb8b6a897b0abc37a877d26890abe4218b6b13621d1c3a68be70e661bd43be867f16d22ab43b286e104ba2d344b085bf097a0aba4b0c7d7139632bc5a68c710036270c9be89612655270e279849f12da479c4e0c50f27c526c619b877d0dea1f0433f8f310e5125d63be867f0e961f042a0872892db05b42ff4957a542112423f495587a2178c3f849518dfe179402a8c9305312466379914a91eb1e243c3801a91d72b4485782511f8112c664c851f0c7217e40ce867f0961211e33f8787107a3d5c71e857528ea4bcc5fc47658cfe498a360cac115b22c545928a4d166d16fe0519475262231322b2c0071691146e62f8b8f20de170488444e399464422254cf7517aa018a218c217001a36f41b5819121b5107e322864300750fa601f80411325076e40b8309103504de1e68cd0822715442d940bd869a10841fe8f3f00ee01ec17286231a75012e2d985b50aa2382200fc841003d012633d87d2803f1084405801f0096001c30b8048803f1084404880b0aa6007c1a68021017a2e6c03e88f5019a470a05ec077034e4012025c4211012202c2a9801f069a43641728fc300fa10c40d381fd2009007e1a684211012202c61c81370eca0674a2a82331e7d007641d8e531cb64c747a5401b8a36062c77d8a711c6e1f5c4e58cf7008a520405e811309c648640ed803b136219dc00e801f0036012c37689fa86af183c198c73b0fed044e0c58efb0fae272462f8113102e18a47b4818b1df61f5c0898bfc817b062c77d87d71392317c01d89b1066229c471b818b1df61f5c1f48769007626c41ab84351392317c40b86290efa1da400d801d003e0f5c0c58efb0fae272c6578cf7007626c402294810096254448c84e3017a4b943768975260a389c7be8b890cca39140ca821b260102f6271818b1df61f5c4e5803b1362007c00e801b0cee02f42fb897487d3006c890801d003e10d41ab841520120f5c0c58efb14e238dc3eb89cb195e33dc01d89b10096254448c8847274a19844e3867f12ea) (ReplayFast.packedGroup 6 0x335a492c3531a2d15663e487f70b361a521e5c9c90ab2317c0ed4351876627444e482e117a62e3c6a591a91c8e046c3e487cb17263a54823887e82c3026c2bd412d820218642da408582060f2c2f2805702c23ba462281c5124a1e94096808506a2131c954907707151e963d28cd2924b31141e585e51dd207145eb939b0259248619d86630756447a46fc08b011a1de2458c62d12b231c44ae8c5f19ae25e47bc8fc703b62dca429c33b043a302241fc44b08f904860909368903b13bc2e94805804a13bc79547f1884e11e23f7c1d508d51fb637c87ee8f6b1bfc1e78d8d108a0cdc4a880a320b11b063e88f210d811ebe34085f911b649643d4c8f50dd11e8e5b28b8916ad0436086860128c64e32086c023014204323cfc0a31d5d1e763e88433869e10ca22bc02508ad1b0634086830131188e277905e8b8b0ff425182c08aa30c6c13345298c863d4a293cac3168a2c9c58b8af11c4a2b6a246c33b123626447168ada83e707cc70644578cfa4e82219c35126fa4b921a4c4dd1e7a375a00ac0150692067e65e8b26824b31ac577401f9e6e49ba00ac19f08ae0494379801f069220fc219852728520f44856848d2026201c7758603002a2bd47308aea8a4f3d3c09286ff033e16641a489ea833f049437f8f4f107e0f14214819f101112363af87af18ea017c2414457824a1bfc7a7883f08ae0f44246819f17091236092906d261a149c00d859917be12344c486290de6007c775891b12ce00545ea4457824a1bfc8368349107e4c34293801b0f1620a42cc846f17be15d4360848d0ade262400f85e9190237041d4845728163bac2198c6f0e66180c4904527824a1bfc2cc83491e9e20fc99d844f0f3e1ea47b18b85039212041e889ea891b0d2409286f31e9e20fc3308f99238e1d243bf91190e51007e1a48cbd1a2a50a40928349197a34544c486f30dfe3d3c41f89eb003e0ca2237c07b00ee188c458442b96724b7459d44058f9a1f2458b8adb158631ac5a24015997a0cec21581250de614a4246843306921bfc7a7883f080a005430191c7232a259c2379528802b20fc7a781250de60d24219833b085614a4202848d0dfe149c00a8ca3238e1e72202c55116462d042028b5e8aa310ec58245278676149c56b91071655149e19d92b108df0cec49989671f6e154450c83ab177a4b841cf83a114562c6c5af863f0052171412682490232214a00acf4f024a1bfc379834908660cec21585290c061ed4246883f18f61e8c729854b1a5a149c21d801507562b5456c8eed15bd00567a484010676049437f80570de64b841d080151cc6043c06c914d07a2055c23781e319a2395a3dac7330e9231ec3d1d47708761e7671485268a530d2409286f30dfe3d3c5f190130c061ccc3a487af139a0ea41e88d9e891b10cc09286f30dfe23dc47e8cf718e2251c2468be3202654a430187330aa2168c42484b716351236219812511ee33dc68788fd128e23ec6b98ce518e21bcc19d86ff1e9e20fc8ca91c71e9254a430184011f6e3d1c2a891af14324bac85e85a321a20eac24691ba88570cec1a481250de63d3c41f8989197a41b468a852911ee46543a4877f1aae3d24414933b0c9215d4215907a8aa32b5456c8dd715bd14a64c48349197a049437986ff20da4c3419d84331e9e1f542948435089e006c2ab878b17be15bc2ba92930d8215441d58ada8aa3345419d83e925c20e7c1d08cf5023615447098b2a8d831d2483d455186763e6448d87cf123a3ab458288cb132223cc5e089591482173c6d990bd1cbe1d4c62d824d15bd14a64c48349197a345409286f30dfe3d3c41f8f63105215f4324879f0f521dfc0e48c431f3212043018ead07520f444ac86c118da237c74744339e9e0d245a143559c8e2b6a1a4c1250de620fc4a7803486532d345a18b1715b62b0c5828b27103a2d12103c0a1013e1e720a5c68117e5049676d8d27107e04946ca40d781ae0262092cedb107e0d543d181251052117c3f5412586aa0cdc7a78edb0e921d845d781251f860d5469381a70346067400c8733107e081c6168603065242b45a68f991a2a246c4c8814b1236259c7c5891d17820d247c98550869324745e08d4f096e2b544248b1a86530ce477584a307f20ff422f844905821fc4010812d0691081e7a78edb0e921d845d781251f860d543d18603107e438473c83a9215a345422f83d1100a3bac103832916ae30d459943299dd610cc741896712de31c448d88ff0a52379482483288a534664579443395762b14564843b0cca10cc64984ed89a6252a103caef164a2b048ba87ec824b3b6c1aa87b50f46349c0d1819d0ec23f0c5d78f4f0e921d7c399883f0fd61fa461685e319560cbc22f88051dd613b429489cf024a496437486e1040e098a294c5290a4f2bb482485268a532bc45a38b43168a26fc56d4125939e14a4492801b03ae174409293690dc10d5665583548f1b006c324878d17e1149e5958b290a4e2b5a70ac19d255e0fe410482c086ab3b6c7a78355185a20fc3b08d2703462ebc00c87331c2938a67cc8efd2822353c25b89a89c2b11fc21a8b4315e22d142938ada9b3f3e645a18921923a2f0434b89211f2531ee5848aff1b3e2c0261ace3315f90d56616883f1db6349c0d1819d0ec23f0c5d78f4f0e92180c1aa89eb964e2bc45a18ac3162e)) (q (ReplayFast.packedGroup 6 0x3a72772c7f3035a3bd422a4edb8fe63ae47578f01068610d440987d908aa272467881ad18be2e3c9268ceb0b42102c13942b78fe61bd401986bd1d5e0bd415b8435088e113474e87d9139233c462f8b8f19d63ae41a18bdb1a8a0164205924d18353ad6675881b1d5e18cc6a2805924463ad460d42b78fe6394c74e87f30dea00cc3ec89c918be3fcc3f986f500661f644e58ce5195e0bd41368f351d5e02246a28c2b0c1a488c68b8deb1d36100415b8eb996163ad639a8b06856f0d3467183f70fa60adc340810a983729bc93840898fb2274c4be89c918be27446b98cf1010602243188c1b183a3ce43b8874116a13abe39f873b16a13aae2bc85730bf13a5e0ed8d449d2b23d42f586e89cdf1cd439f8a6f154e28bc15c8b0a9cc718f431c801a9cbf1fcc74d8cab06b2001c16b4e57969e1cd45ac4e538fe63bd2709d5671b033ae46b24c33908a1bcc3998c3311ea384c3de87bf014615b422f84691c9e1ba2619c7f319523a74629811700661bcc6168d170142112461980251b021a0c27982470dc2264c3b48eb713de3942619c09f0de6098c106868125ca1b8c2698769213a30cc7284e339c523a6a656c7d50fe63a8c1e887f31d4634b44228cac9c53001c712c0351cf213346558e1985ae02da709c8f500360cbc3df4db38fe63a6a6c5c3451b15367e11582f28243176c2ea81230242275a023c4ef09e2011a6bac2a11c1935b66bb862d1036076c6b68ec1225a4c246a28d751ef1367619b87c09adb3b046c94d4584e62d443a084a084e71cf439a820a806700cc79a827307663a8a687c7350e822a9c5f88b589a0318dc7c24c5396761cd459b427384e6343c73c80851a5909ce0198f350756345a138cb2d0e6a2ca2136cb1d0e6a2c62019cae500660eac57d403395ca343c1d98ea3010a211473c8b3119a62d745908b3f09ba2d5473d8273006609b41388d011d5509ce4c8899719ee24e462982730a0534ce6638b369a5b00d474d4d179d2e2bca687cd0f15ca0ec45664d0f9e6a0ec467acac90e6a2b1265cc343076639ba654c83d0f0a3862651c7850dda444441e8a991e9a20ca643cc8703960082643c0d1039605fa01ccd330eea00e2640c4b70f9221946f0821d043e085c8a8886b1be614f429b85a90a0e03a40284bed881a2fb43fc4c7b8de2002a637c7d719723e02636c2170d3131161d7833b17b5310e3ba8c5498570cec1d7840f207e37aa3abc7650eae2a424fec6f5066e257e79887c089ab0aac0fc40b7816e1352429c845125902de05b871d8de60f4461544d595762bfc4fe89e109aa2c0405b86f3185a2ba40748845002a2c3c794873310a6257c4b18bc111e61c74583914f16161df49a28ad3076e28d238ec0b70de630b457484d5160219dc38e86b490a713545808853016e16a47a884a721da2c1a4fec4d5160202dc3798c2d15d203a4429895d11da16a47a884a7160e1c746cd44d5802a02dc62186770dde2c3c5328abb13fa2ba44228cab00c243848a48eeb15fe1b9456983a91606526402782470616264c07288fd12fa2c140038b1109aa18b48964c4393fa2ba45878a651576214c05b8b070de6211465587eb22922bfc569945f07523bac0279499193a091c3b28b0b0e6a372490c4a65908a43724fece79016d21f6834809890a727f458080b7002a39e4587860d0c162c140038c4310a6177c26a48539ec202da26ac015161e02dc37985e5195613545858f6514ca1d9226acabb15fe2b4c0278ae9075a52645888b030c5a3bac05b8a131516294c42986e5048e21f46b6830b09a613547b380db1b3a4b92429cad315d2284c5458a53160e517c39a866510a5310e7758ae9002a2c3c05b86f314262a2c52986610cee19fc5838cab28be2c2c39a8ad3108a0eac03091490bca2bfc58194991576013c429c3df10a632746f9824912e530d62f28f1494cb134c123887c93fb166400a942e937338dc3e940b7816e299238ec20f173502de38e8ae90db202da38ec0b70df22c2438e8ad3108a45245818c1f157618ec57f471d879e21147f180b6822b19ec04c40b793722bfc08a8b03162218b45848b070cc6284c54584dd23fa02dc5888b09002a2c3c58381151606198c66387770ed218b48fe84dd14ca284c5458a5312f627bc7bc912d1fe61ed45bc8ad3174a391c6a29172822b2c1453285df002a2c445848cab15a6094461a81150c5218e431e909125ba2c2c4fe956f0e3a479a61ac5df17591a8610b86a124f9302660284271e192fce3ed89cb195e183c9f78c8697e32854ab84be39412077a5ebc6331412196a54ec633153921561a080e306dd1a863e487cd0d4112be42a86970d2a085c2574bd59c06242e4859196972713dc2d143498cc60d22099c3b102652e163e58b92817f00b405f48018c5a2002186c783061921860128ee4841b05d4654417b869e083207ec8611249026607e809882df05bc04c416982d202620bac175013103ce079809881ef03dc04c40f581ea0262085c17b0131033e0678098819b033404c40b981720262011c023021505fe011817e8253008c0944021804205fa3f8c3c10fe12dce85285d494831f24716432185760c82106c233041926fe78f9063013126263eb94ff13912546a7f8aee89cf40bc7d684e71bb105c60b8809881f3459407c8388929f2494650494b8b1a) (q (ReplayFast.packedGroup 6 0x1a22321c6350fe600cc75184db108a0224399864318a6452486780cb00ea3a6a321c7f300663a8c6c68f3504da18d468b82b7011218ec6568cf48c6b09b415b87f300663a8c26d856b18a60f141388eaf0c8625ac4b48bd313de26245108e9d1f8e18d40ed8f791a8926263f980331d46136c15b856b18a613740448f990dfe1b2c1288f348f5f307c37f80848c871fcc0198ea309b61ccc3218cf516de3a6a321c2b70fe600cc75184db0ad6314c26e8271213915ae2ef8dc089b71fcc0198ea3011234b2138c7f300663a8c0448d2d0fe600cc7518e531d3a211404487330c5a3a6c62990cf2292177c03a825b9b82032a019c7f31dea15ac12d8569006633d415b87f304da1f5c4e48c5f13a22f4c4e58caf18e202247578e9d1e6e40e43198d450c1a412c91187fb1a2e3ae40c894671ea209c212dc56b006633d40448f99056e1fcc13687d713a22f4c4e48c5f139632bc75786c70d8a136c7298e9d04b640e431988190e6a1d046a28e6f154e412c5548d17117a3d74a338e7504e115ae72982b70fe609b43eb89d117a602247cc8e9d18860adc3f9826d0fae33c47bc8e9d04b602247cc89d117a64fe44e48c5f1396358c68787d71392317c7f940338fe609b43eb89d117a6272462f8cf10ad61cd43218e531d3a00cc7bc8e9680670adc3f9826d0fae27445e989c918be15ac7298e9d13a625f439a864301123e649fc8cf9139632bc3ea8d630e6618cc74d8d0f001618340ee87fb0cbe06442c087af0ed21f0419b8f350066363a3d7c6c509f60ed40a04643856e02247cc87f318863a740038b468ad71fcc1368f0104b72d4439e8a9f0fae272462f89d117a6272c4ce8caf056e02247cc8d631d5e310ca01885915623fdc516830509ae49e4554922304b5157e3218bfc856f022472b42ada61a14a498e818a81131fcc0448ea3108a1fcc72980891d460ab405b82b71c66179403042b78fe63a7467a87f301123a8c65587f301123a8c3798e9b099a45248708c530c5a30ca156c7f301123a8c72f8e791a2d02263f980890f0a3a743b482ad0fae06b475787f3139627246578c5f1d362dfc40b88191d7218c421a84411dd235148258d1681131fcc78082ad0e661fcc4098e9b0112180c15b898913fa236a15bc09f089205e477485fb1a2e398c2af8c5281131fcc74d8813055a022415b87db139627246578c5f0ff615ac200844902f23ba41fc8d17124a157c3118c52856f0ab405080890fe61ccc01983370f823cc42c5854b11b50ab63f98e9b0fe61ccc04488f5000e3a741568eb9056e314c4c4833713fa1f046bb87f3000e3a744c48eb9087623d440d86290ad60ed467a8a7509e2011c00d858b0bb22ab412f854b0f5d15ae75c834308761af43ed89cb139232bc2b549898fe63ae41a1843b0d7a00cc3ec89cb139232bc62f856b971e168475a42b78fe6262474e42ad800e1ccc04482ad088e006c2ab856b056e314a2b5c8f50276398c2788d6f0c021ba4341856b1b3a098a156c0070e66022447a82ad1a2e157c6298623027624941fc92a108e23cc42a585fe8abf1fcc1d78e9d1d5e18b47ef89050fb6272c4e489d319e232bc62f8b8f1a960fb44be8f7903b60fa486a8d4510e2159c5a8909d0e824722156c0070e66022447a834d082a2e041fb81730276314c1568557056f09b43f98e9d0c5a35b46bb860d1d2d0ab600d8649065e0ab42af87c10a9601f209dc8f50c46042c3418d6f101902263f986bd1d5e1ccc37a8f3500660adc3ec89cb13a227246578ce5197e317c5c7813b1b66001c03a8e9d1db602247728aa716a239a400d84510aae3fcc6a28c1b0c5a30ac7378c531a2e13c46df4e699dca2a9c04487f30dea3cd401987d913a232fc4e48c5f171e36cc0038e9d1db604ec3ea86bd1d5e06b460d843b1d723ba468b8e69081e3c7a772c0890fe61bd479a80330fb2274465f89c918be2e3c6d980071d3a3b6c09d89cb19ca33c475787351dca06b477e8f1f8c62351277ec7f3000e3a746158d171dd23ae421d834308164932774c17917013b9604487f30dea3cd401982b70fb2274465f89c918be2e3c6d980071d3a3b6c39980750276272c6728caf1d5e006c22885571fe635149f58c2b244613c468b8eb91b7f10541a683f91c9e4e1c08540898fe61bd479a80330fb2274465f89c918be2e3c6d980071d3a3b6c6788eaf183a206c22180890e7a1cd43b88f79041502263f98db3000e3a7437a8f3500660adc3ec89c918be206c2218c1d13a232fc5c78edb0d7a29bc55380890036155c6df40899b661fcc0038e9d0dea3cd4019826d0fb2272462f906f1d72206c22189d1197e2e3c76d813b0faa3abc0bc8b811a2e39a420780891a893b6e2d084410686206475c87731dc93a5e7578ff31d2d04ee37a87f300660adc3ec89cb19ca3b6c6548e9d0892006c2ab8ee91392317c21a881b1fe63abc40c877304e630ac68b87350c52274c67c8b8f18e24fac30684f11bd617740c68191021e04ec1d08cf51a82519c1384ee98dea3cd43f980330fb2272462f8edb19523a7421a8ff310322e3c4e88cbf0d7a2a9c60d8ee596a209b42d0824d233a0bf43e6833b04fa083c3498d17009e105467a83c328ce0e3ca1c82709db710d437a8f350fe600cc15b87d913922e3c62f86bd1d723b6c5378aa71dca42a41268e5324e2) (ReplayFast.packedGroup 6 0x1d400b8caf1c0600cc48380a50e66101c3fd86030ead1e3616d93771a891a3e34788268eaf20e46ab877f105210d40ea9197053a1cb4544857526521e32347c829086a07548cb8649053a15d43964017802e001c03ac0751759179626389dc802f32bc3fe8a2314c6101c03a8017169a1bfc67287f3067a315c306860b0bbe179458b8b3515860eb4933883b19862b6c8dd863b0ffe2d145a386ef0cee35546ab84cb989a1fba00bcce5080e0cf403a830d002e3dec1d4836d01b2001c65787f30ff6180c2da8c56895b0f6c1f081b922ad0c361e7902880eb029403a820f095a09ba03ac075195e101c3fd86031c061ccc0528ce5067a0dc406c85b9098e1be442289dd066e09ba03accaf080e1fec701853d20961bfc483833d00661c0c03a8a2726160afe21d919a80eb32bc70180330e06101c3fd853d2096029437f927f00ea288c43b885b11ba223c15f820f043a12b456d42bf8b32241c6728407067a39dc3ab837080eb32bc7018033080e1fec3018733014a339419e83d70a861a3c1b880d90b723e9c03a84cb24220c34a5a807900f623f487a88db0afa3e5c15f8a888d1f32bc70184070ff6180c93f87030a7a412c37f8907067a00bc10b868f10ee216c46e88a92a72058c2fd8629087621a48cb80c71b1936761d6919320dd1d5e1d68c2a814b32bc0528d9d006a32bc20387f307ae380c3998e170d1638ac33f877d108a1bcc3ab872a9c2f32bc2038e030e6600d46728b290dde19dc35a820f1cee0ea44228ed89b930eb40774d9d995e1fcc62b87fc98a719fc6294d8da4a6254e04581668dff36745498953155602a40558ce5108a372460c820f095a2a0c10e8a9f0df2452460f8a9714fe3c4408b8e352acd12b66c686ff079e0cdc2f284ac9b933724559826f1b1a17941d68a7e9b930df46558a7f076e2a0a4a9cce5080e0cf46e480d912a5381e37a93449b9336745498caf080e1fec30185b9094e0ebc3ed8dbf93a236ce6b991be9b3b32bc0524d6d875e39da6a2c68f24a135060038a629a7f122c8c849e9a3ce2fbc94589e9181531ae71a89929867001c5d64be9a0c602625e5c10b07f92f1e253806e975b32ac00b4ba395fa2e8c6128cab16d12e8e00b8ae707722da25bec3b315cd2a16a43911b0bfd2806376800a92db0d746a0495b8dea002a48cccaf1f0121ee43d81d691fb236c32485f8904b1f4419c8bca8fd306a40d2896d0a42035a397c18d032205022d5c0f70b6d0b9e01286870a45021639f8dc92705005e5738b23002e021456782e715fa39e441242e7810a005c1ac82e71402214c70b42e795ce021456783b71646013c00b8b4112322d9400a8b6b05ce2d5c10e92191306262c4c68b8f19f2219c479827f0646211408b833b177e04fc1b5843516f90b9e5738085159e0edc1ac8b23009e005c5a086f905ce34dc42287e912b618ec08b88fd16be33e433b86e5027e04f489281d901b22d342d5933128d50b9e37c8ae7010a2b3c1ac8b23002e1cbc5af867718461b9488881fb047a0b9c42289dc92b72b9c0428acf076e0d6400b8b41164618ec08b833b16be0e8c33b8e069233246433c8ae7010a2b3c1ac801716461d1c6c389d90e561df441249218de61d9217cc2f90e7e1d045d1491996462b9c0428acf002e2d5c4128ae7043a021456783b71646013c00b867f0de61f4c3b28339048e09ec4648b8f1a8920963978b5e810b2b9c412808515fa0eac4ad4825908a246470b47a5820630ca00bc057104a005c59987a515ce2bf41d5895b1665005e41280170b32178c1e88cb71c2d005e2cc8e170b3200546d0850f288e2dac5918b4d099a2fa405b8afd0ffa005c4f04825802a2094490833b16662b3c0748ae7076236845b58a85175a02da542c82515092eb62038a1692432bf44128b4d1cf200d2412c5df12422eb441285b71b4a032c08a86f9178d2eb62ef8f60904b248426384c50bbe20945d649218bbe2484635927b0bb6074c8a28dc298d7248463593290c2a2d3212dc5df1ec2096a635c5df0a9e3e9c7b08d3e924324845fec5df24f6176c0e98bfc9243134c5738b570bbe15ac57e8f6116be3be449089908e5f2d0439787c912471f34635472f9682045c26e825110ba4a944b787cb11fe35122bbc9231321148e395872f0aee148a0dbc0a3013e19240db4bc5978a476a6b1c099071135667a18ae69a8b382c5a04d33924a1f4a696c3c51441345e4f0834308763d12687c6810d06026267ad3190abd20163778804999b12dc8394cad8bbe32ac61084cd016e00d473c82d697d319fc3e98e37086614842778be91ab1314e3be872a9887103490f92829867306c11d8ccd0b6e0e242628e3698370e2c60d838e985703bc00691ac94db509453685190e9618542ff85430215306e3e88f1d1c6d045633e81148ebb265437689cf1249171635b86bb0cfa19ec69b875d083205bc2e240cf819e1f4a369c6d309de26e25fed145209a132c2db4b6f8cfe52fa554c2e507f52a9e26e885d22a904965758ab9024a2b424c4c499224d242e56180e9164d1a2648587fc8c8727844f78ff310e118d67cc8b4f1e6e2c646998b5689b733dc90c43078ed6331a15bd2fd19e509c63068dea84db1b2c18386c480670adc13687f300663a8c26d86430bbe314c26e85e500aa33d431a8d1704e218ec8188f35048e)))) (q (q (ReplayFast.packedGroup 6 0x79e1d58a870766254a0a0c141155e366454d414180b6017403f8081010601644ca820b03ce2aac0a0820f0a8239cc25041e78a82016c02e807f0102020c02c899504160504107827900b6020c02e808100b201fc25081e7231909e6379805b00ba01fc040808300b226541058141041e1504250827903cf079c4654279875226540a0820f04d602b40548279048e227434186810482290c07a8954913b016c02e807f0102020c02c8995041605041078541094202a405786e709a624cc44e4955876229fa499c93303cf33dc5c489548283016c041805d0102016403f85410942079c54381411556279c5578a2514062a7a512c3b9043a486468c918c94071bb46cd81411556079c54383b91876129c6d949e783ce2a1c0a08aab13130ee402d808300ba020402c807f23e6082c10e8708828305044aac015155d05062a081e7150e016c041805d0102016403f84a1015202ac4c483ab11321bcc4228955229229fc54980e90c0e05044f387f691331bcc2a08a8700b6020c02e808100b201fc2508989152e280c54983ab183e29fc51284db80b6017403f80810106016410584a1015202ac08b813f09b62262512ca97150e150402d808300ba020402c807f094226245018a93183e29fc1d5826b015202ac33b86e5048e045c6354a038c0e3b5406a49898106020403f805d00b21ccc1398677242d079e0f389539cf22aaa47ec3bd1a2602a405583bd0281079e02d805d00fe0204041805903ce082c2a08953155e23f425088a708020e1c06c898883cf23f406c80a9015619dc37681e707521f6c4e98cf9180a050407f8a7e931302a405583a907861f6c67e8a7e92a7254c47e80d9015202ac3eb89d319f2050453f842907860e1a4a9c3a91a5523f647e8f6d155d23f647e8a7f077a15041c68401113e1ccc888803291fb0f0c1c548a7a1421f5a33ac0331db9150605680a90cea150473c8aab07661f644e88cbf1ae61df413e82470dd2134c05480af1139228e1d9827c905b2acc86a80d50c5a32b454b47ef822e04fa3c6d111041e1c2237fc8131e2115062a086750cfe09ac3b28319040515063be8a870a822abc33a867f0106020403f805d00b2016c3ab820b105a1e3437f87ef048e1d9237fc8cb0dfe2a2c20c8baa905b016c02e807f0102020c02c86750eae082c2a08aaf1eca1d945fc849f048e24943f78a8b0116232a3c6c05b00ba01fc040808300b21d5c105877d150e1504557867f0f1a091c3f788cb0dfe2a2c1fe872b17ce05cc54d47ef843a02b405482788f1b19d43b247578e8e314a384c7d918a246322a0c675108619fc3be87490e521ef42a08c751e9119d633a83b30e1119d633a87098de62aaa33ac7d913a232fc05680a904fa091c3ee89d11ae619fc05480af0efa2944375459d82062a4a2aec9892271133e5b5945d140512b62dc84a7172d10fe045922c85ff38dc14b42d185fe196a147c51f05a20a3c00d43e18782351a168c6850d0e042c3e887270a324a841fe41b989ba045c1d68b8f1a96264c42e9269051a3924267408b86b2029416b82d104d6064c01786ff120e32bc203833d1c061fec16d853d10b61e34454891b0372022c00681ed0ab90b460528167002e2da46728caf080e0d643fd8c250ce906e60c98907232e07b404541678326241c65784070ff6183421d919703da059c13580a51be9059e6578e03080e1fec29e8193005e1bfc19e878d1236022e0c98caf1c060b6c20387fb0a7a1bfc017887711ba21cc45f885b1152241c19e82231c4e54e40638167011606e43ab41f781a217720c9cce5067a101c1b8802d0dfe241c6578e030ff614f40c981f70d160b441f0885b261622a448d870909590f8619e8caf014a005c483919b07c233942038d6c87c310ec5b442d199ca0cf42038371195e1fec0c98e031cee1bfc483859d018210fc168919b07c206e40b388a7111a372221fc0c10b3a064c29e802d10b6223c6e441f799ca0cf42038371195e1fec0c9802d1cee07dc2ce80c11b9232bc20387fb1c0614f405286ff120e0cf4444888f1146216c93f82d123362d5c1f0843f02cd07de672833d080e0dc465787fb0326380c29e802d1cee005c37f891b03ee0eec06d8a7316a64b5c93641f7867a32bc70180330e06339420383711cee005c1ac81f729922d4a0fbccaf080e1fec0c98e030a7a00b437f8907067a49fc93e885b10ee22a444788dd185654e46578f81080e1fec7018907067a1674071891b02ce06e48cb941b12a607da3abd253232d1a3e3318b368b6329cc5198bce814b029400380170dfe339465784070fe60cf470187fb0e6614f43018c5716862d24511904b0b62149439e888d117e37cc1d78c1906da083c8888b45246203642cc925b0182129c2da80ef162e04bc6ef85ed13a216f46b988b90022289411145b1995e001c8258017080e1fec5a480a516861fcc62b8b470d1e0ebc33c8a23195e101c3fd8e030a7a1ccc37f890719ca0cf460c836d17920b6c06084c7098a37cc29188a30b611a3e0528007195e101c3fd904b1446005c5a48e030a7a1bfc672833d12360ebc621930a814b20f4003868b195e005c5a48e0300661dfc20387fb1842180c3998907067a01d40528435232e0a74395867f0d1e2d1472d803a814b001c4168575236e0ebc92d40758e5a0a7476683da802f) (ReplayFast.packedGroup 6 0x10c31680af12d625bc4b48bd311fe27bc6798a6f183e291c68d8435000e29ec020803f008640c478d8a4f14da02da057c00714f618b401f80430b9502a6020803f008602a45338d1f132e251c056ca63000e29ec31685ca815302a437c8a72815716f450c40a98d7a1f540058a62810701146a591670232317c4a5881b03b60e649224081857a0ad40ba816b0a2e01f203fcd9900c300545a4405da0b215b43e2405b8d6e126460140598c1e42ea015c045005600f45d3404580c22a0c0228cab1555011605480611506091c022805b00ba01fc040808300b21f644e88bd3015a128478888591546097412f89c9171e02bc62f80ab086a0e7c1d2881b0676043c3148a87060628f42ee40ab80c22a0c02287d9066e27245c780af01562abc421841b00be11fa055c0a900c22a0c123804500b6017403f808101060164055820b0fb227445e980ad09423c4442c8aa304ba097c4e589c9171e02bc62f899d195e04ec3b4878711ea205c5fb820d0c5214240838a9a8277016c02e807f0102020c02c80ab04163df4301806115061bd4054825d04be2a6c0b38a970c46398c55240af8152091c02280ae815b01143ec89c9171e02a412380ad015f2a2c0498f10815b016c02e807f0102020c02c80ab041601140548247015a316c9d587691b6a1f644e48b8f00c22a0c057843517320e7c847833b08322a1c64c819907c902be07880af155d03c620d8f48815f016c02e807f0102020c02c80ab041601140548247015a316c9d587691fb209a404f8db5015e4a843a5872d051e2a6a057c05b00ba01fc040808300b202ac10580450152091c0568c5b27561da43318db50fb2272c6578cf707f60fdc67787d106722494399874b17ce1d34398891b0936382495785590b722a4a056c0450fb227245c780a9048e01140568a8b012642a45598435256502b60308a830dea0cdc4ba8f650efa19fc054825d04be01ac950807d02ce2a5c3119371124a05bc22481e11e7621ea055c0ad107a2acc0b38a9700c22a0c37d80a9048e0114041808100fe01740558059015e016c3ed814113a227244e9862917a62e3c4be8a9b0cbe180c0498a8b1fd217ec29f8a8702f217e469b833b02760a3c1cf8c5b09422054a0c40ad80c22a0c19b86fb008a03c4557824105221ccc69b80ad15261f6c0a0889f139627242008caf18be1fdc54d8f110c060d2c31487c50ed2206421a951f0bf50d2e0308a83066e1bec2c58f311a1a15b454a82ff150e022c29f8a8a815b011430380ad0fb50a460308a83066e090437d89dc8483059c54b806115061bec0548247008a1d6c2a68f4d0f8e152435d822d04721f6c0a08269150e272431486df06762e3c81240f180c22a0c37d8759262a3e9463a880881a31a0c2d540a982ce2a3c02280a9015e1f6c4e88d732246050431480450fb627446b989d319f203c454f80af015625f432f8603152e1f540308a83052246fc25382411526181c54d8aaf001617ec2ee845701a21d646254241952e011405480ab0baa17842dc90c314fd03c654b8a8f008a02a405580af01e2141454984d30baa178412085dc8607059c54b427982de01f20b3c167028109060878a4883cf022c64241678c5a3c42022c045075e2a1a0a0c0ab015e0352022c6ff008a0ed453f404595660504545806115060ea421d81e7264e01140b38aae808b0cdc4218303090648f40f281e30b160114693938083cf2acc0a08a8b0876018454183370752059c557842910861d7c23d8483069648f40f1854b270201120b3c0ab015e1f5c4e889c913a635cc62f897d237e346c32f84a7152e181c9cd8a92828301845418a8f0106020403f805d00b2016c7f4946704162a4c078c7d7096e36fa06acec10cb901860308aab076601845558c3d01e102b64e9897d01a901864228061015a46fc7db84a7219e096c0a040ad82ce2a1c49d886700fe020402d808300b201740308c5b015a02a41d593fe82cf1b6403f808100b6020c02c805d00c2316c105866304a22a3c0b3856b0281059e54b849709ba35444984141806a2a6a078c07f0102016c041805900ba0184a038c5a80c303c4543814100b6020c02e808100b201fc2a084a104d60184555816704162894557898903fe09020b3c6ed01e22a1c0308aab03ce050413581670eb22abc21f87091516083c49288611b35059e0308aab03ce1e32030c71d14fe03c454381e70282150413586f3002a21145578061152e09e426d4061802a2abc379884500c2273c1568925156620b4545816712f109e600a8aaf01e205043e8826b0dca226489282050d623d32139c84521c103c64a980f1078609ac1398279155d09ce07885410282079c19c805b01060174040805900fe128438487d9041e272c67b8caf085e444410582730cea199434a8e27123610042cd859d071d10be3ec89cb195e33dc041808100fe017402c805b0e661fe4200838f020603fc5498d37041619942ac92cc84f310a44218f3f101103c613c80f110862aba078ce7901e229fa13cce7914fe03c4557842f11a62ebc54d40f19556050471b84850a820d640f3833900b6020c02e808100b201fc250826b147e02b405489ff0e121f644e589d113a633dc65f8cf904fa07ac13c86ed04162a3c33292cd11fa03041398de121c603c213cc7d1015202ac21987ef152d)) (q (ReplayFast.packedGroup 6 0x78c091815a815720f429480aa8187321c2ed40af808a0024483834316fe41bc21d91090b422f6c2b490cb0122031406188dd12363f4c1f182cf234502b610080f50cf608fa043c83d000e0f0c20a834d194e112c0438ce703c605fc01080a981ea0e22043c415107d010e3e6862d1a360e642e340418012076c7bc8b76807f43cc5824017808a332c00b403d87b60f8c0c38cde802f456491940098482005c53980a914d6010c05780ad149e026c52583b3008a27245c789d1197e272c6578cf714ae02a45358043015e02b4527809b14961ccc09d8a77010e010401e8009007e27dc13d827d05a60c9447288bd044a0e8c3e58e451c422e92056c01714e6059c00b83af14e5010e52b80f9008502ae411801a8087299c0a0801714e602bc09d8a770fae27246a580ab14be00f402189d11ae614142c08503094e317c65f89cb195e01040c98169015a292c0cc86030fee1a4c9b08107148e4e6c5274199815e005c539803f0b6616e42f080d926ca291a0c9c13b14ee02a453587690efa205c53786511ef905a600b8a73008200f43e08323066e228c52540f994ae02a4535803d008619dc37691110d66129c0b488f506a603e42c08daf0a0235bc4988a5f1a9602aa07cc0af015229ac33b86ed0d6613148888c2303261ef43e0828b066e11d403e823d1c6e03e20b4c30d015e02a453586770dda1acc2629111184602846d7819306a6066452781691499066610780af06a6041c525823700fa05a60f08168832702a453586ed015e44441078c23027629dc00b8a73264e4a842388a4f14a61e140c982d713961f6c6ef819886a7083c11682331496041c527416981f605a40d54107802e041c539430d815e02a453591110516479c53141998332291a145c01714e6083c0548a6b0dda19dc7438237149e292c083c3b9020d04ee05780a914d604ec145828f9086308c3768c7513ba204419a8fc285171d6409dc01714e604ec14583b314950a2e00b8a7305160ebc527428b815e02a4535842901360da4531413b8276293c14583e88277005c539803d007e04ec523828b051e036467d428f808200fc1d183a506720d0c21a8d891eda294c97683c127610a2e00b8c4714e504ee21480af002e29cc020803f28120ce49814107802e29cc020803d193d02be1208a5b13a235cc4e48a57020e299c5c780ae820f00f4021918e815f00fc6a08a7b00823c6c52980af149604ec7f481068483005c1204199815229ac33b86f5002e29cc1d78a4f0472302209dc0af1496350453d801714e6010401f8f1b075e294c7f48a4e815f005c53983b3002e29cc3ec803d0082274465f827b13a633e44e48b8f1a8229ec01f8f1b13260e8c5278339041e294c20a803d007e0e3493a828e815b02a437a8a6a802f005c52b40ab807e010c05640178282005c52f80ab015229ac3798041008618b460f8a471cf240c452740ab8156291c054871d14d502ae00b80a914d604bc05783a9033202ac53340af802e297c52d858d007a010c09d8a67096e140c0578930827704bc52d801714be02a4535813b149e0f140ccc5e9196d04ee2c6803d007e03a409e8897015f352c91c40ab802e297c52d803d008612dc28189311a9602aa00bc0a914d6211466280af148e02a45358a57002e299c525813b0bbe296c22d828a827721146838a4f002e02bc52383b70ec6066446440af815229ac422801714ce010401e803f0bc6334c527833b0276292c1d580ae82771bdc87e40af843a327200bca63015e02a453586ef0cee005c1e484330fa5005e0548a6b0dde19dc00a8a77015e0ea452783e911ee005c05b87d3099a24941a9813b0ab902be0548a6b015e0a2e73c8a4e815f02a453586ef196a298c2668a531a3a291c52d80e9067a010401e803f075a0c2a054c0a914be02bc1868041008610bc330866b0cc629bc5338747087e1b343b486f91b0e1efc3f5828b0db2452435986b528fe2764396442f88ae4fe421f8a67133223fc4cb8939085e295c0548a5f015e0c3401e8043092d115e9fc843f14ce265c49c80a914be02bc186803d0086293c22b83c914ae125e658918f14b5115e52793f91332292c18680a914be02bc6698a4711fe219c020803d007e0ec424b443f933223fc43380af061a010401e803f087e293c72c8a4b08ae125e13d820f07460d0c7f780b688af0c340548a5f015e334c5238e590762292a21fc99911fe02bc18683e907520eac7f18a4a885f0ea41f440af94e602bc0a0434b882a0d3495b8ef30abd02be35e804100860d2c1d783b3149e292c18180ae869710bc1a58a4a885f010c0208fc114ce1af401f8c4713260c0c527434b861a010401e80430fba274465f8d7317a609f46798d1f0d9a0c8c5378a670ed21d1c3e18a570b021412186c84514e6010402180af06960c3452b434b908a2804531430d908a29cc41e8a7b008200f402187d713a235cc5e9850319e6129c29a8a6e860708e41e083370df6459414d829305224ef45cc8055029e350a148c3c10df608e419b829b22ca109c602867b274e03d402a428f81b204f452342418fae29ca0cccb8f07d1059e62383e88283350453d413b8bbe0c32054c0a914c5041e1f48a4e815302a45398a57008200fc02187d713a227245e98d4b0d961f2478740af8c9e299a054c6bd006a001c53d80a90082) (q (ReplayFast.packedGroup 6 0x19dc0589149166a42b474086e5048e40c44c984d31d6e43fc4f78e8881632d2c66186ef19663b641d483d115e20cec561867714462c9c62b890b125a285c402840f081a253c2648c03168e07a410780b11d7e19d447683e913c20d5a102c9a704c608145f049a78cee1bbc37286e70abe36a24c7c34d237906060e1818093130ec45de495b98ea4f72147c759051d255e7338dac91b701a449448818a9e491c5fe47e98c1a196a3f3c93d07d11f96a908dad1a5236c2368c07b1de10f1e1e3939c8c2f02642da45af81461f4c10292f8882f131449243c982060f1c11c8c1a849f093c02a83c917650f4e33c8728879308e499983c918ee16bc60d42e58cf2387435c42df820206aa10cce371819081e5788ff11609074e33d867d01e9053610c840d204d043611583e0803f007c5a7400b83a600941e98179000e11247748989001617ec7f586d10c06185c30a841720c20b9416f814d03c6071408685dd040e11ec42285ec8aff2d841d78af6840f07641d48477040e1f9c4ee4207840e150c4f089e519e225f43ed85650cb5081e5b393ed1d4905362248ee907a605e400585fb0c2a41844e28feb05be262430b80a10c0236ec20b860303a6009404f89bd0672075c4ab8479021e0ea4029810d0fca01541ea895b052a091c0a6930316cd0536440854280a705340a385b6801726242248ee903a600940bc81c90016236c54285150b7216cc4c792a120c201dc16f92bd1e29002e003863d03a600944c481c90c5211240bc809f137a0ce43e88ee907a602841eb86030c2e479c30c8615082e418417282df12ae11e41d480530016081414483cf0b161f043b4920f0a8627844ed8cf118be1f6c84240538c061f941d485ed079a15fc3ed89cb195e33942a1885116c62bec1748b5502ee400439b82108017072423c83a9000e18a40058845040e014c4ad85b70afe03643ed89cb195e33942a18c8315f5081e1d486e70dc612643b485b71e2a0f342bf87db1396307467b87e8801702840038207108a002c76149898892074c0bc852111b643d48f382b520c1150e01987f688b32da45ab93ab16bd074e0bc81d3124a3fac224928a83a7116449281d503a62fbc2a188da8fd32d945ab8afd15ce48645b54459924a028422c81d502f20ffc74c820c8dfb2d9c7138b5287a711241e989a68a8705e41fc928b0a321b543f4807c87a70f4c3a38b9f0a860ad48f343d3898a19ec01286fd089205e404f89bd069a0f4c4c78fea87a70f4c63d8988931f009404f91e70582236c978851525411bf60bc809f27ca1bf48f38feb11b607544c785b9134e1454290807d0582069497849a7a7ca253c106498f898a253c9d946fd82f21bf42628925129e525494546fda7ca05e4224928b0fa20d341e986fd131315c435c82f1155125ce08585fe92e30f6c40d496f8e7a1cec1f445658aca4f7a4b5d0af1da22b8a4b2ce8d0bb1255611992748dff017c64b45c98f9627245c783b305c21bfc8238496873727246a589d117a60e6c2e442b3856601f2020c97b00811ed60ed849686ab2d143318b170f5e1374561909d198e25ac3b48bd30f6a0d524a9c501092d25365a28dd7162d251e8108b2a8d1f1a3c59c493b95de2bac42e8ab8926709ec13e893185a621a2495c4db07d123f623a83e8874b0e9457241b1880a13740d8863b1c7e19ac56441b189ba2adc57081170cd606c242ec4dd04a2045c1d8885d254a25bc3e592be874b2cfc5908acd0c762bea0dcc21d19ee32bc6728a3106de10cc06d85008107045c1d883a4801300240414045808a06e22d8c0450b61234e022930a9193011486248b18012011464042f9808a0be2321c009008a190a257c045001212ba451c04500122fc244ec00911610d46004804506a110c60228430913300240228dd285c3002402282e0817f002402280be912f002402292b889bf002402284de842301141084159808a0562442c0452a3121fe00480451a051496022852488c70114231487b808a3daa43bc04525a921d600489728573011400482b890e70114980484d808a2132438c0450012263a114c045001208a2434c00916f5216e004894c909f011400489a6909701140049270907f011400493be905b002496b4811801201144b847ef801201146d54793808a38423c6c04524651d8e02292088ebf0024965471d801201147004709801201145ca46ff80122e1237bc0451bf51a4e00491868ceb00248a8464f808a456a2f4c0450012434a2f1c009008a46122d5c009008a37ba2cec009008a47222cdc0091a691576004804512551566004913a8a83002402290ca8a7f002402291dc8027002400945298012212a280c009109d136e0048ba0894300240228b78892f0024022887e88eb0114004896488e30024022888488b70024022887481230024022809088af011442d443f808a21da034c04500d110ce0228872885f01145d243e9808a37ca1edc00921ad0da6022800910e10d4e0228bd8861b01145e842e79c363c62145cdd112d20a3478c8ac48113022476e424197122d5459882e91cf61a62100caa10a8a0b9a0f0c1cf1bd90666210928d1a61064e1a18b0c830f54145af417f96d22c345ad8b530cc621a20b4c7310aea31ca0b3cc8f0f25050634086831e7504ee6bb8b7f1609041e0f1812302bd02a671b80a881f3) (ReplayFast.packedGroup 6 0x25ec4f089ef1ef219643fb87fb0ab214dc3c640bd88420d34698819928aa06740fe80bc8d87288c593860f085d1a961de91608c4308e402a8e8a83a7074c9d345af867649aa2c3c3cd206915464e9897d1392317c5eb44cd93922e3c62f89cb0126092405744c988f21ecc23e4451829a094422844b1a4ca2b7a198c60b06611236361909c87bb26cc1ee44538d061a0407a8586863b091c049426584ca099c2a8831d1fb10c2e258830a88a321a413e430b8b32389418543a5914a12820ffce7903fd0d2e266801c84ff3a4443d407382ea0fe2030d1d5105900d6030801d006a39e4030801d099a02dc65584b105ad01860308b2104fe2994039825b891a220412d427f80c22d540398b5d0cc629945668b3f19562b94491885c80e732ac0398ae4827f20441f44005800a11d4a3240738de630b457d806116aa087419d8a65159a0ec43798a37108a45245908b3f009e045c64e8e41048e0924072876516c60ba4039898d0f9e1a643a98875069501ce5668b3f022e0cec1ac83b11142219c47988ff027e09fc1b5807317f5093e6c0910883ff12c431040618962018426484b1074a2d7433b86f9183e2b3402a81ff27da2cfc5b581170b5e093c1e78d0515f6367458787d30016249422984508b5f0e945ae84c90df2307c56681ff167e12c45b58ae507621a941e285af22ca02dca6a8f2b06863b8a352c4b10cee1be40ff86e5224a50842628d32874b132437c8c1f03fe32ac61683a4899307fc429803483ff1be465586a50cee39e47b088050bbe300c26481ff13291a9625886f9108a452459880350615188601a806084070c5410145f78cf6126c35945e9869e3a4a293c75b22bd13ce2798527102638a485644f381fa188431484f3078a211464682730db21a942f485f7076e2eb22fbc62910264fac3b58f75147242b22d7c34d082a40b408a83e689e700746558007175a3acc07e86210c521a9416b80b709e650342d793eb108a437490c8bc113c6150c3019487241916bea0686770dde336a279c007175a18a407e86210d4a0b5c05b93e90ed6094427993eb1d660cec1d58c31086a4f942d787d3124a131437c91268b5f1f443c544f38cd617dc94740fd8c52355c5d680fd103e19fc73c8cab0de63d946f185af09e5207e05b8813215a18a46fc8c2d19560b5a07ec813215a18a4266884501f91fae46b84a08fcb038c075892a8f1719ec08594da8bd317a459c46a58bd22b62310cb3b0bd318b4293c4b1175903f600594a91b7233443a682b52ab603f43968bcb1e624bd2258c00700390ede41588270f1600ea02ec3370dea0174370437d872a347a170c2e10fb90d561e189a4869712d41f443498c42349a156c3b905590ca61348db50f061caa17cc43f11cd0ab610e8c3e83c3007489741b9878a20ec65392b7069607847a5401d855a2bc400a8b4b00c220e417c8ac303722cd400e8b471c7a1dfc05b8829014a10d48a0401d855a2bc46558adb05f22b0c1db801d1686087400a8b4b00c2199490c8983131a304c4798c19016e32a47a58e2f16890be60309273003a2d0c58b806106fa2c9c25b801518ae32ac56d82ad15e2087459a94d30cc62d143799146855b00545a58061107200745a18e79168a2c5c1568ac306fa334c5938c57166a3bb45dc8e530c52355a156cb171cf22d146558adb025e06e459a840510b906e60308839055904ce30688fc80c30c2c593806115e239e42b58355166901861858b27162e32ac56d884521ba2b0c027801d16861f540308b4b175a288c10e83b7026606e44c388cd11da09ec13f8c79048e0be44248921168906e65d6830b164e04cc381884521ba2b0c6558adb076e00745a1821d162e013c3ea80611696288c4f089ef24fe412c791842f11ca26bc91a88cb11a233dc67c8939145206e434c84a704b62cd48568d1b1ca247940ed91e30bd21de20dcc3b70f9619a40dc4133908a43745618cab15b60edc00e8b43043a2c5c02787d500c22d2c5118b4707be48644c1898d130e04cc62f88670c8609347f9827f102e18c4434430b86160ca459a90ad0b3234545a58c57175a00745a1834915e237c444e8fb514390d261948b35215a166468a8cab15b600745a18e79168a09441a48b1686532d2c2cc8cab003a2d0c4228b17219e27ac73c8b45065206bc2588032891b4ca44ab8fa686ab16f400e8b43175a42b41aa43d190ea0fa21abc6291dad0916314894c840b43e440c401d908a0072065c9d9191502c633d867d1a6e1a9407d816f0b7200641fc401d8162007436c8af0816302c43778d2d19864b04102401d86162c5c0588cc315b62d1412880cb0e8e355c00e8629166a18ec26e8ac306fa2c9c62b8d15178a261425387691e960912065cb4506b20cec58b8cc306ae43740d88b350bbe45243f280ca86af02c437c8f87055a3ac4510430b8faa0182058c6f90fd60f445618c2d15e202c45a28cc315b61f5458b830b0c76452459a40b18faa02c2185c30b01622d12185cb4906ae1b64185435787a242fa185cb491986018462b8b4b162e2c9c56d8af107560cec12886bd175a2b0c48585270c76013c1858a17041e2cd4087840f06ae18a42ee84d31b0e2d1c3b5866b091a207c2c285aa86af4b746c38b4681632d2466186ef19660b5c05b806119862eb43778cb31db20ea41e88ac315e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x351c161409d89de2c5c381801d16923cec04e8adb00ae0ecc0fd83c301ea472a0fdc01d1692134c27787df13a232fc6b981fb1696272c6578f3b1c6e2b0c02791ed0a0a129c10380d7039e40dc2dc817d0c06150a103cac3003a2d245a587df13a633e46788f3b06b2288c06c80991b1e40dc62b86550c8a06645a641fb803a2d2479d8e37085207ec1e18ac323da210c1038f6d23e602645a18261896e2c9a103ce37041e0e0c84c80d7064607340e1847e83f710a479d8e37003a2d246c48387013203d41079037158642640ea81c92455027671b83c1013a2d0c0c08665040d060600e8b49169601d43ed89cb266e2d0a0afc4d3003a2d240fd84f109de1b7c36e86d71c6e2c5c0c0837702be2b6c1e0825d23722d0c33287d71396081c99b8b4a840f38dc00e8b49085236241c38099041e39d4593415f962e091c135826300ae00745a483b3035a1f7c4e589d11392267465f8d73171e057c56186a5009e081c191850505fa407417b85810f964d5c388415f803a2d241d987df13a235cc4e58caf19ee0f0c0f1812322ca057c5a185e1164e453c6668fd716961ccc2c088430f79060600e8b49162e38dc12382f504be0c54130831b15b6015c1d987df13a2272465f8d73171e263c582834321520e8c21c810f040e2b0c1e180f502ae035c0f28180840f4d84352804f05a614142c1886883f7091c2698359168a36d424e8bd313a207ec04f830f063615745a5820704ce39f45a64267885237dc41b93f683f72d1412384d304d2099c1a781fb078212745e989d1070e10a43e1438587922d0a15ec4291e9108ae67b801d1692288c33290731b9a129c2558af109b64e6c1a38ac3123604440609364841308cc8f94201968e204440b40a5906e4e42010c2010d5600745a48b4b00ea1f6c5a589cb04021a1c0108b05014a0e12010c20108960082100c021086a08245a28687003a2d245118b4d04020af465e8b4b0aba272c4e889c9195e2f4c62f88190d7e33ac3b48633211e1cac0c187330e8e1fe45a188a305b233fa100c209168a008421a8b4d160a1e3c5a18915003a2d2451180750fce1f643198631139627444e48caf17a6317c91184d0804300840cb8201168608245a28cbd16962d34115801d169201d43ec89c918be37a44e88bd3139632bc511927f0116412c58288a30c661afa100c021032e08021c2c64b15e108063438025003a2d243c78b05057a3fd436a840103361d44291820100f60e148498cc915e11e3e5a6878f122b32f45a5478f803a2d2403a8c8500ea00745a48209168a1a1c0458af10fb227245c7874719c2018c56d44d1995e05a62ad88a2804305a47fa86d5039e066c010416982d22c143b486290d0e0094668877f169a205c4f68cbd1696022ca558af082d31a1c012911302d108ae8348af0841308ac3c78687176a381410484d114f908ae35e86870e0600945a6822b169634cc4858b04845700745a48b4d0d0e009411587db139234cc5828915124108ae00e8b49076a0ecc1d78ac315b62bc4214822b06a924863438c5f171e35940498b35048e323c53e87d2922b00745a48b4d0ed244a2485c343087601d400e8b4921e61f6c31989c918be2e3c468c5a1109523365a18b47006641ca1c2d16f098e1ae41c285b89197317c7fb48a189ba19ac4e889c917a6352c9058ccf0d961db41a94881933a1c5a3f3c01d19b22d22291d3fd0a451f0e2ae8b4a8e270c7c0ea857d00351c068848a0502220c32297c33b0b41147640c83010a5d144e6778ff5168600743de87c306460cdc56d8701043a09dc33f82470e5202041fc8925093e1baa13cc01d075e2d22040c2bb056a020400d85130a3a09e22b0c01d188a2d22297c7110e2619c429785610fce14322aec0750ab921ee22389c287370e6c3ee4853966a2b0c740903c90770cdc1e0847a907305bc1fc482b8e7e10ba397c0d926c90f261818ada878f00745a480750fb633c43f98a2318ae0662138c7db13a633e4397827083a72ea430b4075803a2d2403a83b315b5068e303935a80eb007440f83a916921fcc03a8b2718ae068c5a18239076a2b0c0e981e1139631c465787fb0fee100439993bd178e1ae20d1c01d00ea2c9c5a487d7139632bc6388cf70fe6315c40f83a90ff610047da85a30b5203648748c1680eb007440f83a916920ed456183c928ce040c5a18b050fae272c4e48cf7195e241c62f833710561ccc01980750ff61004a2c83c707ca1f4471b8de721664e6c2dc8517166a30046b281a318ce2d3203ac73328ce2c141a186030fea4e7c59a8d65169a20f43bf80751e621f0a415c1030fee1fe4301840106aa083c7e785b8904b198c01c88a2903f00745a483af15e1201634b83610ff11c2e58286c38116272c0f04037806e125a346c68d068a0e7a2aec01d0e150e765a289cb19ca32bc19d8bed003a2d245a689c918be2e3c19d85a1188a272c6578f8118e21664511839d04aa201425086c323061572402cb4d1392317c6f4439d944600745a48b4d1392317c5c7833b0b4231144e58caf1f0227445e98c7113260e742cc84750942116c1f486c3112a2fcc3fb91830a763d6408e47cf888a116c48a47b3879a03cc0ab478b91ea2a62310c3c10c411be63be87c08ddf33c42a880408dcb38dc4df4417882e20922accd0f0fa5108625586948333) (ReplayFast.packedGroup 6 0x2d2403a80ab0fb627246a589cb166a112c35e9231168e09140cb40bd83c200745a4803b15e201d43ed89cb18e2181c65780bd0b32288c3fd840d0276059468a41e1803a2d2403a87db139632bc63886070fee14ec9d68165815600745a480750fb61af401d839d15e104ee638891b0b4a19bc33687e4817b25b43fd409d82221fba021c2dd121a25244d1841100ca06440c681b70e8500ee09d8b45013a2d2c00e8b4900ea1f6c4e48c5f00862d1c01d8b4d1fe637a40f48b05069a105405e8cd1138e1c8c81640bd80762d3404e8b4b003a2d2403a87db1392317c7f9813b168a37a40f48b0503e210540b289cb195e010c5a380bd0cf21a1434381f703f20ad41038099164e315c0f087fa840f10541a6838d07120f0411f41f999321cb40b78be683ef1a1c34287270aea15cc0fb8c9883e310540218b4710f63fd44c78b81057602047d7817502d61a1484641e982762d1404e8b4b003a2d2403a87db13922e3c62f89d117a6272c6578a232446018c268838483c300745a4807505960b741a687db13a625f44e48c5f13a22f4c4e58c71144640b465086611686021481c88a308ea06440c68949036f16a425b82d082cb2d3409d8b45013a2d2c00e8b4900ea1f6c4e48d4b171e317c1ac8b35215a3f7c6b283c7160a519c561848d10a500ee09d8b45013a2d2c00e8b4900ea1f6c4e48b8f00862d1c5118e3d0efe20f40558b051052209c59a8343086a00ec31489f90aae21da09dc043168e1df409d848f107a211c99d8fae8277010c5a3867f0d7a02745a58b4d121602f68168b04813b010c15e8b46808700745a4809d166a1c0c1ac8a2300862d0c3eb89cb139233dc6578b8f1a9602f45a580750a86389c5c481fb02f6315c3068401041e0d544398e8106861ffc1d181eb027502f600e8b4900862d0c04e87d71392317c3328b350e0602f45828d6506862d34966861f1a29010e02181651695010e345801d1692027459a8359144601d42ae89cb13a227246578b8f1a9605ec021826b07823fa411c8b050686488c07087ff087e2304113813b0ce6362c1528d1503f2306c12a811502c22d1209dd22301c20fa41a18875040d010e58b8adb0aba27246a58c5f13a22f4c4e5870300ea027459a813b03c207c411587cb00860d0c0f48b4d160a08cc11d844b131e08241608aa7036e2d12115c01d0aba27246a58b49013a2cd431f807502f62e3c4e58caf14461ffc1038b0504122b0c7658e811d062efc26c926b21561f3a104c415069a01d43f9801d16920f0ca338389164e315c75342078c7e488c070887e83e300745a4807502f615744e58caf013a2cd451187cd1a2a164c2ca88750a5207c4a338b05244603841f441f18aba274c67c89c9171e27446b98075166a2b0c7408bbf009e49ac8f291e3094107865c7809d068a092433988790746246c152820682772b6c2ae89c9171e272c03a809d166a0d6410781e903c209240f883a3123604ec103ce811a2a519c58241e1803a2d2403a81fb0d16288c0f0822510ea22ea0fdc73d05b2227a0f4c01d16920ce41a18b05082a49d41c68ac31d021cba0f0c20f003a2d2403a817b0aba27246a58b8f1396288c3ff9231168a06043999110830318fc76e889f0c1a0b6443f417b8c161cec76e413b803a027459a855d1392317c6b28b4d13962d241a187ff15b62e3c4e88d7300ea288c530891b168a34542ca813b08020d545618e81177e013c1d191e5049214a441f413b803a01d45a4889f0e66328a070c73d0812227a04ec0e1169602741ac80ab169a05ec0c086770dda00745a482e30ed21e1c3c486e70276105443d935883030d640708b4b02f615744e88bd3168a0c0c7ba8ada82f715744e48c5f1fe6272c657833119ee1c0c5118b430a86389c5c4860d05b20fa4439815f90222dfa055c83d01564b0c2af40ab907a4c6c05540e1803a2d243eb89c9171e1c0c05e8b05013a05ec56d83b3030203847b8910881c3210c5a6815f17be3e740704181803a2d2431490f3169a057c2af417b908610a437f40bd90863e8c65e80bc82bf027c5a6844d03d102760f08b4b003a2d240bd8b4d013a15744e58caf066227445e98cf70e06057c2698a2315622d142778789153238dc58b8b431d36150c0c088a71712315c30683c105b22b6c1f48215045507860f0809d040e111c582831f062210d40bd8b4d0146057c26985bd003a2d244e889c91ae6317c5168b4510862a6458b905916861bd456d83b3099a07ec8f64207813a0cbc4218429013e4fdc405417b813a027c226817b03d320dc1338313105105ee5a5807502f6173404e844d0146057c2698703003a2d243ed89d117a62e0c41e81e91f762d1427a849d004a09441628adb084a20ea0f4cb4b003a2d2403a87db139632bc67b879b153223342a184a70c0616cc62b417b9046027604e8b4509a600745a487d713a22f4c5588b4d083e20f41db409d962e057c27884ef1f5e38dc04e868303d22b6c1e0817a83d31a0c0f484ef1c6e00745a4815f09a61c0c51183b30fbe272c4e88caf1ae605ec1e18ac3009e47b428284a70a66081c5a5827104122d0c74d854317ba315c10d822b07d108261198612840f07ec1048b4283f712dc0cf417b803a2d24381817b168606043328429070e083c1178e751cda2c9c421873326fd05ee119817b070e)) (q (ReplayFast.packedGroup 6 0x14ac3058f230fee2d0c39986ed0e52410c370405f88963ffa02ec01d007e2d2c03a80a5168a00ec5788b4900ba017c5a6405d8c5200fc5a5803b15e2017458280ab8116430202ec03f015606b43148b4b00762bc4511805d168e157405ec9cb139232bc62f8369102d017602e80a5168a1bb433b80ab03aa073c01d87470daa08243be872928fe27f42b886ba80bb02ac0ea80a10c52007401f8b4b00ea02945a2803b15e22d245118b430aba272c4e889c919ee32bc0458cbf18be2c1405e9219043a2d1c33f805d169a191c791919d24fe412c40b843f0ed2239c1928277204e091c200938501e102f601d8af1007e2d2c2ae89cb01162c140528b4515b602f46548b4c82a7085c43a8180817b00ec578803f169615744e5808b160a272462f8caf168602ac0ea81ad014218a40528b451446204c791864724fe412c40b83e90ed2080419b86f512ea188c95080f0815718a402e8b4d0c9a155c0558b43003a00fc5a58075169200ec5788a230aba1f9c60e89cb13920c246578c5f24fe3c8c825842f1fe61282055c05d0c9a15f405580a5168a13c4171405d807e2d2c01d8af10d86029402e8b448157007401f8b4b00ea02945a28b4900762bc4323805f8fb6272c045805d99522c1201fc0a5168a02ac0a98b3519ea00fc0519070807f02945a280ab02a62cd467a8b4d017a00745a4803b15e200fc02e81d504f243cc582828f00bd01760528b450156054c59a8cf50c9a13c42be82e2807f02945a280ab02a62cd467a801d169200ec5788b43108601745a38665007e19340cf8adb07721f6410e89cb19ee32f434c8261162d067e19b86f51a1900fe42180a5168a02ac0a98b3519ea2d3405e801d169200ec5788279033e0cdc4fa841b007d067e0528b450156054c59a8cf5003a2d2401d8af115b60b5c6e68b050e66405a02ec843014a2d140558153166a33d400e8b4900762bc433f877d0e924b7c02e8f310aea1f5c56d82d71f5e27441dc8b05089232fc20d8512832f13bc375862305120a1a0a9c0ab014a2d142de8647106e054c21a8cba82a700745a4803b15e202945a280ab0b7a191c1d787db13922e3c4e5833b144613f41cf811b0232091c0a9824d0492065c22786490aae51d4250866124aa14a20cbc0a5168a02ac2de8647106e32ea0a9c0a5168a02ac2de864700762bc400e8b49075e1f6c4e48b8f09fa3a0408c811b06760e7c6a589cb120e339441b8a2315b60f340a988291aaa37b45a381e31aa6100420d81f5160a3bbc26f4153814a2d142de8647003a2d2401d8af1075e1f6c4e48b8f06760e7c123844f0e2619242bc815282cf232432e40ab814a2d147a08b4d017a00745a480ab0fb6272462f90f3160a206c21a8cbd00bd02f60558cbd014a2d143148f41215a2d3405e8b47164e00745a4803b15e21f6c4e48b8f18be272c6728c710c6218cc511833b0b42128424b889302ce1f24339867125d6178c29480e310aa0b641b64167927e00ec578833b164e267467286310c6618b43148a230806246c2c7869302ce04bc08e83a1132620540f94167964e00ec578801d158640dc5cd810f03d6264a05ec629014a2d1405e8167215902f631480a5168a02f40b3c8371ead02f601d8af106760294381801d169218a43ed89c9171e317c5a680bd0c662c1421d88d0817b106c0528b45003a2d2401d8af106760ebc05e816709e213bc0784167875e19fc2ea85dd021e1f6c4e48b8f1326091c37581670396048c1fd82b50e3627547e185ee81e33fd449283f907ee05d415d8fae817b19fc21a887b209e323a052c01d169200ec57880bd169602940cb843508962d341d787db1392317c51680f1168d065e05e8b4b032e029402fc46f1086106c6988fa31e92017c3f08e1482771b1c366866d09c9029605e8b4b033e00745a487d7014a2d0c58b84b7003a2d243318b0500762bc451189cb19ee304410f8217027621ac43686750c9e358209dc663139633dc608821d13a235cc6728c71096e04ec02883bb2a4a37f4458413b8cc6272c67b8c11042e087c6f089d11ae631c425b85070a0614dc26b884f0fca182445885a6815700ec40f40a5832e02f45a5813b106e02940558b470e9e30e463a8beb0a9e0b92055c01d169200ec5788b05067a19ac96680ab1a2904ee01d8b0505ae065c05e8b4b02762d1c37d901e832f02f448a413b803a2d243eb89c918be44f45a640bd80762bc4385803b15e2288c09d8b4d0aba272c4e889c9195e2f4c62f904b1bd202f45a1927f1fe6228a05ec13b169a065c319801d017a2c9c2ae89c918be2c5c6f4803b15e2272c657904b13a625f44e88bd3197e01d45a48a2327ea12840f48819086a07e456d86fb04122d1c1988f67085d082601086790e8e14d426284c7124a148c0b78bc283f31284128814d08a21b3421784fb009e182c0fbc59b0cbd07c635a87c1066e08f20f4c03b15e20cec00e8b490ed220543b58d97168e2b6c33c8747066e1bec0f0c95f0e51065e09d855d1392317c58b8b4d1bd200ec57889cb195e412c4e9897d171e339403a8a2303b644b42b0833b09422fb4217416583d6088a09dc01d00ea2d2401d8af1144602ac59a87db13922e3c09d81650b2a164c315862f0b820c344c94165803a2d2403a80ab0fb62cd45118e3d168e2c5c4508fc8827700ec578833b003a) (q (ReplayFast.packedGroup 6 0x2adc0d8828d000e2eb44b4818a827b21140298015006a13cc18581250016012c1d5815116b228ac59590dd16362b1c0278117003a001c5d6818b113625a409e909d2416036c26c8eb707560cec4c98a050b5e09244a9418b93de190c7284151869621140928cab0676002c02590dd02a22b2455e866b0362001c1838bac82a3211486e8251024a0eac0298015006a13cc655833b0016012c08b90310c760e8c6ae8b1d1d6e48c44f78405000e2eb44d48e50824b0c2c0058053009632ac422815115ee2bd45768ad10cd6437449d87cd024905464228cab002a00d4029800b00960d340dc8fef082a0f146e086d9175a083c1f38f9900664ec431a86971306335421a847d07f6070c059414783fa3482059c1510165050e3f582a6825b042c0f4405386962114029800b219e096a07ece8d2771014e1a585df0d92177c02984c50b6e369433d902d1e29014e9f280528187186400e4053803a014c746950d0bbe16d42db89250016443c3f689e908c24522029c5df18fe002e00e834b001623d4a0686f31956211402987c520b215b43cf4053869609cc00586f319560cbc19a845f08d2393c0c591e71d561ea2025c34b1b72012c10480c28097012c6dc8052809707e4061906307ea04b495787550aa61ccc025822b0ed200d430180fd0c4a3b84619412d9b72012c115801d001637b447c410b800e0072066d29d0039030e11581f90216418c1a680c30e360fec00c80cd09824182066c5b90b66069461a40c39b7207e4115810b00a700741178b9e809708ac0fc8db90096014c061816f0215030e2ef8da500f21a14262849b09322ff4a8485db0baa04b45b981230afa1932029c04b1b7208ac0fc805300fa080406180cd021724947648d32819b36e4025805300fa0804061851721ea0072061c0cd20c61a1428b8f1280a7012c6dc85df03f20ad402985b31f4e089c3e889250936531a029c1f90bbe012c0298423056a01ec061928b124a2e7c31240c383f2177c025805308460ad403d8db907d6042c3124053856a0fdc1fd87d1124a531c5cf849f0185012e2ef822b03f21c64089871b21ee40b469983fb009601f43aa82eb028e08fc2db82750da217cc6058053028508fe2ef84990baa17cc36841478bbe16cc7d3849904ea176c0a38142809701dc957804a845707e47ec822b045e0072089c553022508be15d82b5001652a48f3801b0aea39ac4b983f520c508ae0fc8fd9003a042c3e88bcd1249042e831810b07fd089e83180cd07fd07e60fc83f11b72418c104c10b003907e60fc801c8403177c6e141f990f63c2428f861523ce180495082b50e260ff43e886a283eb122434d41f381de0dc20f8c0b7161907a65d68b6883973994219419f8d0e1c820cbd363205506066758343015e00342a04129822a1aa4a3040f18f921a446bf40a5855200f203acc7119ee168c2d487c90b2203b4447845705b20b7434d4013802622da02ec327097500fe33d8f168077085c28040218682140200ec0a5168a017400e8ee71699007601f8b4b00762bc400e8b4900ea1f6c4e48b8f18be14bc00e803f16962d2403a87db139632bc01d8af10042412c5118b4706623d9c21789c918be3fcc02fc0bd0c621282010c03b15e200fc5a5801d169201d40528b4500ba1f6c4e5808b160a274c4be89c918be32bc51187030cfe017c5a6904b0efa06040e587f90802103421f842f136a00845f381eb033e2fe415d81e90942167442585571a2204bc21a80f1003607640b581d7099204a40cb83d483d302945a2805d00762bc401f8b4b003a2d2403a87db1396022c582805f169a27245c78c5f0a5d067e00e8b49014a00fc5a58075168a01743ed89c918be1c0c01d8af11396022c582805f169a06045118caf2096072c3fc840d087e26d40f580210e9610cc613819f18ae1df433f89d11ae6410c0f4808f03b642b431686510baa1b8458b85e10dea2b0c2748ada83d718cc46f881683d3008438f80a5168a017401d8af1007e2d2c00e8b4900ea1f6c4e5808b160a017c3a58a23030232bc8258b4d03961fe4206842f033e315c301870313a625f44e48c5f094216744258557025e10d48db849320c100865118181003a00fc5a58b4900ea02945a2805d0fb6272c657803b15e2022c582805f20962d340e587f9081a10bc200819f18ae00843be867f0e06274c4be89c9171e317c6c287290e5602042b0833b0b42128442585571a2210d47d780f103b2075c24f810f1bfe1baa0e5c03f033e315c010803b15e22d2c00e8b4900ea02945a287db1396022c582877d0cfe01ac65787330e52072c93f8b430dda3cc40f841cb80762bc401f8b4b003a2d2403a80a5168a01743ed89cb01162c1402f8b4d0cfe1df439987291392317c5c7819f18ae00843958561010236143fa8181195e412c38189d312fa33945118433085e234c46281cb0942212c2ab8d11086a3ebc0ec8ecf03ae087410b810f04b2264a0e5c03b15e200fc5a5801d169201d40528b4500ba1f6c4e5808b160a19fc02f877d0e522d344e48c5f13a232fc4fe8adb043a46720cfc181014a2d1402e803b15e200fc5a5801d169201d43ed89cb01162c1402f8caf20962d344e9897d13922e3c62f8a230aa21fdc3fd8d9305ba10bc29784a0830302945a2803f169600745a480750fb6272c3be867f195e) (ReplayFast.packedGroup 6 0x18a431981430e2e38342848945063601a41a2904b0489050e180814287ff19ac2cb801311c22504125921325ba26443198631133a35d425043478cf6131435942fb88a613ca05fc20907fd02a629b853d0a761f8c7d640a78326029c26f822b0e660cec122841507863774054844d101d02a619d824509be08ac053927504760f0c20a833907123fa4056873312aa02a46ee84c30d6609d417d824d0f9a1f2c13682690c0e021c0f48577017d0bee053819328ce0cec12240a789be08ac39981930676091405382fb068b1164061807d04763a8415883ef007e026217dc0a709be08ac0c9833b048a3fa413a8415068e0d1411f833904da09cc3998d3b04d21cf408581e905f6121c306896f09b6121427483f9003a11a42ba887a89d305cc104867d0466424c1588ea085f7042c0f483b10c5218cc318846906362654117825109d202fc133899917a6013c43389f104fa28b417d886889d305cc2fb8a4d0cfa0822243c26d0e76137c19d8343067208ac1398995045e001c7fb8c9113e61e344be81dd0fd102fe37684e8814f0cec1228193014e137c1158fe904ea1054126833b048a1ccc69d82690c0e09b439d873d09be0d1c1a28343047e0ce41158273021607a44ca822f000e094428380bf0c5218cc3188a2d08d2110424340a789be08ac0c9833b048a3fa413a84150e66144c05382688a27180c12684df067609141a38345068608fc19c822b04da09cc39e873b021607a44ca822f000e094428386330c6202fc51684350882338c243c2c3021212142f48208817f1f344f789ed12ba374465785a50b4633cc3fd8487017d141e39d8ff7192227cc3c6897d0f2d1416284831a8093012410444f3889a01f2275cc990946051a274cf75045d138604f8147138d0a8618882e284a71994150821704a6220a26fc68b051f0a3c268c733099b210c257c809100e113463a449b9086381a249c31b29b20072173c26d045e001c1739142891f19ac3b68c54891b1a142524489823214a223fc1cf003511f62f5878a824b19dc09241c38f92070a13fc58d04fd0906381824080070cfc00143cb8c5a0f2a1a8c4dd06a106a603b81a88103067c04040d18d020342237c07709d500762ff801c88d317ec00e445fa9f600720b8c1710039116630a801c88a7187400e44518bea00720b6c16d003905ce0b9801c82f305e400e444f8a2a0072226c61b003910c631e801c8857147c00e44298c720072212c5210039108e28c801c83871f2c0e1427f8c5a09fa120c68b0481000e0018430883f0ebc29742e187660b8220ec5350b89104698784ae880b028c49b43f18fe638aa15ccf23057102c63e880b0835306a470a43eb91d609121f3c7351dbd0f7642f826882ef05dc13443d58df619021e7c3bd1b1d0f2603d895a878f00b43f243c58062225a1ddc02f11090ee603d841c82c319dc0b043b78d024e121d5c3c118010e8633f8d38873b19fc4bf439b8f0a2a62157c10b055d0e1633b857a870735ec12d43778d5a099a1a7d4c904550d2e298824c866b244c0f84327920a09ca191cc6304e50c7e24c9276863717e400e43158bfa0072189c5dd0623398c00e430f8c020072185c32f0f81033e06780d6816f3a3405b4007800e474a184c0070afd0c1e003896a85fb001c22c42f7800e1592175c0070df90b960038f068327001c0c942e3800e40da161c0070b6105fe003817e857b001c8f842af800e0aba069c00701a50a560038794851f001c751428d800e35aa144c00714210a1e0038c8884f7001c6db4279800e179a13ac00715c509ce0038a3284db001c5b04269800e2d9a133c007163d098600385ec84b7001c59e424f800e17ba126c007165d09160038af8847f001c565422f800e2d6a115c00716a5089e14a83cd00a907e627081f91a15080612a8ffb1f82159c3bd41ff87ba1b820fcc26d0ef5070e333866910fd06e626e839a83633a342ee4073924a01ca040c72b01021ca205bc0f301ad014e3bd803588e226da00ac00718d1002e0038b67167e4fb45c5400780a6070c0d8800b016e21142b58c8d003a001c5d6843b006a00540fc81b90b5a2b620fcc035002a007400381c303622eb400580b70876014c3d7856b0b5a2b020dcc03504a200540d8801d000e014c36c81c3001615ac5d680b7087639e41d8885d0d1e324a01ac01d000e070c5d680531cf21ebc4228c8d0ad6002c05b8ac715be2ce41d88e12802b007400381c303622eb400580b70876014c3d78845191a15ac00a8ad9156e137408b8800802b1f2400e8007038606c45d6800b016e10ec02987af0ad6005456084dd1b06346a00ac7cd003a001c0e18bad001602dc21d80530ad6005401a84f3037226220e1c1ff00a506e675b941480a70074655800700a506c60d8830b162506c608581b1162a2eb42b58845001602dc57581b1162a32c41e7826e836329946558ad5157a045c1d8801d001602dc003824f175905461bf8be8827b326c00e41258fa2114a029c00b1c31012e31891fc80171f54025800b00a6049419d8cab002a00d418584f3108a04f45928b3916762b6486e825107562c54560804f085607a495d8f4b0ed237b4a0c81ad132e266449c886711fe342413e827b203a24c209ec84500a6005401a84f3024a0c2c655833b0016012c09e8adf15c22b5c50590dd15aa)))) (q (q (ReplayFast.packedGroup 6 0x2bf4399875915f6181c6ad41bb81421a2c18383a9048a0cec1d6823f02162e8c19b87591a6e1d6c3a3826903ca130c1848183047e09cc399826b090221ec0f8808b080e380c6308bd513da200c4f081bb053e0a94151881919d623b423a84a10e1a222445d891f04461a4c06381f28903079419b873308f2120420084190f421fe440181f113b618a417b8bd518be0bc414e8819003638ec003450582da11a2279d24106350bc60f18ec502460bc45c681d689a3180c282442d885a161a24fc42b0635028639987591a6e1d6c3a3810b17460c240c183070df60cdc26887bb075e0ed457d80a1093e137a050c1e51746028c05083a915de13a44f68caf0fee1fe4721860308020d2c16f847902e61152274cd1b1aca10d457492a108f1137e5078af51f421f5c4e589d11392274c657899d17a6317c4be83310ff226048d98ff3059e1672268c3a9048a09a41d6823f03ca130c1b18429093e08bc0038a2d0cd6356c4f682d50c06022c284831502e607c2261c435087611e495081f086c70bdc12d881b100627b42008363080e32bc5d881f10fee09340b9860305bd0c2e00d86fb11ea05f41858c230b15127e33b8d6e88cb108c18d445388561ca2226c1e311e9106e3dd8245075a08fa1fac87b07f10fce1a283c9841211a21d3c82104cd0cb6314831a863f1a0427784a48633015414c42ff809e0ec413e40a78ce2029a158c2f5054d0a062208474845b127c627412d8c5211a2053c673078d01260e6831480471bec19b85e50d65004609680a709be012400882450456008c3998e3702cb19dc37688610d65029e26f80a7009102a6218845f0629029e4ca822a8023012426f826d014e00440118165015207c205fc9250036203418c80be844f18a421883110cb223d42c0830a815308ac37686770152273c69940a9849a09cc12d82f70b1a02a4113895912ee08b474781fd07b61964984881703b6001427b87051d3d08b639986030c0e2754134422798be3ab4382881682cb008c137415783ca1eca011c4df045601243998011049a029c13681650046096c17b858d04561ccc1c282450de219dc13986b3094e1334134860707b6353c3828e50804710d40be86f10cee35bc00d843b03e2089c35a86f104ba05f433b8d6f00360cdc1c282810506083427785d3049e3b140f181230832008c0ab42278de219dc37384ef03da08b410641ed866e089c17941658e6608ac0be8385048a09340f6860702ca07f6139825b05ee25c20b2c607066e08ac3998385048a1bc433b8d6f003605943b48daf0f81059639e826b04e620649b389ef0802101c20788ed03e2149422488bf1d8a08fc1d68b9b02ca30c20f6c4cd04d105f637886770f12097c19686e90f820c7c35940498e66137c11580a7002205f417f826d045e19ac003824d03fa07b420d880f08a6113403e82370f720f24188829d0562012421a83f3145a0c3c4f68509110101261d387d100920fe21d3c7d30d720fd4a3f830e83db137c11580a7002205f4136824d045e0bfc7f48245000e09a43358273074e27b45168de91fe611042388475094225144b78f81081e03ac4f089e311da45ac48f89a106e21a4c0f68e0c874f1cec39e8273195e48c47c0896f085e19d41d38a2d1bd23fcc22084a0874f27bc6e88ffa85ff137c115801102fa001c12681f116fe27b465784d104d2181c1818286846311c4161894522ed07f612d82f72a7d05f60be81f104ea09b4117866b000e004412680a704a207f421a844308823aec96e88590b22163c2c68631132226642508497058633944ce88ff127e224c706829d03da263c122830713262e6c08e41fd84ea08bca18826c82fb09d4136822f02d7001c88e401189be08ac136873309a200440f88147000e08bc134816b060609140bac08b1e5d05ae88e8274828f07c41348c230dda0d1c0a382ff066e091404589ed02d6359412d416b8dda19dc6b78daf1fa21f020a3d11103e2204c0a3823305ad051e0f888130dda19dc1a392e502fa0b5a008c4d104d2137c11580a70e66004433b8c230dda44449508347056e35bc43d8daf074e051c88886ed046207f4406807d02d60fea0a3d2e507fe027c0ba814707f50ffe47a830b26e10e9e49286ed0cee0f541a28838856f1bb41a3892518464a8433b826d04e6096c0658fe9066e0f541a282451f8a05bc07d818b07f2035c75b84350892043c1d387a88197308c3768347254244440658449088e23d441987a926ba3f1423287bc81971bb41a38925222240ec1a389250cee032c1fc816f14990046268826909be08ac053826d045e001c008825b05ee450c4f78eb7056e519c7f4823f04ea094470542b7a28627b465789ef1ba209cc122904b220625bc7fd8874802308bc134873b0e7a1ccc2de801107fe09d2008c22f0cd60f5c2cc82730e660c0c37d8245068e249400883450172082424389ef13da0adc48f4487902e28b4314843508d20fe422c92a0856f19ac39d873d195e2674825896f08ae23542cb849509220ada1a2c67d1f610046122873b0e7a16641398733132232bc918904b068a25bc006801111710ffe2de866b04d2387c5e9891d0b3209cc1a2800d00220ffa1a2cbd313e2205c3198de9145a26444ce866b07ae0d140a184950e2d0d1633583d704e626445e98caf133a27c440b8a2d1bd2) (ReplayFast.packedGroup 6 0x1d0409941a3828a0d3c1d783070032044c3b4849b13fa2bec45389bb0611066e3eb89cb13a227246578bd318be1fe43fd8ff30e8218344514145860e1bec20d805b00320d1c183834501ee044c3b483af02162bf41d483370f7e1f04421858115f61f5c4e589c913a632bc62f897d0ff6180c2dc9203098e2bbc7598fe709d104b61a383f28227016c1d78113197a2bea089c3af0fae272462f810b15fa2dfc57489d312fa272c6578a0f0032106c09787f90ff6206440b8ff30a7a180c30684410c5218c423a859d12de1d042348309069e05e46688679010101c662f894b1f8e128202dc34b075e006426681a315f500ee40b84b90cb1006600c8307075e042c57e841b05462bec507805b069e0ddc399826b0fae272c4e48cf7195e317c3fb87f91e46390c301860d069600ec25384ab00e22f9c1848b8905b20eec4398433001a362c6b288b480e304042dc403b8d2a1a7433482d907750066085803b060e106c151826900b609141a78733003201c41a54019860e106c1518ba3003209a412283a900b60cdc39981130e962f9c0f28101098604b44018401080e07c406180a0825b18a4061831b242216ea089c30708360a8c5d1803b04d2016c1228273069e1ccc097830920e6260c4c58bc1130e317c4be89e30c8649fc791904b1032034622084430b390136133833b04e60ea412d82f705ce062c37a804c803300ec183841b054609a41d4805b066e099c122833b04e60d3c3998019107a1eb45d18071049a178412d82f701a20c2415e818b009b247c4c389350b26165434d820f06c2085c14d88030a520134220844323be1282068c73307521d2c5f381e509860d8a038c6071c8627844c3895d0b4616a43e483650d350066183841b054609a419b8733075201c4085874b17ce2e8c0f285870336130c2008019025a200a038c03b060e106c15182690752016c19b834f061201c409b81a108f6055403d840125b21bd46be407180b60af4184803b060e106c1518269048a09cc1a78733086a01c412685e104b60bdc0858ba30316200c4c383610d3501c6303914f13c2261c4ae869b06ca16a201dc10b060e106c02d8245052a099c1a784b5094e0a8c13482730e6604bc5d1803b0bc2094c038828317ce0c2415e83df01e607cc4f684f71f7e3fcc32e860d119101c602d83a9060e106c14a803b0bc203443d687b10f42129c314812100e2134c54681f317ce030c18d40718bc2175c6d2811300e201f40a285f08243048402385d884a7016c183841b052a00ec2f08ba3048a099c1a784b5094e0a8c13482730e6625e44bb8caf133a317c93f87f720963fcc0348603128a16ec0808be706120af41b488170a5a1c3a01dcba3060e106c02d824504ce0d3c25a82a304d209cc12d82f7007625ec4bc897712d232bc62f83ed24fe412c68d81db085e0e4c25084d90b9500ee17b825b17460c1c20d805b048a0cec133834f095612d4151826904e61ccc12981d903ca1fa45f38309057a062c1ef891f130e10cc2ca803b0d2d094e20d805b069e0c1c15182450752099c134833b17460bdc16f82f104b612ac25a82730e6604bc26484351006346c400840d081e27bc1b1811b023210cc1f48be71192140418491cd04a611d2178c25b0e660ea427b865d03b2132421a8d1b06c627b45f382bd01e50b7e17b825b01a22e8c1d483070836016c122833704ce0d3c25a82a304d209cc399812f080211cc3fc8803098627844ed89e507261104221874b130e25a462f897d0b960c247df87530c1a1672068cba3060e106c151826904ce1ccc06884010ff227844ed89e512d2317c4be82df04b60bdc68d8435072604dc2e581d922f10b7e20d805b052a006489a40d187520c1c20d805b048a0cdc14a84a7054609a4133834f0e66120c23d858703b2078c21a8be706120af416f80d1045e28b407989ec81a3178437a80d11ade11aa16fc25b05ee0b9c68d86f511ea27cc3e2897d1fc10a8e19b8d27108610b2141c101018616ea0f9c41b03e609a402d82bd061209141a78733060e0ea45d180f3132227b4558822f0dea03440908d6f155a13bc023801b0bb203e431480f7102e097464a41f3869244ca0ddc4f1062217520d3c01b25460e720d2c11b02320b0a0abc217128503ce67b8caf100902860b98a45035603cc212801c80b71d1c0f9830703760ebc0858afd0f76028439983a91f420cdc37d87591a6e2bec0f2805b02ae11e414f8401034a2ba40ad843b10063acc023812082af079423e81d1039a07540ad81a708d1016e1d48307014206ec3dd83af021607cc57e8fa10eb22bec1518d3703ca060c3ad83090ee61dc41da82df003606b42cd805b06960c1c19b87bb075211e420082790c0e0d5c178405ba58a19dc69b86fb0ed207440ea827914ea188c9cb805b0506055a16fc1bb060e0ebc08581f315fa3e843b48a68854734dc0f2875915f61d6c37d833702162bf439981010546178457784e913da32bc3fc80c3080216e426482df27f605b474a42a39a6e04040f2815b18ca369426486b103a217ac17941f38e8e0c240f9834b03760ed41d787bb01420c1c1d4810b15fa1d6457d8d370202060c39984df018616e43588dbb098a0bcc12e8171003907ce0f981bb075e042c57e83a90f7610d421d8ae9053f34dc0f28419099107ce0dd83af0216)) (q (ReplayFast.packedGroup 6 0x200c4f9840d081e25f40b34027808200641838027045e27f44dd40278216010403f826904ce00a402882f71746096c12282730032106c097830707521af426e80270df60d3c0ea81a512f627844f78f7924fe034468d41a592d237441be85ca80530c1c16f81a50df600a20d2c10b0082099c3e4805105ee2e8c12d824504e61da440b89ef13da25a46578dd70b8e482c11781190efa0c2406f86731ece0cc4825892a8053010400c8307268a210c13483370f823cc416f829304ce1f24330805105ee042c5d1825b048a09cc39483090ce619c40c589690b8e00a40d2831b003a0bd42b7847e85bf19840208019060e0d3c15e866304f608bc158c9fd0e510a4e30187c90cc201040858ba300a2096c18383370032106c09786b30d6a149c253823713ba01f442180c304d20d2c129c89d1439067e1ca86ce81bf01fc134405182160142042c30d092e3c6c449811c80a301041d483070836006402889b1045e01fc1348ba304ce09141398085004e1bec1a786630096075406f8133033e3fcc250842f24fe1d0410f8e54833f0064121804100fe09a4122841b13de27b44ae808b03e2067c4928e8d0412035c06c80f706960a546604243884a1a1439442059a463fec26984d709b602e42128b71091904ce220877704ae081206fd04b13b6317c9fa904b13b6317c7f989e512fa0cec33189e1123e374447689870c1a103c0c1804b0b7a128424b845b048618a40998a2906e2304406f85968267235c3818273042e494c349824d0bc204cc0f8843b0d11090e331827320de206c0f88391033e044c68f868509ae3efc05c8c6d0a0107567918b751c89009e19b80270f8105562248ec4810b01fc134876919a21e040ba81e3024607c443d84310109009e03f8269066e0914798815500f201ec2c4802703e205d43b481d4804f0cdc43d81d519a21eac01341d58e5a42346da867904860a4a0aacf3113ba1eac3968db505260f4c4e241219eca25d487286f880a3006420d8307075201440ea812102aa23d43c4812308920c44042415587520c1c20d801900a2075409086f5066e1f04311825310f6055410682a38d063cb2129c4f104a5055637a8337061621ec406801b08f2474412f82f282431bd419b81e311ea381c3e0862308e6119c49281210ade203410483f882431bd447a87c114ea048427890e502aa0c2c03d92d883ab0c1c20d801900a201040088ba303e20a8c703844d03a90a8e21d86f5066e0914421826902ea101c63088030ed2058c31487c113fa29d418a854b21c90756183841b0032014437a83371c0e1f1c4ee813711ea3cc40d1c54b00930754024405197460104122800700a207c40ba8041034609a2028c041060e0cdc1d48051139a09a2028cba30082001c11780110612091400c830700a208ac37d805104560f5c33585bd067609cc16f89ef13da247c657899d1ece412c19887f71c861c4422b843f054646c446e82b106210b7e40c8ff7072218a41518ef70fed0a8e3018607025a0932028c66b01e626444f6805083e71f44342820907f9069e0f984232166007418d81cf034d0a0e15a94c710f6114483041d9885621ea0ebc6090c0a104c22b890e81ab3fec36386c504ae2262042c17903ad01d66c2867f033e1ca42158425084621ec00d92a100e5016e4928bc280830ebc03a8ae90082016c20083070032106c1d48337010a21ec76288f500360c2c12f8e3b138a0bca042c30700821bd419b83af010a3acc02d840100320ea43c387c10b020a0c23c81d901a90a0e1d780851d66042c25e8afc810b0ebc03a8ae90082006420d8307010a112443d84f1066e1bd447a87c104a715bc53a41f38cfe1e442294085860e010402d84010032106c1d4808508f23b140ec88f50dea1f044fe85810fae274c4be865f0cba180c1964085866e0c1a03ac1f30696016c1d781a315f6102c507841b025e181c1bb8253069e12dc3eb8f2513961f24042807484a7010420d83af060e042c57e81a315f607cc1a5805b08020ea419b801905061bd430382530cee0c2c76284cb039a38e4a3f884109de369c18a428395de0f2c3eb425387ae2bf43c3923d0f8211e42c0856f0ada076432f8a7512a225da0f9c3af02162bf421d841b060e010437a83af02162bf46bc86291d66178409041a380321332020c3af02162bf457a804106123d7c3eb89d113922f4c62f805183465062020c307075e042c57e805b08360064097826b0e0601041a786fb0cf2133457d87d7139627444e489d318e232bc6b98c5f12fa37a47f993f508ea21ac028814506960d1c29a834506ee03dc25384c70a060f5426e80c324060e0a0a2c471135611d43038e4305ba010c3a192230b364d8a020c703075e042c57e805b141e0064020834b0fae13344e589d11392274c57d8c71195e28545e98c5f12fa181c72190391bd23fcc3a0847507d2102c0214041875e042c57e805b0836283c00c812f197a1f5c57d89cb13a227244e98cf1195e28545e98c5f12fa40e46f48ff308ea0514020876926be068e1c88818828b1fdc67f860d05b21672020ca0f025e1fd43a0804107d218a47598183081617845748133a11e044c342896482271ca4035842300f9016e1d78a0f02162bf402d8113028a0d3c0d18af50eee1dd465e87d715f6272c4e48caf142a317c3fc87fb1fe6) (q (ReplayFast.packedGroup 6 0x7c213dc2fb045609a413980110a8627844ed89e5130e3adc62f897d0d363fcc6c98217069d09be17d86f503d2099c134824d0c0e08ac11f824f01d23d444ae83ad13c207c415b854284a70bec37a822b04d2168c6a7895d0cc209ec4f086231a660a1a0ebc2fb04d2181c12d81d703831634129413785f60934134833b08f607a414a822b04ea09bc22881f1026e070433f877d063d09fe17d82690c0e0cec50b840d080e11ec0f4822b0cc609cca5e8133026e0f141f48703042e36f412a88d509aa23ba0ebc2fb04d2181c17b8df104b504de17d82690c0e08ac008826d057a04dc1f38ec70b221c220e0c2fb067607a4134860704e60bdc12d858d04fe227483a90bd12f227b4068881a80b3016457683af00b22bb45948b1305e21c0c0858b3305f62cc457687d7139632bc93f904b14363c8c21789af11ca10cc0458b0113a625f44e48c5f13a232fc6728cf710de2b5c7c99235233a28a4027859d004207ac2a8836b0fea212202cc01905f601645138b5525562bcc58c87db139627244e98c71195e246462f8b8f12fa150c3fd87f70e06042c20688d316ae12cc9b185511b2616a4074841f0b35016608583c7065a0f1c0eb87db139631c46728caf24fe016467b802d038101663e5805883af0bec3ed89d312fa27245c78c5f1396339463883c7146e2dac5908e7b089a1a8437a8ff3001216f40188b0f03ae04bc1718f252306364c2c7834e85c70bec51b87db1396180c30482e316c60e841bb41d785f60cec51b8acd200603a48c4821f03ae16a2004c2fb16d6317c7f98a3727da002459f43c785f6042c57d8a0f15fa2bac30387db059612dc79289cb1392274c2a887410e7e37ac3e68c7118be2e3c4be85a91b26064421785a109410cb608587db139631c46578ce5065a49fc1e3885100b207021e3c7db13961f2c3e68478865b0bec3ed89d312fa272462f89d117a6272c6728cf7146e2dac5ae86630d4240e419d832d1236481c3198a090aa219d48f0860907d101663e4866900b103c63be807480b3199c02c83c701e20dba075c0e901d61d0439f842f078e2244350825511ee264c1cf81bd02390f162c88675078a0fa42d48c7d270511ee207861101d6285a146c2fb04b616340f4822f0cc609a41398d4d08f2259c4c889ed1a0240e423a833b051a3ab44f0898324fe3e049c183e888f333dc6388caf0d42246c93f8f8106820f1439285a688df18dc6bc81bd1f910b0e2c98595058511ae2078c371bd50b0e03483e91252136c25d82c2804f05cc5f3802688cf198c01c8c45114507063ee89cb0d420702229cd4d1a02228a0e0c7d7139632bc93f8cf718de4e0c1f48675259a0d041e281c110c9114610e8741081a3e42226c2fb19ca31c467b8b55164239ec35082fb15ca400451a8cdd1822467c51492830a7a0b741e342f185f62cc40198b2905e2373456b859f10de2c0218fc0751a660bb4212831e88930bec5b58b5715ce2d9410e8bdc82cb05946d38e38885b2ccc2548b2a8837044438e43f38c621dc460e401f9f32007a1e9d40322fd0bee42184af0ec2349c17d8d94875b1bd44ac8963171e23cc0498b9b048e083c0f6439d82e641821cbc43113ad0e566c986590cb60014032859a850719e4141842b08dd0e4623087b6810b0d0c3318a71259a100c2c7808487074fac879437d83022dfa1bbc31106ed0de64b087da86ef127c234817900350dc65838b011bc22bfa1b2d54728dd00c62de89c918be43cc5bf843b0c5200c21b1c5950a510d8619d90b886bf442408880ae86af43cc6b3862909e50d3e2948891094204742d7434b8eae05f454043498efa2a62029c56900a50cfe20084a2865b198c3ed89c918be272c6f486a1259a1a4c250430b8c5218cc23492051ad101b6302806c85c733dc171875318e21994350867512360d041e285a706be4f5210dc6650e72086c34b42f58ec60e5a171ce3105e900c64e589c918be2e3c8848181021e04bc171402f85760c42016c031005a00bc9a38a0e86130c9c50743079996287a17ac75307d10bc65968665165100262c6800885cf05c42344035806a1de216fc7ff10fd008619f80208587085c43242b78efa188c5b7429388460074013c02702f233420e7c173033e16e42d9810104c106962dc92110039068e62c869c833f007488d846882cf418c43e838c82ab09842da4147a4260b0a09bc033045609b49e08e428237093459489471cd903ce38a87110ee2143203fce3725a20262028c7d10d0e1a146b1404d87120de471b4041870e1f4435c947f092500a600e831b039e3d6a013c1730486423c10440198052010402882f702162e8c12d8267004e1da400c877d00fe08ba00cc0270ed200a4020805105ee042c5d18307066e091400c841b06120044026822f0dea23d440b89ed195e2674387850901e6210c13481750ff207c4200815481e7078c19b87c713ba068c09b404d82162e8c02080270ed2099c014805105ee01fc12d40278082099c014805105ee042c5d1825b0032106c0978307004e0c24026822f000e01fe26e8fdd12d237440cf85ca809b004412d8337048a0cec37a849b0f8209a42c08dd9049a013411582b7028d013612d833b04e6062c48f859505ee099c4b4920b130e013425a807f0b96136434b80f3042e27b42808ff30f6901fe1c9811b1a36) (ReplayFast.packedGroup 6 0x2c2c985951f8e0c34078ca5d1f81002e331891b24fa0d0417d8b6b146e2cfc0058d010ded03763a087f905b21a5a068cb5f1cba375419d8251177a38b40de836b04ee194c3b68868805b042c01640a185f62c8201bcb8f18be10ec271881a805b0bec06e8059005a2dac5ab8a3b16461f5c4e589d1139233dc657808b197e2e3c93f904b162200dc37a82af16ca41f4332817b171212ac19d891b07d2083c10b81ed09b6017e12380c5132500de17d8b6b16ae49fc51d8ae708920874518843f11ce48d40508f54805b0bec06e802d006e289c5aa86f5066e0344090889f0fb6167c206840f139627245838caf18be2e3c3fb8ff3083e180c30582ad085e017c5a840d185f62d5451386bd166e4fac7ef87db0272272c4e489d319e2227c6578c5f171e352c1f6897d03163de420687f71a36107c01a860b01a2159c94a4037805a037401b86f5066e03c409087db00b216f437a85991396272467b8caf19ca317c5c7927f1e46412c19d8ff3083e21441f484750c62205c3b48623054602e4416891b1b9622e2078c7db0612272c4e489d3195e022c62f8b8f1a9625f493f81390fee1fe4301840f1e460fa42178ff3083e167423a805f0c6233ac40b84350ace4a545818b3b01e21d2c5f380cd02e609ea09cc3370dea048201bc2fb01ba00b4135805902721f6c4e589c902a633dc4ce8c5f171e2c8417d841f1fe61af401b8b0f02ee03c415680c317cd05de17d82e916c61a5c34a875307e6085c25584b50942235c49f82a701e500de21d809319d61a3401b4153805a037409c89cb1392317c5c782fb083e3fcc67287330b7a0cec37a8a3704d61af40a98b0f01e22d8c39b83f3042202441078217118e07b412c825f04ba264c1cf8311021e10d42ee84ef041a4dc20a9c41f19ca33dc5bf843b19d6212c0c084750ea61cdc6fe83e882730bec06e833b066e1bd402c8b3f27da1f6c87989cb1392274c5878ce518be2e3c6a583ed12fa107c40b87690272054c590920b02ee0286078874b17ce4a8406181e5014105de17d8cf7146e0ba45b1869712360fcc10b859512a5054e17d8b3f159a0f74276909c82730bec40b8769161e28dc399827f01e21f0401d821f16c6160429e88110cba063c1f4405d884a1cc2016c05901ba00b456e82d7160e0bec5aa80eb0b321f6476e89cb1392180c305860d195e317c5c787f9081a01741568b51188a02d617d8b550fb2272c65787f9081a272462f899d1dba18343058a2707e602f41b4851d041501765138457111e10fc47383e90fb2274c4be89c918be274465f89cb19ca2cdc9f581db064a017443a859504262db407792350272344484c885a80bb352c62f8d0119ae082a016c2d701ba01740a980590fb6272c65781770fee180c4ce8ce519ee227c207840d0b3200b4791843f086601a446e8927128a094c14681a31cda129c3e580b4851b087410b8ebd051a0ab607883770e962f9c22382bb07390a3683f8ae10d2212ac1f980f30a1a0a9c3b98bf684a714447ea41778e6600cc3a0873f0cfe03c4a2f8a130fb21f4c4e589c913a60ce4672837318be2e3c4be836b083e10bc3fa8c451b2612820a9c2fb05ae016406e8ae520022c3c3ec89cb19ee054c0bb8cdd0f960ba425382ad01e203645f380c30b71054e17d87d9139633945878a370e6603c4129405d85ae037435e80590b321f6c4e589d11392274c67b8caf19ca32fc62f897d051a49fc15b87f70ff2065402e802d1e460fa421f8061135a239c56c821d243248d48ce81eb009e1672030c7db139632bc3fc87f7032a49fc4e48d4b171e339467b83e9086618b4905802102a61a5c030836e85930d6c43a891a80bb1f6c4e58caf0ff21fdc0ca927f19ca33dc016805d15b2087451888db1fa901763ed89cb195e1fe43fb819524fe274c4be89c91a962e3c62f8cf700ba068c34a821706b61f243338f231a0221fa02ec1950a7210cc316892723f6017215bc7db139632bc93f89d312fa272462f89d1197e339467886bd0e6600cc39a873f0efa01d4581945f2a8e2b4c6148f791fbe076c21f88e7136a48d40f587790b3a344409c8d3c851b0bec3ed89c91a96317c4e58ce505ae037435e9001167e4fb440b81db04fe05dc3e486651a02335c01a427f85f61da45878a370e6601d4129cb630e6e0cec10841218e660484019407380e6006a06ec0dd15fa1bd4135833704a509be5bf8711059e21ca129c2fb15e6283c57d86bd0fb2272c4e48cf7195e317c5c782530fee1fe430181950c163fcc13782c905b2156c5c4869715d22bdc3e5877d12ea168403a807d109605cc066843504f71c7c830426f8fb227245c78c5f139633dc217887311860d0c21d80930b421a3412c40dd85f62bcc56887d91392317c4e88cbf139632bc67b8afd141e2bec35e82531dba1fe43018401032a0b5c574860b1fe621cc16c821b233a2bdc425877d086a01d45f3817301ba0332129c2fb171e317c5798afb0d7a1ccc01987350efa01d45748eeb03af10ec5ed88d0826f0aec1bb40eb8e6603c401940598032042c17d8059049a099c1348607048a08ac1398137045e06bc14685bd067639842c8858f01d609fa09bc2fb00b207a4126829504d2181c122833b026e1bd40eb85bd04a61f242c8858f04de04bc13d867f0efa1d944d88623048e1ccc69987f71a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x517200ac2fb0029088e17d9440843f0beca17421185f65352106c2fb2ab1032617d80c8840b0bec95341f985f628da0f5c2fb16c5076617d8afa835b0bec566418f85f62cc20c2c2fb16b9055e17d8b6a82430bec59f411d85f6189a077c2fb0ecd039617d8b5481b70bec57240b585f62c3a022c2fb03d2091413482730d7a198c022801104da001c1ef817500c227844f189db130e37444d08c5f1c1e1a5c5fb89812072055c40b406187be198c7918f7d2096180c21f842f11ba016c31486310c660c6c250850905aa2fdc1828d91133d016e7fb92dd13da4a24467404583d21664381802d005700ac013887b08520482016c2fb0cc60914134827303e20cf40458407132227b401c90391fb6125c04884a1111a237401680450ff2034c78289e113b6494c48f8c4921de06143d34045880e0cf43a08045209618344ed8a171a5e31240c28908805b0bec134824503e2101c139802d008a1fe40698f0513c2036c10f8987082101163a0882a805b101c19e860d01ca285a001c10b0005002e013802b03b20072001c2fb00062d545ab802d15e6016400593eb166e1f6c7ef89cb1392500c0458c5f160e00be40d8435005705dc01392a120c20fe415a892500fa1094061801c80170bec0018b5716aa00b45a787d91392317c6f48af31396022c5838b8f00b216f4513802b02ee009c9508a45141a002c9fa8bdb0cc219b433784a10a5202e40f5802e80570bec5aa8b571e6e2d440198c1d0c6602d2005c2fb00062d543ec89cb195e00b45a78af300b21664506800b081a1fe416d902680170bec5aa87d91396246c4e48c5f1bd24fd45c78bdb08b646c425088bd111632bc82589d312fa27445e98ce50416182c3fb85370016088c69e80c101de165c248865926c6063c362400b86561962001c10b05f600b402c800b0056198c3ec89cb19ee32bc62080dd00c20474825818b07d2016c5a080031d3a1a5c3fc8021842e0b22001c43f136a0fa421987d91392352c4e88bd31396339433185990e0600841618875008a000a010c91b185e07e4010405b8fb2272c67b8c4113922e3c19d805b011b411c12b82fc80b70bec33187d91396246c67b8caf01ba412c0c58069128a10fc4da891711ba10cc49383e9011627445e9899d0b32016c74e8b6520fa1a5c24584bb042e123c3cc405b8cc61f644e5891b0b7a2c444e48b8f13a22f4c381805b086a21ec1cf84fd0aae0954062877b2046140202dc08d088a0e7c27e8255018a14040138177090a016a046c703184e198c0d6808d19a21dec7ec86c51ff6124427284db040a02e45f38425018603320c5c73f0c163b7208ec7d9139633dc0168c41023905de22c874b052504763ec89d117a6272462f89cb0cc633dc65780dd171e0cec235846680c3002c01586630fb2272c67b8caf01ba00b462089d312fa27245c78c5f13a22f4c67880590b322bf401c903900c21f340bb85bd023a488c3068ae90a861fec2008027148a2f6c250845b031622f48d8826b04421a642458597017206640f5c4250c520c3a0c5c7cd15a20fac12883a3092203142cb41778cc600e450a8cf7195e03747598aef1ef220940348a0908de4b1a030cafd005600b43ec89cb19ee31044e48d4b18be27445e98caf19e2198c005891b0672018408e92230c1a2ba42a187fb080204c601383f9094621ec188812188560c3a08ecafd0cc61f644e58cf7195e03744e48c5f13a22f4c7f9882480c3198c67b8caf01ba3acc5778f7908a500ae005802d16be321409080590b3200b457a80610b7a1f644e48c5f171e107c657927f14563c8c8258457011610bc4d783e923621f644e48c5f127a23544ce8cf70f920a9c01581eb0e6a383c5c480f308422132015ccaf24fe28ac791904b08ae10bc4d791b119ee230c472802b04b21f644e9897d13922e3c62f88910f9a1f2462d83a3018a04742cb8d3f1b26344434a81310fea2eda015c7d913a625f44e48c5f13a232fc3e4821d243248d46e69027233a07ac01587f51b25048602c8599005a2bd40308a2b0fb2272c4e48caf0116317c5c78f23209649fc584842f07d226bc19d891b0cc23e64332882d004e07ac0178631083e316a017cc1d0d7e1da405c84250e6200bc187406194564fa459c87db139627246788caf18be3de4791927f03b601943e687db139633946788f79195e49fc79183e910ea085c1b587c9087e26d44e48c5f03b6274c4be8cf7058601845c481eb0fea1d7a032cd4b18be34045c8400b85f600b402c859915f62d745b586630fb2272c4e889c919ee33944ce8bd318be2e3c01c9039001616f409087cd240e05dc1eb8bdb08b611c404891b1128a2374153818b0e06009c0328e7f0916165c06080c5176e13f42008435148a0fec05c82bb084a068e188830e80cb0bec3ec89c918be198c4e88bd3007240e45c787cd17b611c44d5845b2362243c44789cb19ee339490389d312fa28dc3a2806514aa14dc209836d01821e9c009849126c61964691818f8262205427e418b85f62dac5b1945d099e1244706417785f62d743ec89cb19ee339409087cd240e27445e989c918be40e43318039171e241c5878fdb08b6024445488dd29aa024c8848a2d02a70954052412185f62d743ec83611395002e17d8b6b0fb227445e989c918be40e433180391a962e3c4e58a37167e) (ReplayFast.packedGroup 6 0x19601f87db1392317c00782d7000602e403280d1016d019600782d7007e000c3ed80b91392034466a806515de3e847ef40658fb6272462f89d117a601946f480eb1eea0c9c7f985cf0b922cea032c9cb195e412c4e9897d1392352c62f89d1197e28ac9f48b1b16722d6456f81db225a3d9c05e83e9085e019450481bd10ea239432e85cb042613ec91a40eb95c2450c56c40d18e8e002c0bb8283018601f205cca1316122c0c569835115fd00fe00782d7007e2bf457a8ae900562bdc7d087d90cd63174ab6403f8b7a003c2cc803f16be28ec573946b0fb22c8c4e589d11392339465f8bd3171e00ac5b2866b1baa034419d8da3042648c426b80c5002500fe00782d7007e095c0c280db0fb227445e9802b00b33dd40f5403f81d600ac3ec89cb139200fc6578c5f064e1ccc82580d3113e1fdc6f4840d0c163fcc9fa88fc807f000c075802b139627444e48caf19ca32fc62f904b064e034c6f48ff327ea016423a8925082e00fc206820f10d20fa40bd91ab15c101664e48c5f139632bc0698de913a22f4c9fa8ff3092e0cec00185bd0b321f4c330867b0cfa246c10480b9116a124402c8e4715c1034e8258b5901033d9c19880d280d71afc21a876900d6020411e803f2126249420c83f881d7284c5848ad30fb2272c4e889c913a632bc65f8c5f12fa412c6f48aff04a23fcc9fa814d094210bc43485850c160bfc0fb40d58df61d1c6508347124902de0c282591fee07aa007c0030df60cdc0078afd01aa2bbc7ef8769016e3e8206ac00f15ea076457e8aeb0fae272c4e889c9195e241c4ce8bd318be2e3c6f493f51fe60244238845b11ba251445480d507ae00ac57b8fa10cd62164558817b09ae1434706870f0e7a4a2206acaf503b22ba477594b90876024c88487032336054a060c255055100be070817b085d003e19b80030df600bc0ab8185001e09643ed89d1139235cc62f8ff7102e07ac3b487470a6a1f04253858101420adc27f400f805e06140ab81f9066e000c37d833b01d610ec10884430882028401187d703d6094c4e589d10cd60fcc672899d17a61b1c96680d5012211c400780c111ba2514706836d059e4a22075c7d71392317c516881903d61da405bc67901631d1c0f0402f800600bc05884c7098a2494650812d020102c607587db1392000c01786fb0a6a03ec66a80f7086a098405b80b10b6619ec22c810081f71f6c4e48b8f13a22f4c1938b5f16ca2c8c5a0866b09ba06e419d91b3091e1b2c2ca859304aa21dc1a985290a7e3f2207bc3cd0df614d43ed89c9005e335421a93e5053e0d1c08080f708b216e2075c003005e0cdc37d802301d6131c26280fb00aa03f469b834513ba131449284c7254203f410483f900fa1184177412d9a6e03f60b980fc8203249495083370df60d144ee820907fa128c1fc8db507220b0207ec0c3033d03ee2f080fb0df634dc1ea834501f903ee08080c3240501863ed89cb19ca1acc35b8d37041e030c03040eb80061bec01780b70fa219ec33e841d041e08dc353820901d600b6061802c81d716e409680d906220cfc72540b78fb6272c6728caf00061acc35b8733041e1fdc30180618b72036469e40598ed6121a011c3370df619e43a3853500460d141a384c70652249495083d502de02dc1fc805508c20a62017c6fb03ce284c5848b1115fe016429a802f094e2c0caa3846280b30cec5098b0916222c2c57f92150cd61f5c60e804b08d605ec4e589c90c6632bc62f814b008b3d9c1f4402f8df619e43a3853500461ad41a28347098e083c1ea80fb066e409c20080c302e206ac194920308ee0c62016c45900f9008e33c87470045008618e81ec8007042c001804504b60bdc0f482450456037c1398059005a01840f880eb005e09b415e802113c2276c4c38c5f1712076c40b82170ee20cec7e38ead0942164c1b140218456091406f805904b603ac017826d07be0af413982c31e46412c1f4821d13de27b44c380211711087606f822b1e46091402c80eb005e09b41ef82732096034e06983e881d703ac06f406183d2017c122402d848a037c1398599045e00b41eb821d005e09b4003914313da32bc030402f805e1fdc301800a843b004410e802f93b6317c017421d81be1cfc3a0873507ae198c139904b07d2235419d8133055608744f789ed123e21d410b8886843b37a47e38474805b091406f81f1005a1dac0ba414b90223ff423a40d39fe60da440b88190c620a0202fc0ab01bd01162de800303d208ac02c8045045e0b24008826d057a034c00182450456037c1398059029627844ed89871d6e48645c4907304ea083c10b833b1d5a122c37a85bd0b32004c02f81ec8297000c115824501be0f7c1398f231efa412c0348603128a052c5c48983130e317c4cd833b0c863ab440b8bf70c621254286414b841e087413a86f503da097c12e831108d20c6c1e481790295034e00182450456037c13980590b3207c4069833d080e380c78289e1042e261c48f90730182122c00942c980b200ac00180590456011411781e9048a037c0f8808b11ee0b5c37a831d0ec90b0e17d82ea856f0bec807424185f6090215ac2fb0b7d0ab617d8e7a854f0beca5d428d85f636820d0c2fb034109fe17d82e884f70bec5f2427785f63dfa134c2fb1d51096617d93ec84af0beca10425385f6)) (q (ReplayFast.packedGroup 6 0x20659683cb167501d66b789cf10f602fc04f843100c101ce3be874700e901ae01d80030016011401f80598eba032c69b80c3039d00fe001800b0076011416b87db28d63c2c509803e808b1d5c4ec90ea8077000c00586ed0cee01643ed89cb1392274c6388caf171e352c4be803b16660a3457e82af0ffa1fec3fb8919081a25b45b28b110e661cec0be804514763b4c5a088311b160b7a022c22700c100ee00187db13a625f44e48c5f066e1bb433b805b008a21bc184860705960f2c399817d007618a40308b3b00be2bba030cd6f10f6006c0bc830f08d206a42a2811c808b1f6c4e58caf00c22ba4911804480c3272c6728c29007d016e3be874700ea0d2c8754059866e000c005867718460f543ed89cb00b22bf4157808b16221bb433b80fd00c101660c1800318461bb433b80c3001e01140b980cd039e11a41168396808b1f6c4e48c5f139632bc184803f15d22bdc7ed8b7f01c20cc409f403f9396022c02f8b0a801f1bb433b877d0161002e001800b001e0b5c01f824503d2093406f860704ea08bc022826d0022001c7218d5b13c2278c4ed895d1ba2268462f91af130237a47fb83010c66051c19d916a808b037c30381f104e61a2c02c89ed13e632bc48c897d1c861fec200840d008901660f887470cf2037c303868b0676016412d81fd011e394202cc02700b21064950811308461e0c0d1405980e600ac1978310807f003c00580030d1600fc5af8b3302ae28ec1468afd15ce51ac3ed8c6f139627444e98edd1bd631c465f8bd312fa0b74200896d008a2d940bd9231255a25bc21786750b56239492b403f8016003c03580030fb627445e9803f04ae07640c280db00b21f6c4e48c5f1bd207e45c789d117a632fc33c8747004e0cec1288d97188a16844c9843508ea1284238845b00b6238c49788950ed2486c1709213183a1b3409d869309f25494185403f8016003c03587db13a22f4c4e58caf18e233c4001868b0c0e0b2c6a487fb0802020401f8af515a206647ba862900562bda01fc9cb195e181c3fd840105ba31c46a489d312fa1a2c82580450d1600fa040c7db139632bc30387fb05960b744e48c5f13a625f46c9855118e235244e88bd3197e0b5c5698ddb15d23dd482588d30a764d8c2d185a90f9203a41b38e5d0b3501ae576818f14362cac56b87d9139627444e489d3195e32fc62f8b8f12fa412c6f48c1527ea31140a6899308ea0fa443488ab0c1609f476e9363026a077a007c00b001e07a412680df0c0e08bc122800300d602041368011000e19ac7218d5b13c2278c4ed89a118be1c443878de91fee0c0428486290c661284187831b067624fc0b9826922d601f4295850c81030cdc06f860704e61bec34586790e8e0cec040825b05ee07f41ed8817011f10d43b4805a81031d1c33c807308024a846978293041e153c35d4073804e00ac522842906220ca443d8783064101ae06f8607045e091400186fb03e20a1c19e8407011634944f089e3142e27b410789a101c63f6c6f4882f04da001c3358a2d22d610f4118400f8016000c345800f16be2ccc0ab8a3b051a2bf445987db1622272c4e489d318e232bc4ce8919171e25f415a87fb05ba10044b6804516ca19ac4b79231122224f433a858f04aa0e7c4c981bd088a023c3b78d74808b1c0c469853700ca1962007c00b008a1f6c4e48c5f001e21bc19b80030df61a2c03580b7079600fc577406b8fb6272c638830713a625f44e48d4b18be32bc3a3806b030a048412c80c91a36076c1cc815880d7181c3fd803b08020196314802a808b003c005804510dd016e01386d50e561ca40898243057610ac20c8072808b0cdc00186fb0d161f6c4e589d113922f4c62f805b03f206146f4806503d619ac7fb8a2d0c660112032c9d312fa272462f86790e8e009c0328629005611a418785452541019640b803b0ed2180c09b872a80b7274c4be89c918be27445e989cb195e31c419b8e430c0e352439985510ff6364c01d84010c5200ac01f8af715ea19ac516804585ea216201fc9cb195e390c30387fb05ba272462f89d312fa364c2a88c711a922464069805f1a92181c469853b26c64fd42d480e90b3500ae013830f084a10ac49283f480470f2c577400f801e008c57a8ae9227e2bda011c02303ce094c8944023816a284c585805f0fb5003e00580030e8e19e437d908a8017003c001824500460b5c0f8822f03d200ac12d82f7001609b400391430cd60e9c4f7400b8cf21d1c01f89ef04ce25a46e8922900161da40618112805707c4117824504e6037c015826d0022001c335805b13de27b46e88caf133a50647b380450aaa1c4202dc0df0b7a0914139859900c900fe3a38679102e01ac40d4023845e07a413980df007e0f5c011825b05ee03541368011000e450c33589ed195e3d9c02288d500b5008e01f83d7045e09cc06f85990b7a008c19d826d0022001c335806513de27b475b891f195e267482583311ece0114388870f00d2235424a9289116e03141d140658cd60cec6f48ff3145a052c220845b008a27844f188ed123e26848d8871102860b34206836a808b412c198804480bf272c4e48caf18be412c040403f83e2037c01f800702e900fe37d86790e8e14d41a28347098e017c1ea862901860b9a007c00f007e1f6c0328b5f16822b9c51d83511645) (q (ReplayFast.packedGroup 6 0x317c53889d319f227446b98cbf139632bc9118fdb1bd2128423a88a5111622f446b9019005e238c039804f243602ec125808b00ce102425f86571bd5022e0228225246901ce4e48b8f1396241c657901119be0d0c21d809307c6466c060405980c62b5201dc03900761f640018303017100ee01c87d900762c044e9897d1392317c4e88bd3139631c410f82cb1bd615440228003161237a41818ad31eea010c9fa8474807700e40018b090fb2272462f8de9007e2aec4e88cbf15fe00ec40c881b0eee18cc181847515a6238c028c04f04a2486a01dc03f00762aea01fc003078617843d2403b80062c243ec89c918be37a44e98cf913a232fc1818ad3009e00fc52c8251126500e60288039030a02d40ab80e50242198c1a187d91396272428d891a8073014401c8b5707062c1a01cc04500a200e45af8a3b16822c4433183430fb239c44e589c914c22ccc67b8caf120e246c5c78ae701ba16542c980f104aa21d428088bb11b23d746078b890e6600cc39f806b07d210043fd81892a7100e601c805100762ce459583cb0fb500ee01c87d91392317c4e88bd3139633dc3318caf00e500e6028805900721f6c4e48c5f007602069f4818680771f6c4e48c5f139632bc2ad89d117a60c8c01d405b800611642118493095a0e2a028c0510b7a016a034c0af04aa024a028c04500a21f6c4e589c913a631c46578c5f171e25f40348b4f16ae2c1c5138a7916524aac5388ff31bd20d0c04991090ed61fec0a28763013901a63ed89c9171e27445e989cb195e33dc028808116be2ccc51d8b110cc6453c911818b0686037403483e9011a246c4db82010ce902063ed89d312fa27245c78c5f139632bc028808b16122cac2ad860724463fcc0c58d9306860202045c7db1392317c4e88bd3139632bc67b80510cc601ce19180dd007601143ec89d312fa272462f89d117a6272c6578c7116122c0410f8b072072390c6f48deb1efa010c2a8847480a316f402d805100b31f644e58cf7188227245c789d117a632bc039805916be3bec5738ef90cc60d0c0c5922322e638b45de842f00eb159c41f40598fb2272c67b8c4113922e3c62f89d117a601645a7806315b90166657855b00b2061c0c592231fb60d0c2d0863111f90166657805880e7000c3ec89cb19ee31044e9897d19f2272462f89d117a62c245888ad3160e4d0c099825122e6062c7f98de92756228c23a8769030618344a48be71bd6090c200818d032238dca048abb079e0b4202dc1f9030a02d40ab80e50422198c1a181330fb2272c4e4890718be2e3c40c8ceb145a3f6c04991090122116c0c0870111ba22a469f803d24a62192028c03900060f0413585bd0fb2272c4e889c917a60144006ccf7188232bc0198f990a8600341e98b56801b011465787f90812102c62f8cf70b32016c34a869714aa0ce469f83bb07d23ab400688b880a3000c02287d9139633dc6208907195e27241e0826b0b321c0c0288b5f1df6198c1a1818b244603747568457086610fc1f491b1117e23741108c0f0d321ccc69f806b11721004063953880a31c0c3ec89cb19ee31044e48b8f18be241c6578051169e29c46f48fdb0686024c884843b094209548cd88a511ae0292028c0030e061f644e48b8f18be272c657855b00e6100420580510fa60ce403a818703163f6c31880818b42316a03ac7d9139632bc2ad89c9171e317c4e88bd317b62092039c7d9139632bc2ad89c9171e317c4e88bd31bd61fe429e9223007610fc0c389b50c620d0c2d0877916fd01c60018103273e030c22c83aa80732c245098b11160e198c3ec89cb13a2272467b8caf17a6317c06e80391fe6228c0c1860d1bd6150c2008be700d7000c1e08051066e1f4c8348e370652109470e8355271d017e22c831108c9016e0018caf19ee4cdc5ac8b6501ba00ea02cc55b007501161ac8002807f282423640199a92286a001c019000500ee65792231fb62092001c10b0005008e5ac8a2f16762c7457083510fb9008637684f30dd1003e33594f5001732bc4ce87f709a21c3a001c02301be003c126860703d20914001800b0dda19dc01082d703e201cc03a801104b60bdc721858d205e27844ed89e512ba25a462f897d143a379468081db1f7e0e52010c0df049a181c122827300061bb433b868b00b6004472189e113ca257475b897d0042018412d833b09cd008612280df00061bb40f88d25041e0082007c003004607a4005800f05ae011402c81f0801f000c611824501be19dc19b83d5001e030c01d82f70156073c0f8403b8006308c33b83d501861bb401d4023804607640ab81f90006002c3768677007e063c3ed89cb1392317c6a5805f05ae02d4039807503d6048412c82a70192252c0ed8d01092e0cec6c581190ffe140202fc7db1392352c5c78c5f1396063c0ab81f90dda19dc02d81eb00be02d420f833b00c2048415380c90ffe01c46c5848880c32ab4188806080bf272462f8fdb00623594090403f8046055c00580030fb6272462f803f05ae011402c80b4807f000c61186ed0cee0cdc1ea800f018600ec0908d65039e02d201dcd6f155a0c44282801a8047000c005803b007e01cc03586ed0cee1f6c4e58caf00ea008c599828d15fa2d947698bbb0ff61fdc39d835d05ba029c48d40238fb6017c0118aec80bf1f6c040830900bd) (ReplayFast.packedGroup 6 0x1c43eb8bff139627444e48bd318be0154006803d20d23f44021405d8c620ae2021c0031c6e10943e883372112017439489df03660c5c3a581a10f5a0a6201ec003052e116404b8464807300cc91185430ff20a3430395730c1610247ed8a1b0139008e0018045002e2c245098b11066a0c0c1da8b0715762bfc33187d7009604cc4e589c913a6066c67b8c71195e317c4be807100723fcc580821f06e21c0c23a8042802f042c00b8023011202340f58157016a08441a181f9015e025406d818f0fb2272c4e4890718be2e3c6758b7f0b422f6c049910908b6128412488a90d2600f43868eac811f09646bc4089802e055c05a802301420844044815701ca1f644e48c5f19d6206440d8b8f139626740fc82591fb6346c03a81eb04fe52943b984b5095611c4250894501e60a941af85288113005c3ec89c9171e317c4e5890702ae02d401186bd1fb608441a18b7f011e442467585a10e0e0e9401e4021800616e42da86af098a086200bc003014e008c04486ed1d0a02ac3ed89cb195e005c01087f6802f000c053802301121bb474280ab0fb627245c78c5f1396241c638808d0cee1ccc35980a9094e08349f180690e7a1cec05b8deb002e10ec8848b7f20de102c6758773037e23f200bc0451602005c58140b780061bb474280ab011a02dc10f40ab815e1bb433b883d01560e6a018c4351036543a010c6030112008c4e48b8f18be0a3410f809322122dfc83782470ed218a40df8031004102a600186ed0cee1acca3f8e85015e35bc97289cf02ca36bc05483fe816f0a34ab987f508762dfc1a1946c815f000c37683850c4208e41488f0d1a6d02ae2028262814f008c04480958006308c99386ed00a601f408285e902c219dc06185b9009a16d426283c31c6e05c413080d70ba24b92046c6ed00a61d5c54883488113042c011808d012a1f644e58caf19ee00e404480330fb2272c65787f90812102c67b89fb1392317c14692ab014e09da04ac0af012a023401987dd139633dc4fd8caf113e3b7401c8195081202ac5ab8b651682356483e8b89197214e410a83d08157023401980ab1db902c6001810322a650242dc9211005102566e78003078202bc04680330046150c3fc860308020254360810328120d542dc8e372422067c24c802906360a140b68dec815f373c001808d0066150c3fc8603032a4e7c04a87d9139633dc01c80ab16ae2c8c6ac8b65159e41f45c486650686129c29c84ab123616e438e80d9018a4d92055c409011a00cc3ec89cb19ee27ec4e48b8f18be065401186bd011e02ac53c8ff30ee21dcc305820a815710243ec89c918be272c67b8195014f199452a80a59fb602760af83e8807300cc4fd85430ff206545858b070cca295401c409580060154046802307821bd419b93b50536091c10787db1396272467b8b8f0f4602340498b0b17122c1a046c10b0e06008c04e80a5014e02343998be7012a060c3ee89cb18e201a44e98cf91392352c5c78caf19ee1fe40558b1116ae2ccc5918ae7159e2d0420483811bc2013c91f81b5038502ae3ee89c91a962e3c62f80230d7a023c1b2408d8006027401180a5014e1f744e58c710efa042c33f87030e521cac1218423276238dc993808d071a036408480ab0fba27245c78c5f139631c401186bd06f218a42348603011e2fd2055c50f1abd029e04e8023014a19fc15787db139632bc4d887330fee180c3ed89c9171e317c0118357043d0296001877d013e018c5f381050186454c0aa4063800619fc031872b04864ec471b947d020a0acc04c409f80061df433f809b0561027603a8022812b454c001408f8686075a046c003264e0f0c1c780f501fe0aca045c0030efa19fc37a8aad05463d9431193711c6e3cec22f80ce80eb000c3be867f20d21b941db8623084a1bd41018bf880c719fc03d8459034d014e00186771d0d008e08580228073011458380dd10e500be03180028047000c0118157016a061401c83032342036a011c00300462c445af80390d160c0c573808b166609441a18a3b051a1f646cb8deb1dba27444e984370872102c2048bd312fa00bc46985370a7619646b08053148100be3ec89d117a600bc24e80752831022e001830316be2b9c128834314761f646cb89c9086e10e45c78d4b012a022c5a0811910e22982045cb5f15ce1f644e88d73197e094401f8acf16460b94352804f05a634244344069860e286a01dc7d3084a38da01ac0031a6e29341a387d10cfa045430b85b90d523032011c003006a1f644e48c5f00720c0c01d8b7f0ed202043b5802300c719e43a382431371016620483e902be234a01ac0590fb227245c78c5f139632bc01d806314562cac0c392231fb60b2c318834316fe168423a896f0069018e001803900760c0c3ec89d319f201a400087d91392317c5388b8f139632bc911806280d300ec2de812f00d101ce21290b280d31f644e48c5f1fb627245c78c5f139610ec1be4067800601ec33c84232a1242cc18880250ac6369c18d404180064c9c03e811d0476000c020838e80c73f6c6f484a1114a235c017806300e501663ec89c918be00ec02c8fdb139632bc9118b8f120e061c318834308762dfc2d0919b006a05ec62d4059807200ec001803f0fb2274c67c80010b3227245c78c5f139616f4345830300d2016402287d91392)))) (q (q (ReplayFast.packedGroup 6 0x21ca01ac003001a519c1e1841510de00ec01a87db03f2055c07282ad1396272467b8c7118be00247f9801903d60fcc8398e3104821ce40a5820f07d20e3c304806e8077000c19b8415194e112c41e951e806b003443787db139631c400d80330595006e001800d082a009c00c8b81138210d40328d788033000c20a834d02610036085800c802f000c1ba934d1cd900360068017066a00d43eb8b7d1392317c1d988ae801b000c00680af002e0ea402c83370dea00d401e801b00aa0984199829b005200643038dc50a861fdc39989b08053000c014845903a500a6001829700fa0dfc06185b4803700d400680af007a0cdc00b83a9007609e40298033008e006c3b488f51ae210d476284011b8a0fc200dc049001a02bc01d8017075200d413c8053007a00cc023801b0aa6151c17680790052000c024800d015e00ec00b83a9006a09e4029803d0066011c00d85530a8e0cdc37a854d00b238dc07a804d27860072026c00302b611cca2c4047808e2d5a00dc049066e003437a87c10a92152c02689fd002e0ea402c8035007609e40298079015e006c0f1808100531a04001803d0066005c1d48029094a134c13d8dc50a864ce49554081800603d408f815a80371bd400d864904be1ea49ae885706290126001800d015e00d400b83a9007609e402980590dea4c9c040820501de0eac08e8235066603d40f6814f0d02097c264845503fe0122040c003264e0cdc3e0858b014648f41638d4303ca54b403e405380060cdc37a89b117ce03fc0f287f102b60e845ce403b800600d400680170752016419b86f5013600e43e0803b11e900f60ab8211011d00ee01d8003007a130422c8288807b000c0818e37023e00f201dc00303c6040c99383ab1d8a073406181aa8073000c08180390756162c0f2923d0fe100e6001854b0a920a2201ac003002e00d484d800d00721bb4029803f0f3a3ccc3ad80a88073000c00b8035010a426c00683a9024a2df419a80810fae272c4e490f1195e317c31480390efa00ec04640818006005c04280570752426c0928335020617849cf939b22a603e40ae8603242253bc47a810f211a2ad41238080810b0ecc06d40818a862784034ceb71e3500d600b8035001a0ea402c83370dea01549da8d050536019c12781bb00360a8479d81411039019e001806900ce0dec6d881d1038a350a033c00301360cdc37a8297009a019c00d86db0dbe3cec260844f094901a600186f500d21f4471b837b1ade13bc00d85dd108207246a140698006026c19b86f5052e019c36f831280cf000c02686230f8202642a594570b7101363c385890f8100d601a800c808f2d9428794a4806b000c37a8017075201640238035009a1f4471b8aad09de04f400d40478246011c74688f520bd013600b83a9009a0166001825d1b3d013600183370dea00d400b83a9009a23d400d862320b20e8412f80f505e60e2411a845d058a38ea026c04d09de04f2026c00301ea00f622f80d6806b1bd43c384f1085229d2011c0db077a06b2006c017001a008c012c3b50359008e001800d02ae02d40c28017014208441d980db06060394331812f02ae07e43eb804b139627246bc8c5f171e0964316863300e202140c74019876a2afa006c00d004a008c345801721361f5c4e58caf13a625f45be812f066a272462f8fdb244602045388de90b36065c5bf87690752008401780188043000c0818c1b047600b40018021009a109c01a4023802e2df4011909a804b000c0068303004a1f5c4e589d119ee32bc5e98023164631045af8b1116822d5c26e92230686198c36592cd01ba391412a83d08047008c3eb4025802e02741da8aba8047272462f80811bd2274c4be89cb120e32bc67b812f1882008c9118a711fb6166c0cb859d06860afa011c0172a8e2c0c57f8d7907263f2200cc9cb18e201a44e48c5f195e488c7ed80190c5a548c02c40199392317c37788170c0e049a006c017001a2df4006801721361f5c4e58c71075232bc05580190046488c012868b1392317c7ed90f10c5200f403387f700b21ceca6f4067aae6181c2168ad680b31fdc02c87fa80bb000c7998077008100f6001801721360ea43a3867900ce010499391e90466025c70e4025801a005c84d87d7139633dc62083a9195e02ac4e48c5f025e008c91180a721e218a401c803d0ed2009201eca7900ba2062012c003007a0224012868709ea02342ea85dd0846048c0a4932729e60e3c399820f1c86046a044c09701120232055c00300ae00fc2f0934b2736454c083860308b248447b9807d0a8633444ef400d8006008c00b8303001a02763eb8bff139627444e48bd318be0ed47ed8caf24462b1c5038ac51bd205a2006c00306061f5c4e48c5f139632bc00680230072000c011800d025e0c0c3eb89cb195e488c04e80a7808a33dc6208caf18e22d7c5ab828d0a1e2ccc33180dd080616a49c181ca813b000c18187d7139633dc62089c918be32bc006802321e218a4318809d014e1da453c82b91031029e0018687004a00f404684f5084617542ee932702920f9204ec003012e0c3c18d860304d206743fd8be7080242cc3e8868501ea516204bc425151a06c2046c30f0636067484640898d0a23c40d8403d814610a4215830f093e09a40ce8be726790036001830304d6008c2de80170752) (ReplayFast.packedGroup 6 0x9b47ba8dd113de0004006800904562784791899f045e198c1368011000e150c161860d0089006e0008017016a1664037807b045e08ac33181e900a6036406780c50102083c22c817701d201fc1368011000e1384059801b012e18a421a887b10360b542ab842913de096c4c3828b03e9005e000822f03d207c40c9801700020024006824d0c0e10ec115866304ce0a540d7804b03aa398411481330e821644205842f086612844468ff313de27cc4ae897d0b522a7403c401d800200241158f2300020024006822b2442156c1f440178002064c0f8822b03d208bc00b827504a2007411f801f04b60bdc6b2817f13de3adc6e88f1b0b86347a00fc0010012023c02681f10bc202ac02b815d13c2043c034401d80020024006822b0266094421d83b1131230c447b8eb70eea33dc65789ef22e63c8c9118fdb11f9005e004800d0002064c0f8822b03d208bc135801704b60bdc6b289f902fe27bc4f685951d6e32bc791855b24460fa421f84db120609540498f1b022e021a00bc00100120034135859903d207c421d822f0456198c2de801704da00440038a2d1ab602fc4f6401780e2015402980170192028c212804319a21e0c218805f061e029c90081cd012d005e000805303e208ac062845908461d2c00e806b00b6058c200898318923f4a006c00104e5002606f80018216002400f8001001200340508157002e2e1c11140018002002400680350142426a000c0090002007e006807b1329006e22c844f0635005605e80eb019a01942dc40018036002400680a10fb200ec00a803513a633e400089d117a632fc00f8b5f15ce2d94172804f04a24ab40bd81fb04e20be490d401f806a1f644e98cf90002002400680a11392317c4e88cbf003e2b7c5ac804f02f60fcc7f98271029625bc1f4889f03f6218a00fc00d001202843ec89c918be274465f83d71bd24fd47f98475012211c447188dd128a01444e48c5f13a22f4c4e5899d15c212c477f866b10b22ac4314800b09ae1cf40e3401b801200f40064017801a0284024401593a22f4c01a8acf158e142c56440098216005c072801b031e007c0f58015139633dc71889d312fa272462f8c710046055c01a81ad03f2003401280091fe60fcc0a589490056036c10d83e90c12077407381b6805701bc03d86f500a6018402c8681013a08240794023802e061400f81eb02ae094c00d80e5006a00943ee89cb13a233dc5e9935f0446091c0298337271e083c120401f802e006c0c780e5002a011c4e4401b803e005c00d810b02ae094c0c280e5006a00ac06d802329d900ae006806f002e006c085815704a600d403d805301b2031404084590132113c18d8629004a307200dc00d00fa00c200bc10b0036005c00fc00d000701ec05e800301ae1a04104802c802f042c0158017006a426c3ee89d117a6007c3ee89cb19ee31046578f99006600341eb8edd06ea037452a8195016d00c603d806f017a03c49d880f4805700340138035015a005c037802b011218a484d84350fb235e44e48ae716be2b3c5a08b8f04a2020a00bc10b002e003443780311f3200cc00683d70fae0dd44e58cf7195e267462085430c22183c05d4031802e03043eb89c918be352c006803500de009c01580890c5200c2060c0ad0066005c6e3800d0c0e21ba05dc0b701ba0b3c5a78b5716a2500c4c040ad8032003200bc10b01820034037805301b202ec03f807b018a02b47cc800d00f61164227831b0c521f5c00b89c9169e2d5c4658b508183003406c80cf01da02ea05fccaf0ff2065467b869701ba295405f8457236207bc48d40bb8182038a056c03300fb003403d81770189019622c80c3015a019403e402d817600b40d240f58d0e07ca022c04504dd000e2ac800281e713ac00140f182ce000a03fc07f000503be092800281db054400140b38166000a075c129000503a60e9800281c7081c00140e1808a066206cc10d0005035ea77800281ab263c00140d38da6000a068c3030005033e1f08002819b045400140cb8f3a000a04cc0990005032671b8002818f1b04001409b8136000a062c297000503061ec8002817f01141dd40bda05a000a05dc3b9000502e61998002816f011443940b5a8ce000a056c3ef000502a69248002814f4c9c00140a3a0d2000a050cfe9000502766a38002812f350c001408f8206000a046c0ff000502265c08002810f01141df4085871e000a040c389000501ee1a6800280f30114076406f882a000a032c23b0005014e1e08002809b0f0c001404980060d3433c8265025626fa01ecf27000500d60018035001a10541a68ce9078637741c4807b070e02b43e9403b93a22f4c5918ad516363dd458e4035806a00ec0428003001a021ca33801a8077000c006946707861054097886f007600f40fc815701ca0ab43eb89cb1392274c67b8c7118be25f402381eb20e6090439c8e31041e0e3c06c85a90c12193c1f488ad17c63fcc688814a807b000c00694670076006e00d87d6806b000c0069467078600d4043803d01b603940c782ad0fb6272c4e48cf718e2000c050818f001a105402381eb048238c4107838f01b2301c2d4858f0b22182438e4047801a0064004403d8006003404394670fba006e4e58caf18e233dc00683d700360114019854307e227ec9558f6f032a55cc33280dd1c8a)) (q (ReplayFast.packedGroup 5 0x3c37580d30dc5003e003877d009a03bc10187310e56108c5f3874d014e023499780848017002400085bd00060934303810b03d2001c13581390116390c13682bd005627844ed89e503e2064c75b8c5f12fa10ec5bf8ec71fe6364c40885911202021c2a04003800e0254085800b0006001a005c001002209d40f881e9001608fc1d8800f1c26096a007c001001200342de800b047e09d41d881f10876064c1158599000e003c03a826d057a099c0ea801513c2261c75b891f20e63934346848b0222004a00ac009076210ec2ad9223002a27bc4c38eb7123e2e248398e4d0916106a00ac00d0149004600580070dea014c19b805900aa34149da80b90536019c13080288017042c0008009001602d40f881e90876003c008825b05ee359440189ed080232bc3fb8603016100460478007009a02d42f080f9003e015c0ae80d711ea091c55a400f8002001c399828f0efa018a005c001000e027c15e80010012001c04f801104da026c0f4804d016a0cdc37a81f1087601c412d82f70072359440187c113da10043b488f5018e3b14265800a800f042c000800f002a005c0f4822f01a209d4003801b04da0004335825b049a1634128826709ba329434f83992549006e00d803d002d001e000801b002e07a401e8006802b005c00a801b8002003c12d8021049a1634117801b04da07a40f881932191008600081e90036001c00b80d104ea07c4117819308760944618800107520ec4010823e8037000400d8769002e034413a81f1001e096c0f4822f04ce13747bb401b805e005a007c001001e07a4117801b00de00641368011000e19ac000800900f609343038e431ab6278c21a89a126e5006e000801701a209d40f4822f03e2006c0b5826c80370004004800d03e2003c126801701a209d434581e9045e1c0c33c87470326094421d802316fe30c44f683a9076232bc483823f2442466c72188d30a56010400d8077011a032405480728047005c3b4802e8037013402e400f8002005c01f823f0002002400b80d104ea07a4117801b007a09b400880070cd6003c6ad87f7086a278c06a89a11e05003e004800d0cd60f5c306860b001e27b4657899d0ff21c4416780b6801f00247fb8629001d006e0048001002e034413a83b1045e09440f481f1032610ec8548c3111ee23ec75b87750eee32bc4838cbf13de466c7ed886905fe099a00bc00d0002002411581e9045e005c00d824d0c0e008c4f68793195e096c00c8542804700040378023004e006404488e904b5008e000800900f608bc1368011000e150c51689e3086a26841fb829d1301006e000801703d208bc00d82750062) (q (ReplayFast.packedGroup 3 0x2c376867703d2003c12d82f70b1a20d40708e2312ce25e44ae81db1a02476c7d6806d17260012007c007001602bc37680cb1329002e0008009001a042c0f48003049a181c14a800b04b60bdc747895d01c1002e0008009001a000c005824f047e093413382950c0e042c0f4822b001e09d41d883e704da00640f88193087600dc85a898312b2276c83a919f003a163c2c8821509b5003e00480010016015400182950456093400386f500a60cdc09c808b0536390c15e820f19d9002e00080090006093414a8607021607a4097800b0382096a005c009000201340978003052a08ac1268007001603bc1f3826d0efa) (ReplayFast.packedGroup 0 0x42c000800d0012000c1268607000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457811 : (runProg 6 (evenMask 217) (s2457811,get4 s2457811 0) p2457811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h56 h58 h59 h61 h64 h91 h96 h100 h105 h112 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457811 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3198,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z828 65),Z3900,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z286 7),Z3386,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3980,Z979,Z979⟩,(R u96 Z1638 96),(R u121 Z2528 121)⟩,⟨⟨Z460,Z3581,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4079,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1821 u44 44),(R Z2697 u100 100)⟩,⟨⟨(R Z630 u69 69),Z3773,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1307,Z2011,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3245,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3920,Z866,Z866⟩,Z1514,Z2374⟩,⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1017,Z4002,Z1017,Z1017⟩,(R u65 Z1682 65),Z2570⟩,⟨⟨Z504,Z3629,Z504,Z504⟩,⟨Z1158,(R Z4111 u100 100),Z1158,Z1158⟩,Z1895,Z2738⟩,⟨⟨(R u70 Z673 70),Z3806,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1345 27) u59 59),Z2135,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z3303 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3940,Z895,Z895⟩,(R u27 Z1552 27),Z2424⟩,⟨⟨(R u1 Z377 1),Z3495,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4022,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2607⟩,⟨⟨(R Z553 u44 44),Z3666,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1226 57),Z4131,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2771⟩,⟨⟨(R u7 Z706 7),Z3839,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1412 96),Z2183,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3333,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3960,Z937,Z937⟩,(R u96 Z1620 96),Z2488⟩,⟨⟨Z428,Z3536,Z428,Z428⟩,⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,(R Z2641 u123 123)⟩,⟨⟨Z579,Z3713,Z579,Z579⟩,⟨Z1280,Z4159,Z1280,Z1280⟩,(R u7 Z1973 7),(R u120 Z2794 120)⟩,⟨⟨(R u96 Z768 96),Z3876,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1453 u61 61),Z2253,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3206 u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z835 65),Z3904,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,(R u48 Z2342 48)⟩,⟨⟨(R u7 Z294 7),Z3412,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z3984,Z986,Z986⟩,(R u1 Z1647 1),Z2537⟩,⟨⟨Z469,Z3593,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2707⟩,⟨⟨(R u6 Z642 6),Z3780,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1318 u122 122),(R u120 Z2040 120),(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z35,(R (R Z3259 u123 123) u125 125),Z35,Z35⟩,⟨Z872,Z3926,Z872,Z872⟩,(R u96 Z1520 96),Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z4006,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,Z2577⟩,⟨⟨(R Z524 u91 91),Z3641,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1193 120),Z4116,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1903 u69 69),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3816,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,(R (R Z2143 u44 44) u58 58),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3944,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1563 96),(R Z2430 u112 112)⟩,⟨⟨Z391,Z3508,Z391,Z391⟩,⟨Z1057,Z4027,Z1057,Z1057⟩,(R Z1741 u100 100),(R Z2617 u52 52)⟩,⟨⟨Z557,Z3689,Z557,Z557⟩,⟨(R u57 Z1234 57),(R Z4137 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z721 71),Z3858,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R (R Z2194 u44 44) u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u91 91),Z3966,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1624 96),(R u57 Z2497 57)⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1772,(R Z2645 u123 123)⟩,⟨⟨Z607,Z3719,Z607,Z607⟩,⟨Z1290,Z4166,Z1290,Z1290⟩,(R u7 Z1978 7),Z2806⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,Z1459,(R (R Z2271 u100 100) u112 112),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3210 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z846,Z3908,Z846,Z846⟩,(R Z1502 u32 32),Z2348⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3424,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,(R Z3992 u100 100),Z998,Z998⟩,(R u1 Z1655 1),Z2551⟩,⟨⟨(R u27 Z477 27),Z3606,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3786,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1327 27),(R u57 Z2074 57),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3930,Z878,Z878⟩,Z1526,(R u48 Z2390 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3477,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4012,Z1035,Z1035⟩,Z1701,Z2586⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,⟨(R u96 Z1200 96),Z4121,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1915 6),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3821,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1383 27),Z2161,(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z162,Z3322,Z162,Z162⟩,⟨(R u27 Z907 27),Z3948,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1575,(R u48 Z2437 48)⟩,⟨⟨(R u65 Z405 65),Z3514,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1745 u100 100),Z2621⟩,⟨⟨Z566,Z3699,Z566,Z566⟩,⟨(R u121 Z1252 121),Z4148,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1950 70),Z2785⟩,⟨⟨(R u71 Z729 71),Z3862,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1420 96),Z2205,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3373,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z959,Z3970,Z959,Z959⟩,(R u96 Z1628 96),(R u57 Z2505 57)⟩,⟨⟨Z446,Z3569,Z446,Z446⟩,⟨(R u70 Z1103 70),(R Z4054 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,Z2677⟩,⟨⟨Z613,Z3742,Z613,Z613⟩,(R Z1294 u58 58),(R u71 Z1994 71),Z2820⟩,⟨⟨(R u1 Z802 1),Z3884,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1466,Z2304,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,(R Z3916 u100 100),Z856,Z856⟩,(R u96 Z1510 96),Z2362⟩,⟨⟨(R u71 Z308 71),Z3433,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z3996,Z1002,Z1002⟩,(R u65 Z1670 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u27 Z490 27),Z3613,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1152 71),(R Z4106 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2727⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1334 27),Z2117,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z3295 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3936,Z886,Z886⟩,(R u27 Z1546 27),Z2419⟩,⟨⟨Z368,Z3486,Z368,Z368⟩,⟨Z1043,Z4016,Z1043,Z1043⟩,Z1710,(R Z2592 u122 122)⟩,⟨⟨Z538,Z3658,Z538,Z538⟩,⟨Z1216,Z4126,Z1216,Z1216⟩,(R u6 Z1923 6),Z2760⟩,⟨⟨(R u7 Z700 7),Z3830,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,(R (R Z2168 u105 105) u122 122),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3326,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,(R Z3956 u100 100),Z921,Z921⟩,(R u96 Z1615 96),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z421,Z3521,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4038,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2632⟩,⟨⟨Z575,Z3707,Z575,Z575⟩,⟨Z1269,Z4153,Z1269,Z1269⟩,(R u7 Z1965 7),(R u120 Z2790 120)⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1430,(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z3976,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1634 96),(R u121 Z2519 121)⟩,⟨⟨Z453,Z3575,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4060,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1803,(R u120 Z2684 120)⟩,⟨⟨Z622,Z3759,Z622,Z622⟩,Z1298,(R u71 Z2002 71),(R Z2829 u56 56)⟩,⟨⟨Z814,Z3896,Z814,Z814⟩,(R Z1477 u125 125),(R (R Z2323 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3200,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3901,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2329⟩,⟨⟨(R u7 Z287 7),Z3388,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z3981,Z980,Z980⟩,(R u96 Z1639 96),(R u121 Z2529 121)⟩,⟨⟨Z463,Z3586,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4080,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1823 u44 44) u52 52),Z2700⟩,⟨⟨Z633,Z3775,Z633,Z633⟩,Z1309,(R u48 Z2016 48),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,(R Z3921 u45 45),Z868,Z868⟩,Z1516,(R Z2377 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z4003,Z1019,Z1019⟩,(R u65 Z1685 65),Z2571⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,⟨Z1163,(R Z4112 u100 100),Z1163,Z1163⟩,(R Z1900 u69 69),Z2739⟩,⟨⟨(R u70 Z674 70),Z3810,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2138 u44 44) u58 58),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 (R u96 Z3305 96) 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3941,Z896,Z896⟩,(R u27 Z1553 27),Z2425⟩,⟨⟨(R u1 Z379 1),Z3500,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),(R Z4023 u45 45),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2613⟩,⟨⟨Z554,Z3668,Z554,Z554⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4133 u45 45),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1938 70),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3840,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1413 96),Z2185,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u91 91),(R Z3961 u45 45),(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1621 96),(R u57 Z2490 57)⟩,⟨⟨Z431,Z3545,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4045,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,(R Z2642 u123 123)⟩,⟨⟨Z580,Z3715,Z580,Z580⟩,⟨Z1281,Z4160,Z1281,Z1281⟩,(R u7 Z1974 7),Z2796⟩,⟨⟨(R u96 Z771 96),Z3877,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1454 u61 61),Z2259,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3207 u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z837 65),Z3905,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1491,(R u48 Z2343 48)⟩,⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z3987,Z988,Z988⟩,(R u1 Z1649 1),Z2541⟩,⟨⟨Z472,Z3596,Z472,Z472⟩,⟨Z1132,Z4085,Z1132,Z1132⟩,Z1855,Z2710⟩,⟨⟨(R u6 Z644 6),Z3782,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1319 u122 122),(R (R Z2059 u100 100) u112 112),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3927,Z873,Z873⟩,(R u96 Z1522 96),(R u48 Z2387 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z4009,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1696,Z2579⟩,⟨⟨(R Z525 u91 91),Z3642,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u96 Z1194 96),Z4117,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1905,(R Z2748 u125 125)⟩,⟨⟨Z682,Z3817,Z682,Z682⟩,(R u27 Z1377 27),Z2154,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3945,Z902,Z902⟩,(R u96 Z1564 96),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3509,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4029,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u100 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z560,Z3690,Z560,Z560⟩,⟨(R u57 Z1235 57),(R Z4138 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z723 71),Z3859,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R (R Z2195 u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3967,Z951,Z951⟩,(R u96 Z1625 96),(R u57 Z2499 57)⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨(R u70 Z1099 70),(R Z4051 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,(R Z2646 u123 123)⟩,⟨⟨Z609,Z3721,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4167,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),Z2817⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,(R Z2272 u112 112),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3911,Z847,Z847⟩,(R Z1505 u32 32),(R Z2354 u45 45)⟩,⟨⟨(R u71 Z301 71),Z3425,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z3993,Z999,Z999⟩,(R u1 Z1656 1),Z2560⟩,⟨⟨(R u27 Z480 27),Z3608,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),(R Z4102 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3787,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1328 27),(R u57 Z2078 57),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3291,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3933,Z880,Z880⟩,Z1532,(R u48 Z2392 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3479,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4013,Z1037,Z1037⟩,Z1704,(R Z2588 u122 122)⟩,⟨⟨Z529,Z3653,Z529,Z529⟩,⟨(R u120 Z1202 120),Z4122,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1918 6),Z2753⟩,⟨⟨(R u7 Z694 7),Z3823,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1384 27),(R (R Z2164 u105 105) u122 122),(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨(R u27 Z909 27),Z3951,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1576,(R u48 Z2439 48)⟩,⟨⟨(R u65 Z408 65),Z3515,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z4034,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2623⟩,⟨⟨Z569,Z3701,Z569,Z569⟩,⟨(R u121 Z1260 121),Z4150,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1951 70),Z2786⟩,⟨⟨(R u71 Z730 71),Z3863,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,Z2214,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3375,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z965,Z3973,Z965,Z965⟩,(R u96 Z1629 96),(R u57 Z2506 57)⟩,⟨⟨Z448,Z3570,Z448,Z448⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,(R Z1794 u100 100),(R u120 Z2678 120)⟩,⟨⟨Z616,Z3746,Z616,Z616⟩,(R Z1295 u58 58),(R u71 Z1997 71),Z2821⟩,⟨⟨(R u1 Z804 1),Z3885,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2306,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3917,Z858,Z858⟩,(R u96 Z1511 96),Z2363⟩,⟨⟨(R u71 Z309 71),Z3434,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,(R Z3997 u45 45),Z1003,Z1003⟩,(R u65 Z1673 65),(R Z2566 u58 58)⟩,⟨⟨(R u27 Z493 27),Z3620,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1153 71),(R Z4107 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,Z2730⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1336 27),Z2122,Z2850⟩⟩,⟨⟨⟨Z88,(R u96 Z3297 96),Z88,Z88⟩,⟨Z889,Z3937,Z889,Z889⟩,(R u27 Z1547 27),Z2420⟩,⟨⟨(R u1 Z370 1),Z3488,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4018,Z1045,Z1045⟩,Z1715,(R Z2593 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3660,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4127,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1924 6),Z2761⟩,⟨⟨(R u7 Z701 7),Z3833,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1391,(R Z2169 u122 122),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3957,Z925,Z925⟩,(R u96 Z1616 96),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z424,Z3522,Z424,Z424⟩,⟨(R u6 Z1076 6),(R Z4039 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,Z2633⟩,⟨⟨Z576,Z3708,Z576,Z576⟩,⟨Z1274,Z4155,Z1274,Z1274⟩,(R u7 Z1967 7),(R u120 Z2791 120)⟩,⟨⟨(R u48 Z746 48),Z3873,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1450 u61 61),(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z3977,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1635 96),(R u121 Z2522 121)⟩,⟨⟨Z454,Z3577,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4061,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1806,(R u120 Z2686 120)⟩,⟨⟨Z625,Z3760,Z625,Z625⟩,Z1300,(R u71 Z2003 71),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1478 u125 125),(R (R Z2325 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3204,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z832 65),Z3902,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,(R u48 Z2340 48)⟩,⟨⟨(R u7 Z292 7),Z3390,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,Z3982,Z981,Z981⟩,Z1640,(R u121 Z2531 121)⟩,⟨⟨Z466,Z3589,Z466,Z466⟩,⟨(R u7 Z1127 7),(R Z4081 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1824 u44 44) u52 52),Z2701⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1312,(R u48 Z2022 48),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z870,(R Z3922 u45 45),Z870,Z870⟩,(R u96 Z1518 96),(R Z2379 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3443,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z4004,Z1022,Z1022⟩,(R Z1687 u105 105),Z2573⟩,⟨⟨Z513,Z3633,Z513,Z513⟩,⟨(R (R Z1187 u32 32) u56 56),Z4113,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1901 u69 69),Z2742⟩,⟨⟨(R u70 Z676 70),Z3811,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2140 u44 44) u58 58),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 (R u96 Z3308 96) 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3942,Z897,Z897⟩,(R Z1558 u32 32),Z2427⟩,⟨⟨(R u1 Z383 1),Z3501,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z4025,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z555,Z3670,Z555,Z555⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4134 u45 45),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1940 70),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z717 71),Z3841,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1414 96),(R (R Z2191 u44 44) u59 59),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u91 91),(R Z3962 u45 45),(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1622 96),(R u57 Z2493 57)⟩,⟨⟨Z433,Z3546,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4046,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1768,Z2643⟩,⟨⟨(R Z601 u5 5),Z3716,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1283,Z4161,Z1283,Z1283⟩,(R u7 Z1976 7),Z2797⟩,⟨⟨(R u96 Z777 96),Z3878,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1455,Z2265,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3208 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3906,Z840,Z840⟩,Z1499,(R u48 Z2345 48)⟩,⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3988,Z992,Z992⟩,(R u1 Z1650 1),Z2547⟩,⟨⟨Z473,Z3598,Z473,Z473⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1874 u5 5) u45 45),Z2713⟩,⟨⟨(R u6 Z647 6),Z3783,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1320 u122 122),(R u57 Z2067 57),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3261 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3928,Z875,Z875⟩,(R u96 Z1523 96),(R u48 Z2388 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4010,Z1032,Z1032⟩,Z1698,Z2580⟩,⟨⟨(R Z526 u91 91),Z3645,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u120 Z1196 120),Z4118,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨Z686,Z3818,Z686,Z686⟩,(R u27 Z1378 27),Z2156,(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨(R u27 Z903 27),Z3946,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1569 96),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4030,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1743 u100 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z563,Z3696,Z563,Z563⟩,⟨(R u121 Z1249 121),(R Z4139 u45 45),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1947 70),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z726 71),Z3860,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1418 96),Z2201,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3352,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z953,Z3968,Z953,Z953⟩,(R u96 Z1626 96),(R u57 Z2502 57)⟩,⟨⟨Z442,Z3566,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4052,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R u120 Z2674 120)⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,(R Z1292 u58 58),(R u71 Z1991 71),Z2818⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,(R (R Z2274 u100 100) u112 112),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3912,Z849,Z849⟩,(R u96 Z1508 96),Z2360⟩,⟨⟨(R u71 Z302 71),Z3427,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z3994,Z1000,Z1000⟩,(R u1 Z1658 1),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z481,Z3610,Z481,Z481⟩,⟨(R u71 Z1148 71),(R Z4103 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3789,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1330 27),(R u57 Z2080 57),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3292 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3934,Z882,Z882⟩,Z1534,Z2399⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3481,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4014,Z1039,Z1039⟩,Z1705,(R Z2589 u122 122)⟩,⟨⟨Z532,Z3654,Z532,Z532⟩,⟨(R u120 (R u96 Z1204 96) 120),(R Z4123 u45 45),(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u6 Z1920 6),Z2758⟩,⟨⟨(R u7 Z695 7),Z3824,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1385 27),(R (R Z2166 u105 105) u122 122),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3324,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z913 27),Z3952,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1586 u91 91),(R u48 Z2444 48)⟩,⟨⟨(R u65 Z411 65),Z3517,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),(R Z4036 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,Z2624⟩,⟨⟨Z571,Z3703,Z571,Z571⟩,⟨(R u121 Z1261 121),Z4151,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1952,Z2787⟩,⟨⟨(R u71 Z732 71),Z3864,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1425 u91 91),(R (R Z2217 u105 105) u123 123),Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3376,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,Z3974,Z972,Z972⟩,(R u96 Z1631 96),Z2511⟩,⟨⟨Z450,Z3572,Z450,Z450⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,(R Z1795 u100 100),(R u120 Z2680 120)⟩,⟨⟨Z618,Z3756,Z618,Z618⟩,Z1296,(R u71 Z1999 71),Z2823⟩,⟨⟨(R u1 Z806 1),Z3886,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,Z2311,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3236 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3918,Z860,Z860⟩,Z1512,Z2365⟩,⟨⟨(R u71 Z310 71),Z3436,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,(R Z3998 u45 45),Z1004,Z1004⟩,(R u65 Z1676 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z496,Z3621,Z496,Z496⟩,⟨(R u71 Z1155 71),(R Z4108 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,Z2732⟩,⟨⟨(R u70 Z668 70),Z3803,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1339 27),Z2124,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 (R u96 Z3299 96) 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3938,Z892,Z892⟩,Z1549,Z2421⟩,⟨⟨(R u1 Z373 1),Z3489,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,(R Z4020 u100 100),Z1048,Z1048⟩,Z1716,Z2594⟩,⟨⟨(R Z551 u44 44),Z3661,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1223 57),Z4129,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1925 6),Z2762⟩,⟨⟨(R u7 Z703 7),Z3835,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,Z2170,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3958,Z928,Z928⟩,(R u96 Z1617 96),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z425,Z3524,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4041,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,Z2636⟩,⟨⟨Z577,Z3710,Z577,Z577⟩,⟨Z1275,Z4156,Z1275,Z1275⟩,(R u7 Z1968 7),(R u120 Z2792 120)⟩,⟨⟨(R u48 Z752 48),Z3874,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1451 u61 61),(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3384,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u52 52),Z3978,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1636 96),(R u121 Z2523 121)⟩,⟨⟨Z457,Z3578,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4062,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1812,Z2688⟩,⟨⟨(R Z627 u69 69),Z3762,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1301,(R u71 Z2004 71),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1479 u125 125),(R Z2326 u125 125),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3205 u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z834 65),Z3903,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,(R u48 Z2341 48)⟩,⟨⟨(R u7 Z293 7),Z3410,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z984,Z3983,Z984,Z984⟩,(R u1 Z1644 1),(R u121 Z2532 121)⟩,⟨⟨Z468,Z3591,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1825 u44 44) u52 52),Z2704⟩,⟨⟨(R u6 Z641 6),Z3778,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1317 u122 122),(R Z2034 u56 56),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3258 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z871,Z3925,Z871,Z871⟩,(R u96 Z1519 96),(R Z2381 u112 112)⟩,⟨⟨Z315,Z3445,Z315,Z315⟩,⟨(R Z1025 u5 5),Z4005,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,Z2574⟩,⟨⟨(R Z521 u91 91),Z3635,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u96 Z1191 96),(R Z4114 u45 45),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1902 u69 69),Z2745⟩,⟨⟨(R u70 Z677 70),Z3813,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2141 u44 44) u58 58),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3943,Z898,Z898⟩,(R u96 Z1562 96),(R Z2429 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3505,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z4026,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z556,Z3675,Z556,Z556⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4135 u45 45),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1941 70),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,(R (R Z2193 u44 44) u59 59),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z949 u91 91),Z3965,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1623 96),(R u57 Z2496 57)⟩,⟨⟨Z434,Z3550,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4047,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,(R Z2644 u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3718,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1286,Z4165,Z1286,Z1286⟩,(R u7 Z1977 7),Z2804⟩,⟨⟨(R Z787 u112 112),Z3879,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1457,(R (R Z2270 u100 100) u112 112),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3209 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3907,Z845,Z845⟩,Z1500,Z2346⟩,⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,(R Z3991 u100 100),Z995,Z995⟩,(R u1 Z1653 1),Z2548⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1876 u5 5) u45 45),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3784,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1321 u122 122),(R u57 Z2072 57),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3262 u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3929,Z876,Z876⟩,Z1525,(R u48 Z2389 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4011,Z1034,Z1034⟩,Z1699,Z2583⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4120,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u6 Z1914 6),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3820,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1379 27),Z2158,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨Z905,Z3947,Z905,Z905⟩,(R u96 Z1570 96),(R Z2433 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3512,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1065 6),Z4031,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,(R Z2620 u59 59)⟩,⟨⟨Z564,Z3697,Z564,Z564⟩,⟨(R u121 Z1251 121),Z4147,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1949 70),Z2784⟩,⟨⟨(R u71 Z727 71),Z3861,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1419 96),Z2203,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3969,Z954,Z954⟩,(R u96 Z1627 96),(R u57 Z2503 57)⟩,⟨⟨Z443,Z3568,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4053,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,Z2675⟩,⟨⟨Z612,Z3724,Z612,Z612⟩,(R Z1293 u58 58),(R u71 Z1993 71),Z2819⟩,⟨⟨(R u1 Z800 1),Z3883,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1465,(R (R Z2275 u100 100) u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,(R Z3915 u100 100),Z854,Z854⟩,(R u96 Z1509 96),Z2361⟩,⟨⟨(R u71 Z303 71),Z3432,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z3995,Z1001,Z1001⟩,Z1661,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u27 Z484 27),Z3611,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),(R (R Z4104 u45 45) u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1333 27),(R Z2086 u45 45),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z3294 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3935,Z884,Z884⟩,(R u27 Z1545 27),Z2401⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3483,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4015,Z1041,Z1041⟩,Z1707,(R Z2591 u122 122)⟩,⟨⟨Z533,Z3656,Z533,Z533⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4125,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u6 Z1921 6),Z2759⟩,⟨⟨(R u7 Z697 7),Z3825,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R (R Z2167 u105 105) u122 122),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3325,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z916 27),(R Z3955 u100 100),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1614 96),(R u48 Z2450 48)⟩,⟨⟨(R Z417 u105 105),Z3519,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1073 6),Z4037,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2630⟩,⟨⟨Z574,Z3706,Z574,Z574⟩,⟨(R Z1263 u91 91),Z4152,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1958,Z2788⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,Z1428,(R Z2218 u105 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),Z3975,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1632 96),(R u121 Z2516 121)⟩,⟨⟨Z451,Z3574,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4058,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1800,Z2682⟩,⟨⟨Z619,Z3758,Z619,Z619⟩,Z1297,(R u71 Z2000 71),Z2824⟩,⟨⟨(R u1 Z811 1),Z3895,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1476 u125 125),Z2317,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3237 u59 59) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3919,Z863,Z863⟩,Z1513,Z2372⟩,⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z4001,Z1013,Z1013⟩,(R u65 Z1679 65),Z2568⟩,⟨⟨Z501,Z3623,Z501,Z501⟩,⟨(R u71 Z1156 71),(R Z4110 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,Z2736⟩,⟨⟨(R u70 Z670 70),Z3805,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u27 Z1344 27) u59 59),Z2126,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z3301 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3939,Z894,Z894⟩,Z1550,Z2422⟩,⟨⟨(R u1 Z376 1),Z3491,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4021,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1718,Z2606⟩,⟨⟨(R Z552 u44 44),Z3663,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1225 57),Z4130,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1926,Z2770⟩,⟨⟨(R u7 Z704 7),Z3837,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1401 u32 32),Z2181,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3331,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z931,Z3959,Z931,Z931⟩,(R u96 Z1618 96),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z427,Z3525,Z427,Z427⟩,⟨(R u70 Z1086 70),Z4042,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1757,Z2639⟩,⟨⟨Z578,Z3712,Z578,Z578⟩,⟨Z1277,Z4157,Z1277,Z1277⟩,(R u7 Z1971 7),(R u120 Z2793 120)⟩,⟨⟨(R Z760 u32 32),Z3875,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1452 u61 61),Z2252,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3385,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u52 52),Z3979,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1637 96),(R u121 Z2525 121)⟩,⟨⟨Z459,Z3579,Z459,Z459⟩,⟨(R u7 Z1122 7),(R Z4078 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1820 u44 44) u52 52),(R u120 Z2691 120)⟩,⟨⟨(R Z628 u69 69),Z3763,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1303,Z2005,(R u120 Z2834 120)⟩,⟨⟨(R u65 Z826 65),Z3899,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1480 u125 125),(R (R Z2327 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457811 ok2457811)
