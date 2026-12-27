import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2115874 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391779) (lf 286739) (lf 286739)) (node (lf 6912532515) (lf 117657945423896) (lf 6912532515) (lf 6912532515)) (lf 5167980613) (lf 1603340847549022244)) (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 129206509478091) (lf 7315742797)) (node (node (lf 18143619751945) (lf 3195245) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 8265082710607389065360) (lf 1657386792527724592)) (node (node (lf 12819112095) (lf 16107217008) (lf 12819112095) (lf 12819112095)) (lf 11658617006051033448476) (lf 69825364418639) (lf 17248952545))) (node (node (node (lf 172037) (lf 3506473) (lf 172037) (lf 172037)) (node (lf 1333091880732508168) (lf 131952670539816) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 56630687948871) (lf 131407277777063)) (node (node (lf 3422724115) (lf 3391821) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 7315529805) (lf 62129856929871)) (node (node (lf 7969822186296669536392) (lf 3473779) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 52232641470535) (lf 203416228479026)) (node (node (lf 6509830169) (lf 13422362631) (lf 6509830169) (lf 6509830169)) (lf 1040447) (lf 140202699612367) (lf 3482023))) (node (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 136905372803273)) (node (node (lf 1946329107) (lf 3539287) (lf 1946329107) (lf 1946329107)) (lf 8781505959783715651750) (lf 6376005711) (lf 110621361574202983892762670)) (node (node (lf 120409073868947) (lf 3408255) (lf 120409073868947) (lf 120409073868947)) (lf 101716906541208) (lf 123709622509769) (lf 136904768684216)) (node (node (lf 12013838499) (lf 17046683655) (lf 12013838499) (lf 12013838499)) (lf 4228358193) (lf 1585320401457250336) (lf 3244303))) (node (node (node (lf 1286277) (lf 3506491) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 128107132035269) (lf 13355929156955920744490)) (node (node (lf 5838675991) (lf 3457381) (lf 5838675991) (lf 5838675991)) (lf 1466419) (lf 16040845519) (lf 140203773452463)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 14967070875) (lf 141304358887647)) (node (node (lf 88253503491431971867082756) (lf 15033171985) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5570617411) (lf 6913024067) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 128653061865496) (lf 127005338443943) (lf 127005338443943)) (lf 918844288368394372) (lf 56631493189671)) (node (node (lf 1187857) (lf 3342663) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 120410416439491) (lf 13429734148749316948012)) (node (node (lf 1261025489527668744) (lf 3309935) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 712787) (lf 132507192074449)) (node (node (lf 14966579355) (lf 17046741118) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 12913288357382309134366) (lf 3187075))) (node (node (node (lf 1220741) (lf 3244331) (lf 1220741) (lf 1220741)) (node (lf 101716168319113) (lf 109963242962996) (lf 101716168319113) (lf 101716168319113)) (lf 113812943986883) (lf 1071984270166999238)) (node (node (lf 5570224147) (lf 3342673) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 13758980293) (lf 62129856897071)) (node (node (lf 17044376608787) (lf 3375481) (lf 17044376608787) (lf 17044376608787)) (lf 4228276247) (lf 1540282755446358038) (lf 3080313)) (node (node (lf 1008894837821505680) (lf 1785863) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341791) (lf 9371954918371161194702) (lf 3178761))) (node (node (node (lf 79791760605864921497911300) (lf 3506485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 136351925076026) (lf 58827831861283) (lf 58827831861283)) (lf 44535120437257) (lf 1117024664621465800)) (node (node (lf 3557007381) (lf 3318163) (lf 3557007381) (lf 3557007381)) (lf 3288703017) (lf 6375989319) (lf 132507192090799)) (node (node (lf 2214830107) (lf 3539327) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 119311441666201) (lf 17248919741)) (node (node (lf 12013887651) (lf 11274616849) (lf 12013887651) (lf 12013887651)) (lf 1441185969645944864) (lf 17248821471) (lf 3391763))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 128107132035209) (lf 131407411962059)) (node (node (lf 5838725143) (lf 3408231) (lf 5838725143) (lf 5838725143)) (lf 3557187603) (lf 53331750412361) (lf 9372026984762365821102)) (node (node (lf 2214846491) (lf 13422862408) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 1843419) (lf 140754603065534)) (node (node (lf 99517413531813) (lf 15704342545) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 15772475619) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 98967321215016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 47833655337027) (lf 13208364209366475784230)) (node (node (lf 663569) (lf 3457353) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 139654083887216) (lf 15906349229) (lf 15906349229)) (lf 981897982156300482) (lf 15906726093)) (node (node (lf 101715094462601) (lf 3441009) (lf 101715094462601) (lf 101715094462601)) (lf 1387141674136010772) (lf 5839151123) (lf 9445818464107210014896)) (node (node (lf 8191210140627843104918) (lf 10200743943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 851282596235411612) (lf 123710025195679) (lf 3252619))) (node (node (node (lf 73735) (lf 3391789) (lf 73735) (lf 73735)) (node (lf 128105521225897) (lf 126455917625396) (lf 128105521225897) (lf 128105521225897)) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3473749) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 1712333) (lf 61030076833871)) (node (node (lf 1270046982769180699) (lf 3473785) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 170428463464470) (lf 122610110881943) (lf 3080313)) (node (node (lf 2885984291) (lf 15435874311) (lf 2885984291) (lf 2885984291)) (lf 8523341871) (lf 9371954918370892693662) (lf 3178765))) (node (node (node (lf 7379454313395251101828) (lf 3424567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (lf 1477224663142154248) (lf 1117024664621220008)) (node (node (lf 99516339658901) (lf 3440993) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 14027448519) (lf 140203907735759)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 136904298930329) (lf 2089087)) (node (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 175926021586976) (lf 17248821465) (lf 3227925))) (node (node (node (lf 647215) (lf 3440961) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 16107913328) (lf 3288703013) (lf 3288703013)) (lf 8560262138234951729288) (lf 1071986469458690218)) (node (node (lf 118208171532435) (lf 3539303) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 2080595991) (lf 1785989) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 1843357) (lf 17249067257)) (node (node (lf 1368103) (lf 16643981329) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 15772442787) (lf 3391773)))) (node (node (node (node (lf 1597603) (lf 3375401) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 14631108648) (lf 26940786663433) (lf 26940786663433)) (lf 56630687899719) (lf 131407277777123)) (node (node (lf 1712273) (lf 3195211) (lf 1712273) (lf 1712273)) (lf 3288719399) (lf 5436448843) (lf 1080994218401956012)) (node (node (lf 119309428007061) (lf 3539313) (lf 119309428007061) (lf 119309428007061)) (lf 99517816152213) (lf 186922480205844) (lf 9445818463007429755056)) (node (node (lf 53328528793625) (lf 12080021511) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 140202833862815) (lf 3326211))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 8560081976655523119240) (lf 139650057355316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023044291) (lf 132506789404841)) (node (node (lf 12013756563) (lf 3408215) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 1941709) (lf 69826438291535)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 122060287959190) (lf 136904835801273)) (node (node (lf 6644129827) (lf 16107044871) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 193520556818512) (lf 3293453))) (node (node (node (lf 9887797121271134814212) (lf 3359035) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 136352864600136) (lf 129205167038635) (lf 129205167038635)) (lf 128107132035271) (lf 13355938164705535475786)) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 14966972619) (lf 131407411994799)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 105016045559987) (lf 1117015867454570648) (lf 210015244501054)) (node (node (lf 29140078370853) (lf 14362001425) (lf 29140078370853) (lf 29140078370853)) (lf 5033730115) (lf 876643) (lf 3227927))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 128657893703776) (lf 7315234853) (lf 7315234853)) (lf 43435877294147) (lf 1941613)) (node (node (lf 963857191810515078) (lf 3457387) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148170899) (lf 101553901283135817486237712) (lf 1657386792662171728)) (node (node (lf 6375858207) (lf 15436128358) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 69825498701911) (lf 141304358969569)) (node (node (lf 56628003282983) (lf 92369177608216) (lf 56628003282983) (lf 56628003282983)) (lf 4899512387) (lf 7315431461) (lf 3490079))))) (node (node (node (node (node (lf 548883) (lf 3457315) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 14630977560) (lf 6912598055) (lf 6912598055)) (lf 5167980613) (lf 195720318058532)) (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 131956831289446) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 7315742765)) (node (node (lf 1261025489527685140) (lf 3309933) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834773) (lf 8855378520966094717072) (lf 132507192107241)) (node (node (lf 14966595743) (lf 16643981317) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 69825364418591) (lf 141303956250849))) (node (node (node (lf 303109) (lf 3522857) (lf 303109) (lf 303109)) (node (lf 1333091880732491784) (lf 136350717116456) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 5570207763) (lf 3178833) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 7315497029) (lf 62129856929839)) (node (node (lf 7969822190145161576584) (lf 3506547) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 52232641470487) (lf 1859763)) (node (node (lf 87046200935750735069642768) (lf 13422878792) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8523341871) (lf 140202699612319) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841543503907) (lf 126456320278586) (lf 25841543503907) (lf 25841543503907)) (lf 1646665) (lf 136905372803241)) (node (node (lf 3556941843) (lf 3162463) (lf 3556941843) (lf 3556941843)) (lf 1450033) (lf 7449747535) (lf 132507192090855)) (node (node (lf 837756402579759250) (lf 3441023) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458792) (lf 136904298930391) (lf 1153058409375531192)) (node (node (lf 15235063971) (lf 17046757502) (lf 15235063971) (lf 15235063971)) (lf 4228358177) (lf 193520556703776) (lf 3260687))) (node (node (node (lf 1417349) (lf 3522875) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906181) (lf 13355938164155175485482)) (node (node (lf 2080563219) (lf 3506533) (lf 2080563219) (lf 2080563219)) (lf 434227) (lf 8781650092566125297862) (lf 9372026984762366017742)) (node (node (lf 1286293) (lf 12482723845) (lf 1286293) (lf 1286293)) (lf 105015911211163) (lf 14698504347) (lf 141304358756543)) (node (node (lf 95119098552483) (lf 15033573472) (lf 95119098552483) (lf 95119098552483)) (lf 6644359235) (lf 6913024035) (lf 3473689)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 131951596797976) (lf 127005338427555) (lf 127005338427555)) (lf 112163408068740) (lf 61029808136231)) (node (node (lf 139273) (lf 3375433) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 136355146301546) (lf 15906250925) (lf 15906250925)) (lf 129206509461699) (lf 16175177963)) (node (node (lf 101715094462613) (lf 3342703) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136125460) (lf 680003) (lf 141303419347177)) (node (node (lf 12819095703) (lf 1187847) (lf 12819095703) (lf 12819095703)) (lf 12685107357) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 1351813) (lf 3260715) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 117659824472116) (lf 128105521160357) (lf 128105521160357)) (lf 118210990497987) (lf 1071984270166999206)) (node (node (lf 5570256915) (lf 3375445) (lf 5570256915) (lf 5570256915)) (lf 91277957943850287122169894) (lf 1679563) (lf 69826572574799)) (node (node (lf 32437673631771) (lf 3408249) (lf 32437673631771) (lf 32437673631771)) (lf 3422871575) (lf 1540278906820018198) (lf 3080313)) (node (node (lf 1008894837687255184) (lf 1785991) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8523341883) (lf 8265145767599913156766) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3522869) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994520702001000833058) (lf 139650460008506) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142154308) (lf 1117024664621465768)) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703085) (lf 7449731143) (lf 140203907735783)) (node (node (lf 1946378261) (lf 1105925) (lf 1946378261) (lf 1946378261)) (lf 34638576050203) (lf 136903762043033) (lf 2105533)) (node (node (lf 15235113123) (lf 11275477032) (lf 15235113123) (lf 15235113123)) (lf 175926021685296) (lf 123710025179297) (lf 3522835))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 15034171488) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769540) (lf 131407411962027)) (node (node (lf 84023517438318590189256710) (lf 3424615) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 483379) (lf 62127843434569) (lf 9372026984762097385646)) (node (node (lf 2214846487) (lf 14362001413) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 1794253) (lf 140754602934462)) (node (node (lf 774711505958748292) (lf 15704662122) (lf 774711505958748292) (lf 774711505958748292)) (lf 15235326147) (lf 15504007363) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 56629748359235) (lf 1612345298024710182)) (node (node (lf 1187977) (lf 3490121) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 139654620758136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053955576194228418) (lf 15906726061)) (node (node (lf 119307280507017) (lf 3457393) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447603) (lf 5570600981) (lf 8892402629997261095088)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 123710025162959) (lf 3260675))) (node (node (node (lf 188423) (lf 3457325) (lf 188423) (lf 188423)) (node (lf 128105521160329) (lf 128654940913716) (lf 128105521160329) (lf 128105521160329)) (lf 127008023060679) (lf 1071983720075411622)) (node (node (lf 12013707411) (lf 3490133) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 15906513101) (lf 61030076833839)) (node (node (lf 1270046982769172498) (lf 3506553) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 170427658059798) (lf 122609976533143) (lf 141303956185305)) (node (node (lf 3422855203) (lf 15436144742) (lf 3422855203) (lf 3422855203)) (lf 8523341855) (lf 9371950412022486253726) (lf 3195149))) (node (node (node (lf 368669) (lf 3473719) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 126457259802696) (lf 129204361732267) (lf 129204361732267)) (lf 1477224663142137864) (lf 1925227)) (node (node (lf 702645114753925252) (lf 3473761) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030849709) (lf 14966989007) (lf 140203907735727)) (node (node (lf 4093878293) (lf 1089553) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 136903761928345) (lf 69826438225983)) (node (node (lf 2751766563) (lf 12483436602) (lf 2751766563) (lf 2751766563)) (lf 175925887369248) (lf 9445746397715736690848) (lf 3277077))) (node (node (node (lf 9961593105864873607174) (lf 3473729) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 16644784248) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (node (lf 711652314142883974) (lf 3359083) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959840787) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 6375596059) (lf 15033171973) (lf 6375596059) (lf 6375596059)) (lf 4094124085) (lf 123159933714588) (lf 17249067249)) (node (node (lf 2751782947) (lf 16644186232) (lf 2751782947) (lf 2751782947)) (lf 1017924579749298371) (lf 1053968771877191842) (lf 3440925)))) (node (node (node (node (lf 873787397950718084) (lf 3408169) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786647049) (lf 123156577386536) (lf 26940786647049) (lf 26940786647049)) (lf 47834057990211) (lf 128108608643271)) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 5167996997) (lf 1957999)) (node (node (lf 101715631349897) (lf 3359091) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447573) (lf 186922480205844) (lf 811091)) (node (node (lf 6509830175) (lf 12080701492) (lf 6509830175) (lf 6509830175)) (lf 8523341883) (lf 122610245099727) (lf 3350935))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 8560118005452542083208) (lf 109963645616186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 801725406134829203) (lf 3424599) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226791) (lf 1695823) (lf 69826438291503)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 118761685827734) (lf 140754200363224)) (node (node (lf 87650737709102135901454371) (lf 16107233392) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139650796044462) (lf 1585320401457250336) (lf 3326221))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 139651399532616) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906183) (lf 13355938164705535475754)) (node (node (lf 1677910035) (lf 3375461) (lf 1677910035) (lf 1677910035)) (lf 1080961229026328720) (lf 16040714443) (lf 140203773485263)) (node (node (lf 1286299) (lf 11274616837) (lf 1286299) (lf 1286299)) (lf 105016045559979) (lf 9150593986187843141784) (lf 1720444884026638398)) (node (node (lf 3020234789) (lf 14362484822) (lf 3020234789) (lf 3020234789)) (lf 5570601027) (lf 811075) (lf 3277079))) (node (node (node (lf 1302663) (lf 3424579) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 131956428636256) (lf 7315365933) (lf 7315365933)) (lf 1486230763086635074) (lf 7584194667)) (node (node (lf 1253401) (lf 3506539) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 123709085573321) (lf 1657386792662171696)) (node (node (lf 86441664369572614550798358) (lf 15704342533) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504349) (lf 53332690001951) (lf 141304358904033)) (node (node (lf 6912548903) (lf 98966247473176) (lf 6912548903) (lf 6912548903)) (lf 5167947843) (lf 195720318304324) (lf 3178785))))) (node (node (node (node (node (lf 548899) (lf 3522851) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 123155503644696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 598085) (lf 1892455)) (node (node (lf 1695919) (lf 3260743) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 136354877866086) (lf 15906218155) (lf 15906218155)) (lf 129206375243971) (lf 7584194637)) (node (node (lf 1261021641035644936) (lf 3342701) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 29140480991253) (lf 8855446076609906966672) (lf 132507192107185)) (node (node (lf 10671579287) (lf 16644087928) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 12913153249393488019486) (lf 1157564758855909600))) (node (node (node (lf 565253) (lf 3162411) (lf 565253) (lf 565253)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 98531217785703672605851654) (lf 131407143526599)) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 12249124497688531386436) (lf 69826572574823)) (node (node (lf 7969822190145161560200) (lf 3539315) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 52232641372183) (lf 1851570)) (node (node (lf 123705863938201) (lf 14362001415) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 140202699579599) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 3424565) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 128655343566906) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 132506789159081)) (node (node (lf 1946361877) (lf 3211615) (lf 1946361877) (lf 1946361877)) (lf 3288719401) (lf 5302214727) (lf 140203907735787)) (node (node (lf 981871590655615122) (lf 3473791) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858458776) (lf 123709622509721) (lf 1153058409375531192)) (node (node (lf 11476983971) (lf 10200743953) (lf 11476983971) (lf 11476983971)) (lf 4228259873) (lf 15101321433) (lf 3293455))) (node (node (node (lf 1679493) (lf 3178813) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595131529) (lf 131407546245323)) (node (node (lf 47830836371475) (lf 3539301) (lf 47830836371475) (lf 47830836371475)) (lf 3959857203) (lf 1712209) (lf 9372026984762366017710)) (node (node (lf 1548445) (lf 12483338298) (lf 1548445) (lf 1548445)) (lf 102816351084699) (lf 122610245001371) (lf 140203773386943)) (node (node (lf 99517145063587) (lf 15435874321) (lf 99517145063587) (lf 99517145063587)) (lf 97322144410151951708749891) (lf 7181459523) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 136349643374616) (lf 783718705347707014) (lf 783718705347707014)) (lf 112163609419908) (lf 1612349146651181126)) (node (node (lf 270353) (lf 3408201) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 139653681234026) (lf 12684992677) (lf 12684992677)) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 119307280507029) (lf 3375473) (lf 119307280507029) (lf 119307280507029)) (lf 1387137825643986964) (lf 679955) (lf 141303419314353)) (node (node (lf 14966579351) (lf 1105937) (lf 14966579351) (lf 14966579351)) (lf 12685058221) (lf 123710025195727) (lf 3219847))) (node (node (node (lf 1613957) (lf 3309867) (lf 1613957) (lf 1613957)) (node (lf 128104447385737) (lf 14631206964) (lf 128104447385737) (lf 128104447385737)) (lf 127007083520195) (lf 8781695141208057757862)) (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 15906480331) (lf 69826572574767)) (node (node (lf 32437539397651) (lf 3424633) (lf 32437539397651) (lf 32437539397651)) (lf 4228177943) (lf 1540282755446259734) (lf 3080313)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 9371954918371161194654) (lf 3227913))) (node (node (node (lf 6198790635083801870468) (lf 3359031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736874783114616866) (lf 117661166649416) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101424440460528091144) (lf 1080992019110232232)) (node (node (lf 99516071190675) (lf 3375457) (lf 99516071190675) (lf 99516071190675)) (lf 7583703081) (lf 7449862223) (lf 132507192058063)) (node (node (lf 4093878299) (lf 1089543) (lf 4093878299) (lf 4093878299)) (lf 94902964506261946789871642) (lf 136904298930377) (lf 1941693)) (node (node (lf 8338730055520019054755) (lf 12080021521) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 175926021685280) (lf 141302345490641) (lf 3178773))) (node (node (node (lf 918828892453732484) (lf 3375425) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 15436824678) (lf 3020251173) (lf 3020251173)) (lf 7969930299079227113608) (lf 129207851638955)) (node (node (lf 118207768879251) (lf 3457383) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 62128917192783) (lf 9372022478413690945710)) (node (node (lf 4228128799) (lf 14362386518) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 1794205) (lf 1153061708313116862)) (node (node (lf 810740302977712260) (lf 16107044881) (lf 810740302977712260) (lf 810740302977712260)) (lf 13624729795) (lf 15504007331) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 47834058006599) (lf 1612349146650951718)) (node (node (lf 1319057) (lf 3539273) (lf 1319057) (lf 1319057)) (lf 1433647) (lf 1053962173398221003) (lf 16175177933)) (node (node (lf 119309428007063) (lf 3482023) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740197) (lf 22817685572) (lf 9445818464107209818288)) (node (node (lf 53328528793629) (lf 11274616839) (lf 53328528793629) (lf 53328528793629)) (lf 516155) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 319495) (lf 3359023) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 131953475846196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393151171) (lf 136905372803303)) (node (node (lf 10403111059) (lf 3539285) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 1679557) (lf 69826438324303)) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (lf 170428463366166) (lf 122060287959238) (lf 141303956185273)) (node (node (lf 2886000675) (lf 15704342535) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 1843297) (lf 3244301))) (node (node (node (lf 630813) (lf 3506487) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 61030211084331)) (node (node (lf 810733704834072708) (lf 3490145) (lf 810733704834072708) (lf 810733704834072708)) (lf 132503030849705) (lf 16040730831) (lf 140203773485287)) (node (node (lf 10478020867438799962132) (lf 1187973) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584825526706189451290) (lf 1117015867454570696) (lf 210015244632158)) (node (node (lf 3020202019) (lf 13422362641) (lf 3020202019) (lf 3020202019)) (lf 1597507) (lf 1859683) (lf 3162391))) (node (node (node (lf 1302673) (lf 3506497) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 17047437438) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443753096) (lf 1062978719843958954)) (node (node (lf 963853893275631750) (lf 3391851) (lf 963853893275631750) (lf 963853893275631750)) (lf 12550840499) (lf 62128917192777) (lf 62129856716849)) (node (node (lf 4228112407) (lf 15033475168) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 1826911) (lf 17249067233)) (node (node (lf 56627600613411) (lf 17046683665) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 7315677253) (lf 3490077)))) (node (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508196) (lf 126455112319016) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 56630151012419) (lf 128108608643239)) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 7315497035) (lf 62129856929895)) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 22817570836) (lf 811059)) (node (node (lf 2214830105) (lf 12482723847) (lf 2214830105) (lf 2214830105)) (lf 516143) (lf 140202699612375) (lf 3416479))) (node (node (node (lf 1368199) (lf 3260721) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123400) (lf 117660227125306) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7896134315035445444742) (lf 136904835915945)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 5436465227) (lf 110620845065368920025317422)) (node (node (lf 120407194820755) (lf 3359103) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 999917878962077846) (lf 140754200363192)) (node (node (lf 11208532131) (lf 16643981319) (lf 11208532131) (lf 11208532131)) (lf 139650796044446) (lf 193520556818464) (lf 3162383))) (node (node (node (lf 1417361) (lf 3440955) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 14631485526) (lf 129204361715875) (lf 129204361715875)) (lf 119310502125705) (lf 109411845445267746617638954)) (node (node (lf 2080579607) (lf 3391845) (lf 2080579607) (lf 2080579607)) (lf 1080961229026295952) (lf 14966972615) (lf 140203773485231)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 1117015867454455960) (lf 1720444884026638398)) (node (node (lf 3557105701) (lf 1785873) (lf 3557105701) (lf 3557105701)) (lf 6644342851) (lf 811043) (lf 3375385))) (node (node (node (lf 1433735) (lf 3490115) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 136354475212896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1486246156383649867) (lf 62129722712141)) (node (node (lf 18143619768341) (lf 3539307) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 10805829787) (lf 15704563818) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 69825498701903) (lf 17249018097)) (node (node (lf 3154436131) (lf 102264782405656) (lf 3154436131) (lf 3154436131)) (lf 5167947843) (lf 195720318304292) (lf 3211553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 630853) (lf 61029808365607)) (node (node (lf 927837191354318982) (lf 3293511) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 139653412798566) (lf 11879686309) (lf 11879686309)) (lf 129207314784459) (lf 7584194605)) (node (node (lf 1261025489527685128) (lf 3285391) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661720085) (lf 8855446076609772716176) (lf 141303419363561)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 12685107381) (lf 12913288357932668928030) (lf 3162371))) (node (node (node (lf 1122437) (lf 3195179) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 102266661453876) (lf 101716168335497) (lf 101716168335497)) (lf 98531217821735768159698950) (lf 127008828350631)) (node (node (lf 3422740499) (lf 3244369) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 14027432139) (lf 62129856897103)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 1540282755446358086) (lf 2039929)) (node (node (lf 725166411895472272) (lf 14362402902) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341807) (lf 140202699579551) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 3473717) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 131953878499386) (lf 58827831894059) (lf 58827831894059)) (lf 40136939708425) (lf 136904835670185)) (node (node (lf 3556974613) (lf 3277151) (lf 3556974613) (lf 3556974613)) (lf 7583703087) (lf 6375989323) (lf 132507192090831)) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (lf 136351858360472) (lf 136903762043081) (lf 2105581)) (node (node (lf 12013854883) (lf 10201735192) (lf 12013854883) (lf 12013854883)) (lf 4094042145) (lf 15101321425) (lf 3326223))) (node (node (node (lf 1417373) (lf 3244349) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 136353804124246) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119311039013001) (lf 130307900334283)) (node (node (lf 5838659603) (lf 3359079) (lf 5838659603) (lf 5838659603)) (lf 3557187619) (lf 62127843434573) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 13422362629) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 122060489179290) (lf 140754603065566)) (node (node (lf 99517413499043) (lf 15436226662) (lf 99517413499043) (lf 99517413499043)) (lf 13356277955) (lf 7181459491) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 139648178307096) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1630279) (lf 1612349146651181094)) (node (node (lf 401425) (lf 3424585) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 136355548954736) (lf 15906218149) (lf 15906218149)) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 101715631349911) (lf 3408241) (lf 101715631349911) (lf 101715631349911)) (lf 11363464594523139899412) (lf 5839151171) (lf 9445818464107210014928)) (node (node (lf 14966841503) (lf 1187975) (lf 14966841503) (lf 14966841503)) (lf 12685058205) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (node (lf 101716705222793) (lf 123157382692916) (lf 101716705222793) (lf 101716705222793)) (lf 118211393167559) (lf 1044962122311188646)) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 14027432133) (lf 69826438324327)) (node (node (lf 1270031589472165906) (lf 3449251) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 170428463464486) (lf 122610110881991) (lf 3080313)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 9371954918371161129118) (lf 3260681))) (node (node (node (lf 7379382255801213173892) (lf 3408183) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380318609451) (lf 14631370824) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477220814650114056) (lf 1117020816129196200)) (node (node (lf 99516339626131) (lf 3408225) (lf 99516339626131) (lf 99516339626131)) (lf 91882494582086001678942224) (lf 14027448523) (lf 132507192058031)) (node (node (lf 2214830101) (lf 1106053) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 123709622395033) (lf 17181802684)) (node (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 1441185969645944864) (lf 15101272273) (lf 3195157))) (node (node (node (lf 385055) (lf 3408193) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 15705260138) (lf 4094009387) (lf 4094009387)) (lf 8560226109437932765320) (lf 1071986469458690250)) (node (node (lf 118208171548823) (lf 3506535) (lf 118208171548823) (lf 118208171548823)) (lf 417811) (lf 53331750395977) (lf 1974385)) (node (node (lf 6375612447) (lf 1785861) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 1843405) (lf 140203706269886)) (node (node (lf 810742502000967812) (lf 16107315312) (lf 810742502000967812) (lf 810742502000967812)) (lf 15235342531) (lf 15772442819) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 117659019165736) (lf 22542605918217) (lf 22542605918217)) (lf 56630151028807) (lf 13208364209366475784230)) (node (node (lf 1450129) (lf 3162443) (lf 1450129) (lf 1450129)) (lf 3288719403) (lf 1679437) (lf 16175177901)) (node (node (lf 101715094446217) (lf 3506545) (lf 101715094446217) (lf 101715094446217)) (lf 103915996995733) (lf 22817685524) (lf 9445818464106941382832)) (node (node (lf 2214846489) (lf 11275395112) (lf 2214846489) (lf 2214846489)) (lf 4228341807) (lf 140202833862863) (lf 3293443))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 136351522422836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486173379) (lf 132506789404873)) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 15906480325) (lf 69826438324271)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (lf 1396149972701069334) (lf 999917878962077846) (lf 141303956054201)) (node (node (lf 3422871587) (lf 15704580202) (lf 3422871587) (lf 3422871587)) (lf 140200551866527) (lf 53332689952801) (lf 3260685))) (node (node (node (lf 630829) (lf 3522871) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 131954818023496) (lf 129204227498147) (lf 129204227498147)) (lf 119311039013063) (lf 61030076801067)) (node (node (lf 810733705035423876) (lf 3514795) (lf 810733705035423876) (lf 810733705035423876)) (lf 132503030833321) (lf 13893198023) (lf 131407411994831)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 1008925627905540248) (lf 210015244632126)) (node (node (lf 3557072931) (lf 13422960712) (lf 3557072931) (lf 3557072931)) (lf 4765294659) (lf 843875) (lf 3211543))) (node (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 126458870415456) (lf 4094009381) (lf 4094009381)) (lf 1663051) (lf 1071985919098699946)) (node (node (lf 963857191877664902) (lf 3441003) (lf 963857191877664902) (lf 963857191877664902)) (lf 12148170915) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 6375596055) (lf 15435874309) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 53332690001999) (lf 141304358969585)) (node (node (lf 3154452519) (lf 17046839422) (lf 3154452519) (lf 3154452519)) (lf 4899512387) (lf 7315677221) (lf 3359007)))) (node (node (node (node (lf 73733) (lf 3457321) (lf 73733) (lf 73733)) (node (lf 1333088032240467976) (lf 128654135607336) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 56630687883331) (lf 131407277777095)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 5436448837) (lf 69826572574827)) (node (node (lf 7969714099905612644488) (lf 3424627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571364) (lf 1761367) (lf 679987)) (node (node (lf 6509830173) (lf 12483354682) (lf 6509830173) (lf 6509830173)) (lf 516127) (lf 122610245099679) (lf 3449251))) (node (node (node (lf 1630343) (lf 3309873) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034107016) (lf 14631256122) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 1677893651) (lf 3490135) (lf 1677893651) (lf 1677893651)) (lf 16040583343) (lf 5436465223) (lf 110621361578709332567638062)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 122060220711062) (lf 140754200232120)) (node (node (lf 11476967587) (lf 16644104312) (lf 11476967587) (lf 11476967587)) (lf 139650795946142) (lf 1585320401457250336) (lf 3211535))) (node (node (node (lf 1679505) (lf 3473723) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 123159664394326) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147913) (lf 13355938164705535279146)) (node (node (lf 47830836387863) (lf 3424613) (lf 47830836387863) (lf 47830836387863)) (lf 1080961228892078224) (lf 16040714439) (lf 140203773452495)) (node (node (lf 1319069) (lf 12080021509) (lf 1319069) (lf 1319069)) (lf 105015911276715) (lf 14967070923) (lf 1720444884026638398)) (node (node (lf 3557138469) (lf 1786001) (lf 3557138469) (lf 3557138469)) (lf 5033746499) (lf 7181492323) (lf 3408153))) (node (node (node (lf 1695879) (lf 3162439) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 139653010145376) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 62129722712109)) (node (node (lf 18143619768329) (lf 3178861) (lf 18143619768329) (lf 18143619768329)) (lf 837768498751226002) (lf 132506252353737) (lf 1657386792661942320)) (node (node (lf 10805829783) (lf 16107044869) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 69825498701855) (lf 17249018081)) (node (node (lf 56628003266595) (lf 109961363914776) (lf 56628003266595) (lf 56628003266595)) (lf 565315) (lf 195719646969892) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p2115874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313e59e8526989b24bc45d4c4795c2149a5e3c93f116d2b5e27a88af17fe16e23e3c7c716de255c19e8ad70e7a311c4c38b2312e61cfc2a98967177622b43ce8bc6988f2dbc4ab83a1067a311c39f4ad78f8e2dbc4ab833d189a1ccc56b898716461ddc4b9897f0046007c627895b059a088c40d879d115a2eea627c63d17a625dc4b38c1d17da2f1a56bc7c707421dfc56b4c4d985a2dbc4ab833d07421d04623c55115af25cc5dd8ad718252f2e5e5821e8f8f25ac5b78957067a152c39f87c718592eae16682228f8f25ac5b78957067a152c39f87410046007c3be897f1756256c166822310361e7445687c6975718f46238977065a175c3528bab1839312e59588da989318d461a4c478c7a25dc60e86a511c21d5c3d08944988b177c621c4190c1931060a080ba971b008c01082e317192fde2608bf696df2dbc61f8982918724dc4614c3f804a0084617c72d185e24aa615c025003e30aa3e3c025004214723cdc0730f361f1a3cac7c30f2a231c2c24b6f81c22dba61ec6f50b8130ee61187549873239c49f888a986f05042b34c35983a25da601cc030a3930ce4568c319276233a5bbc025003e2dda5eccbff111d2dbe4b58b6f0a8630c25e3c88d10360094011801f17b2087c229895b09ea2f1a5b7c0d916de25aa618cc3112e52dbe5b78c31804a008400f81a102121f7c617c79d115a1472313c6270e4930b63b88986985713d42294c298aea17025b7cb6f12e5309e0a0836e90471e944114c258d721d5240ec92f1039308e5b288da98432e145934c1f8afa1d7260ec02500462d5a5f5c69517d5306e3528c198bae183260bc5d70c2530562eb86a50c1d304e2bc87589823137c38b4c0f8b4a303636f8766981710cc3144c098eaa301e5b288cc972f1da45cb876a980b0aec0434c03915e30062e18bff8f3e234256bcad712792ff631a873a97f7103c3064bf997ea21ba5fbc4c30ea92fd649d884297e72d4c3aa4bd9804a007c5ec845309ea25fa5f8c58b0a712fbe4468bed927623725f5c69700d9206655a881897d3235c3f24b3b96761d5a5f3cb2b11992f96352875697c716543b54be18c821cea5efc84d127e21b25eec79f12591fa649b87e897b724b4497887097b318d4321897703f6256a5ebc87117ab1e7c496872a97a7191c5ba4bd1831e0efa5e7c759099a1d5a5e6c2f506d11fae49c87ea9797008c00f81fb044625dc166863512fd2f262ce896e97832f044204bc78c8625fa5e2c72d16ce1d625e1c52709961d525e0c7a7177f24f43ac4bbd870e0da25ddc02500422ee62848518903f1e8440f4bb78e42210449f891a976b166c246856697671b2c3b44bb196ca21025d2c54317492e8e42687a717452ebe4468452975b2ad44204bab91ba183c5d4c79d11d12e9e2ba8538974b165429c4b5596aa207a5d1c819043d2e862cf853e973f2ab44264b9d8d3618aa5cdcb3506112e661b9834e90971e944254b978b4e1b4c0434b95972222b25c9c7a7127a1d5a5c8c79d171f24ac3964b8d8e5e24ac49d884306192e2e3d188b297131dfc39f4b87881e14ea5c2c5191707238448a88b097030c345bfc8b316fb235c4244b7b911a2de649d88ac96ef13d435284530eae2d944454b7586761d025b9c5ff16e32bac4234b6f8a72162c4b74b6d8eea1d3a5b5c6a516d31cc43ab8b6792522d9649f893c96c71cc45b0c60d165624a25afc5ff16032c043974b5d925a24bc4884b5b8b3a14fa5acc4170c192d5e2eb85fe96ab24544984b53955a24f25a8c92710292d3e3d38858969b0b945a5c02300420c325a4c07316821efa5a3c7a311252d163c487e9025d2d0e2108527099a18325a0c78d0fd604ba59fc5270ebe2cf645d8b3b925e250a59cc4330c5d220e4938882966f1b2c38b4b358e5e2bfe57f8842966710cc2a3853a96631fbc415c90710552cbe17181fb061a184c596c841165724fc4734b29896a01b2593c4050bfd2c962eb85fc96471de42a8873e96430b8c49e89430f4e1e7c420886d10a20c2c1e680fd06612c5e26f8b16963f1b8426f8086963b098433b4b1b8bb219ec32d4b19840e18f431748f3927e23ca58bc2bf010d2c563bb8766962717b400d4b118bb2198a587c69d14ed2c36307821d11ce24fc40c4b0b84a20daa584c3b7076a021a583c515081e0fd41f94b058bda1c92581c6d10ee61d9a580c8dd15ff24ec4954afd8e5629f257dc0e901ce2bd257cc85315ef24544764af58402080c54eca9d000d2bce3de807295e302f428b4aef816e1c92576c3b70b4e1dba575c7a111c12ba6070833095cf101428a4ae583f60cba571c5290a2e2b8656b88b695bf1e74421830a95bb17a43924adb8f16001a56cc51515af1e9c4554abb800e077c55d4ad58ad601b2569c2fb05fa006a568c6710cee0a44256806c959f1dc43b54acd8f7e2b2e02c878d0f652b2634e860e958f1e240618ac58f0e001a561c5ef091e19d2560c5ef0be2006a55fc0c9157b001c55dc0590f0e24dc3d84ab98e5e0cbc55bc929156b24fc4264ab38ee21d9a558c7710ed12abe45b8aad8f4e2aae49487289553225c49b88a2954f1a4c348806c954b0eac3ab4aa3886614d2550c40514a110a62148a9f89120fca54ec0730f1624e43df4a9b8f7e01ca54cc91b127e24a254bc3eb07d219ba54ac0290162055c0a1807500d9) (q (ReplayFast.packedGroup 6 0x262c4a88089017e031455e4ce78c6a2cda672c38713a6338e17587208c230b8439041b3923a073c4f585d9012e024c30889e7036627cc31e8239047e07c439b833b139e0b8c67189ef0cf6339466889db0a121c82668c54719a1339646e85fa99c7026404b8b370e2e27dc34d8ce18742336e1978627967621420d9c61113ce23740e789eb012e024c03b805d0366189c11c81f1040e09944f588dd0c4e1fdc4f78b3713ee026404b807700ea1cb449487a7109a24f41df83a1065e1d5c17082eb0d36274c38987170e920d9a614c3a106691fde2ec867b0bf5189e2ec86390bf619ec4f741b38c2227ac31389ef0bf20fd44f388dd0bb206cc3fb8cdc902b001c409881192721e2a3fbc099012618fc219846e8ab706841e941b399b6278c394892d0f3e244449487a70fee17e44f38213039e262c4a88097012602244ed81b303e206bc11c863f13ae100c1fc84f50e021be4138829d0d4208144088813102a1e243c687910f621e2c3e08059000e01cc0cf80e7025215ec1cf817a8367276c0e783f50bf21ca449487a7109a22dc2ad80e1138e039c07489e3125a1e7c48888d110e21c9c47a85d91316254404481b3065e0e4c6708339139e075c0ef83a1073a27dc6718ce5078a30a437c84ed00e61efc56dc78d07fe2b6a614c69b0dea30a43b74ce58df61c041e986a1093e067c566cacd00e5338e1c983c107861bec34d876f0aea16f2670c097012608fc31f85548367084c4c5895105c60ca40d9862184ee187613883ca8ab7276c4f1855b138e338429485750af227dc30e833906660b8c4e7461d812e024c11a823f0c4218743b7872507260b8419b4ce18e3e0cca2adc9db0e4e026404980fb0ab60ccc31f846f0e3e337e207852a99b71ca449487a7116e17e44f388dd0bb2336c31f8cdd9966275a66dc3f50132024c66d4627839e18444f383f50132025c049863904721cc449487a7109a22dc49e862713c6336e20289d70a9e150423789c713b6103c2848cb181c214aa313cb3713ee07c41d08c5318ae0cbc19a857513b60b8406c8626836706cc17582ef03c2201c3c48787104a001c1ec865919621982665c27704e20f4a308c9eb0bb218444f7867b0d3a084c46e81cf1316254404b8093011217ec66489f30e5224a449689330f4e1e7c3d188e712221f94307860d0df21bec0f881af07ae111425f8271046a336c4e781e10672201c40489c70f121e3466587870f56001c02480bf020933261fa860519a2026404b809300f201dc4c785470c8e08e4664846e99b722b44c5895101121ca4494892d0f4e1e7c42688e71222183c30686f90df60f5c24f8445097e336c3c6878b0f66001c02c80c10a1a145a66dc299131602243df888100e6108c66ac39f01d2330617183308c23073c6608610893b198c32d849d08f533064f58cd50e6e27cc39489290f4e24f46608cd98d5e318a66bc19b073e0f4266ac5d9012e024c11a823f03e21ccc4f9872912521e9c473860f0d5e33063b989f68c2318140e789eb0bb2026404b809300f201dc30886790e2a1c6434d86ed0c8619144f98cc1046a334e0f88cd2998327cc2ec872f12521e9c473860d13ae10644ed840f198214fc4ef81150ad215725dcc0c71771184646e89eb0bb218442fd4cd38c1e2ab655688e68c2327ac2ec81cf07ea1844668c40513ad333e1b983cc999b06840834ccb9316254404480db01ba2bd2308c6050132025c049807900ee263c3228717047211bc34d81f1081e184447387a712521cbc4f985471993084400c8440998f15a44ef4cc585ca0dcc1844cc38bb202640498b250bfe2c9c33d83f513ae27bc322846e966f026404b8773166d330620c89db197f16744ef4cbd8c7e18a265dc7b100b132e62a3855313b6271c65bc509196b031c28b4cb3880a17ea658c2a3049532be1748ac4995b2e142fd4cab8a4e146420783f508dd2b163c48ac49953162c4ef4ca78832149a652c729018e3286650893299471c644f74ca19716145a64fc0c70615327620285fb19372e0c28a4c998eae1d64266857f121301cc35e87c5119224223adc39b0eb5225e49b8896992f0fa4254840a992b175c2ec8a850d862a2a649c0b701e53246367820b0c55323e255849098eb10ec63a4c8d8972322e2b8806c9913006421c86290c5e1b3c1064c87990e29442a18a4c990f151c2a68a5e990b12d42054c838d9e1c5a640c03b007e14fc4d34c7f8086042263ec5670a7e02d42b6814295ab15b456a4c7b886218a263ccb950a3131de48a889098eb1b343144c738baa31c60f8863298df103c3194c6d83e20cba635c3ab1825189e313853e98d30a741e84c3f987e1f1a633c72d17762de44954c65977625aa631c3a10ead31862ea81f10c55317e3d188e298bb0cf439f4c5b867a1cf262cc5e90c512f2e3d388b70a4d2f2631d8c348f8f260c5e487c712be2f2c4b5802300420b8c18688490f4622cc5dd4c2d8d8a2c525e5cb6f12ae152c39f8b6f12ae152c3e3895f0046008419f895b05c60c34421879d10361cec011801f17952f264c18bc9185a1dfc4b94c2d8f8e257c011802105c60c3442087a7127a30b462bc57918a52f264c18bc912d5315649f88da97932dbc4ab854b0f8e257c06c802300420b8c18688410f4e24f429c857518a62f244c34c5387421d62628c5791826) (ReplayFast.packedGroup 6 0x7ac655c1c30e49328e0d989eb0bb234cc651864113de19ec6a34ca399561dc40d989eb0bb2328c6a3c5fd11c21e844588d1e9a8b2eb41984d3f978e2102655cd330a9a278c4f589f70af232ac69f89ef1a871a7c3aa4d3f9a6627dc2a689e30af232ac04c80971a7d32ae2848099012624f44a187a70f3e22ac45d8caa9a83103c2374d3f8eaa1a6c3be87169877176433d869f187617f2699c9d713d606cc6994d3d8f4e22dc69dc0e10a5134e620c877713d6176445b88e70a4e18342ba869b0ecd34de3be8ca29a67176469b4317836627ac2ec80bd062e271c699854b0aa6276c4eb8d378a1210146104d3393e627ac0d98317138e176469989db0a92275c69acb01164d34ce4f98d31817a34be394892b0f3a22b468f4d2d86761cf2692c57913ed347e284851699cf016423d88970f610c5e692831701f606cc4f585d91a3e339c18d89f29a57142454cc72115321cba673c05f00ba016c4aa87710e9e1a6406b80d3002a005c17c872519ce17ca68fc9df13d617640d980fb1a4a331c05e807900ea017c02d895501a6005c05884930ace16c469589f319a2347a695cb011a4a06cc4f58d298bb217f2692c0fb13d601e402f805b12aa19ec4f78d250efa1e044f989e303421cb4496879f11a215cc2de80d30aea005c0588d278926159a692c3171a4719e43a74d218ee61d3a18bc0fb017a27ac2ec8099012e016c4aa8371062e27cc69086790cf627bc691838713a61cbc494892b125a1e9c3ce879f11ce24f445688711a4a27dc3b987150d361b2c06989e70a2e02bc3068509081e276c5ad89de9a4b026404b839b0eae0f3434d81a10e2a1e044f14d23862e27cc1b880bd0366348a690c31713e606cc6904d23939e2cd41884d2193d621de2ec831b960217f218bc0fb017a06cc4f585d900b6255418d89db19a2035c0698317002a005c43b8d1f8c02345647087a11162147243bc9eb0132025c33c867b13de1df438c863510ed0c6e07d89eb0132025c02d8955063619e433d89ef0efa1c6431a80d701a60c5c65fc015002e21de2f98724863702f40d989eb0bb20c6c65f89e28f4b1e9443b431b81f606cc4f585d90636345468ec93d0f4e346e46d85fc863716d428f81b313d6176418d85fd11b61e9c47385570c8e190431d89cb13de279c34e8d08863706cc4f585d90bfa23843d0884706361cf268bc6af0c190c6e1b880bd06360c444e74d158efa1dc44f789f71a271a7c683c5790ea932fe2a689d70a1210145c28600836727ac2ec81cf03661e743ef884f10de23a45c889f3197e341c4e581dd139e344c17a8387063d344e2ec81cf1a0e272c0ee89cf13a6344c05e8d1513b6345c4e3855313ae14242028519115634663d3891b19c5345e4e589d31a2602f468a89db01c2345a68ac5430a8e152c4f189d7138e068463f4d13839e02540498323064e0b841b8839506620cbc06c8215023a0f244e381a119ca278c2a189da997f2e444f981b30f3a2234437884f0fbe073c39c8cbf139e0cec19e89cb138e344c4e9839505d60cc419780e103e2085410b81fb13b6279c2a1854719a2278c4eb844f0342103c1e481090c5e0dc405e87230649344e5c889f303661e744278cbf139e0cf44e3833b13961f7c0e782f51a2a276c0708d131a2f041408180430342275c2a689e29a2b06cc3ce884f172227cc65f89cf05ea0cf44e3833b13961f7c0e785430a8e278c4eb81a100860424689c0bd1a230e1c1924cbf8e721cdc0e78097012607744e5833f0472271c0f882e306660cbc07083930742276c4fb8cbf0ed5343e33d869f0df21d5427a857913ae151c4ed4d0d85d60cc2685c7150d3634260fd860e9a0f025c0498235047e07c4321863d13de2b244f34d0589ea1c025c8cb910365340e20c861299db1abc3074ceb865e08541e54ce98a1e2b12672c2e119bb0384462c395066106ce3c681b3139607744e7891d115a073c4f585d90a1218444628af1064523164f588ad123a06cc4e581db03a607744e7878d11ba17642848611039e1f944e38cfb19da145c1ff8ce88fcb046467283248f1b06cc4e58ceb13e6074c0ed88dd115a27ac2ec89db0fca15242a28cdd13ae278c34085f90e5e24b43cf887111a2262c4a880890a3a1454051850b000e1e1c3c587890f1a1ec44628059033e054c2e185bd079a13a41d0839f0b111f9667581b313b60d1c3f24cff83f6184a66ec54919b91f960d989cb19d627cc0ee89cf115a073c3f289c70a92275c2028cff017a1472680c50b0a1a2af267fc09501260474193832301b20e1c17089d3072a2ade3978ab706611f960d989cb19d627cc46e88ad13d603ec0ee89cf03a6076c0e78cef06e233ec3f2898f12aa02f4674832307aa33f617b82f9003533ee2ec868119f3101c2fd47e58fca278c2a089d719ef101428e47e583421cc449689330f3e1e8c43887e507a6086c0844cef80b6255418f832705f2034a676c5d919ed33ae0d989cb03ba273c0e981db123a237445681cf13d617646758ced19de276c2a589c719ef17ec340851d0a2a142c6744cef99de27aa67ac6350efa1cf2679c331020e33c6426893f0fb933be2ec85090c22146405e832299db27ac2ec87370e7217ec651c099012e19e433d8ca299d706cc4e581d303b622b466889db080a275c2a989c7080e0ffc284851719d3))) (q (q (ReplayFast.packedGroup 6 0x53c02c4d378132025c38b87470e251e3604c80970efa18d438b46ed927a25043d3879d11b624a439489f30efa194c04c809700f201dc2ec878d0c8218d44eb86ed080a364c38a478d8bb2194c28f8d370e761e3466886009b0f32a407b89e313ee15d46c34d958132024c02f895508da11cc1fa8d8311ce102c3d38a9711b6364e33c85fa9b0f361c3c889f29b2335fc3d0c7a10e51361e6c389e71b1e275c6bf85c98b9223326c7c09901263636219863b0a8e11ca6c3c6a50eaa24f44a187a70f3e233449488eb1afe275c6c3872913e6360c6c5c5470e81361e3528755127a1e9c4668d7f13ae24a46c389cf1b121cac4f94d89867a35744e34d878d4a1d544a1879f11d624f43d389291082025c04982e30e5627cc6c18d7b03e207ec4e5833f0472271c0e78d85818e0c326c1c647139636062eb8d089aff13d42dc4ca9995203da6bec1fb0e42183c5d4cba9123935ee1d08c53065e35de4a18851925e21426aac943194324bc4754c9b83ba0c245b88b26960f101464d860292371a2c376485999421cba2e2c5e90cdd03de03c807501ee17142d847918e5a24a42e4c7a7127a314a07bc07500f217142d5855f13b617242ba898f12aa03dc3918d5513e621643c882f90036246c396479193e61c8c1708575131e2554396891b15a61e4248dc509125224ac3d3879d116e22b458385268f2327cc284857500ee01744e982630e5a24a43c887a711ce246c6bb89eb0cee1a6c36a89e71af3175c100860e9aef179c671485993e60b844ed8575035a0bec17b89d30e5a1e464e7850913162544494892b0f4e1e7442c88b7115a14a429385151a3e027407483d70192001c3c787910fda04bc4e783951ae30dcc1a84d5593b6142404a809300ea263c02d895519ca35c400a82f701aa273c07c811d138e35542ab4d718ee21cf439189db131e25546998d770daa279c57089d708b6154c23183f3138e35c400d4d778e4601dc02e87690cee0d7c1314d75883235ce27a8527116e1e9c46685b899cb1c8c4ed8077131e1ce46728553067e275c6b9820d0a122b8420289e70a2a18bc455840f179535ce4eb872313b601e44c78019038e10f43178ae113cd33964ed8509138e155c6b989cf05ea274c69d8d6f19c935ce2848d549ae3142417c89cf1aab355465c4d6f917e358e46b885481ef01d403c85c50b5615842e4857501ed34f608c8115017534c6671832f123a24ec4274cc38f4e246c39047e5802a005c2f947a3917224ec48e40f78e4a276c03a898f0fca27cc3b887a315ba2b8c18b80bb1a661cf408a80f68f471e8c4f14b13915a1e7446785bc8f47279c4ed8ae113ae154c58989c70e72191c32081a1139627bc16685bd119e23543ce87a3115a21d468f83d306e23562570c509083210142938ae10a292c4e04c809316260fbc1f5846e962702640498079131e017c4aa8441081611ba3f2c9db13c61c9c2ac87290e4e175428480950126263c02e8955125224ac49687a70f3a1e7c45b891b115a237446885290a4e347c28a85b90b7a036404e840f017a0f5c24f819f0176047456089eb15c6279c5898b91198607ac3f28342962727ac4c58951011206b4003878717221e2459287b10d060162571c98f12aa17ac58945c58b8a17264ed85c913e62b8c28485751a62271c3968d3d125134c604a80931a62047a5ffc1a10e5a16f43d0cbff1259172603c80750f4217243b885b08f431cfc57189db0aea02540498d630b921e844e78d6f138e047c19f80bd13960b8c4ed81dd061a21243d188b31a3d311e6238d1e9adf1e846af89ce9adb103c04c80930832275c23683f51ad307745ab47a18a120cf419d89c71396038429488b7117a1e9c3d088ab11da1cec6b48ae713ad35ae16682209ad30264049863b13ce175c0fd85150c260fd4207846c9ac72b8c4ed85090aea278c6b189cf067a271c6b3c0e1034214a445b87a7119a16f26b1c0950126357c4e3811f067e02f44e58d1f05c622cc3d1884903ba0c326afc509018e355468f4d5d834216f2571c57500f201d44c78ae30b62358c4f987711aba359c07b4ae381b2276c284857515c6357c4f94ae38aea17246ae89cf01b2276c2848d67138e031c5714d67939e03644ed8509012a024c03a898f01f20b8c00a80af016a02dc092833f1396359442a87a3117e14a26b2c07700ba0ccc19881fb07260e841ca89e713ee274c3b4836f0daa09926aec095012601d44c78d5d1ac627cc07b833d0249358e06c89db1ac314246afcaaf0a51357606c89db017a14245714d5b978e24a26acc0bd018e0c844e74d5788e6275a6aacd3d115534fe69f830a9aa701dc03a83870771354604c80970d8a1a2c38a4d4f8a2a10144eb8cb91a9e273a308c9eb0bb206cc6998d510bfa236c3d3891b11ce352404c80970126017c4aa8777166e1c5c4f3869b0c1a103c20c89d708de102c28483eb0c221c926a8c67b1a6e27ba6a7c33b1396353616686fa9a9306cc4f585d91a9a35244f14d4d93ee27ac69981b30bb2026404b8579187627bc69b85fd11b61e9c49e877d0e2e1a6c6834d4b86e20c226a4c54d13ae14242028c9b164d34ce0d989eb0bb234cc2fe867b13de190459389d69a8f142428a4d3391c21e8445888db0f4e246c39c831713d6176402e89550a12145420289d70c8e32e44e786110646) (ReplayFast.packedGroup 6 0x22403c805f0e5a24b4494892f127e250c4268757066a0cc434d82a703e20bac64c863313a6194c6dc8ae29beb0c544f78dab13ee277c07b8d370a7e03641d0807700ea01744aa898f13ce37d43a58747077e1cb44968929125e24fc4a1884d19b21d5c19889eb0d360bac6f089d3158203b47054df593ce27dc6fa8b689b5b21e442b4d379b560c544f78e271a6d2d865b087289a6f27dc69b869b1c1934de4f3840f13be34dc3948931125a245449788ed128636b43a38df5183136b64f3840f00ee01744aa898f00f233644f58de10baa17bc309843f03f636b26f0c7250cde19c424781c91bc1389e4ef80f700ee01744aa898f00f2017c21c8e270e4a2b4c70d856709261a2c36186710392098a713c61b0c4a34da5b0c5d716c1389657b860c9b570c544f789df01ee01e402f87731aa237fc3b5876713ce0e4c34d8dab0e5224c44948915127e23b4426860d081e14d429f8c4101b201d44c780f30662152438f8ddd13ad36660798c41802e02d469343159b321ca4495893b11ba2e447128d99062a1ca4498891511da01dc03a83bf0be2263c03b85e90422279c2f7895515821c8c2ea872713be03dc04b809300ea01e4713853f081e10fc309854908b607ec4e5823d04720d1418e8c410771389e4aa898f15821c8c4ef80f700ee01d405a8567077219a433687670e960db2712cd9913be0c54394892d125e250c498891511da24ac49d88dd1c3a175407b80751c4627dc3b7879d0d362e442f4866913ce2fec63e4e239c3e1d5a710c66d06dd387e352869f13ce17a44f54e1d9c3e0e4c3ce839513a50c5618a872501ee14fc06c82e10e5224a449f884d1c3a0cc41c9879d1c3f0e844fb479d81ee1e743b54e1d8a7e036417088c513a50c564ef856913c6103c18a843313ae13d43948931112324544488ca49c3701d402d80b902850c5620789df0ad2278c6cc87291262245444888ed0e4a0c5421589d71c2713d4652c40508950c564f3840f0e4e263c03c843f0a92116c4e383150e3632947094315812e024c30981f103f6272c11e8239062a0d1270cc6f507a1385e1b98c9a9c2b1a6c3384e13939e25544c78cfd0e49384664987249c1f1a94706c7291c0b24b4497894318c5366607b85391c0a27dc394892d125e24a449f884d128603641d0833105c21d5c5b5869f1b31382e03a898f01e6324c703c0b506d1381607b89df0ad2278c394892d125e2344494893f109a21c4498891511da24ac49d88ad0a6a14e406c8e0501da381c1988393072a1dac704c79d13a5381e4aa898f05c21c7c17182eb0a2e273c4e980bd070e1c9419283ef0386006a702c075131e01e402f89c701e6324c00b80b50ace124c20781a10b8613d44eb843313ce1c942ea86690c1a1dbc37a839307a1380e27a8e018342170a6ffc7730d961d9a6fec5270c1a37ee57b88bc96cf2d9c3aa4df9887e005c00c83ef1bef0bfc3924df58132025c34d86af0e2a1a2c4f54df393ce27bc39d873f1be6191c4e58df5125e24446a64df591d6360a6f9c9ef13ae193427a833f0df2271c48981a1122a234c2e1491b8132025c03b80791a6e246c38c478d8132025c34d87150f1a1a2c4f386af13d537c660d8d550eb137be6aa87549bdb036408f89c69bd7081c3154de98d4a27ba6f3c4390a6937964a286ff1bc724544894de195a6098a6efc2f90e492df64598b7d061537762028b95972a14526ecc7670d3637644f38ddb883230626ecc6cb0daa27bc4f581b31baf19ec6944dd58d4a10646e9cc4f0ea937460708d3b074235bc1984dcf8662373655a88aa9b970b941854d239a460f2a6e4c3710e9d2e464f5867b172234a26e3c71d065d37161988afb065d1f063e080729b87038420c852a9b831a6c38a4dbf980e16f26decd77066130060d08c009b77170c46ac8d711a936e600b81411a4d36de23689d68f3b1dc43b9879c9b5f184c57d852a8f3b1d2c07b807700ea017402d876f0f3a0d9c1b48db1028a00546d787249b6305046d887248f3b1dd44f980f70ede1d2c02f805b0e8e15cc17d898f12aa2b4c39189ef01ee01e403b805d0e5a24ac3ce88dd1b6627ac373826506d6158c3fb83f5080a0fcc21689d69b6b03641984db3891e2b0c1b285669b6301e403b898f12aa2b8c56086e69b5f19ac1324dad8c8a272a6d5c6cb0d8a279c2ef89ea9b531a943aa4da79aaa18526d2c5d719fd368e38e860e9b431be46cfc93d1b3b24fc4864d9993d62b744f34af38d3a177c30647898f12080c5794b8781b22e1a6c3c2e30611348e1b88d2298ab0e4c62a86fa99532134473832f0c1e0e4c62ac69b0ed12efe0ee8b248f3f315442640f780be016c07b879f0f4f16542ce85728f3f03dc2ba805f00b627dc65489e30ae6157c2b08d8713de1e7c5df809701321a2c38a86c313ce1a6c6cc8d9d0f4e24f46cb4d9d919a236c494872913e6190432189d7139610142eb85bd0bfe06840ee89c7139e366e2a58c5c977f3664345807700ba1d2c383877d0ce619bc4f981cb0e461ca4131892906d21e9c1c98bbe9b331a2c04c80971a6e1a6c38c877d17e627ca6cbc3a10eb91e7e4f589f71316254404486ed0eaa1d6434d82a90d6a1abc4f3878d13e61ca4495892d0f3a1e7c45688dd11a216f40b680730f7a1e243d88d370c6e275c2ec8cfb080a2c9c659851d04f2)) (q (ReplayFast.packedGroup 6 0x17fa03cc0d90a5501d62eb8509131602244a88729172a24c449483f507fe245449f89db00bf23b445b8b431b5d016e1b289ef062e279c2eb86ed062a277c284856913c603dc03b807900b6273c02f89f70dd615e43528ae11bfa18444eb840f1a8636544f5405f93de279c3b8876b11be354c3a786791be5016e2eb8509012a024c03a805b12aa017c45989f70ee21dac46f893d13b6183447488ed1276245445688bd0a2e14ac05e80c71bd924f62058c97002e0fac2b3872506c2050a459c5d70a12026404985790d4a2b844eb8dfd081e276c23983f50c8e14544e588b318be35b2486caf9065d22ee202844b16f61452376c6ed0ee2277c07b876b07260c5c4f3836513de237c18a856913c6142445d88e911ce24ec49f88dd115a243443685d70a2a10144eb85531972271c4e788af06e21d3c33c8d4f0bfa073c67748bb86ca27bc4ef856913c61bb43b880f70ed60e4c18b89e711be0c5445d88ad116224ec48a886f121e23842eb8dd913ae154c4e388af06e21d3c33c85fd0bf61bec0e782cd1992272a45dc36513de1bb43b880f7062e279c46f88bb0629246e0e78b249177142404c80930bae183428a840f08320fd44eb8d8308dd22be0d083cc8ddb0c544ef856913c60d9445d89cf1236250c49e892f127e22bc4668cb90dda275a48dc315062e279c4ef856913c60d944fb85791b5227ba45dc315062e279c4ef89f706ca15a44f1857913de1a946cb86118a1202540498943127a24bc49f88af1176233428b85290b7a362405e80fd01b204744e34365862a1df448d8d510c220d9248dc9df0efa0c542b489e3062e279c4fb891b0af2190457089d686cb27ac18a8509062e279c1b2864113ae101456c8d3895a71ddc39d4ac1927e24f462b4a95859a1c024edc0990126103c20c8db68c2b07ec30a49d3859a1bfa46fc69b0d4a1d9c4fb488f91d218323cec2f50e490c5e4ef8cc713c6223c18b85e9062a147c07b872511be123c2b38e1b1b660d843a3879d0e761cf46928ce491bf14242f4851f12aa263c03c805f0816237c4e789d313ae10f420286290a2a1b0c36a88ad18621bb24e9c5090132024c23a846f0aa632e420789c71156038449f88b70a55237e4aa898f19f9224649788ae911f18ec4eb8635062e0c544ef80f70ad2278c28484050a2a22b449d88cf0dda1dc43c6c6d50ecd1bb64f789f70af235fa18bc31513d60c5c31a863b13de275c2ec867b0a12327218bc31713d60d9618a89df0132024c2b489e30e7614243b8877d13ee27bc34f85790eaa250c49e892f127e22ec46685271afe103c6ab4317862a277c07b878d0e461bb418b8ca3111e18441b2488f812a024c3a58737023a35644e345c9834217242de4857925e237a3c6c3151a661e3459b8d488f1b0c544ef8d330a1215a44f189eb00ee01e44f7878d0ee227dc37485790d3e18a43aa840f189d1e3607b831506cb27bc28489eb00ba017c0d98ca30cf61a643a78365139e031c4e38553160e275a1b2c07700ea0e1c1dc876b1a910c5607b8075131e276c18a89f30f1a152c1b2853f1c22276c07b831513e6277c1b2878d10ae03dc4ed831513e60d9429f87230baa03643c6854713ae152c4e38955131e2b042f880b5015e334470e888f164e073c44889cf05c6031c1988dcd0a3922464ed80f7062a27cc4ef83650a7e03643c6854b138e15a44f1832506460dc43a583870676274c4e581a1079a0bac5ef8d64911f236c470893f122a213445885150e3e0cc242bc53f0a9601d44c7807900be3662376c07900be2b8c2f48c4086cb276c18a89f30f1a151c4eb89df0ad2278c4c78079081e0d942ea83ef087e389c2f489ef13d613d4668867b08962fbc2fd4365881e277c4ed80f700ee25544c780790e4a215c2b38e1b06c20d94569879d0872279c376867715861a2c37546ed93ee276c18a89f30f1a277c2b489e313d61abc44786ed18c5223e4fb86af0bbe27bc30688e711d624fc497890d1286343a42bc9df13b60c544f9840f0f1a151c4eb854b138e15a44f1898f00f20fb421f8e2713de13d4668844b1802223a3c6c31513e6277c4ed80f700ee01d44aa898f0a6a1e343b8876b0772215c392836111222b4a42bc077062a27cc3c6877113be276c07b876b00ea01e44c78767077214d439d861f0e460fbc21f86411b621b9c33485668fc324bc3f0478d93ee03dc4ef89db062a27cc2b489e30a6a103c29c8095012601dc03a805d00b625544c7805f077e0e843c6874b0efa27bc42b8741152a1c942ea861b1c46387c4f38be59c4a251254ac0b71926049406a82f505ee2a5400d889187da159a42bc9ef13ee03646b1833110ae21e44a4889117ca279a448c40f1b1e275c27a88909ac70b8c17589cf13a60cf470548919122214a3c6c0f713be276c18a89f30a7214d420783a101b215a44f1873f0e761e347138d8f0c3627bc4eb872509ea1014170844b0662224e6b188928f1b103c06c8075131e279c6fa80f3067a0cfc4e789cb05c607ec1988853122a23b430a878d1bd137d64f3840f01b2263c03c805f002e02dc05a8df5087e274c32082eb13de0cc457c8c1a9c530f345ef83309beb36e41b787251b6b19b42b34dab925e223a69bc3931b6932662ef86af1a110c564ef856913c6276c6d589f7062a03dc69b853f01b20e846fa86051316) (ReplayFast.packedGroup 6 0x1ca3dcc05911921ee2645c71b0bf5320637d8c5f97aa2442489c913122a234a618c7ab102320440034c0585360a641974c018d4a341a5f0c71f1a752ea6323873c8e87191c2a98742972f06fc0f74b91838e07141b34b7b9b3e1bea59dc04b0aa6048a59bcb3d1a752c262a98740960f1b543b74ae38d5e1d5256cc26106cd2abe215853a93ef0bd41b349f385fa381a4f7c5750a6927ae215853493cf16743b749db89ca11b2473cd9d11cd275e3238d8a82b30dbc1b3815915a1263e03980f70f5121fe49b887e91d724bc475860e93170bac1d58350877b01a4033869887770ef404083ba92a30ecc2c18758927b3684552492d967623aa48eca1b14f629fc52082cd07360f2a476c56f191508a6115822908e923862bb85c1108712fc29347bd80d201ac1c847b186460c7c0b080d2896712cc280478b8bae327218ac7b113560c523c4c2eb0e070e5419746ed8c8634b218ac8e1062a1ddc5cb88e10eee22cc18a86ed0da60ac43b385950f7a190c3d8884314da1ddc18a88b311c2210c3c487b116121bb436982b10ece16543c587150d1624745138a1311da0b8438f8702923b1ec417588ed1431243648e872091db07ec42186ed05621b4c3bb83150ece165447088b30f161c5434586110cf21ec4654893f11b623b2222c4450b7123b646f85fa8ddb0c5447086ed010d1c0e30886790e9a1a542b98163064a073c18b85fd080a236c68c8a3a8ddb1ddc2d387670d36062c616831511c22c241c987b1108622cc37685390a7e152c207843f07de1c9417087031a420c4c39e86430c2229b44568a188e071a6c33c87030e7a0cec3088a19115a294c5038405008617ec5f7844e915b07ec486860c8f63238418a87770a3e16743b58767185a32043698087030e062c2b3853f0ad622b23c4c84311c21ddc45983150a3e0c043c4859d0ed61d9c6408b090da6021c0c586ec8f13210c3d887889087238418a87770d9637fc5fe86350ed2169c29786310f6700f460247b191c20c543bb868b0d8a34843b487b306b62c243398013191d1e26470877711660c543d886791a421e2442147b191c21ddc18a87b10f131e2446ec6d3076a1da23c4c9ab0f111ec63bb88b30f62152c46e48e18b4a2c0a46ec61111ba237e2028a4e91bb17ec4708915116214740638a02916f0b5436987168f631ddc45988431a421a2c33c8bfd0e76190c38187670b3a0b8c3d88373147d22ce2a38be090871ecc36986d10d8a0c543bb851f108616742b5876b1902021c0c3818b0ace14fc456c3ed0925210e0b288430eee0c543d986d10da60b8c36286cb06e222b403588b7136626dc2ef88b2916f021c2d3876b03162e942b948b39346326c4cb48ad82ca0c041c8484d9356021a421c777062a1ecc36883010c861cec2a385430f161d343dfc71902ca0a241c847b3862a1ddc3b387690b2a16942d387b30e76151c1dc82b10f7b1c4438b86950a011ece3bb83150ed21d9c2d285a70b2a19043c583b905621d3438a47b18c22286404487a39936294a3c5c4b10a010c5628f83148f13021c58485a70ed502260ee8089177d1e1e4df80868ddb37e429f46118bae1764540424399c61e8c69d41b388321c845d4860c81ef24dc3de408996e20c2203cc3e9092501de3068c4b0bf5017e39087a30a4d017602f805b13e6277c2b483150a12147c04c80930e522e5402e892907ea10144e38559127e275c23688b7081e32c202ec9e7062a277c284805b0ad2278c4f98099012a024c3948b95125624b449483f5080e10141ff893b125e24fc4eb88dd115a210c46888b70a2e02f403b857913ee0174236811f081e01e203bc9d701f6279c4c58099012602244a885270a5216e42de840f013a12fc0a7846f084a18fc44089cb12721ecc3e7878b00b2032c003807583b20df4173830880bb277c02d89f301ee01dc02e8955131e37fc4f78b910bd21b543b387471bc1017e18a850900b627cc4c5808912a2175c03a8729172a24c449483ff122a24fc02f407580b627cc5578315081e277c02d851f0ad227cc4f180750aaa15642eb85090132025c0498729172a24ac49883f5080e24ec48a846f11ba22b44768517048627dc30887731aa219140d989cb0bfa19e46854611862a016c4ef856913c6147c28489f300ea15642aa840f172a101c049809907ea11bc394892b127622b428b824313ee24a449f884d125a24bc4688931122a23b446e841f0842175c30289ef0c961844294857b0dda183c3c38789131602244a88339139e030c57a478983e2175c4c58097012602244a88235039e17f434380590f121ec23c3c98b011225440608af48ddb1ca4496892f11a221c44988915122624ac49d88dd131602244a886a900e61efc49c87b30dda170c37886f5164a332c02c815307a51bb604489510b6e067c02c868705961c02308c0bd13be15a44f18315083e108407b898b012a024c044895101b2149404e811d0b7a0ce40cd89cf05c62bd4307832f0d360e4c1ca8e090ed9090e4f98729125a24bc4688931122a23b4495893b1002107c21080fb0bae262c04489510af214a42dc85bd013a066c0cf824313de1a9457d860e8487110c2eb898b01122544377864509f2272c45188a5126e24e43c387bd0f661f3c003807300b2032c0fa81d705ce090c0dd436585ca0c2218bc5151706)))) (q (q (ReplayFast.packedGroup 6 0x10f2717ca5b059a3412716c67f159538ae396892916ca32fa713c5fd15361a045654e25966a24fa711c5d91065387e31a873c9c3b0bac6f0427d83b60dd4164824504f9386e27a84509c2318ec39d4e0b812202342e04e098aa61cfa703c5d70bb2290c36a8a44909b277c4264db192de26a44ee8a1914e607743968db1125537e6166892e9beb175c2ec8a6d0daa29ba6f9c2e51065237e46f85149bdb1e3c3f6427d8d0609f26f4c7d90f81378641989409bb312ac25a83f29b6f17742ed85d7006e145468f8405018636da6e6c037098a36de2128007111136c61728b7917ea20cc18683650bb6177406480c306f22b1465d8daf880e14526d2c78f11352f061cd8bc1127d36863f58a9a927f0dcc49f4d9d94ea29ac6ccc57914b93656175832e9b1f094c33944d389a613742394d8b9aae0fbc29d415984c205626c4c4f309da2b326c1c52901c228226b6c1890289359610586328d1b098434686709ac71a343374d598cee24dc1314d57807e00ec29d4ced8bbe33b26a9ca8d15222a1c6a8c69d0cb134e646b8d338bb217ea65fc3ab0eb1324e1d5834e991328946d28a86961f02042d849c38be216b617b87248b5316b404185a8937f01fc03d85b093771c1c385866e936f17bc39249b3831a03e24d7c5eb0c5126ae5878a78934f0bdc39281c3063d024e190832705ee07aa028c09300a106ee17585d903e6074c12483330376214a4d1c00900160bfa4cfc0e11405266e2f785f10035265e13f8670932700ac0148326931b00fc01e8632929f0c8c190828d03d5252e31d8740927f0b940ee830892770e541e54939891e0fca49bc66f050a19da497c2eb072a07ec197892797be0f2a492c1fb044234ec023492383b62c92490c2e31a71247e2f58c888037260400d491592da2452486c9751219241e4c289069203262448048d792fa235a464c969119122fe4b088be91432564450489d92f2227244cc95d1131221e4b28886910b25c4442408792aa021a43ec95310f900e60138038805f2534017486b803a21aa259c02b0965025e156809680a3009c028404d804e0132027c027009d011e0458046808b022c022404981160122023c031008d01160188044809300c40244087929e021a009c013010d00460088086801f003c043401b9376006a48ac9a7003524364d7801a920f26fc00d49019386006a46bc9b7003523264d1801a917f266c00d48a19326006a44ec9b3003522664cb801a910f267c00d48859356006a43ec98d003501f603e801a80f701ec00d403f807e006a01ec03d003500e601c801a805f00bc00d486b9296006a03fc07f003500ee01d801a80b321ac02c400790d6001a417c86b105d203e435880e80e72324039479791921e5a43dc8c9113921e646488868f6f241c3db4799920e1e623c9c9070f25218e4838884907b241c41e47af920e1eba3c7c9270f1d202e493880a8fb3249c3ec47d1924e1f423d6c9270f59216e49c8900906b24e444c48279272209a404c93910111f3e49c87ce904b24dc41247d5926e1f523fcc92f0ff10f9649783e4906724ec48644a5927612923f8c93b0fe11f2e49d87ca82ab24ec0aa40ad927602b2418c93b10b50aae49f82aa8f9321e43e447bb90f21eea402c87910c51f9e43c87e68fe7235c3f9417b91ae05ea3e2c8d70f89200e46b88be84fb245413e41bb922a06ea390c9250e41200649187208ff3247c39047f592421c82252c8a109490f9643d83e48fe721f41f242ab906a0aaa13ec83304f91fc6418827c8377200c0dd47cb900206ea3e4c805037505ee3fc817a82ab1fc40aa47c58fea05523e1c7f302a902b63e480ac8f771f2c05640738f8a01ca3dbc7c300e501663dd80588f6b1ed402c47998f6e0162003c799000d1e5e3cb80068f271e4c003478f8f1e001a58ec5f1163901de2eb80769913004c6444afb80662bea57ac03515e9324605c8cbe990b1a746224743867e1d0a59dc33f16752ef617a8bbc972f17b46484b1f807e2c7a075c03301d50b3e04782ce834702340d141e180460782102c0350409108e01b8422884f00dc2134425806e109227bc09109ed2c662f68b18808f007c0234045803e011227cc09109f1012600f80488197008406544b385022e5a04bc0971a65026604c84b2962f00b464245078076324a220c03f088110f601f843c887f00fc21f405180720142282c0990a0d140604c85008a07026428242df8132140a069c02901a5035601480d485b3025c16c42dd812e0b720d3c09705bd025604a81a6809b00e402641ab812a06aa027c039009d12a601f8b1681e700ec07940f5807603d2106c03d041903e601d80f881af00a406b42db812e0b6a0d4c0950351083e01e820e842300f4108440b805a102a204c02d08111036016840c83df00ac0f741eb805607aa0f6c02b03d901e62548078992f00b464b4d4f866a0cc40f8871f19be18c26a4c1e503d2099269cc71d05da07842fe4d3384fe0b6a692cd9f0ead3466345874e9a1f138426987169a171c4426a871899fb18bc0f88cda99df12342f486d70cdd339660385c091f3245447c4ce387621d5a668c04b02492116497884491eb24ec47a4cc983120da2346c68d0d1e01b2663caa70e9d32e612c836681ef03dc0394ca9850a0992651c2a9054e0cba64ec3b3191f15fc3ac47958f2a) (q (ReplayFast.packedGroup 6 0xe6c394892b126224a449a8b79103e2ad45b287a50eae1d6460984cd0aea15fc5158adb03a6076c76082a71b293b0607b8a9b1da6216428a840707fe32ec060881095b72ad45bc8bed139a26644af8ebb15363b0477489fb03420f341bb83751d5a02fc73c8ada9dd334345144ee783f628c2772c405089d3b8e31b8c0a9dc310147698b949a1b152429c80d91a193b7e04e83309dbb03dc54d8edd1da6216276ec0c5017e32ec1bc881095b73b6c66185ff05e22b6a76dc5dd0bb620422c2c579192501c60388a7f143627844d68585127d3b663578a788b0b0dcc1cd82e5108221245fa8b4f16ca2e2c4378351069e1d5c3ac83cd02e60a8c266814901ee1e6c3fd88cb034632dc2c24ed794f61a7c53c4ed5996a3b4e285850d10213b464248b8b108e2bac75e4ecf81ee1f043c7837919753b26427894106621d6406c8ba69d733ae4662407180e235126d8c7ad03ea011c10f407180e20b941ca8db1141e3b161b98ea29b630e545128ec9152627d44e089871b6229a449f837305ca21044248bf5156a2d3c5c5886f06620cbc1a884a5079a0f2c07381f302920b24762812e9b630dcc172854b0e7624fc4208bf5156a21bc197893b03f636c2766c50914d13b2e5be8d1e9a37330c68d4ec993ea27044c382e50e5a24ac49a8b7917ea20c43d28e991cae0dcc662830b03a2030c7628395094a3b1e09783509d8b1fb43f7878f06f21e62761c549086614ea760cbed16f23af275fc08b011e088a75ec4050a2a1c6c5934ebb853a0a9c10e4ceb8e5a24ac5bc8cea9d731cb44948b650eb215f42bf875712562fd474c883116f2074401182e507f63ae4285851507ba20ca75cc7930f1e1fbc3e0812f05460d5a756c0f71976101c28e4ceb81ee1f0465d83790f1e0fee28680c310b10de628583fb0a2901c6172839b06e63a8c03883791d561d5c75685790afa15fc6758365109624d475c4ceb80e20de4756857f0afa15e41cd8eab0eae0b941b98ea319d63ae63968eaf85ca26f44f88eaf10822ad45a783311bd202941a84eaf85ca3a6418580c31d5d33ae4948935156a1e946754eaf937a27c46f48eaf109d37a61988ca31bd203aa757c83106a23a2c1a74ead9d5632fa5fbcbf70b713aae4a188451cae3a641728b4b12921e944a0883117ba0e6c1b984a507960d441a7836506160b140d880c30e5204bc4de882b8fda1fbc3c7882b139609321bcc2e513922654511839b06e60de439687570eb224ac2bf857d17ea20c474c830b06a20d3c0618e8a8113233c6bf407180e23aac0ee805b1d7215d42bc87531d763ab443886790d360b941a4856b0ada0dcc45783cb01120b3475e89811d5e2b5275ecbeb12da25644bc854b17f93aee1a4805b0d360b943a783710f7a15b41b2839110822fd41448b4f10de0d440938ebb0d363abe45783cb059a3aba75dc7110e2a190428084cf0acd3ae65e080709d6f10143014eb58a8e3842598c12f16620932757c06314163a845324eab9d563abc5524eb38bb2298a758c0c719ed3abe4a18ead908a3312755c1dd00e13aa63ec80eb06613a9e2a98e109d4b151c23a49cb8a1617943fc4071939625746d085750af2285c56a856d0ad60b941a480710d361d4c1b98ea113f23a8e06388af17f20c2a750c54b0a7214d407780ed0286159c26b83ed0926355c5538e9f8be2095c338407192ba272c4e4895b132a36842bf8ad504d20e6c03887569b430e6c3ac837992921e944a08831128621141b9839b132a256c4e48365094a0de40384c938a1214a2252c37308f3066c1e6437986f20b941368c9280e3250c4228e9912921e944a0883105ca0e6c1b98da107960d441a78365061601c404f81b1025e1fb43f7878f107a1e641ff82cf08f21a1427984a49d3b14243fc4e9b833e16f274cc2e506f63a5e064830a9b4325243d289411062250c42282e507360dcc1a8834f06160f2c04f812f052e368274ac013001e00f2749c04308a53a4634284f30df1389e2ec86b71c4d3a3e0ee86029d1b15d465f4e8b85462d226a2cd4514593a2636186289d0f1a7c5524e85900a2522722ca770d4a29ea6a2cd4514e936c654382cd0c6a2a426a2ce45143236c46a24e5785ca395a6d8ca190e5a24ac5fa8bed0e4e0b940ee8db11d070c3473cc71b0a2617fa6a2ce79197e35145394e818d4a2a9273fcc770fc535162ba82e51cfe280c2a58d450a712eb65d6893e9cff0774063830d108e212457b8b8b0a3a101452785471c2222cc29a8a6d14e2103c60d4e7d96e20c325c0c0c7170232d273dc4f513a539e64a18845127d39de285850d158939d65fe8a29146a0b3449d83710e9e19e46824e73945213d451a4e718d1201644824d4581b20e6c6a2893e9cdf2ad41984e6d87ae109a735c9e513622b32734c1f30f95399e3578aa49ccb07e40fa8a9c9cc70dcc1854e6189ca1c5272fc94317ba39763948a729cb713bc2dc4e598d3e29c272bc3791cab07641844e5389ea25146f189d29ca3286c71e8a769c9f2a2427a8a549c9b30cc28a4bcb979624a2725c8d50b713926337874f0956390a722ce4514e9391e3528c09981235fa722ca2d1b3a2f0450c4e4382ca15ca720cc13115e38fe3d289489c7b32fc1d581fb1aee365271dc5df083237f271cc2cd079538de1d583309c6b177c35788331c6725043aa4e3189be) (ReplayFast.packedGroup 6 0x1df451a84f5142228ac16689cd133228e434d86ad0d3e1a943cd8a33146222242f48f270e4a12342478e6d13f6152c1dd8539016e03bc45f89cf0392071c16086710516069a736cf45008621c46d58e6c9eaf151c29a840f086628c430ac6a50eae250c65086149e9f28bc1cd875912921e944a28de314220b344e6899912be0f2c1e8837706ea066c7a784f51a0a1bfc35686ab1eab2a6c7a9c68515953d3e1cd875912921e9450882cd07a2066c1e5837506ee3d144a28de3128620744e6899912be3d3c37f84f31b122b2c7a8c7ab008e07dc1104f4f939a26644af86ad0d562a6c6d08acb1e9b1a143804f4583420f42686c91d147227344cc895f145e284451b8d0d0e5224a44998935156a2d9446a87a5073638ac5e78757182615fc7a28f4b85d60cc46f48f498a1a027442c4f458736068479c83d106ee0dd41628a9b159613bc2e14d0d923a28a451b8a2f14721cb44948ab516ca3d144fd83ab0eb2304c2ba8d0d14553d1e0fd8d949e8b247451b8a2f0e5a24d43d2892916ca24c457b892b10622de451c89cd1332257c50880710f0a1bbc1cd81a11e721d645e7875718260f441bb83750afe0b1476e8a9b0f36000400282f10fd62224485812f08460d5c12481b9036a184c35e4f438d0e1bea7a0c5e303ea183a79cc39b115d24760e88a2500e224743be8a9106e60b3479c4f3f81b2231279ec2cd12753ce679c893e9e771eb43da4f3997ea21bc49d4f378b7205bc2e14f3589e6128c37c4f0f8bca330a48ec1d1144a3894549482b88223cba3d0c09d01d5074603887a11056286c4f089ad05ca0d243be8a7b07360dcc48e887110de21b4422883116ca395c1b28351069e1d645e7875703a205cc1518a9b0d3e3c3a799c4f514293cc6047893a97cb1ae420b8be518493cbe28785269e5b023c37f4da181223622415c7a105ca20ac4e4899507360dcc6d085750afa15e450b8ec513f2152c29c80d91d920cc45fa88311b5a3a6474589490ead20ae3d0882b00e13cae2a587409d5f103c6dec5090a4d20ae3be8eaf1e56250c4a0894910621e94791882a9297154c4a5482b908a0b944dc897f07360dcc25283cb06160d941a8834f1cae0b1404f81d1105636f2795c2e51e5632fc2bf839b06e60b343ab83cb0d5a1a7c438886f108a20c472b830b06ca0d441a7809f029607445984f2b85ca26e44f68a0b07360dcc3ac8c130eae2f3c532854b1d922fd44188e991d153ca627a86fe9e4f1d1c3374f258a8e2a8a791c39b1d570dcc71c4afd89a2140a3d0c7a112862f747558afc9e43032468f4eab8f422d4c7558a229e3f05ac1984f1d8bb22a2a78dc39b1e330dcc4574f1781b22ada78ac5f10e4939b62288e6d1d2531be0f88c6e9e27062405d4f1197ea3b2270dc04308a239b42294aff806e00c470d89a08f431e8453e8cbf13c226b457f872b12562fd441883ab0eae2f3c1b98e8b85ca0c2c1a8834f018605cc7454bd597aa2172787c82704993ae6207845113a91e8665f82e50afe15f42bc87a11392256c4ca8a230e5a0eac55283fb125624a45bc8bf5156a37a46ca8ca3018e32d454d830d035e3b4a3d0c7a11d5f0eac76247a18f4215e42be857f1d720eac55283731d5d3ae6172872b12522ad41d58eb9006600d419b4eb98e5624ac5fa8eb89d8b0b947624f0d808a11423d0c091011a27c43d085c295ff1cb457f8e989e173c144c54f09875e0eb454d4e3785d638da55cc1fb15713c1e2538500939f273c0078013002222fa782c171014a04ba781c4e9082a1142780c1790aee2a6a77fc9350e592cd659a830a9dfb004444c4efb8022241a77cc09d0a2214a277bc6af15093bd62748a9a96df008400f8b6f02093bce22989d49de321245f481049dd7074455e4e738a2202942944e618fde04ba32bc65704990c3e064830e9b7b0b9474c830b018604ba6a2c50d0186145a691caf70fe930ee2eb8c9a978716045e14bf78996149a56dc581189e30923dfc57d17ed01c66a28071147228bc5088adb146e0eac6de8759128625144a3894910a2378c46a87a50f7e28ac7398d5d13f51efe2848dbd0eb2250c42b89451bc625243d2894711aa250447a8c4d103a22444e6899912be0d24293840f1a461a6c3df81d303b630ec51a82cd0d5a0f2c1e88377033636242dc4c3b939e258461d874f15aa16e41448e609877215c4e68999139e257c4b086790d162fac51981470bb233ec2fd87f919760ffc77547bf8d361efc51a82cd18761a9410e8a33146207c4777c5e90c65348e62685090a4e224442b89cd1332257c1a48d23146a1efc0e981db1dde1d3c1b883cd079616e46a3819b033e0b1425f840715993bbe42b89cd1332273c4af89610cf21a2c5f58a33028e176467d8659197617ec3fc83d91dd70bcc5624d23859a348c6a64e758bb228ca3dfc9cf12c215b42dc8ebd17d61394514874f0c821efa739c54b0e760bac19781fb146218ec73a4dbd939e25842ba8579145615b456a8dbd13f60684775886d1ce62e4a775c9cf12c20f441e682cd06e228d45f5874e9ce71a6c775874f06e20a241e6887511aa170c2728eef0e2a39ca777c8b30a8e3844776ca350d4a28c2775c6930d2e3a86519869f146936f64e7896115aa15b42b583490a963a8429c869b05d62a9406c8dbc9dd303140844adb939a26644af8a2f1422))) (q (q (ReplayFast.packedGroup 6 0xb8444c81dd059a3f944728bed1096243c18483710e9e19e46828089811225d27f2c1dd080a0b847478b270cf21c6c3a783711fc93fde004800b001a0b84323863b0c82226444e801b03ba3fdc4728bbf0cf21d3c1b88309108e07ec40f8ff9859a08727fbc823059a3fd60fd821c9fe71c6c28c4fed8bb6177455e4fe79bc6341269fc509018e34fc69d4c0983ba0b347ce88710795016e7b4805a811315a4442405b92da01840148027001a002c00489751fce016c044873f0e96264c45f8fef12b21996092812102fe06a2044c05b12da19944c489750012002c0068fe70a123fcc00d8fed12f23fd44b48d7f11a23134293840f011230227facfe7001a002c004894b0c76228439e874b13263fbc45f4fed92ea0034005800900363f9c6ba88c90aa622842eb8fec9aeb14246ba4ff39fce1df439e8641011225a27f8c68b0cdd30267f38723001a002c004873d0c521df434d8c09003539366038d7e80b725b4332898912ea3f9c006800b0012142402d877d0e6e1cd400d8afd12d210147268d7e95fb00b4013806508e22bf423a4fef83422c4c65b405b92ea142403280610ae63f9c006800b0012016c45082e11ba13fb628482e1106622e469d40898a120034005800915c210144bc85150c6a2de4044801a80b70b84031800d0016002402d8db7117d3fa620281dd062d19964b689750012002c0068fe700c200a401380650ee219947f482f5117e26cc2b98d5f0b42168c4ac8087076a3f1c3b4811f0dc2154c44e8ae112d13fa6004800b001a19947f48feb8b4622127f4c96d0cca1dc47f4876909c225d47f385ab12ca1dc41708063001a002c00489a300b622841ca8fd49fd325b4004800b001a19943b889751fce0b840318393031e3fa42d589a300b63f544504fe9801a002c00485a111091a6631d843c8ccb1dc4031806515663fa433286d50d963f3c34c874e8ccb3fa4006800b001219944424fe98ee21dac55982bf00c601941db8359010e1d3c36886db0d313f9e006800b001215d42bc8989110a1dc4559876b1fce0afc33283b706c2021c26d85668ccb1dc43b58ab3057e3fa41dc8fcf0106061c3a786e70cca159a7f4c7771fd13f9e00680650aea15e44c487670ed61b5436f86e11fcd3fa60068065162a30b43b586d30da23f9e2498087030e159a7f2c30916fe14527f1c00d0016002431a86430c82227444c8c3b12d13f866a281df03ae03247efc40707fe2af27eec2cd113136de2bc8509003a315c4a18947112231343fc88d50a4e16e425f8db69c7738ec4be4fdb8dae35627e7c061001a002c00489a306263f247e788a09fb3061c1dc4fd792c20bd44434fcf92ca0b84006800b00120e547e785751faa3f4c48a4fd581c20cc442a880319253f4e006800b00123f462ce88849f9f268c4c98965072a0dc43b8873d0e7e0b84006800b00122acc3b582bf1f9e0ee44ba808303163f4448a85470a7e187c21f4fd1834203847144fcf8a8615344b689690a120384198884f10aa200c658841912f21b54711897c9f9b06043b54fc98ee21cfc014802700122c8c7e4854b1f9726cc08e8fc7830606a202dc33d1f8e0e3c1c3856b00b615a40368009004e00a44ba873f0aa6152c4b4896d080a142428a88ab16ca315c4c48fc91366168c0d4811c9f932acc3b582bf0772062c0c0811c9f8f264c02d8ad49a53077c6944fc586e20c927e1c52b1bf6184a61ccc3908a13f060fd80e10832010c65888bd1182207c3f38dad0442041c1e283349f7f107c2108a9c9f7b0e341c7806c96531d3c1c6838f16513eee1988dad0e413ee628480c716fa14627dbc4ff08e52dce1718b7306113ed60ad836c9f670cc456fcadf109d3ec61ca8a4a9f5f0da4141836e9f5b317c37c4fab9656183a7d4c29f036a092a654cbcd06da0adc6544fa78bb21a7c2fd8fa59a9a3e8e5f6890e9f4317647af8dd69f3f0cc47c0839f01ed3e7642b88451f3717f47ccc71d06111d6e3ad8d9f1a993e5e7af85fa93c7278c008800f12193e562ee82e70ff12aee0eb8aba9d1317a47444f938bba0b9c4194f91806e2b2c7c248e791ce1bea7c7cab519860cc419785e101b6037457a4f8d86162dfc28b4f8b8b4a1b7c3b74f89830a03ca7c3c5eb0bda235a7c2c4c91f0705e454d4f8186620a941994f7f8a1e10442954ac98bbe2b226acc7231ab13df6008801300753dee361862a93bf0c345b88b5692e315a44ef89709de702440458ef292e325c44764f799eea0d3a7bbc0c716693dd60d8826d0499374e35584151ba53bc6010801f0f8e2d2c77889569ee31f9c46047e98fd23c125e5c72b0a122f2a7b6c0711eda3dc27b9cb8b10013dc62b48a189edf17643fc4f6d80e23db449f8bf510de3c8a7b6c56914e1102622a83e708113dae4238aeb1bad3da62b489709ecf19bc1f684d708793d962848d3a9baf07746eb4f6396fe14625eacbd5069d3d863fb8c239846350a7afcaeb0fe93cb60488f2c9ebb0eb435687569eb710143fb4f5983ba3afa7abc5d919853d3e01b80330a5539b634f87569bcb177c4194d0d80b222a2187c2e506f60c3a563cac719752a8e20386851d1d24762a08aa288f3183438d8526816f11e454d4071923a28e45178a1100e20d24686877d146a0e6c1668f4f0aea15fc2be8579145a28ac7ab8a2909ea02dc6f28756816f) (ReplayFast.packedGroup 6 0x18342078afd0ed60e4c0c5853f1af2080c198896d01ce3efa800c6c31dc517d65bc88330bea14527ffc1dd10ed22b6006800b0012016c2e5c729120d14c6006800b0012016c48388ad117e14c41b88373110e1d3c33c868b12fa172c4c4872b0742003400580090bb20b84391892b12522fb44198b65196614243ab8cd91192245434d8ee312f138a60ee831a9327063c4c945cb8e9e1a2c031800b11ba09942e58087076e1dac4c9c18906d5172e03080651606172c2d085728b97165c58145318016002400688ad117e016c48382e10a623ddc45045318016002400688ad117e38a44c480610052009c4c985cb122a1514298811d1f9b3f1c7e681a88a6314c40778e7d0ecd172e4c9800d0016002402d890705c2018401480270e5a24a449a8ab5178e1e942e5811d01b2324c2ba876b07260cc22e5c193079a0e4c2e5876a932700240308029004e0494090817f035203e41708be30726264a714c00d0016002402d890705c23ddc4ac800d0016002402d890705c200a401383a10e5a24a449a8ab50f4a0cc41e689df81b2064c08e49938052009c71448ad85ea264c4b2837113be22b44c48feb156d38a60928121032603647144feb801a002c004805b120e0b844a9894d0e5a24ac494893510622d9455a87a513160d3c3ab8bcf06620f340b982a302922a6c7e9c7eb1e092ade006800b0012016c3c88906915b277c4c9837100c200a40138ab7115a16544ba8fc71fa6256408e85311e213f4e006800b0012016c48381a11f9f2f5c1e648ad956e277c006800b00120b84013802b0ed61d9c34d86cb0da61b44362889d0422021c4be818b0bbe14e429f840f087e116c11d88ad11312ade006800b0012019455b876b0ece1b4c36886c5010e124c0c3856711092ade4b689df00c200a4013800913662adc4ac8121023a172e2e58fc69cfb1b4c3688086956f0034005800900b6241c17080e1156d2bf6006800b00123faa4efc2f512ca0034005800907260eac4c487690ed61b4c3688feb010d016e02d89df12c20bd44b28fcf0efa2bf41c983ab13121da43b586d30da2169c0434afd9f9e2bf44ef896105ea259402d800d0016002439e873f11661bb431a854b12d2226444e8e7d11413f3e57e805b1f9e25d45c4c54317113f3e4ef896115fa264c17a8fcf13122594006800b0012006c170894d003a3f4c4ae8d390c7a191c44e89690bae1a9420284f5154a24f44a1868710ae32843fc85ff1af23fd673b880703c13f4e4ef896115fa264c17a8fcf131225941ca837100b6147c1708953129a0b341e5892f10e221bc436897910a236ac4188b6506620d445528bcf193a3d7406c80a51bd21f04599888312d213d470d4afd93be258417a896500b600340058009067a0cec4508899072a2bf42a3854312d225d42028fd300360b3427a8f451d263f965a388749fa7016c57e854712d21c8c39c8405001a002c00489df12c20cec44c833d1142010c2a1873705ea25941ca806300ca37044bc8c750a023f4c207844f11162d947f287170c560abc16c4fe58d361b2c55289889fa71c8c68ac6290c5e1b3c1064afd93be258417a8965072a003400580090676226419e88a100b62bf439a8d15130222cc31a8969113a39f602184051b83175c0fd8d95109e214c5f6881f18ee2bdc2fd822108a6183c33c82c309ca370268ac00d0012002c4ef8961067a22847b4897503422bf417a8965072a0cec44c82cd1a2a0f444bc88710c7636ac4b484f5080a3a4a68ac9df12c2003400580090676226457e873505ea25941ca805b05c207ec197885315ee175c60a860f13121a6c7e9876695fb1cec3bf873b13be258417a8965072a003400580090676226419e88a10efa25d4006800b0012006c57e82cd12d23d1427a8043080a21c46d5845293bf016c68a877d0efe277c4ac854b1e221cd457e8e7d12d13c460308029004e049409080ef035139f602d80090016003468a877f12ea1df400d84f50886277c4ac854b0ee2262428f82e112a625343a0833f1132077416683a11cfa030c0648f1106120df47f288db11ca2fb455a87a5121e0cc41e886ff02d61aac6f44fe583ba254c4a6801d15463fb45934fab8bb617745624f1185c23c4273ec1dd05c239f47f249df80b6277c7d58547080a25a27d5c0090016003468a877f0efa3eac4648afd018e0024005800d1a2a1df400d82e10c8e18ec44c889d03ba0b341868847103e3fd27d5c40513bd3b460ee8ed1061934e60318027005608ec11f82af05b5277e02d80090016003468a877f12ea031c0d0877d00360b844ef8ff712d1277e006800b0012151c57e86470c76226444e81dd13bd345602d8fab0e76150c4ba800d0012002c2a588a10a8e031c4b48405034234547fb801a9a2b3eac02d873b0a8e0034004800b0a9622840638969080a34542a1897505c20c544c483a11d460dc43a786790d1634e27fbc4f518053f964b482e11ec707747b148e7859a07ec473860e9ec71014593830d0e363d8a7d5cff712d2016c2028009001600341708fe513020c547f186350c8626241b8889d11321d3c2eb81dd0d162d5c4be88db0d5e07ec7d54fe59fee25a402d84050012002c00682e11fca18f444e85d71ffa22840638d150bf619e43a7837116fa14727fec54b1ff70cfc39f4fe59fee25a4004800b001a)) (q (ReplayFast.packedGroup 6 0x3d4c4ba8761001a002c00488ad126a1e944988de30462006c37f870107961aac33c837116da2622275c2c719461bfa224c00d0016002480588ad12522ad41708761065e24d43d289311bc624ac5bc82310036254c4a6801d08920b1c7f581fd1eaa0f441e584a112d2054465d8e7715cd11261ae82e1001a002c00488ad12522ad43b083311ea625d4806900b01b224cc5f4892b16f208c400d8953129a007480b89150a7215142a088a112d213c42758a9b1596067406281090892147280bc35d05c222b44948ab50ec20cc47a98975201a402c49a87a5178e24ac5bc8953129a00742849013202a32ec07b84c11085405624f8d46a02740441e6814f1a3d40460a98d1ea01b0364006800b001203a406e8db69ea7402c170800d001600244568929156a1d8419880d9065e0d74118801b129a00747a984f511923d548068da101d2037448a8959201f152429c500d8ec200340058009115a24d43d2819f079a3f5e1bb837f1fad3d560f88063004e00ac14a81f704060b6c4ae89790c7e08e27a9c00d0016002402d8907115a24cc46a900b05c224a455a876106620364197892b17ea2de476e82310036254c4a68029004e00742e185b9032605bc0d0819f12b204747aa8c05059a0f1c4ae8339117e0c240d78ecf099a15dc7d680eb1ea61f5a7aac00d001600244568929156a24c46f1823100360b844a9894d003a1bfc3808ca3099a3d52805c761001a002c00488ad126a1e94118801b059640341e547618016002400683a113120d741c9876b072a221c17a88bf073e0e743ba8975115a24ac5fa8bed125208c400d900b09da1d82805c3a113120d741c9876b0eea25d43b7869b001a002c00488ad0462402400d476192a6253454d80f70ec1402649988d51262378c37f83c50b852ade006800b001217642eb88d70daa25e23b0c00d0016002476e823100360b844a9894d003a1d8476d86870d0a330c65d8ed30192075c18649a38d5615f43aa47619dba0b844a6801d1db6330c2fe853183ae3b4a1aec35d131215d455b435d801a002c004823100361c8c03185310cf219ec46b8761134619bc33a86dd06ba098a4d1c00d00ca268a3b0c723001a01943a787610cde268e26c855f092114c6006800b001208c400d82e112a6253400e88ad126224a449a8de3156a1e9429883930662268c7f586fb0e020f441e584c302d6054480680f71b421fec80581a29347009c015800d001600244568929156a0b841c9832f03e20b0c118801b059a257411a82cb180a0cc40c7893311aa15d480589590672268c1da80870b2e25d42de85b9033e4022805c575001a002c004805b120e03845ff89150b2a25d2298d00b001a002c00488ad126623544988de30aea08c400d87690d361bec37c853112ea3a6c006800b001222b44948ab505c23014118801b05964022805c8ad126623542ba877512ea3a6c170800d00160024118801b115a24c46f18929156a3fac3ba8975178e24ac5fa8b7920160b2c38084ed201a22142ba8edd05c2254c4a6801d0b3a25b42848d3b0a52149c0748a9b0f821f3c28b851501960f5c18481d50f1d4036006800b00120dd41be8fd6a0170b84006800b001208c400d88ad1262378c4948ab51fd61dd44ba893311aa15d42dc9009801a002c00488ad12522ad4118801b05c2254c4a6801d09da13cc6d08cbb1f3e03a47e889149fd70b1c65186fa9ba716046e94f8f8dc2021a7abc4f50b853d265f888849dbb0034005800900b6241c7a482e1115a24a455a8331001a002c004805b120e0fec4b082f5072a25926dbc91512b215162a2853892fb2b2c0bb8a9a846325f44c482310012002c0068edd110e0e843c0897500b6241c396892b16f20bd445f8d45126623544948ab516ca0b844a9894d003a1efc64e8db70eae37a46518f77018e0dfc1be8eac9dbb0024005800d0462016c483878112ea1cb449988d512522d944be89890f7e08c4004800b001a016c483878112ea1cb44948ab512fa26245b28aa507361d642bf8c1312562de45f682e112a6253400e8d951fd63d2c651837506ee3b7475685dd035e39e46614d1987622bf6651875692fb1dcc11847a784be19c2118c8ad125225f411889890ece018403287a712fa08c44c4876907260b8455a832f03e20cc45e387670aea003400580090e46254c4a6801d12da039c07485090a4e103c319889d040608047df4531801a002c004858f110908c629888ad12522ad45b2893118ee24ac5f682e112a6253468c83a106620cbc11882f512ca314c5528bcf02ee328c54d879b12162ad4651832f0dde2534006800b003a002457e889903f607cc35e8ed31ead2bf64a9894d001a002c00e80090c720ce444e88a104023b4c7c7423192fa14c4006800b0012016c1a182310c8a18e44b4889d080a175c2fd86790e2a1394225860b15f934660068009001625f439188ad12522ad4802862b113a24d43d28b6505c2009c01583a119b20cbc46b81fb12ba08e416183cb06e23462803cc53179e1e52802c2e103e2400e1d0832e92fb0034005800900b6241c395897d13121a6c7024afd881e2ad45b2800d0016002417083a106621d7406c85750a4a14fc48a497d8d360034005800900b6241c1708953129a007436586d30da21b1444e808712fa177c0b3872b126224a457b8ab50c1e) (ReplayFast.packedGroup 6 0x2ad44988af71bc615244b481670b4e1dbc3b981910d361b5400d8193113a13d443183d31af213ac6c44955801a002c00487710b95218e02d800d001600241e68ccf06e235b2226c2ab12b23da41e380ef00c2009c014811f1f8e14e21e3c3c713120e847b4897505561134004800b001a0f1c4c483a11ed201840d482ab12b20b8c0148027023e0364198884f10a236b44a189350eb21d5c2ba85cb17da3da415589591e222624171805b001a002c004833f0e4a14d444c85d5081e20cc43188d70bd222740ee8e79165d218e357869f12f226043be9028889b147c4ac82e312a62534006800b0012152c483872d07f624a45b28ab5193a1d5c5e78de8878f003400580091fa20aac4ac8f6900c206a44aa902f06e240841e389850a961dc4559876b084f12a429a43c786fe0df415589591ed225d417183010052009c0158727084e1cb416183c712522ad4198832f01b207c408f811d0a920d0c22682388f5f3cec022444d81b20b8c3968929156a301449988d512622bdc02d8953129a0034005801d00121c9429f85d50c36103c21f889d09762c0c100860d19d6006c0bb8c3c884f1c9c28f8f6912ea0aac4ac82e3060200a4013872d125624c44948933126a2de463b8ab511aa1e94198832f07a203640cd811f023a15241a1896904260fec1bcc953129a007407587d70fb62b2c3d7886309de396c2008379008a204422682010992109a817cf6900c206a47ee839320421d2c3b54d898e5624cc46a893115ee254c4a6801d078a0b2c6c48ceb0bae1704816c4c90c193f767b482ab12b20b8c0148027001a002c0048fdd0662036408f854b120e1cb449a87a51dc13f76006800b001221446d68871126a0f2c2e5800d001600242a583151e22006c19f8fdc9dc33da44ba83cd0336147c155895905c625340148027001a002c00e800901b2047c2a58549120e25a439683fb125624a40758bf5156a1f5c184832f035e3b82815cacb0fad3e3e36f8f8ea043016c031800d001600241c98395110e0d9c810876ea053016c39689850e76186c3925027857e0efa775c25f076a0dba0ecc953129a00740ec8eea9d2f0dfc74b44e9929a007419681af09d140962c084150a4d2bf61d082e315f9408e0c9811e999f0e5466750218572021c36d8264a03f147c171805b001a002c00480d901f20614198818b072a35b61b4888682ff00a40138009024204940bf80f89a7318f43a044e99efe2042155c00d0016002444282ab0ad225d2155c00d001600241558907060203ec1a282e3004e00ac0d0872d125224cc49a8ab517d21e94274832f07a207c41618235113208645d3c0c7021113a61ce8953129a0e7c006800b00120aac4838bff03421cb449988d50b8613043db88c70742407c2c442ab9ed225d407d895500c2003400580650012408448a8d6d055626243b88ec5110e15cc2ce87670ed60edc25480f30a7d0aae004800d0016408448a8ba70a8e25a46b68f6912ea031c0d082e300b6254c00e90231d4603741b8837d06fe34e43a786790e4a17542028cf7180622ac45884e909de330c5758cbb0556180269cc00d001600243be87330e6e006c69c8899059a31fc1e88be910e92e9e7b48975001200340059021122a35b417190251d460dfc1be877113121df400d80c70342408c06c80dd01b6409c5d385bca04f0b8c4a9894d003a234446688d9112221144288b650f4a0c34197831307a206bc1638ecea04b0024006800b1ed225d406381a101f60c0439f873b0682190c323801b12d23fde2028ff69adb016c030800d001600241c983950742221c4c487710ed21dac2ce85a50b4e35b404382b906dd408e7b489750012003400580c703420b8c02d806100ca040c3ef87dd17ea2ad4185833106e20dcc1c983a1110e26241b487710ed615842b950219ed225d480fc0e10342031c081901d8fbe2de465b4f9186fa3e425bec0c716fa32da768c0c71da104160828cf10665406e55a88cca0333b4c54d50178d3e2c6a806c20d0c65402e35a80f687670ecc19881770eb13f5e1d980dd06613f563968d5b0a550aae55a8953129a007473b80f7035e06c41d88c0519460aaa434c79910d110462088a9c9e970eac4a9894d0e5a24a45b28ab518260d743ab8bcf1e953d4e20c8edd8bae017a6dbc96507560bac2bc8fd49afb0f6423d4cf99b5a0cca647cfbf0bc620ca60fc63112f12e4e653889c96db03a429448ad956a0cca3b0c5d51065151609f8884894b330c49444498d3a177c6be43af873212921aec3af191d0c4e3558c1e84631aac2c0875c80b70b84006800b001222b44948ab50ec20cc406c835d126a1e944958b791ea625d4118805b06260f340ce90131b6d0c4e006800b00123f5a0a8c3d102a20f2a118c2e1001a002c0048231003622b44988de312522ad422484eb06ba1d841988f5312ea40344958bed12a6253418986f916da2a6c1898edd129a007476d8cf886270034005800904621a1400d405b85c2003400580090462006c02d8907115a24c46f18929156a1124275835d0ec20cc47a98975201a402c19781f112a62534013801d005632ec07b854505860b344ae823516da3eb433c8b9313121dd43b5874f06b20c4c17f4b9386ba25d45b688ad12521d845c94b6d801a002c004823100361a6c355898915cf1dd43b345458892))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c19790251cb607dc566432d9ed20de401682ab12b201840148027001206a407c83bf204e047c08e808505620aec043817f0e6e0196043806512d105fe1bc8f690aa9021e1bc896d1ed225d401689890af20e84155895905c60c04013800d001600240158553120e0d0c39682390a1224a431f8b65156a2f1c44e875d065e182c293406586f23da41558959001a0194221843d0a02021c4ae833f0aa9021e016898907420de44b68301001a002c004821306861ce43188717113a006c20c8614805b0de44b68f6912ea0aac4ac8029004e0034005800902fe221c016832d07ba214c42a8de31006113428483b5076e021c07c811f023a154c19f87370e7225a444c820d09d21d9c2ba84dd194e307a274c00d0016002434d8e7d1cf6006a226c4e91ed200b419682ab12b200a40138955023e113408e495587ba36b449a800906f226cc4aa876a889b1cdc226876a89d30f7442a88031ed20024006800b005a0cb41bc896d05562564014802701f2047c08e85530e6e25a43b4876b0a123e3c2ba8b9287bb3da4004800d001605fc443802d065a0de44b682ab12b20b8c014802707ba047c08e85530e6e0cfc4b4889900c201942748393076a0edc2b9832f010e16840fd87670dbe25e2274c509001a002c00487690ed61a6c2708575089a3e3c043889d0dba38ea226c06100ca168c2b943dd805a00241bc80f91366062c567432d80c21dc47e6402d80120034005817f1ed225d4483837912da1cb44948ab5126a1e9401683c7156e2f1c4958bf516f20b8c4a9894d003a142474b832d0666324c295844d1e02347c0618d4709d210047c88308865b0de44b68009001a002c0bf88871ed225d4483872d12522ad449a87a5005a0f1c55b893311aa0aac4ac8029004e0364073832d023e0f740c985bc878f3da4155895905c601840148027066203641e3811e956f0aac4ac82e30052009c1ce8c051f020f4406c9022805b0de44b68f6912ea00340058009120e1cb449988d512522f1c55a82ab12b20b8c180802d04260d0c55b8b2f073a07dc1974b2f85c60de44b68f6912ea1cb44958bf509d63a5c4948ab519aa24cc46a8b7900120034005817f110e254c4a6801d153633ac565800103e64054197833307ba16e255bc5090052009c2bb88e113be324a275c37d1ca900b61bc8f690aaa25b4006800b0012241c3968929178e2ad40bf888705c62574275839d065e07c41018f5512f200b42ba8dfe89d72574171837912da3da44ba800d00160024483872d12562fd474b855512522ad466a89350f4a2f1c0bf888700b6018c013802b09d60cc419780e703e2187455b81af04020c244bc83710c7e08e401685751bfe025c16d83b506cd00b631f85090a4e103c0168631076e3e3a55bc5090e5a24a45e38953129a007467585770a4e3efc40ac41b102a081230ec37d0c3a0c22275c3791ed2155422182e312da25d4006800b0012241c396892b0a1224a455a8cd5178e05fc4438953129a00741c9844d01ce0cb41ee8527081e00b4647889c849f1f241be824e805b00b4013800d00160194004863f08de221427585a30b423e3c0438545841218c2275c76f1bfe1b7c28143dd87261cb44988af712562de402d8953129a018c006800b001215d42928f01110a351c1ee89790ede3e3c37086d5027e09941b743dd929a007430985e307ba2042226c2e306f225b47b489750e5a24ac5fa8e970a1224a455a8cd5126a2f1c5bc8953129a00741998c930a563c042bb87eb0f8204c444183f71a8e0f5c57a842487ef030c3dd43c7832606a40c081d982fa218a0bfc00d00160024155895906f207640bf83c7130a0cfc44c830100c601841a4839106e60e5417187710e9e1cec33c8fe31812006a1e3c30100c601841a4839106e60e541bc896d0556256401480270e5a3f3c4948193156a407c08f41d986f225b4030834906e60aac4ac82e3001a002c00483c70e5a26142a98969089a213c5bc8bf51d2e0d9418580c31f920cfc44c8d4708020fdc0ec444d855625641e3872d130a154c4b48373072a0d241718061001a002c0048d9503e23f2439c833f113207ec4bc8c9b156e175431543c7872a0de44b682ab12b224ac498892916f22fd463b8ab519aa36541e3855312d20dcc1b281af05c60c2c0618e971ed225d41bc896d00c20d24155895912a62534006800b003a00247e4833f1132395c0fb82171e063b3a1e3c37312562fd41b2837912da0e544948ab51b2a06bc0f88cd505c63a5c49a87a5178e3da44ba850912a62534013800d00160074004802b120e15541e582c304e2301410a8ceb12ba15dc11c85270c7e108444e43799ed225d41558959001a002c004844d0a96241c39689350f4a0de44b2839506e63d2c667898903263f721bcc00d001600241e3854505c60aac4ac8f69078e03bc006800b001211342a5890712ea1cb44958bf51d2e24d43d2893311aa24a455a893118ee2de42a4896902ce147c1808029004e13ac1c9818106620cbc08e834304260fec770837d06f113ae1e3808100b6018c005836f06d209941b88b2f074226242d384eb0ed52cbe155895905c600340058009089a152c483872d126a1e944948ab510c60cc40c98ee089d70aac4ac8f69078e03bc171800d00160024226854b120e25d4396892b17ea3a5c49a87a51252) (q (ReplayFast.packedGroup 6 0xa6402d89270806180c2fd81af042a175c10282cf16a220ea02dc00d00160024031890710c600a41e381f103b21cb449a87a507960b0c4958bed06f22604013802b04e20b24592895d12f218e411c402983b20034005800900c6241c39689350f4a218c1e58275079a24a455a893118ee00b44b0805b005200ac1e38927080612842298219010e2574191896506720bac45080ff06610f1e006800b0012018c483872d12522ad40ec802d12c236541e34927801a002c0048063120e076439689350f4a218c1e68929156a24ac5bc8bed12a6253400e84050a3a14540a7871f0a1a142c73c87b5065e06bc3c74863805a258402d802900563f122e5c1af065d13a62e184c109f10de61bc8f6912e910462028ff319650de6006800b0012018c48381d9005a2584014802700561cb44948935156a1e941bc837107960f3416182cd032606844ae89590672047411a80d903e20cd20ecc009001600340ec43dd8b86022637b83d280c700b44b0800d001600240318395078d018e006800b0012018c00d802d12c2016c014802b06460cf4450832506e2019404489150a86151c4ba89690313068427a83cd1b7621d2044c00d00160024016896100b600a4015832306762264031801b059a0cf4450832506e20384044892706610226006800b001200b41ee896080c70034004800b005a258402d802900560c8c19e88a1064a018c4c48387031225b46db8088831300b44b0805b005200ac1928009001600341c3896505d60e84191833d11420cec44c837100ca254c4a685430a8e25d44b481a100863ce4438886f10da1f84428883116ca041c0848d9507660d445e780db018a07dc5a4406380ca016c014802b005a2584191873700c60034005800908220e4c1ca88870ed223743b58e7d0d8a09940c4836e88230034004800b08220c5448a4411801a00240058411113a00b44b0805b005200ac191833d11420cec44c806509d225d42a689690a123f02274c00d0012002c208889d005a258402d802900560c8c19d889903f60cf445080e1066a21442e54411801a0024005802d12c2016c014802b06460cf445080650e721cdc365831512da038420884e912ea15344b484050f060cd40f88631087a165c3b34783909e18565bc8d4689d3019402d8029005600b44b083230e721b2c18a896d001a0024005833d1142038439b841109d2172e438832506e222ba274c851189a353a208c39317650196004800b001a00b44b0806507bb0bac1e3c087110d0de6016896100b600a40158324865b2284070833485570ffc28a4065801a002c004806503b30e54443802d12c2021e02d802900563442032c02d12c2016c014800d001600240158087109e214c4288dad17da2de457b8871126a1cac4c28323064a0cec19e8371113222841e683cb058a0b341648197034206744c0897500ca1e0c5fe889d0bae254c4a6801d0c26183c2658a9b1596101c5ab81d31da61452043c00d00160024043887117ba172c043832f06620364016896100b600a4006800b001200ac191833b067a226445081fb01c225e448a8b3312d23d2443a88d5001a002c0048975034205fc7ab801a82ff1df45fe408786620364016896100b600a4013800d00160024015832506e20f340c9811f114203840d08975001200340058f4912290196016896100b600a4006800b001200ac191832506760dc444c83cb03f60b344bc898100c31e0c5fe402d805a26241d0808700c201944a487a5078d01961bc896d005a26247b48c5712e90186043806506f225b47b48975005a26242bc83a1055625640308029004e2154428880310e2324c06c817f023d021e1bc896d1ed225d401689890af20e84155895905c6254c4a68029004e007404381d90e5a26142a989690a120cb4427885510a22de45fa880311aa21c44a190131926409472d861d0eba03640748acb023a2a6c0c98c68865b0b8c7b482ab12b2021c016898900ca0e840308029004e0cc406c811d032606a40be832d12921e94431432d9ed2018404380290556256401382e306f225b4016898907420cc406c811d035205f40c980e7065e33544ba81d90e5a2614284855312d201942bc805b12a62534006800b003a0024635875d110e328c1b4886306e221c44228c4d0612409429381af08210766032802d13120e847b482ab12b20b8c0308029004e24a449a8ab50f4a0cc406c811d02ff064c0ec81a8810f0de44b68f6912ea00b44c4800d00160024043817f06f225b47b48975005a26242bc83a105562564171800d001600242a9833f0e7225a444c8509065a0cbc0fd8979080a0f7434d875d128611364488d4687bb18c4315840f0baa017a196c85510a2200c4a18ca70a4e1d744bc840f0d3618c20bfc37912da3da44ba802d13120e8417181f1065e21444a18c5680cb00b44c483a1055625641718029004e00340058009065a02040c58181023a01940f8820d065e0cfc6d68eff120d01961968181055625640138029031604740408f6906f225b4016898912ea018c006800b0012019416c833f010f241c3968ac11251019619681810556256401380290316047c08e816701063da41bc896d005a26241d089750af20b8c4a9894d001a002c00e8009010e25a40bf833f0e6e226403285090d361d744a18947108a214462688d509d6) (ReplayFast.packedGroup 6 0x427e05e8320889715e420c844b08f2222a84ec2fb0e49426e2a5833d0e8142662a58124a12f15f4612509587423d52849c27704e60872848c1c70419423e840820c973b07c45ce4cf999f223c2846c1bf03d521a6434838097f72fec236441d883a1832845c0bd064d4226130867099172de45f68c8aa10f005406a508581b2412a618c045018630c2841c3cd07a60a6c1675081838e1c9283fc63b06761dc439e507d85c60cca83dc5dd035e17f2360cfc90d8141e633d86faa0ef1dc439d504d8bb241325d1cba3066541d61718ae8a0e735543ae4c8b99161452838c04303420b3427a85c111a2234c40e8dab1bc6088c74985f91a0941be2038b94a0db09d413d83d2a0d712842e1506984e60b3a833c7ab008d41962eb860e837b06f40f550638d0e32ea830c3a10bae07ec496860e9a4b1a7c6928d4ca0bf0fb421f4c7f98fe0b3a82ec2a71535416e3ac81750a513bfe1638efea0b3032c0d1816f1df13c363d48f0c99c71ab467150579ed20f3282ac79b1196161a5fbc4cd17ed2f0e5e38b651785414e1d186bb0ead2eae0218baaa0a3130426686f8a09f0e845744c5598aa0f2a826c67b0635412e17588c4833306642de504987de10fa823c27507952ade3da8cbb0f1e225c55b504585c60c2a821c1f1047141061c988aea07f05041b6503d829e343668684f8a077229427c40d78aa6035a81cc1a11b7d40de1f5840aa06b13d420286f91f4617ea819c2eb1a4540c6419884f15d140be1df836697232e441065029823e409605e8d1ea0470bb40f99002a043048c09280af01f1407e2848b949fe715a44264fe788820fbc1f6866e93ef0e1c4fb4fe38cf619627f0c01701a53f36191831f02c23f327eec2f5063e3f461c1838500d93f36148806c9f931e6c4854fc58dba1dba7e0c25f06ce0afc338447996562f1c23c4fbd86760cf40264c81859a32027ccc4b902ca01b2476c57111da2fac7c8c3890e9d3e3e42b88451f3217fa7c1c6391efb08243154f698eae2f3c014829d15353d8e01280230c053d5e07f82ed0f1d17de2fb8f9898e30eac552832f0d3631c2619c0c91d3630cc68f49c7938e0044009800f11413b761718edc9eab0b8c1974f4b89e62cba7a4c69d14653d1e78a832f066207ec0708a069e5f28445188a351bf2289a78aca611e8e28f2788c211038e3c52781c2390e7208d277fc2cb15992ca61eb8f2e801300245944ee180123ef276ac0091ef9331e0048cc69d2b002474a468d80121a320acc00902b101f6004807c937f00244df4d638012358a03dc00900f500ee004803a80ff002403f403d801200f26abc0091aad00fe004803e931b00244c64d8b8012362a476c00911d91ec600487b0991b00246464beb80122faa56ac00915a901b6004806c95a300245684aa780122a9a73ec0c7034225a40848ed50f56012272bc69b0cb139560b2815b06d538ee7f08d1e9b772c043fb4db785120b6a6c4c28104c530f60048c3c9adb176418b4d4f82b605125cdc2e31735323e2608f8298d32d4c66c4c3d8d361a944c6889c983f0c84192833b03d52e4e5c9816306412e4e1c7833b03d6058c1924b859fce21ca5a8c69f18c52d262c183a50eb92cbe2bc85b89577101c1ff8aba956f2d0c20f847d0fe526162eb897912ea26044c249898a5613242944975964a248c4ba49859cca2a6c10e8275159526060fc8ebb0c1d25e60ed897583a62af24b6c5090a3207744b483ff061a0c4438e82e9202217f43c7827b0f6925a60eb82e7061925960708102929b19044a649618a9a38424aec50912b3031c1e349558daa1da24a9c7730ed10f1e2028b85078d25362a6873a924f0df40ef831090c7167c29c483b887e14fa316c2c903b60872201c3930ed50fe66268584878f07747b1871d164d0de63578756865b0fe42ed85fe83b3068408141b7958a0114209844e810f0b1c6d040658ee61daa031c5091065016e284852a805b1384337402b8db616843b7402982da05bc3ac40278ede1c1c3b5401d85d220ca005c2a5001500360db81af0611002e14c83ca80130034005800900c6241c1bc898103b200b44b0802700561cb44948935156a1e9443183cb079a0b0c01488c90c5a25b400e864500b608fc0f88339065900760ec800d00160024031890700ca1cb449a87a510c60f3401488c90c5a25b44948ab508060f2c0438275126623545e3892b16f2254c4a6801d11320b141e3883b12b2153c4ba819b124e1f043da8577094216e2493c00d0016002403189070e5a24ac5bc8929156a2f1c0ec89350f4a218c1e68087079609d401488c9080618b44b68899058a0f1c41d85091262207c016894d003a1eb43e88047019614642fc83ff043e07cc3c7483b8a1207644a9894d003a03840cb8d3b066a14ac26481f31d9d18b6032800d001600242a48541114206844ba440383b20034005800900ca0bbc19880db01ce25642a48914878f0034005800900c6241c032872d126a1e944958b7903b2067c80989750a82245207fc2ef0a1a20ca043c00d0012002c01488c903b2018c48380650e5a24d43d2886307960b0c4958bed06f226041e381f100b6226410a81fb0bfa25e42ea85d90c6e235c361862d08ae1a2c389405b804e00ac322823880530764006800b0012018c483872d126a1e9443183cb12562fb41bc8029078e))) (q (q (ReplayFast.packedGroup 6 0x2a0c6f78a88a33f2a0c20c8a56a33b3e9c540519b94ce15e453e4fff951228845478fff146946660428083077d465e18f83250672034a8cac5d916bd464e53287f714c546461718ab8a31f28dc51a8dbb146530f661e86a50d3e3e1c44e518d95ea0cba6b1c06d090e358a0c2c2bb077d03e60c280b501f1462e33d8aad8bb23e5a10fc1dd043d0ea65569064874f0e9c1d48a9aa31307e48c3c6b30c1d458600891609dbb177c76e5185880a2fb45bc8cfb157f2c9c6a2851d157e14528c1c38d0d2e1d3a688c2f51a2146068a48324a2ff351c52e517d85e6330a8bdc0f10a7d317e1668c5ea2f30be417b9168a2ef07a41935175833e06843d750e3a1c60f4262fcc5f1a0945ce64b846ea2e3375c33d8fa4a2df04fc85349538da6254a841c83f210545b62cb8ae6a2d73b1450351318dbe44c28b4c439007d459e44187b4a2cb10e4319516386e6292a8b0c00f00262402164c6210592088a774c19d1dd1457e36c86d71da9457636686cf1da9456e40587b4a2b303146d05157891e44028aac4390876003c01f49158026003c0088914a2a70ddc6d0515181ee1ea4024514f97ae44fa8a6c16301a50b6e11e823b050e0b6a8a5c5ed0bd600ea3d8c7b101a6019c0f544d189a210f20e0c1c7038208e28a4c2f905ee24028a3c0e103b1402e284805e9fab1adc805474d8a123f52386c74d064203445f5470b8e1a1c2c149514598b631742a9864ca2870f2c5fc830899730e2465c4be38eea2f8a8a0ccd71b4137be3578def19d944fe1668f44a27b079418f4e318c5638c4317513b809a11b212ec25d002144e631f843ca26f1b843b44bd587362f527cfc36d030e05121c5c38b071201b2071c0e31f3d23b63c088ec92131d5c5e78908a08f09ec82350f986c643e27cccf990bde17c444c4f998cde19d415c86c71df9017602e8f989f7b01747de4fcd80ba3f327eec05d1fb923b602e88ec801301740044ee180ba3b82663c05d198d1a3602e868c82b301740ac4d6380ba358a008c05d0021003e02e800e802701740094c8d80ba32325f5c05d17d52c7e02e8b1e809b0174026404f80ba013a254c05d095101b602e806c95a301745684aa780ba2a9a6a7c36d06ce061c6a751358a16143457a513383be2c9413d8308a26310c4318512f80ba3a540078013002200fc318512d8d1619ca895c7b502561f02894c5ed0bd6241a893c05d1dc21d3c892c28f06493bee02e80131df51e1e02e85a10b461e1a03ac81100ea2b2a891c3a11521448638e8332a23f07ec53b453d87420cc216fc5d309620b7a22cc59517c61d9c15f83b92192060429e84590ba5109e02e859517c61d9c1db84269fa301747e8511d85220a3c1934d0d8b723a6c686511b80ba18ec237846b0aa6013288cc05d154e19c288bc5350a7e15240794ad580ba2b5288ac05d07122b5277ec05d00263bf2889c4db2223159c5ad910f82b64312886c0af01e5442e1da836705721dba664c18f19910f060fd85d703ba17fc46d88e5156a208c425832f043a0f0418451098e4618bc4d79107857a0832882c75d2207355483250738d4a41cc60a4dd18af23742880c6750cde0ae41314f4385963d0a87fc05d0022003c0098886a1f719bc87d8672a1fb0e546e250fb8be243e615b82629bf701742b5856d1dc2331a600caf7128a30026eac5791ba914b620c8c851bf614b2789c723031a3c4a3ddc4d707da1242245c01909160992096c63d0c5503065658811018204b43dd4b398c7e2ce287bc6e10edd43160c290c4a1eb1abc51950f396863712252c5d9094943c60fd820103c143be65d87b501ee202c4908feaa1db012c2ac50eb8da21d9a874c24105250b4e16987149e0f142417584a4845f0174117804c899f133c78350e781c227ea19bc3ab05d60cda872c071144d438628490e11455438e0cd8da0a1c3167451650df8a8614d286ec83312821d7a86dc6af20c11a6634c862aa1b3322c44650d787ce2c5a86ac40521a7106403b50d18a121e2a867c2eb144d43362558492a197077450950c983160ee2863c56702b6050a862c0b5028542b602e876b215a1d9a861ce1314a53b5602e800f1da943062eb85fa9e9328d47a48a30957f142c0eb8abe894f133c2538502a17f0ffc6e24edd9a462bca589c1a1162632d20ecc0c703b1093e17185090bae3b7439087f5106642f4210841f10962bdc45c8395073a0e7c64987c100e6039c57d878f105a41940eb869d049e0c2285ec50900be1c84210841f1b5a371285dc5a521731b6c3b350b7857e1b9a85ac2e301c2031c0d08ae919e2040a56fcadf15d142ce5db893ea16311c423984af081542be158823ca15b062c25450ab857a3a5602e8e9498e30bac6384f6d84263db27d3c67b1f4d34fe3a890aa83a30c040e84d2985c634fa372c6831a511b8e37180850dc93d5e38e8f569edb1d447b64979804625e255dc02315753efe01b8fbea1570c047b641d18ea20742732c0351cc939ae4bb8e6a9fc717647f14dcd87be373268bc5df1a2d3e0e3678f82991f02446474f85806e3e126b2c5ed1ac942a636a8eeea0bf135c82f4d89837e36227c4c0b51f113e1e2f48f86a14f0174008800f0026227263dcc7b131b01740078013002226323d9c05d0f653a560088e94a14b040c3f388b4a1471c6c28a4de585d63792850c3ab1b29) (ReplayFast.packedGroup 6 0x2d4c948d2910ea94b7e33d85d90d3e40d2611ca8b151e19ec61152d7a5ae2952673ce9b19cd4b765198a7903b2282296cd2d90e154b6e7e88366a5b307b41b34c2395162a3c6118d32a5af2a0453192d58a12329a112c251044a0a4a969cd9f1b2d4b465408a8d14aa298c53c8a8923ba300462152cf8eee2372710ca631a5228222b2c7230aca388256cc2fb15b14ae617d92b8a59b1cac4958bed0c222fcc87a85ff03ba28743578a1ea59747743aa52c9827e0dba963c2fd0e494afe5458a33257e287a5bdcd430d3e2dea962c4dd09c218ca84ec5ed21394b0e17d92bca58328941e08a38a3472a1c54183a12345375652a8a891baa29e2900c907117e226490088d6844b089416052bf83ba2e6a95ec07d00fe01ec8fd52bba2461d5a852c0e121494ae6130836ea56f0c9408c831ea56b298450b90db14c54ace33792630dd54ac650983c114854abe03892892516284c513869f22e12c3e0428b0ea55b1a9483052ab94962a1c5488df914494aa66848a10a54f4a5c50852a5943a24fc51852a3956a4a5a950cdf9142d4a7e0ee929d8a120c5a94dc325063e0cf406947838f064a5a94cc5791c554a5e0fd878899bb0bac66e48ad915a22aa94ac0e11c6d348e5248a8b14462a1453382eb1932177c2848d229ccf29dc7338a40a5270e6c51d52918eb2490c3579286a51f2d4c941ccbf25062912946d1dd17e54a2e5238d3f14694a265228d3f1465245e5a38916a50f0e6c5215285a3362a4a930d2610ea94a0e6a18a46a3b347644a1402d891a00b2940c579147949ee93d834ea4ff0e546b8527d94c234ec5034d839b06298a93dcb4f111549e637f82750df149de3cc8e6096972d2c4af5275947a0e5478a527394f22b2453b52719c162782937cb5f0bf61a1c8add15b03c149b6308926b85d620ca934c20301ce3efa873d0e71455499e057803aa4cb0d1c4a752638cde0ae433a5261a4ba1a9492fccbf148d497665f8a429b1f1b746c7525b81021baa92cc6dd04a619c292bc13d00f5495637082090c65494e17b8b04a4a30eac65f8e8506a5493e742834ea49b14ec0578d5684bb17c412e8670a49717c412b8674a19f0b8c867524994c629e49218c12a48b27d44c389c114962a4c5438a2505d607ec397892b126224a45f6883315ee2ad42ff850b1912419419781d31022132c1d352438736291290ac00f028548060ee9194a3bb4774352869f1501477654186af15110d8e9008b1706c601e41f583e9242a12d4206864723ba2b541c483bf246e07b43924c37986e01fa0f6c2f503d948de15b82b10525477692191dca42b480458b923706c70fac1f4867523922a5c1b18567031e485291bc4b5081a118c91b8b1707ce48041fa924915aa0e242b49244a49348cc923d2072326407c54587f7151d49163c2874ea4870ed42d08012a46f2c5c1f583e924022b5491b923d84b219d291bd20115aa12d420686450c6e474c58b83e707d20fd403c8389246e0efc15b82b10526073c91e9241952648fe5458a2321b62a1291ec61116bd47768ee8566a477407c534523989c6004a91bc3b5076e004c2d086d109c501e60c78078a46b1c9417e82fb1aad07b617d81eca4231c8c2f89210a323003c4e790a71dfa464448352338b3a14d28ffc2f523fd48c60c58ed4a45f1e14004435986be0d64149522d8abe19bc27086eaa4572f7c89f52298abe1d943375227863e0c9c17c80d2a40b005c2479204a44b063c2cd87b300260afc319522385ee0be46ab522194922a2c5338a85146e14246a385df05ca3dca90fc16302ca0c9290eca3d01c227f28e1d1c31469486e8fc921980e2485e8d98b94a42b138400952139bbe270c03d5211817601ea907c537218a159a906c11f0681482e2ea86330c2101e6041818700f2159a900c4b5192e2c5c81b80172402159c1dd8019002e1d8c3a792099dc237da903c8e315d62e2c49887291a8e299a8ced19d143948169008566a4070bac695520182b6061c0a151ff9fa20c9287dc2bf1b1e43ea6aacd5506f147f629f85350a963e228fdc6e913193a867508a38a3f329245498d3f146d3c5678a8a16a3ef3dcc6a351f5949228dc172835096df2dbc4ab51f3a36628f469d89fc9ae30b946b851f18bbe34aa8f7c071149547b61b98f7697632ec464f51eb83d246a28f4c07907d201fa8f3d0cb144d2fbe5f78e92a1eb43d451851e5948a29246dd8a46a3c70ce4190446188c212bc28051e1951a17648d551df8c7a40328eec3610e49476e0fd8ac8a3b3214466051d7951a1fdc54851d58a123e82224c5090891474e23084af081947461da83b70021473e5468dbb152147366aa8c98a33b467454151cb8eb21d5c8d286a5234d472615f82b70ce1471e5128a8715722a4a8e2c2eb1f2d340e5348a871a06296a8e1ca31145628cc6428a28a103420431951c1810a020c1dc51bf943a290c7558a30a37b3b1451b51bb8bbe183a8dcca77148628c478c8a06a36f291c51a8a7b1d8a282a8dac50914c9447e88f8a1aa367142451e51b188c6115429a51af9466077450f51ad8c2246b45af8ef79dee2a2a8d5d1ab147146b63ab894310ae17fa8d5ca93144a07745af513d867644f28d4c33b063d0f0617183c0a34f29dc2bc8a60a34b2a44532857914f5468e5438a7714c228745408a071a2638fc89f51a19522)) (q (ReplayFast.packedGroup 6 0x28749778790a5e7067c2e152ef8c221ca4495892916ca2ad41d090230eae1adc5bc8bed01fe4bcc5e789771362279469983ff0f1e4bbc3e052f38eae1adc5e789771362279434192ef1d8139962638d7c80a7132429083e1084500760ee872b12562fb42ff83ff1c52128c4988af7103e260449a87a512522d945fa801d0d72014c1d28e6480a703dc47f868900a644cc17489849ccb411c34488ff120603dc3dc802917e70dfc1e6401d83ba1cac4958bed0bfe0ffc4988af7103e2604395893115ee3d04306860f12522d944958bf30eae13240bc8f851cca3b4c00e52f181920dfc18852ef8afe15a453b52ed81b2041a972c56b1dc14b865448a791c9e1be296dcaa5144d4ace1758d71118a05c40528af4a53f2a945234cd9954a3362937c8f9128948e62f0860ca437414426489111942345a90cc53f08b614e2907cddf1139385642e8943069e1d5c1208e1482df05dc0b78106833b067456651f79faa32ea8f6ca331462326450851e9a3ba1d5a8e9c3a1152546be17191f0a07f16848754fd18ad21e127dcc0cd068d3bee1718af92005373e17e903e959f0af4375446185ea05042304a9788560fca4ddd1dd1c1910a6214807e922f003c77d47a78d921e9a41dd05f0a7d12d60098ed51075119624686c70cdd118e244801288c3159c2558fd108172f341b682b704c910265428d17151500b625a8009024200b21b1c9171d250d5637491de805b002401684b506c60fd41aa8b07004e10348d8924687d3004c09f856686ab002425a840d0c7e18dc2b48355162e0f9c2b6802d07d2159c862801702862e8490d435595aa002401684b507ea102464b9037081a48f423186370a6a491a16eca5b14fe3ca4548426790ae2342004c02d06c600245678009005a12d4206840b2362191c2308c970ace15a42b68ad50032005c81b83f506aa050c041808125660b7413389b31dc21c9414982e1039e18442ff88db198646bc7664355805a12d42068009236211842b48647192e159c2b68ad508ca118c81b83f5071248f409f874f0c2206a407c87350e4a048c17082f523464b0495a850923ed002664b84b5081600b42b3812715aa15b400c8017081a1194231903708120d8c1fa89bb2466474c8628143010205f4004864b248e2a5c561824104fe0a0439282e104263ee41808211046a0ce41aa8a67141a29241ca8d699a8e03846e74355a53e481c34d92170e5a35a449589310bae307486083a91062378c2ff8685035e3cb4937837706a93ee606a811f23d228dc5338a0d14920dcc7dc51e9a42e407c51591ed140135a680f8a608013103420583f524721dcc322876d00121a6c6b451d3871248f469092469377325c25a840b005a159c2b68017081a118c81b840907ea474c9078143010626ec95992469377325c25a840b005a159c00b856d23a6050c040856908121034231920f15aa40dc8f48ac3050626ea8f4c40d0c8a102c00c83f50c22099c90391e900123b8438581cf0bfd47a690c9220a3a7325c25a840b005a159c56a91d3206e10241b18389247a04fc8f4864b0dc6138c00982d1044947a664b84b5081600b42b3813f15aa0e2420691d308120d8c32291e90e9d4b6654283c1144535a690392db150a288c6b48a36a3d31c1c8f492d8a5b71cac4988af7203e4a8a966c3ab1f6133665228a4b19b2290a95bcee1256d4a8e50b8a6114c607ec8dd529f951e46d45ca44499436112453c52919fa20bd494d526382a632ea91dd1ff05ea0a0496d52398d8a2a5a8f4c2512471467601f803b0a6d11562b392eb1f5e0bf48f441218c761032016c02d0ac2157c2ba84b506c60fd491d81210b3a166c2cf924108c61154323863b0a7640dc76a92b3248a3f1c8d08fc70c2247748ce8c531286215c65085fb20ca19ec0fd8a1ea48b2c2c56a5241896a10328d0ca87144a2a3452591db15f24a5a7e3ca21150607ec8d04121805a12d40908ad50ee21d3c1c48b17002e00641f592088f07288494f8a34824348ec0168561096a0d8c1fa8ad50ada15a458b8b0f002e00641f5840d08c61194323863b245a04841338fc705ba26cc0048ee10e6a1c941498319039e04948d191af14d228943c18a4aa35f184494e92b493674abc8f741218c2215d41c48faf177a1d3c17080d513661cd409091a325824ad42848e35235e0c5a91dc02d096a1186320840c85a728ec50a929714a500b601684610b3a0d8c2b08ad5162e4ba458582d30aea0fd491d85750e5224ac4948bed16ca4a0c8eb523b98462a4a917c2b9056a18ca8d5d28d15211186169802d07ea491a169c02d05a60d8c2b08ad5162e11849748b0b096a103431b86452356490286dd0db144546ae308857507ea4b845ca850d248944060cd8a9a9a471ca4951892896170e24585446185a62b540168561096a0d8c69142d38ad22b5458b85a10b461dcc23080130da60b4a691c57507ea103431b8645220246ac6918a92a3571ca44948b65252248ea880c61107122f348d592cd150a288c1e08a36805b2c5c1f580190abe12d4561802d24c64b9497480130b464bb4880828313764acc206863f24370fd4917921a937726ec3a752ed84b22b52975c2fb04aa0dba974c59b0b3e004a973c4e10dd14b962c6859100254b8e9718d3314654b8e6998e8f143d257652a8a1f14c628cc4ae8a08a5c3) (ReplayFast.packedGroup 6 0x29642ba840513e226f44c1821315aa15a41348a7d0afa15fc9848a490e160eac051c5d70eae250c4a088571122328441885ff0a3a145483280a30e3e142c73081af0f260c1c06487ef1d8d1c2e2ba8ad50c8a29642b48a7d0afe15f4134856b0bae10144f889bd13061a2c32982130dde1a6c3a986bb1d3e1edc3cd807315361fbc3e98905105a20fc167870b10ba218442b889111aa17fc2fd851d0a2a1a240518ed300aa41ac0eb93218342032a385d309149209a43228a59080a26f44c186530e1628dc17283730a620d3c437824d00020dcc6b883cf033e04ba298cbed106614c42ff470ba6122924770918303d21c2c120825305d60d5c1a7812706ee2ed42b3812f122e123c04d807aa6130b5c345846507124c22316c62d0039364e1b983ca8c5b19146c9862d0ad2469a98fca3d05ca28aa98bca4105ca28ba86dca4d0af22942316c5690c8a1ca486d862d080a407a6c9d31714a610142b48a771b261c6c5ca4d938afe10146c98a430e5224a45b2892b10622de434586ef1a6a318c4d889e50aea194c34d875312120a5415181cf15aa2e5428e8e9f0e3e02f41ab834f024e0dc41838bb50ace28c4853848f00f60be4192531b84f239c298bc51f0ad2436e394862d0aea175c86d893115ee4bbc4958bed183a24a45b28c77262e1d5c306906502f20a9426484051a6a3bcc5ca81af20314c5e56a82d70bae1ca44988af725de24cc46a868b0ca61d4c26686bb262e15fc98d931d812202342e1531b95aa09a42eb872912622bdc97786ef0f6e1e6c54d87d3120a4c662eb872912622bdc977892b17da307449988d518ee2de42028d3519662e5428e86890a1a3b4c02a84ef20d6075c229810101954c5e394892b106229044f08795080a34d40b98b95039e1c7c1a8835706e243a2316c5750bae436c3298a51147624a45b28ad5154a09a42bf857d13aa175c4988af725de24ac5f68c1d12521bbc35d879b15362224482862d14520b9466180531da6305c0d7907b0bfe128e25186888c5b1aec3a9826913aa084c37783010c59436e345846515aa0e2416b825921b54c5665f8a26a627024404589d908321142988c4cb09863292987c20320c94c362028bed16f22afa985c51d0a2a0324680530984b2373c8b7890684db24ac498892917da23d457b8b6519da345c1bc82a509923e142098827106a12741d58fa90d0609b42fe52d983d2465a91fc07f0925398638f850d1fea06bc0d890650ea61aec1ab834f0f6e0534730508b839e422a8abc0190bde455a8b7c1e304ae0a4a3d3c04508a511962f7848f08ca1e9c1f450db8526373c0e781e31a6a2322686c1e905250076686868b003a48fa71ece9b0b722b2c25f88a525fd343600e8a851a1a436c5454d0d803a193c5429309144638f400e864f0ad645bc51b8a852612110c377856914fa288c54289f11306474c96c81fb05c641847aa84070d72213c42a8bf511aa13ac686516f9dc21d3c56a870704b23a7c561916ea61315a4942802d152e29f42bf857d0af2288c4f889bd08864c2452485d703f64a5c83082eb109e214c35d883315ee1f042858c171106108a984cad5071209646e7890715b20bec74f836d027e409a983c0c502054c1617187f8a607167c12f800e82b317c417d8158a6031ae4210860c9c7b38f452452ff953613e42dfc19b0b7d45be6e78906a0df213c94b4a978bde123c54b503d808e088a7e0c2f31f7d3bf6046808f07a1007600e87909d77003c77e4c69897e18320e8cad50a2e16f42dc826920790076634864f08861bbc2b4801d143a29dc3948931125224d440f8b650f4a364c521857f12ee26c44f2865307422a940e8890903b63aea6c9c68b15aa09641c48ac31b9e22742f882fb08ca3f048b7836c83a315fc4848757058a3aec15381511e8a074c11080470f521eac73b906f159500762b486ef003a256c4ca89c914361ca44948b651b26284c0e883a1154a1aec39489350f4a24ac5f685d70c5a188482385fc8c5b15fc2be8a9b0f9e24d43d2892916ca24ac5bc862d25ee0154000827501963ab26c9c68b15aa09641c48ac31b9e22642f882fb08ca3f041b6813f1df918b63ab86bb153603dc5658837059e054200ec01d0e5509d649988d512562fb40d0906b0b86127c860401d926623542b4801d012202342e189e0803b15a422186ef0c5a24ac5f689230bae24c457b92ef183a24d43d2881f16f2194c00e904704ea4bfc517462d8ad21bbc2218d9312622bdc2eb92ef12562fb460e8653003a28bc2218d9325fe24a45b28bcf0c594bfe1c9839b14820bd465c8ad48c5b24c457b81f90bae4bbc4958bed183a24a455a881f16f218b297ec4f90b8524e62f789389b2724c457b81f90bae4bbc4958bed183a2de42bc857d0afe4bdc6c987c083f307e435d9064a5f707ec11052f984b201b2977c037006a184a6c9c88325e931a6634879080130fd46c98008816f2b2c43480b6a11b0a048464c6998d2287c540897b136a27a4308864f08861ca44988929126624d440f8af716ca2bac5c587a50ad229e42bf857d0af209d43ab86bb0f82220c97a8ec1208e248a316c1fb0c5a4bba13ac57f0afa1d4c1d18f4125ee1f0449181db04ea09ec3d682230ab6011a97bc57f1d814bbe55c81fb05da4bba97ac00503ea108c30952ef866a05dc7604c6998d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1bae20f8afa8a9f102400e864901560f844de89f1150a2a3c51b8a8b0cf6153c53e86eb0a92466c5338c23259614244a189471c6a215c46a82e9164a3a6c55d46eb803a0f8454780ab151619ec54291dd0c92192c02586ea8a9f00741f08a8f01562a2c33d8a8523ba1924325804b0a9e1bae5ea91d306f10f8600e80ab13750a7e38f85168157102400e86530dd62a14547887b06e2445435285d7146e26f44c18a4907360b9455289431282211465087f91062305460d83e123ea0d3c05581b5053e1e5c4168f751b0d399e2b68aa697ab250c4a288571942378c5ea4e15851a0a2411a4bfb8bae0c6a5eac6f909ca175c352800917f51bae204801d15aa15b42b4826910f60dc41c48e670e56433c495893112522de45fa8de315ee2d945a586eb1cce1a9435686ab1dda38544f289b112ee29dc52185d50e560b945ea835d125618b441981b12031399e4f6897f13722a0c51a8a470bae1ca41cd82e5125624a449a862d10662d943d281d71da6415c6c9487b803a15a43c2856d198d1bae7968aa5133a290c5209065074235e46cb820310f519d6349809705a2446433a84db0dd5385634d86a51dda4464521824106e60b945ea49eb87360dcc1728e1490f70c4c97b440993d6007454783010c96084c7338a8b0cf62a1435285d723a60de44a18941128a252442b8ca111ea378c3d285fb0bfa10246bc86590df2127c31084bf03c235f443d880c9ccf00747e88dfa9ab707a49134cd1954a4a0473341a58a9e0ce406881a519a127ae2b4801d0f0a27aa66cc0bd224d27ae6fd91dd0ad62b54770874f050a1cb44948b6523d23364461c39313ed21860f4806c8b0f32ec56588c30f56161c024816e8e0f03fc57a464f9d2e2b32232c9eb244506de4fe8e811415007600e88610c8a296c10984650aea2a1c2eb8a931382261c4fa84051ab629fc69a8729125624c44998bed18ee23546598e9b1cb609e465d87b50f5a193c51c81d71cee31e406180c7036d193e00e8a8710c2191452d8a9308ca356c383864e9ab715d42c58a690e5e356c96a48618ad2193c00e8a930e561c1c8088a388e0f11941c38ad50abe1584383869710c1404651281dd150e175c49582e30c5938f665d87a79cee45f45624465803a2a1c2eb84651c7a2a4c2b58ad50ad23b8413487a69c7b4454232c56908ca193e00e8a870bae2a4c56a82690c9e1e9a691ccbb159603dc452819b25f91e9e53f8729126231dc4958bf516f2292c4e0898713ea28e48f7837305ca351449f8cc51d3219147bb8abb03ae296c29887a72615193e549872912522ad41348a4b150e175c4e089870602348c3278a5b0426101469a8b951f623fd40d78d9488cb00742328707803a2a3454385d7152627044c389f50dde15ac56a856d0ad209a453f8729125624c44998bed17ea207c57b88d519f61c1c51c83fb230a296c3228a2523c207748c483ff1c7a4bc43e2c5d719762b2c4c2887f158a229497f857b25e91c1e00e8a930e5224ac5bc82f50e0e2f341b68393050247fc05e85170a3a1c7c2028a5b0c8a471a383c01d150e0d241348a930e5224ac5bc893115ee24cc46a8bed19f60c0438382f50bae049c0a087c525b2193a3e2c3010e5224d43d2893311aa24c457b8269069227044c389f50dde110c3228a25231238f4808819f0f8a0f3405e83932475404665d8acb016e03dc452817925fd38f6358860d099238f2383c5d71382261c4fa86ef10d23a6c8088153033e145c28e85c3080a130427c8a5b1146191443f8e7725ea2892232c68b15aa1194383874e9a4719146918a249e130bec1b6446584b2119474f8dcf1201326617185d703ba3264763c62d11d13a0e15b83689cc30b9466149e384a20d9a42dc1dd0c5a2e3a385c01313c518b65f68bf51d0620ca136c01501a5014e3f292c6803b18b4029801d0c8a2a2c52c8a8513e226f44c1821315aa09a48e984050c220de48d689431282215c4488ca119f61454676930d035e3fd2029c62d003a191430882130ad62b542b482690e523b1c49988d512522ad45b2893115ee24ac10986ef04da4bbc029927115c61d646128a5514f229143858f0884db2fb410989e5136225dc5298a8119f6101469a930d172a3fd438f81af2005014e4948b6512622bdc977805312622bdc63b892b080a34d47798b9504da1c7c9778bed183a20c453c8a4510b615f42bf83011cc13b1e39486111d8d4c267d4849c9d8f24cc46a892916ca24c457b892b16f22fb498c8c1d25de3b1c9388ae314aa29e472d84051a6a4c3428e81cf261228ca98ccb7917da27944d8897714a62a0467d84051a6a4c3428e81cf14624c2605e91fe9d8f24c457b892916ca4bbc029893115ee4bbc4958bed183a31dc5bc84051a6a3bcc28e8b95039e02f438f8d1110b609b6357826c90b72de4202851d14f228cc98680c70a621e9e27782a58f561e9a029c9d514aa29441bc8d1719da15e42be857f054a1e6c444842300a60ffc5ca462d803a1914316885b14b23b1c984868b12093b1e00e864510b629643168ec72613292420289f11306194c3778ad50ad209a453e8cbf128625044a388911916235428e8e5b0b7a053c7384ec7a6122b52482cad50abe1584430c38904b248f4391836c90b718b43c8470b8f9e216c98c462d8c5a1c2c2b4919a8e1718b4542801d0c8a) (ReplayFast.packedGroup 6 0x20c4175934321d2123c5618567265f090499750e9a68a429c8748914a68b484c334924a81e348649a480f11da9381e34d8963133a290c52389d11482381c87f872902ce24ac498893307522de457b88d50402080c3068ec109da13242dc4f3f95aa09a42b6801d1a6e159432486531e7e4cac663872906e224ac49a8bf510621e9486790f926860d441a7934506122cd40d8809f02962cc61e583cd052e05a45984f3f95aa1a4c134801d1a6e1594324874b219e1cac4958929126a2de45fa88310f4a4d2c79f8fe7a6863f9a79fc72b12522ad479f9218a697433c395892b17ea2d2c4988af71bc62de434d899d1486291c4e88a411c0e289c3168e911a8a3a5c6bc8abb26154d2654b803b24314d1e243866ea5fb175c5184d37803a159432480b5003a15943248729126a1e944948ab5125620c45fa8b79219e34dc97e90f8a68b28c48748a2aa5fb2b5434992fca6870e5487c52fd8ece1dbc3a583931fcd43e65218a3d21d3175c6954d37a19e34da7f3c2691dfa08cc518899912be28ac2eb85091a8e404c6958daf07fe4bf2119c2e5198a0dcc6c981cf069e0b0c87440b5816a37ec00e8ad50ad61d1c3a581e9005a3a7c9a180830a063f9c49c807b05f20c9418f80cd046643e29a1c1e90ede199e91b83b8816b37ec8d88a972432279c4e190c900760be405a87250ace199c56a874b03d248da9a0cad50ada331c14191189a6f486469b89e6a67f0dcc51a533d9512274c50f533b849238f299cc4df09b60fcc03f533781060204373524b8ace492c92b53358bbe3982889c4df22254cce2159116a66302d462084ab0acd44ee2ac913a9e0317842f188111f7e3c042935233885e48ca997c12706ad35462ef8d50a65b123449b532ba6461daa994c421083e43f2993c6f908ee103c27284e2a64b10843755323857e471c90c84a922263b5287ec2eb21f94c4e1758062a18b46d49354d27a43248cc862842b1a4d488694b8a84a0ab0ee44f3503382ee4152773cee71421159600e92810ac93e4656a86971f2115962b2801d0ee6489c5338a49150a175c4f889bd130648848198575072a0bac85e50338ee614248199312a443159400e8773244e299c5248a850bae27c44de898307260bac9108575217944b615b855f2259488600e87730726489c8c88ad5230642fe54285d714ce142452482eb106623a445c884f13e226f44c19221168642fa8c8c77323214c662bd8af4a6271db434d8c430c1e29640fd864514453c1e53187291e0e291297ec2f11c794a9e4f2931313a9159600e856525032b5434b83891a41489e2ce92fd2501485e3418922a30b10bc7ccc053222d216e309832b1985172e2e58ff48f8b489c53145658ad200747cc8565230a110c32293190aea16743948929156a24ac5fa86110dde2b5413491830f8a4a9495382e51a560b9442d8a168f8b1ca449988d524e224a45e3893115ee207c4958b7917da18444b1899d148629145208a3d242e46cc5098a271d36101c1ff8d45168646243e25319a30a191400e8f990e5224a455a85650c222b548c192fd219e34ac93a52fda3c2486481f80270da648c297bc5091cc14bd634d86d3214e00440078013122a376c4645185803a3e6494085650c222b541349183219e1ca44958bf5169634ac4ec89a514c628ac8c28a4ca5b3020c04286d107721db26fbc01700320fc46fb5215a42a004c69352818b3a478481f80270da612d48e3c59d0316061c8e38566a44f29e450491e9834225928e3d219107505661da815900f9159634585650c8a00743628f990ad240fc56a856b05ae140438a51918d8a1d9a7ccc773003936d60a08db51b9d15968e3872b12562fd456a801d0d8a15943b9903f0ece1da42d1855f21f6273c00790ff127e3e622b2c01d0d8a3a7c12c8ac30ce219cc246856507260ed41db91908acb159401351c7a38e00728f0c59d0ecd471e3b98dfaa35b03b401d50f98ab211b279bc76321f2159a6d2c59d0a924674076921882f72bdc6f186a920ca0a6437d41298d521bc479b8a9a815709647e88ac312010076055856914fe2a1c2eb801d15222a4c32484430c96084c3c28da5151a19ec34e812914721cb46dd831b1f5a24ac498892912660fd40eb81df09ca13b45bc8bf51bc62bdc55a8be90df62bcc163840f02f5065666a80f682f727044c389f50886084c7608e7d141e012c236854919aa29a2094ca91151a1a7433d8a931382261c4fa83010e5224ac4988933209a2fb46f18af723ae33ec37d86f915e62b241ff82c7059613b40d781e1100e203443f8ac501ee1ee42118129032a0e7c2bd80e902f536967338da4a337030c55d4da595222a1c6fd8a390e5a24ac5fa8b7917da27044c389f515aa38cc1fd826914963a646628abb2032075c2a7c685261510266d2847a82d705ac0d143e19cce38ca055c3e1003a192432582130a9e2a3c2048a37015615a453e8a8b0cf62a14506844303421a944f889bd018e45f43ef88cf11d2243c4a081d9021216f460a86fb0f7e05dc0248299131d45f65f68b7917ea322c5928cb51a8a2aec82bc71f1d2d40662eb8b25157617ea5eac50917a94046395892b16f22fb418d85fb1a8a2aea7e8c2591b9d38ce2b5838b0e9d246e33d92cb1bde2dec4a181f10586215c48d823498472bec60a4bd59be638ca43dc0e71575)) (q (ReplayFast.packedGroup 6 0x37e41ca884f10a62154428837717da2bdc46a8871179230549778c891a123bf456584cb02514d7e52385d720dd4d763be935ba3062b529acc2cd22854d5e05980d295f34a8c57c8f14a5670e54959534b83ae2cc2107c20f003942ce17290b2a68b101452b5341880a3e5a99bd28b15214b4653290d114ad496e217842b092602d205cc567126e02e40a1808324b54a7e5348b7d141d42fe65090bf2545473699b876aa38f477434e8a8ca3632a2451091cd253d30e661c860c9bab4b44531871b1ba911965238a65236a295c53d83ab18a1083e88787330ed6203c3b391c721760afc25a41a7880a296a078c64d003a151c29a842b085e119490c91b113861c9405a80f1041e499c334866d07760b040d3828705120c9230ac4051bb6185447453378ece4c9e8e090b6a38b10148e253238a124d62837ca21218a41ba845cbdf252d326e50b8a2b05ca326a6e0c4051b8130862028c2105c2330c46d88ab164e422c28c4c21880a0c8418f80bd039e3082628c41918a149662848a16a21f443c29c4dc180860eac6e052078af22b82887c53520be02d287ad0f5147143ce52a86af14b542fe4288ca118860b4a693c2eb0bae14243fa87211f2e2bdc20383ff0c1a183c6bc842104062bec0608a9a901f1d9c407876a911f2c0c48b480fa22642da05ad10f0acd007600e8565111e349c5478a49151619ec05a93370d362a142eb864915aa15ac2b68269217e0c049a582eb14ce4d5c923850911ee101c76e88330fea354421088e915d635f43078b25113e203c87850bf9a4e1594524888f0ada15ac00e80b5266e19249a58fb3872a42fa447cd27016a007436e86db122e2a142eb85650c9229244478dfb15aa1d1c9a2802d091e2a5c56182eb072a159c9ab8241024e21741ab488f911e349c05a801d0dba1b6c48b8167150a175c2b2864b0426292454789f1137a260c51b82e51f66299c56a82690a124d5c40087211066330c7cb89111006212c6d688e911b6101c74c8b4321dd223e69380b5003a1b7436d89170d362a142eb85650c92292433c802d21e6270c0788a6715aa4d14284893905d620cc207888ea1e7349c05a801d0dba1b6c48b8a371f662a142b28a8f14ce29241b982e50d0e194c34d85d726ae14242fa83951d96217443888e91ae20d3c6d280c91af22cc2874c2c704060f2c8328b2b10d93ece05a85650c92349c524801d264648640778be3141a29f4620c3951d89199e064919a816b00746938565151e29243258213016a2a2c33d8a850d3a175c56a8c4104d20e3418081e90cce0bac533924726ae142420388f71222330c76e8d5116361be446d84bf1afa0924592889f101e0782620cd27146e00742b28a49016a19242b5856d1f660e5485f90e918813ece6938565151e292405a82e5151619ec542869d0bae00747af8a6726ae142447b89111dba4c9c6a84f5fa382279a6d2c0e701863eca3f4d207203102d656a86931d3e09a42b68d27003a2a142eb8a490aca2a3c4f889bd130636949a08f27265a446492c848f0482245c48390e9013602d453382eb072a28dc28483731d9603243f48abb21e51fa61b9839505d6481c6a385fb11561a1455a8b4f197623143f4834c9b4b2b543498e9f1a4e00742b48a7d150a175c2b2864914922a3c4f889bd0bde1dbc4838393013602d41758a3706e63b145068da514ce14249ad8ecb01923d7c80c535b8bde3a7c1c98a4914fa28dc7628a0d1b4a299c28482eb0bae27c44de8983049e17d46618577109e22ac6e2929d87fe351a05ac01d0ad2192405a864aa1e7361c94e884710820ffc57b8ab5178e43ca9acc2eb0ff14d5e74e8a66a66b2a0c8da8a89266a28d29aaccc514654bde50e8a1f0bbe285c97b8a10a6a7290451381d913f9349e2b48d26a6a3136c249534f95064d3694b8a209e0f2a0494b8a1e95d3298c5748a089d8329e40d08a089a6f433c4194d278aca34dc78393370c96084c324801d15aa15ac2b682692696491c7608d26a697444c620534994f628d40ec8a0aa6874134523507994ca3f8c79fca610d3a2992783cf3f0aca192c56a838d03d209a41098d37003a199c9238ec18e5224ac18086111d823c1c86282eb0e5224a455a892b004a4d0c419850914c22694197904d04023fd2760c72912522f1c4988af712562de40128611133a290c52389d11482291451e91b30cf60ffc34e8d7902f62b245a18ec115f615ec294466795aa1d9c4f390e90e8e199a79fcd370aca007479f874723c2349a79fc56d0ad6159469b8649003a3cfc04280811882349e9238611219e1cac4958bed16f22fd483c8fe706e6349a7f3cd2b1455349e9a4872a988348646938549188203ca79fc56d0ad6159469b801d1fce48548749247219e1cac4958bed16f22fd483c88f50ad615b490a8ad51e7e0dc43a5876d030e159c23b934b14663d247f18a34a6971cac86793499252184459a85131cc13c1e3088f06a1d3471c4f35079933a290c52389d1148a289c33d8d451d2e40627f3cad50aca34dc00e808307721db44f3874b248e3cfe395892b16f23cfc49a87a510622fd449490cf1fcd3cfe012899d148e27445228a27147a38ec82644898106005c24481430acd381e7a49079146934de2b2864b0ad2007469b86dd0db615943248ad504d21a4c0168f3f1386381c07887291256) (ReplayFast.packedGroup 6 0x27146d28e610ff222ac436884110ba36bc809861d24ee35c285dc3731d8a2b7c52f480fa07e46442b3856b0ada42fc2498beb00320fc49048d20896b1d9c407876b21761b7425a538d8ece1dac81f86d309694e2e94b8a1aa713327c5024ce98a2233a256fc0c715bd371e0fd8dc71a111d1619f8744a70f073c1934d418a1206840708cdd109e21545bc8be91006351c083852b07ea01046a04b7d86e60b945be5385819a0c829c1c33f0e794e066d085c2a6ff47043b7537d99ba28125efcbdf19b94d663bc873aa117422c89f4f3b80920dd479d532582f6214a41dca530aa6281a25ac547096a061c0c5883b0acd3a7674e8942a37f0bac419884f209d37ce65f8df3128143961248ff49c3b387465f4dd58162055c06948bb867e1d023dfc1a1075621c446889431e720f443df85c306ba2a941ba8377053a13bc566464f85c21c7c5788320854b3ec45078ec51471083e53f8a2f1436326453c40f1947a297c7628a00803b15a46ea801d01e22acc3b8876b057e0e4c34d91bf0c8e190c10790cf239a0ee48648167030215b456a8cc706e24d641528a8314ee298452990b51d96101427a8a07017a351c19f90e51162010463b8452854b4df41b88269054a0cfc9b98ea30c9e142450042a58e7e155c07d837104d2084c2eb93730c9e14244b589d9134a2934202903509ea2dcc34281d7261a3b4c44682a48c9f175c596896b13b226945268405206a13d428a8685117643a445a84171096193a596c5d7264a259c4d089d51b4a3b2c87480c9165a4dea9beca650c2a295a9acca31146a28ac5148a2f26571424992520d946228ac8688a28a37f007407887711baa4834559864d26564d343b582bf0772059c8e690cf07261a6c2b68ad5198e09a41b88f2f237e284c8f39358a37f3cbc9a690cf26fa2fe68df8bf925494df66fc895b132a272492c8a1b142e36948748ecb01924df4596c1d71af22cb46c3537d8bae4dee7df8c191bfa23a42bb8b791d9d4d365108a47150628d45d6934ca6f328ac50b917114c54dde33d8a32a17f324485f536f9a9a2842906cdd5003a03c455987710ed60afc3208315232201442b5856d077243240c08187217e035487287392419439639f811d0aad42fe00b93510acd375600e80f10ee24d74668cdfb23992f562b58ad51dc20a3c3a74129a3ba37542ef90bf1286334462940f18ad203c400e812921ca191c321910f15aa1ce4399854b266e4dd45ea9376a2d728c48b58a7697ab4dd43528bd5148228bc50283ab154a0dcc5905337a24646da872c01d01e2439432091ef255b01c45099371255a4cda872c01d025203c4887854b21ca4dc22fbca3914b628947688a0e825303c4867801d0252084c323864317824da45218977136227945438a3114ee298452983ab0a1231ac6e98943128a252442b8891108a21443fc8de30f4a0dcc6d790130c3a33542fb90eea6d3433c5e0920788964dba6adc7a5199d2f0654185d726d104a6078801d178219046ad812926e1356e9038a82978303c46ad8a43150e287451891a717814dde5218a3114ee281c9438ec4a6eb28e452d8a7f141e4b6e20290d389ea031c0d08c0297ab013c5ea8a3b14524a4c70acec513fd2f5635285d70dde101481a86790e9e38540f88c1511d22bdc5bc89450a3a4b6c06381b693bf22446d58c4d11aa14644ef84528897175c352937326ea434c5ea86870d0a101427a844b147a25ac4ec89a5154a4c344a0537594564d7c514537394a2185452f50d38bae2f54202903521a6297a5eaca3b149a436c5ea537180e2290a9b4ca65234a467c80552199ee61452872c5d700e243945098a3b23ce27f42028ed10e3e0c5a903c0f1003a356c3208a47146a28848da90b38bae42ca6adc56901e2356a7f4ca3914b628947668fe89ab747bc0388a3d1476481c52040f1803a15a49b480f10c8e0cec6ad8c0114862a1c53b8a5314c2469c1d5840509ea14246098943128e22446d58c4d11aa1464229927d13bf16142e080bd0082277a600c21306023002078d369003a15a49ae864d2432110c5218a87143a0bac1d5937101e22a04692c67b1a494dc65438a7713ca26c44bb8a61234e472c2848943128e224440e8c4d0ff223546d785851a76176c2ee80e710221eac1668e9b008e25e41115369803a4d745238a832432175c3238d5b26d2295a9b5d36b060237ec3bf8c0198024dbe534936d94b63b3453f9325883213d445d4c018d4a4c9451e8a3b18022902992c6a50bae2a944a188571b56313465092a725de18343078c1d26da436c526932519254db642b8405164e17ec13c81af05d63fd43fc536ba6ba291c52b85d726d1356e00e833b0c8e443c2b5856d15aa152c7708d5aa6d34d741758a91218a46d453288b903664b548ee91a50efe37ea9b3ca5b206a29fa9afc5791ae930066008ddaa43300749ae864d26be4d9c2b481292432151c05a853507da135c9abc56b09254476147911d26ae0c7a9b3ca91236347748d85365947a292c5098a41148a15e4166867b16f54d7e00e935d01e237ec3bf935f025304a452592ad142504a6094936394fe4ab450d41298c9a2f2409492ad26c30b344c389c125564a5c1ba837710a621446f1817b10e245068a08a948eb71a942bc875a9793289492c86a5154a175c70e41298bae1a1c34281fb252e))) (q (q (ReplayFast.packedGroup 6 0x11962328a828897203c07d8b0921d2112c5218977136229dc5189287234e294c2848f6d239613d42028943112236ac6268f950a32114c4158c3096132f0451a42f3803a49dc5848443236212d4668872705e623845218a41147a46cc4fe86a50af22cdc6cb48e1a59a04a48e58a61234e250c2848c4d24f904a63528aa5128625144a48ca11bc61e94470896b13b2269452f812905d635e474885d706ea0ddc68087f891c31a94552894711aa250c428937d189a142465088510d4a15e42c28e0b0a4e1f1c2108cdd24b50bce53d8a4712fe26e454191b514ca282c8d285d7034232fc4a18947112231343fc88d51b5e149c17882f30b82238420f8811207549de8d884b519a20074950927725594a868d884b519a2203a74ec2e51d39203e867880f259a472c0788943129214243fc87a50bae46e294fcec7148d46c625a8cd11e5e00748d88443253e2c2619e8b08a53f12d45078cd115223b3453f8a691e7706844fa898714963ec466e80e1109e21544288b7917d221c46d7810720260f3489f8f3aa36312d4668801d23de46c493b9369150d49de19f8b08a3d729dc872ca8315023c445294e8587362a947428d7099b318444194af9a18a2502263d1b514ca282c8d28d3a8253297c79c8a0081b72be43bf8cd1096a007456a874b098e036c19e8f2b067a43940948a43148228f48d98a4519b215e471a81e905c20c7a094d0e523ba1844552894302524c8c5304129867a43948f58b09180204a28f5d1dd148e2a0c8da8a89234a2a9471a91cd9286224432750e5867a2c2479740db898e2be456a877f19a212d400e861101b647348ee90e5148629045238a4520c219ec509903516ea151c51d50e5a39a47749668aa51286252442b87a523d6439453b8a0715023d6c89f8a5324ee2872872caa512863284428885725422a944a388d5128223d44a18ca110a218441808269253e4392950ca791eb6481a94fc1a10b8613d490352778a8e2dd2903cc15183607c420785350e6e151c02782d303d208ea872c85712ae264450482eb20c219ec58d87f921ca17f28f5d1dd154a251c46a894310a225043088a7b12fe27b45418a0b1512068417589cb01fe16f41978fd70afa2bd28e6c611150e2a3454891c7234219ec5ba854726cd036e3a58ad50efe1c9c8e680db101e336417091ea81b7477490392cd154a250c4a08851194223d493b8a6112d627644d28a631402419460d867b1fc60bac100833101ba036c1018c8b098a0f6454e5277954a251c46a894319423134428937d0a1215e42c28b2f1c16149c3e384ed1a76496e50386eb20c9481e53d8a0b234a40e455251cd8efe184456a826914d22a1c5258987138227d45078a8d14fe3b3454891c70cf6349c2bd8242a363374452550e9889629825e0ca4705ca2f02797cf2f15213a761cd8aa51d3a03c2763c39b236d37465348a0f16fa28e2263cad504d22be43bf8cd1096a00746e889b3067e3cac76384c712c62744521899d148228f45138a470af2093a263d1dd13660cfc30890cf154a250c4a087f9218a131c02590e8898f477455289490f4a18444a090c511ea250c650850914c225ac4ec8a631456297c83c906512360ebc26391349d8f18448678a69150e292c4c389c113ea2a3453f8fb11522471c33d90bd0af6349a6e8c56b15f21dfc25a8cd10c22374476385390a6a496c8874ec7896a334457c877f0c223744763933695f315a466884b5003a2be462d9383136543a628490bfa40e2982797ca6926da2a1a57ccad50ad6334425a801d1e5e34b4770874f0cf2184457c873b0a8e42fc8d091dd21d21d5c5529293206a2902874c9431282214464590e7880a0b4a85fca9123622a0a57cd1a315f233669b28a4695f31844966906f238e2be428491a1154a250c44887f90a2e0b8466c50bb946a282c52b8ed114413cbe30884b519a2007499b8dd10e763b1e2a3937523ba3b1c5208a4514763c4633d90349d8f33448ee84b5266e4b345528943128225243f08ca111ea1e948dc8c1b081e47f429f856701b211dc7f192dc9ba3433c40792cd01e214244198cc3128222ac8e58517141e031c51c4cd1803a3344233c77d0ad239046e8877d0d161d3c56a935d0ad2390414487110d921c64146873d0e760d042338f11047133462b4877d003a33447208dd18aa61cea107c743041e18448678dd112c62744521899d147a292c2bc83a1217939062b5856d15aa2fac3a782891a8137463a18070841f083c53b4cd1a6ba1df400e8cd111661cf41a0856b0ada2b5416b8beb1a831c64685850099a34d7486784b5003a203c966935d0efa01c4596c6110ada2b545f582d70e9e1c441b8869b165a28ac51789fb1c8228e2596d29f0eae250c42287f9061614240638a00901f290451e91b3149637444fe44b58ee2203c668801d0ee21cec40784b50e7a2acc3b582bf07261a6c39390cf21761b6c1dc81670ad615b456a85690a06331c13483711a820cfc2a9934d1e5e3b1c5218a41147a46cc5964ec7a19e2fe495085091bf22cb450d4d41a19e155c8db8d4101e23b1c5134d41a19e46dc0788ec7145e35044fd4ec78a123bc456f8da51d96281c50289c5132203242eb90e926f6075c7638d7881e303c451550bb8ee24734407c77115661dac15f83b9030e203a7ddcfbb0f8e439c1b990bb1402) (ReplayFast.packedGroup 6 0x44466d790ef159644260648516a1df1a1c0ef8b248173028c524830101713c0638d8f00a1d31d44957509f8ea2472a56fc2e315bd3a9617e8ea4803f023400f4d0188723402840c5ef24210fde17483f696ef1bbc5bb4fe78daa47842f48955181e1d9c2d38fe69feb1e048c189708b1f1b543bc87670b1e17a42cb8769031e3f9e3d98633131a0adc33b91c9095a1eea7e7c33101d2039c8c64fb39ec643ba05bcefd016d25b65dd896c9c4f1ad471340c19da603024bacf6312e9249665389249c77009471d4f958716482222cc54108b13da60478f689edb2b0c9254adb88422b6a490cf63124139062b48e409d97008c7fa4ea58e464b0a205c2f50815007e00f91749d1717b48404e6580d6449a654c2f5195138561808f6c9b031dcc96c4d7d80d648ea680c5eb244933462ef9188986300648844c078b3a44425e0c2e311890fde28683f682b31b740ac4b778c0a471a5a6c2f722791a362f8868c966f0d249664ab789363992245c08509150a4624d8d7c80bb0a4402e41ff959632ec54d81ff15891fa61388279199616dc38046b38732066c7e7441d8e5224ac5fa8cc5126a1e941d7893115ee2fb41728373166a032406189a513b225ac3f491332032075c3428ceb19761a9c20e8ac487cb023404783d2817302e40518a8514fa299c51b82e506e61acc55b85d707c92ade0648eca93d715ec0cd85bc83ff1aa40ff860e87cb194c547837305ca299c2848a8513e226f44c183e501860c2c423884110922fd45758af7178e2e2c4378b430a320ebc4f58b250d0e1fa475649eb83be17e40bd8eac87cb0dcc28483e5108e21044248bf515d62bdc5e38b8b10de40645a18daf075e1a1c65d80f70fd31aa4005860e87cb0dcc172850906160d940ef81d723360f9434287e887cb0dcc65d8acb112e2b1420f83e510e20ebc23e88ef0c26183400587f38d4e2a6a23ec8030fe6149c2bb847c87cb107c6268ca107ca2d0c23e46b38146299c2848a3705ca2a2c54285df1cc2210446d837306163a6406185cb951e2a144f889bd0cf64062114c0c30a1236bc89981d723362ada05cc0a30dde02e48c885cb12c627445218a49148228f48d98a2714961cb42bc892b125224cc5f68b7917ea2d945e388d50b0a149c74d84210bc208a417382e918260e947df4229933a27444b18653045244cc00080e519d517861d186bb0eb9172e05180b923221a2c37785cb0bc2297c517931714fe1cb46958bdd0baa27aa2f0c5e114564a6451c45e18ca60b941b9872d125624a449a8bdd17da2de45fa883116ca1e945a6830b1d32030c2f08b370d662a1a59bce9906e60b941cd8cbf154a34ac5e78efd134a3a2a359c9c113ea3b3411445e18baa27ac2eb8a868b97260c4de8a8514fa299c51b8a93250a14241728373073632fc4a18941128e31343fc883111aa16142f085e323ea3a6c7828e731bd902e605180b912c627445218a49133a28f48d98a45144e1cb4495893112522fb45bc8bf515ee2ad45e390cf1d2e335425ac5df1b5e44cc5a18cbb01ee1196359820323750bce2bc8ae28173028c1798a311466177c05c444b859e0f3a05cd0cf01710bce17982e506e61cb44958bf5198a0c2c396892b17ea2d345bc8bed05ca112c53089d9134a298c2ef88330a2644cc0eb8cfb2615112e17286111a550bce0518fb2845336bc8998e712031036e86787f881733f9c51b40a3803a12d466880db0ad20bcc1148dfb1386112c887854b0e6e2b543a587470172172c5bb80a313fa28ec44381a1080a13d417c8b36814712d406d801d19a215a411482f3138637ec225910f0e6e2b543a587470172172c5bb8465259a028a5bbca7726c624340f482f9063d028e88787370a96028c529920f140e101427a872303422cde84f8c0281471a94552894711aa25146f18943194236ac428885704d200742eb8c1d240e306c9778f2d080a13d45938d7f082e114c37f857f0436028a584cc071549172e00e8cd10ad20bcc114844b08ca443c2a5830114f6291c5058a57080a0e6c54185d713da26e44bf8ad505d61efc90c826910ae214459392970b95119606d82291bf60074668856905e6112c88787370a9612d453f8a9114b6101427a8a0f034237ec3a58747180602e405e91490641112e2a385390e8202d47de84a7192e11d2114c01d19a2036c2b482f30452443c2a5844b253e119452089fd144e4b6c51d49df8342031c2028c02901f1a9427a8757101e251c4fd88d51c0102e62f7848f22ae1c942b680b8901f1a942eb90350d0a1a1c202875716ee250c4a08dab1de62bfc986466da526294470a8a2888cb334406d801d0ad212d41798229221e152c225929f259a01c456a821304d245ac86786a50bae2a944a189451292215c4488ca10ff2378c3d28c1d182a4bbc7968465080a2c9c2fd81af0d0a4c2c7fa446594a228a478d89fe889712d400e8cd101b615a41798229221e152c117ca4b054a29fa114c5690a8e14e429a87410e7602d421584a7192e3a940888341045e08a456a874b0e8e45bc149919d0cda2bba179c4b519a246c4179844b08ca203c5218a7714c24a1c8d38a53161213d428491cb080a0cf44a189df128d203e66880db096a46c4179844b08ca203c3528aa5128632846c0936a9613334425a91b105e6119439388e0901f290451e935f1475)) (q (ReplayFast.packedGroup 6 0x2fe639380b917931df47c8475b90a2313466a8f55066249a429340db8cce0c2205cc0db149202e45338a93250a2a142848adb197e250c4288c4d0a4e107c1cd8a8513e2260c3ad40b981b62a142eb80b8975308fc11d82af04212bc60d08cdd19e225924dfc55f15aa1d1c6c740b981b602e451b88e1151e29f453389bf0af614245248a85137a27c44c182eb10021c843fa8b8b1b5a23e49108cdd1446283419c8ba915162bc46fd8ad50e9645da5d4c69d0cf62c6c1228d26937f036c05c8a37149223845478a7d150a26f44f8898314ce142417588010fea44f402f8b8b100623545758af7084236bc6498e9b01d2039c57d81ff20ca1a1c3548b2503aa3efa470c77326b50f8e448851681b7028c2ba80b901b61c6c4df89b114ee25dc4f28a61148628c49ae8a8311c22a1c65f89431282251c626883111aa16142938f4b1d360f8c0738af98bba3eac3c78cbb0fda0dd478548e191c228c24dfc5d701b523863b88dfb0c21083e4c78a0881b7028c2ba80b901b629845218509041e3874543420f841e2a0c52180a30aea29842848a3105d6263c50387711bf6317454085530cf64d04529420fa6ba28c206dc0b901b6289c51e8a4113a2258c8d980a30aea4d74523820f14961a941d0875d1286313465085850a4e108420f844995f6183a107d35d148e028c2ba820f14261dc46fd8a450d3a0fe633d88e6841f29045238a3d1aea28ec0c1c771165904a61fc894281b702e406d8449014615d40948a2b14d22994629894310a24a5c50b88e103063002094c0b90892028c2ba820f0252394453f4925883e1d6e1758fce8253083c05c80a301b611244928b0f0aea2be46ba8bc9175204a419e875b0cf248b439185f10bde253c06689be8eb71d6c9b041298a1204a25d4d1a116ee4182107c0b90146036c224857515f22ea453f88e105d6060c1074ba98172028c06d8449124a15d457c8c010a12110c0c1812982523cec5074af995222be462949258a1215d451c90cf1bc24c52224c0db014615d42d085a30ee211245158a5f14ca37ec531869d231219ec52688e7165a285a224c925145e29ec6fd82eb135618542248a51165b0cec5d4492597f237ec59691450a1241bc4c789c5132227e44e3829512492cb619d873d0c8e14245968d7513aa259c52a82eb1dba20cc89e84211abf22e44748c931a532bec5644bf98a1227344cc8a35139e0a544928a11131e27ec3a18d751451263e69d8d6f19b92496166929710a62154428881f15ee200c4388b43124a335c4c740db814615d45fc935d147228ac98a850901b52fe605185750b42168c9ae895f139a266451589cf049e0e4c86790bc83733f8c67d847a817306e454285d701712b8655a8bc719aa3d5429382011f7d02e60dc8a67149202e454282e5137a27c44c185751a51224e89689528f474c144a140db81b6250a0dcc5690371083e28488011066200c4a092d5197e296a0dcc0b90aea083c38d871d0bae26c453b897714c2290c1b987a3150e4a1c65f8c331286250462688310b0a149c1a8834f07c639cc78281b91bd91e8e53b85a10b461dc43d190a71506290c4bb89b116fa281c14a83730e3a0c042ee86110dba1da41c98da517f23b6c10987430f56204c5298045040a13d42028f551126114a04cc71701321c423d1c7770baa1844362868b1abd083e05c820f14c2142452185750f4637cc54347a394c2168c2d090a714860dcc1728a770aea1e8c5708a829abf48a43b44ae193ca290c4bb89b116fa281c61985090ee2429c1b982e506022b8454086dd0ed20e546d287b305622fe419f874314a613d42028b73039e075c0ef82350082114c446888b16f22f1c6d7882b15792b861728e611f42236c50e8f5b0e86294a3d1c24f072642d4503917522de1e8c50e44679abe271a127c7770da61da2107c0b9041e119c5238575147a27444b1899d049d119e05c820f0aea0c04233807115c2060c6e890bf14c937462848df314fe2a446ba8a5a8307154c025864709a616c40c6818316752b861808dd11d8e1a9474e44678172083c2ba85a10b46119c5708a6506e61dc448a8a5f1bf2285c19f8743149a13d42028b73039e462453186dd0ed21ecc15882350082114c63b88d31afd462634e8f109f77003c009801111912b863b88fbb15c20dcc6fc89c912b626541274ae18e8646245708a50a31b187400f51899aea259c4ea89a1049d3eee180934d0e862cb65708a5688cf02e42ba8301165a0b947788467138a2644694c39521792cb61ca80f088cf0dcc694420f817215d41808b2d147a29043be84671f7627f41078ae114753eee5208fef1479119e2d085a321fe254c1c990b513fa45bc8ba8a3b080a4ac2107c64108ce083a596c3011f7601c43218b2d0efa1d0c7204b2d85ca0c04038877d166e190c2338b2c9f7702e41808fbb22de45d48c48c9b949a0dcc64d51898aea16842d187770ad615b456a8ae10a022fac50a8d21127e0a24423871515ee4bd27ddc5a30b420b941b98fbb14be2454500895307263a8a7ddc5091f7545261b982e5193e24fc4fc4fbb86e60b947dd8e6122913eee17283011cc221b41d783951f7545d63be8643270545be320855315a545ae6a29018a2af005c00c82fea29321049c4513d8a1e107c02f512791f21fd205cc5690171435e23990d708e9) (ReplayFast.packedGroup 6 0xb342bc8b490eba1bfc6a683a30d0e368203ac2cd03ba142442b8891103a21146268aa312da088c29380c3018e011c3d487ab1f5601d41eb85fe81bf29dc5438579186626c44bb821301be13d41ee88d11222250c7a585c103360f1435686ab1cd6197616586871a090f163ae83c50dfd0f76202850910ae22446d58c4d17721464229882b018601143d48fab158a075c59340df94ee2a1c2bc8a5311763fbc50340ab97f205ec0558a7f01be250c1d0909e81bf175c284930481571e0c2eb850902f61c9c05c8c4b07ba197405585790d4a30cc06f88d124e21782055c7c7088602aa32ecbbb1706307206fc857103a307406f86159eb2272206fc8510bae14242bc86a50c2a37f2055c5d70a12312c1a4898713ea289416686eb10e22344488865d01be15dc2bd80ab0d522a6c37e86850d0e1bc49798aca8dfb0b342eb8509177e2a5446d88e30b6e330c5c583d30606347a055c2cd0dfa1bfc33c85b707a60f441b8839315b202ac56a40df859a1bac46881dd0bae14246258c3301be1aa4353895b177e2a8c87786f1159644042e0495b91b623945e388230a4e182c10e40df98660b34375891103ba175c2848c4b0dfa3a4437f8dfd0d0e13b420f8acb19761eac4ad881b117223a44c0822319262a6c06f804692b720cc7c98cae8dd707742eb85091896215c448881d108a2a8c4b691110446031c83343dd8bae14243c18c4b02f60f7437588d10f8e15e43528c331aea49c44b385e08f8f175c2848c4b130e27d452d8d750f5e15dc2bd888d11162fb45bc8b2b2222340c82e8dda8dd7175c28488571b5631346508c1d254e2d0c3d78a5b0b0a306c3758c148f5f106470943dd8bae14243c18c4b02f61c9c22187af10e2234448888bb07ba15e43528c3324e217843e3891312ad0f7610985d70a12312c4c389f5141e031c0d0895b0aee15ec1ee86a9153603dc3d4804902121f7c4f5cbed16f244421eec5770342175c2848c4b1d2216ec34389eb06fe0f724f5c1a1018e2b2c3d58049203a04222ddc6fb058e16ea4adcfef141d244e0ec8f71192519764a189110bae14246258b771e5a19742bc8d13186625ec2f0465d92222ddc7968e9111ee175c2848c4b130e2a3433d865c8f5f110c10985d70a12312c42b8c4d183a22ec3d785790b0a1a942848c4d0bae32845a18213189618344ad8e0b12263cb24adcca10806496a3d7c403141d1e0e0bd8bf90f0628845488a830f5e250c891909e8f5f07742eb89ed12fe215c4288ca10bfe4c041ff85868f072fe40bd8a7b234a30cc54185d713da25fc548850904261e0c468895b233e295c29384051cb622e445e8bed16f231dc2fd8b271772113c13c87ae92b72fe40bd91a514f622ec6ae8a0a8f0727b44bf850910a2313429386158842185237ecfa5177d185620f858785c60e847e7417b8e4e02e43b88e331cce184433c8bf902f63d245188a2b145e28d42c388e71421161e5188f4921aa28a451a895f1332273451986110e8627ec0d0858711a2244470386f905960b1c0d089eb1b4203148528d1e8b0f038428488570fc2313465085fb12ca34ec4c4906507fe02fc98c417b8e4e02e43b88e331cce19e45fc86110ee21d440bd8a7714be25cc4d68a7b135629e4284861526e6161c50d82cd1bae3e8446d8bed05ce0ba459588f3121e2bcc6a886fd0842107c24c84088b0f297c28489e112e6084c3a18a0505c6038466188331f2e3b7446d88410fba22e4203842121de3a5c2c38c9282f718443b8817b12d627644d28a6114ca298c8c48f3f149a4de48b887431402100c46889110df61be416384ed0b770684063917d0b7a1f7c0ec810902ee4542201c8910fc2211473e417b8c221dc41a48d6f10e2234447b89110b7605ec5408403143a0b348b88a9518aa1a8c35084f306fa0dfc4f58e6a88071dc42018a531e221e0c6bf44038a121d0c50384031acd05ee3b8817b1ba2142462589eb1b1e0df41bf895b1b420b8c9928fea92b700941e0895a9ba32a5437c869d143d363e1f28c5505960b1c166895b1ba2287a0bdc77102f5349e16386fa8f0715d43c14c4b806e00cc01a8fc282f74cac4f5817b0e86259c4d089d51a4e29520bdc9eb1b1e22ac4588b2b15d605ec9778c1d21de37b40d08c4b0b8537b64e28a091ba31a7455b86f89b1f2eec65b89c514122644693c69d0df61be416582c7156d16ee3088771150616ec54447838d362aca201d0b50aea100a2ddc50921a2349c5108bbf11b6238c4728b2b178e2e2c42591091a8a28844f689b912fe14243c1840707fe2d0c6688075153622940cd857b09f216ea693d2d11a4e1d0c45a8a0b0fce451a6b7c6110ee2215c44887e1108a36ac6268bbb1ade363c4d88a811bae3d6c50e8a531cfa1d0c5034d8f8a1244243b88bbf0bf63d3c2fe8cb71a8a2aec95389c90e8627126b7c89110ae2a0c5df8a211a4f32dc96887431415312e0d089eb0b7a36842ba837f20821daa32ec6fb0df20b2c16384ed156e15ec6198dfd0f72016420f882d113e11ec32e824b1f5200043078c4b20312ade276869d0bae142454d8da1104e20d40648c33221232b455b88ab0cba2cac7d48ac882b3056417e81411dd522ee2a986471175300624783e882b31b7412f81590bde123c33b45e18bae14246fe842111a224444a18f4b0bc22d2407b8f431975)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1412092c2350c2201d409283ef0aea167c079853b081e17cc1fc91dd2596250c4a28ca11bc630645c38a808be7184410985f3150e29fc4c389c11522283c5468c2316ee46245e9860d147223a44778b7917ea2fa473e45f384264774965894311221f844228ca10c4e2dd48ee86110be6110c5d48617183600d453d897f146a39f45054ba992ee26c453b8a071cfa28c2313c6110c8e17ce30691ea87df14e45d48f8901e6159c04190cc87d711c41f590b08397355468b4125846a184403a812507de072c2f983f9950e2a445128a8d16ee0fe22f9c5751a3a17cc1c386270ac2340a68ec33d0be52e1e5418a1d0dc719ec6a645f3a3ba184496589410be603fc4a487a507423bf44a28de31286211442b8fc70cf64dbc6a685fd1a660b8c74b8995157517ce5409061143d072e29a842b1aae17cc0e58627870e269a2f9c33d0397072c51c8a87152228945468b7722e10fbe6ba86110c9a308c3a091dd067a0e840e585752596250c4288ca121ca4aa43068b871981072e1d0853901b2072c6608ee70669072e8ee8626824b36a411a8075067e3cac3238ffb0dc6049439181cb07de14d4974822595aa15843a5825106d9072e39185f30386072c112859b0b3e004456a85610e961d1c91b8fae995f28d48c48a2886b34ddc51a42258a6a14e421f80ef0e960214817412580ea0cfc7958ffb0e4a0bec6ab82250b3e4ba43a3833f0ada2b542b080d503522c2c1688359045a0492611c611150e29fc5488a5b23122a32112c2fb1aae14d429c83ed086a03bc76a856b15aa3e543a3856705a20d841124105818e04125d4c5350a720fb44cdcf890acd08d611a82f5138626dc6114905856608f244ec4b7081908d603a823507c2227439289050a8e312a44ec3e10e4622740a0874b176a0db49818db4913b17c42f7899b11322274480490597520f8439282e1217617dc48282fd05f6226444ec89d187a41825d4c3e10a96312c39289b70be2355c07681410e9614e45da93031b9d08d603a8caf04692b3e2a386758c8e1cea11ac3e100ea19d439185ef0be208d42a38d5702821d2c6e78db506d2097c2cf83be846b01d433a85f10bde013c11a87371aae05045da90490e9614ec29a8dcf031a097c76a42358be217bc3918acf02821d2c6e78db506d212cc04b859f030a08d2567cd57007a01f439982da8ceb1c9417d8c4b0e661cdc2a3804f175212cc0f780670d2648f433a9119091a2b3c11e40ab880a13d481a86850d0e02ac1e24caf867e152c7fd87410c8e312c39289b70be2355c07681410a762ed421f4c4b85f60bf46ab89058e8e24146d94abf957e48f25fccf7319692e0e6a4908c80eb1c9c05c807517f2312c5c18caf1add312e5fc8a611896298c2ef8a690e4e02e403a82f526ba0e1c532867b256a0e848d48379039e34726d1c1cf0c0132e66d1832e97f301d49ae8cb90e4e02e403a8d6f17f13746177878e9adf0bd41c387710e9e0ef456a8bd5050a373c94d4bf997f21c9c05c807505ea0e1c00a856d15aa079c94d4bf999721c9c05c807505ea0e1c5fc87e50be60fbc6e88d03027e04e494d908d03d627dc035828f07261d3c1df8d75010a140c6f9894f017a347c4558b65165635bc5438a91151a476c5124d6f8af235ba6f9cd750a120cf47de87370e6a468c2398f2f23ba41846288a149bdb29ec53c8d251435374639380b900ea36a61c382f52352363e0f48ad49aeb29dc9b18a7a9adf47743ae4d0385ea102c1b6806b00ce42349484c478a12311a65cc075189632be3b88dfa98971c9c05c807517f217bc2f88c22851b42340f5828d1b9d308e17a838715aa3f4465c807d00f60efa5fcc72701721e7403a4bb99a9a28525c1d2cf0eee40fc3758914957f158c1b546bf9c1616e42618fc90d7d260679b867692db3ebc132495b86821cf23e3c37f1b411eae1ce82c707a11e0e27a878285bb27d44e0898715223bfc16e41318fde04c23c1ceff0dfd1bf620f9238898f313426346eb8b4617861db876a82f70b8c64f408983424bb203acbf902f601d44e6899912be28c45158a2f25fa28d451c85091dda15e46fe808911a23a6c2f04089883e10844af89cd011116ee77f87a507a102266268ca11846161203acbf902f601d44b589d9134a298452f8a6914ca175c352808909ea40d4342868701be0f1646889110dfe08ec2bf857d25e63bfa11dc943122223441e285c081bf10142eb80ab90ae224455f408997f201d45328a6102f629a4352808920c2285a044ca5f14d22934055894301be15f4109891111a221c45328a610d4a26944ec823b033e0dfc2e184e50dd6280404485ba8dd7191c025855321ad08ee52f8a690afa15fc5328a610d4a3a444d289d912d63bfc37f86fb0b6e1a1c6d083a307a1037e5328a611b5229a2055ca6514c229a435289a513b225ac42b881d108a328487780ab142e07741668aa31e822d5c11183ff25e22b2c65d87ab158a011c1748d84815729845348a65194230540f88a4d0426191c055804b067e08ec11e828715a902ae52f89a512d6100c500407582f61e0c0558977136229dc54385791866037c50e82cd00ea1bf446889110dd63d2c68286ad0d561f1a37ec1dd10ae224475e4075943a2a1c2bc8c3313ca26c44bb807512861bf23e3c6870de216fc73546fd98a62a1a375c9431222) (q (ReplayFast.packedGroup 6 0x336a11fcdb7047d2dce17a8bcd06ce04e40a0908d253501d62b48074955f15447fd864d0e752a5e3bf83e092372d944a840a38102020c600407580ea00242ce80a30eee489c9c6873a814701d4004859d014616743b88ab307c21dac37590b70952136c23848b392f626d44f48acc914300fc01d853e8a03226446488a10fca22fa004c00926ba1402336d38b1481140603a891b0146166c004877d116615ac2b68ad51c8214045f586430e9e0a2438a869b23de01c43368a4293373a0c1b6491b97920022387c7190e1e0acc16c480f8ada2faa3f2c2e31da112be6ab80f3155d11c68fe8566824707c4055c1cf0471014e29a853920be266a004c053015600246ba812314963ec45438a91144a422c5074123815635d4004804d00ea014c051859f0b3615d493092ad128625144a3894910ae21446d58de311aa1e9416e81230d4a19b41d590731be2103c23882d30a8e14ec09280f3221a141c00a8725129e1f9439a8dfa88e33a442eb84f51e521014593927908a6170410a801e824b11cc23884af0a05048e53b9287143a44fc50340098156014c03a854b024a048c52591ef150e2a4451292ab23420cf494b82cd03f60dc44e18741109e214c2eb8bed103e2bdc0048613043a2a5c20781cf249a4602091c12500ea152c0558053014615d4930894310a24ab419e874102460b769a78a4682470c0493089490f4a250447a89431942214442b81230d4a19b41d58c1b20e6175c01b82dd1e0e19ec58d8d25164a41ec1228ecb1c390b764e182dc82474a1c50e8a43059a38dc1e880d9032614ec22f812285bb306c2eb82dc8cdb4184509412580ea152c0558053024a47bc19e864d0e8104960558053014615d403a864d213649844a1885105a6215c202807126e2479c5ab40ab80a6028c2ba80750156151c5e990cf036e4cdc1179261128621144288ca10c4e433c0928c1b081e14ec06c853c8c4f29045028a2f06e6327a0dbc64701bf0cfc79540ab80a6028c2ba80ab01be290453b897313c229ec53f8a0514a232fc1cd85d705d62f944a19073036e3872298c66d147506de89a88511fad037e02980ab0146084c2ba80df036e292c7d88a87130e27044fa8a91141e296c0d082eb080a13d42eb85c111a2236442b88511b561e942fd83311c260f341e8868501ba105c1bb8efe836f06dc92e8a8314a614c450341b7836e291c505823ba07232fa0dbc301036e068411d8dbf197d14c60d084f519c906de35289fd036e26444ff83950a61037e06f82a5854a292a06fd337024a08ec336839b101d02ae02980a3042615d403a854b067e3cac06f8c23259647744a185f310ae3284313840f0a760364055830112362af653d8a511eb629e248dd1dd2596250c6508d790c224bbc42b89411236291c52b8a8905d6101459388331a661a0c765491ba596250c4288e370475104e47a867b16362c941228ecb106502ae965894310a247742f986110156104c32ec3a1198228ba209c3a1198232ba06fc2130ca6037c18089c308262a1c53f8a9114b6175c6bf88d110ae36ac0048e13081e14ec49c80ed1201104e2098a4114ee26b453d8a51197e0e6c2eb9073080a250c70e820110ae17fc2fd86871d9514c620284f5220a24f42eb894304021a1c70e88571d9617fa209c41324ba2a0c5298943128a251c20284f51b56378c46a85c108a6396c32e801e8827194c2098a4713da25fc52b8cbf0bae10144a1894710ae235459385fb1cb63a6c98d4413847632fc1cd894310ae175c6f882dd881e14ec076803b001224e211dc6a51476101427a85d71b2e08ec81a89471b561a1434388d5157a114a06fc0ab14963ec45438a7f130e27044fa8a9114b628e406f86a705ba21446d58f550c16384a16ec37310e223441d783cb1cb63a6c77f40df86e6175c52d840516e6077c5488a7f09ea27d44e08987206a1a1406f887111a2244466783af1d360b7400f8417187102ae0558a4114ee25cc4f08a7b14a228bc65f839b0bae41cc6f8894312822f94209885110624aca055d0cf015649749438a8314a628c44a189471292101427a88451b5623543d285c108a6396c8c640aba19e02ac5238395267e27b44dc897f14ae28d465f85d7080a2f944a18941129214c442887a51eaa0ebc0058a9a8157433c35280ab197e250c4a08945128e252442288511b5632844188de311aa1e9448d8a29080a13d472d845324f22af600f85c092370e6c35283731d0a0d3c6678bc11b0e35e40cf80a50c422cc2055c6a512c626744e88a3b144e175c0554505947639ec50942359d2a0b6a092d287140e28c47628a42812f43342b34053846a01d43088053024a152c2a38c2323ba17cc04b8d7520c20d8c51091891429025e03a854723ba17cc2a580970aea4b2c4a18941128e215c65088d50a090d8e5448a551412287c727840506c639ea30bc67b23122ee22f9c61123d514168ee804f0c2218349778d7907f249c407f850514f63d6c528450599f6307474d850514ae101459384130bf609e455e45058cf6462448d9019067628a21fcca791d82393c2e0409780ea151c2a580530ad615b456a83f90716034c207809687f318448ee91eb0c1a2f9c1fc83a103950fe653c8ec11c9e170a04bc54b0a8e013c8fe853f01e602040c5836b25d635f4259809704223c0a1f7c4e30ad6) (ReplayFast.packedGroup 6 0x3c5e4c3b512db1dc489b48bf867a252a0e2c5ed05f600448e886e10389119e05583ef0b4215a403a84670ee222fc464c3b5226d22fe00986198e1644bc7dd801b07d21a6c2ea8f111f0d119e05583ef0b4216742ba80750bee2454009912f07d200fc01c86d507d6154c6b78467117d17de370807d085a26ba1f7c07511920fbc84e80750c7602ac2fb8619156517de2b488c900ea02ac2c885f700261c2c4c68fbb00361a6c36a88d7121b176478845f7815617dc03a48c980ea02ac2c8800f0bef1b7c5594591876a43da1f7c5f70ad202ac03a83ef0baa17ac7c3801b121a00fc01e803900fe18c434d8f1111922c5c237858d8962140a1f7c3e9044a103487b8012844b1b7c21b8628815701d405585910bd617b42f48225027e063c6ba43dd8866151c1f5853b0e820444026422597920892168ca0513fe0b44504422580ea089431d85910ad20f740a085e90bda1c8c4b691151335089603a85910e4602ac2c683ef0c4a137489785b10a5e089439d4ba98cf630221f7c0750b2217a42f685eb0e4602ac1f7808500fe05044b6c3bf12d9163603a85910bd217b42f580ab0b1616346da843d07df2ea43d983ef0c612ea65d4912f0c6201f415a8b8697534b9c15c8ba89b6b15346d4c77f0e7535d6040807b05fa25b26b6cb9700213476846836c989708349624591979216425b9c4dd09c218a22c8c075213a01d45b980ab0aea1e7462580810b22167c0c78abf0dd235b48ef863d0c76103c2b5838b1326090468e8d739b6a2a326b6c0ab16e6312c2cf859100ea4b1c03d857503da103c216856b0716264c1208d1d14d23b3453f8a911ae6296a68ecc53128625046d58c4d11ea313c80b8292989f29948da8526989701d439292c70156313c68e8a9707c216c43998c4a9a3b01d405592c7257a47ec2b485b11a0212de2b09244824312dc0904c4f8ad2313a681c3a11a49313e2d89169195d25b64b6836e85670acc157862a98473d6c52d4b91856a0ae43154b73815601d404292c509ba1384314863d211d2cee9bc8a64963304fc04b4a9f84b21a3c33840ab8ad22f2405549f388362b12456cf55145d188e33d8a2086ab12341aa45f785f62c1403a435f8bb21a7c1af43558dae2c72055c0ab23320d5212ac2fb0ad62b541c5825506d9115671c8a24881b32bc3d984a90c550d5603a840d0c76308c1aa440d80ea0d542f485ed0bd615ac58b85031b7200e401f846f07b90d560558075213a0d521f7c2bf0dd10d7e32c926f0ead0d5696383ef0e4a0d842b3856d06be4af41f68355057e0aec319435f86be340c88c807b204d0fbe1f4872506c215b42b38d0307da07b2055cbc901550fa601e803f0c5d0a4e53c8d1d1511082e21b8a9e81f3004c00888a0815701d4055856b071603e421d85350a7e151c4f983e9052503e62b580f90bd236e41f440f995aa15ac55f87251b720bec75280f922d2115410581ec87d317ac2f688a081f31c9417d916923f902ae03a80ab01f21c8c2f585ed00fe05047d78ad481f301d4055808501060fa431d8c7b0d36309c0f88c39086215b45c881a916321c942b380f905c20bf459d842907ea33845348a0f1a8e038445643e981560a4e03a8abf010a020c2b5840d0e4a0bec17e8ea5267210dc23183ee83db18bc31482bd0dd102ae03a80ab03da17ac2f685e90ad62c5c2818db907ba00fc88d41ed815601d455f87251d4a07b431d828b885a30c20f6cabf00ea2b543928ea505f60b842b6856b1b7202ac1c58b7301aa014420681ed0416188c30f83ed07d2159c040825101f206a4160828b0e9e1ccc08f85f684172b5455f83f30ac62c2c1aa41ed957e01d456a87251d4a02ac0f682e10ad60e2c5b98d7518620fa42078251189e18ac34d82b3052619e41058a7b14be28bc6d48a78989f09440f882af052619e46278d6d1b673b5c53f4d6d9d4236cc5328a211512295c0ee8d6c9b6736cc34f8db58bb23fa26d9ca55080a341e86c8e12989f082c6708a7e8417082c53291b5189e2a42105d3790a12313c54685d926cd0716315820b038a4b2489745f79a0e25742fb869f2175341e4ae8d0714f6297c5178da9a3aa286a683c95d0bee42ec9bc850918ae3dbc4a140ab80ea18f40558d070bd617b42f4856b162e140c6dc803f007211ba683c0ab00ea18f43928abf1d4a10b46ba862f04120fa255fc56b07162b542b68aa704b22afa627c579189d02ae03a80ab184717a41ee89018ad636e21eec5ed0bd617547c389010036243446482d18d3e3c42055c0750c7a084c2b6856b15aa103439282e105f60bf417a8c231a0635d41f483f31a0e0824168840f067e18ac027869b01560f726bacad507da158c3148b0b0dd1341e03a863d04260fa41f9820905a2103c31582370d36073c1eecd071aea0f7452f8a5114f235b628484051ad90f766d483dd146536a62ec8f1126ce293486d900a87bb298c4bd83dc9aeb35d4683ca65236a29ec8d28a91189f313c6834d7586b235d45a5867b14f2298c1eec9b5151a295472785791a0e0f744a14d75908e31dc33d8a791a3b384c52a4d03954e36ca657c62f215618a261cc4db09ae18a25c8c56b07162e42613c62b09be18ba611c43d007a18ba591c33d164530068798a5297cf06042e94be58bbe196a5dcc1fb19b52ea603e8b8785fa309a5bac1fb0d4a))) (q (q (ReplayFast.packedGroup 6 0x36f42078395218a0bac639832e9efb27cc57d859d0aea1ca449988d524e23df452f8a3d1d36269439489350f4a24a455a892b17da0c0475991930cf6413467d90a587fe41ce5f682eb072a03fc419832f0c4225e483d8eca9efb27cc57d87290aea24cc46a92711ef93eae3c48a409efb1ca44948bc7192636f420785091e9e24ac5bc8bbb126623544988de317da1b8471e8e9b1cc603927a4c1f12415398e3948e079c0e24aa072c295268619ec7ad87f719f628ec1ff8545142625e454a81db01ca368271eca411c0f17649354afb876a0bd45de81411ef927ce2ce89f315f62a2c53e8a3701720d245478a850d3a177c2ba859d14ce30cc28482951bfa36446afc69d0a12177c6fe841f084227c44c18d5e9b232a3c33d8a850d3a27c44c18bed11ea172c3728cfb000201643dc889f105a092c7d54afb8aea16746c8844313e608a243dcafb0a5108a63948929032a08a499a8a4684531ca449988d524e224c457b8de312562fb44948611045228cc4cc895f145e3d249bb8a27146228ac703860f1d221bf474d82cb20f638f2114c729126623549388929178e24c457b892b17ea2de45f6861110f625ec4da8a63150229149aa8f2106e60b941148b3490f71ca449988d524e21ca44958bf516f22fb4494904d0fee21ec4d28a3d0cce0b94731487b978e14247a78c93221221ea0cac729126623549388929178e2ad44988af712562de45f68611052a11e44dc897f236a29945448a3515063c846d78b430dca065465d44798e5224cc46a927112522f1c4988af71bc624ac5f6861120e628cc4cc895f145e3d249bb8a311456381c3078e910dfa11e474d842119260b2c77f907b1976039456250738e5224cc46a927112522f1c4958b7917da41cc4bd89b514c62a0479085091b7a324c87784211b5e107c65d88b301ca423e7c98ac4a0e71ca449988d524e21ca449988d512622bdc4958bed0cf61fdc3728cfb1ec60ffc8378a6114be3cfc5798f0b1d3613b465d887f084541be82681d70e5224ac5f6867b1ec633ec37287f7069224a45e388f516f214247a78dbd1926199c7908abb1976039441288971d5a092c3508faa955314243fb83ff19f629dc4d58b4303723c2c55484f693e736442ce8575096e27cc5458a8f146e29241728a670a121b842ec8fa100be288c207854493e712dc6c8859d0e5224a44f991b5151228d45238d378bb239824f9c5750e5224cc46a927112561b8483789f3146643842ec8d3693e71ca449a87a512522f1c4958bf516f20a54839897b136a298c52293550a123c846de837305ca075c0ef8daf19762b2c1d78b351536030c4f950738e5224a45e3892b17da41cc31f82090c5618c42ea840f1b7a28f41728e6106e6464c2898b34a1171a844e9507392562fb449485d9209a375c86592591cc1151631f8544a0df24a45e3892b17da297c71d85090c7e0824293840f0c61419e55d904ca0830ffc4bc4e3b94f228bc6eb8a1a9b2316742ba9041088b1ca4923892b125224cc5f68bc711aa2af493885b91c9e111433d85d91b21111652b8445189d3646394892b17da41746c88e3b145141766598a569c771ca44988c7712562de46c88aff063638ec526504194b2099e5458a8f14fa35fc1338f5a9f57197c7d58d32896f0ed425b503f9eb62932669ccd304713cce00b8f32a0730c2c5084f339e664852817c187204f120c2b3501d876e1dba80bc209201b012c11c4fe98c6e15927e4c6cb0c6e18c230ac61513993f1e02e91249f870d1411b4faf8bb21962241c4d707da025a0a1c069090601ec0a149e3876a278a7d5c4c505213e9624f85b88bef18fc10485f70bda18aa7cac42d07e53e462ea87249f0f192c026846e9efb1c947b9c5eb0bda01f27b8c63f046d3dbe34e8ac90df609c48784f6b827a159a7accddb14bd3d0e1cf8af49e77014408e4f3794a629dc6c88a8284b70bec008825b23a20d9a799c13d012d3a760418e9c9e5f17ac2f6807a9c833ffc720872b1e572a2c5119171146d3906495893117da378c7204f298106061c04b8567003217ac1f6900c9cd71b84104862b1cd618c2788c73112522ad43c44f0b8cf63eb2105c5eb0416004a112c5eb04493c0e1668eeb1222341452c8e2914513bae42b8bdd0bfa1cac0ee8a369dcf3dac49f4ed7a6ae02d2768c19f07993b1e17a91ff07060a041b64e9d8ede061c04b85671d070fb44d74bdf872a2f7c89f4e738dbe4dfa735c5eb0879399e2f587249ca317ac03f4df79bee4082720d2e10df24dbc6eb8f331435382e2d085a3002537e60078013007137de0af81a89be7003c009801a920b0e5487f4235846a42ac4824df1a3820ee43d990ae9b7f140c2354db987721d940c385671bee025a6dbd2a5148535d62d08c0c99f310640fd80e119f233fa1f7c63507dd35be36c8f7c824330e41f68cae805b01d4090802c8f631ec44a74aad891e431a1f4d1b3147629142028aac807b00fc01e807d07d218c42f486e89793365452341c5815607143b886ea838b02ac03a81c50c6a1ddc967903f07df1b2c89741c5815601d41f7859d0b42071431d8d651ade2f226b2c019002210f43708d64979302ac1f78075038a18ec31e85a10ad22f24009870b1d2a3eec75d801b007e13d485488d708cf19ec7ad8fa31529071605583ef0b4201d40e284671adf) (ReplayFast.packedGroup 6 0x42a446b887d005e0b5434d867b19f63c2c6a686fb09da0b2c7d942d59926039c897904d1eb633ec3fb8fbb165218fc4bc8eba849f17a431e8d6e825b1ca44948bc71b7a14244988af716860754649412382460b5409684b70aea167414a812302b202e43948929178e24cc46a927109662ad4127897f14ca2a0c1ca84211249093e2ba859d052a048c0ac80b90e5224a45e3893311aa49c42598ab5049e298452f83951b2a182420e8510849f00dc2ba859d052a048c0ac80b90e5224a45e3893311aa49c42598ab512562de45dd887526521ca449988d50aea3a6c4948bc7192624ac5bc8bbb126a1e9455a8bf5052a0e541758d9501ce03a440a824f1461205601b83730c3a3aac006881519d521d601b932914ed12de2ba859d052a048c0ac80b90e5224a45e3893311aa49c425989350f4a2ad44988af712562fd46278dbd14c225ac4d28a5f072a365474d8201096e14461278a2a896f0bac1ca83af0c3a33ac2eb86a70c1912ce8d98963148628f4293852901ce03a47df85e305da34aa16ac6dd1125093e4df8dfa84870dd46d0420f9426479c7fc412d824617a436e812d03df0adc2b69118825b048c4df89548247168409686d3024601d412787770c6a0aec1588bfd0c62026422b8c82824704b42ce81ef0aca083c25b80b9048628f453088e11456433c1b9872d072a3ddc4958929157228045fa8ab525ee012c6628f5505aa048a121c1ef0b3a12dc05c812d052a15d447085090e5a24a41218bc712f627a45408a451466324c1ca80e715c1090e2ba812d03de12dc4708509041e110c377892b125224cc46a927104fa177c2598bc71b7a107c21085091e9e2de45dd8ab517da0a5412190fd144d090e74d8242896728bc7308a4084fb24ac5188a4305ca3362121ccfb0dca016456588a925fd083e09681ef0aca1b4c2d0877301320ac44a941ef825a2384096859d0aea083c7f4827d03de1b4c867824305823fbc5458a331c4a287a160ca671456389450b4243a19e29245228a3d0413176469541ef972e0b5410481ef202e0d147b841ef8da612cc0f782c1051e1d8c388420f8b3a04b42d0820f04fa14442ce8575219e0d0c43a895d0bb2090c4abcc9b1455090e2848d2b0486283243ac0510b3a15542d18df68a2329245228a3b23ce176469a427d876a254a107c6391cd507464c789f8825b07440e280750b3a15d409691b514ca2a2452385d9041e09f445f8243141509f631d8a890bb229943708575146a0b94636420f94ae10141759218825b07440e280750b3a15d40968a7914c62914284851104fa22fc107427d94c62914519827d143e2df445d8a088a23167453181c5148a27a44da897b00ea0a542d0857514aa144450f82cd04fa28cc1ca82eb1e6e341433c877125ca1d3a13ec2cd05ca0dcc0ee9143072625b2096c1d100ea16742d085a3038a04b42ba8ba90c7622fc6c18d6704fa27644d28a5f142e280443a896c84fb1b8414a827c90eb19ec2ec8393081a44fc7b9887110ea026c42b88d51ef909f633d85d90a120e54175898f18de1fd44fc895713222814438891104fa0b3466b815118e5359e8d98a41147a359c4fe4fa584ee21a26c1c1d120fe01d25d4c2950a222ea46c18a5f149a119c50b4fa39f46341279bc9111232214462687a506620cbc4158dbd19ae039c0f98415153931be2848851189a1fe41978dbd0baa31ba6c1c67b0bb214241758d830e421fe43fa89671342294450a87a511a2244413e82cd19ae3a6c639cda115292ea66398a3a825b1b842ba8f370c763e9409690cf072a3fbc5158a1706e62ea27f7c5090bb231b61ca805f0e42103c6d68c6d0c6104b62ba86e1041204b445d90cf0baa15142078395201603c27d2c63b0dc215d45208a3d144e176433d8fa52196284c2fe82cd11b623945e38823043a07c475786309f4b28f42ba8fef117627f279bc5111e6e28ac51e8eb319353cde28490cf1e6e28a47d08a149e6f17648678d838a1219ec9a04c739482284c233c4f508cd27ce46a8d7e8a2318f473541d193e607442ce84b7017107fe288871f1e863f3a0e8c59d13e615d43088729125624c44998bed1bc62bdc46a927103a229844b58a5f14c6299479f919323123a6c5798f0b1d2219ec1ff84ed0df6108c165916683a315d44f98729126623549388929178e24c457b892b16f2184414a8509177636f46498f4f03a22a2453c8a811d362d0c6d781d5883e03a407381ff1f7e1a1c0ea831a83a327cc2ce872912522f1c2ba892b16f22eec2848afb088624cc46a927112622bdc5f6861118e629ec5418b4319f60742694d0c5148d31ce4f9872912522f1c2ba8c9312562de45dd850912662354938893115ee2fb430887f707fe12dc9358a43168634a257dc729126623549388929178e24c457b892b17da184479b92d7183a14246de8c931686467c20f8d2893e731cc2ce89f315f629245458a8f0cf617645338a7d0dc215d4133c2671b0629627beccfb0bfa17ec74d90409b0714244f889bd05d62004661805f1f2e200c46a88db081e3e941ff8c931d3617f42a280e712f2288a639c9f315f61b842ce85750e5224a455a8bc718e6298c52285091b7a324c20780d905d60e546c1832f03e218cc3918f73019a158405d4c738b3a27cc57d872912522f1c55a892b0dc215d47be8a65148e)) (q (ReplayFast.packedGroup 6 0x147c02380b90a121ca44948bc71e9e24ac5bc8bbb156a12ca3f4c5090e5224a45e38f4f126a1e9455a89311bc624ac5bc89e5148636bc1ca82eb19ba1c0c1988a0703e203a407384b70a4e167427684150996274c37f8a53143a0b0c0258339047916765dd859d1535168e284872912522f1c7a7892b16f22eec55a893115ee29dc4f08a4110ea175c293874d168640ca290c72912562de45dd89350f4a24cc46a8929178e2ad45fa82290b461fa4290808d139a333c4e845218aee15ec86785090e5224a45e38f4f12562de45dd851f1536148487c47e98a123d3c28f92710967149c99484b28b4714243948929178e3d3c4958b79177624d43d28ab512622bdc5fa89e1148228bc43a85d71d320e5430690110de6364a114d0cf0a12279453b8a4314620e543818cd506e63a646d284b7102a149a096c51f008e065405c87291256184469480470c22147c284819501721ca44948bc71e9e24c457b892b16f20a543c38b43045227a453c8a451b5e04b42bd8a9b12562de45dd8521872a168a096c9e90a1224a45e38f4f12562de45dd893311aa0a5474d812c8453142428f8047032a02e4394893115ee18444948bc70f0e2d0c7a7892b16f22eec55a8de3052a2bcc34e8f2d0fd208a4180887b0af601cc3cd880d113e14849a1867b1edd21ee39489311bc61a747968af715e62b244958b79177624a4407cbc7156a0732114c51f0e5224c46f1869d1e5a2bdc64285090c2224a45e38b431e9e24ac5bc8bbb052a08a42bd879b1536227c29089eb144d1fa643a8a408f0f1424394892b24da290a0cac047052a05640ca8a7d151607fc51b8a85151e1a744f889bd13060d24284867b0f0e15ec2bb8a9b13d6243c74886f90df60b2c77f8ab722122e2c47d4787950a177c547869d069214246fe87871abd07fe17a838703fd1e1e5bc91091b2106561da81590a12011c14a86110e5224ac498892917da2de457b8bc717763d3c3c3869b057227dc0ca85f7168612d428489e914f22a24519857b22222a6a25ac6110e5224c457b892b17da2de45dd850912522f1c7a785f70dfa310c5a18bf5101e15ec3f489ed146a1f047ab84b48fd315ec284872912522f1c7a789311bc63cb40398a9b101a1ca44988de31e5a2bdc284892b16f22eec8ed8d790e5224d43d289311bc624ac5bc8bed209a44443f481e0901f1ca44948bc712622bdc49588f517da18445548a7a8bef27945408cfb0bed1e1e1da8609805e1dba25acf21096917de5408a77146215ec2bb86e51e422b320cac51f15f6110c0ca405f8ee6017c158880f0e211686398893112522bdc55a86fd21f9148634e8729125624c447a8af715e61bf4290849d106609247e042d5894e45ca0ffc9e315a9073620f842103fe21ea02fc6d30ee61db2023c6e1005e43dc15d80810b22039428483931bfe0a5416a805f0af615dc0238983137a27c45248a8f15360bac0e6809b1db6330c455886d0b4107362bb857b052a26f44f887c10f5a2a6c042851f0dc20aec4c182b7072602047b9807d1aca110c2fb8a23059a0734437890f07a205442db8f4d07dd073616689bd130614245bc8bf51b5e24fc2ce8a3710e20bdc40e8851039a33740e7903c8b471424495893516f21e942d0cdaf0b39011e2bb857b07260a54023809b096d167680983ee896f15dc2bd85090e5a24ac494893516f220c455a8bc70f4a2eec7a790131dfa1edc54d80f70fde04bc13382eb1b2a144466e84b7197514461ba83cb04d60d3225bc7b70fa61cb44958bf516f2015c42c8ecf019606bc66243ef9dfa3bfc56583750795099e39689350f4a24c46f1892b16f2291c6d78edb15961fa4343831a808f021428f86e105760e4c302829501023dcc03e8633035a359420784430bee1d3461f804683ab0dd456540478e5224d43d28929156a24c440f892b16f200cc28480e701c2404c77e807315361f0440b87ad008e07546ca820505923b3a0eacefd142636bc1648aca81cb005c2f581230c65017e16a802f21ee0aec6ff86e10b2203945248a8f00be103c8548a8b241619ec133405fa1ee164452482eb0dc2142415b876700be0754545405f8bb2017a072c6e10a3e1cb4495892912662de45e388d5177636f4938840f2152482c694872d12522f1c6de840f192624cc46a8e9b0a123d3c4988de312562fb490180e514890b56284802f21ee0adc37087670b2229f4396892b1c7a29e40eac5e90e8e19c2091c3ed218d018e3d682cd207900be01787710246382c2d185a1001e004474a803f00ea42a446b83ef0036071487f859d122a1c2c28485750772263c3b489c70d363a9c4868fba805f048c2d085a305aa429c3c3870b0b42168c2ce89150022382c007887d10d600bc2ba81d500361cb44948bc7192636f4210841f11c2273c3968929156a0b8c7e780e901ce24ac5e3839d1e02018a0eace0b0b46168400780110e5221f4435859d122a15d44948bc7192636f449988d5005e3a6c0738421083e03a457a872912622bdc4958b790a12175c6d781d50d52419216ac1230b42168c38585a30b42382c00780110f0e12dc16a801a88df18fc23744b79d2a0044007803f215223847e486cb1f7644bc202863924010b562d185a10b3a24542ba872d12522f1c64980e91266235474d8ab51262378c4958bed1c16003c0088e95007e) (ReplayFast.packedGroup 6 0x2d1c091c40f1c2503ce040808521ee1b8421982bb16b6039476b407781c600bc0ff8a37008e299c02f8a7d05c603cc45887e3108e3a5c2c88a8f150a0564545869d0bbe021448089f1137a260c040867b231245c452c8e7d2666445c506809700fa103c2a4812704b62bcc03b853906e223c406c8d8707ee2aea079c02f0b22038c0238a8514ce017c53e8de315ee03ca071c0e3010a00bc02f81e50dba21ec00e812313ce0e4c15d82b1240a07044928a830e520bac55c892914422ad419880d916b614e421f845d0a9208e46c791b6924b0704017808501c6017c0f286dd10f6048c4f3839305760ac4902892512a61754391802f003a1ca44948ab513561ca449a87a512522ad44988af712562fd45bc8efd13c52aa67708d0d15a9278e17592971b2a0cc406c8c3f16b614e4207843f0c1a25b42a486a722920d1c4fc8a11129e037405e91350a2d26ae53b82eb066203645ad8539087e25b42a48a1d229e281a492c02f0dba1d9c04080850e8e09720e0c02f010a038c02f81e50dba21ec00e812313ce0aec15892050ece290452187290bae24ac498893317da2bdc5f481c1124a254c391874721f6129c64b89ab16b614d406c926701da15747c393530e962b544dfc1e9064926ae521801d081e10fc30981fb142625b429c847501b203b40208ccd13f9070604080850be2097433c831b19661c944e181cf23ce28ec0e0823700960d124b6c54908ba08f411c8d8f0689048e01780e300be079402386dd10f6007452f8a65147a29843948931072a0bac4948ab5065e048c55c8a1718ee175c7e282b10ece1d1c87d846b149a13d4709840508a634d43058041039e334a235cc97094e0b54876846a92a71b743b787670e8e4722492c081155a01f2091c081010a048c220487b805e017c0f286dd21ee07be2f481ee8813384c51442359482384c51d405f9bfe017a0f2c02f010a038c11a887b052a02040f289b912fe29ec5418a4715120e542ef82eb0e522ae44958929126a20c44198ab50f4a2f24198820101b239dc5ad8539106e048c04b843f024e15242888a0b059e3d120f2c0e3046a00bc43d801d010202142048a79148a2a041758729072a2ae44948935143e2ad43d2832f066207c406c8b5b0a72048c04b843f0a9211745048ec11d8a0f4451982c304720794648807c88131ca4071823510f61022091c017024510264988af7125623d4017829501021844492896d13ce0e4c204869d12a5102649a87a512522ad44958bed12ee27944d88a7708120bac07f904d1b7633ec3508833065e18840d783ff0a2639dc3c78cbb2256067c1bb815492db00bc492861112622bdc49588f501021a6c1ca840912a72bcc2078c7d08ee3f8a204c929156a24ac47a8bed12ee26c453b82eb01fe41347858dbb19f63f8c19781af09da0ffc204492592622bdc4958bed01020214521861715e6103c5ad9331222d224e1ca8a4090f708d40718081010a00bc87b86e107260aec0728ed7012e2d6c093840f086621ec4f689b912fe291c5448a570bb234d4175872d125624a449a8bed106220cc3d28cfb06a20d5c285862106ee4cea43dc729125624c45f68c77157a0a4c394892b17da185c49a87a512522ad44988c77024e21ec1808aff1eb620c45f682eb0bb219ec8268cfb06a20ddc4ea90a51b7521ee396892b17da20c430b8d711eb628a230bcf5b147508d60718047005e299451e82350c2d1e9e2ef841c8c2f2984531872912622bdc49588f517da177c79f89a512d60bac6bc80ff1066142c3c7889b14ca3cfc83c8f0b097a06e211aca3d14c626944ec896b0102021487b86e107260aec07282eb0e5a3acc4958929126a19ec8268dbb17da20c455a87a50c42101c1ff8d95012e41ec09387a706a20ddc65d40e381c600bc0ff859100be011c43d872d1262378c57b889301e70ed44f3869b010a00bc0ac89010b220204308860d081e2d6c29a911701e6192408981151a1208d450f86171441224e01781ff008e164402f80e30e5a24ac5fa815913b226945318a2b14ca0b8c74b872d12562fb433d83fb203121ee017859102b20204042897313c2297c53d8a79135628bc39582e30bbe24044958931125220cc07f8af7156a142c939860d081e2d6c88b80d914a20cc420b8f4281c700bc0ff859100be0ed40ac804714c229dc51889e70e5a1a6c495893112522fb45fa8de3156a2a0414a82e31d2e0b8c54189b113ca25dc82687f70dca3c2c7488abb197613b40718da08a43148453d45f78656184a096c57b16d9011e017804700be04b22b2c80903c114863948929178e24c457b892b11ea2fb43088a791eb62aa2259c5090e5224a45e38f4f12562de45dd8bed13ca2a0451885f720dd017e369856500bd06564948ab51262378c495839505d61c0c198883301ce03a42f285e71022204c54d820509da422a096c0470a3e065405c8509052a1d44394892b12522de455a8bc717763d3c2d1812d13da2a0c52382eb0e0621d40e68526825b1d4414a851f008e065405c85a30e5224cc46a931d052a147c0238195005e007405c812d0ea2168c32985210fd214243948929178e3d3c4958b7917762ad449984b30af615dc3cd87c1113e205443ac577072a43f400184b6902b2de45dd85090a3e175c6d790f901fe11f61768f571f7e0ffc23e44b3852a)))) (q (q (q (ReplayFast.packedGroup 6 0xec0ac80e50dbe003c07140e5807600bc6ff805f07260edc0ac8443069207fc07289ed137225fc53d8a65151e2a24510828d0bb21cac25d892b126a2fb45bc87a519f6404c1a3872b12562fb467d893311aa24a455a86e51eaa07dc69140e5844a00bc6ff805f076e05640ff803b01ca0c041db8393069204644c189bd13e229f448b8a671516288c25d85d90cf63534488891910ae22443d28cfb0bfa404c310834282330c041c983490e5224ac498893517da2de46f187a51e5a096c25d8431023225ec4da8a7914c6287c748901319021a1c1a14119870e0bd48268f0b0fee073c27283f51a220c7c89d8117023211b2072c225005e37fc02f83b702b207fc7958225005e37fc02f83b702b207fc01d8393167614243948c67125624c44948bed16f2378c55a8bc71c76082c072812d1e9e08ac79082e3257e287c99e832f06fa07dc6d04225805e37fc02f83b702b207fc1c98349044a27b44dc897f14f629945478a89236a28842ec872b125624a449a8bed16f22f1c3d28cfb20262fdc1168301068f0d0c341862106350d0e05b8869058a0f2a146c3b723a237ca116ca351ffe0b8c2fa4225805e37fc02f83b702b207fc1c9822514fa2a2c35185d90cf608b417a83870f3a44a42f6828d1a223ee418f422d94460b344de8983146e3bac604887112220df41bf9140844b08b4180802f1bfe017c1db815903fe00ec1c98729126a1e94498881f12562de45f6834904b610c4112897b13d2298c50f8509202638e46d788690d0e18848498f490bf90896218838705ea1ca44958bed209a1fdc0e783f51a220c7c1a380cd0449096e1db83930692474448a800f00263aec4358509202621f446b8e391b5e3e94826422d805e37fc02f83b702b207fc01d8729126a1e944948ab512562de45f68393041612ec1158a63257e287c519901319aa0df41718aa3194622ca115c729125623d43b3867b1b760fd411585d905fa05043a5856706da11dc1208660845710c4112ce8b1ca210a2105c3b723a2003c00989cf1d76375c46b41ff807600bc31f912f044a10c4115846b186d056602f83b7005e37fc01d81590d361b7c0f2c00f008d06a60ff82fb03ca01fa0acc02f1bfe06a40ac8a8f151246d452b85d903df101469a8c79039e02f46884159805e06a417a81590076017c1db912f044a082c0f78015028208342b384830c61082e0178dff044a08ac03f8461028215ac0f48fdd1d8e0ce405e822c835305640178dff04b600bc6ff81a900ee491a0d4c03b005e37fc02f83b70ada06a42aa8729125624c45f68c77157a2bfc1058051068640844ae85d90cf63d6c7818a1484171ca449a87a512562de41db912f044a0e4c6ff822b00fe026c1059246845717b41038c2682b3155402f83b7005e37fc01d865102b20bd41c3822b06da2e0c688831f017a0ce41168a8f236a295c12ec40518f108b6116872914ce2a2c03b85090bb219ec656422d925624cc5f68be9157a1f147ad8a4d23d227fa115c2f5027205040d49197045608b419090211ba905660178dff02b2096e5328a8f04ab2a2451a85d904730b8c6954159807600bc6ff805f07260edc0ac856704aa15ac2319247247e2a8403b809b0e5224ac498893516f231dc3d28aff041710145268a5513aa28a4809906682b30edc0a0836103fe056448b41ff83ca07be582807e83cb49041054159876e47440098fbb11ae10146dd40f39e5a30ac2028e130f0610548c9405f80be00bc3b786df12021a6c3b58dff0076038c09f8f2f0ace2ef404b84830e962b5439283d506d609a4170824102b218fc079924713da26e44bf8a8f151246d45108a350e5221642ec84070cce0fec064892b197639a4562415988d630c2079c63f248e2cec7958509004a1ca442c892b126224a45f68b791bc62f1c71d8f2d1e6a3d3c0728d450192423c65d40e5a6ee4dba071c6df0d36245c58f8013002237e446b801b0cf636ec6408fad07ea3aec272846e80bf00bc3b786df0d3637fc01789010076011c09f8bbd15aa09a49239345248e2a84012816700ee1ca42228929156a017c0c985b703223eb480480d919820d6203bc40514b1017e394892b126224cc49a8b7918ee23543d28aff0b861eac27a8da1149a3c8451440478e16004c0088fbb11ae243400d403b805e00ec03a86e1156500ee02380e314ce039436e89e7056e0ac4017876700ee29241ca805f14fa0204079803b02b231f429a84a7090e325c2a48a0d1f0e1d1c7628aa9146d056601d802f00be038c53e804714ce01dc52482eb072a0394079801d081e056429c80d9016a129c64b847500820704511804b141a068467941c1950a48840fd885315ee305a0acc03b00ee00bc0718a7d008e299c02f8a8f14920e5407280f3003a1b744f382b105761524506896d144648ac910403b81c600bc53e804714ce017c547807701ca03cc54285d7003a1b744f392050ece0204042910f087e15745ad811301da043408a803b1be2097451186790d261d240498f0281e71b740f789e681cb038c03b802f00be011c5338a7d14922a2c1ca82eb151e26f404080850bb219ec0728a850d3a46244738a5901e63b5c5ad8539081e15245798a0d11d223c47628bed1b5a0cbc100841281e7005c99940e59516020404290f70dc203cc15d8a5901ca3d6c76b88e316b6) (ReplayFast.packedGroup 6 0xd54996898082b30bac52241318bb22a6202fc7b519761e3c02f80e71f0103ce2f6894e80df0544871404b85020992001c04b00de02e40019281151d02b6375888e800700bc01d804b00de02e437780b70976299c2848a85151629f44f889bd130602b442788b911d2243c09691db1446000c51b838705ea1a7457984651af21bf40798fbf028e026c17791971f9e3524461400395162a1453e8509025a00bc01d86ef016e12ec4f889bd13060b8c00188b510963a5c079c69d032a11946d08a9b0df219f456540038976142488482e3025a1a740ac8002815b02e45338bed16f202b454280f3146d000e34e8fcf065e000c00286fd04063b3c6508911032903ce2ef867b0bfa073c8128d10815b2de4542869d14ce27c44c180ad117a230457b8dad15e611946bc8cd51a8a3efa056ca670a122de453e910901720d2409682e317da1bbc2848a8513e2260c2e590ef19f6039c0618799026202b205bc6e7203a245a037c03b005e01bc05b80f3151102de037803b005e02dc53280f3a502079205bc06f009602dc07985df0e5a24ac69488e1219e34aa0f2cd8111c21dcc0328db90ecd03ce2848a8311c209f439640b7809601bc07980b70e5a24c457b8465250214243968929178e04b44958b79177624c457b85df13da47c417782ed1f7e17dc29540f3a5022a0a05bca7b11c202da037c04b00de29e45318a810e5a24a45e380f301cb108407240f38e5a24a455a893115ee2a0453c80f303ca080c1ce8cb883cb14244948bc7025a24cc49589e9136a2a6c3e08835041103ce53c85090e5a24a45e3812d12562a044f489b512f600bc34d86a915361f3c0f2876f072603cc30586070a560cac419420996f2142454089e9136a25ec308883301fe36bc23e41e58e5a24ac5bc8bed0a124442037c6ef009601bc0f289a514be28f479f8a610f4e0bac1ca87290bbe2ae4495893117da2bdc6bc841283cb1ca4112892b03ca1e1c0ffc7291262378c34e8f2d0a12177c4948bc715ee2d0c564892b16f22eec09682031536202433d904d13d63dba0f2ca770bbe0792037c6ef009600ec017806f14c21ca4495893117da378c57b8ac90406082425d81ff15e61bbc8c9867b209a3d6c1ff8f6f084621e440641ff8dde3cfc5308a5f0e5224c46f1819515ee35e44958bf5134a27644b582e31d2e07fc67542098dce407448a41ff8e5224cc46a8929156a066c1cf8cc102ee16f20cac2cb0cfe1bea079c73112562de449a87a5202614244948ab5065e0cd417780e101e501be0378509209a073c68880bd10b105667968bbb0a1204b41ce8a9b02b219f471641599e5a2eec37d86f9202a3bfa05bca77235e28ba037c04b0e5a24a45e3805b0dde148463389311bc624ac5bc8bed007600bc0ac84bb00de02dc39689311bc624ac5f686ef0cf63d6c37d82c7096a11e205bc2a90d3a12ca037c72d126a1e9477e892b16f2404c5f68349209a33ec0ff862100de15ec83780b682b31bbc373901d0a12429c4e7812d0dca1a74790808680b700dc019805b134903ce065885880bf03dc56280e71311012e02f802f1bfe012c5328a8f148e2a2417582088097017c0178e730c0a00ec0258983137a27c453e891714ce2a2c52481670a120bac2ec867b10021fd45c58aeb1b5e3d6c17585090ff223dc400880317161c843d28dad072a0cc410580e70cb6196412382491b9a1674072c5771b79012e02f802f1ce637fc01d80e5032a059c0ac89b513d229e45318a450a120e54175872d125624c4494893517da2de46f18c77156a2f1c3d28daf065e2ba480981f1041603cc52a822b009618fc19c82da84570e544da897b143e4cf471c81f70485082e17583950a12328c5fb859c82b300ec0178e73032a059c072830102b21a6c39689311bc624ac47a85d90cf641346dd8f0b1e5a08940f286fb1a9a13b413882c70f821e6c405889f03c20a440d8865e82b300ec0178e73032a1dbc1c9872d12562fb40b3803b005e17647ad822503ca07fc0ac8a4c83ff1cb449a87a5209a18844958bed0cf63d8c67d8efd12522f1c4988de316f21424809808715961a8c5fb8a9a83cb297c9898a40832b24540078013002243fc175872d0a12129446b40e5805e39cc302803b219e1cb4495892917ea2d2c0ff869b01ca07940b38195041629141b992bf0c7e08b2105c72d126a1e944988de312562fd45f68e97041618741154195a19e24ac5fa8b4b12522ad44988de3145628bc5139377146626644e68509032908b6867872d12562fd45a589350f4a24a455a89311bc62fb474b820b0c3a08ac5228ae926aa364c6ca804b039e0b0c821422b925208ac4988de3044a021e33d8f0b010e1bea115ca5f1482142469b420b9126089410583951489089601b80330e9a2692105c67b1e161b9437d829b1b41079648a800f0026004487f89cf0a1234dc46b40e58e5a24ac5f681e502ce03941ca8617148907fe01d802f0ede0e4c1dc816701ca05660ac8f28832b3fac0ca41598c7e3a72072c72d12562fb455e80e5023328a4202918e81cb1cb44988c7715fe24d43d2892b16f23bf40728a63148a0a4c52a85091b2610546d782c70b390396396892b17ea433c74b89350f4a3bf430e893118ee2bfc5a5883117da185c6c98373058e0d3c6d0824919d6038e3508f0a80bf017c1db802f1bfe)) (q (ReplayFast.packedGroup 6 0x142c2ea88a101361cb44998be916de23544948ab512622bdc329824304ce184c97782a704e24c7413f86bf099a2bd213fc003005e00ec07c81e50316017c05c9205027a2d6c21f822d0e5a24cc46a816723222fa45b78ad50d263a7c450809b0422061c3a8851f0726103c13482372426420405e88590a1624a455a824304ce17544988af70c2609c498e827d8d4e44d2138c9e114f61a9c57a4267926a1e944948ab5005e00ec00180f903ca017c05c9205027a062c5ad843f045a0e4c00e919114ee2a0c50389ab03420b0c1e842438e3e27445238a430d4e44d419742378e5a24cc5f48b6f126a1e9446a893115ee24ac5fa90cf236e46e411586270d4e1aa498e85d725de1e6c46585890b721bd4037420ba1862a0a0f2c05f005e000c4f3803b017203e40f28c071742123c06c80ef04661cb4867892912662ad45f4820a83cb04f402f802f0006279c34d803b017203e420781e5085608b4119872d126a1e941154233a426270c3348f6b114108b6077900e845708a45b08395237108a65b08a4283cb04f402f8729000600bc8c8840f126224a455a8c770ed600ec05c801d01f2443c824905f087e157400b801915aa1d1c1088f6d0e4a362413f82ff03ca0b741698e130cda29da0f2c339046d04f6017803b0006017c05c919101f22c1c2f48fe7072648140c58b5b15aa1d2c3a3840f0866484c396892b126224d45fa883118ee1e9409e81e5045208cc51a42298e5a24d43d2892b17ea24c463b8831046610220f2c233145d04f611a8a4680bf000c017803b01f2017c043c18b030e409c5ad405f8076000c4f3802f00ca1b9c34d805f01f2021c76b809716b6049c09e84330c4a45a42d6872d125620c40f2927f023107965208a45148e243451d40878076000c4f3802f00ca1b9c34d805f01f2059c21c85eb17420364077872d15aa24c4494893304d21c946f18ab517d20b844628b6f148226745228a4713fa0684983808681f3003c07c40b995aa1a4c12c83891b9e2b0c05c8ad91141017e001803b005e240402f80b9876e474400988a080bf00bc01d800313ce0194373805f027e1dac2b3874b06d609042418ba101de036423b8bbd0d361cb4495893311ea2fa496e93490cf6197a02fced5163e2d6a001c02f000607940fe800303ca00bc02f80b9007617a45838917240a0e4c36a8a4923222a3c9098a3705d617a4533850904520dcc5fa830b13e226f406d422985d6213c43787031d5607c4511862b227218ca06dcb7917ea036c28a42258d524c3a02fc02f0006079402f81fd8db64dfa02fc05f005e000c0f28a5f007624548c88a650e5224c44948ab5044a29842eb801d18ee24ac4188a3d05d6059c4ec896b072a1c0c78a8229088208ac526841d08d628ac6fd874703f908ae7098405082e44d45ca4229891e2b542b38693265e3db2112ca3d05d62c1c36a85e9240a1c0c0f886330c5610f431f9213058107f69258ad480bf000c017919104ce1b540f28225003a1a6c32987510e5224ac5bc8bbb045608b4175850912522f1c09689350f4a2ad45fa83950e063bf4121822903fa017a114ca830fd208a2116c5090e5224a45e3812d156a24c457b89331256274452180e50dfa41941168af505de3712133c1e5000600bc304920504ce11043a881e5000600bc8c8822b00760ee47ec90c90e5224ac5bc828d177624d43d28929178e2ad44988c77103e089400e856702ce48141c9865320263bf41388d95048609f2146d025210109f601d83b902ce2a0c5bc8bbb17ea017c0d681fd241e08a2115c72912522ad41158a7684e314245208a43148e03943d78daf1dfe28ec23582d51426010497d4267800600bc304803b03ca0ee40c090c9240a0e4c2f4872d12522ad4133862b03e23d546ca827c84cf1cb449a87a512522f1c55a89311bc617a4017919104e2099c1758703066207c40738633081e10f46de863f096e30140fb8ca307a228842db86fe84cf1cb44948ab50bd2059c13390a903e23d5413ed213144d099e284872d12562de46d78a47126a1e9477e8929178e016c8098bbb126231dc40f840f087a36f42958e130c7e15dc07080e714263bfc25b82671ea109c6396892b16f224a455a8a411f5633740f88a050c6610f422d845f2051096e1ca8efc84871ca44948bc701ca24ac5bc8bbb156a24cc1168d950b42080c30588751b7908b61ca839d15361f0441a88148457290444985a305d6080c197405f96f22eec4f28a43072a2de480988310a1236bc94e82eb0662039c3c9805f0fde04bc288420b918a4d4a0f2c003007600bc0f280a38412245c05183b7041640720f2c003007600bc10481e5122a0edc11542098db608243b3422b80561dbc48a80a3041704fc95c8abf00f619ac5c341e58006082c36d869b005e00ec0f28729125624c44948af7178e08ac1db8243214d08ae017803b03ca1dac116822b04871bf45bc8bbb0a121c2c007801300220394096887d0bae1c1c832422da14e08ae051813f257201ec56a874b1fa1082e017901d000600ec394892b16f224d43d28929044a1dbc3b3820b041200bc1c98bbb178e14248c8834900760a3438591d1001e004c2eb8daf01ca04b443e8cc320260b8c77f83cb10d209a456a420ba03a07948538209891a2b543a382590ce5079658386d50bd20edc3b3898d091a) (ReplayFast.packedGroup 6 0x2ad45e080d917e208ba0e0ca0f034203844fa89c1130e4d7454881c10156292c66e8af1131e213c42a8851017a15dc2bd8bed17d2200c46a8871020e14ac3d5913f079a1f0454d8a2506e2054c3d6833b07de0124193906b088e073c30141c181563ec20d4c1c514e9062e1028813102e2044039850f0aee106c2934143974a42b486f413d800628fa08cc003023104b60b68f1e82571794419405f80be15d4001812d130626f44f88a8b15262a3c8e98a850d3a19ec96581cb220a2dec1af8941128a080c16584c507be20c447a8de316361be424c847b113e20bc3cd80591f5204ac1bb898a825b017c2ba8003235618442ba812d0b164a342ba8003150e261c4fa8a690e522ddc5b18929101e0ea2096c575000604b428f928d0c2215d40018a87130e27d45468a7f239e1ca45bb918916c63c2c20383ff126224cc2768de311aa108c0ca8e9b22cd04b6394892916ca4b2c54389c1151a29fc0ff8a688233166c21981ec82270104229405f8aea000c08985690232000c2ba805f060204b433d813d130627c453e8a9323a62924941869f1ec22dec1af82cb127a251c20383ff097a2354673413d8aea4a3c33d85d9000615d44e089f514fe473c5258729080e0ffc826892b125224cc49a8ab511aa1e9474d907280bf017c096ca8d251e2a2a02fc67b025a2a4c51b8a491ec20dcc02f412d8cf61cac6dd892900be2d949419163147104660018785023238ca02fc12d136a27a45458a3317360b8c02f412d8bb204b45498a371a860b8c4a1894110662114289830a825b1764395831b125624a44998bf516ca23546a19271138228e433390448233000c2b08ad500ba0a141b6899306d63a941df8d01161d044e5488791151d02e642b8f5a816f1a3c4cb8710815b004c007801111ad028e414889b2611021e4198c61065d01e63708766800715a4001405f8cce2cd2029c5090e5a24ac4948bed16f22fd45e391331e4236bc072812d1599011e31e8d2c8077487c94d402f87da10f2015c00f012e431c00781430925000e0018075005e1dc4559876b0daa011c043802f00061dc43b58047030e00ac03a8ab30daa1a6c6068dff038a00ec03c8db9012e159c56a856d17aa005c23b84a7071a4a6c3a782e10cf2014c596911a80a7014c05185570e7618f402f83630bb2449c32c40a3867a0c9c05e805f0a2e22ac45888f31bc63ebc970405f8e3614248da90351499014e52f8a79154214242ec9218808f00ac0018075005e2acc36a869b0ee230346ff81c50076003c0088df9008e18ec16a90c68057000c03a802f15661b543b8876b205e2c7a00ec8030a55000e02f802f00a607f4029805f005629f4001803b005e245c524801d16b6301c077818b091e28344f38233188228da00eca49072a103c17580a3150a245c8c88a8f0bae007434d860d11de2d1c7098a59045a10ac506823323790076524919105d6028c20781c114462a142eb8395003a245c0b38a8f13e2260c4f387670316481429c8ad50e8e1d2c21f85491d3e1174506890704220b6c0d0896d068a0b0c14382f907a20c9443880bd1122214465085171b2a09f430640a3922e46445478a49160e1b542f48393031648145ad856d081e10cc88c921314b2090451b8e1306e649ea029c05f000600bc029802b005e000c01d8917010e279c03286e7151e1a6c545805f14fa059c4de8983121a29641168433141a2d6c60381a101b211dc7f18ad511ee23ec47e82690fc223543d281030b861eac8ac405f805629f4001803b005e017c3b980ac80bf028c54585d9151e19ec02f8b5b016e02e454291891f32296205cc91701b23e2c05c8393141a3e24886856708fe2b547638a3705c6076473787dc816f03641db8aed027e1bac077869b0ace2ef450684770e9628dc1b581d904821f7c47a865e80bf2a3c0518a8b0bb2017c54280b7231210bc52c405f887610e458c891680a7444c7af402b80be000c017803b00a62ed401582091fb1043617283730699014e02f8003005e020c01d805322264152029c13d00be020c001802f021a46142ae8052821b017c001810d0a9248ca086c02f00be000c581813d0e5224ac4988929126a2fb45bc8c7715ee2ad43d28113072606a45ad853501b204540868cc102320e1c17a832083530e4c0178b03157a184420784df09ae10d4149820b0ece159c77e861325de2bcc56a856d0e9605041b0820103f625fc52b8a2120ba09a403f840519f6078c8cb930b06b1044e02f8003005e2c0c09e872912622bdc32486110076279c34d84df0be6183c5ad85351a1207c456a8113022a04346be82db1c82188c50f413d800600bc02f843b16b603646ba8f8b07262c0c041803b1ce602e47c48507221a1cb42b3892b125224cc56a856b0e9611dc47a8ab517d23b1c1b68f9125ba090466083590cc102e621d853516b6020c07685490351017e0178003007603e402f80b903ca481409e818b16b610fc116840f0e5a24d43d282290d3608cc1154229800600bc01d80f903ca062c02f80b9240a04f45ad843f045a1cb44988af723222b543498269081e0e4c0b3851f0ea23a7c10882372426175412182290c1a099a121c02f0076000c07c81e5027a017c56a86931d3e084405c920503162d6c21f822d030e1d4428f816723220e4c2078269046e484c84080bd10b2))) (q (q (ReplayFast.packedGroup 6 0x47043b484e10ed500ee2998449019e18142aa803b0ee21dfc19582f5070e019c6ea80af13361c9429483bf010633248bd85390a8e4122205c40513fd033e17a803b0e4a155400a84490efe0cac1c380671baa033c2b9840b0bd229b22b9c06b0ae5019e2aa803b002a11243bf82f5070e307c03580670ae515562248771015514ce01d801505ea0e1c5de80b11afa307a294ca5d14d629d422e8a028a03281c5438a6108ba29da069c75d0d4a29c201dc4490ee20cac17a83870156353c01d81bf0502134c0698c1e889314040e284488a030e1c3a784b905ea00542698cc700da32a40588e6489a7019c5c94449870e1d3c25c82f51a9e0a14036803b02c606fc60f432b85ea0e1c19e831f0642071406880cd024a0a04036832b09721d3a195c2f5070e0cf419080cd063e07140688125037e134c140806d0efe1dc419584491b3a14040408265154e12142f7866f0d36365c4a1889105ea0e1c19e832101a207140668125063e06fc14087710efe112405e81fe8a030bd40a2899b077e2f32269c07f00fa01ec007444985ea0cf419080cd01a207142a5844900fe01ec2d7919c88930bd43928d8b0bde03bc0a2840a824b0bd41c3812486571dc40d441ff9a3e2972092cf9f13ed03e62698124815b28ec526898f13fd00fe0018a6c807b0e343a740398e3e1c6c6848753157100ae3ba81fe802300442c8401b86560b12008c0111fe61c2a009c691268d004600789170e5224a45b28c530aea15e407c8914801f213400785690e15003e2c5803f1f76004400780130056006c8b0803d214e1a940078011002600ac01f8fbb007a00e4853403d8c7600f201cc039122a45842bc87551286112465080ac889300e42848914815b00e448a86fd0af20044007801310fa21ac3aa8adb1286313429485d7089100fe01c89150022003c009802b003600fc853858b26be458201fc011001e004c015803f113218f42c5803c807f004400780130056006c01c8915110a000c8b08579187a394c3aa40398022003c009802b003600fc74a80390a8e152c2a18fbb138e1c2c27a859d0a66155431e85011d7610141e787b11d2602b417a888b215203e44438b651d1a45822cec0390e7214ce2aa80390a86151c0078011002600ac30c40398026003c0088d568057168448a80110026003c01f803900563eec299870b0b46154c2ce89c68b470044009800f007e00e40158fbb0c8242c22d0c02b1f7619040088013001e00fc01c85331daa2ccc2a380750a6e2b4c2d7459d88ba16462c59160805700ac31a855480571df42c8884d0022004c007803f1d2a000c03a80ab22c218c47448887120a1bb434d82eb139e1cf40158373067e15d44e38bb10ebd16460098011001e00fc75d8885000601d4055841d1a2a221c4e790cf0baa385a299c54d0a65162e001884c8aab01d442645338c823eda290c3731875143e0338259223104ae287812a88e7049426a84728a0f12cc25a44df872644fa26bc533031a32ba25bc2cd03ba0e8462982e31af6250c8a181f310ae21143fc837d06fe2a8c18685db158d12d652d85b50a6202ac52744b38006293a253c3bd04cd0f3e20284f517de3d6a1aec4f520e23a4c44a8dab0f4a244489f87531cf50c4e1cd831306ba3d7477f80f719760dd43438b85079d1296883862e89333b0c77180ef22b9124e5348483941e263c525447f8ba611f60af809488f7277400189f488f3392c4a3446f8006280a235c85108c507561bb81d488c7281466e8a4088c317b47978f7300fe44ba22fc33b19e911762bc8c5712862144626845c87cf17ac1f3445d97c2413a1f3c3e71a29107620e817f0a8e10a49ae863521363fd422dca6b14060d8c53a89a912de277451f8a19149e0bac3df8405112221446d585151b2a408c7eb8e931da607dc77a444589ca363221fc0a51bd1107620e842985ea1df41c3874f17d6487c0ad8d1c883b3fd431a8429083a22fc9ae843594060d8c51f8d9d131e29a41758e1d18a63acc4a189410d8621440434429a6ba090a210c50914bd107620e833d19e910767fa855702fd106e2bc8c13167a36f2209ca4d1d664712204cecd07ef000c12143ed9962280a1e3c20d0c610d8e1d08fb086c3365490e833486bf267c52e4355966e36521a6c7571286224428e434798a60e848ec43459c7e3c621a1c68520c50cae3498970862f01d453a42d587ae108a163c77f058b1d3c1c489708583179c419429ba0ea33c48f442938c7a1cf2146cd4d050f367c552427f9872124a0cec3cb079a0b140ce427d8e460fca138c5ab000616c2133c4b90ae5090e2848a5c846f2a4405e8a8d0bb219ec11b8ecd034e32b211bc8bf234108ce26a84e10ba508be16c82ad05620d9a115c1fb161908a61048a7f0e9e1df45488a5b09ea069c3428687045228941058a0f03423a4c5ec85c28453084c19d801f0a3a02f41938d8f14e9007e4588b7918ee233c229801f0b85082e53a8a9100a228940d38a5b09ea0cf42da80090416084646988b10a3a14542e180bd1d9a064c84c420b99de17a46f18c771cf6384c34d840f0ce219bc319922f091e484c74a42098efe07fe3a781fd8ade3b820f2c1dd062e0f1c06180c91fd9078e0e58d3900e9072e53a80ab1f620cec51c833f141e292c1b98adf14d228e41718a0f0156292c1b98c9f1082) (ReplayFast.packedGroup 6 0x135a092c2f5070e34441b680b102ae0492383c15f05bd1c0e0018a188dd729041cd8dec8d9b0e5c1cc837522a51296252862884cf099c3a74669871e19a2364c3f10d8f0174104447988f232fa35fca2b145a15e40018a38825304a4689468f800628b207cc0f90a6919fe1ca8a3e8cfb4a5c53646759c861d3a335c2f705f201ea2f9c2cd045516ee2cb85ba850f0a1c73d40df8c7a037a2ddc5990021134617e807a887b10f42688c10803b007440045ab803217b471845a78d8e1b2400845078f6a36c47ef44ad8d4e31a437c44918bae177410243fd90220ff456544738c8a16aa222c2e3177e1e7c57242a585ea0db214dcae5143108fe1758d30845319c433b84ad092108460e58556838328e4105840914d200ec2da81c0841728e437785b50416296c0e5863b117e151c219804d07ba11cc314420b94721bbc22184f504520cf484d863d144a01440d3821115d6378c7ad8a95151a19e4105422989ea110c51c86ef009e283c70188d1119e215c4488dab034e3d6c67b8e93191614545468e79144a19e41278229039e18f419d823e8383124c0e08d9c8397191c2228a391b6a29fc152833f0396283c2a380c714d20a6c0708363122607146ce42a58c8e11146da8a7f14ea01d4055894b05491116323833b0e7a1dfc53f833b13ae29a428484451b3a00244a581c0888b0cec4eb8a690a120c5c4a589d70076124a200c33b080110960fe83f08803154439989710ae20e340dbd11d0079007e0e2803b145a07145358425038a10043b8877d0076007c53a81b70b92280a0dbc57514e2280c06381b714da11147928cf70a0d11160d088b516f21f9c46781091c06170c0208445149d06de06381a1135227744b7857f0afa1a941d082e31d460dfc1be81b70a2e22d45bc87a5119e1eac9c041b7a26a336a00fc425038a10043b8877d04260cfc0db854b1a7229d44b789dd135229c45278a6d0d4a13d420285d7206a1a1c34283c5003e215c650930b164e06bc60a4425838a10043b8803b048610946ce85a6884b071401d84251459061e1b68367030e0efa2c3c4ab0f7510960e284010efa1dc41218a6b067e3674171896f13ba29c452e8a7518660e842dd8b7917ea351c62b8943128e25244288c4d11aa1e942938b291afe3d2c2dc861d097e161c8b384248b7729c446789411afe034c527894b14d910060e2803b080215cc25a85bb22ea15ca25ac3151ffa2b3c28f8a6b096a29d41d08c531286251c4a488910fc2211442888d50f4a2dbc74d8e5b24e216f40d0819b13f60b8c6608d450c3a40ac0754573880207142b9866b1ffa090c3a18ffd14d619d452740db96f217cc06d8d1e8ceb10148bf88ab16f22f1c467866d194e29b2336cd7f14c919ae0e2803b0cd62b3c5358a03145a031c5278a7103423fda335c4010b77071401d85ba81b719e46e480da8be72fb45bc916a8ae7100401d8293067e15cc2f94669877a1d3a2f9c1c50b77090c2d34573838a100456784bb14ea0e842b945a7945a29ac5898a028ae71d645358a4f1c9a29c225dcc0f09760edc1da80108977303c3b591370b4e0042200c575038a00ec20087670ed61a6c15f8393076e004425484bb0dbe2c0c36d85bb14d6090c51685730be6280c121874311bd17ce45588b1116a2cac55a8bc715d6378c63b884b14e2280c3a1805b254e3a442f982e3198243bc60e82251d2e25f22b9c0fb018e32d445588b516f2068455a87e70f4a233c53881030ae62dbc33545bb8aea2b3c7fe85bb0e3e14fc5358a4f14e2280c06c8e0320360cc22ddc5bb116a2de43f387a5119e19a45388a0314d607640d08b6f006619ae0bb83d1115e170c3d582730f8d19a651a89fb145e380c51445bb945a32d45014401838a29d40e2803b069b36745168a6b159e293c2bf857d135227744b783a105c6100453891751406031c0d08ea306e20dfc1be874f0d1629bc2028c03069a13bc8fb440187422b3c52789a913ba25bc27a8669067e280c06381a11d463804601837f11b210042dd4669949e1cfc2a589df1405199e51492d51455197e03a8a6c8c970b8c6c2464998a62a1c5129297149518961308f08875b1aec1d6875689af14ec26b85348b8f2c5c2e3846c8c47312c008461996e632ba2aec53f0a7210cc2ae460f8bd200440908fda8bef1c8c17b82f9257901fe34f8a8e80fb29bc8268a7080f701ec03f807d002101a631c86c30bd21a2c337862900d217dc035860e8bef18e434585e90d8619bc2fb862900d207c4549806d0a1e3c44525406980d215b43dd460f9ac629d22c6c6cf0d9a004223ac64b0b1a11d2304cbb502b62a9c67745f78bd23dea2f3ca690a03000c52e443584861d446ce82e318a6250c62687f923e6175c2808555086917965218cdd140d172e5008a1712b229322d8c00314e116be0018a728b5740347e145a385d628f22d0c69b19f916764088ed307ae14622c8c0dd073e0cc22c5c5a70b4a00422b9c033006a41f22aac6350c7a34fa294c0110b2e42e227ec4fd0efe0fc41b8801b02f621245c58841156a031c18085b519ee28ec2948cdd190e36a2299c5431b5114a655a80fb19ee3374643873f068218f403a8a4e89fb1dfc2a6867501f60c04224c3410e7d0fc62b88cc6865724fc50c40cf8ce62b4438a83f109fa1242057c6710ce615bc2f7849080cf)) (q (ReplayFast.packedGroup 6 0x25604a82d383020b7a04ac2df0e0e0252159c5a521d50abe36d86dd00210a6e53c867b14f509962538264843f3d6c52741d18032005c2a3842b0a6a14ec0c684ae83672b3c3b881ca82ff081c59c41158ee212ea04cc2f922d21292013c9550f1a063c03382708013087c00486350efa05fc18a829b004e026403381b31fea074408a81c9080a1a6c28a88ab24322cac55a85a31bb6179204cc02702fe0c5400486410c861df447684290aae1122013c17f062a002432182af11da10a404c8575004e2c0c1db8114855f0a6c0bf82af036509963a787bd0ce907460e880090c6a1df42ea86110d161b1472441b3862a087c00486350c8602648678575162a30b434d86111986099442081b31b6d0abe14d817f062a087c0e880090c6a1df45918067022a072434d86c50c22101428a92190b4622ac5958ddb14d90a6e0e880090c82293a144c395047d05fe0e880090c82293c10f81d1001218d43be8289007629b453a801f02fe366c7fa8a5d18a229aa0bfc1d10076002431a86430c821df40bf428983a2002431a8643143229b453a8a2d05c607ec144421f83a2002432086350c861df438f8243062a29d450c8a4f14da07ec10f8d9b145a0a260f29002843f002432081d104860c5431a86430efa071c01d817e81b71c7c38d8a4f1432280c67c8a6c819f0a0c14480ce8133002431a81d114da036c10f80090c86026418a86410536069c960429b85c60744004864307420a6a10fc1d11459036e0e88a2d0efa002432186350c82026418a80db03a200243218a1903cb214c57b881f109e2fb42eb81fb19fe077410f844716ad036e5148a1514a6296c17181dd03f60e848018445109e19e45fa8d4b0e9d02663be80090c820744121809901f618d432181e51342259c5148a4d142a275452982e30782175c5db840703ba13ac74b830d01b6030c40d850683cb0abc004864111da074412186350c8610148bf88ab116222d45e38aeb18ee212c02d92a703ca329c33383c1142d07960048c49080a074431a86430efa28c450e82e31d1e13ac33c81e5092e19d2157c1d10486002431a86410c86433c1578a3d14763d4c52142af949e090c8678a6d0bae3d4c4ab4265947a28ac50b90b314c10746004863500e90266004864306821df439f80090c8218d43218557048623b405690cf013207444fd89fd13f2148450341d1a19e34ec45c8bf51b6e175c67c81d1142508be1b18a3d14be2804515834518a505fe53a8a4f1432280c51f8dc114d905961b18a2d14d63b1451f40bb8bb229ba04cc5cb1455007e1cd8a3e803b02ec03d400980121a5c3be8c8d01321c1400e83150ed21d9c0e482b104e20b6400f8066803b002434b8ad5191a099400e801f02ca45d4169401d80121a2c34b8ad504ca026402e86790efa00740b2817f0e7608bc53a8611048620cc47491ed10022e2c3fa8aeb196e486420282af177e20ea157c9f90aa62852117ca691456285c5308c9914c505fe170822f219d0076004868b0d2e323456a82651b3a090c04c870517d6058c0ad877d1c3e05fc20e82d905620abc15682b30c6239542ea87230bd6118420780bb1a7a036400e931f0a4e23043f3807126a5007600e8a2b14023acc5fc42658efa0594004869715aa323453a826505fa12d2132c77d0e76152c0b2895a8133002434b8ad5191a1df40b2809922ea007c13282d3096a29d417ec77d06990b4e1218d9d145a10d4249426580121a2c34b8ad5191a026400f81650efa433c8ba8751062a0b4c204811503921b2c3088833109e22e413285750ed60e4c1af833084cb47cc1af904a83931da40c78766813305943be873d05fa02648b78340822b004413886d3162902663be82fd05a604540b280090d2e1a2c646805d17d619e404c86d300220c54906877d05c61d44204861103921dac1db88332432213c87341c98aea063c0e4826485a7343c58142658c2220cc39083e9109e22e4425841305a64b546db41c982b639541b481c904c90bf6004868b022a05943be873b0d2e2b54646867905fa256c2a582431b3a35cc90682e30742184486e9219080a300217ec77d0e761cf42a98340857b292c1728a38822b05943be873d00122fac0af815b0d2e2b543458c8d022a0d020e3ca2d1406293c3f28a18822b1cec39e854b1d4e045412182bd0e460b840e3909d05fa129403d840f086e026434d86cb0b1a36742d48191072635cc86e8b3f1d650af673387250bda34f403d41c78e46455c21e8e310c520af484841658efa1cec004869715aa1a2c646805d17d61a5401d86ed18b605943a8831500ce10242ab81c7092a1c8c17b82f900f60bfc1f38f9485ff18441708721100236b45c5880324ea45fc1f683f5081e09f20b2c41d0c2205942a3845a82cb367412181c705c205920e3d21f1956134a0b2c7f90e42250c6d6864881af3cec2ab4015a19e36dc57290388013035c3be874f02ca1cec258806d1dc20e2c14487190e22342c2e7869b1a82151c2a984570cea000c0048e890d9e18bc00a8725038e0bfa00ac1f100060054799820d06c615d40e5875f128621441b040d78efa1d3c0b2873b096201b4770838b05121c643888d0b0b9e350406b84570cea000c0048e890b1a1b3c7978f131e6512c63be816500d615bc258870f003e1bb41c841578a8e18ec2198f2509c2) (ReplayFast.packedGroup 6 0x1a1c1658c8b121e3412256c68703b63ada253c5e90e4a28fc335848f0872490413e44938a8e2f4c0268eb51b1a18ec21980f90b9a437a244c68706fa077c7cd447d8afe00a42de41998afe0662238c4051915117e0a9851c88b71c6c38f862c88af04f452544499db617f42fd81d707f9111e1668cd702a201bc07b8343152910f62f585ed24cd06360c6915e887700cc57c434d80060d32117c751045d10de2eb84ac8033006430744358bae239a214d3170c4d078e00181e2883b117c20e441b952e025a0a0c6d50b8904de0018df480f704dc03d413b827601ea066c0cd00f503560a0807a816702cc03d409b813601ea00bc01701a9051600b814481eb005c07a4413885e152429b440d945a34fc51f43f98156282a1f4ca1916ea29b21e3c3a114e9003e2c585e1001d0c6657780f485f71de417c83b7076a14a217cc7790ed61da436e85ba84ff35bc13f42f78a122f0a168c2fb09a109fe00886d718f5017e219854900be14d20e8c5b1234904662d88a90815702ac08c41b7867a3822055c1b70b6209fc8d280ab11562d945488cbf03a2291a13fc77f04fd02ae0db80ab146a22fc52b8a65080a351a055c2d1080a295c18085b1152222ec05542d1836e351c53240ab94e202ac945427f8b622a441498a71012e07146fd928a84770b8c0ee8d1a846f17a436a89550b1e1e3401381c9076a188c13884d9163906de2d881b683db18ec76180b901db03b48a541b78a9606dc84d81c114e216b43928097005a377c9119169127107460558a70836f06dc2a58a9101be1d04945909d03824b1c8b485350a7615d406c845a83830fa430d80ed0a7506de19f8a9125160714538417d8c7610cc2d08c0a82b3063c206415780ea035c04b8609049e004208cc07514e103ce53b8ed914fd03c61d08a3881af152c07788628173055c60540b19b662a94520409795aa02e4078838d012e07a419d91a9064e0be48a6409795aa03c405c85690ada002403a80030156025c31d80d703a202c429c85351f12409a058c38d0e721ccc0db40978ad6002403a80f1000602ac2b4809701621c9481b85d5160a02e418083630826035c07982d1081e446c28184d5010a0f1a079c1c114fd035e00183cf02b2035a058c0030e460b8417b85f7094a10b40be409781e201d404b872301330bdc04c409783a201d45828097010a10ec106847109b618c204bc00900ea1c941f485eb0baa074408c8ad501e215a400180b901563b5c04b823b0162399439b80f283a3046405c85690012000c0558575079e314c4a1894710ae235455e83f90b7a10a40d08a0a81e302e42b48003015607b40e890cf01e10746004800301564cdc53f8a0f0396296c51c81a721a503c60f682130ad202e4001800901564cdc2b580f1148a27f45208963133a289c34f827f121a100c0e889431a2628f2078c1ed0ad202e4001800901564cdc2b5836301e2074411b827f8d3e14c44868f5b16e2189a11bca7914123b1451940f181e214241f3894112922fd441987a50c4e176473a8f191411074603a863d03a23c942198547162e166c6df41ed8ad209fa05cc49315aa01d421e838d01721c8c9c283e881732b5421e838d001201d424989a70ad210d400187251bbe17dc92080b90a9645a429a855f04f902e6004872505c215a40018435015602e40bec43701af000c1b1844502421424224844681732b5421e838d000602ac2b6800900ea1c942fb8569086a124c06b83270172122417083630c7a07b421b840f0242142420d844708922902090ca4d14be115c53140b9817a00242ba8b0f25ce048431e8629086e103c6298c471286293453180b914c9048658792e70aea02f411b909118a618cc4a18947081e215c46a8c47157a19b452640d7887a2b546ef8725092615a421a856d17aa07a418c80510cca152c7e584930ad210d42b5800900ea000c05587330242431c05a856702fa035a22bd2df14c910f62b48435001201d400180ab08fa037c21b8003088e115c21e8a4688af433c1b18e6d1286215c30b83631cda250c42b84570891124e2b48435000602ac004833f067a11f61b1846180e211148f7445b95220d1c51a442988520d8c46d8bed16ca243c33d8e6d14fe38bc512442986c6308c7ad842888af142481f444986c610f42ec8de107cd111e53c8a451c9e298c2bc847882b305641758a41148e4b7c51d4437951a292c20482eb086e2a42222ca451482291c5098a3b0d3e394c736443d951246948da85d91c3910de0d3918a886b002403a8003015622fc45d89b28233002403a863b1e4a0f7408c43ed93fa290422e8a3c87cf39b492442d18dd60f9c20d8d25142d08ee1e783ed05a229ec50584130a7215d411d42d1879e0d8c21482d1086a287c96f8a1a886b1014692835d14f110a652a8d2514290f3e54683cf1521104e5488a4714ca282c8da91be879f29fc5078a5b079e28921f6ca4513fa29045238a13079e28ea1f4c5eb0bda01ea1f3ca6308ba282213fc009000602ac4d9412182423a0c230827e878310e44d7412189b61ba49a880811ee60482149c33f052501e63b58c0d00f20d861db8010869b286401d8a2d1bae23943d28771069a280c8b8869b09be1da21a6ca19007628b47538a4f068b0b3433d8fa31bad0c5645d8aae85ff1a9467042fd8b2a1d9a16fc47d0465))))) (q (q (q (ReplayFast.packedGroup 6 0x15c42348409023e02f400b908701661c942ea90cf1066330c42788410029046e087805d057e0d7c17c84610ef238444a6873f00f21d4417d83b7058e42dc3088341095219e420484fb0466046c2b7846d206e0fd439282e11f2d043e3bc876a81b701743bc80db0ed60afc91840db80ba0be43bc808309f608cc23f810f0e7d01e63bc8595028501763bc82fd0ef211bc17c805d16461cfc19d8079000602bc01f858f01ae0e541fb80db0966280206dc05d16460fdc3bc846f01ae0be403c80031fea07942ba84a6815f035c50c85d70c0a0a2406d8a5c80f32ac417c805d26b218ec0018a6d0ef225340018a710ef211bc17c93590e7e0cec31d8b2300f20e4c36480031432035c17580031e8e214c57b91db14dd01e63bc846f08b10176001807914da000c516805d0ef20be49ac807908de000c0578643062a07942ba85950486035c1b985d709a6114c50044d38006129e4c78a0283cb1db48e08094815f01743bc846f01ae000c5278a1903ca4a5a02ec779094e01e423780d700061d4423087670b2a01743088409198621041958a2c80bb1de41f8805d015d129e3bc90cf08df1da43b383b50b7501e603c80d708de0b94347446f88de0be49ac863d0e0511be23784d300f2035c2c782f900c2129c5318ee714c9134e51584a78b2a2aca237c003145a147c03c80d70b1e000c3a88009027a16c42048fa114aa101449f8b7f22fd0d7e01d877905f2019c1048009164616ec3b3809512e204f434986e685f3150c17c8393094e035c1af858f0ea210242a6846f0967000c52e82eb2062176452a84051ad111be2a8846e86bf150c0018a5d000629b42a68003149e10642a1875108121544001835f118236b425380d70aa2000c26a44a780f21d442a184090a9a154400184a711de200c52e8a6d149e10641afc35f0a55129e17c83b7076a00443bc85bb0ece1b4434d80790a9a150c2538a651506376c52b44a78a9a01e42a182f9076a1de42dd876705f61a6c00184b3094e2932259c54d00f2150c17c83b50ef216ec3b382fb000615443a8840907261a6c25984d3150213ac4608c431b5a1c7457444d3990a29b2253ca6d14ba311453742f98a8615342a8877905f2129c2698079095e1dac2ba8003007e29c41af8a6f0a5a293a269c4d309bd12ce2a684b289a7134c06b84a705f21d442a184090a9a154400184e109d637944748c85149d13ae52a8dc31411138645c8de514dd137e01f84bb8ef212ea269c00314e20be40018a6f09be000c2698a6c89bf1de45d944d3894e150c2a885df0ea2102400184d30e4236b406b84d599ba280a269c2eb01ad0a260fd8288895f1de496784ae897744dc257c5bb0ed5129e2a1850080f31de403c88c90b7511862a6864726b1003e3bb92cf0566003a22bc00314dd114e1718bb702f511163bd88dd0b761d9a212c58d078203542f68c751ad90fb63d986308583167c2cd8010847b35dc635423580e2035a077c2ed058103b629d853501de03b430c42278b06416a107cc250d7240b20b2c4050e362d7c65981dd03be075c73b87a91976128428e8453018e011209ec77f12c103e63bf842481af002452384bb0c0a258c4e8899d01ae18f431d8a131476101416680f9148212bc09e871b0e3a176428a88ab116222d45bc8891156a378c3d288cf1cf6335c6bf84cd19460594360413d88ae12ec06b863b1476002452380f9148212bc31e8a1312c627444ce84df027a05961d08871122239ec3568446827b0e8400484bb01ae18f407c863b088a28ec2028857112217fc6a391e7094e28f207cc009148e12ec06b863d14260b3431d8a3b080a04f452583631f4e29143bf83f106e20f2c438885701f217fc2fd91e70cf2082207cc13d14960d8c25d80d70c7a284c0048a47059a18ec51d84051f4e29143bf83f106e20f2c43888912145035e06b89fd01f228f42698a410efe13541f884fd0d8e289a07cc20f01ae27f400484bb0a6608d42a38eb508661dc407c8fbd009a089c59c85e9012e059211ac0d70a662904107813d0012291c4fe8a3b1c0623643d288d111220d8c89f8a1306763ac4513420f81ae27f40048a4709761d0439e877f0ee22904525836303420fb42a38a3b009e380c46888cd11b221445b287a51cda44fc1e88a4514260b0c2f48725200a08f206bc009148e12ec06b8a272136316c19e88bf147a1d0451d8551148213d43b88a4b165e2b0446640d7841e0b8c25d854b01be1cec3b88a4b06c6035c1ee817c81af12ec2a5873b0ee20d8c06f8503060200245238a3b08c217a42028a3f01ae182487f8caf0db22e442078671046a19e486c420f8a0629040048a47147a083c2a98a3b09ea101451f8d4700062de42708a4a841f13ac3a0833f0e760c04004820e8a0715446d444eba36628f40048a470976258c4e8899d0aa63a9c45d8da90ee2284c5208a4b0af212da270c8cf165d083e51d8a47147a284c25d82cd0efe1dc45208a4b09ea15e487485b90bd22344469881d1bc6083c2828d0503e21a6c33c8f670c65137e355857d08864b4c28244db8afe16fa05cc63b0171135e335872489ab025c51f44d388ba115a268c779155d12ee03a8a3e896b075c22d8f928507191445b40af87e2000c4b8828322da02ba067c0030d161b142b889710ade033c1f844b1899a0a7407b44af880a) (q (ReplayFast.packedGroup 6 0x1442da898713821dfc05783f10d92035c1b88a39059a077449f884710822fd4575881f156a2d3c437832d175608745078551007e0d8c5348bc103e607dc1e480d901ce064c08f8ac50f2e05843fd882d072205ac1348149049a0432055c13d062d019e0a28067002a043a033c0b3028a179c04b80b3028a102434d80ab01b602cc08a811915662ac43b8818f04e202145b991310bda08342b980668233045405980db023205145468d9d039628942ec867b047628e445f803b0905050e55981591561045634d80ab01b602cc0b78ab320ee2ac43b8818f04e2021426e8b730c6217b410682930aad03c626e8ab2816702ac059873d0ee205ba059c0b301b60514055869b0a6603c408a833b079e41dc3b88ab315620724607852f07d9045606d816f022a050a0b7c145021d03c60d983dd181502ce05980db015604640a281ed067e0cf42a5853320ee36cc51c8a5b068a2892059c1450165036e08c814501e2000c06d41198232051604b811b823629c2055c09714de02ac04b8e5882371a7c53740ab812e02ac06dca6d012e036c53840ab812e18ec527869b021e2acc08d87710c7a15d400a80970156366c5388a1914d641c450140ab8d36043c08d8771011218ec31e8097219e02ac51680d70d362ac41c98097028a3aac50c414581ae025c43888450655050e3b88015012e0992055c0ab2175046e04b8a71021e1a6c3b881c9156618f400a8271012e29ac537834d00cd045e5378a4f08ce2862087c09714e9042e5a788da81e32ddc54340db8d3a29ba059c457151902be3bf801a815b101469940998bd21c943358099091e10e4016827c807b000c01e80ad147100f600181a707ea1bbc393837114960bd42b48ad50ad61e1401e87291cca2f547e68285125602f41b68b791a3e15846ea8a69256e0ce408b810b1d86104c23a40ad800619ec2ec89f513820dfc18d83fb1575025634f8fe28087010c51640898ece1da41da858a8087010c5188095146e28440018a3901e207ec4fd872d157224c4494871d15ee2d9455a8c530c260cd42ba840f01b2038429f8a2a809b16ec2f080108087025451b8a11145a010c5cf89fb01c228dc0018a3900f21a6c07889cd12be26648279023066a1c7438f82ef03e20a9c396892b125224d45f68b65178e2f0c3d289510a562a6c07b840f102218c41eb8f7f14523fa451a82cd0bf605441a140439456025451b8a11145a000c51c80790d3603c44fd804d011217a4392804314523b8c2a08a35229e28ba021c2e10d3627344af899900861cc44988929126a207c63b8ab50f4a400c6518fd7059207c4319840f0872114422782d10986127c5138a9b03aa0672044ca2b0d3628dc51680031472181450889cd12be26645198ea10d6e1ad40448a2900861cc44988929126624d440f8c7716ca2fa43d28759059205bc7ea879b0f2a22240d08e1b02120f3427792628113000c77184331fd2150439185ed0c6201c41068a2701020ad415d842506dd01365168a2b012a28dc5088003147201e434d80f1009a27ec056808914523b8c2198fe907d502265168a2b015a1bbc0018a39139a26640218731125224cc5b28be9015e28cc35b86b50eb215d40b7853901121e52057cab516ca000c51c8605139a266432985e90e4a0b846518fd7121102b60018a351d42453c2f48a2f0e4a2fc41708f16812b0d045088095015a28ac3478a2d015e2e2403840af838a035a056c9fb015a28a407080430a121a3c51c80f1145a071406b904b237e214c42a88510baa207c40189430a561d5c207869b0c6618a40f886351ad628d2056c63b0e821cf42a3854d145628bc22e87711471025603a8a2c80f31d440788b6880bb186c21c84d6807f150c01f877f18b900fe05580fb0a86147c00a85330efe2abc7fe81c1007e017406b90cf06c601e45088999139a0b347648d2510624a241f8837112760d44438886d10a22d9429e83b3154a2f3c21f40798aaa035a02ec77f0a860b1420d889d003648d421c85351bb20fcc2c98494807f00542b48a74802f1aa43f9401585f21de402e8015002e2c8c01f8ff50dc21b7c2dd80950ed500fe00b877905f21cfc19d93591646005403c805d0006193436986d10e1216ec00885d3030212bc057803e802f005402e82f90ef2005c36586e10dbe12ec2dd801101060b4a00bc05d05f21de49ac80170ed60afc05686d10e122f9c00840ad8ef20be400a805d09a2025404182de802f005402e85bb0da613442cc87650aea017436e82b90da6005403c80030ae225c41fb801701ae0e245858367028a0b4200bc6110692433c53887f515d62bdc8e18373015a3d6c71040158006005c51680b301ae1de417c873f08c2017400a85bb0dba1b8430886d30b2e01e434d800316463ef41fb82090cd219e44b8856f092a036c7f08fc70e460b843fa88331f2e2bdc42783f525460b7478383f30bca103c76e40b38ef20be439f805d002a16ec15c86e10eca165c2cc8079000602cc7de82f506ce0dbc1c2814501b711042e340b380ba00542dd86e1002e118436e86d30d36000c508835914da10d45384017802e077402e80150b761b7437086110da61a6c0018a6d0be629c200bc4610e05005602e810f057e0e4c06d807905f21de43a893590e7e2534708846106be046c99383f107720d041b881810ba6) (ReplayFast.packedGroup 6 0x26c405c8035006200cc023899905c604120a1c00f136202e401a80310066152c6cd899905c605bc0a1899482df18f43a2414383ba2e8a05cc00f136200d40188033001226e44d480970bd21c9417080b901be26546b58819066502e600489b9001e26c44d480970bd202e43bf89ad006200cc4c881a115fe22543f38106801f175c97788ef168e050c4d2819d02de00c401b800f159e3b944d0400fa5de23c44ca8143134a06746d68823006a00c40198333066a0bac06b8d6b074226e400789c0833b26f40c68181806a00cc5cf8c2882df06044de803500661cac498892915ee05ba0c0c181023e270401a80371df6305a0c0c1811331063608f89c0830300d401b80090ee200ec4dc89c1133a1a946d38aa482df2ad489092ee828726a40a189bd006600dc3a641438c0a01d202dc51f00b504ee1768dd0826b18dc64182b1176504c61db836915b226dc09d41098d7e28ba078c26104b204ec09a848500d902de0408186812329c40048a72811f35fc527408d8c7a17a436a862901e2050a045c08b030204c44f8408b88f602dc4e4818113e218f4047808d033a05244f0808b139a00ec4e8839b012227644eb89d5080a3bcc7f283d081230234048818d19ca304a045c0b7139206044f8819d0c7a05244f0847b011a024404589d9031a170446c87a502dd022e05b89c9030227c4045808d13ae037c4ea89c5080a031c7798e7f0211067623d80b7139206044f8808f0116023419d833f139a27141d083d110e21f845d3404d8ef6111446e86d1009901ee03d806c831b15e423d40b7816e06044f840b7816e04c603a89dc816f06344e680b713e2077409840b7816e025c4ee418d830227c405b8009007627b44e8818d12321e9412d418d8dde019c79641818e5a24d43d28efd074211ea0b7c3a11df904c63958b551d7d02de0c089f1016e27b4047808d031a00ec4e8813107a20e6c23d4131826217a4047808b10e221cc40e8de302dd063609880b713da17a4109808f0122273430a881b103a2fd4488893f0e023cb44e886790d36143c314866f15aa161a0c0c0b713da04c42f4808f01161cac4988de3103e05be7968b9d044102de0988213001227c405b877313ea023c046872b126a1e941d083d0816f17a4361868b0ce21c4405b82ad05b104c60b789f10c762754109813103021852098c16f13e218ec4ea808f011604c40f88221030320845a3819c826305bc4f8863b13aa18d44f685e9011602440988821103a2d1c4888451081e18cc34d8f2c826305bc4f88ebf031a2b7431d89d50c6a27b433581a9111a31dc46981b913c207043b8873324e200fc0c0813083831d3c33c847083731dfc1f841a985ea27444ea85e90116024477984510bf2103c31990a9007e1a6c49e418d8c76275456e82f513a206340cec4051de506361b888950f4a3cc20b7c72b1262207c3938213011e022c30a82211d7e07c40e7816f0e5e24c44948c7716ca2ad40ce865103520c941b8818c835317a417a866b13a210b48548c7113e906762f4808b01221b0c31b8eb90c6506363958bdb07c906062f4818082df05bc75f4181887218cc29a818d0a7505be05e872f12562fb45bc816f0bf214720b7c08f012210444ea8637016a27b20b0cf4103ea305c265842282b317a4800415789d216f20a4c77f0e7900fe01f8a74828b26f44c18a9c826315e44ec411f800626a208cc72912562de46a28b9522123f7a01fc119000600fc03a81e3038a292c00483630ad2283c548803f14fe3b1410582108233000c01f80750c7a078c0e28a4b0012025c2f48a9102ae15442a98a6914fe069c52d8d47115622c455a8c771c26103c31781f106a904563588d08821f0b441b6410d9dc20c9405e8c2e816b1ca45ae8700807b1e14549810d007a1ca44958bed034e475c6fd8a74807b00f453a405f8bba0bc4661403d821a0c0401e8a4b0f0a2a4c5488a7f1bf62a3433d85d90e520c6c495893112522fb447a8af723ae045408c81310812051408781af0362074c5648b1b0cc22894543869b08ee10cc02f8545058202d42ae410f8a1a0ffc54689871382043c73b8007100e227c08f414589da038a08fc3ff151a1764548867b152627d44e082910372354c33086a300be091454d8a0f03c20e648a741198e5224ac5bc829e822b144c731410d807a28e415e8a4b06e62a4c396892b17ea0c2c061810c821f20447698f0e821b292c549872d12562fd474c8cc517da2a444fa8987138212240eb8abb16f2153c645403d8f0a00f454683e114e900f653f87851526194c548810d14720bd41c386690e9e12e4036828f1f8e0a147ee812513ee0db41c9872b1b76375449a803d06721e9422a410d85c6043201ec3490079043639589290bb20d244fa89871382330c2868dbb0bb21cac4948cc307b624c46f1892b11ea2fd433d831b03ae077c3cb882d021a3a5c087410d9e6a126c086410f8bb21ee43da882d0f1e0f647f1810d8cc21a8c125406380c61ed206dc5e90f3902ce0fc86bb074624b2028c2d10e4900fe01f8051035247ba028c317021e014431d8add01570a2c335405180a200fc53f8a5b14d2002454881a714ea071406b8d47115622c45bc8ab518ee233c8258e130a4a35fa028c03f021e29d40e28075013247ba01fc03f00122a4201fc6ef021e194c0558a5b144a))) (q (q (ReplayFast.packedGroup 6 0x28b2057c05114d600fc3938091015e048a09dc6ab0339048e0478a191a0629ba02ecc9d1c7e335a028c03f0e4e0244004808f00a200ec06b812304860524211854b117e426c527805d09ea14d42ba8478824700fc028803b01ae0eac17587270122048c53785d91bc239b2091c03f00a200ec06b83ab05d61c9c04885b5011e108c2f48123149e22fc0be8a0314ba36744c74123880a145445588b116ca2ad463b812318e1014601f87270122023c50c83a10276349453785e900a2023c50c8a2d03ba0b8c121845b02fa3b242a581c680a3023c50c8a2d007e1c9c04885b50012103409d83a11a4a29bc2f481dd05c625bc1958b810aea3674501854b1bce01420a4ca03011e28641cd913f10da2d940a48a4f09263a045364149880a0d72047c14914d6023c5018727012222ec527840502f61dc401f818914da037c8bf8d9d15ad062627a896f0bae4cac3528a5d206a152c34282f11b56384c723840f13dd05ee0478a031176293c3938091029229ac1498ffd14da4cac52e4149811e280c2a8877f1ff5023e0bd8a2d0676023c535877f0292100439f408f82f628b401d80d70e4e024419d896f011e011c69c8771007e060c527854708ba29720c1c1a1080a13d47018c03119e23340628c8b16ca1a14189408f82f628b401d80d70e4e024419d8a6d030629744eb8a4f011e00fc3528b091c05023e0bd8a2d0676060c52e89d7149e023c2ba87270122084c559869b09ea101453685d712de06847018c03206a2344062868510ae32846bc82788307023c53685b50e4e02440bd8a2d0a3e4cac6ce8183149d023e536817b145a00ec06b8727012206244a1808f14ba4cac5278b2d0ee232fc01f408f94da06244688727012205ec516833b13ae023a0c4c7270122175c0bd8a2d0076035c19d896f10ae22446d581b314ba275c5278405164e33dc70990c1039e02f406284170d0a1a1c193811f06e20ad40c441b3989a3d920ccd1030ead05ee063872702f6293c67b88b1116a2de4575884b119e02447ad8e0314de29ac05781b901ae0dc46e5417b818e0b7445588b516f22ad43f3884b0f4a233c493819914ba031c4b29075078605ea0ccc7270122191c4b78533036629ac0cc81a107421eac2e183b903d90b7639380910c8e110c109896f196e297429981b314d60b740d083a110e223444a185c31c321d5a09dca6d0d4a28641d081fb07d204ec3ab442584860f22211c2eb07560fa2138c085010209c21c7c163071e0c820fec1fd198d0f3e38f8b2b178e0f3a20dc8970209104e34d86a5156200fa037c39300dd100e19c917687fb285c6928a6281db03b451543fb83aa06721fbc073107e0b3a1f7c2070b550fb651689f7147d0fae2ef86a524361d544a18941194223d430684c51aa101fe033807e87cb261c4bb86af12f501fe03f8a8a87c31aa4693436195ce2f8c36e86db06c10f762d7928487b7067c0cd8b4502090f666bc822118310f3e42d852a879329b46538a4e878b066c07543b986fe3b421d3c1a9020909e62028b270bf609e418b439181ee04120a2c347145904ee4a1871d11d5003e007813a8117022c0a24119801e022c08c40638116018a0b2c00f011605921c4c00f0116401a00bc00f0116005a1c2c08b001e11221b7c08b001e12c21b4c08b001e111a1b3c00f0b39075604581d486bf003c366434381160d0a1a6c08b001e0ff21a2c08b001e1b02189c08b001e0c4a196c00f01163f7a0c5c00f0116062a195c08b001e12da18bc08b22b5073604581cc862b003c1f7406f801e01ba029c00f0116014a17ec00f19d10bee045875a85f3022c21d42f18116003c1e242df811639c216ec00f08050b66007808b1dfd0b4e045800f20310b46045800f21f90b260078e7c858f003c0458dc4858b003c76542bf8116003c3ca42bd8116003c98542b98116003c48442b58116003c1d342ad801e022c7ea428b8116003c89540c1801e022c06042898116003c7d9427f811644d213ec08b10d109be0078f6884cb003c045897884c3022c007898484b7003c647423b8116003c4ba423381163e12110c08b1f7d08760078ed28423003c73b420b8116003c7134209801e3b6a0fcc00f011633aa0fac08b001e3ab20f6c00f1b410796007808b1bd1001e007800683c7003c3c941cb801e20420e0c00f0f1d06a60078ac4833b003c0458a9a831b003c04587c081ef022c00780f68303003c045879a82df003c04587b680e7003c0458072829b022c3cc414381161ee202cc08b00b104f604587b4823f022c5654105811632ea076c45d13f502e61c38fb504cd01861758a4880b718fc2f4827e806f152424c8433123e14ec2f691ac806b022c007883105d62a9465f83ab1c6e34641d984cd1bd201cc05480a5105a20cc4c5835704de195a019c34f06ae0534782400f831a003c0c089bc806318fc219854901d9003e02d89ad001e2f1c03080b91349003e3ee8037134201844d2800f136200d4019805b135a00c44c888bf13320b8c19988511286047c62b89c0817300cc05c4031806200cc666405b801e26c401b813d134100de03089a5006200dc02d40b98b0a063202dc405089e222c5e3805a80c3003c4d88035006200cc01b80b91d6a26840a18991020a2654202844f112a1f9c4118ccd1ad626b44dc854300c104160a18991001e) (ReplayFast.packedGroup 6 0x29d42d98b531b2e034c08d8a6d0bd245941144017807629cc0f18a7102d215d44b785950ec60ed452e8a3f05d6005c50c872b034a24ac4948a4f178e20ac0fb8a6d0486149c207876124a907de3958929156a24c457b8ddb0d4e0b420d2c03b14e628fc04f8a2d05d62974395892b12522ad466e8a03034a07f453782431c45005e04f8a2d0426005a0f1c169072600ec53981e30ec60ed451f82eb03ee293c27f8283026a286455c8a6c83ef00ec53980f102d2078c3b1859514ba0ed451f82eb05620a541c9857512de110c397892b126224a45f68c7715ee2ad45e3878919ba412c41580e901ce07dc10b8a190c7229b41e48ddb08320b1c10082fd09863c3210bca3f12562fd449f82159fea28b20fbc82b0e221c5c33c84e501c606a40e087a9031a105429384510e36011410b85fc83c715d453a839302e700ec0fb4169831e16ec1df40f18d3615d40788a750b2a16ec37086dd14da29bc01d8a730bbe29744b7806312520ea45b18ab5178e0732078c69b0aea2d9c031407b84be096407880110902122c03d4163885e138a0a7c5150a3a02f49c38e7882570e7c0ce40e3a0f60bb419740cf9fd616441a2409f872a027a04ec09d2095027e1b9803b14e6018c49a87a5079a0b944958bf50616053c06783cb0c3a3314418896f069e35c40d88169013e0a5c598812f0fde05340b784e701c503f61b982e510e221bc422883106160d3c6b882a302e6027c0a58162819f29c41b982e5069204ac1ca8063125624a449a80cf025a2fd455a87a5198a0c2c3c4904b0c3a0f2c0058215013a03f411d412b807629cc3958d5b1269033e51f892b126a1e944948ab517ea0dcc01d8a7305ca1bbc095857503c637fc0678a6d14d60e5409681b9157215dc30e83f7079508de41b82ce83c728fc172837312562fd418589350f4a24a45b2883114ea007c2c183cb079a35c40a7826f013e2d02067ca3f0f0215d44948ab51bfe033c5368a6f2096177c2918e60825728fc49582e506e62fd41858cc5126a1e944948ab516ca25bc11b8cbf14d629d43c080cf14de04ac3c4904b199e33740d780e7029e05ac0f187fe846f28fc11b803b14e6147c3958a3f06e60b94377892b125224d45fa8ab50f4a331418583af072a1e24825861d07963c6410a800b013a08ee07582cf107a1f6a11bc03b14e60dcc180839505d61bbc4b78a5d0e5a1acc4958929126a2fd455a8bc70f4a331418587890c3a0f2c0e78ef903e206bc10a800b05862864167818b08e620dc30282fd079108ae4948bc71262378c5fb905110863eb2110c4330a7d07de72f875883932eb491041c7876e0ed400886d10d162c0c26c867306b61d3a0e2c2b311ba00442c585e08173000c1c382f51a42099c38680b9243e0ce484641b984060e74197412d926a1e944948ab5073e04b41e6416d879605b41e941b789de16dc0ea83cc83670b8c7c04189926623544948b6508f905ee823862117f500be61c802e81eb01446ea819101ea499a0b1c12f0fd606720aed29507563f5c0a4cf5d071101460ae81aa802b00542b48050828f071401d41418d36316403341238d5a07dc66d4117855a0412048c23d1c6d01d6048807500a103e6413819c815f030c06483a6812715e401f8091800600ea047c465044102265288f5914ed01be3528dc680c700ec72e401794e2286401d8a730e5624ac498893517da378c3d28017004e0dc41c3867f1c71009e535896f0e9e0fc44b8867914de0a3c1428d4d152a3d6c67d86a1024a13dc51f88a503aa3cf200bca1900c629bc01d8a730b6a29c439589350f4a24a45b282cd12de005c01e8ce3193a268c07b83a107a205443ac85b7068602d200bca19007629cc39589350f4a24c46f182cd12de009c33c86850d0e1d3c1b88ee1070e38e41e984ab147e0e5c1cc819f028207b408f8a6d002e274a013ca19007629cc395892b19160ffc4988de31a9a1a6c16680b509e616d449a87a5126623545f68c550ece07243b483710aea0e4c1338e9b02b6009c5368ab905de08ea013c5e91fce009c13886250c45018e01d8a730b6a29c439589350f4a24c46f182cd12de194c33d904d016a35340ed869b02361a8c01e806f0ed100ee0478a1900a20054535800914e21dc4166803b14de019c33d91710df628b448c86690f4a045c13383710ab606dc501403b801229c40478a19059a014400a8a6b0ee202443a782670d26058c0318a2d0076024c06b833d072a280c7a28bdf10e229744288fe70cf9018e02887710122005413381470e9e19e40048a71011e2864166896f03ba02bc1be808910ae20744228aa31d6e192c031408980a21dc4048801504ce00245388a6b011e2864166874f0cf20774057837301ae0df40a3896f10e2244466b8d4d152a07b434d86a9011208dc5364091801229c40478a19059a01443b88371012219e43488ee1145a0774057cf9d10e2244462a409186e20024538808f14320b3402880150ee219d4255814114da0244516803b125e035a048c0510ee2005433a84ab028229b42eb8371001229c40478a1903ba0b34171822b22860e4c20940518e4e0244057812300a229ac33d81b914dd02be057808f007e1bbc20680d700a229ac50c828d01f2019a091c371015e035c0288a6b007e023c50c8727003e024479e8d2510e229bc42280f9127e)) (q (ReplayFast.packedGroup 6 0x9040ed87f080df00ec539872912562de4190831f017a073c037409d805600ec539801f002e29ac39489350f4a24a455a892b10622fb44b782eb072a412c1e683cb06a20d3c071819f014a09ac5988cfb07b5007e53a8029145a019401d8a730e5224ac00f871b0e3a17d2032c679092e1a145388ee11a41007e53a802b007629cc00b8a6b0e5224cc46a89350f4a027412180650a161424286871f12522ad407d8029145a25bc00f83cd208e066c754813c803f24a455a80fb007629cc4b7812d072a28fc04f813d0fb207040758333040207cc0d78a6d143234d400f4065802e29ac0cf8e9b079a0f4c2e1857507261bdc0328a70813b00ec539801714d61ca449a87a512662354495802b005228b453a896f10660bac07f82ed147e02741ce809f00ae067c74d8b950b860ffc0e5825a813f19e43438a71070e348204ec3cd208e067c02bc32d172901360cd8135079900ae01d8a730e5a24ac5bc8bed005228b41b880fb14ea25bc026802b00ae125c6d784070e36143428e80cb0f9a1f441088867035a0e0404e8a4f196619e43428d2114e1027601d8a730e5a24ac1218bed013e19ac8d6810d1d86073c5ab8a6c809b24cc46a892b16f20dc400b8a6b06ee054c74d8a3f0a3a07fc2ba82f5080a442c5278549045a14d42178010805700ec539872d12522ad44958029145a0dc407d896f005610141ff8a4f009a09f409e81050fa2220c05d809d019502ee527803b14e61cb44988af712562de44b785171a3e07fc10881ad013e19ac06691ad23c63b0c50c816114d9027e2a4803b14e61cb44948ab50856421429d404d807629cc396892b16f22fb4014837114ea0dd413b827b009a02f4037c5170e360c6a026ca2d147e0bd41348d1123c642340de8a1903d60fb449181c323a229b436f84310c6500ae5bc8bed0a2a147438d850d01961f4c0a6827704f61802014ca75007629cc4b7809f147e0b8c0148a710e5a24ac5f68bf51d2e122403784b5009a08441a14029805202ec015406f8e5a24ac5fa8e9717da122425a804d0e36143419685fa809b12d408c402b807629cc3b981c51a562972014c6c50ee6071c3b4402785d2070200fc031149d006e2c4816f118d005e00f8a2d007629cc026809f147e006c078872b12562fb400b83610eea29bc2138541043d006e53a803b14e6013400f8a2d0e5624ac5fa82e31d2e009c00d8a6c804f00ec539801f145a1cac4988c7712562de45f680f1002e25bc48e8a4f080a05945ca401f807629cc026802b14321cac498892915ee2ad400f802914da009c53a83a100dd009e080801f807629cc0158a19009a1cac49a87a51262378c4958bed0b6a28fc00f8f3d06e2009a014c0db005229d4080c03b14e600ac50c804d0e5624d43d289311bc624ac5f685b5070e009e3ba8026805300ec539804d0dde046c706401f947e00ec539804d0e5624d43d2892916ca0b34078851f0b6a29d400f814900520f42015c10114da00ec539804d024a28fc0b586790e5a24a45b28e81005629d20b5c125147e040453685d704260c0401d8a73072a1cb4175831b125624a449a8bed156a1e940718621058a20ca092c10114da084c180803b14e6013417a838700c624ac4988929126624d45f68de315ee2ad45f487a502d63444092831f017a0ce41128a031baa05a45de839302f605c4592843701c615940ce4171809a19ec537825912e105ae0f4897082d3065c06e81028203013401d8a7301e2005c48e8a4f0e5224ac5f684051eb629bc2b889710ade07f40f485d1021a45e429a40f181e200ec5398a5d080e407a078c03b14e629740268729126a1e944948bc71262207c4958b7902d203c42da896f202625c480f8d1f04d20ffc08f813d0ffa1f440b58a19059a0f4482c80bf02020994111416b92562de452e8d1f017a05a451689710ade24a455a816b03d247fc4cf904b147d05ae4b88d1f071a02f42014169807629cc078804d14ba1cb44958b79126a1e948098929156a2fd45f685b5198241d417180e70c3a05a40b8816b02e61ff20b8c03b14e601340b48a5d0e5a24ac5fa89350f4a03c4171861d12522ad466080e719aa2de48098b6517da1eac0b88a75046206740b9c96f0d0a0e120b8c03b14e6013452e872d12562de40b4901512522ad40788cc101ce335449a87a520262fb412187510d0a33ec169822b068a3eb20b4c03b14e6013452e872d12562fd449a87a501e20b8c30e8929156a3304073907519aa2de48098bc716ca24c457b82430dde005c2da896f023e1ff468f81a307a20f343d582d9060e08c45fb8a750eea01f41ec878d14d904d60ba8179192503c60788775078d03c61c980170ed60f1a069c3a5057d00361ca837305c624ac4948bf510622ad474b8bc10f120c2c0068351018605c409788330fda142c0e040858bb60be2026ca7111da28fc04f8214803700ec7078a72802f034c01d8a730e5a24a45e380f114ba013400d877b002e15d45d98424809b006c3bd85bb09fe0a0c09a8a1914da07ec0318929156a1e240268a3e803700ec539808514ea16ec53880f114ba005c2ba896f0eea44dc53685d70e5624c44948af7156a2f1c1218bcb1686107c0e682d1159228fc00d8a6e81e31654069ca75010b15d41d08172802f03c42ba803b14e60e4c0c78169010a0aec15b81e3002e) (ReplayFast.packedGroup 6 0xc20e803f002a0224049851f028e035c65f8085098e250a042c94711aa25044188943189a2244001803f0112024c0a380d7177614246498f4b1d36387407380848113027c05580d5002a002453d814701ae022407d80b314be118c428894310aa200c0708893007e32fc55283e7213e36746fd87350282108466f40d5802a03c40a380d7013e01c2059c0ab01e2022407d83410e4e02e40a380d705d60054078800914f6035453b911f05fd02ae00a8103002a027c01f80b314be051c06b839b01e2286c4b986ef059a349453c80f919c62f3c4a8909f033a03dc2f4810110e224447918151062a28bc1a18a9509e2294431d80ab0e4904060598015028e297c04480fb08d503e600a81470166297c04480fb01f102ce0a380d7002a027c01f839b011203c450d8973020229dc059800914f639141668aa5128625144a48ca11bc61e9460d8d4d0dfe0f440a88343097e065c07b4101802a051c06b809f007e0e6c0788a1b02024c5c517837303ba450c1668103801229ea080c015013e00fc0788cf514f6035650d814701ae0e6c06a40f1811203ec00a814701ae03c428f8101013e00fc1cd800913ae29ec02780750c7a0bac00b8097049e182416d801103e2059c8018d770291040604f808901f60cec0a380150852210455a8b65001229ec06b931702ba00fa078c00901e2005452f808901f6051c449846310a2250c04f909f007d03c604f80f081f311ac4a140f18152002400a8a5f007e051c06b863d011203ec2f480f100b60eec231831910a2250c5528cbf002e1a6c0a085750c5610b410392570322057c0d540f1849e17a400a8a5f007e18f404480fb028e035c1f7846310a2250c5528725018317a400481470d3605040178d58811300540a380d7140a00241fc80c1117603c4044863d05261dc401f839b01f2250c55283e70d3605042f4802f1e4d03e600a8a05018222ec55080f1089a297a044c01501e2281406088bb0012051c06b809f007e0e6c722909f1286328404440f18182005450280df00e9030604f8015018203760a382348183005400483f91436051c06b8075013e00fc1cd80c101ab349453c80998132005a060c14701ae005404f803f0012281403a88bf067a286c1fc8a5f084229446e9839b059a25cc5508d2514f217a400b8d47115622c445a8b65169e017c5758de312a22a9467184ad00e605bc34d819d105a1fbc009824d1dc2308438e85db006603042788f4c819f37ec00b404b837e012a05dc0f9049502e604f80548153025c00b40a18d32110204fc003002d027606a801680cb0084011831080c7035c5244055807e2a4a01dc6a31a4d00d608f903a803f17c48444017803e00d4516806312522ad484a801f00c624a45b28c53006a28b4031892b096a005c535801f0af200ec539805514da175c01a8a2d00c624a45b28c9d20a6425c0ce80f7126a1e9455a893115ee24ac5fa8bed12de019404e83b90eae0414305827505c6330442d80a903c902761d0801e80cb175c899817b03be0ba43a98b5f03960f5c60c4055803e0e8401d801f002e29ac01a8a2d00c624a45b287590aea304c52e8ab5198203642ae801f007629cc01a8a2d00c624a455a89350f4a24ac5fa801714d60b8c30e8b6515fa304c3ab8bcf077232744b780fb03ca00040fc4035807629cc555801f16ca0e8400b8a6b003e32740328a03006a1d643ab8bcf002e29ac0d0803b14e60c043968933126a2fa446a87a507a20f3414e836f04e620dc43288a3070201540a985c30dea31fc27c40658602007c07d83a1007629cc00f801714d61cb4494893516ca2ad43d28c9d18ae1d5c5e7806510b201ee03d87cd00fa032c0a98ed080fb028476f407b8faa03dc3d082a70669019638f806480df216414f80658a1a079201ac03b14e6007c00b8a6b0e5a24a45b28cbf154a24d43d2893311aa0624495839b12de00d40d08f3907a20dd41bb836f020a101c8358c8a806b007c00b803b14e629ac396892916ca0e6c6098aa5156a0624495802b979e0bac01a800103c900a61758395125624a449a8831156a1e94825834f06a20f341e5826b014a0f6a00fc03b14e6005c535801f14061cbc49a87a5126623544948ab5034200a4516802b05ea28fc1ca8789209633741e8829901ba35742e1801b8982006a015c03b14e6005c535801f14061cbc49a87a5034200a4516802b06e20e1c33f83cc805700ec539801714d6007c501872f126a1e9449988d512562de40d08029145a29d44b7802b0cf201948368d2114e219ec7018bff0b8629bc527857509ca1bdc1e983d106be0e4c51f827d07da2f34098825f15b2054c157801100f6058c0ff402b807629cc00b8a6b003e280c397893317d224c46f181a1005228b453a802b14e201bc0e78325017a040c06c8859048614245ff857520a205dc2ae858914da232c1f0818080df29c401d8a73003e280c3978929156a24c46f1892b17da29d45fd8eb7063601f48268a6d149e1c6c38e813700de286431f805b010e04c433f406f9a9a2a5426180ce805700ec53980170ee63484133868b243e29bc0e78876803f00ec5398017005228b453a802b003e1ca44958931126a378c3d2809d147e0bd41c3806f0672286404f8a710ee602e204fc01714d625bc1668d4d152a38e41e9816d05520e4c0cf83ed03da)))) (q (q (q (ReplayFast.packedGroup 6 0x1adc3fc89cb0a1a0522093c03f00ba01d442e88f7029e0d3c093837b022d053e01f805d00ea091c124819d043a047c064837b1f19049e1ab8663024e11dc06a414980ea0674045811f03ae0c3a074c055010615f42bf814100ba176403a839b002e00b40018379128625043fc89cb106223d428680e9048e092404540e9869e12741bb841a802f01541cd80b9010615f42bf85750bb2494c00b866b087214fc06c801d0d361d5c4a188512095007621c83d50bb226bc074863903e20834042823f052a06ec286808a802f494c1cd808300ea1c942f5814701523b0c29f80cd00ee0074093801722aa0a540ce80f70262075441b898b24322174418821d10a221bc811844a828f1c942f59253235a10f4055811302023b844df806c800301740598141000105160648891108a146c2fc830e8003000402a40c18756030462940018d061a042ec8145049200041d5808300ea32fc4a08947106223541ab83db0b7905161d581450d6a1adc32a8e1d00ea1434285821103820414145837724a10516041807521ba1d7c1088947020a235474d41418692018209fc74f02023b8209cc80506ad04de822803e826b0f34098c19f03360e42096ca0b034229ea092c74b0c9d048e02e867b00b5002e2ef800b230d04862ef86b116b100de31b8036823b1ca44958b790982405415f405385c6014a08dc71d079d005e92b80168233157c00b41138ada005a086c563002d042609c8016820704fc00b41018ad6005a07cc569002d03d6246801681e3123c00b40ed890e005a002c00502c102be7b18384806f00c401b4021804202ba012c0250659008e011831680d701ac76340e98bd64592073c5ed02fd01a604f806881bf319c03a40dd971a01d206bc2c1002d03562b38016814b477402d802d00ba2b8c9378b1a8127433c0318083007e32fc1b983471af625044a488310f4a024c1a783b90796029413581b5166103061b9924e8007000c77b40bf8006072205cc00307b902ce00185ae8157000c932406180060182054c0030ab9022e001808a807b000c01e40a180063c72034c00300d101de00180768133000c7ff40978006474a049c00323e9024600191e4811b000c8fc408980063252042c0031445020e0018a7c80eb000c4c1406780061e12032c0030ab101760018a8a80b7000c547404f80062962023c00314cd00fe0018a36805f000c506402d80062a1200cc0030ca100560c0890a8027145428b80c5065900261c182510549000e39380b9008e051c06b8373072a004c00c8003219e00240448015005a21744388943069e3c6c84f8c13154a090450085550d36019c0a0833f0bd2252c0178676805b011c044814701ae0dcc1ca8019007e013c2be805b140222bc590802c80b7013c044857f0afa00fc0a380d7072a21440238003219e0dcc422830b00fa38dc07d81e50f423a143eb8e971fa5013e00c8009007e29940238003028e433c428900301ae38dc06c8373108a0d940eb81df072a0c2c03e80bd00ca36ac0448013002a32fc117894916420cfc3d283af0772333c00587a103da064c45d87d7023a29341a68112807f011c0a380d706e621141b281d710a2000c867900300ca02240098213012631ac4a487a506e6002c4a18c4d0122039c07483950a1200fa023c7270172000c00c80150212002451a81470026022407693151176251c4f98a28807f0bec0c540198032181403a40198cbe004c0a380d7002a02240018019013e00fc06f8009266e011c4af8a29030627ea023c14701ae00540448003219e006404f803f06c6037c00493370c7a1c9c1b98ef11d8a27fc2058017012e1824329824f0022059c0238943128225244228831096a1e941858e970c3a35c41a780c31661011e044814701ae00245528cbf179e3d740a080fd01ee103c1dc83431a0d00b607e8aa48033027c03a8003028e00fc1b18547219e05f421985e90a7614d406c8575012e0512009c015013e0374001c0750006004c016863d003100b634d800900ce17a41e084d68033006400140138006004c06f8019813202a2009c0a900060024249804f028e035c2f48013067618f4046824f0e4a00fc16d866b154a07c421c80191286214419b80d91742005a009c09900071c9c05c814701ae000c1cd800914ca011c50b808912d6168c091805b14020cf445f8a4d050e1a6c03386ab0bd2005c0098ee1005a21c44888f3d06ea0da2016c4050059016e044800914ca051c06b839b0b46048c166805d0ea244fc438886f10da005c40e885110622d9404b83551c6e2a947368bcf0bd207c434d819d0c561fac413863b006629347ba8baa808f000c044800914ca051c06b896b002a0cec0238771007e021445f8a01077606842e485751b3215f42bf80970bd2016c04180a10f563ce4055819d06e213cc2038685169a170c60180f511a202fc19388570412368a050c03f028e035c438886d10a22d941aa8c6318e207c434d842d014102ae0d087ab07f63ce2042c003008e1dc401f8009002a29340908405049e17a431e83ef008e1dc401f833b028e035c39280c1154a1d2c4a1802d90ae22440a74003802e02240498003007e051c06b8cbf128631344488085012e17a46fd92530e4a19ac01680ab15aa1d2c812840281573abc252402d812e123c2f4802d1272187c49b8ad4810b) (ReplayFast.packedGroup 6 0x57452380790d021a0c394892b12522de44188b65154a03a40408655020a07541a7835302960a7a048cb5301f2008433c8079007a02c439489350f4a24ac47a89a3193a338c0ce83bd0cf202444bd9243148a12e4645806d080e09a40ea813481233274671819d106a1a7c55280910522025203cc03d00f229ec544815d148e1ca44948b65193a1d643ab80e90aea20dc35b85d912fe29ec4958933126a2fb45f487a520ba10cc29a853f0a920364505812d1e720f4405a810706ee0dd410d820a80f32d4c01e80b1249201e4689815280f3074492f402180f203e4033803d01460544010829b06b21cb449a87a512522d9449580c90cf625ec0b840c997ea2a243408c9d02c1028e03c80f90cf20ef4010838705ea12e40368fc724a61c9408185eb019900861a4803d00420d24396892916ca24c46f1892b11ea00f4051892916ca24ac5fa8bed02d612247b180c902e32fb45fa848916f2338c64e89a3096a06740fc821d221103264948b651262378c49588f5019229e20b5c93317d224ac5fa8b7917da084c53d897f1512176482e8cb300620b2450540a3807a39d451a8a33145e3a8418d865b134639b464e81950362028a0a8c3870e9d01e607c8067022604041c5874f01f200f433c807900da0a3c142838b05ea0c944fb816b017a0e4c42c8d2f07fa46d203cc03d0692008410980790e5a24ac498892917da2de45fa8de316ca2ad40a8850904aa36bc79084890456246c144416f85ca0dcc7bc8cc482db0844082415f8dca04120adcd19057104e69018a4a823b10cc77740b587a241a41e640af827620242c086ad01ee1d4c39489350f4a24c46f1892b16f22fb48098343015e03dc45183430272101c08e815b0bf6177405a40278e5a24c457b86fd12522d945a4892b16f2142417b8ce3033a06340138a990bc635140e540b5816a2a5416581e08133250c03087f880430264010805d1a060212010c72b125624c44948bed17ea378c5b2815f1466287c97184891c52077455183ff0e3a1774010830c82bf23d434f936f0df60b2c064c4b502bd02be394892b17da2fd4244892916ca2de44a8813b1a3e032406180ae82d70e1c17a8d11063e0ce4081413989ee0b6438040df81be1424809825d068601f41048cb2810f2a9c09c4019865e20cc0438491042600620b3ca5719461c7c6ee4015802a1af20b1c3b307110586548897f22461d5c17182ad0c3a3a5c082415f9a8639b434f905102f2057a081c26d1baa32a2013c2e7004d027604e81030b4d01e6750807882bf028c58d415d95220e6c523415b9602180a0aac39313ee0d8a055c32503ce02aa079ca7f01e63832055c32503d202aa0a9ce87147905465318b5114c904ae1ce812a811317540448670813b04240a7868d0139053e07885ef0cdd05261d886bb040606620a2c5ed1bd5050639185ef013a0db209dc6ad027503d62f486d701e904e609c866e827b19bc54f813981da01b2099cb6505ee25440ce40f581ea19ba091c5eb08720fca08bc0f90001031e6ae80828177044c03640b3810a1d4404b8bb881470a8405d406b8226035a025c3d503510006035871f0002017405980550d061a04041809700960b9c17480a31286224428b8303060a03240128f8e81470c0403a8757193a2f3c07480810d6e04c408287eb024e03241bf813302aa21ba025c05d0d021a0c059800100d6025c03180550cf600fc063804b1a2202f438f808307c6250c1bc8c13005a002402340818eae1adc051404b80c600fc1c382e100ba176418e80810096048c0ad80d700aa35f41df8295022d048e0ad81e701ad045e17782ed039e020c03a809d07aa003c0e588a7027a028c0cf8943128e215c46a8b2702ad031e0008063070e02cc035809705c20c7c190838f0096375406380d7820201b2025c2a51336012a063c2ef05da0b84190831f00aa020c03a828103ce061c066829507aa072c8e680a3993a2f3c0ce40818102012c05b406b8166025c06380b300aa01ac001802d000201743418083014615f43af89431282328447a910500aa142c2868003005a017403a8201038220a47d48b11098a345a051c50b0a1a1764341808300ea035c2bf875f128223d408b82010382028a08bc0830afe441206bc07504fe355467640c781660154035802d0002017434185d90ff2250c1bc80550106017401680031c6a15f42bf85d9106623a43fc88f70746067441380c7049606d467640c7833a20d42ec8b11093a0f7c68b406b80ba02cc02a86830d021764041807500d6011c05c85090ff223444a189511d36045c3aa406b8002018c0598009012e031a004c2f524a61c9408981010bd601b404e806b0012033421e80d70151031e09180b300aa01743418681010600fc06388711286049e01f80750eae2f3c07486b702622fcc08240e9993a0ab43ab40c78d061a0403a8891108a03a401780c71d2e36144b481050bf2084428c40e9806e01dc027889110ae01d415e81d71d790166041802f0152001e06c81d880030174059805502461a0c340867b0bb2020c03a8141000215d42bf857d01d200fc1cd8127108a05240a2819d048e1fe42ec850d0a16001c02c814d113e1fbc24e812f027223f2003c50b0a1a17641bd830f069e075c42f800711f2227c24e4145908a047c0a2830f03ae08720a4c8450bb2)) (q (ReplayFast.packedGroup 6 0x2fb45438cfb0aea24cc46a893115ee2de44c380ff01de11941758a4b03de296c0098a0f007215246448a25081e132490b853702622e5409285c307ea04444ed4013926a1e944958bed0342004c022c68319962c92009cb79002500ee54380f914fe17644c3840914d215ec01d40418bb200ee495883312622bdc494811b01fe03bc04740078aea24cc5f4893118ee24ac5fa8b7917da005407c8a7f151a17644c3801901fe00ec0208833008a28e4013816514b610cc01b853f000e283a022c51f0aea24d43d28929156a24c463b80f914fe261c0048a4b06c6412c06c81770a7e02a4110840f01f6296c65280eb036e1f5a020c2e305d628e40048a4a8077005454685d9125603fc4948bc716f203e453f898700321024534883301de08e42bb813914720e1c01e81ef14b618dc01d8021065204ac0aa852b03960d9c84683d5017a460201dca5b14d210244998be912522f1c4958b7914fe261c1098039141e01940d080e1020e14ac0208049081e42c402587a880730ce4092402192562de449a87a520262fb42ec802100ad00c613e804c802b1e4400a803100321bbc01c86111c1a01f439689350f4a24ac87a804500762a0201cc0150062006437780f91c1a0c0430883e50ea615fc2be8579008a2a0439686bb125624a449a8b79156a1e9401c80fb00f601ba01cc72d126a1e940bd857d0afe06044548073120620fc49988d512622bdc5048ec104ea02d40ab868900721e2a022c7530afe15f435b82ad0089005600a8e0c808733ec0af40158c0a016c018857f0afa15e42ba80190dde1d4c033872d12522d9455a8043002a2bf451940438ea615fc2be86b7055a176439689350f4a24cc46a892b16f22fb4377807d0085019e07c800900ce01fc52240678d6e0ab407c872d00ce1cb449a87a5126623544958b7917da176400c86ef12c6010a03fc72b00cf24ac4948b65156a38dc01580d901f602a202dc0310af2298c759872d1c0a15f42bf86b7055a1d4c2bc896b00321bbc022c72d125624cc49a8bed16f223543d28043914633ec0108105012204c427c83cd080a117a018c0f901e600c407c8a7900861cac4948b6518c6147c35a86b7057e05dc4948ab50cb9010e28f8a790012290470686b50d6e0afc0bb8b9f1c6d00c607c803114f100f68c1806a8063383407c8a5f0b060ab43a98bd701f2297c018872912562de4809403192e61764394892b17da33ec08280218d0618842fe401981f200640418045006225243d289411062250c4228095007e0084329806700860ee403182e506e635c409b861d06120d3c061934a806300c407c803d0eae011607c8019007a0084033839b0086018a018c01901f20084033803d012a00c404b80190042194c07c8067007a010c0494031807e016c352802d0d5a1aac0418075017215fc3a98043027603dc031808d0f520dcc7628e1501fa01141e5802f07720c5437a86f30062101c0278c8b175d009e82b9108803303e401e8e0d01f200f400c8095004e1cac4958bed186a24a45b28eed02e2025407c803d00323bb401080270e5624ac5f68c35126a1e944948b6500ce2a0c01d8cbf148e010e08981010716331a01dc6bb0d7215fc3a984b5077205ec0fc40278e5624ac5f68c3512522d944988af714f629dc7228a2f19c6175c5b5820f0eaa009c069401996a603e401e8c6300321ca44958931125224cc49a807f1bc62ad446a87a501f200f401d802100ce010a04ac02101f2019c06740438d5a1aac1d080cf00861a1c34286f307a204c403ec0dd12bd010e1d08bed0bd218147b180e300fa314c34d857502e228a42198cbd0a6a1524021407f803224ac5bc8c651266235407c803d0d5a1aac01d807f0d0e1a1437880918262170a03fc0f9007a00ec010806712562fb47b180cf18a605c435f407d8d5a1aac27a8c5f1a0a136c165813b00e6202440b8921040a400a00ccb5301f200f495d807d01f200ec39489350f4a24cc46a8929156a24c463b892b0d3625fc01085e90c0a194c01e912300fe07c41538633023a103c52b8ca5262200642778015208e15fc74d82de80ff448c01080f9007a2f2484a80db1469006634d897f0886059c00c407d81f200f40e891230eb100ee07c803d0e5224a45b28c6301f229ec01e86ad0d3625cc01085e918a60e84396892b126224a463b8ab5007601f40f88633023a103c5288ca50de2006203ec0f91f56036c456401996f22fb42218411196601f438d871d0412204c00c403b8e5a24d43d28929178e2ad44958b7917da0e8435686ab12e6108452f8227015e04cc07b80de8043008402e803b005a03e401e807f022e016c041890d07d6025428f80911286250442b8ca111ea34cc5798d5105aa220441a8290812b017401685df022e016c041804701720bcc6f780a516f63d844a08947036a0b2c46a8094807703e401e802100ba01fc08b805b014202444a18941128a251c42b8de311aa1b8c04288f50cb211dc32d8083121a013c69985fd032a00ec37c83f507fe06c425e80950246039c04d808b004a15fc74d40958106011c05c850902523a6c41980a70049024601080f9007a01fc03cc0970ead008607c803d13762d4c07c802100f202445c780f9007a02c44d18c9d19c60674413806717ea20c45a89243148a05bc09f8a3280f300f453d897f1512) (ReplayFast.packedGroup 6 0x2d941d0868b0eae1a6c00f8113020201b409e838b04b2050200ac0f900221cb44948ab516ca24ac418801900021a2c32986ef0c0a1b0c2f486710482004c1b190cf18c6005464e8ca3057100565208b99145d004e00080190d161b0c2f4811302790046394892b12522d9462980f900321bbc0018001000a0d8c00386530012002c63182eb0202044c03682690afe15f482980f7106e15e43968ab9125224d41678ab50f4a0f440d0802a801f181c788400b92c61cb42eb892b125205245e28b79156a15f42bf818d00162a6413f900280171c7c155800e8013290c39482eb1c5624a42bf8b65156a056a003ca4114ee0bac39485d7029224a46958b65156a058a002c68b013a0e1c152811302024be2001c01900021a2c07c86c30bd203d47f8814f0ce203b43358ee1022604640868087027a095c140825307760c9400880cd24ce01440c84001800a01540038003005a017407c800100121434284871f00aa03e4041807500321bbc04b8079016641844a189411292215c42888f50f4a2f9400580fb002600fc6608f550372080410e87d7107203ac0cd80b480270c040228063048a09241628b2480171c7c03a802f0342336c0dc80b50402087441c4009800a015400380030142002401f80550f4601e2004c0f9000a0154000805d0142001c016800300aa01e48308943128202143fc88f505c201845f28387008a09041b681091baa02ac06b4007800a028402e801901f200040038009007e1424023871f00aa020c03a809700161d644a189471292215c448884511aa1e94013861d018e00bc01b804f00ee396c300810503ae0842005c0970a12011c286871f00aa020c2ba857d0afe002c07d803700ee004c0eb860111b62d9455a81e500f1004e28685090a1601d410e808b0fae0204075894310a206ca005c05901521f7406c8ab51981002600280070a12011c050805d003203e400080550012018c0058c531286251c42b88d5002a031c017400b812e142402392530e3e015407c808300ea00642ba800b109e250403c80810d3608741249023010a18e41e0866b028e02a41108339019a01dc00991e3039e0dc4300810b069d002e284804700322fb447a800b002b00dc03b8d32802719ac0668322801703e404180550afe15f42ba80970a12011c9298019015203640a38f890cd6035400e84771cad001e00280a100ba03e4041800b000a03e4000805d0142001c009805518a6002404c401381f2020c005804700aa314c4a1894110ae31343fc88f51b7a103c02a80f90106161405382e10c0a01d400c806105da0e1c056804f1b9a18dc330865904821a6c4fb80b7030a18c2003c00501f2028402e8083000e002e01f8055012e0b8c4198cc310de250445588410c3a36bc0934007800a03e405c805500ba0284041807500321bbc00380091282025c03080630102330c3fc88ab10ba36bc00b81d5048a0d3a003c0b90012018441940058e5224cc46a892b002a03e453f8a8d130e001c74d800514722fb402186e516f2176425a8012800b005407c8a7f126623540038e9b126a1e944948ab512562fb454689870032006c5438cfb004200145258e0706c60d540bd820102d9001628f892b17da33ec180893311aa3a6c49a87a512622bdc2ec89870dde0d240028121196607bc341804b04fa00e40058130800b0d2428f892b17da33ec49988d51d3624c457b88f50bb2261c3778025033606845078045144a485c668810501ee209443f86b1000a2d8c12584c5162100961a4892b17da33ec180893311aa3a6c49a87a512622bdc2ec89870b8200f401c8115006900864958a8701f229fc49988d51d3624a42ec8987081229a44198d61014e0084525804100be066c01e805680432a1c07c8bcb083e35840538a7f12522f1c072892b17da33ec180893311aa3a6c49a87a512622bdc40f8987069200845078045144a485c0188260804324a45e38f6480370064003801501f20c0453f893311aa3a6c4958b7917da2a342ec898719f6006c0108a0f006e296c0d38cb30d0605343e98b950a1a032c28e402194fe24cc46a8d5c80372a342048a691ac217644958833014e261c07783290041001e00a892b17ea2de45f68a8d0bb2261c0038a39096a009c37280430027084441982e9004a14641829194800f005454680070076147c4958bed19f624a455a80f914fe261c00c80130a1a006c5258049209600a40bb80eb03aa1f5a024c015151a001c01d80f9003229fc009801b14961c7c28f892b17da2a1c67d89350f4a24cc46a8be912622bdc5ee85d9130e068401e8049144a334402583771dd203142e183d3079a1f0c10c821b04b60d2c3e4821c80971434285893115ee24ac5f6810504ca21fc1088b270009012607c8015151a001c5438a7f034200ec00c8013003624ac5f68cfb0dde084c52589350f4a24c457b898706c6119401480b503aa20e200dc71f150e24c457b892b0bb203e453f898700321bbc00d8a0f008a322451284c9157207ec0958155043a09040e987ca808b0bd41c3833923c60c7c068810110c1006e1a483010a3e2a1c0d0803d12562fb467d89350f4a24c457b8933130e119400d8039023e084c55c8233191100f649a87a512562fb4022401b834223545f480c50b8605a400d403984fa050c8414013807a2a342ec892b1066))) (q (q (ReplayFast.packedGroup 4 0x133c03886391f06051438982d704c5000e0038055003200040028063000600b42eb8061012e03e404180750ca6002c3ac8e1d128625044a389490a161434428883111aa1e941aa8e3703723a6c10081c10fda20a40198f050a220932005c00700aa0064000800500c6000c01685d700c20c0404b80f9010601d4329857d0afe0404089806d04d2002442e887111a2250c00a83ad0bae03dc0ce87cd0fd6209c08284072432143413f812f21420d5c4278f7517da2de430081f5264241aa004c8510ff209fc1aa40078002194c00c86ef01f2001c4c38a7f0e5a24ac494893516f22ad43d28009150e175c0058363149605ec1aa929704020054006800f1b5e004200ac19f06ee0f32008c02305be2fea007c5d704220b1447f8bfb09462d7a005c5d70e5a24cc46a892b17ea2de45f689870ca61bbc0028a3905c6009c89980ff096a2a6400582d3043a0b7c250812b0b7213242668b6280170b8c3968929156a0cbc1008ae5066206e4029892b17da2fd48998b79004e175c49988d517d224c463b80ff15320b4c10e816505be41ac3eb82c907890026000801901f201a4001801323dd001e000865300321bbc07c8011002a005c1b18007219e1cb44948ab516ca24ac03e8c63193a2f3c004800b001e20cc13f832e802f000400c872d1252) (ReplayFast.packedGroup 2 0x5048e4400987160dac12c80ba800b001c001803f05c6025c02a80f9010601d400080190dde15d405c857d0afe0404002802d0bae002c03180bf06e6002442e887112860d3c1e58aa5054609ac1b7823680171a2c04e838b00d6035412c80f1021d001600c80010d1603e436185e900260564338866f00c6)) (q (ReplayFast.packedGroup 1 0x14004806306e61d64060894312822524120884510621e940448d871d2e18744c580ff26950026080800100321a2c04e838b0c4a002c0048bd104be) (ReplayFast.packedGroup 0 0x4f800700aa0064000868b0ca6025c001803f05c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115874 : (runProg 6 (evenMask 217) (s2115874,get4 s2115874 0) p2115874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h42 h44 h45 h50 h52 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u46 := (R u110 Z2329 110)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115874 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3479,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z913 27),Z4022,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u42 Z1704 42),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3644,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1881,(R u50 Z2759 50)⟩,⟨⟨Z538,Z3811,Z538,Z538⟩,Z1269,Z2059,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3932,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1506 u62 62),Z2399,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3514,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4044,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1763,Z2627⟩,⟨⟨(R u1 Z376 1),Z3672,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R u6 Z1921 6),Z2809⟩,⟨⟨Z577,Z3839,Z577,Z577⟩,(R Z1318 u122 122),Z2181,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u32 Z758 32),Z3955,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 (R u27 Z1541 27) 32),Z2422,Z3335⟩⟩,⟨⟨⟨Z141,Z3563,Z141,Z141⟩,⟨Z1004,Z4082,Z1004,Z1004⟩,Z1798,Z2690⟩,⟨⟨(R u42 Z428 42),Z3724,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1158,(R u7 Z1967 7),Z2832⟩,⟨⟨Z625,Z3882,Z625,Z625⟩,(R (R Z1422 u91 91) u96 96),Z2254,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z826 65),Z3977,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1589 32),(R (R Z2460 u44 44) u64 64),Z3385⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3595,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,Z4126,Z1048,Z1048⟩,Z1837,(R Z2725 u61 61)⟩,⟨⟨(R u27 Z484 27),Z3780,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1216,(R u71 Z2004 71),Z2850⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,(R u110 Z2306 110),Z3245⟩,⟨⟨Z866,Z3999,Z866,Z866⟩,(R u1 Z1655 1),(R u57 Z2502 57),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4027,Z931,Z931⟩,(R Z1742 u114 114),Z2610⟩,⟨⟨Z315,Z3651,Z315,Z315⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1889,(R Z2777 u62 62)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3824,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R u57 (R u42 Z2067 42) 57),Z2891⟩,⟨⟨(R u71 Z727 71),Z3938,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1516 126),(R Z2408 u45 45),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3521,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z991,Z4051,Z991,Z991⟩,Z1773,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3696,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2813⟩,⟨⟨Z581,Z3858,Z581,Z581⟩,(R u27 Z1334 27),(R (R Z2193 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z789 u96 96),(R Z3961 u45 45),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u27 Z1546 27),Z2429,Z3351⟩⟩,⟨⟨⟨Z164,Z3569,Z164,Z164⟩,⟨Z1022,Z4087,Z1022,Z1022⟩,Z1812,(R Z2694 u114 114)⟩,⟨⟨(R u42 Z440 42),Z3756,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u32 Z1174 32),(R u7 Z1976 7),Z2836⟩,⟨⟨(R u6 Z635 6),Z3886,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,Z2258,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z835 65),Z3981,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R Z1608 u28 28) 32),(R u110 Z2464 110),Z3403⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,Z1844,Z2738⟩,⟨⟨(R u27 Z493 27),Z3786,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1226 57),Z2016,Z2856⟩,⟨⟨(R u7 Z688 7),Z3916,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),(R u126 (R u110 Z2358 110) 126),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z882,Z4005,Z882,Z882⟩,(R u65 Z1673 65),(R u121 Z2525 121),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z950 u91 91),Z4032,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1748,(R Z2617 u52 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3656,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z4164,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1900 u69 69),(R u126 Z2787 126)⟩,⟨⟨Z561,Z3828,Z561,Z561⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2080 57),Z2907⟩,⟨⟨Z735,Z3943,Z735,Z735⟩,(R Z1528 u96 96),Z2412,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3528,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z995,Z4057,Z995,Z995⟩,Z1778,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3712,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R u110 (R u70 Z1946 70) 110),Z2818⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3862,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2203,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3967,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1552 27),Z2433,Z3372⟩⟩,⟨⟨⟨Z190,Z3575,Z190,Z190⟩,⟨Z1032,Z4105,Z1032,Z1032⟩,(R (R Z1824 u44 44) u52 52),(R Z2699 u114 114)⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,Z1190,(R u71 Z1991 71),Z2840⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),Z2268,Z3211⟩,⟨⟨Z847,Z3987,Z847,Z847⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u110 Z2473 110),Z3415⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3616,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),(R Z4136 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1849,(R Z2748 u125 125)⟩,⟨⟨Z513,Z3792,Z513,Z513⟩,(R u57 Z1234 57),Z2023,Z2862⟩,⟨⟨(R u7 Z697 7),(R Z3922 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R u126 (R u110 Z2371 110) 126),(R u126 Z3291 126)⟩,⟨⟨Z898,Z4009,Z898,Z898⟩,(R u65 Z1685 65),(R u121 Z2532 121),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3508,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z957,(R Z4039 u45 45),Z957,Z957⟩,Z1754,Z2621⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3663,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1909 6),(R Z2802 u114 114)⟩,⟨⟨Z569,Z3832,Z569,Z569⟩,Z1303,(R (R (R u42 Z2141 42) u44 44) u58 58),Z2911⟩,⟨⟨Z746,Z3947,Z746,Z746⟩,(R u32 Z1537 32),Z2418,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,Z4062,Z1000,Z1000⟩,Z1786,Z2680⟩,⟨⟨(R u65 Z411 65),Z3718,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),(R u110 (R u70 Z1951 70) 110),Z2823⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,Z1415,(R (R Z2219 u105 105) u123 123),Z3098⟩,⟨⟨(R u1 Z811 1),Z3971,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1581 u91 91) u96 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3378⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3589,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4110,Z1039,Z1039⟩,Z1831,(R Z2721 u61 61)⟩,⟨⟨Z474,Z3764,Z474,Z474⟩,(R Z1210 u96 96),(R u71 Z1999 71),Z2845⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1455,(R Z2272 u106 106),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z856,Z3995,Z856,Z856⟩,(R u1 Z1647 1),(R u57 (R u50 Z2493 50) 57),Z3425⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z4142,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1853,Z2753⟩,⟨⟨(R Z526 u91 91),Z3806,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1252 121),Z2034,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3928,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2388,Z3296⟩,⟨⟨Z905,Z4015,Z905,Z905⟩,(R u50 Z1696 50),(R u50 Z2560 50),Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3483,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z916 27),(R Z4023 u45 45),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u50 Z1705 50),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3645,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z4154,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,(R u50 Z2760 50)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3816,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1275,Z2060,Z2886⟩,⟨⟨(R u71 Z721 71),Z3933,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,Z2401,Z3307⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3515,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4045,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1768,Z2630⟩,⟨⟨(R u1 Z377 1),Z3689,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R u6 Z1924 6),Z2810⟩,⟨⟨Z578,Z3840,Z578,Z578⟩,(R Z1319 u122 122),Z2183,(R u121 Z2943 121)⟩,⟨⟨Z761,Z3956,Z761,Z761⟩,(R u32 Z1543 32),Z2424,Z3337⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨Z1005,Z4084,Z1005,Z1005⟩,Z1799,Z2691⟩,⟨⟨(R u42 Z431 42),Z3750,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1163,(R u7 Z1968 7),Z2833⟩,⟨⟨(R Z627 u69 69),Z3883,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1423 u91 91) u96 96),Z2255,(R Z3103 u123 123)⟩,⟨⟨(R u65 Z828 65),Z3978,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1590 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3386⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3596,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1839,(R Z2726 u61 61)⟩,⟨⟨(R u27 Z486 27),Z3782,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 (R u27 Z1220 27) 57),Z2005,Z2853⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3911,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1468,(R u110 Z2311 110),Z3247⟩,⟨⟨Z872,Z4000,Z872,Z872⟩,(R u1 Z1656 1),(R u57 Z2503 57),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4028,Z937,Z937⟩,(R (R Z1744 u106 106) u114 114),Z2613⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3652,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z4159,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1890,(R u126 Z2781 126)⟩,⟨⟨Z556,Z3825,Z556,Z556⟩,(R (R Z1292 u28 28) u58 58),(R u57 (R u42 Z2072 42) 57),Z2896⟩,⟨⟨(R u71 Z729 71),Z3940,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1517 126),Z2409,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3522,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,Z4053,Z992,Z992⟩,Z1774,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z386 1),Z3707,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1132,(R u110 (R u70 Z1940 70) 110),Z2814⟩,⟨⟨Z583,Z3859,Z583,Z583⟩,(R u27 Z1336 27),(R (R Z2194 u44 44) u59 59),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z791 u96 96),(R Z3962 u45 45),(R Z791 u96 96),(R Z791 u96 96)⟩,(R u27 Z1547 27),Z2430,Z3352⟩⟩,⟨⟨⟨Z187,Z3570,Z187,Z187⟩,⟨(R Z1025 u5 5),Z4089,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1820 u44 44) u52 52),(R Z2695 u114 114)⟩,⟨⟨Z442,Z3757,Z442,Z442⟩,(R u32 Z1178 32),(R u7 Z1977 7),Z2837⟩,⟨⟨(R u6 Z638 6),Z3896,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1442,Z2259,(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨(R u65 Z837 65),Z3982,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2468,Z3410⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3613,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),(R Z4132 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1846,Z2739⟩,⟨⟨Z496,Z3787,Z496,Z496⟩,(R u57 (R u27 Z1229 27) 57),Z2017,Z2857⟩,⟨⟨(R u7 Z691 7),Z3919,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R u126 (R u110 Z2363 110) 126),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z894 u114 114),Z4006,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1676 65),(R u121 Z2528 121),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4034,Z951,Z951⟩,Z1749,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3658,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4166,Z1105,Z1105⟩,(R Z1901 u69 69),(R u126 Z2788 126)⟩,⟨⟨Z562,Z3829,Z562,Z562⟩,Z1296,(R u42 Z2126 42),Z2908⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1534,Z2413,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3531,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,Z4058,Z997,Z997⟩,Z1780,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3713,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2819⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3863,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2214,Z3095⟩,⟨⟨(R u1 Z800 1),Z3968,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1553 27),Z2434,Z3373⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3577,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,Z4107,Z1034,Z1034⟩,(R (R Z1825 u44 44) u52 52),Z2700⟩,⟨⟨(R Z469 u106 106),Z3761,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1193,(R u71 Z1993 71),Z2841⟩,⟨⟨(R u6 Z650 6),Z3901,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2269,Z3231⟩,⟨⟨(R u50 Z849 50),Z3988,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2486,Z3417⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3617,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),(R Z4137 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1850,(R Z2750 u125 125)⟩,⟨⟨(R Z521 u91 91),Z3801,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1235 57),Z2025,Z2863⟩,⟨⟨(R u7 Z701 7),Z3923,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1482 32),(R u110 (R Z2377 u106 106) 110),(R u126 Z3292 126)⟩,⟨⟨(R u27 Z900 27),Z4010,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1687 u105 105),(R Z2537 u114 114),Z3454⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3509,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z963,Z4040,Z963,Z963⟩,Z1757,Z2623⟩,⟨⟨Z368,Z3665,Z368,Z368⟩,(R u7 Z1118 7),(R u6 Z1912 6),Z2806⟩,⟨⟨Z570,Z3833,Z570,Z570⟩,Z1307,(R (R (R u42 Z2142 42) u46 46) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u32 Z749 32),Z3948,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1538 32),Z2419,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1001,Z4078,Z1001,Z1001⟩,Z1789,Z2681⟩,⟨⟨(R Z417 u105 105),Z3719,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1153 71),Z1958,Z2824⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,Z1416,(R (R Z2220 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z814,Z3972,Z814,Z814⟩,(R (R Z1582 u91 91) u96 96),(R (R Z2457 u44 44) u46 46),Z3380⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4112,Z1041,Z1041⟩,Z1833,(R Z2722 u61 61)⟩,⟨⟨(R u27 Z477 27),Z3775,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1213 u96 96),(R u71 Z2000 71),Z2846⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3905,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1456,Z2274,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u50 Z858 50),Z3996,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1649 1),(R u57 (R u50 Z2496 50) 57),Z3427⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3625,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z4143,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1874 u5 5) u45 45),(R u50 Z2754 50)⟩,⟨⟨Z527,Z3808,Z527,Z527⟩,(R u121 Z1260 121),Z2042,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z709,Z3929,Z709,Z709⟩,Z1487,Z2389,Z3298⟩,⟨⟨(R u27 Z907 27),Z4016,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u42 Z1698 42),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3486,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z4024,Z921,Z921⟩,(R u50 (R u42 Z1707 42) 50),Z2594⟩,⟨⟨(R u71 Z313 71),Z3647,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z4155,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1884,(R u50 Z2765 50)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3817,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1277,Z2061,Z2889⟩,⟨⟨(R u71 Z723 71),Z3934,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R Z2404 u45 45),(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3517,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z981,Z4047,Z981,Z981⟩,Z1769,Z2632⟩,⟨⟨(R u1 Z379 1),Z3690,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),(R Z1926 u46 46),Z2811⟩,⟨⟨Z579,Z3841,Z579,Z579⟩,(R Z1320 u122 122),Z2188,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z778,Z3959,Z778,Z778⟩,(R u32 Z1544 32),Z2425,Z3339⟩⟩,⟨⟨⟨Z162,Z3566,Z162,Z162⟩,⟨Z1013,Z4085,Z1013,Z1013⟩,Z1800,Z2692⟩,⟨⟨(R u42 Z434 42),Z3752,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u32 Z1168 32),(R u7 Z1971 7),Z2834⟩,⟨⟨(R Z628 u69 69),Z3884,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1424 u91 91) u96 96),Z2256,(R Z3104 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3979,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1595 32),(R u110 Z2462 110),Z3388⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3598,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),Z4128,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1841,Z2729⟩,⟨⟨Z487,Z3783,Z487,Z487⟩,(R u57 Z1223 57),Z2011,Z2854⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3912,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1471,Z2317,Z3257⟩,⟨⟨Z873,Z4003,Z873,Z873⟩,Z1661,(R u57 Z2505 57),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z945 u91 91),Z4029,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1745 u106 106) u114 114),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3653,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z4161,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1892,Z2782⟩,⟨⟨Z557,Z3826,Z557,Z557⟩,(R (R Z1293 u28 28) u58 58),(R u57 (R u42 Z2074 42) 57),Z2903⟩,⟨⟨(R u71 Z730 71),Z3941,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u126 Z1525 126),Z2410,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3524,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z993,(R Z4054 u45 45),Z993,Z993⟩,Z1775,Z2643⟩,⟨⟨Z391,Z3708,Z391,Z391⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2815⟩,⟨⟨Z586,Z3860,Z586,Z586⟩,(R u27 Z1339 27),(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,Z1549,Z2431,Z3353⟩⟩,⟨⟨⟨Z188,Z3572,Z188,Z188⟩,⟨(R Z1027 u5 5),Z4103,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1821 u44 44),(R Z2696 u114 114)⟩,⟨⟨Z450,Z3758,Z450,Z450⟩,(R u32 Z1181 32),(R u7 Z1978 7),Z2838⟩,⟨⟨(R u6 Z641 6),Z3897,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1449,Z2266,(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z840,Z3983,Z840,Z840⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2469,Z3412⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3614,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),(R Z4134 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1847,Z2745⟩,⟨⟨Z504,Z3789,Z504,Z504⟩,(R u57 (R u27 Z1231 27) 57),Z2019,Z2858⟩,⟨⟨(R u7 Z694 7),Z3920,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),(R u126 (R u110 Z2365 110) 126),(R Z3261 u125 125)⟩,⟨⟨(R Z895 u114 114),Z4007,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u65 Z1679 65),(R u121 Z2529 121),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4036,Z952,Z952⟩,Z1751,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3660,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1110,(R Z1902 u69 69),(R u126 Z2793 126)⟩,⟨⟨Z563,Z3830,Z563,Z563⟩,Z1297,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z2909⟩,⟨⟨Z743,Z3945,Z743,Z743⟩,(R u32 (R u27 Z1535 27) 32),Z2414,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3536,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z4059,Z998,Z998⟩,Z1783,Z2678⟩,⟨⟨(R u65 Z405 65),Z3715,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u110 (R u70 Z1949 70) 110),Z2820⟩,⟨⟨Z609,Z3864,Z609,Z609⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2217 u105 105) u123 123),Z3096⟩,⟨⟨(R u1 Z804 1),Z3969,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,Z2435,Z3375⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3578,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,Z4108,Z1035,Z1035⟩,Z1828,Z2704⟩,⟨⟨(R Z472 u106 106),Z3762,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1196,(R u71 Z1994 71),Z2843⟩,⟨⟨(R Z656 u46 46),Z3902,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1453 u61 61),(R Z2270 u106 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u50 Z852 50),Z3991,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1640,Z2488,Z3422⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3618,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),(R Z4139 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1851,(R Z2751 u125 125)⟩,⟨⟨(R Z524 u91 91),Z3803,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u121 Z1249 121),Z2028,Z2869⟩,⟨⟨(R u7 Z703 7),Z3924,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1483 32),Z2382,(R u126 Z3293 126)⟩,⟨⟨Z902,Z4013,Z902,Z902⟩,Z1693,(R u50 Z2547 50),Z3456⟩⟩⟩,⟨⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨(R (R Z973 u28 28) u52 52),Z4042,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1758,Z2624⟩,⟨⟨(R u1 Z370 1),Z3668,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R u6 Z1915 6),Z2807⟩,⟨⟨Z574,Z3835,Z574,Z574⟩,Z1309,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u32 Z751 32),Z3951,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 (R u27 Z1539 27) 32),Z2420,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3548,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,Z4080,Z1002,Z1002⟩,Z1794,Z2682⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,(R u71 Z1155 71),(R u7 Z1962 7),Z2829⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,Z1417,(R Z2221 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3973,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1583 u91 91) u96 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3382⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3593,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,(R Z4123 u45 45),Z1043,Z1043⟩,Z1834,Z2723⟩,⟨⟨(R u27 Z480 27),Z3776,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1214 u96 96),(R u71 Z2002 71),Z2847⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R Z2275 u106 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u50 Z860 50),(R Z3997 u45 45),(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1650 1),(R u57 (R u50 Z2497 50) 57),Z3432⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3629,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1079,Z4144,Z1079,Z1079⟩,(R (R Z1876 u5 5) u45 45),Z2756⟩,⟨⟨Z528,Z3809,Z528,Z528⟩,(R u121 Z1261 121),Z2045,(R Z2882 u52 52)⟩,⟨⟨(R u71 Z714 71),Z3930,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),Z2390,(R u126 Z3301 126)⟩,⟨⟨(R u27 Z909 27),Z4018,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u50 Z1699 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4026,Z928,Z928⟩,(R u50 (R u42 Z1710 42) 50),Z2607⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3649,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4157,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1886,(R u50 Z2766 50)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3823,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1286,Z2063,Z2890⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1514 126),(R Z2406 u45 45),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3519,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,Z4049,Z985,Z985⟩,Z1772,Z2636⟩,⟨⟨(R u1 Z382 1),Z3691,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2812⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,(R Z1321 u122 122),(R (R Z2191 u44 44) u59 59),Z3052⟩,⟨⟨(R Z786 u96 96),Z3960,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u27 Z1545 27),Z2427,Z3341⟩⟩,⟨⟨⟨Z163,Z3568,Z163,Z163⟩,⟨Z1019,Z4086,Z1019,Z1019⟩,Z1803,Z2693⟩,⟨⟨(R u42 Z437 42),Z3754,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u32 Z1172 32),(R u7 Z1973 7),Z2835⟩,⟨⟨Z633,Z3885,Z633,Z633⟩,(R (R Z1426 u91 91) u96 96),Z2257,(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨(R u65 Z832 65),Z3980,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1601 32),(R u110 Z2463 110),Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3601,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z4129,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1843,Z2732⟩,⟨⟨(R u27 Z490 27),Z3784,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1225 57),Z2014,Z2855⟩,⟨⟨Z686,Z3915,Z686,Z686⟩,(R Z1476 u125 125),(R (R Z2328 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z876,Z4004,Z876,Z876⟩,(R u65 Z1670 65),(R u57 Z2506 57),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u91 91),Z4031,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1746,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3654,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z4162,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1895,Z2783⟩,⟨⟨Z559,Z3827,Z559,Z559⟩,(R Z1294 u58 58),(R u57 Z2078 57),Z2906⟩,⟨⟨(R u71 Z732 71),Z3942,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1526 126),Z2411,Z3321⟩⟩,⟨⟨⟨Z88,Z3525,Z88,Z88⟩,⟨Z994,Z4055,Z994,Z994⟩,Z1777,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3710,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2817⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3861,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2201,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2432,Z3355⟩⟩,⟨⟨⟨Z189,Z3574,Z189,Z189⟩,⟨(R Z1028 u5 5),(R Z4104 u45 45),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1823 u44 44) u52 52),(R Z2697 u114 114)⟩,⟨⟨Z453,Z3759,Z453,Z453⟩,Z1186,(R u71 Z1988 71),Z2839⟩,⟨⟨(R u6 Z644 6),Z3898,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),Z2267,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z845,Z3984,Z845,Z845⟩,(R (R u32 Z1611 32) u64 64),(R u110 Z2472 110),Z3413⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3615,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),(R Z4135 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1848,(R Z2747 u125 125)⟩,⟨⟨Z507,Z3791,Z507,Z507⟩,(R u57 (R u27 Z1232 27) 57),Z2022,Z2859⟩,⟨⟨(R u7 Z695 7),(R Z3921 u45 45),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),(R u126 (R u110 Z2369 110) 126),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z896 u114 114),Z4008,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1682 65),(R u121 Z2531 121),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z4038,Z954,Z954⟩,Z1752,(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3661,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1113 7),Z1905,(R u126 Z2794 126)⟩,⟨⟨Z567,Z3831,Z567,Z567⟩,Z1301,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z2910⟩,⟨⟨(R u32 Z745 32),Z3946,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1536 32),Z2416,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,Z4060,Z999,Z999⟩,Z1784,Z2679⟩,⟨⟨(R u65 Z408 65),Z3716,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2821⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,(R (R u27 Z1348 27) u59 59),(R Z2218 u105 105),Z3097⟩,⟨⟨(R u1 Z806 1),Z3970,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1576,Z2444,Z3376⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3579,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,Z4109,Z1037,Z1037⟩,Z1830,Z2713⟩,⟨⟨(R Z473 u106 106),Z3763,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1202,(R u71 Z1997 71),Z2844⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),(R Z2271 u106 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u50 Z854 50),Z3992,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1644 1),(R u57 (R u50 Z2490 50) 57),Z3424⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z4141,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1852,(R Z2752 u125 125)⟩,⟨⟨(R Z525 u91 91),Z3805,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u121 Z1251 121),Z2033,Z2875⟩,⟨⟨(R u7 Z704 7),Z3927,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1484 32),Z2387,Z3295⟩,⟨⟨(R u27 Z903 27),Z4014,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u42 Z1695 42),(R u50 Z2548 50),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3512,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4043,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1760,Z2626⟩,⟨⟨(R u1 Z373 1),Z3670,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R u6 Z1918 6),Z2808⟩,⟨⟨Z575,Z3837,Z575,Z575⟩,(R Z1317 u122 122),Z2170,(R u57 Z2928 57)⟩,⟨⟨(R u32 Z755 32),Z3952,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 (R u27 Z1540 27) 32),Z2421,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3550,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,(R Z4081 u45 45),Z1003,Z1003⟩,Z1795,Z2683⟩,⟨⟨(R u42 Z425 42),Z3722,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1156 71),(R u7 Z1965 7),Z2830⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,Z1421,(R (R Z2222 u105 105) u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3974,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1585 u91 91) u96 96),(R (R Z2459 u46 46) u64 64),Z3384⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3594,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z4124,Z1045,Z1045⟩,Z1835,(R Z2724 u61 61)⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,(R Z1215 u96 96),(R u71 Z2003 71),Z2849⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3907,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1465,(R u110 Z2304 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u50 Z863 50),(R Z3998 u45 45),(R u50 Z863 50),(R u50 Z863 50)⟩,(R u1 Z1653 1),(R u57 Z2499 57),Z3433⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3642,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z4146,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,Z2757⟩,⟨⟨Z532,Z3810,Z532,Z532⟩,(R Z1263 u91 91),Z2054,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3931,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),Z2392,(R u126 Z3302 126)⟩,⟨⟨Z911,Z4020,Z911,Z911⟩,(R u50 (R u42 Z1701 42) 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115874 ok2115874)
