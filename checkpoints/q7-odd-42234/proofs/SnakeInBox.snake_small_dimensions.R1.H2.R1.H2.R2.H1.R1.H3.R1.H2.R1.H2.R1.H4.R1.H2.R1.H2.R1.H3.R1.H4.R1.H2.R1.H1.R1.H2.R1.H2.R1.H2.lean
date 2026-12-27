import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2307655 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17046683665) (lf 155653) (lf 155653)) (lf 12617998490) (lf 104576584825608357357961290) (lf 139104127525053)) (node (node (lf 47830433718291) (lf 119859250413626) (lf 47830433718291) (lf 47830433718291)) (lf 869299194036617376) (lf 140202833862871) (lf 3490067)) (node (node (lf 4228112407) (lf 131957099724906) (lf 4228112407) (lf 4228112407)) (lf 6241755205) (lf 136905372803273) (lf 3375445)) (node (lf 3691421747) (lf 990910679573102740) (lf 1974385) (lf 139269))) (node (node (node (lf 368657) (lf 138548666662936) (lf 368657) (lf 368657)) (lf 105565801365660) (lf 51133398294605) (lf 8523849793)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 14295834821) (lf 106389051217826615441096736) (lf 3227943)) (node (lf 87045020344130017658339344) (lf 6375989323) (lf 15839617226) (lf 3318163)) (node (lf 30239992635415) (lf 1777753) (lf 958563) (lf 327687))) (node (node (node (lf 1695903) (lf 17046683688) (lf 1695903) (lf 1695903)) (lf 69823216672799) (lf 139103053766813) (lf 7584096321)) (node (node (lf 50029725442067) (lf 126458065109076) (lf 50029725442067) (lf 50029725442067)) (lf 126458200178887) (lf 15906709701) (lf 3359031)) (node (lf 10846928735012546469894) (lf 53331750412361) (lf 139104396091597) (lf 3457387)) (node (lf 66524816023607) (lf 66526426865689) (lf 2040039) (lf 10200743953))) (node (node (node (lf 3422773267) (lf 105565330604086) (lf 3422773267) (lf 3422773267)) (lf 9371810785588483047582) (lf 53332690034719) (lf 3547567)) (node (node (lf 12684861595) (lf 128657491050586) (lf 12684861595) (lf 12684861595)) (lf 58829979639883) (lf 66527500755017) (lf 3178821)) (node (lf 4228259887) (lf 6107619411) (lf 132507192090855) (lf 3506553)) (node (lf 136901614297241) (lf 136903762026697) (lf 136904768684216) (lf 14362001425)))) (node (node (node (node (lf 172037) (lf 100065759117336) (lf 172037) (lf 172037)) (lf 68723839311931) (lf 104576584825607806998102042) (lf 139104060407996)) (node (node (lf 47832446984211) (lf 131953878499386) (lf 47832446984211) (lf 47832446984211)) (lf 5570601027) (lf 122610245099727) (lf 3375385)) (node (node (lf 10805829787) (lf 136355548954736) (lf 10805829787) (lf 10805829787)) (lf 15906480331) (lf 61030211084331) (lf 3539285)) (node (lf 3691405331) (lf 1761367) (lf 132507192074449) (lf 14362001413))) (node (node (node (lf 1679505) (lf 12482723880) (lf 1679505) (lf 1679505)) (lf 35738356244535) (lf 53332555767837) (lf 8523751521)) (node (node (lf 84628054252200188107194376) (lf 117661166649416) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 47833655337027) (lf 123710025113761) (lf 3522857)) (node (lf 123705863954585) (lf 14027448523) (lf 62129722712141) (lf 3514795)) (node (lf 11437233557518980268054) (lf 48934106603545) (lf 1007667) (lf 12885426183))) (node (node (node (lf 139273) (lf 13422362676) (lf 139273) (lf 139273)) (lf 106115691405471) (lf 139103322218701) (lf 3162371)) (node (node (lf 10404224882845128286226) (lf 138552693194836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99135754527527676485877828) (lf 1892455) (lf 3506487)) (node (lf 10920940896786848227366) (lf 123709085573321) (lf 69826572574827) (lf 3359091)) (node (lf 35737953542185) (lf 123709622509781) (lf 2089175) (lf 426001))) (node (node (node (lf 46730922074131) (lf 119858981978166) (lf 46730922074131) (lf 46730922074131)) (lf 4362592289) (lf 52232909938719) (lf 3178765)) (node (node (lf 14832378013) (lf 139652607492186) (lf 14832378013) (lf 14832378013)) (lf 120410416455883) (lf 66528037642281) (lf 3342663)) (node (lf 7449468967) (lf 6107586579) (lf 140203907735783) (lf 3375485)) (node (lf 136351858475160) (lf 123709622395033) (lf 8389615675) (lf 15033171985)))) (node (node (node (node (lf 319495) (lf 116558433779736) (lf 319495) (lf 319495)) (lf 35738221977629) (lf 999920078253801626) (lf 8523604031)) (node (node (lf 100615985504407) (lf 109964048269376) (lf 100615985504407) (lf 100615985504407)) (lf 97322144410151951708749891) (lf 140202699612319) (lf 3162395)) (node (node (lf 12819095707) (lf 139654620758136) (lf 12819095707) (lf 12819095707)) (lf 14832738501) (lf 61030076801067) (lf 3473751)) (node (lf 11363716799950966136882) (lf 52232641372183) (lf 132507057660081) (lf 15704342533))) (node (node (node (lf 385041) (lf 14362001448) (lf 385041) (lf 385041)) (lf 35738356211743) (lf 123709890978005) (lf 8389599329)) (node (node (lf 119309428007061) (lf 128656283091016) (lf 119309428007061) (lf 119309428007061)) (lf 56630687899719) (lf 8302034753247350751392) (lf 3309873)) (node (lf 123708011454621) (lf 13893198023) (lf 16175177963) (lf 3457383)) (node (lf 104465954168982) (lf 66526426882121) (lf 13651140117477859147826) (lf 14630469639))) (node (node (node (lf 1187977) (lf 15033172020) (lf 1187977) (lf 1187977)) (lf 140200686117047) (lf 8265136760400524181660) (lf 3227907)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 128107668906183) (lf 13208337187768711561254) (lf 3440955)) (node (lf 58827026571307) (lf 132506252353741) (lf 69826438324327) (lf 3506547)) (node (lf 66524279119913) (lf 123709622509769) (lf 1761463) (lf 12482723857))) (node (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (lf 106115691323553) (lf 69825364418591) (lf 3293453)) (node (node (lf 8117414157133615939732) (lf 136354475212896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 119860593524939) (lf 16175145191) (lf 3490121)) (node (lf 16040468655) (lf 102762974726248130400632852) (lf 140203907735727) (lf 3506557)) (node (lf 94905178124558541550665754) (lf 9150593986187843240088) (lf 8255266907) (lf 15704342545)))) (node (node (node (node (lf 79791760605864921497911300) (lf 126454038577176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106115557187741) (lf 122060489179290) (lf 140203706269886)) (node (node (lf 100066162573463) (lf 123158187999296) (lf 100066162573463) (lf 100066162573463)) (lf 46734412161093) (lf 9371950412022486253726) (lf 3178785)) (node (lf 14966841503) (lf 1695823) (lf 109412288176132714901618730) (lf 3391835)) (node (lf 11363716799950966136852) (lf 12617996333166656798742) (lf 1085498367919390896) (lf 17046683653))) (node (node (node (lf 1302673) (lf 15704342568) (lf 1302673) (lf 1302673)) (lf 69823216705591) (lf 121510733455565) (lf 8389402689)) (node (node (lf 7969822190145161576596) (lf 139651399532616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 118211393167559) (lf 1013430876934635680) (lf 3424565)) (node (lf 30239724216359) (lf 16040714439) (lf 15906726093) (lf 3309929)) (node (lf 31339772813337) (lf 66526963769429) (lf 8389566549) (lf 16107044871))) (node (node (node (lf 1543675923) (lf 16643981364) (lf 1543675923) (lf 1543675923)) (lf 140200551866551) (lf 1826911) (lf 3416479)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 8560262142083443769480) (lf 1908841) (lf 3277119)) (node (lf 1342130966160048171) (lf 5839167571) (lf 69826438324271) (lf 3408249)) (node (lf 66524816023577) (lf 136903762043033) (lf 16712016089) (lf 13422362641))) (node (node (node (lf 14228324501) (lf 105565599039546) (lf 14228324501) (lf 14228324501)) (lf 106115288670369) (lf 123710025195727) (lf 3244303)) (node (node (lf 6375612447) (lf 131956831289446) (lf 6375612447) (lf 6375612447)) (lf 5167996997) (lf 132506789404873) (lf 3293515)) (node (lf 91882494649641645491191824) (lf 121510599237781) (lf 8855513644349823500462) (lf 3441023)) (node (lf 104466222637210) (lf 67626341212251) (lf 8389501021) (lf 16643981329))))) (node (node (node (node (node (lf 548883) (lf 17046839422) (lf 548883) (lf 548883)) (lf 12752216218) (lf 104576584825608357357961242) (lf 16980476124)) (node (node (lf 30238650343447) (lf 123157785346106) (lf 30238650343447) (lf 30238650343447)) (lf 869298094524989600) (lf 123710025162911) (lf 3162391)) (node (node (lf 6375596055) (lf 136355146301546) (lf 6375596055) (lf 6375596055)) (lf 14027432139) (lf 1117024664621465800) (lf 3391829)) (node (lf 3959857203) (lf 120960776315028) (lf 7584210993) (lf 1187845))) (node (node (node (lf 630801) (lf 139648178307096) (lf 630801) (lf 630801)) (lf 138551150198940) (lf 68725718605909) (lf 8523817073)) (node (node (lf 84628054252200188107210772) (lf 138551351017536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 14295867589) (lf 123710025212121) (lf 3375401)) (node (lf 87046201075363972919820304) (lf 6375989319) (lf 15973834954) (lf 3342687)) (node (lf 34638307581975) (lf 53332287348821) (lf 958547) (lf 425991))) (node (node (node (lf 1695919) (lf 12214255668) (lf 1695919) (lf 1695919)) (lf 96114251527134608856825886) (lf 123709890928845) (lf 14167666970339759226944)) (node (node (lf 50031738724379) (lf 128657088397396) (lf 50031738724379) (lf 50031738724379)) (lf 1646665) (lf 1941737) (lf 3408183)) (node (lf 10847144907794660253702) (lf 62128917192777) (lf 16980484301) (lf 3285391)) (node (lf 31339772715033) (lf 66526963769417) (lf 2040023) (lf 10201735192))) (node (node (node (lf 82814444134824463330082835) (lf 109963377180726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9371806279240076607646) (lf 69825498701911) (lf 3383707)) (node (node (lf 14832345243) (lf 131956025983066) (lf 14832345243) (lf 14832345243)) (lf 58829979607107) (lf 66527500754985) (lf 3195205)) (node (lf 7449485359) (lf 5839151171) (lf 140203907735787) (lf 3539321)) (node (lf 136902151184537) (lf 119311307448473) (lf 8523849851) (lf 14362484822)))) (node (node (node (node (lf 565253) (lf 102264782405656) (lf 565253) (lf 565253)) (lf 33539064504365) (lf 122610379350219) (lf 2089087)) (node (node (lf 47832447049751) (lf 136351925076026) (lf 47832447049751) (lf 47832447049751)) (lf 6644342851) (lf 140202699612375) (lf 3408153)) (node (node (lf 12819112095) (lf 138554572243056) (lf 12819112095) (lf 12819112095)) (lf 14027432133) (lf 59930565173323) (lf 3359063)) (node (lf 11289668611578937106450) (lf 52232775720983) (lf 132507192074417) (lf 14630469637))) (node (node (node (lf 1679517) (lf 12885426216) (lf 1679517) (lf 1679517)) (lf 35738356244511) (lf 68725718556749) (lf 8523751489)) (node (node (lf 101715631349909) (lf 119860189937736) (lf 101715631349909) (lf 101715631349909)) (lf 56629748359235) (lf 123709890961617) (lf 3244331)) (node (lf 123708011454623) (lf 14027448519) (lf 62129722712109) (lf 3359079)) (node (lf 11437260579666835849238) (lf 53332287348809) (lf 811091) (lf 13422362631))) (node (node (node (lf 270353) (lf 14227767348) (lf 270353) (lf 270353)) (lf 140200686117051) (lf 139103322218653) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 139652204838996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99135754491495030974873608) (lf 56631493189671) (lf 3522871)) (node (lf 10920940896786378440712) (lf 132506252353743) (lf 69826572574823) (lf 3391859)) (node (lf 35737953542169) (lf 119311441764553) (lf 2089143) (lf 1187892))) (node (node (node (lf 46732801122323) (lf 123157516910646) (lf 46732801122323) (lf 46732801122323)) (lf 106115691421873) (lf 69825364451407) (lf 3195149)) (node (node (lf 12684861589) (lf 126458870415456) (lf 12684861589) (lf 12684861589)) (lf 129206509478091) (lf 62129453998121) (lf 3375433)) (node (lf 7449600047) (lf 1744981) (lf 132507192058063) (lf 3391869)) (node (lf 1531963) (lf 136904298930329) (lf 8523833451) (lf 15033573472)))) (node (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (lf 68723839311925) (lf 122060556427418) (lf 14093884496544365527102)) (node (node (lf 118208171548823) (lf 116561118134336) (lf 118208171548823) (lf 118208171548823)) (lf 1613893) (lf 8265145767599913156766) (lf 3244315)) (node (node (lf 14966579355) (lf 139654889193596) (lf 14966579355) (lf 14966579355)) (lf 15906480325) (lf 58830516477995) (lf 3490135)) (node (lf 93091568025198314593337364) (lf 12617996333166656897094) (lf 132506789224625) (lf 16107044869))) (node (node (node (lf 647185) (lf 14630469672) (lf 647185) (lf 647185)) (lf 69823350956087) (lf 123709890977997) (lf 8389599297)) (node (node (lf 101715631349897) (lf 131954818023496) (lf 101715631349897) (lf 101715631349897)) (lf 56630687883331) (lf 1013431976714764448) (lf 3309875)) (node (lf 123708011454617) (lf 14966972619) (lf 139104396091627) (lf 3506535)) (node (lf 1515577) (lf 48934106505241) (lf 8389599349) (lf 15033171975))) (node (node (node (lf 1319057) (lf 15435874356) (lf 1319057) (lf 1319057)) (lf 140200686117039) (lf 9298167940976811278492) (lf 3260675)) (node (node (lf 120409073901723) (lf 128657222615126) (lf 120409073901723) (lf 120409073901723)) (lf 119311039013061) (lf 13208364209916567142438) (lf 3506491)) (node (lf 58827831877675) (lf 132506252353737) (lf 61030076833871) (lf 3539315)) (node (lf 66524279119897) (lf 136904298930391) (lf 1144050660230742198) (lf 12483436602))) (node (node (node (lf 46732801187861) (lf 136351656640566) (lf 46732801187861) (lf 46732801187861)) (lf 106115557171377) (lf 105784551419033653416149022) (lf 3326221)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 128656686547147) (lf 16712016103) (lf 3539273)) (node (lf 16040583343) (lf 102762974708232082422267924) (lf 140203773485287) (lf 3359103)) (node (lf 94905178115550791936065562) (lf 9150562459341049888920) (lf 8255266875) (lf 15704662122)))) (node (node (node (node (lf 10201727113) (lf 128653061865496) (lf 10201727113) (lf 10201727113)) (lf 139101174472891) (lf 1810525) (lf 8523849849)) (node (node (lf 117658348617879) (lf 126456722931776) (lf 117658348617879) (lf 117658348617879)) (lf 11953832472922519257092) (lf 1843297) (lf 3211553)) (node (lf 8191210140627843104918) (lf 5436465227) (lf 130857723322570) (lf 3440987)) (node (lf 1499191) (lf 12617996332616565440534) (lf 1085498367650955440) (lf 139271))) (node (node (node (lf 1433745) (lf 16107044904) (lf 1433745) (lf 1433745)) (lf 69823216705583) (lf 139103053766869) (lf 8121098337)) (node (node (lf 7969822190145161576584) (lf 117661971955796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 127008023060679) (lf 7181492323) (lf 3473717)) (node (lf 56628003282983) (lf 16040845519) (lf 139104127639757) (lf 3359083)) (node (lf 66524279136309) (lf 53332287332377) (lf 8389566517) (lf 16643981319))) (node (node (node (lf 1812111379) (lf 16912449588) (lf 1812111379) (lf 1812111379)) (lf 140200551866543) (lf 53332690034775) (lf 3449251)) (node (node (lf 1946378261) (lf 139652339056726) (lf 1946378261) (lf 1946378261)) (lf 8560262142083443753096) (lf 66528037642343) (lf 3350935)) (node (lf 4094009387) (lf 6107603027) (lf 69826438291535) (lf 3424633)) (node (lf 66524279021593) (lf 123709622493385) (lf 16712016057) (lf 13422960712))) (node (node (node (lf 14228357269) (lf 109963645616186) (lf 14228357269) (lf 14228357269)) (lf 869299194305118384) (lf 140202833862875) (lf 3260687)) (node (node (lf 2080595991) (lf 136354877866086) (lf 2080595991) (lf 2080595991)) (lf 7315497035) (lf 16712081641) (lf 3342667)) (node (lf 132504104607919) (lf 119311307415701) (lf 9372026984762365821102) (lf 3506559)) (node (lf 12752224443) (lf 51133398278219) (lf 8389500989) (lf 16644186232))))) (node (node (node (node (node (lf 1161964988953313284) (lf 10200875032) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1548349) (lf 104576584825608357357895706) (lf 16980476092)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 4765294659) (lf 140202833862863) (lf 3227927)) (node (node (lf 6375858207) (lf 138554169589866) (lf 6375858207) (lf 6375858207)) (lf 13758980293) (lf 1925227) (lf 3424597)) (node (lf 3557187603) (lf 118761551593620) (lf 132507192107217) (lf 425989))) (node (node (node (lf 9887797121271134814212) (lf 426024) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 138551351550108) (lf 51133398294557) (lf 8523817057)) (node (node (lf 84628054252196339615170568) (lf 139650862661696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 116561924391109) (lf 123710025212113) (lf 3408169)) (node (lf 123705863954589) (lf 7449731143) (lf 1941613) (lf 3408225)) (node (lf 11437260579666835947558) (lf 48934106603593) (lf 958515) (lf 12214255623))) (node (node (node (lf 113261375897744) (lf 12482723892) (lf 113261375897744) (lf 113261375897744)) (lf 106115691405495) (lf 139103322218709) (lf 14167666970339222224960)) (node (node (lf 50031738740763) (lf 131955623329876) (lf 50031738740763) (lf 50031738740763)) (lf 40136939708425) (lf 1908933) (lf 3424567)) (node (lf 31338833174537) (lf 101553901283135817486237712) (lf 1957999) (lf 3309935)) (node (lf 66524279136297) (lf 66526963769369) (lf 2039991) (lf 327697))) (node (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 1581121) (lf 52232909938767) (lf 3178761)) (node (node (lf 10805813397) (lf 136354072559706) (lf 10805813397) (lf 10805813397)) (lf 12175256455500821782594) (lf 57731273269289) (lf 3342661)) (node (lf 3154468903) (lf 5839151123) (lf 132507192090831) (lf 3187075)) (node (lf 105565532897432) (lf 136903762026649) (lf 8389615723) (lf 14630469649)))) (node (node (node (node (lf 73735) (lf 105563317338136) (lf 73735) (lf 73735)) (lf 33539064504349) (lf 122610245001371) (lf 8523735135)) (node (node (lf 84022336846697872777953286) (lf 138550948364346) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5033746499) (lf 122610245099679) (lf 3490073)) (node (node (lf 14966595743) (lf 139654083887216) (lf 14966595743) (lf 14966595743)) (lf 14832771277) (lf 59930565173291) (lf 3408215)) (node (lf 33538661834773) (lf 48934106488855) (lf 132507191877809) (lf 15033171973))) (node (node (node (lf 13691486352) (lf 13422362664) (lf 13691486352) (lf 13691486352)) (lf 69823350956091) (lf 68725718556701) (lf 8523620417)) (node (node (lf 119307817394325) (lf 123158724870216) (lf 119307817394325) (lf 119307817394325)) (lf 47834058006599) (lf 123709890896033) (lf 3309867)) (node (lf 106113677893785) (lf 14966989007) (lf 68726792478797) (lf 3408231)) (node (lf 11437260579116744491030) (lf 66526963769431) (lf 811059) (lf 14227767303))) (node (node (node (lf 401425) (lf 14362001460) (lf 401425) (lf 401425)) (lf 106115691372719) (lf 139103053717709) (lf 3195139)) (node (node (lf 102815008792731) (lf 119861129461846) (lf 102815008792731) (lf 102815008792731)) (lf 99135754527523827993837576) (lf 13208364209916567371846) (lf 3359035)) (node (lf 89464347826477860678582280) (lf 123709085556937) (lf 62129856897103) (lf 3424627)) (node (lf 66524816023605) (lf 136903762043093) (lf 1892567) (lf 12214255633))) (node (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (lf 106115691389105) (lf 69825364451359) (lf 3244301)) (node (node (lf 14832345237) (lf 128657893703776) (lf 14832345237) (lf 14832345237)) (lf 129207314784459) (lf 66527500509225) (lf 3408201)) (node (lf 91277957943850287122169894) (lf 51133264076821) (lf 132507192058031) (lf 3416479)) (node (lf 33539064487979) (lf 136903761928345) (lf 8523833435) (lf 15435874321)))) (node (node (node (node (lf 40134926082057) (lf 119856968712216) (lf 40134926082057) (lf 40134926082057)) (lf 68723570810925) (lf 999920078253801626) (lf 17114718431)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 46734143692867) (lf 9371954918371161129118) (lf 3277083)) (node (lf 12819095703) (lf 15906611405) (lf 109412288176133265261609034) (lf 3539287)) (node (lf 11363716797751741530132) (lf 12617996333166656897046) (lf 1085498367919587536) (lf 16643981317))) (node (node (node (lf 647199) (lf 15033172008) (lf 647199) (lf 647199)) (lf 34638576148527) (lf 139103322218715) (lf 8389533793)) (node (node (lf 6789122479188201341064) (lf 136352864600136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 56630687948871) (lf 1013431976714698912) (lf 3375413)) (node (lf 7084274890716363292816) (lf 16040714443) (lf 132507057873101) (lf 3539303)) (node (lf 35737953558581) (lf 66526426882073) (lf 8121131093) (lf 15435874311))) (node (node (node (lf 1450129) (lf 15704342580) (lf 1450129) (lf 1450129)) (lf 140200686117023) (lf 9298154428528259072156) (lf 3326211)) (node (node (lf 102265185861787) (lf 131955757547606) (lf 102265185861787) (lf 102265185861787)) (lf 8560262142083443769540) (lf 13208364209366475784230) (lf 3522875)) (node (lf 58827831894059) (lf 8265082710607389065360) (lf 61030076833839) (lf 3252619)) (node (lf 35737953443865) (lf 123709622509721) (lf 2039929) (lf 12885426193))) (node (node (node (lf 117108525703317) (lf 138550679928886) (lf 117108525703317) (lf 117108525703317)) (lf 106115557171361) (lf 105785658228184424664121374) (lf 3162383)) (node (node (lf 2214846487) (lf 139653010145376) (lf 2214846487) (lf 2214846487)) (lf 128657491869899) (lf 15638257865) (lf 3162443)) (node (lf 1450033) (lf 102762974726246480931749908) (lf 140203773485263) (lf 3383707)) (node (lf 94905178124557991190806554) (lf 9150593986187843141784) (lf 8255135803) (lf 16107044881)))) (node (node (node (node (lf 13422952585) (lf 131951596797976) (lf 13422952585) (lf 13422952585)) (lf 139100906021021) (lf 53332555817045) (lf 8523849841)) (node (node (lf 963870386419859607) (lf 128655746220096) (lf 963870386419859607) (lf 963870386419859607)) (lf 117111747322053) (lf 53332690051153) (lf 3244321)) (node (lf 1318945) (lf 5436465223) (lf 15973843179) (lf 3490139)) (node (lf 31339772796951) (lf 14967054551) (lf 1085497268139327664) (lf 1187847))) (node (node (node (lf 1695889) (lf 16643981352) (lf 1695889) (lf 1695889)) (lf 69823216705567) (lf 121510733455517) (lf 8121098305)) (node (node (lf 7969822190145161560200) (lf 119860995244116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 117661570236615) (lf 6913024067) (lf 3506485)) (node (lf 56628540153895) (lf 8781650092566125297862) (lf 16980517101) (lf 3391851)) (node (lf 35737953558569) (lf 66526426865737) (lf 7852433461) (lf 16912449543))) (node (node (node (lf 1812127763) (lf 17046683700) (lf 1812127763) (lf 1812127763)) (lf 140200551866527) (lf 53332690034767) (lf 3482023)) (node (node (lf 10805813403) (lf 123159932829786) (lf 10805813403) (lf 10805813403)) (lf 1663051) (lf 62129454243913) (lf 3547567)) (node (lf 1433647) (lf 5704933443) (lf 69826438291503) (lf 3449251)) (node (lf 106115288719513) (lf 136904298930389) (lf 16711884985) (lf 14227767313))) (node (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 869299194305118368) (lf 123710025195679) (lf 3293455)) (node (node (lf 4228112411) (lf 138553901154406) (lf 4228112411) (lf 4228112411)) (lf 5436448837) (lf 16175145161) (lf 3178833)) (node (lf 105564995960976) (lf 121510330671253) (lf 9372026984762097385646) (lf 3178881)) (node (lf 104466222637210) (lf 52232909905995) (lf 8389369917) (lf 16912449553))))) (node (node (node (node (node (lf 73733) (lf 10200973336) (lf 73733) (lf 73733)) (lf 35738222026805) (lf 104576584816600607743361050) (lf 16980345020)) (node (node (lf 47832447000599) (lf 128655343566906) (lf 47832447000599) (lf 47832447000599)) (lf 5033730115) (lf 140202833862815) (lf 3277079)) (node (node (lf 86441664369572614550798358) (lf 139653681234026) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14832738507) (lf 61030211084363) (lf 3490133)) (node (lf 3959873587) (lf 120960574849172) (lf 132507192107185) (lf 12214255621))) (node (node (node (lf 1286289) (lf 12214255656) (lf 1286289) (lf 1286289)) (lf 1564735) (lf 68725987057749) (lf 8523817025)) (node (node (lf 84628054252200188107210760) (lf 116561655005256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1630279) (lf 123710025179345) (lf 3457321)) (node (lf 106113677910169) (lf 7449862223) (lf 68727060930667) (lf 3440993)) (node (lf 11437260579666835947542) (lf 66526426882133) (lf 1007715) (lf 12482723847))) (node (node (node (lf 1187857) (lf 12885426228) (lf 1187857) (lf 1187857)) (lf 106115691405487) (lf 123709890928797) (lf 14167666968140198969408)) (node (node (lf 50031738707987) (lf 136353669906516) (lf 50031738707987) (lf 50031738707987)) (lf 57729259986953) (lf 15839592644) (lf 3473719)) (node (lf 57727112241161) (lf 101553901350691461298487312) (lf 62129856929895) (lf 3482023)) (node (lf 66524279136281) (lf 66526426767385) (lf 2089191) (lf 1187880))) (node (node (node (lf 29138736029715) (lf 117659958689846) (lf 29138736029715) (lf 29138736029715)) (lf 4362592317) (lf 69825364451415) (lf 3227913)) (node (node (lf 12684894365) (lf 138553095848026) (lf 12684894365) (lf 12684894365)) (lf 12175328513094859710530) (lf 66528037642313) (lf 3227975)) (node (lf 4228243495) (lf 6107586627) (lf 132507192090799) (lf 3219847)) (node (lf 136352328261814) (lf 136904298930377) (lf 8389615707) (lf 14630920282)))) (node (node (node (node (lf 188423) (lf 109961363914776) (lf 188423) (lf 188423)) (lf 68723570860085) (lf 122060556427466) (lf 8523735103)) (node (node (lf 84023517438318590189256710) (lf 139650460008506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6644359235) (lf 140202699612367) (lf 3522841)) (node (node (lf 10671579287) (lf 138555109113976) (lf 10671579287) (lf 10671579287)) (lf 15906513101) (lf 61030076801099) (lf 3424599)) (node (lf 11363464596172608782356) (lf 47834326425623) (lf 132507057856721) (lf 15435874309))) (node (node (node (lf 253969) (lf 14227767336) (lf 253969) (lf 253969)) (lf 35738356211759) (lf 105181121531399715726917660) (lf 8389599345)) (node (node (lf 101715094446217) (lf 126457259802696) (lf 101715094446217) (lf 101715094446217)) (lf 56630151028807) (lf 1013431976714764496) (lf 3457327)) (node (lf 123705863938201) (lf 16040730831) (lf 68726792478765) (lf 3424615)) (node (lf 12416639127) (lf 53332287348761) (lf 679987) (lf 14362001415))) (node (node (node (lf 663569) (lf 14630469684) (lf 663569) (lf 663569)) (lf 106115691372703) (lf 139103053717661) (lf 3219847)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 99135754527527676485877768) (lf 13208364209916567371814) (lf 3391803)) (node (lf 10920940896786848227336) (lf 132505178579145) (lf 62129856897071) (lf 3473779)) (node (lf 31339638497305) (lf 119311441764505) (lf 1892535) (lf 12215001142))) (node (node (node (lf 46731190542357) (lf 128655075131446) (lf 46731190542357) (lf 46731190542357)) (lf 106115691389089) (lf 69825364418639) (lf 3260685)) (node (node (lf 14832607389) (lf 131956428636256) (lf 14832607389) (lf 14832607389)) (lf 129207314800843) (lf 13282196226605860044872) (lf 3457353)) (node (lf 12819243183) (lf 102762974726248130400632900) (lf 140203907735759) (lf 3441021)) (node (lf 94905178124558541550665770) (lf 9150593986187843240136) (lf 8523833403) (lf 15436226662)))) (node (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 68723570810909) (lf 120960977551514) (lf 140203773386943)) (node (node (lf 118209782210711) (lf 119859653066816) (lf 118209782210711) (lf 118209782210711)) (lf 46734412128323) (lf 9371954918370892693662) (lf 3408159)) (node (lf 14966579351) (lf 8707854109071898132676) (lf 109412288176133265261609002) (lf 3359067)) (node (lf 11363716799950764785684) (lf 12617969311018801217558) (lf 1085498367919587504) (lf 16912449541))) (node (node (node (lf 9961593105864873607174) (lf 15435874344) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638576148511) (lf 123709890977949) (lf 8389533761)) (node (node (lf 7969714099905612644488) (lf 138551887888456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 98531217785703672605851654) (lf 1013431976446263456) (lf 3391797)) (node (lf 8264866511433774596240) (lf 14966972615) (lf 16980484331) (lf 3228009)) (node (lf 31339772813353) (lf 53332287332425) (lf 8121131061) (lf 15704342535))) (node (node (node (lf 1712273) (lf 16107044916) (lf 1712273) (lf 1712273)) (lf 105015911309487) (lf 9298167940976408625308) (lf 3350935)) (node (node (lf 981886983952629915) (lf 136353804124246) (lf 981886983952629915) (lf 981886983952629915)) (lf 8560226109437932765320) (lf 130857454854342) (lf 3244351)) (node (lf 1342104577880981547) (lf 8855378520966094717072) (lf 69826438324303) (lf 3375481)) (node (lf 66524816023593) (lf 119311441666201) (lf 13872496542763149099064) (lf 12886089792))) (node (node (node (lf 10470228117) (lf 139650191573046) (lf 10470228117) (lf 10470228117)) (lf 106115557105825) (lf 123710025195735) (lf 3211535)) (node (node (lf 4228128799) (lf 128658296356966) (lf 4228128799) (lf 4228128799)) (lf 1679437) (lf 136905372803303) (lf 3244363)) (node (lf 62126769446953) (lf 121510599237829) (lf 140203773485231) (lf 3408255)) (node (lf 105016045559963) (lf 1794139) (lf 2072701) (lf 16107315312)))) (node (node (node (node (lf 237585) (lf 136349643374616) (lf 237585) (lf 237585)) (lf 139101174472861) (lf 68725987057755) (lf 8523849825)) (node (node (lf 117659959279767) (lf 131954281152576) (lf 117659959279767) (lf 117659959279767)) (lf 13758963909) (lf 6510338137) (lf 3277089)) (node (lf 35736342749209) (lf 5302214727) (lf 130857723322570) (lf 3342685)) (node (lf 31339772698647) (lf 999917878962077846) (lf 1007733) (lf 10200743943))) (node (node (node (lf 1433759) (lf 16912449576) (lf 1433759) (lf 1433759)) (lf 69823216672815) (lf 139103053766861) (lf 8120967233)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 126457663258823) (lf 7181459523) (lf 3522869)) (node (lf 56628540203047) (lf 1712209) (lf 16175177933) (lf 3441003)) (node (lf 35737953558553) (lf 48933972287513) (lf 2089209) (lf 17046683655))) (node (node (node (lf 3422740499) (lf 102266795671606) (lf 3422740499) (lf 3422740499)) (lf 7084410014100092207262) (lf 69825498701915) (lf 3514795)) (node (node (lf 10537361557) (lf 126458467762266) (lf 10537361557) (lf 10537361557)) (lf 58829979623499) (lf 62129454243881) (lf 3490115)) (node (lf 3288719399) (lf 5704933395) (lf 110621361578709332299202606) (lf 3473785)) (node (lf 136902151184567) (lf 123709622493337) (lf 136904835801273) (lf 14228267092))) (node (node (node (lf 30238247673875) (lf 117660227125306) (lf 30238247673875) (lf 30238247673875)) (lf 869299194305052832) (lf 123710025162959) (lf 3326223)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 6241787981) (lf 16712016073) (lf 3342673)) (node (lf 131953275027600) (lf 120960776315076) (lf 9372022478413690945710) (lf 3211649)) (node (lf 104466222637210) (lf 52232909840411) (lf 114852565098911132447113276) (lf 16912621692))))))
set_option maxRecDepth 524288 in
private def p2307655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1443e585bd01361fec1d38395127e1c2c03280710cc61f0c3808757017a0dbc0d9829312ca136416d89fa813700e404d805300a2009c52781e114a301ec05e4a4f8072027a49fc3590b6a24fa526c9c50ead292e03887ca949316f45034a47810e0e52522c2d90fb5290e38080870cc61c2c1ca4a039406064a520c47b096928fe1ac836e9407271435a470f86b2015c02887730ef2198c32d87010e1e280a51ec35906e128ee4df87ee86f300a40138378947310d43034a37893212d21bcc37908a128d62a884cc923f247c2ff4a33810e28c60c381a6945f0ac42684a2d8aa2133a515c363126928a611481a6944f029c512c6c10eea1a22511c79d0f06011c034806f126528862f981870b610b161cb82c5014919363b3864c8cd719ac01b4a1f810e06a250ec181034d286e02a8053039a06ec4fc87d6943301b40c949a380e2268a50bc1cd0306081c4924a1583061f4a4b4c05700aa25a2334c6690049284e22c84b4942318c43fd4a0f844e07ea506c24b04fd282e27887ee941307443e34a0786b22816038837093f727ec3ed4a0387260dcc153829305ad24d632589349403186c40149ff85620e4a4fcc9f90f9d27f63b0898d06e127ee27687c693f3094414049f780aa014c31987d70bfe186c102820f100609fc12587d293eb01c40c949f382a6100c20080c3018e0b8c16f89328deb1d9437a49f193e227542a0899a93e3181c302844f136126d61a889b493df00b44b1c44912c527b6225802c93d7014c02b87e30fd60f4c25b49e98ad21fba4f0c9dd0a8627824f3c7f713cb18a440149e393ba15044f0c95b005a277e10f860693bb256c30149db839e276600a80a88e770cd4194859a87fb17fc3b486630e761d2428a83fd0b61275e1f484b693ab087c01649d388fe12ba4e8c59d02e21652377c7470ddd273e29284c6939b26143ac49cb827a13940a549c98eba1c3a4e3c939072527163ba870a938705dc0a749c18cf61d0c36c49bf8562133233fc7230caf00dc32b867e937b083c0f849bb862a00b24dcc7090d7e063a3b1c53f00591aa63b1814b0cc3198435449b78542131a4dac53f0b3926ce29e860493631504016491f923e1c124d7c46b0aae184a35bc76d0d6d25de0048976935b110c223802c935724c4351468d8e521a324d4c55109a91a463b28690934f0a841bf49a5854600b24d1c35906e51a9e35d814b0cbb197435349a18b621ad43ba8748933f181c4cec44d089e00b24cdc44d0c0526663b6876a932f184c4bf86b4932b24c435a49938cb21cb24c8c43108251afe33086be931f14f42ce498d8cbe1c1a4c5c19513131c1c4c3c7290d7926163b6870293070a844c0c44506fd25fe3ba877292fb1cac3ab42af855e13324bdc6ef0e8e1d7a350c7550d4106662de8194831f063c2d2819892f3198c3664977832a1e124bac65f0de125ce29b860492e30ad41c98327099925be309870f0eba1de2373c7550dcd25b62da85d692d70d8423282b5072525a62b4859a92cf0f4424084b692af255c35b49658b6e175a4afc183041e06424aec4bd06c616c24acc181036e04f40ca84d112831ad4395c7750e5524b6183895e85f30a1c17c82e505361bd43b286e08cef1dd439d41f78cee23b42f888dd12ba07dc496820103ef25044ae867711da17c446e84130cee23b44a089590bd623d40fb8618928319dc47685f111ba250406887eb12ba17944b288f2928319dc47685eb11ea1fac2f888dd128224ea4acc67711da17ac47a87eb12b21794479895d0c2e07ec10e8965805a258e2a1860292c31cac3ba86a292b3257433b88ed0bd623d42f888dd0fd625844ac8335081d25864ae867711da179447985f111ba1fac0fd821d005a103c4afc3090c05257633b88ed0bca23cc2f888dd0fd6256e21f84410059256612e825b0089255e3b6875892ab022c044894c92a7069426789518d8e253e3a38730929b04fc491c9230009252e03281949293021c0d349478366251609e81a4927f0e541b8893992721c2a49dc491091e011249cc6630e0119de49c82010fd624ec47a893f0cee148c28e8939127a23cc2f388dd05de01144a0c25b040524fe49d88f512720974101493d843a14ea49dc9390fd6178c479893d0402178c479821d127524f6290853b043a080249cc7eb127e038449c80d3125619dc47a85e3127623cc29d8520925714744958522927324fc07087eb11ba24f42f38938927f1fac4a280d301a207ec49f851d0a4614ec17788f3008a178c4a0494591ba179c47981fb127e250e29b851c9283096c47a493f82221fac0b980450aea0cd447a85210bc617b447988dd01a214ea49ec8dd0bce23cc2f688f50436226428e856311de18f42df88f092771fac2f688dd05da00b233bc5770aea0112335c6770c9f0094327866a927314ec47949378a8e133a49ac649000924ce00280250c921d9433449318eea1b02497c543005924b62f588f501a2034c3f5892d008a123c20782e9005924b62f588f504b607ea495c309005924a6068802c8a7714ec016492785de123c20749258b6e0642491c0370c9a1d9c33b49218cee00da48fc65b0edd24760e688609237246c46783c31151246e1d683b11159246648b8861039a210a48bc1bb0382211a48ac915122e22ec1d688be922f0ee41d388ce922b231c46b83a311e1) (ReplayFast.packedGroup 6 0x19241f487c30c02136452b85d68c03015c02a80530b3a2954300854504fe089c3098a4b0e1d19263ef83a108361f6c32487590eae1db43ba87030e160dbc1c9829305621fbc29e8a6189e2131a504ca090f9513de04e805700aa009c014896909ee136453087ff08aa18bc1ed87f70fb627a62cd84e113d129864c787f713ef13a43e349698366286c3e5477b813a009c01487ff08aa18cc1ef87d713f21f0a27bc09d06f21f9c1b083a1004e00a42eb87570eea1c2c1c984f708aa0f6c3bd87da89ef0d841d083790bae1d5c3ba870b0726106c22287df0ef61f6c1f48a570f850de62d985b50ffe11143ef409d87421f9c0298051004e00a43f5845108a60de404e84f7016a0f3c1f183e503661f8c3ed87fb06c2116c4b488030d9a27dc3ab87750e160e4c3bdc2b10b8e1fba27bc7eb14c21fec1f083cd0fb61f8c1b0845b0b7e200c2f689e709ee0e843f782b107261c4c394877b14c613ec52a4a639006015c02a8053007600f42a2857f0c2614cc31682270b3a1f5c2ef828089ef015c02a84f694c31f0c3f583a10cc6200c31f863b0fae1fdc4fc898f13ee1d5c3ba870b0b9617243e787e306c2116c52349f792ca1f2a4c7c05700aa13644c746638c4a1faa04ec663100602744b4c3e512d1027633188030bda117c03e83a100ae0154029803913ee1f8c04e8361072a1c4c394877b0c4a1fec31689e70fae077c1408283044e180430985450b3127de40183cd12d318943fd46cd89b2138427387ef12d21fda331c0390b96172404f465986c2291a24ac05500a609440ef82808137298c3ff8a61092a1f8c04d845908360154029802714ca1fec31985b30c6218bc3eb87eb0fee10c43f383610bce1b344fb86630e2e100c05f86590f9e094413f8203044519662f383610b66196453349f7836616cc02b80550eae1da43e589f70a4a167426c85d7076213f43ed4a678e9216c40c087ca8cb319644c9c5690ac61fbc25d87f28cb306cc2d9805700aa166c2cc84d90a4a13f43ed83b10bae1d6432c876b13ee1f2a366c5e708b2015c02a805305020a0c11386170496094410285990fa61f3c29281870bfe1da433186cd0e2e1d240f784010b62144c16e899294cb16fc5304a63892a026c01e8039087611142494a61892a026c01e8039092e10c424c44958b92200c24a87ff0c361cba52fc05300a202540f080ba892b026c01e80390876111424a4a598a8e27f625d84cc93cb060c1038190857706040c841e78a7a166204dc029004e026c0f38481091611420f3c1e705761fac4f289fd0fed13de27b898e93fb200c02b80550c4a27f43fd4a5580ae01542cd4a4589ee166a4fec4fb131d279615d89e50fd527ee29b85209327148c3f9493f80e206523b9c13d099d0aee04d82bb0e5f170c3fd46c5827a16c426789930e95196e3bc84a38eba1b1218ec75d0e5d0aee401809b08ee1f9c2f687df06b6128c0f384590836015c02a85b50f96189c3eb831d0f9e060415d87570cc61c5c3a48773080216c416e865b0fde188c49f84f10eb7188c3fb465b89761fcc29b86050a36086c2a287d30472184a15dc7df03ce200c04d84770fce0d6c2f687cb08b2128c31387d7063a1f3c0dd85b50c920ef43ed86230fee13f402b805500a200f401d82d90b3a166c15d85330afd192e27187c68c93015c02a85d709b2188c49f431d8b6a106c02b805500a60c7432487c3078201c41f7837109b21c0433187730c461fdc2ce859b0c02151413f82270c251926029805107e302540ee80ba87df16d41e0807113fa175a18ec05300a206cc0e987c3012a02ea0f3c09b0052009c22b847708a9026e01e80390136200c24b8499094610d44fd87ff0c361fea04dc029004e026c22b847b08a9026e3ef87e301361fac52c85bf0b960fbc1f880a10ff616d43e783a306b2116420d805300a21f2c0dd8a450eae1d6433186590e161c0c1ca8a3d00fa019405a87cf0f960b0c3fd85b507460d643ce8783008e1d5c3ac875b0cc6196432d870b0e061c9c1ca839306de28f402c808b050a01cc00286490c961a6437e81e704ca0484250863b05fa0c741a24a458c7e29543eb4a158e26197e39486c883b31c343b6874a81371f7c3f1841b00a60144251809b13f6197c3fd87d70b6a0e9c0ec8a150eb219643818a3d00ca02dc52587c2942b18cc50a87fe83b3014c02881b303b202ec3e14a1580ae01542eb84d90c7a24fe4c787f68cbf29643ef87e313f61fec1d385b50136116420d805500a600a40138a450f86297c23d89f908aa1f2c038893f147a021c38387cf0cbe094435e827f040a086c50a819294bf00f401c8803093210d452ec61b0ffd296e0e987ca94af0e9c2da8a5694b31f7c3f189fb0ff60e9c2da809b08b2106c01e80390052009c3f5849708ae18fc3eb8a450f8627e452a8a578eb2294e32c870314a527e602a80530366071c4fc4a5580ae015402985d709b218ec3fb859b0b3a185c300827e948b0e9c2da835900ae014c02880bb016e06cc03287cb0f8e28f438087030cc6196438587590726259415384d909da2912529ca4b147927ee04d87e30fbe116420d805300a2009c52989fa938f271c51e4a538f9616f41ac83a9149f01c451e87010cc61c2c52385c50f9d05de0bb814c93f71f0c03d80b6813701f43ef87e306b2116420d805700a6)) (q (ReplayFast.packedGroup 6 0x17a444043ad875a0f14409471791e2235c1d7881e8db71b7c268838f871e06a221ec43d0059001e02480068033012400c4007801a001a00cc00d0031009636d8024800b1b6c00240378e4200da37cc7210df119be3a1866e8cab1d0c32a46538e86194a328c7550ca11c4e3aa87368d0b1d5434246678eaa199a341c7650d0519f63ae867c8dbf1db43a546dd8eda1c62367c76d0d9d19ee3ba867a8dab1dd438b46b38dba1b52347c6dd0d1d0a46394829080c71ca403146af8e521c7234bc7290e2505b63a3816c8b631d4c2d846818ea216c233ec74d0b6119ee3a485b08ce71d3c2d842918dbe0a420c5c6b3031505b6357816c820f1a5c08340638d02018a01bc67d006d19be33d8036804b19cc012466d8cda009232ac66f0049001632a80048ca7194c00246518ca200121fec5e507f927ce2f989f29437152c5464955801e25524a6c0111299096612c820287df074c1f749a9897626a24afc1b314350be62dd895e811f003c0474179809a05e2090c04b0241048e0258122811b003c04641438022050a0a0c01102810ade00982b68537002c14d401780160be2003c007002d0d1e0278346868b013c1a24019800e006253ac05714e9297e1ec8a5e86ab015c1aa435780ae0d5a0bfc05502fd05f602a817c826b014c09a413780a604da559c30505e52ac61da8a46955f04cc25c4aad896a12bc09983f29557165c197859c8e831d1c3a046b98eba1ae2554c46711791cf63b6873c954f037413e4aa58a72146c18284c69547044c0fe4aa186c222ea29ac535005919d633a803685d70bac28d49fd856227f20b5c16b02d20692338c0250e4219c254fc467153b0d841c94a9b883e22f254cc597061e166a54bc181010e06e40d48a15073119363268004952b05840af81a48ecf081403281928dc71d9c3714a9384361812548c0df00f52a3e0438810951b15342a789c1806e27041214a8b840a249209bc10901ba04da543ca8709992a261b088bc950f16ac1cb4a8586a6166a541c29f098d24ae10181fb01c224aa1c8c39103512a060c3823903e129fe21d8a7d8c0e104c20780e1125a00b2527c5a50b46021c5278a7b810e0ecc1cb49ed889227b253cc02b044129de1d18a3e94eb0c3c1aa41bd837a061c11481a48e971d2c2d84953827a12ec4a94a738a7a180a538c0ef044129be0c1818110bd29b62df85c911ad2886179841483b328840ec8a468ceb1d9433a4a6b81d626c2533c5b103b20e4a343c037011a19ec3a1868694bb060c0c84a4b88a60e4a0adc5bf02b51dae4a881a482b7056c04e84350fd6279c387815b813a1ffc0ad84310e071fac30f85bf1005115e0c0894882b71ffc39785c10fde026c02b8053004e00a420d87df08ae0d6425b83a107d60f9c3e187db0562056c3fb87030eda1c341cb861d0ed6200a381c5b90e05288e10285fe8ed7021c3e784950c6e1f5a381c7031495056e3f783590562015c02a84fb0b3a166c29285310a8a1fcc25d815b0eda1cb426684e50f8d056e2f285b90e061dac39e836f06e217fc28b8299052a056c511470b8eea1c2c1cb47058eba1c12378c2a5098d197e32f86f08e5f1f8c39787e30b92200c5338a5c94d309140fd4a678fc61724401809d086a198a365c6dd0d95299614984c69497292c1b84a638c621ffa51dc5450a3927ae1c984cd08a7253c388437985820b6204ec09d0136015c029802700520de425b84528e6314743f943798e621fec1bc809d013628ec4f587f694130a9c1c947318e1e027404d805700a616fc25b857b93ce1faa1bcc37914121cc401d803d0af5282601d803d0a6e15ee2bd85c70af127ae02b8053096e1dee31d87ea8e6300f401482f10a410de604e809b00ae014c1bc856310061c3c3fd84b70cc51c3e29e805700aa1b0627d859c86f314f402b80550d8214f404e809b00ae0154029803b007a15fc25b859d0fd6136427d84fd0ff61f6c3e383c30f9607444b2875f0e8e1cc438785c90fc502763f3809b004e00a420d809d09360de43f189eb07920f441ea87fb0fbe11543ed877b0f85261e31e87d68e0f1c1c4c381928ef7296c1ad8a090fee139c3bd46c189e216721bcc3790ff602741ee87df0d8216f43e54a57810e06fc5238233149f28540d346c186f21fec04e83dd07d61f0c3ef87e706c20e8420d86c11006119c52787ca8d830de4324c5bf0ff513de498870086f31f9c04e809b004e00a420d837909ee119c23288030c921b0422a4a3389fa16720d1c1a309a51b0651986190b96171c3e787ef0d8225764c784db0fed1b064b4822707421e74023878314761fdc31e87d704961f4c2fa81870bae1d643ab876d0eea1d2c360895d14ab069c4aa81a49477015c02a81e694671f7c1b083a114660fa44b487db0d9a17542eb87590ebe1db43a387030e620dbc149870f0b8e28ea33cc679006d28ee01d803d0af214dc28184c694671f7c1b087c314121fdc4fb8a5b0ef5282652d898f0ef70fbc3e546498fce13dc2338803013a0de41d0809b00ae01541ed83df088a1f6c3e187ff0ef618bc31987f70fae19244f4c4d913d119262eb875f0eae1d1c3ba87310d82192430c870f8a8a15a44c98a3a8c93089c128824b0f9e28cc3e9460185620e5a27bc09d0fce0d8427b88030bda28241bc83a10836188c313861b0fee1f5c3ff84450fbe) (ReplayFast.packedGroup 6 0xea40388bab06e6081410387010c0a181c4478931125e038c0d38bb3844e07f232fc5c311b6171443b808715a62b0c0c085c111fe06cc401865f108222e409e81a90d8626145d889e116d20a8447488f511960d6c20e8a04976316f45d84ad395860a4c2e288770302170447f85c311b606cc48985bb15a6208c04381e50cbe210445c813d054206a446586c306b20ea4038898506e52b4e48985bb0b8a21dc0c085c111fe06cc5694bb18542232a5adc35907522d6a5d7c459095e23d25d6c5310a39197e2e188db0b8223fc1588ac30526171443b81810366078c4118841010e0ecc09e84e5002a06a432f82cc97570d641d480710e0e0dca5d4c35305b12e961a984b89587171443b81810b8223fc0d98ac312262e942dd8ad383c62104452813d0426064435a8931034a089c114888f03f6080c07082249587171443b81810b8223fc2ed85dd03662b4c420813d1752223c2638ac30c0e200c4b9895b0a7a267448388e91572243446584bb06b61b7c26f85470e5a133a561c13d0302200c10281910d6a24c449781a5043e2b0a5d4c5db098e200c5d4821d125d2ea64018607125e2e9e071820095a7200c2de8ad311952e962ee8823174a170c46d85c510ee021c0c085c111fe06cc4898ba70d6a24c40d4813d10812e9e2dd85c510ee06040d98194974b019403883851195055e0b28156974716b40c8410d821a04d25d0c5e903ee220a5cfc9310cf6069c0d284bd00fe020c4a64b9d8b7a083c2118b9b832626241b84b99821e02620b3c1a702ce06a25cbc36305520e5a5cac067030a064a4d2c383070a03bc4d24b93920e23fc49bc4bb126d2e4609980bc971f03ac03b4b8d8d6e0be24e9c34b13a52e2e1e383b311ad2e261498a60970f0a8c5304b85886a02744f64b8386a212e25c0c13303ba02f25bfc35b08052df64ab819296f70e9c5804b798d6a0be25bbc0710149029e053868f0e292bce0998af2811b0d64035836d01192bce0ee8af296eb263434049f5826612ca0e5c1cb13e92dce19483568cff10c41c144738cfe11ca198c33105792dc6225860696df12cc25c832d06ad2db634d812296d7056429b815b0c052da61f38b6113de112c4ef4b6780a6015c39784b496cb05644f088e08d5b0d6c3564b6385320b225b0cb6100a6015c04d84b887e304cc1ea83f096c3014c02b84b682f3004c007839682bf1994003414f829e052c0af817896bf12ec36f46ad8812100406380c3084224ca0acc973043e27ba02ec6ad00ba05625aec1d1039222825adc07106e52d661ed8431134d2d5e19882be96ab13342d5839282c7058c0b4814c96a713f44db408d811a0e525a8c13d0eb92d3e1548b44811f0164047416182c205325a6c94b07092d2e21d838294130d645044b49839e27d25a3c2a107092d161b18392968727143754b418b822cfe2e2886c967b0d641c9428f851e0ada59dc1cf14322c143274b3987c2269a59bc531098d2cd635c82f896670054166469f824219bc34f4343802600341a187aa9663037c03b415982b207d250cc183041a2862597c94f09a52cb611e823b12412b360c38acc96571f2c0224a9b884e2a6a07bc10101ee029a594c4fb10e12c9e2a888fa964b01940cb4b2386ca01741ca4b2186be01ac1b84b1f929e19ca192c32507252c76038819696371d6435b8a5c962b19d458a89209633215c2a58852962f08143034b158cd20a5c3264b1386ba0d7c3264b118a6e277229dcb070a762772587c35911b52c36452822910ed2c2e3838a3c96130124026814e85170a2c36f429786ba0a5c1b74a5f8f9e1f0c52f87e2960f11044ef4b05841629724adc95b0c0d2c0e1ae84bf0cf92c061ac839495ff0d6433e4afd8306083457dc07303252be6086827e94ff10ec303860314fe14dc2a1802d01c203ac20b838706662aca57bc4bd12452a2e5458972812b02540d84ae383a2060c571498b80e2262c5024af586ba0d7c49a4af3812a02e2502c3bb14092bc61b4865095df1fb43da866a95db01941c24aeb897e2ba61b386de95cf04ec49143cf879e0dfa572c1dd03612b8e105892495c304f43a14adf8da21c6c4f981ee95bb14dc3018605098e0c4456dc0ef08a12b6656c88bf074a22b256cc3a30756229a56bc537133a180a56ac2b113d52b4e263843d125d2b4627984ff115d2b3e0f185e0959b08e40d34acb8d722972564ca4710e12b1e11e823b0cd52b16063893286870d0c1674ac384522292560cab7089e113429d89d50c091f9e3f38044957f1b2c0d24abd83061b7a55dc6d50cee27cc28b4ab98bde17d44744ab78c06181c10f853a8dc30a6c49a86e0956b004c18f82b7000a1ba2546c6510ded28b6427845b10991dd61b0839483af1dd40eb81cd10491dd641581d1108d1db63b681c503a2210a3b6c8250376209a3b2c7650eda237423388ce8edb117c23188cc8ecb23d446d845b11d11d760c381a48eab23c420f88e48ea70cb419b82d88ea3021c1cc474f8e9e209c0ed88088e9f071c0e288048e9b14d428e474b8bd2179444342f586660bd23a4c33705811d1e2f385e511c11d0e25d8a2c8e6f08b411c88608e53151c28a4721807e125a38bc5e90bc6223a1d6c3ad0e2d0076028801c8e3b1fec0164719902a021c43443ad875a233c1da8816887b0e14076837e887310e421e43c58bce))) (q (q (ReplayFast.packedGroup 6 0xa43ff86cd0ff618bc3fb875b06d62d841c483f309fa1f0c01487ff0d9a1fec30d88030c661f5c4fc862f0fee0dac5b0875b07120fcc1618359075216e402b805500a62a142ce85450ac6264c29287f30bca011c25a841b013a0fdc2e587cf03b2005c3ac864b0bad005e4c2873d06de1454190801683b3179452381d90e1a1f4c4cc8a231419011e01487ff0d9a1fec31787f70c36200c02a836b16c21d6c1c483f30c661f5c54285630fe6179402b859d0a4a264c2a283590f860ea42dc879d00a6011c01d80390f0600f422c847b181a185c3f3827f040a17fc3b7876913921b5455d8a4716fe1f4c3e780bf04b11b365b0875b0f8600a43ff805700aa014c01d803d02b60f9c25a87db0d9a200c30e87f709f616742cd85c10a6215fa366c45906b20ea42dc8c0d0d9a1f3c3918a468d9b0d641d485b9092a1f5c31b87f70d9a1fbc4ff872394a61c32366c05700aa15a45224475837e16e4038821303022f3c36643278cae1c8c23a4325864e0c920eac4eb002a07544e1475b8fc61d6c5d887fa8eb700a43ff8b6714011b361198948805330543fd80291006304c29e875a80533044303895d16ce00e401d803d1822026c3f38361182a1fec02b8053096a11645b083a100520f7c1ed87c30fb6296c3668b2b12ca1d5c4e28a470b9e1f3a014cc130a7a1fdc60a87fb16ce304404d805700a612d45b083a10fbe00a41f487db12d21b342da8205007600e401e85d70eb21adc5958a5d0fa6086c4c3495d98262d9c01c803b007a304404d87e706c230543fd805700a612d422c8b610fde257429e85370fee1fcc25d854718161f6c1ed83e900531f7c01487ca982b16fc5b083dd0fbe0f4c3f1835907d61f0c1f38c1300ae014c60884b508b2200c3ed87e30e1e14dc3fb87f30a9230542e087ee982b137425d8c089827180c608c4350139303e21d809c981b00ec01c803d084e108c3f5847b0fcd302e1d88ad4941b01540298a0c97630f4c5b04b678fc612045b3455b813e02ea1c7c5af071d0e6639589c516aa0e4c1cc855b0b560d8c1b28bb096ab1cac4e28b5494930ea45244c0987662b521e6c3cd06fd293e18a8a4e95e30d9c5784c0793da181c301821d136130161ad83bd0dbe1d644b24c0382aa1462600c35307b612ba55dc5f115752e8e5a888a30c4e244a5a8c61b0c6622925a1cb4308252d162d08ba2962f27dc0d281a7027a021c40c4a4190ae211c320885093ef23445a8887e931f0a145a2471d8bae18ec4c787f68137015c0298a4080530dac01480270e3a300401e803900761f9c1b0809b12be0e842db838900ae01441f987c300e22c5c16b829306e626143ac89f6962f01c44af85b709b2175c3ac86b7162e063a600c03d007200ec3f3836108b2257c1d085b7054e0e4c34b876113ef27dc2eb41ff81de038c0ff4bff87c601da5fec30505e12fee222860297f31b7c5fbc7590bad2fd6072827e81f30e5c1918394814702141ca80f90145284e1ca8a1301452fce4e6837297e30f9c5eb4bef8b0a12d25f6c36108b60e4a5f5c08508d22c025f4c21700da063a5f3c36108ce0e525f2c34b0b292f8e1b0845b07292f861ac839697bf06241af86de92670a544994a13823a284a5eec41b095d2f6e2f28b5e97b30ea45234afb86b6108c1b84abf827a2afa503c17304c108462de821115f50ab623782ad07250b161ac83a900e216f45d581930d6a1af44e2868d05891c1e03883a90e0e281a521c35b0b7a0ea45038467148528960528a2503512a5e09e82b1152d2f5e28085e097ab155c33a4bd380b60322041c2410106069a5e8c0bf03f92f3e4ca819297230fac5c84bcd8d9606a25e2c35b17892f2e49881a89793034c1014bc7856229ea5e2c07117392f0e2a384bb0d892f062da8a3c85ff0bf417f8a3e96e704cc25984b507d22dca5dfc23303492a8e08c8aa2977b0ac400a84d900e20ea41ac86bb0d6a1af437789c5131a1a3416789ff06e2276c19f84590836047425a4bbb8d021a5c53d4bb985622962501c5bd06b20ea40388a03148d295e1d48a56976f14cc28d4bb189a202145734baf87460d64523893914092e4e25d89ea96870ccc20b4b1187920e0a569c53900592b0e09e84bd03520224328499f872e256e22984d08ecf140416d465f85620ecc00a8a7b16860b3a2edc2b3056a248a24ec5c111fe171443b85c311b6176c2ee81b3100606045618ad30cbe208c0f18841114a04f43b388cb06b216f424e88b9053e267c48384bb154a24bc29e890d09be2e4c39686df0be223a44ad85f3043a223a552c6050c06293e077802c933f2c4429b8add13da180a24ec8cb05260b0c15884e5093a134426984bb0a8a241c55282a4893b0e941ac872d0e6626144ba8697147e0b241c9841b067e12745d7476791fe21dc420813d0302200c53f88e906c21d9c56b82a1120e22e425d85f10562139436f872d09a11d9e09e8181100616845d888b90562139426887350d96267c0d2465f95a62b0c2e088ff0b8a21dc2e188db0bba06cc401865f114a1d9c2de8bb1119622e41588a4f133f08a4447899f169708745a54bb58d9616c25a5c99d005a0c4c3014767810e0a4c0c08803176a232c56b82a1120e22e425d82b107661d9c1b08a7f11d11d9e40183970e1a1adc36f85f111d2256c3b38b4a976b021c0c0880306b2) (ReplayFast.packedGroup 6 0x13b44b64b618ab22f5217fc2ff16c52d2e2a884bb0e612d262118406965701d401647fb88261fec2074b21888a181a57ec90911421904478410d897204342574afb8be617c44404aef8122046a575c56f00792b9e319889495af11145394ad38c06181c10f892e9583121c01e4abb843200b255bc21d00592ad63038603043a24ba552c2df0cd52a6e33d86b512492a1e08782029503219c0dd884c94ff0ac423388aa94fb0ac45334a4f91e210744724017802e293a535c017180d298e00b8b4a925f005c4974a5f802e2d9252dc01715a5295600b8ac082b3005c0ac4a53802e2a924d2c0171349294600b8a7c948b005c53f453b802e14ea4eec01713b928d600b8ab69463005c56b474d802e1d324cec01713391d8e00b87628a6b005c29a4a29802e29aa4d8c017136127c600b89f093c3005c4f049ef802e27ba4eac01713a9278e00b89e2805b005c016493d802e24f221cc0170871288e1b0845b13fd18061d88600942316ec03381929277005c49d4a0d8e5624c44c585ad0351282e435813d11d5281625984b7061a0d5a501ca030c5e18c44774a0391e218d44844a018c5e18cc44f49ad802e26b24fcc3ab13fd27b64f689130bce23a24f6c5e30bda239a4f4c90b0bc624324f3cba3121d273643c86271115270e00b86250c3621440ac885a9377005c29e8a831549264e00b82a1134e131c21e89ba931704f427284d0930f005c176802d086e033c20949698aa221524afc133096d2576203840101fe2f4a49fc9cd0bad24ae00b859506a227b44ea860892531c1451f401b802e006a401c239030e06b2030c06101911ffe36f87770c251fee00b82ed12511fde28083e705a91fce422818710851fbe18382f28fd706d451447e7836a072441347e3953622fc21188dc8fbf2c7c52c47db802e24aa3ebc3590746299c2d882b505661b2c52a47d383020d640438071075206e44a486c30d922614346869706e2106c50947cf979e2522356c5f50d591f2e26f8bc28f070d6c3c1470f83021c3a22bc1b908ad1f1e00b80df00591f0e2de8c04811b01c4046479d8b7a2ef22edc0130bb51e0e0c18b9c8ef716f44c5475b80222b9a398c4e118151cbe0c18bc48e0f16f438347238b7a2eaa38ec5bd175d1c3e0dc8a028d3f012c34f47038f1e2bba37cc5bd127d1b061d48bea8d4f14fc5c346638b7a2812324c5bd16910a361468ab48af717c457544f9897628d224ec4dd177112561d38bc0879b16e457d42bb8b7a2c820cec5bd15f9015e2f78a8080ab16fc24e404585260b5201ec017008900e63478708802f13e400b87fb0e1e16fc01e40278436181a00bc027002e1fac01c805700aa06742ce4027804e1f6c00b87eb09fa00e20f6c1870351056e11c875c80b316ec1098053836a0aea013c053004e067401e4027804e015c02a86c1007a014e2df80278f96005c3f587fb0b6e014c3ff80270c4a200a013c0170fd60f0c013829312d2056c02c860282b7005c3f5841b0e5e303c38e87df0eb2261453b4059802e1fac0ce803880a7014c3fd403d802e15ea01dc22503f5009e01380170fd6131c0ce87f70c7619244f34027804e1fec27d87f70986056c0f64027802e1fac01384f1007318ec3fb40278baa0b0c28180270fc61fbc15880170fd60eac26c84950f9e0f3440187c7038a04f40ce803b007200f459589650ebe253c268805909761cc224ac3cd0b96200a1e6c0170cc5009e01387f709f60e2439783cd002e1fac53187fa879b180c0cec53d09f101662a28993099d009e1c4872f09b2005c3f5803b007200f402c87fb09e60f343e38b2b033a125401386410fad009e3f7813d007a00ec01c8b2b0302066c01e803b00722cac3ef86170f86078c01346178b7a0054353893e892b005c3f585810f9e19043eb849513cd06760db819c89f3185c3ff4059802e1dea029c0170c621faa028c0710372064a013c02700f6014c028803900b213e405a4617802e1fac30b8a10871f0e3c52346cd979a1cd2325c4fb0bc1185e00b870289f30f6404f42e5845228c212cc181035107b600b87eb0c6a180c3ff41d9835226ac0a5419d839e297a04ec5330c05026e2dd82130302064a023c36108ce27fa014c2b1150d005e04e80170fbe00a43ff805700a600ec01c803d16c20e841ee83df07920f6c3fd87c30fc61f6c2d9861b0c6618bc40187d70fee27e402385d70eae271404d84b50fce11641b0819c813b005c3ef84310139067652385cb0f9d011e02b805513d1005e01487ff002e011c401861b16c20fac3fd418b8b7210ac14c836e80b3014c028802714a1011e00b80290ffe2d841f587fb008e18bc3fb4047808e282c023805900aa015c261859880b3005c5b083e90fb62d9c158804709b20fac3fd8359074200a43ff85b900ae014c0288545132627ac26684590e5a1ccc4a784b5130a1a5c3af841b072e175c1b8807d0366019405a404796ce005c5b083eb0ff60fa43ed8359074200a43ff85b900ae0154029859d0b3614942a285690ac6264c3f787f3056213842f289eb099a11643968733129e12d44c289990e7a2f6c34b875f083602741b785170a2a0e5c2eb83710bfe0fdc14c829503da0c84172805912be067437c818a802f0dac01487ff00aa1d6c1c48b610d9a1fec1f9862f0c361fdc40180170fde13e42b48a84802f)) (q (ReplayFast.packedGroup 6 0x206a683cc8d08f630c265cc57119713416068802c9a07243442088771a0306043e54cff91f2187447f4cfd88f612ba390c0430e41321664288ca99f7152c2694a979166235442b881d07662a5a67cccbf18422acc0208c5a99ef1e74107864899a715dc01e493795b222a449b88ba996f334c46c42bf857e0e7a0dec13d0379049e09381e89403280465b4cf588ee103a679c911120e23fc42088b910ee236c67684bb038a0ec466cc2b119b2175a65ec59305012e2e65e8b8b076a22a2678cc83111e2444483891311fe232c42088b9190e2c3c42e818303a22f6c3ac896c961b2c344474cef911a220c213887c986730cc4884b0f961e232a675c47d19d61042676c9110b66244a675c109096933a603a8b8699cf0bbc23c840e99cb2344523881899c71f2c4024ce191de18f444c4cdf993a235c46383a9103d327664e88bb076a204266ec5630c31336e5aa8756954f03845534cd98ebe253c4c54cd78562262a66ac86313fe21b24fcc8c1117622fc4fc88a697eb03ac5fa4c8398ba320c4874cd3919e109c45d4cd1956633242478618999f061c4394ccd8112176a665cccb193a175a665c1bb03a620224d1c8d91192216c4d1882099930cd45594cc790f208cc42f4cc5819e00b265fc40f197e105a661c8d911fa27fc45b47f394de1fca660c23910c932fe0898c5a997b204c1d8880e8adb15b465c4917922e06d44214cbb911a08e443a4cb982f616622a4ccb90a96152447b4cb991f215444804cb7921618f44514cb597320e7a2bec57d11e6243c31f88a29967236442d887508ae20822bec57d114218e4478457d8c6218cc44c440b8816146c19d857c995f32bc65888ef0c562262658c6290c5a227a657c8f5121a19044524cad9082217432488229957242431488f09953189c311889e994f10dc0164c6791920d6446c4c47988e319a652c8c711ae22d41d288c71116240c46b88fb10b20d6451f84bb03062dd25bec61b111e23fc411885d1172232c03881d316fa309a651c87f010e202a650c905116e236447e849d1215327e2db85b5109509be13784b6993b0f041d388129937231445f8641112532662da893f147d325e64b86379402242431b88a0992f228c487863d121508261078209108d2f0e0b98bc2992b3254479862d11453256310861f11312df60c18b7c9927241443a88fd15c220fa634c88f120e232c486884110ba23fc46d8877030631a2648cc91119216f442d4c918b7616e44254b4b8c36241446488d911fa22dc1ac8b4a991f0ec41d388a6990f321c4654c8d978a244c48786231215322e18282a493ef219c4fb88309913222c42c818303e1311e61b8c470c6e2292643c8b9074a236a642c9071172243446d88ff05620d6425d854713d5320e2da85b31191320644a88911136127444f4c7f8306081c0f8496992d2214a63ec90510ea216c46c88fd1042154422b865b0c2531ee43b81bb10b931e644e8551113531de482855111f931d61ac89ea926f0edc467491d827a24da0dac91d10e606d4450491d922e2472639c62511dd31c648688f50c762442637cc6f0bde17ac4434c6f911e17cc4834bc5978a244430e890898db1d2c44685f3120931ae0c38c6986b21f2a633c913121618ac4514a9791f220ec4598871103a2a5c46a4bc58c362f12631cc6318cb16cc2dd885898c7243c2db885a988f187461b4c35986a311a630c7170bde223262fc1730a3931762d985b9118d311e623891298b7037c06a4c3f89f630e661c8c3e98b318a442b4c57923622d446b83ab11e1312e62289111896244a517c8db11fe28bc45c4c5590a2187c42e49bd830626f2629c4bb099d3146462835911a9313e46184bb1181282e5058834989b21fc1ac887c989718c447a4c49891e1052623c5e30bd62412622cc47188a243a623c61b0c4a23ca4f3cb5113cd2c9e5938902988b187c4784c3f987e242a621c91311b2118c4794c41921a235423188ee987f244c31488f29727235448688f9120230f42a88b92987b23e415888b2987330e4486861f11dd30e630e8c38987723d446583a311b530e631a88f4986f2434310889e986b178c2f289069867235c23188f087770eec6198811075e22fa619c3a30752205a1ddc8cf11760eec4094c319406242c487863b11e50b4e169830b05492e7e06880eb04012bde5cf867b047e2bda617c94d03492a1e08a8a86821f043c04f4c2d91fa108c46f4c2b8056088a614c235046e24825b8c73d0e5927be5b889ee984f074c27085d6984b04ec2aa84ce8fbf12ec3ef4c23849a0a021c7c70d0d860e3a610cb431566105a60fcb43082e2acc1c34c1d8c7a18bc45289e11225306e2b2856700792d465a88c199142188448849d786a6275a609c3db1825305e2408618982b18bc43a4ac581862b12609c4f51325304631788d4981f034c01e4c0d8c6223f221ec41d0cc50e161c2843d00ed302e1e083bd101d301e452863f11e93016127824d00792fae3ac86b70df12f5600e83f097a70d5c25c4bcf93aa18225e2c62f12192f0e0b7859897830cec08c817300792ef62b5856d00792ee6452863d12192ec60be859a975f15a430c4bab8c6623f200cc66500312e8e00d82d8973b00b4151837e86570cac15e4b8787be26b41c1498788fa261a5b3c35914cd2d96074802c96c70c540ff802c92db) (ReplayFast.packedGroup 6 0x34ce2e489149a5b04c425a4bb98826316c1c3449184aa124430c458f8b1e2ee429a4cf596623082679c5af0df12af62f78abc8e3f01d433f442f804a1c7c2174a1d83762872678c433069a12ba654c6b700a52be608c8af89913060c33d4c1f81aa105260ec6cb035528a621d89b3013a180c4d88a2901c2307a607cabb048e09fa605c88303062142027c04f00921f8415882ce9773329c25a80dd08252df6076802c8ff714840fd82ed15751bf61238c0e869f10e43fd4317869e0c5a1a2c6fd06892cd609989d6964b086c3044b058212037409a4aef86a60f442574abf870e0f8c5984a3b981620441e388a6863b21ec1de887c80bb017418e8911183a2784486824f1a19130e1768bce863b01744f08d0d049e2ee4654424f8a7a35020d1c4bd0999017602e8c8c8133038c20c402987620ac40d1802880bb0264261805d1226223c27e88b90a6221746258183041e2444420885d03a21cc426c89250a3a1adc2c485670eb200f44b2847d07420f1c4f3895f1045017604c8c61098614c427e801d098a1364631805d11f6243c41e88b510b2222c1078c4b0306279c5828abf0ba2235c5be824f0d72272418e8b35039e207c0998a3b036600a403e8b250169093e39886d10ef2322405f851d0a8a16242b38613007a1164127812b0236264425b809107e52afe42c888b121e20f42988731044e184430785d111ae2df455f81b3039e207c099828104fa05ec111803d01c211f45774b7d87420e9469b88c6957f0ac45aa8b788caf195c37f8abe960b222c42c890f107a23ec439813d047206dc3ae89c3971a1b0a02ecc630132318426185310a0a13f426c8c4b13ce270c30d87970f7a1ff447e888d107e22dc0c181d116fa25943ac875f0eae1adc367894f12622c1463d85d111b228ec15889c516aa26fc01484d30c2211c423784bd027600dc02e875a98f721d465d894496fb0f1c1d883bd104223644648477086234b258dc1d103b6201a0b0c13b02c12afe16682cf05fa0d1a4a0c4710c251dae41481c510bd130e26284d9013213f4625876b0986244442088b910ba07444a08abf0eb225941d885d111b52afe488885d10820744489888f041e060c63186b7032601942e8838719e12506489885d111e083c45c891109b2279c625876b18c633cc23b8cf51a5a104c5ab882317320f1c1cf83c916f9130e63184c31282243c482883f116e216c0e88abf12ca0ec458d4abf91fa154445b875f129e27f458d49418c362afc47d8903107a22d442c888b06fe0f7c2a88183041e0e1c1e4881f00ca235c0e789fd1282064a3b5c76b189610c463d85d119e131ee6318c6d157e23f4487888d120a20fc45b885b1192060c25d81d1077a25b43ac86df06b22c6e2e888d8957f186c47d8903116a216444588c70aa2060c58d872d13fa2afa58dcbdb06b22afe2e888d68ed7318c6258431098624444478913108222e442e8c7b1196083c1de8b1b12d9130e3f984c30eda34cc30d873511fa20fc43a8cbb157d130e3f988fb120620f442c8873111606dc570813d04721daa04cc4c30131335e0c0884919ae20926a4c8b7056223626a3c56f0b312bae0698aeb0c3135160168d4385da148204cc9dd0131350621a86028133323404c87311a7600f406982030492279a69fc3590c0134f665384129a77159c28e4c5f98be07ea676c3d512bd303e124803c9697303c698473185de159428d42578a3a148419a8567130e00f204cc4fd098a136404c8459169623fc4838911108233b425d8c4b13ce11e423b847d007a33cc12b817b0e622c3c218837f070e0f7c69acb3104051cc647f88b911b60ac41d889ff0e621c4434b85450dde253c3b08599145e175c19f8145059d2b961228ae499b7091c68a4b4b9a6a026422c8c3509fa131426c8c631696336c47d883d116a243c481885911ae154425d82b113fa1cb435b873d189610c41bf838707420f7c03289eb1662207c2d78417039e064c16e85fb0a29336e26c84591696131469c861b11fa241441f88b710b623642a881d10562336c4b24d398742246c69bc43106fd2b561d28ad49a6b026423b8c4a813302646254d318872104a04cc099098a10c44c8837f070e0f7c5984d2f8aa227aa682c83511da2b844354099989613f465389e71a0a279c65384fd09b233d4696841301a62d5c2e88099073e0e846418d310eda175c3af894f1a6623fc4658841117221dc42e8d2f104534ce30d8c929a0b2ab41a8834b1a0a2882698c8fb118e20f445a885910e6207c0db8d2f830204f430b4d2d87aa27d2695c2e90059329e2198ca68427228410988589a53176450247378e6e2c32693c82f027a2192692cc5309a60ac44584d23810e206a690c4bb09a1347e47686411139347647f8841120e229443b888f123a25440de4c738c4631ca670cafd19c218fc68dc63b113d346649b888d116e23f446c88f310ea23241588463030e2d9a640cc811139345e46288d510e21c3c40e4d1582f609fa64acc95122623d431c88a49a270e941d4880e96972d2c48188fb116a231c46b84bb0aa231d2688c8c706b2235a50fc865143e2042687cbb9122232a6484862b11412ee66548bb89a1b301c48888a10c5a23c2603cc070c4e189444c4c7585620e9463a4d0b8eae27146614c8786b227fa642cc871909342643788d30e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x3566488da10b8a0352104c5311b45035604c85bf1b2e082406a889b0c4223fa104c8950c42236a06ac7f30de234f4548810f01aa11d443c8893101a224443088470412021c0dc82c481ab0fac00e80b7025e04a406a46f18a62261c37844758fe6369443e888f108a217c23a880a9b4b08246d28da70c4221da6d3c3591b4e06fc36186b717b6072c42a4da78c42208a6d2c6211195365e1f38d969b47131c64585209b4316fc64a4d9f87d62b3a6b7c187041e06e439141bf830e06fc6b74d9786a6329c2574bbb961e22e446d882310ee0ac45dd4d8f862a0c342ce4ceb98aa187c6758877108206dc6cb4cf79b1623f2675c20f18a9114e6218cc2813302642df8452987f23ac320889a88a7114c6b88c3e882b03840738a21082a0ca425a4c3f88a602644f084fb195d307e45385bd10912c1e51c8435160e2754496830f19d6307a5bacb7506dd114e04c85bf08a623f46c78cfe940b10e41bf4453813216fc229479d836e073c404445388a6170c04c4453813213142298d93187d114e04c84ff003a363c22988c9116e20fc48988d905620d6461c8c470b8a21d465d8a05027a30744104453813213fc00e8d8f1872367c2298a05188d114e3f984d919ee3684229820f0c3a232c3ce88da88a7223c43d854b08a528161f5813303c62814020855a9b43187442e4cf799ee215a6cfc5c501311e7665688b910821e744114cf791122354462883b116633dc40e4d9d90ba366e30e8856963f2c7c4df4d999216152c4894d979196236c38388229b2b15242a389069b2710c41ee837e9acb23b445684bb1ac93646257832906060d5a229c87f189a20a442f880b056204f453d845309a5261e01582ed0866261c60f4d8f89f602626c6c1cf0e45362e47f8d838c3e23aa67bc18319ed307653d80870386307438a4bbb830e2eea65ec6970d010456280801d03c604cc1f580bb096e156c08a8cbc9acb20d446788bf10d60ac41ac8d829983330443e4d5991b61544469496992d221722c4c8b10aa222e229dc8c30aa2232a093c88d116e20fc4518d6510e90266093809905a20c7621a85370c050b466a782d1121223c4320853b11410b466a785890a760c7204cc099192e30c4093805d1ab20b446adc33d0c3215dc6ad4d598132140a2c7c3a71189026602e81270ac6026469c858f0a3934e630c833d0af933661a98d60927f0e9c49f8494824f049c66c8d7113c2338268dc8830c7e21e266cc9dd024d312621d8a508b1318f431f88ee863b346c44c419f8a8610fc3014127989213f40cf805d024e31242e585c918da13642628d39063a35ac3b58c6318b616246064c5b91b218c4467476b90ea18c443545898b1218c466c89048b1320d43b588ec863b14d42c48c5a833f312427e812709b201742e485cb190635643188c6d063a23b444188eb119e067c4354d5998da223446c88fd120a352c43a8cd9907e1dae25d81c50db6175a18ec05d024e31242e48633063a356444d431d824e18cc02e8c490b920c746ac889c863b320c02e81270b96172426c84bb1b1621fc414876b10f60c7466c885e9b17049c3198c8300ba172c2e48c6d09b2362c44a819f10c1362e02e8c490b9235620cfc4bb030e362c1ac83a70ce619ec5ed894f0eae1c342eb81c5033e20b26c5c82f114e071436d83b10bad35ae44686311105303660688ea8a6b14d430c4c6b86a210cc556419f8562067c3004c49824e31b402e84d9186235ac2e485cb190635fc6c28d89189218bc46c88c910ea31ac41f4c4991aa21c462488c510760e9c0e285d69b132224317888c9b0b240431789049adb35b42484d7f91f218bc47e4d4d833e175a093cc6d11f6240c25d8d7f1b0a20f402e85c911ae23ec44584d9098a13f445a8d4d0a8a162c2b885890ade26fc01e8c5b0b961cb42be88730d6e09540c38c6310b2049c0db81909b0f06dc42c4d85907a01742e488d711f612ec4638c8306b201742e488d711f6222c27e88b50562172c4398d83830e360658f898a9aff240c47d888b18da017461889090b9621cc0c38d6b118e320c2e488d706b235f63e5883c9ad7017426285351ad635b430c4d7b810e070c0d44a8d85762a326bcc6d103e12bfe57f88d69aef20dc41c84bb105e20c441c882506b232226bac8f91ae7227c43881bd107535c621a8a509adf08a44a4466390d621944218663101135b6020803f0af135ae2188bb88a6b10c429a4d5b930e00f2168c57505de329c1684987994e261c2074d5185de148a6a6cd510c312afe4d38abf08251ca625d87289893235448088711ab620ea258cc511a9a21c219ec25304aa00f2168c34900820cf46248c1f05a203742584d69911a232446c887506b2061c33d4d678ae2094c30c4d65856206f44a8898a9ac7088c13e49dd8a7a27726b0cca71abf104c25a8d5d8212037406a4127840a00f413f812704f5316e2188991070e12d40848c5a9ab712ec36d4d59994e2ab42078d5786a20d2c17947ef88261fbc20c4d559182349c50f4d538ac62eb26a8c4390a6b104c1c3811118b502b605680b10501067e0cf84d081330bbc29a8099124d353e29989dc8a6b14d43984c898be632226a6c1870dbd1b6e3ab89310ebe253c3ac81c5027a061c36d4d4b91920e9c46c404f8fda013c3ec4d4189a2068433d4d378082010c2b7825f0c31) (ReplayFast.packedGroup 6 0x258c00c8d1d122e235c46388fb121e191c64689090b7a222c0c183590bd21b7c386867b0d6a083c24d87bb0ff20fdc30585cb10e6014440f8133194e12cc1d083e9116a310426e8d1a8c8f006446385bd1116060c46b83590bd219ec35a820f1a3a245c04c864718d72c7440f8a21966a0822323c9171a3a006446385bd1116060c46b83590bd21b7c38685b10d6619ec35a88fb0c8e24446528d19103e04cc59a84b5116a31ac1a58c410c2226f405f8a209a33083c0c18b1d8b7a2c72652cca7122d191e48b8d1d0b02006446385bd1116060c46b83590bd219cc4a7867b0d6a1c041078265093623ec3dd87950c16172c4398051103e346459a841b116a32941d282950c8e0aec326877e9a33172c43988d71a3222d4158898b107901462de80509a3b245c6b88d1c9adf0fa409484b29a3b006447d8d1d0976240c4f38d659aa6325a6a7c29f005934e62b1851c9a3b006444588d7118e16f40c1890f0bd20d6433d86b51142081c4f385cb00a621ca68dc6df0e1a0ac41cb81030ce6253c4b88b1f09a205a41934d1986a60fa467e4917803223ec68c89171a3627846184d1b93c612ec48187311896158c69c4d198032231c445891711ae278468c44298b7a01cc21483709a33060c1ac85bd121e312c2f4867b0b961ad443982f919f306dc41e4ce580e60dc2014c4e100511f4e2de87d2927f16d449f4cd796c62a4a4ddc4fd1375247626f891c96b716f45ad4c278b6e309a5a4c35b16912e2e2c08b8a92c727bc4b189d4985f069c0458089185d2b7e2f88ade8db7138c36d4b0b8b7a2c2a665c5ad19ad268e64889a2993316f466542ff874a0bfa30bc1cf0c2d045608a8d9e990f0e9c64c4a5786b2295a506c13d1419197e272865e839716f40e54c61867a28021bec37d19f125b61de896c984b12ec6124c27878e309a5a4c5e7169128460c28a108fd706043f54add94622b7238fc3df0e3d31061d28c86971713246ca49bd8bd226f221ec35b08792bce1ea8af294470eac51147f786a61fda39bc1eb0e6d2bf623d8d70887710ec1bf4a178baa2e2a4fbc60b18c1245e48b801915f9245e6208d4f0032245c4fb49e58aaa04fc62949178032339448b88f111d6233c44c88ed10a2302c2da83590be612ec2d886bf142d245e00c891513ca228444d8847113a22542da81830be612ec1ac86df0eb2343467585d70b96245a675c4e31055279631f80191a1a006442c85cb036a23ec48184bb10b216f446b835919121ad44f24ce58032231c45f863f1125310600c857c93ef346c44547318a621cc200cc0191ae227da5eec8ff1a3a137c4204b078b7a2af2564c3bb18a2235440e8c4115912a3e672886c882b10d451c8603160e29e420a822093ef16fc4fb801913c232ba515c19319121ad24fbc9dd0031273e54788ba8033170c00c47cf92a2134a1b2c36509ca137441d43659166137c41642c586ca28aa022c2a70089035618884c68033171464880d501320fdc3f989cf0936367c00c888d0f2e1ff446488d910b621d441083a90372021c2df891319762b343e786c3041608344c28a4913460c04217401980320b1446a85bf0c3a236a162c0190b7e2f746758d9d0132367c68c87f3041e27dc1078d9f10ee35944118293075201c40dc8087098e2c2c1628a5b083622e409883e7096534664658cef8c3a23125eec5bf00322f74675c88f18d318744444bdd8b7e1c5c00c80991b3e270c6348d9b0132367c3f9820f13ef18744388bdd1039270e4e188ca803302646cf87f30b7e2c5c00c88bb10fe219c42688db102608e410780710372064c35a893113ed2c5e6cf853104121cc4378c3e706a6020e1608ba2803302642df8d9f0fe61bc458b87d1110a21f43d38c4d108a217c443880b17b60ea403881b9010e1a2c361870d014a020c0b38259072e03e433a813d0562006258bc0991b3e16fc37887f313862c5c429886d1032083c5eec2390f9d2c5e04c8d9f0b7e1bc44e183590e2e1fcc58b884310aa201c11c8bdb0752021c361870d034e0e5c0d982b10bc20f9c4244b1786b202646cf820f162e20244378071097616c435f8196962f083c1ac80991b3e08e43e7881b09762f6c361872d162e0f9c40782b11316201258bc5e103662c5c40247cf80e206e43e749c390962194660881108ae06e44e146f18e2e1fcc44788cb10ba21dc3788823041e0f9c1a981b917ba1c1a4e7c9cf19d531f63e5883e939f273c46c88c911e60e8c43a885b1922035404c85bf1226310c6308cbb18fa14c410484c718760a4c41089a309ee115a63eccbb11fa32444828c7d097630ec68c49cf939e33ae2df8c38939f035404c85bf0ef6273c6c54cb78c3e23fa3bdc7f30a62131c1498209187632dc405887d110633bc626884510be06e43bd4cb78fe635bc65b8ceb119d35be62a8d651b42187c4358d6f102d368630f88be9acb232c42e88771ade208a61dc3ed159d273e2df89cf11062eee30f888e939f16fc4e788cf0c3e236a4e7c09901aa1fcc2df87171922049c1ac89cf17762b3c1f6861f1ac92eee648861f18aa21ac476881704722f6c3618456939f23d461d885d120e109c10784bb16ea19ec1498769139e17fa093c8bf0c3e232a06ac4750b8a368406a88d911fa02646cb8209120a12ec09346f191fe241c25d8bba81ab035423ac5bf188d)) (q (ReplayFast.packedGroup 6 0x240c52f8d0702f614c42b38596811b11ec48885ef00ba060c46b85bd11f62bfc39f876f12c611ec488847d08f200f422c890f1a0e083c2de8359157a1c3462088b5030617bc33d86b50eee1fe43ca817b06a62a142ce85450ace149430989030bfe145c11c823d085610b40a9866d0d0a02340cb442983be0b4c205847b122222844f3824f0c562422205c1df11f60b4c21484bb1206169c3bd89110e42311429b89e30a42102c261477b93c21a7e6a98c308b4f077c47d84290976240c1698d0d127615dc4a1857c8853077c48a88f11116231c16985a70852244462289e30c522422214c9e112760574132818311ae0d642de88fb0f761164487820f0bd2109c57f868114ce341c393876f131a1a5c15a85ff0852292458085cb0a4a21cc65c808b067e1a7c25045a783be23c444582d31142343431c893b121e169c2f989030aee250a2d3c1df11e2231c46b888b05a623ec68684590b9622840c185bd0f761fe43ca8873036a08a43eb41df85a61dec23d81df0b4e221444784bb110e0c74446899718d2270e27d8b16932f221c18e888d128f223c31088788b4f11ec23c847d08b2270c4f085a711fa083c67f88d11182116403d88190e1e2cfa2d3c9e10b5a169c25d8947195a31ec6848d1711b2366445b8c4113921de44cb4d17841e18746ac88b318821c3435b801d1076192440e813303c6368a684c07b0b8a13ec1048d0898f70f9c37884ff0b8a367c2f081b31a2e32ec6cc883f0c26196c63d4d17841e187468b4cad93c2251c46d8913041e367445c8c410e1a1adc6ce85ad168a007465681b30266368e1f585c50ab536761f384ff19ed270e23d89c3086a180c4ee8d9d11f223fc6d0c62b1135367625d8d9d0a6e2404315889c9b3b14dc48349c388f6270c47f889b0c4223f24e1c47b0976270c6238da109f608246ce4da1920e13ec10449c388f611e423e8c470976270c4fb85311b3b2414310889c93ef274401e49c3807a241c29889d083bf0b4c3bd847b08f211f40ef88ff1386368c46088d106b216f444288ff0bde060c33d86b5041e33fc03d88190c9220da4e1c89b0c5618846ce88f883bf0b4c3bd847b08f211f422c81df10fe223c4e189e110fa16f443f89f71b4221ec15883a516ce17143f94da1911a1bc463449c3911e21f443c8d73086a181c11080e71b4221ec6208711129e2774444854b1385368644789370c5622226b9c8790c4222320efc2d30ef611ec22c81df13c210d430189dd1b4236946b98b0f06b2314431588949b4b14dc6374d739b4216f40c185b10dbe1b2c3bb8da70b8a1cdc6d28d7283cb17842e281e49b4f229442085c5037a21da6d2c54b0c25368644988cb0c5623124e1c4dd137d24de1f38ba483bf060c169877b08f611e423e8459192224dc4a381df11b2244c1ac85ef0d021b7c34b8777188222dc3788d99132f184c2e28cba8de301ec28086f083bf11f423c847b08b224dc4a38c91030617a44cb8d5906b21a0434b8c4103be270c45941df8bd2060c10783e709fe367c0ef85e09ab3236c30e88d49387187445c41df83be345c30e89c2932f24dc4a38c9100f613ec2f4820f03061bc461f88db1026171458b88671ab208e44cb8050987f0d64689868114ce1a5c1588b01101e1714043886293872c3c4d08cac80f704cc0f183eb17ae00742ad80bd007a01ec0bd824d17e9251e45d88cb1192187446285c509f6367c4e14937992224dc4a388db175b225431088d8928f0d6462389471146244c2f7822d157a1ddc3098545175a31da4a3c3590306083c2f486810cf616c434b86b50d96310461f83eb1b42188427d85c50bc220ac39b894710c1368645c8d8b8a0233de02a85e0987f30fc310880d0e1e17144304c3f914a072c41149d18a020d4c4e849379126232c31088c88ef70b4c49b877b19ee27844ee8c3e99ef1dec2df8cf68ef716fc5b989e10ef6220c447861f11191dee2d585bf16e612ec61c845913c636846d28bd70ef6362a6d2c9e309f6082448289070c3e23b23bdc9e30776171427d8d090ef6244c41088751976291c50a84569a1324141078d089b43278c6354a758b3629d42cb4937926e23ac6d085bf11fe369430f88fc9b4b278c31488f89b47278447e4da1913623ac31c8d9d187f30fc47c4d9d93ba23f249bc2d3126e2dca68cc629111d24de2df89371777278461c493793c624dc4468883144316fc5dd493793c6324422c8d191b3a16fc5eb89371b16060c6d08913144222da6d0c359030617a453382b11172187c4564bd783c60fb45eb4d9d93c623242df81269a33278c22c85bf18d6171468c4d959492208a68cc3bb192234646c5c8db1a3b233c68dc61f11b1346668c881711e621ac107870e9a33060c68c87970ffa1ef44898821197621d42f781b90fad34661ac81830bd21b7c30f870d194b208c523887698d7049c4644b7396e616fc6574b738b7e277464a4a21856217bc5b349178bc206cc17c464786c60acc53342d387ee026400c88fb1116060c48b8d1d0c8e12ec4818a5f121e083c5108c8d0b9621cc6358133194e12cc25a82d3098e14e45b9840e98d7235c4638359103e337c028808703721ad449889c504b2132c1cb4a218976240c463853118d61af44c68a2111ae207c5328b5a98d7240c44583f714be243c107818318d6231a323cd1d122e) (ReplayFast.packedGroup 6 0xd3e056834f01610d5625e8646822303ac01640b18b9202b462485c70b7e02c4218840f05ba0d541fa8111116a240c47d890f11ae0df448443f58862103c4c883f5013214d21facd671322092c5754111815a02c421883550e76172c4c880bf1892171c2df83f51afe361425d8d8918c61fcc4fa862f11aa1fd43c988b3103a21c442b8c3d09c2071c613820f0eb21d7c35b86cf17b6253c50889bd06c613342688237022127d645b885b194220844a7875f184d0d5605680b10862103c62485bf06aa325a136cbab113502c6056826d0872171c0568099189216fc2be85cb1862103c058841284db31242df857d04da30c229ac5351992357c5dc8351198914d6218840f0a6a18642ad8ab28e770f7c4fa448b89b6138445943f58862103c125861919a20cd42bc837f070e05c41ef89f686fb12ec2f285470a4e2dc424e43559aae26442188cfd096a0f7c582426d9ace092c30c856f169504462a9894c8163043c058837d1566334439d838304da09c41fa801d016902c60568413016204445dc40b19452104c6ae8bb9070e0dfc0678b310162358a056c4391276287c514847b0b7e15f4056848f0ae229d40bd825306aa13143b18bf5070d02b649d8a1f145211ec2df857d091e122c53a84c5049616fc0bd838706fe02b41fa4a758ae205ec53a4a6390a6083c47e4a1f8b7e29146834a0794c6181a502c4c514090d5653a8599098a0d541c38303197d27de5fa80768ff71b3415885ab14f51b36158813d0386021c366898a8bb309745e4458991b6217443b84571045114e059801a881b367c1f38ba284df287c45d42619196365446d42478b8200ee2df803a833f2aec13e410b8b1222ba01dc5c30033114c2ea801908a6042c01d819f048e09241f384c30ff6091c124826f069200f2041c3e71b3e020a0cfc453021600ec1f384ff1b3e006c0cf847906f20d343f8419f87ce33c43f8410b88a600ec1f3819f0a020d4c2e2840d04c211f408584b6881b114c01d819f1b2e11e423e89f70ec6329c06885d9126d0986503840d04c10826430862b10e1077e1ac8bd88077114c2ea80190076077c1048249048e114c27d803d08f231ac2adc34b08f2166c1388ca7096908260ef803b041205ec22984fb136a1fc2104c1df0ab6114c27d82090afe11e4635c335194e103a2adc1df0076114c27d8d9f0ab629061a887f1957607ea2adc5950a7e1d8c6538abb0262034403c80f080ab015442e440d82de166a01dc453081a11f423c85c503be13ec104803d0076281c0b7859b136a165c252876301a20bcc20b403b94d600ec10144ab9196236c43b885d0e1e208a206c5c503be114c20684ab00860d2c130855b194e12d458281350bb3039c0fe44ab88a6077c20685c50ab613ec535803d03ca34f40688763098e089464581fb081e12ac5e1455b803a13ec53583eb1a7a03440878a910ec602dc2638225191607ec2078a0704c205bc256859a881b114c0698d3c83bf114c2ea840d0033077c00c8844881b114c6538453033e009c2ec847d0b8a1164206855b18d61fc430e8a968ff711e401e455b83c604cc1f5801d0ab501ee0f1813300f510360cf85d914822aec3fd840d0401067e2298ca7033d31ae47f88b918d3243426e8c8498871ad4029419f988e067c30345d988a6329c209840f01a2322c18485d91b210c262638309005930fe0f1813307d602e25b8cb710a2930ee4838d0310b92eee25d8b1e8fe3324443a885b030230d447e89131216241463b84bb0fe101460c080508fe3236446488b706b2137458f403b81a200ea229c5c308a519ae3c887b70fe219aa5b9c85b10ea060442d8875104206e437c4b3f861a05f62ce859502e205f258bc4e515c1297e6ba8888945f0d9447c883709d622ba3fdc52114be105a229c5bf08a6233c46d8b7313c2346a398c24b0d0b335c01344538b7e2dcc58b89e10baa0b4c3988c6b0b8a13ec648835908a623ac42888f511da23cc41a8a0b10d606045ed81b70d861cb412c8d05010e139440b8c3b1159114e2e28c910746114c65b8c910b8a0e8c229835909f61a1462a861f0302241c42084bb17b606dc09e86c30e5a09640438823187622e42728a2e8d0b171430f887688a70d6461a88fd10b6310c4828875030212ec340869708a62f6434247318e6214c469d803d04921fea58bc5bf16032eec5b94a5f81a2296a520c5391a85271e1ac89c6947314fc541442989fe10a24e1c5751aa1068e15981a2932f22c427288388ef713ec59b41c9905e07244328d2703022efa0cfc19f156d1c86009800f0022267a378c5770fb5130e1f384ff0bc108b60458ccc80f70fac2ad4019845a006423d885d0bde278442d8d9b045a2784648884b109a214c00c847908fa11642e2807b0de2270c3f98855097630fa116c22d10890c762f485ef122508b6423801908f6217411685ef10a611643908435049e0c743018a390986215c42a8525125e184c07087770e7a1ca416e84168e43211c310885a898721744b4809d16310b4e0468859011a130c169468597ae208231ac72d1315169e314885c8987130c42b885113c218d442d44c393c6216c2df8c5488530fb42f042d3811a0b4c520440b948e28540df42d393ba2144423863910b502361fb82d303be231c47d888b081611f423c847b007a0174214808d0976))) (q (q (ReplayFast.packedGroup 6 0x21c425d84b10eb22d2c05688c5074e26f42eb42d385a202c423d8171027e172c69b863682e3172409f82d1015a31740b882d311a6172c4378491038a20e2248c03d0162221c2e5848f0b8e23dc24885790a8a21bc0c380ad11860e9c23d8839027a138c2eb875f0eae253c4988d2503522cd4691448f8c662272169c0ad027e31740b880b108f61d2c2e585c705a622ec01e88d110ce225425d8d6d09221514540883109c61dcc4a7875f0bae25b464e8b3511510b4e16880b108f6171c0b8874b0b9604fc2fb80ad18ba00f4169877d04aa04ac24885d9091e1ca41d380b108f61fb42eb84e309c2336441647ed86b21d643f98bda891f172c2e3886d145205c42e385d905a204fc01e85f705a6123c058847b106e25b466c88ae891f0b442e3888502e21d2c2e5886d030e17641ac80ad016211ec09f8c5d007a17dc169877d01e631b43ac8757130a1adc36f8931138a12fc41b8885030e1ed43f6878f074e0d642fb8853091e0144571819d10322d1459a818b115d17660b882d1015a02c423d813f18ba1d2c2e585c7007a17dc169877d18da21f44328c4f118224642ec88a3038a20ba451cc5d1146175a48cc0ad13ed228e4328c5d16b11df605685cb0bee09b443c889310c20d641d3818717b61d6448c8ceb0bad1ca60d982810b1a35822eccc9d07622cd445342d18e9604fc31780b108f6176439482d1113d17660b885d900791d2e319813e8e5302c423d834b194e12d4207841301ba34aa34fc52d0a5e19b2323c50d03dd191646183a711a504fe2e482c5120a05c4058847b0b8e23f412d809918da04fc02086450ade172c30c855b04bd191644680ad119223641ac8c831216172c43a818718f904fe162825b111a31b40b880ad1906171c058847b120a23f425d88c911b20d646a587bd0f2e1ff424d860b007a03cc2e588751ad2061c3ab86df0d861c3439682d30b02191c451864509221df42a28aeb027d191e0e081bf0bae2084270812913ae22da169cd6d192d096e0b880b10bb200f465380b108f6096a168c24b18d6186212dc40f157e104a0b8c0b108f602b42e385c902e2240c16889090ae2186412d808c85a30b1448785e5015a320c46385c911ae0d642e388fb0b9621cc2c08527192e094c04684bb016211ec0fd8abb08662164207818105ba19f439f872882e302c423d85cb0b8e172405682d1013205c42fb8c5d0c5e18cc16986470ae2359c30c889d10f22184449889502de12ec0c383a706b2166c5ed83530e1a1cb43ac889109c20ac46a68d3e8c8f02c423d85c702e217dc31782d305a21d2c0568c5d0b9617244448d8510e231440c384bb0cf61ad44448187099a215c0dd892485a723e46b3826c82e302c423d85c705a202642e585c9015a05c416986470ae2359c57e861918da21d46a58905114605bc25d81c10b360d4c45b84e1190635a43ab85d68c8f02c423d8d7112150b4e0588afd11f905c616880b108f6172c2e385c9008602b42c0863d1ae236144518c831afe318463688751a9612ec26d86191ad205c43ab85d70366071c140813310410b46058847b0b96171c2e480ad04b61864162857103f6325c6418d7f1b0a081455d84bb0866103c18184af155a0fa4168862f0bca21c46288857030206ec54d42d19192242c42d8b7309b6255c64c42c595fa02c2046c08d10b102c62df80b10d3e0b44058c5c90b7e172c4ee85c7015a34cc05882c505a630343b58d6b1756320c3238ba30c620d64482885b097606ec64487571381191e45f88f311da21441ac84bb037632245bc42c5927615f4618824b0c3215bc16240b193ba15f461885711ace11640ae8bab0b8e02b46418d330c1602c4169876b181a191c5d186310ffa1e5c42d822d0376270657585d68c8f22fc3c687e910a208b40dd85d709c620d2058c15d175615f41328c83186202c45d18359138213f4323890310e623ec4878859116a179425d818114f9191e318876d0c8d27060bd8a990b2e2aec6078763040204b409b464789b213f468585d6816307ac47588bf11e21e343d987e903ee21ac476885109760d640c081bb14ce1a042d88647056a1a5c36580b1185e022c4e04bab98b6235a5d1c8c70c6223224eec0ad13ba171c01d49dd93c227746704a758d2e0e5a3f7c6cf18fd0b1601e80d30fdd06b65248844827f061c0d182c514ea24d409f8235011206b25b8c13d02992d6636d882e969706ec42b4b458cda19a43288a750112059a582c9350ca219a434981530416032c0f94aeb89c620fa55fc0d11a552ace009800f17c21eba53ac675126a022407c4a6390fa0ee44414a29838a20da50fc1c51069284647584db11dd08b63ab89c5045a2cf24fbc4e3105d08b61168b7a93eb039c11149bd89c620ea4c3c18714cd139e3ac86df0d6e2d12245c48b115e139c47c492791d622fc4568c41119d02c645f8b7b119d02b60568d53016102ae13f80ab04f514d63b18b52815b14d45ac80ac8a6b02c42df8c3114aa33820dac1b512322162058c0ad054202c40568439157d02c621c80b0899b242c42b820f1111123e5318884816302b41508387134e0f8c5988417091e02b405882f287eb16dc0ca434f80360b5a058c02b053a0dfc5ff8386815b02c46a9834f015a02c41fa89870862249c1ab8d5e87eb02c42df82d118610df62098b31070d) (ReplayFast.packedGroup 6 0x1b344264c6d8b5e16ac1b088ab1066205443486cd11bd31ae433836110d1317646d836111d1308e66088ca983f08e44a44c19808200fc2bf4c1184aa09fa5ffc88f0306217257dcafb110e17d4470413f827e232a59fc5c110a606045a04b1991a2119c46f4adb82660a0a51cc4fd147129c60bd82530501169e3b685a703ae1db42e588410c36258c41f4a2d82f6308a2d3c8350c4a172c420441582660fa425c41c9839216f42da841510b1167e0fa8bfd080d10562e185bf039216f420a88510b4e167a231c84d145a118c046885c882b16fc6488ac1043a07242de884d10ba10540e485bd0b462134538880707522094648821d108a217456d8a47810e070c5238a151599105622c8467082a213a538c1c90b7a29c44124adb8b8a210a560cbff183129c60e485bd14e216fc42e4a718b3e07242de884d14e2307c27585810b421704429803b16322b544274a71839216f427f85bf10ba07242de859f0c5618a44238d9f10a1247608c82d28b3f07242de88570b3e324232dc60315b618122cfc1c90b7a16d442c80d589f614f430186050b3e03544ea459f8a7a181430184fb0a762cfc55b453b8a7a29c430141c9993e0722137c4851581072646385c1118e09bc29d88bf039223142df8629119514ee4b18c9084df231c0e488c5105e230460888c3112609bc432891d0e6a1b2c0de887d19360874648426f8b8a231a0e4cc9118ba17140e488c11a4e21942e188bb105e00ec45e8c110b4a212c27d853d036e33dc2df8acf152609bc660853a8393224c2e188bb18ba00ec45e88c11822219442584fb19ee16fc0e482330a77196c2cf88cb0a7631a6233861298bb170c2d08c11118600ec45e83a1117620bc4608c5d114e13942d182b115d616fc4654c5d93763242608cc111921313613e8283189305bc0bf4c119822306629b89730c0603bc0164c1199222ffe49689fa97fb1abc3694a7594ea1a0255cc59506962ff428f43a38746258c47a44ab8b8a367c25543a397fe087c1d189e189fe0fd21d1cbff10ba16f44f0821b111e2ae44ea854311d2116c1d1835b117217042e2892d11fe21dc1588987097614844834bff93c223a422d838906d625cc4838bff117225cc2e0860511fe14f46344bff93c223a422d83a306b6171442085c110ee26ec47f890d123a1ccc34b8ca50853078c2144bf391ba187c4744bd980ea03bc1c1496f87ce33da49cc389190a0e542a4896e926712ec47645b990a2233c40b8a4912722f62034c5b906b60efc1e6836f031601bc034893295d312f45744be39832243a5f0c81d076a235250bca1711ae207c1d988b4973b26b45ce4bc9903a0f044624a3b9476207c46383bf1169247e1e68423123d2ee63f188db04c224e46524ba99196108c4744ba3918e108c4724b95896a12cc1a983f296f3119c4734941965a250449046a98d52175a32cc3b50cb12d7e1ed89a696b316dc4234b4b89fa264a587c087129228545f3495195c225442ae4b0d801e004412c87a495fb0d8458f4ad586b6119c56a421d88f624bc225821d0c0d2bae2338d2e95cf182c67b4abf8a6e2a6e30184c70622294a54cc07504411d765ee890c8db7005432b455d838a04f40ad44cf8b5a0614328875b0cf2157426741618be22d7a0afc1c50eae24c409e875d046a08dc0c389c512d61b6c561867880531d5c498813d038a1d7c4a784e3099e16b40d481a5020212f426989c50cba00a404380890bb624d40af8160845708ac23d4a89938a24c44a480870b5e06242ed839692ab309c0388bf2927b25ac26d836113fe0ac4300846912a91fbe3008a4d184d08ae49e89ee823f1a5c1ca41078bea031408f822b08d202143f7810680c7060c1b080c70102019c5ca80630d79292e52584d28ff704f40db8181010e1fec50a825894fb0f9c53e4a83888a027253ec5011751293e03a812f016d28a622283829447367c598498387b6260a1b1c363097e1b7a4aac08912aa134c2a78922940f216c317885693ef03bc22a430b86160c4425a44279196109c48949dd80360b6a08ac5c30b8a367c099811500f6010469449c386f201043a98135895e12dc074813493830ce416c49bd87ca228a4abc7e5011a2002190c5e70006016c5a48b7f06420b9a49dc31313a924962628d929233045c05d48a389f62b3a33fc3dd0cfd1fb60aa81ee8fc72c3c04682d08efb089c0fd873685a31df416888ba8e6f2c3439b8cc68e331c64466477d85a22a223a5c8610c4221d2394c80b10f621fc4148c4d183900e601c80a88c6f11e41a484ae8bb3111450345798bd617b447043af810e0ebc5f1455b827a0962258c6eb138a288a24bc53d16a5124e52788c689231f8c47388f3083a232223dcb850c050fd6016892f15050b4e249808d092d0176046805c85a30d6c1ac88cc858b074c0c2806707e9096e197833b096d05c627f83e1132504fe1ad88e8816303ac49740ad98e631c204cc895074e224a046c5bf011a270c0468099011a0b146b24099816211ec6ad408d8b9202b404c85c704b6023204cc5c905a202c423d81710b8e026409f849105a612c42fb8d8489230b44058847b02e2171c04c855b09621244608813e8ab71244573813e89230b44058847b02e2171c04c82d3092212c62b7855b0c3112462e582d10b8e04fc2fb8c6d015a31743178d7f1b12)) (q (ReplayFast.packedGroup 6 0x1a5c3b08c8d0bae0d5c255c5cb10e90d5e0dd8a06865f296c09785370a620d044738539065e109c48783571919109e03a844705420e021abc8d91216136c0e488c906ae109c22c8b7b0b961a5c3b0876d0bad109e4af84b30692005c630827c86af06cc0ee85d710ea216c41f8757030204f45e5432f825e23641b0890b121e136c45b86010d2e1d843438017088e07242eb81b318990cb6234808b16f50ca647188e70c3a23a213acb731191037607380dd0401048607e881c823f171429b83410b7e14c4316812104ea13fc61c84c31b3e170c0b88055023e356430e8857103a21c4462871f11c5047e16888e710ea2324659882111b21b2404383a908ce047a13ac1210c5a16fc29b834113da296c29c85310a4a28bc13a81310d323214194891310b621d441f8d99030206dc09e89450d8e128c4a7877909a6184c53f85c311b10ca6194861d01fa215c41d881d10e2231447188b30f3a01c41df818109ee0f32194c1c90f7e1e64400885d11d2210443b88cb1172108c0c081b7128a1b0c4c289990bfe081410a8c4d00d2078c41142758b7e14dc2988c38824316fc29b853118721c3c26686f7044e18b42df83410a6e14c438b8c2304ea005c196812084eb14c429b83410b7e1bdc387862d04ea170c11384cd14b604c438b85390d0e0e842ef8205084e116425a835706520cbc29144278b860b4454b84270c3a12aa2efc27f02fe010c01f8357146d09d638784cd0dee089c31685bf0682296c29c85370a621fc41138c2304ea30e40988c4d065b06cc1968913192223a2196cc99197509d64fb80e70e4e0a042ef8c3904ea12e419684b28e4f05fc021803f06ae30e425c84b507a61262387c531099a0074113862d0b7e296c29b812d03c609f40758b911871133631685bf0a6e14c427f84cd1b3e30e2266c5bf0a6e14c426683e71871133627f86f7044e18b42df85370a62170c38b8c230bc2015465d861d1ab2184442b881d10e21334387471f8846290a38bc5390fe11bde0b8862d0b7e14dc52d85390a6230e434cc44707ba1a1e0988b6e8c5b14c429b84748bb32a3c66a839513fe021c407443b985a2302213c913111a21d446c883f148e20821ecc42711e90e760e7883c8683023429b8531068230e218ec31d0e2e22321a0c5370a6201e40468c8c80f3296c2e0803b0e3e19fc52d80e5194e339c29c853100f22ce41ee8bd285a7296c0688341048e0b4c38f867f171e08021a0c08d0a6e14c4646431584062f0429142d3862a296c06884391686080c1008b9f023226941ce82d2862b296c068808d0a6e14c46988247191906861228684833729342eb4121862a2d9413e4115838a1d7c3ab8029129e24c44e28a0d1316022c2d585ad15860c940b5867881fb02842e087e7022a066c1d083d907d6235421d88ef01fa08ac4f440fd907623e41b28265118a22cc0e4803b11c610741588bed0e1a261453b8299052a27243938711129e1b7422d89c706b61fd43dc879316fe100406d805b126a194434c86f70242068417380fd01f614142df8938824300d41a08121094110ee0cd83eb11de32c4656422b958207da0d0c6dd06b62dfc200805b0ca21d6c37b867909a61554173419b8b4216fc486843b022a23142e0803b11c60d6c47c819b0bc206cc0f1883b113e04f45df419b8b82045401d88e30b7e24342f6843b118a0d6c3f388b311f213642e188d5074a011c2338b930e1a1c5436e86cb033628d420d840105ba27ea0cdc19b195e08ac52f41698b5a0e94158835b0e1a1cb4620896b072e26fc268846900be06840b486868b431714438443b8b7e10ec0f1890d0b82045401d88e3118a242c21181c90fce22cc47c8c390b8623541588467074a271c032801d172110ee61b890a822b215c2d0811507ca10ec31688ef15ce0f9462384450bb20e0c54c8b208c5b10ec42b85a1113e0f943168cf68c6b0ac41b084bb02c218d248cc4b3097212141ab45a183c60f942f0843b898a045203dc5c303c601ea08ac3e50fce22cc2e088f906ca0454485843b11c616842df85c314aa243446a890106fe0ac41b084bb15d611141d588ee8b430454485883b0b8a21c43f388b30b8223e45a686c30d8e1adc4a789190b42262c61e8c50969b179452f491990ae1714438883b036e06041f28b4c822b16fc2fb87e7003a17141f2890d0c42227c0f185c3187201ee099807b123204524f4c90b0bce27a404688e28fcf10a42df889f193a1f9c628c5c311a91f9e485889f0b8223e41c4885702e2314401d88e3107617143f38871027a2efc656c5bf12192efe42b818103922efc361816115822402621c67b188526264c48a48990719fc6c9843119e931fe5de84d683ef07dc0468c350e8f291412341f783ee15e63a38c7f120907de2bc8afb01aa1cc464181f7043a347a0fbcafb0af21cc42f8889701aa07dc64141f9840a07e22f2c99d156907de2f885e511ce087432081f68af315e448385f111d13286423818110561f2c44e4c9f8b02311a64ec6211219315662a885a9937060430b4c919932208c45c885d1922223a64cc61d11c622cc40e8857111232461df872e990b33fc47e4275985609d44fb8bd29907238c2f8890098ff17c447345758aea334a27bc4f7128931f640d8ce310312a961708aa492b70ac44ad89fe98f720cc233884098e7) (ReplayFast.packedGroup 6 0x2ce45d8825b0afd0b063fb835307ce14042f08b010ece02cc25b85c10b861d22057c5010b86170458083e70bc20d4c1608a7d015e2e1a59cc043007e1262160c2c100860ce45d84b018a022bf61f381e492df1884423475d81aa3252279c49d01fa18a424e80fd0c3a13fc4798d9f188d12762e2849d119613cc4b7821d0b8224e43ae496f893a232c27983dd03ee244c42e85bb0b8a33dc2e0892511fe30ec2e18c5c89e7127461c88cb0b82210448388ff09761d1c47a890d15d6137c2e188db18ba1d940b888b905620eac4f5449d86d612742e285c1027e072447f81f718751276580890d093a2ce44898b4d12de087427985c517b925be1b588e90392241c4868aeb03ee25bc45c85c311b608742e088ff17fe12ec26e8afc92df25bc42e4b4d8b860e8c46d449d86d607242fb8a89169a091c09f849d09e623fc0fb85c5187512762e18b650e021cac24e870f9b3a217224ec5c311b6241c48688b9093a1c3a5b2cd9f06d6098442e4b4d86d6108c12388e88dc71b8c14d4b39811a1d1c4894b2f967a1c344c28a3e960b236c6bd887695d717045754afb8e0227145f345498b821522053c0a717cd2bae575854915f616fc47f4afb8b7e2e2a575c54919592b9e6cc88fc9587083c0284ab189c605845fb4aab89da076c2eb4a998766011a354c1db078e00543544a898bee11d253fc46508d219e23a8c2b107661d4253bc63b10ad297e31f8850946f18cc42d4a358c7a215a510c8470c56215a50dc21d188d28364218849100e31cc4124a0181aa20824fbc85311be2304397881893d31e7440381c3108501a62118068939b205403888bc872304f41c884d4938f0f742f049c1938215fa4e1c50106a60f9c00d89c2810b0d842348085072926964d68c00934326b439d495586b60fba49dc36107622fe2477c34b1a8d220e0c089a100a121ee243887a90ff108c4e3487d8b2e2aac2bf4039802a00e2405cbbd17ca202a43dc255175d217e23f848310172ef401e817b0b2d1f9e1f48ba48e5309bc30c470f8b8216fc64244cb825630420d6c95f197209ba07bc5c10e1e06b407b84cb16d216fc39444cb9106132c0d6c0f7111206b45eb870e835b202c3f3803b110221f406a888d0846170c2df887f0b8a223c42f8a43108903de387887b0fce21f401d888106b6221407b888901aa13ec2e2888d10be108c47785c31b3e21fc651880b074a0ac41cb870d130a06b207bc0f711df23bc44140f78b8a03dc1f5893a81ef217c44285c304ca1f9c43e803b11020d6c07b4729911a187444740f790f6202c414801510fe0ac443e83a509ba1f443d3813d0386328c5068a7b0e521a2438880f714362cba4a3c4ff136d1f9e2e288851052217c4a38889108a16fc447862b10f22554405817110f61fec3f3495587ca23bc0b8893b1105251e2df884501aa223427d88851052217c4a385c310fe254440587fb02e221ea4a8c3e5159d24f61ee8bd71277007403d4939888a0f741bf86071276180a477c8ef01aa288444648ef9112132e2df8d1883ab16b426581a88397258c0e541cd8266077414041cb90f2072c44581cd137607520e6c1cb1116073422286030a7a21e40eac63d111107360e5888b10f221140e685c710fa21ec0468881110e1fc444284bb09c223bc3e141cb90f2182c06a8889108a36745c286030c0e24bc2a1820501ce24641ee83eb108a202c43e887b11de072c35d865d03aa20a2477c5cb14dd1fc63f683210e4f1c9c57d47ed911a0c7404683c4864314dc23d409d970a027201ac35b0bce100c2008321019200d417347e78b8621fa393c08d18dd1c5e0c2806b03291c3e43c870f0b7e223a387c2651ae6273431580d511111bde0c386510c9a19e461487ec8d830f8c4c9469980ea2e7201cc03906e11a1e2f98b04845b0e9c116465f839235da316c5ad158517661c485d88bbf0f044aa454f89762baa29cc187183d13de2718950899b11146004019811a0062056c5d501590d5e004835906d607240058372868320cc211882e865f0584480415f82be14dc08f85310b9232320afc5370a62242c08f890f11fa136c1a088e70ffa1ef43cb88d906c2057c41083b5065e32341fc8875038e13dc0e488c90bae1d5c4e28ab10d821164266835689ef021c0e385310a6e0ed41a088e706c2242c26d8a5b09ee11641ca86970ec2259450344f7888e280409884b3096a0f6c19f88b70cbe20fa266c5450a9e18641138a8886af00a441f432f8a6e047c2988c3082bf14dc298811f186214dc46c834111ce23f408f890f0a62296c50084cd065e057c1ef83e906ae21d41fcc5cb19190d5e46481c9121623f426d83f906ae175a1fcc8d911fa22dc158836109b61ff43de87970eb21d7c3ab8985129e271449e8cc3097a0a546a083f906dd057e03e8265025e242c26d87fd0f7a1e5c27b84270392232441f8539017206cc0ee85d710ea216c3ab808b027a06040148931034a286c2fa815e8a7320fc161812f06c2242c26d87bd0f2e019407680eb10b607442eb893f0eb21d5c2108985138a0dcc2598c4d08b207744c7887501121b8227bc12f1216136c27b81c9116e0ac43fe87bd0f2e20fc00e80bb036607742eb811510e913de00e8a4e899b23641d08d4b0762109c45b432f8a6e2364298890b121e136c19783df07d2072446488b71a7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e4439425f8bd214bc2bd4125811a091c092825f13a20d842e487cf13e90be64ad87ba84bf0eec4cc820f0bd216ec17c85250bfe106c38785f7030607ac12f826f0ae2094c0bd84a70b36245c0d986b703260194260425f9332083c2f485bb05f214942ff841b0e1e07ac6b3825f0fef359c2b78bef025600f21ddc60b024a17243f141258b7617a40c182f90dbe266410785250bfe02342fb81250776171c21d43bb897614c41dd41258b7617a40c182f90fee1b7c31981eb048e1c3c4cc820f0a4a17fc092841b0b8e294c5138d6704bf186412a825104bd289e2fb826f04a6129c0bd859b144e09fc615802d17ea13062608386944f04c43b144a784de094c1878591094e289a529c89b097614c42474a27805a2fd41c1425f807a0d2c12f8d2d0ec51fde0c185bb048e02342e485c7121a14c44814125883615bc2b8858504de00f425a81250ec50be604682470b76060c3fb82f90ad21d742e4890c93eb27441b08894921b239448688d692471eec3ca892293a32394319889692b718cc3d447cf8c66235a17cc7f70e1e182c12386b7041e16ec0c185c90b96256c2e382f911ae23445408bdb032627443f142f98b8e091c04685bb03060be447d87cf11c90be638785c70b961724046860b0d6e083c2dd818305f21f8c63581bb0326274603289d104de32e425284a70705274630c833d11de0d2c13889ad09690be60c185cb0b761adc5ed82f910d9256e046895b0c66225c44a836117b6171c44d495b811a239446b836117b6171c47d448f891e240a43dc87b10151fde12386b7041e16ec52e8d390e3a240a17cc1bb05f11c3e12386b70fee1c3c47847f7848e02343b38a03133217a410785bb0c62107c2ff85250fee34e448147f78b76091c04687670c621fda48bc28113ea09ea3fbc1830fed24363e788fa8fef171c47d8a6d0f9f0d845ed476791ca18c446e470f8e3a0be22bdc6cf0af61434387475d971a1c760e885a68e1f2b140f94663928a04f43e74247848e16862df81e0848f1adc17c85a10e1e091c1ee85c502e2007403d86628e1f2a2412385a107ba1adc27d89168cc727a441381b9100916862d086210c3e226412386b709f617144a8886b0cc6205a2d0c5f70c1630e2123c2470c42182c35b820f0306168445e889717e61c3c40a864910651c3e6cf84fb0c3a238a2d0c6210d6e16844498cef09f61714432861f117e367c408866383720be22d0c6b70c3a198c0908ac30b41198e1ad84231332083c2f485bb0bfe149435b898509f6131c149836f14ba0e840d985e08c7318e43fc85c50cc61f32366c61d0515198e35b82f9036e1f1232ac9ad162118e635b82f903a21f12145c5bf10010a26144828a8b7305ec0998adb0502005c5e14549944e0962279c4e3108113ae04684eb09e624446538c0689e702340f044eb811a07842758ca718e113ae65389e3011a0784625449d89e20172229c6550cda1a54328828712b90c4e21880d308fa104a013c247004d07de09088c511c621c438f88d4804f0c4c0fb80270392078419485c50b8617041688c85093a18746ac8121118a114c438449d907e242c42d89051a0221d2189c4ff048e170408f831288a71c7c42b43d9903a227c43881bf11a90eee470842311850b6e1a6829f05b50de655488ba804f01541e9837900aa1d1c27f81e115261a1410d8027157e08ac2e285c3125e089c20d80e90a920b443b28613189a1de40f187051392198c5648629074716e445f437980aa1d1c0f080f706f217142e182d10eca0eec1d1862910d620d440b8a47119d0e8e41d881d10e2291c46a405589fe2da402a437989fe0fb41bc8d9f00a90de656783d28627131c14f80b283c30de418984ff093a2afc1bc81e118710de642e80d50626078447a8453114a362c2e28bd70b860f8443b882311b6232c1ec871d048e1d92189c85d0b8a21041bc88230b86236c45c88770ff60c4a1bcc1e1074613ac24e8379195d13ae06a89bd19290e8e2e185c510ee078447a88b911b60eac42081c911961f8c1d180d507b213ec2e088ff0076139409e82b10eca256c59784bb05262cdc48343a39196236c65783a31871114e0f088f501aa18e448943d38eba32ba1bcca55187107860f08135121a217427d8cf683c31c3c45c884107a60fac41185c111fe13942e281e0866b14942ff41358b8a1c3c45c81350b8223fc2e18581093a2b0442084eb003a07844118c4707ba01ea0f0c87711b60ecc0f085ab0b5e1b3209ac5c50b8223fc38788b9119604d4411884109d621dc09e8c9b10b90c4e2e088fe83c3236c43b8087056204f453d899f0e2a16b43658b04826b160424e8ac10e1e00741f585c500f6327a059c51d0a420cd4178405581660d343b38afd07ce17840f085bf0b82170c02a80af01fa05c408f81c9007607dc168862b0412328444d40b387ce02cc00d8379026a010416040b38b8202bc05985bf0626047c279431387ce17845c284af0972114c18940b381661d9e52980af08e91d4e551803c86f30f9c189c753058102ce1f385e1015e16fc14f82db003602cc25c8449188d0b061f385c10b860de2057c50106a60b04057831302f902be58083e70a0217841a980af126e12bc0598129025e1d4c01e876313a102be05783e70a022c041a980d50b7e17042e1803b08aa04bc0be84b70a62) (ReplayFast.packedGroup 6 0x1c8438684bb130a1edc1a183a9957e1ef21a1c3a70c5e108c3dc8343147d0b3616687b30c6218ec31f87bd0f7227c43d442cd859a1ef45fd83a90a7a1ee21d4c2cd0f7a18f41c6c9630f510b362ea809b0f620d842d9862f05f21ee416687ab02961e843cf83b503b60a2a166c62f0f72026c3d8836100ba0034007801307621804390871109761bbc3db82cd06870a4c59b414b826626b417d409b811a1efc04d87bb029618943d9424f821a1eea0a5c09b0f7602343df814b02f3188c3dc414b8296093c3de414b81361eec046861b0f7d043627187a0813702343df805d0992004400680130076052c1ee8d9308620a4c04d87b90a9604343cf817909a61ccc4ba89a70f560ecc166417989ba269c3d5410d80ba367c31587a8813700ec33f806501aa271c3de81b30b8a1e940868d9f0f461ea458689950135043601d85c50f4a271c0d9867f00ca0e24008800d001e004c3cf810d0f560ecc51280a50b5e1c2c344410d807610c433f83dd06a624dc31b80e5010604320a5c08d0f7e04d63d986290f72035430f87bc80bb01743dd84d90022004c27d84ff0f721eac09a87b307560d0c375872b138a13442d58178826b01743dd84ff0f5613ec3dc84d90022003c00985bf026a152c26987330d2e052c3d689250f620d84233839a86871eac1d5834282970e241d28ab280bb01741d887ab09fa052a02ec7a30b6e13242ea805d0f620d8426c828b03a21e82145c5d7149a05e20a5c4d90f461e843dc8011001a07440a586a312622c3431181f78b961efa0dec3c50bea239a092cc8f11520ef445d405588c62142027c533009b180c4b989d5060e27ea025c2bb01122bea024c61d03ed00ce5bc88d88063219c404886510d201c41d4846710fd007e00f87c4805f110c5c14023925a2ada010c3df0d322e1a00fc04b0ff2245c02587f90092008400f849c8043012402587f90c461fd200fc7c900961fe42db8049005e00c40108033003e008c2bd870309c6189c31287d50fd2278c0ac8a6b0fca19ac3e8818309ee1f34584802f00620084019801f004615ec38186a502c20d842e887e08093012c3fc87c900921f54400804f0fea01543fe802f00620084019801f004615ec38184e30c7e1fa42e58a6b0f9a1f442a489ab0379012602587f9122e01543fe804f0fea20044f887dd024a1fa402587f9077207240178031004200cc00f80230af61c0c271804d0092175c3af865d029a04f4145412580aa258c3fe4055900200bc01880210066007c011857b0e06012c3fc84e30b661f240e8838d0bae015409287c0871b1f2402587f9100200bc01880210066007c011857b0e06138c3af865d0a920a2e2e587cc824b012c3fc87c903a218cc3ea804f0fea20040178031004200cc00f80230af61c0c271879b0f020a2c0ee87cd027a06042a486a50d460494395893104b2069412185c90dae1f84316838d09a10a2e1d0804b0ff218c43f486330faa04cc02787f5100229c41378b3512be1f6400e834b076202ec01e80930fc101563fc83b50b921f82027c90d009700bc01880210066007c011857b0e06012c3fe80d50fea137c02787e90b7e20042a580550b8a2dac3e6866b0f9204f42a4896118a5015602587fd01aa0a2c3fa404f80961ff406a87f5009e18a44ab404f80aa1f6402783ab0f9d013e02a87d9005e00c40108033003e008c2bd870300961ff406a87f509be170c3f084b1009d0a2e2f487d480ab0a2c02a87e900961ff406a86290fe9015602580550ff9012e02586cd0fe918e603883bf13b5012e31c87d5005e00c40108033003e008c2bd87030f921c3c02587d909ca1bcc2e1804e8de700bc01880210066007c011857b0e0618e43ea87c90e1e012c3ec84e50de619842a485c50f9915260178031004200cc00f80230af61c0c0268049036e2dc2025c02f00620084019801f004615ec381804900962f5c2e185c50f821e743f087cd010e04f42a4470f8e1e2f5c2e187c10fc20ea40b887dc8e1f17143e487d90e1e1f3e2e187e08e1f1f340178031004200cc00f80230af61c0c3fd83a507561f043ee893d0fd115ee2bd89170e1e1fd43e787d909da2c2432e875f12da1f7435389f50b8e20024fac70f0fea189c312861b0faa1fa43fe895b888a14f45e7491783a21f22486c70f0ff123d62df80268f9f15ec3e787f50e1f18bc31e863b0e1e1ff23e7c5c10b8e1fe4400861b13761ff2387c7d512c61fa231cc621051517a6315828a894f14c4253457b8b821fe22b0c61d03c1129e2b0851c893b186c3fe43bb88de11ac466439d91ea0ee4465433599d21d8a17dc3db1749097e1ef83d51a21065e12386b7041e16ec52e871d073a0eec12381830bd2083c2dd86b714ba065c03284a70e3a24443dd85f718962d4400481b30c721b744cc8985026620f405a81b710e62bcc516809111ae00f418c857b118e0d6436f825f093a13f427888e5174622d447d890d08ce10042ff83a5097a0bec54682e684bf17a446b88c706b21b7c1a587bb1332261438788b5074a062c19a8aad0836329c2ff88e50a4a097c2ca856512050cd61a5847906762e8c19a470f86962cd420a833b08360cd619a85948af70d2c1ef8b8112be007419b82a109fa0b5205ac0b501720fa400e439d873a207a260cc1b0a39129e1238bc50777091c3ae8b8d0b96)) (q (ReplayFast.packedGroup 6 0x248a006c00d003e114a329c00d003e29fa328c00d003e1bda327c01f001a2a920b4c00d003e05a208ac00d003e0452326c01f001a2502034c00d003e01a2014c00d003e00a2267c01f001a133a31bc00d003e1b6a316c01f001a1a1a116c01f045917a6006801f16890c9e006801f064d178e00f869e8bbb007c61745db801a1b82217c01f085d11ce00f800d08e516e600f800d0cad1686006801f1589163e006801f16c115ee006801f15ed159600f800d0fad15860068af08733007c00683988a93003431644e9801a007c35644b1803e176a24ec00d1625125e0068af488c7007c59d440d801a007c59643d7803e003456343c5801a007c58a4005801a00121d4c00d0ca50e36006864c86fb007c0068ade869f0034328433f801a24d2189c00d003e2482164c00d003e19e2131c01f001a19d212bc00d003e19ba01bc00d003e00da104c01f0ce1009600f802483ef007c3364137803e193a075c01f0cd1039600f875a81c3003400f89f281bf007c4a640af8e8e170c2e080190b7e17140578c3907a613ec4a880df0bba03941c38c21054604dc01680e101a2033c553828302de098a072c0df0bba1d1c2df80af187213ec2e185c100320f4c4a8837b098e14fc3b181110f8e03941be8b43123a09f206fc7470b7e02bc61c84fb0b86170400c83d312a20dfc67a8382815f170c2e080190cfe364c1ee8c2101be2e7203cc5c10b8607dc6738019062600f433f852118be0bb408840498b86170400c8d9300f20a8c12b40318b7e07842e2803110ea035443882090c52258c43540318b8a00c443585bf0c3e0782018c5c5009221c401885bf03c2178c2e18867168217041ee88430b7602bc0b88763023e0cd4431844710de202464182b107660e0c25d886918d603ac0728467096612e45338b3906961d4c3f940af8062251c05785c51086012443880310b86219c5a085bf03c2218c15884c705260a8c41384e504ae21bc2a889fd0e5a1ccc123897501ee0a2c2ca833f059200841d988088517131c151825707ba16fc2e185c1183226b45ce8383173e0394145425784ae02ca057c5c5165201262df856080772f5c05740318b8a072442185c50b8200ec2fb85c310ce2d042df81e100921d2c30f886b069e218c158803107d6228a1a7c61f10d617dc3a5804917ae14041a98031054e10321a1c4e5137d0be60f087f30e6e0d0c3a582f90c4222421a1c62110550be617c83078c42226a17cc4e50cc60ac45d64259907e21d447e8259116d0b2e19d84988517096c24c84b284b335242728662849f06cc4b782470d86069c3a541f7886200620ecc521060e02ca0e3c3e9069d06f61b08467148d05e6667888a802704cc1eb8013174905de0de87ec8137026c41f41358b1e235204dc6311069017646c893f1191004e1a9895f0b72004623f84830079003e09987e6801b004c3da85c70f7e00343de805d0c361eea006c00d0f52026c00987b50022003c3dc86a713aa04364ce8608801f003c12787b2802300343d4854313aa026c4ce8606801f0e34006c05d0f760434132805d02f201743dd81c70f4a070409a809b0f4201743dd81c70f4a0704008800d001e1b1c32e81770f7229ac24b87a70f56061c27681d882ef1e8402e87bb038e1e940e08011001a13a40bb41c783ee017431387ba81371e840e387bf00ba1eec04d86270f51026e04d805d0f7613b43d584e90f72071c3df8a390c3618943de87b30a7a27545c2860881371eb40e4805d0f7609643d783a706b2026c1454259802617343da424f80ba18ec3dd41c78026171c3da405d802617043da401380ba1ebc2e187bb002616dc3d1409583ba094404a401380261eea0bcc2f90f79043631f87b2813707443d1401380261efc02e85c90f5d004e0bc824f0f4a04343cf81c70f42026c00983c709fa1eaa009c011002609644d487b7157e186c3de42598e6a1b2c12c410d849e1e9408687b306861e8404d83a107720f0c3d68b4b0f55043612787a5059604341d486c706860966007801104b21e8a1d4c011001a004c32e894f1352134c3db85450a6216640ba87a1038a0532165c05d0f5e0f54127800d00260cfc1a987ab09c20ea437782cb059e0ef44d687ac87531e94008800f0d8e200c3d3861b14d61ef21a1c1bb0f450b2e270800d00261bbc16782cb077a0a4c1bf87ac859b15943ed424f80ba17443d7409b89c6004400680130bae1d7c32e86ef129e053404d89a909a605d43dc87b70a8a14c42cb859909fa1eac19f82ce8137004400984db19f5017604d805d0b7e1efa09acb0d0f45026e12782cc80bb0b3412781350026004404d87b106c2003c233839b0e22253c4d487b700ba0f1426a834307510f16009801101361ec41b0800f08ce0e6c388894f13521edc02e84c90a8a152c3dc83ab823e2ae43bd43438026004404d87b106c2003c233839b0e2a1b2c02e85ad0c421ea46cf85c50f3e1e940d481b90f450b3604d87b106c201742648011001a003c00982cd0f760d0c3de83ab07361c44377894f09a2134c25d85450f6e047c26382930b7e1efc2a587b90c3e1ecc2ca833f06a60b2c3d543ab88ce16821a1c2cd0f76026c3d88361001e004c06a87b907561edc1a18a588757017455f43438e661a5c1cd85bf08ce1efa166c09b0f620d8402e8389059a07243d683a71566) (ReplayFast.packedGroup 6 0x233c466843d109901262df85c30032009c3b285c1007627e462784ff15b900ee4ce8ad280672b4c1b580d502421de44e485bf0b860064013876503c21704019865b0056278431489268067035409080310b8224bc08f80e90066078c63e4033802e3132013c03b12c6170c00c803305a200c42df81e10356062c04f8027003a01ec03c807f0302020c2728049084603f44664083915222ac38f880e80ff213442480b1100d01262e085c50b8616fc01880190356062c013801d00f6078401989ed013e01e44f4807f009204f416881c90106204c4078d1305620c1c27d8a4b0a8a0eaa041c031027a170c00c82d10b7e078404186171151020e52180b11155012603c8a2f009101fe09e82d103920eec0978789119a22a44268813084611b40c083bf00e20054512837100fe15ec3804027807610a401d80330b7e170c2e0801b004e0f9c280835317e229f40578083066e09e425b409f831616fc00c803b0b8600cc168803103c217142e088bb06f2212c04f8181036e10a44e7801b1aaa1b2434b839b054e29f4013418b806620bc00c8833007600cc00c80310b7e07842e1818b104a20c441f8341148610a4402418b904a170c418882d0b7e07842338031030206ac00c89ed0b8600cc16881c905620e946208b6706aa1c3425d883f006b0e944c283570dba119c2118197079a062c0258073000a0ea437d8695006906ae2df8019007600cc01885c30b822cfc429883711be078446088d10876290c40c8d9f03560e9456841ab836e237c0f088c111a210ec5218819039206ac3808709138a1afc5f3807d129630fa0d5c1e311fa230446f83cd00ca2e44261801c825f119c63d88ab01fb02c440a407b8076171403d409f8b8200cc460803b0b86006416880310b8a007407e807b87d601ea01dc09f0066170c2e088f50076270a085c33f01d5027e2e18019006600c42df81e10b82027c08588d11632230444d8819167e295a085c09f0b86006401982d1006216fc0f085c50b8203f4097813d021622a444888ab101e344c1198467035628542ec412f8b8600c400c85bf03c220ac11983648217170c018803300320b4404f85bf03c2042c44a862b11aa170c06a85bf175a0782085c0b1101a18ac0908621140103f641788111176229c058c4e5016102de13180ea813f00c42df81e10b8617142e0809f01fa28bc5108da1030207842a580b70c5622544158891056206dc33140b794361cda04fc3eb09f617840d985bf01aa00cc0f085c30b8a170405b811f0a7e027c0888a910efa08043f9810b08a60be205bc4fb0066131c0be83510549027e1f584fb0bc206cc06a801d0b7e07842e185c50b82047c3b1812f016e01f404f8a8701ee1fcc39b824f021731dc12c40338042042c01984fb07ba0792085c2c102e200cc06a8019006216fc2e185c50b8224f403c832906ca04f4085884d100e212463682b11839042e2e185bf006200640b882c10b8a00cc49e80d500f20ca41b284fb138e06cc4f681e10b8206042dd89450d861b1c2518247129e1de407b828b0ab622a4455810b18d10d964188c7b104a20144168457142a1d4203cc079107d0ca62e085c30b7e0784018801902e20b042e28033127a08e407b828b06ca03544f683290e2a1cd423a85bb0ab622a44588c6d097616c22adc30710622c5c4694475909a213c4038a9910910d962d685af030221344278807109220944b4846709ca3022194c033006216fc0f0823901ee0a2c2e2893d058205c42e1832910aa12ec50643298d96198401985c5127a0b0427d89c7036605c401885c30b760ca4454880f105a021c2ad4329806600c42df81e1047203dc14585c5127a0b0427d89c7036605c400c80d513da170c2e08307102620c400a89ca860f31b415883070ff6360425d881a860f0ac44028839010e0ecc25d8a74851700cc27d80190b820eac08f828a858300cc27d89c7036605c42df801901aa0f7401881e10b8617142e088fd11a2237c58c88af06c22cfc183893d103220dc04383b3002a2f9c0538a470e2a047407b86cb005e2aec507894881630ac409e80870766070c53d899f0e2a16b45e640af8a020d4c53e8a8506720b02019c3dd006628a422289ef0162180a019c4750b7e170449c803303c632142e085c30b7e078400c817106ca28bc018804900f3236445b866b1041019e033834e809307841948c8500f20d92019c3dd0bc2136449c8019006216fc0f085c30b8a17040248329190a04f40b8801d00f601e446c803315ce22dc6a4882106c20ecc5254079827a07846ac861d08ce0d8409088b3187a0ecc60e860f1495012649c85bf06ca078200cc5bf03c2170c2e08019015e2914336804900f20d9641d861d107d01e633685c30b82006449280af0cda01242e185c1003229142df8c850cd20d94623866f07ba19fc01881e10b8a178451181b31322116408f8a9700f218742a587f319763524331466f924a367a336c5c30b82006452285bf03c20f4c337866d07ca28144a8466f907e187c41a466d8b82170c00c85bf03c219b430f8817087200c42e188cf0b8223ac3fd88508cdb170c2e08019148a00c447e88d9104219a445b866b8ff6216a334c5c10b8605c400c4657937a205a0d5c087038606aa21cc171115902be2e085c3015e10e400c445398ee188463c401f803e))) (q (q (ReplayFast.packedGroup 6 0x90e4c286b7149217f4028423190ee208c0f08911010e0f0465280f9020a18c4193414390ee208c46d84eb10ba01c40f08911078206043a7829d138a329422c8a50827f21740a088cb104601c40f08911078221dc0c0874f0392132416188e9027e08c4121829d138a173446d8589010e32940d482f501f20e5c3b286530d421b9c15b828512c6050c6c682671149090e0a081c91196217409f81e11222208c1e0874f10ee060403888e90462244c5d48633079a1e0c3808709138a1a3c2e6885d1196208c03881e112220f043a7887711b616245dc80870146119417a824304ae1b62118c9310539050627a899307c2304c4db81410a7a171c62541418b8e13d44c983e1182602b201bc03707b609a201bc08d10d208c4437860b07420064439886304d2126c1ef83c91012219c63582c50b020de41c089c5010a0e441d18345138a0c9439580370e8a157c27082b1028213421a2c55506890e8e25d83448723006443985b7108505060a08aab12f618da1bcc26907be0e84162837907031d5c4048863003221cc56b88750b662aac413437984d20f244338863046221bc00c88730e560cfc1a2c5c710d90cfe27089fc858b00644398871182a006443982690c7a258c430426990d60064439863f0ed618ec43089f110e108c66a9801910e621c41188537182908c6438801910e608c45fd8c14846321c400c88730c7621aa117c5f10cfa0df2011c57d19c2008c0dac99d14e5008e6708d0d058a172448a8079011a124c472857d114223c42e385cb10e621640da8181045e240c29985630c0a008c5db422f91f6235c463835b039219043ca85f109760b042b28aff14ce1c94134822f04621c6c15882b50942098c18d8344858b3434670808d0afa14f4539860501de29e422842c18392231c1ad81608003000c00082c0831f074c03882c5031e0cfc10a80ea86cb05ec2c3872886af094c12a8357007a04c4138834b0ec6351a1abc25304aa00f41a5826f096a26b441b85bf11f6094443681c504a6095401e834b04de12dc25a824b110a02345c288fd10a60e84460819713ee1d641f4896d115d0bd60c08166825f0d4c1ed8445097213345418131005a0bd4097434186a632e413789a4865313f415083db06a6277218dc2df0842100218bc53d0c110a264c281c90b56313c1b7837105120a6412c43078796269a094c129012202ea17cc03d069611fc67642c183160a6a152c05b01b6032214ec6b503290a2e1a786aa84f3009437f425980d601cc085424784c601fa04dc0190bee01e45018bab0afa312c2d986311742171c2e5876b02e2287c22c809b181a172c3b5808d11ba119423483610f1a175c3af894f04f23374123825911da00c40c489e5096109e6113824b04f2061c6b5409b981a138c04d42798eb21d5c57489310bb9096622c85cb0ed62ebc30c8247181a151436f86c30e5a026c0e28390849f138c01485d6848f2ebc66e8933181905c61d085d5123624541d682a1048e05c403a892f134e11340888604848f175461885d5075a246c48a83a1048e1d8c03a8b46848f175448a8b53123508ce10486b08457239444b86270b9623a20f2c2391289078e2e386070c0a25cc42c808d11ca240c2f88909009224bc22788c706b6172c47d8873030235f2056cc71015a32aa0dbc83d10e6207c53680b11169050616486a10281009e2d785a50b521cac4e2802683570ac42a7415382aa054c32740838272020a0c5c0250dc905c64ce8380825f11342a0829d062d0436086801918c9043608681278032243a086c5d5021a318a090c31f06360b3a086c5b7039204344288b210b6e0484497853d043e215c31e8846824316dc0e4810d17f62142086c5b7021a14f453b410d839218fc5ac810d1336275208fc62510b9043608681c881fb01d407840e991b20f2447940d590320ed446840af84a2186204fc1790cf501fe297852d01d501e647888d71866116c04688e4806b1db441e8d8710e500ce2d6875712620714014854902d60b22018c757138a1d7c4a780279a820e5a00cc5bf004e00cc64a85bf0066170c01381e11a3a16fc00c803313da170c0138765006207842e0807f0302027c01a88fd015e03a441080d500f103a61d088f307ca0fb40e48491119235243148b2f16ce242c14984bb0ef62412057c027006600d404f807f0b7e170c01885c1015e22dc06a882117ae30e206ac027006623cc01883af0e1a261421e8171119102be47e82c300f2078c3258c38806b16fc019802703c200d40578c390c3e195a057c07f006206e4043809f06c206042df85c30032009c3b281e10b8a170430f80af072a1c543658a0b035102be2df81e10c3e009c01a83b3087100d603f809f006216fc00c803313da170c01381e10b8202bc6c18ad90b760d840c0876503c20d5430f8127124e22b43868bdb006902be01380190066124404f8361006216fc2e1876503c223d45eb861f0745027e2df80190066009c0f088dd0c3e239a041c34f059101fe2df8033004e3152019c5bf004e00c40f080d50066060462c8850806708ac2df802700660f4a03dc3a90d2900ce2e18019009200cc01d82d0809300ec0e4403381aa01240198ac115d5012601885bf03c2089c11c868501ed00ce2df85c30032009c3b2803103c21ffc30987790e0a2724024803303be) (ReplayFast.packedGroup 6 0x7a2138c01910e509ae00c890884d3006445a42678032235a12ec0191229095600c83f284a70064463425180322162118c019103d08ae00c85d2843f00642814211803223ea030c401080e03fc030405f8eea0d8402f8b230d021abc20141d9832e1d62018c3b1056200c2046c019011a027446b836100f202cc4878755080105de27183ee82130d3416b40cd830a042a059c0b30af2023461a40b3842227b410f81770aea09741018019042205dc04e85e713da087c2b9857502be158c08980cd021202cc0ec8521060612d4618421f842202742f389ed0a3a171c0af42118422023418e80d105a63512108c08d063a084417782030dfa006404689e68423023418e82110822148400b82008423023418a831c8167296c0594187830e2ed417241e78562261a0f0c2b106c2299a0eac08d0139054e28b81530a2907061b08cbd0729063e175802c82b3060c062867d1af103de07b888a82870784488410b85c60b7c085412f87962d1a082c1d5072d032e0c2834e813b0064472809d11ba041406588df013a237400c88e50c4a171c47440cb8032239404e88dd025e239c06587310285032e4278881030604bc473801911ca16dc04e88dd02b222f41dc86250c7623a4471853d0b92181416889d5125a1484470872709761b7c3ac80cb04a5013629b804c82b304bc01d88e682871894474412f813a00643b341058c7e225a080c5451285027600c88e5025e225c31e809c81f704040828b7a813b04bc00c809d045621a2065c01904d2239204ec84f0032239409788970382238c0ac85b50f1618cc31388e711d2171c46f8a6b1102027447087270976032c07d83a704a903ee00c88e5025e225c0e0814312c9032e114820703021d643ab86b70d9e24c410887eb032607c403580fb01961b7c349835d069d0566097801902b227444734159825e225c00c88e502b22b5c45e417d878e27620acc63d11c5050e419812f0032239426c84ed11560d4c29e817c825f04bc00c88e511c618bc128412f828604bc0c7815911cd063e2c285870a8226c44ea844b026209fc5e084b482b3050c09785870032239430d88e90ae215bc137803d0fee005c265412f828600644728833025e239c10f818f0836213c0f387590d6e05644d6823082b304bc473801911ca0564455835307d206b417a4231917a0064472883303a2205467983ee83cf04bc473801911ca213c0ac88ab106607441a9861b12ca23a41d08341035a22f41e08814831f04bc473801911ca213c0ac88ab106607441a98415102a08c40c7861b12ca23a41e083411179063e13388df046205644558353082a04bc47388330286079c0c7834105f6300409582ca831f205442789cd031d079e09788e70032079c472418f8032239445e875f129e1d6435b884f03a2050c2a2878b119a068c49f842b085a063a133c12f11ce00644728267028508c609788e71066050c00c88e5043f138c135412f803223944278159115620cc0e88353170a182420a82050436087c40a812f110222f40c183c10c921adc3ac896509b20fd20acc01911ca08c40ac825084a70a742eb415982b223840a1801911ca094c135c8df04cf15a417a4253856e213c00c88e504a6259430d83b111d209562e488cc84a7050c2a2801911ca1d7c4a789fd119a079e30d826682b3050c00c88e502b2158c17a88e68287079c0a188e31066258c473884f0032239412a827111be138c129826b11560b161a984fd0b29094e12a81e70286238c129896311ce213c00c88e50eb2065c440861b11d218643948cb90952336a138c96311ce006447285c705e909560f3814311c6094c4b188e7003223943b1813104fe0d9417a425392c6239c0a188e303ce213c129835306a222ac55d8881032e1d6412a826b856e006447289650c360ec44748c17119909560a188e304a60d4c455801904622392129c96311ce0adc0a188e303ce0064472884f0b6e094c00b87630262086425c88810742065c3ac861b0bae23a426c83650b35094e0a188e312c6239c0f3801911ca16640bd872905e9050e0a1825192c6239a0f3c01911ca213c14e801911ca094447482c504d6094c12a81e711c50956128827111d1094e12888e9044e00644728255180a21a418789d506a2094a187c30f04e2238c4ad8316861f11241878608862f22f44278181003223941a988ab0a7a0ef449584d912ca1d5c49884f111be251441942718032188c4724255803223941a582538c46238a128c26b044e0944125825504a609bc440803d12c621a400c88e5109e16dc473875d0d861d6450e831704e2166c26c85d70742257c2e4871884e3006413888e4862f0064472834b04e318bc471426b803223940b7826b04e20c5c12a803d0696238c4f7862f11cd0c5e47482711892006447285930b2224ac1624271989209ac0b7801911ca09c413788e9058a2e1418b42c58c36239a138c83304e20064472884f096a2e1447382c505eb186c47442c5844e02bc1258869110229bc0cb86c3128a171c46f40318062175a15bc01911ca213c14ec1d1106509a6271883284cf17244744243811212c2118c4ed1065050e00c862f11c904fe0a081c9119604fc2e687e307ee208c42e887711b6050c48982570462090c361423190ee208c46d808703c224443a7885d0b120bd411842578e1a)) (q (ReplayFast.packedGroup 6 0x72414e84bb0be2078c10d8251012a027c3ef8701055609641b8402583aa094c1ad826b042212ec2f88231004a078c1028251084e11b2012c2d10c820ada001c23b028606840ea829d0be2123c10884bb05ea09ac295852905a2094c20e835b03920b2c160867b0d0219f439687010d5e1cfc0018375004a118422e805b092e115a02dc35b0a8e12ec2f8869104c6016c20382e301830964128405b8be20ffc60182a4804b075420e835b0be20b2c2008b7f00b6036c0854003853a084413582c300060d6c25d85f10d021abc20e82cb093e10045bf82e305361b9401280c10015000e2f884bb06b619f439f86810d5e19ec380841d0a8e0b2c5ba83710316118422e849900060b8c14284070a32135406d816507891266165829b0dca009424bc07304a1062e1ad85f108022dfc171818a80f30b44129841d06b6072410882cb04ce01e41a6825d09220d5438d867b03c22dfc38082c306e2062e14d80db03150bd614e848f042212ec11d814303aa17c40d082d10b02008c13282f50392094c1ad841d092e17dc4d985c913aa099c03c825d09220bdc1aa81e10c860b0c371877e892f08ec0a182f5053a0684247812703aa094c1ad81c9042212ec2f882510cf617ec35a85cb006a0642249c6b503210bd6011803b021a08ec0a1829d091e084425d81d50be206842928b530b92078603c826904ce0bd40f0424781860314123449184ba2dd2247c23b0b8e050a246c03b004511e62e6825c847708ec3058525015a0c5c226c4f1153508ee011823b01ee0a7410884bb0032182c23c8253039206842928317089a1012181c49700fd08ee14e82d1034211e40e482530422006411d852506061014011423b897617ac1ad845f083a19f43ff871b047a08ec5bf8401018e0b8c170801e891308e44a9447f82821a9c2788abb03f609245de8c7f0656165223cc479060511f609e8d7a88f3008c30589f1015911de1a182d288832514169443f888210fa0d0c1a1004511d60c0846d8b9609c222bc52b0a5203aa0d0c1a104e2114e0c0825087c713642788452834306842e58316834306841f180f6887f10fc016445395c20842226c5eb05a2117c1ad841d0ffe19f411380230e36086c5e88b7e83fb034c0fe42ed889a0bb401e44058c0a180c21f89d487c7060c12840b78bd6155c28480b717fa07cc0f780c307ad0d9e2f586130ffe1ddc1b386cf0b4207c2172c2e505a502de2f585570ab2141c20280c5018602da0a5c29d0a4e09aa02ac14b08a60152157c4bb0aa60aba194c32907c614d21e1c53d08f5015602a83c30a7626ca229c14b08a60f0a030c6dd02c20624085806088a70154423825114d6297a1e1c25100aa28dc423414b80aa211c51a825080ab09440a5885100aa29da0f3c4bf130a1b7451e8a3f03b62dfc02d800a80ab172c421814b10a2012412881d50c16354c42a85f10c62216c4f887310b921f8c422884d02e201541e1884908a612ec0f343c38296214412886311376216a1d9c85104a20ee41e183b28297172c4128251006a052c271845286930d241f4895e8297115c42182510f0a0754412814b0eb21d7c3ab894f1262271423687f30b8e092c2e48853109a00a4665854506a61ca430c8cb908b22d8c32c800f100d11b60ea8d5310aa2094024846d044e11d4426836102c2114a23acd5310aa120460b8baf0a8a214c25d877288db2514229c5c710a5052e02482510bae094422988570b9221341da83a70762201c425814b1091115e4b183ec88ab335c3f9404980920432229c9630b020fb2019c08b006511462b780ae889f060c51540618b5e0182013c5ad004d0456158811483b717c40ed43f787ee126220bc3f708a90bc61fb82f081af0fdc06b409d882e0272207c40f0139104e209809c8883110404e40cf819e0272068c0d10139034e069809c887f10fc04e444d891a0272225c47d013910f623c809c887711dc04e4437886e027221ac435013910ce219809c886310c404e42ef85de0272176c48901390ba6174809c801b0bb404e40098012003221cc1830c5910a62f9865082a717c40a940618b520182127c5bd173507160e2824e884f16f4441411587620452121c08b048506ae1b081aa80bb017409344198bde193220ac5b70bbd0c6e1b0854e81ab035454741db86b60c6a0bec1db02f909660048258838f071c16a441189da1aa2005c00b0bb50f1e1e38aaa87f316f438b43e387c6109a1fac3df149d035606a821087e72f2413543ed940e09421f5ca1105a1026604c82b687cf298c07b426d84da08421f2cd4b024d0f863b5827087bb303410843d39b1203da1e5cd7f04210f0662d8266877f169c16943bb883202721d9c84b16a6212200cc019164d008e00c8022858300641604035803200d203cc01900f1078e00c81e2813f006404f41b7803206da0bcc01902f1007e00c801e84bf006412f43ad8032123a1d5c0191a1d0ea600c83f8874700645f1439580322e521c8c019142d0e0600c8a3a86f30064670434d80322bfa109c01904250d1600c8c9686830064686432580322ab218ec01919190c5e00c8c4a815b006405643158032337a187c0190af90c0e00c8c4485f7006461842f58032315a175c01913cd0b9600c8b5c85a7006441e42d1803223c2165c0190f290ade00c88a0853b006448141e98032) (ReplayFast.packedGroup 6 0xd6c2978423004e050c1698039059601fc348806f0a4a016c034880b01e613242f187130cce149c2f882c306a600d4277859d02ea018c1188007166a053412884590272060432780570801018e40580a100c603061248abb012b07a413e4069853a09c40f5835b0846050c169806f05960844034813d00c22aec3968cdb0e8626a42728269006a0b142bf833b04b62cd41d083d10462099c233838e80df0b2c27883e3042201843964039804e050c02c805b0296000c169802504a6108c14e852f06b617c40e482710a4a036404a8211097600b401c806909b2114c362406986a20a7410884bb05a6050c165859d0b2a05ec60c803d06760ce418581c704d2139456a8ae104ce1cb4676898500d208c201cc35105a6094c08e812b026608c400d81c300de00e427e829f058a1674084817b067200f204fc353146500e61188253039209a41c08038812b036401680590006052c292802b00c713c440582490256298418581130405016e0a58003053a0b2c2928545003213c4405859501e60d442c7802d01b201fa02cc0270bee0baa02bc253084614b4297835b0be20724292871b0e0a2c0c12c80f8804f0a74297814b004a094c0e4827100060b2c29285c90b8e099c10880570a8a154c2aa8507058a09a416982b1074a12ec211835b027a18d427280b10312267c013816901161c0436e83c5079a036c5a440578296000c0128271053a149422985c7042212ec129842306b617c40e48271058219ec39686b500ae0adc128805904e1015e2e380630421014e52482508057009412981c904e2000c14e82cb0a4a1c9c07b817900a6016c04f81270056075404a842306b6084425d82c10d021cb4357805700c7094c0ea835b03920b4c09e86c509aa136427282a704d20d4c16281c7197215bc149826f007a2dd459a812b12ce0c5202bc5530aaa141c1238b4880570a7404f81270a5a14bc0bc80f70e4e009412981c904e20b2c0a1823900ae108c03185fb0055015e0a1809f024e016c029817901ee1c9c012827100060a7406280f100ae12fc28685250a5a14bc12980df0da217e438280c101f3094c0e48b8906e9015e11c81c90b621acc06f850900ae1ffa06fc2390bf607ba02bc1c90cfa1de42d886b30cf61c04296852f0a1205542fd85f900ae173406f40f1818a03dc138814304720a7404f81270a5a14bc02d805302f21c9c01281c90006126c108801909762f6c3ff867b0b6217ec2fc872d0eee1c04359805703de03fc0aa80df071211cc19184d5027a0b4a06fc45904a60724165826708de106409b80db06e20e9418a8b3504d10316001802504a60d64133843b01ee09c40a1809f024e016c0298179053a0b2c29285cd04220064061840f018a00b406c8302818b0d441828ced098e08c426c82d303861222061c433086e00b2053c3e305a5027e02989630005016e029805b0005018e1ad8b030cfa143428585a10b3d00ae36887790055014e12880f7056e009412981c9053a014c09383a303aa0d6c13885c7042212ec64486b500b1014e001852500a610d43014053804a094c1ad80f7056e09441038271045205e439381c9053a014c35a89790c8e3222015c1f103de0314061850902aa03ac309846b04c5009614e8525000600ac5fd8127056e00941348251021a18840a181d504e206042e485c704ce02dc108402b800600ac02dc14b12c6049a015c00300c6016c0158b9c80b7018c292805b004a000c4ad8a61053a084425d826904e2027c11884c704a2043416984d9014e099c1588aed12b1029e4d683ce813f02841c240638a4a016c530802504d209c400183a107920f7c133823100c6168c2d7836108620e1c0328251010e09a40dc81950d7a1a34052801505a5018e10880b105a5016e012826904e2000c14e82cb0a4a0a8c4ad81270a5e14b402d83a107920f7c1338231010e027c1028abb01ee05e4128810d032e06e4361870d0a7225240f68b97028608dc0ea809506c2018c10880f901bd027e13483df04620f24133837706f60e84151827105960b4c01681c3002a036409880f1026e1a6c04f814303aa02541b080b10421027e06c84c504e2021c132849b0222202c07980cf0246029a02dc2a300060094292805b013e050c0a488ef099600f426285710b2d05260bd89ad005a09bc09884b2813f027c1348111898a182c1088271053a0b4c272813d15c21cd433081110b2e21f40b9827f04f604cc0f4411182ea00d40a4409f89e226b4405812b096612e457c885f0b1a0cac26b405b853a000c151895b024e14b429780b3004a0b2c1028abb01ee05e404f805b0b5612fc286850b0b4207cc36986af0bf2101a04fc2a3086204441c1405b8546256c0868abb02f209a4138852500b6050c04a8211013e120413380b78c6a0b4a04fc2a312b6049c04a821104a22aec07b81970e1a09a44d082310b92099c1b08bc6812b13c443d405b8546256c0938251157603dc0cb872d0d8604340bc820504d209c4165805b08b2119c133809500fa0e7c2e682a70422262c169409584e200d4566405b847214b429783670bf202da012c00307b60ca4150814b1302049a001c2f50296049c246829d091e084417a826b0a5214ac0a58127097608ec0a181d50be206841688253083a01e40018269076e0094011821104d613740ea825306b6)))) (q (q (q (ReplayFast.packedGroup 6 0xa7410884bb0836099c1d2808500fe136416980af0a8a162c1a1872d130a014c12280c480a707340298230815f02bc0a181ab018502161a8834b095a301413f82d30b1a139401680af086e06ac0a1407f8422099c1d2829d097616742ca817b0a8a0b4c272807f08a2050c07f81ab086d017e108836b007e000c012829d0a4a0d4c27e82c5166a16740bd80d704ce0c5402f807f8b9615fa02fcb350462151429283530976049c296852f0166106c1b581c905960c6422883390286071c07f829301b210dc51f807f026e119c380869112fe271436a8613010a017c5bf840d0191035e27e83530b3a05ec59a801b058a172c1e889c080d300942e88068811f0dac0e48071039e113a034c36b007e000c292808f069601a42928003007e023c02080d7004a11440a1826701de037c108801901f203fe1a5859506720b4c01684330622119c0e3826909ca31d207cc35909b213f4169826906862b543968433157603dc583825081bf000c1a585250ad613c42ca40d7853a12ec0138210811f009414e805b80b612ec047405b84ce035c1ac805a81af094c00189ad04a2094c06b80f70a4a000c01282670b96050c06f8bcf0b9e01b206fcbfb1855035e01f80031576110c4d0802a80db00641088003024e0ca40cb82690e5a11da02dc0250b96016c1284069896a0c9413b8a3280b7050c1338205007e0094001806901ee2aec10d812700b60b4c0368231005601c40e7841b13722922036c3510b9e04cc4eb8211096a09a42728ad5086501a61b581c9040a0094602803f00060a740f5818319121ad40348b1d046204cc0ee8a2d007a088c0488aa7023501a610289d506a2112425a813304621924169403f8006258c01285cb004a049c03484d909fa13c4108801d00da0b4c2e8814300b609a40018025049a05ec0e6803f00860a7425d845904ce0fdc1a18c750e5a094c218802b018b03dc0cb825080db0a7425d826908b2000c012826f0022050c133805b18ea094c036803d069610f40d589ad07422abc1c8406d889606ac1d0839103ba04a2034c003004a0a7429285cf0422029c60280690a8a15442cb814302f61ca2034c0250a4a000c0538c05053a049c2e78211097614b429780b308b20b2c034803d02f607342ce859704620d4c25284a90ae209a4128810d005628b413f814301ee0b4c0d98205032e1394396877718a60d0c27c82af0c26099c155823d07ae10ec072806d06d2113a053c34b06761652034c29d042212ec22c84870896120c60c814304ce0b14169826909ca06ac63a83910042094a02bc05700a2301202bc06900ae04ac13e81af023501a607b8069018a04ac053827f096a050c2c68728818b00f406b834b1a59029e3048127025609f425a84b303660d4c1d0825104d21cbc0cb82530e1a0f241338047011f173c108406980ae018e067802c80af00f4028c34b1a5a00b2015c025053a14941228b25024e172c297852d0286016c0fd8251164a049c132829d15760b4c11881cf0b020b2c2e785d11472084413382690976139400a83430e5a1cd435b866117d208cc0a7402789e2202a012c003004e030c13882510302009c0ea814300ae000c0158963024e016c14e852f029617ac0f5802504a60724165852500d2089c04780c50462014435d894f0e82036c06f8131014e202c10884bb084e0d64133843b0826103c0318b9913520a9c1cf83d101e3322c18440df81b6025401e817b03d20a0206dc0d30896104a062c1d5028617ac0998095018a00f422581fd096a0d4455d40c5801e09a4099817b181e0d445c189b50ada097c1ea84d904222eec1334095869610f425a408f804e07540a1827100d2090411f822704a2015c001802b12c6049c0a5829d0596081410b807f04c60c64047813319b607f401e408f811e00f40958094811f05ec0f4827a80d3000c0158057004e258c093814b006a09c412881d50286016c14e802504a607242fd818112c6049c296852f03aa050c2f582cb0a4a01a40288193046201cc099800f00fe09a4341806f011e0d6412f8267087612ca047c1810326014433d85b10ffe1c043658459034e12cc08185f9074209640478295147d01be25f825880d307540a185eb03d60b2c35d86b50e8225fc4988613034a069c22c807d00c619ec25d821109e2202c069812b0492046a031c5ab06be0d7420782dd0a320a2c0ab4057804e07540a1802b0006015c030c621056d01662788c7e804f00ac001802700af0874093403999b600f2013c02504a60d6c01581eb039209c4001829d059614940a5852f0846009c0a182d300b200e403f869100de015c098812b1016084409e80610e5a1d0c4d484e5054e09a41a98d4f038d015e14e8271004a072401581eb04a60d6c0a5852f0846009c0a182d300720b2c03f869100de016402d85f100061494034880b01e6015c36e806304620314133846708061004064850b17bd031640585f710be036a02bc003093600e402c8265053a14b4165852f026e1a6c0a58271004a072401581eb04a60d6c211802702860b4c03f869100de149402d8069101603cc09185f70be21a2c352870d0eee015c13480c504ce217c06d82310c72094206dc24919da0f541a884b303fe105a062c35b08ce0e9430982ad047e098a02bc0590006052c14e8271004a072401581eb04a6) (ReplayFast.packedGroup 6 0x1c9c0b787f3020200d40ba8a6105261e6442088cb120e223c20e835b16ea0dbc25f87010e121b5435f8ae3033a0fe42e6810b01ba13a20c3c62502f307240248ac10a7a05cc0b787f3020200d441a88bf11da0d6c558844d11d505be011803b02de14f4226817905a205bc0808253083a07242e8826706c2094429e817301ee060c560829d0e4e084425d81e1092213f453240cf8422006425d80ce82f305bc2e88179030e047e02a811e830f008c01d816f0ba2173c0bc8ac10a7a05cc08085cb02e905e60b88ac10a7a05cc0808835119e214460588ed03a20d842db8ab10b9e23aa0bac71d0b6e1894483884117fe232c47f839d06b62ac20b9ca93004505be2e580ac8203008c20289b1087e277a06fc6fd04fd012601180df03aa182c02a80490076258c569816f0e3a061c0b887e30b9605e40b98793107623e446a887115620714080890082e7037c02a80230092258c0b7871d030e05c40ba87590076182c3f181d50c7605ca0c3c5c901bd05e601187f3049611520b9c6b710d60604545817282eb259431d83ea82e723ac0b088ec82df171c06f416583a62dda06fc0df01590566207841316ae32d206ac8d106c203520abcb1b077d05561d888b282a703d42318b6c826f060c23389850d6e1b3c36e8b0706c603fc57181db09d204dc2d082e10a2610340fa41098a1e1444274820b03dd03be0dd8467047206043ac8757130a1b3c36e836312fe24c44e280ff03b6184c19680e10bd2155c105842881cb0d6c55040e181122f9a06fc963004500de1b080870fdd008e06f8a73170a03bc01180370b92097206fc0ef0b960de419080df04e20adc10e80f70452059410880ef006e094c01a802300aa07540e4829d097617240ab40df81de008c01b85c902a9008e0848023078605cc084826b056e190406f400986b626141b8836f05761b742f880e1052e0022070c5f106b6261436e82bb06e20d3c085869312b901ee4c280e5057601ea06fc10905a20c840848271056e03bc168821d01ee08a44f7820503aa037c02a8181006a09ac01b825306b6072414e8165042212ec339844f02b21d0403980e0821303bc02a81d5006e07240eb816502a6354c0b9816f10c2224c44d889d03020d6c084416f82e618fc0b741738b9603ba0b7c15314e605bc5c2886a82df054c0ba816f02e603bc4d982051aa601540eb81d5006e07240bc875912ca138c41c835b0be212ec621417982a603bc4d9820500aa00dc0e48ca882eb03bc02a81810fe629ac435417382a629cc0b28b8511d505be0a98a73006e2e1445f415382a6126c1bc4169865e23e20a9c16501de01540eb81d5006e07240a988931132226c44f835b043a27bc26d80df10f208142eb818309cd054e07785cb06f2059407781d703aa00dc0e4821d0fe6054c31e8169064224020b4c8f906b62ac441d4153806e054a0b2c5c701dd055e10385f104e206041ad82cb04ce061c227838b06da08ba0aac09902a60e9c31e88d482a7231431e889281df03bc1a0414b90ca0ee443540e586b62614072412d91d613dc41a411191860ee447640e58dba0dc41528b7e80a70abc25d835b0562014c6208d2108d20392084cab11055041e1ad89850d6e1b74583837314ba076c105806e81ff0d6c2128ce481f3112c26040ef87860eaa073c5ed08d60c7c20040d988b22822063c0d10059014e14a82e305520a4201bca3100a6260c01b8053836a0de201bc5e500a601542228b210b9229cc53c822101ce24641d083df0b8e03bc01a8037018e122c06c896481df172c02940d98ebe1d5c4a78931190218f406c4053868211141d5853d00a503861658003053a151c0a940d3817e080a057c0af01a6306a063c2b7164208142228603018e0f7c497854301ce2462063c1d5053a17c4133836100aa060413482cb072208c40438ab5039606fc114840b020e1b0c36484650d9e1a5c0f88b97018e10a206fc5f50fe1037622d845f11b503661ec888881af1584164402f82660f7c01740cf84a60d6c0e485f10a0a000c16586730cfa1ffc3a0871b047a145c0a9842501c1032630580ac818b0d2c3a6852301ba08641998ba7096902be068874c813b0c2c263409785de1482047c459081d021628d800d005901fe2118094803f022c044801e80eb1b9c147839a80db1d8c096821904f901a65ce80750ca9016e10c8b9c8057034404e402589be136c1694003804a052c09380030a4a11ea000c00106e900960128525004e00ac30185cb05d5015e0b781730b2d014e30182ea807f119c620402b804a00ac2e58142805700ac093802700c100ae5c28002804f000c0298253135a000c02982530a4a2fec01285d1053a149400180570256009c10884bb00a6094c01f873b005603dc01282670b96050c036825080af014c129803f00061cec0158025053a149425a84b306960f2402d84b5069630141a8873b046209fc0bd805680a700fc00180250a4a0dac03480530c12049c03f84b509660d441a583a104a2301413f827d02f606cc0ee802d007a08c4015839501ee025c39780cf023501fe03485250006014c01f8025025604cc01580f7004e094414e8211097604cc118811d0c12049c0cb820f0d160b4c31c826901ae099c1ac808e80bf0d44016405380062e1401285cf024e01a401f8003004a149402f82690ba2)) (q (ReplayFast.packedGroup 6 0x1f8c46d818b1196126c1618279104609840388b5b0856028c0058327131d01762718097120e1e640c588cb09361604080820111720e04411812900e200543ac875f0ec21bbc4a7868d184a0abc31c80a501ea16e418982c9055612740658bda801b04b40ff800d0c360652006c111012e0144086800d049a017430d818901f225f4094405d80a204441148097049a003408682c304f20c5430d81af030e0a2c0ac823b037e01c427184bb00ba175c3ac875f130a07344a78221030a068c180800a812f14c404b86fd05750036088822902020034100861b035e05640c48c2709c61d7c4a785d10449093630d81a4801b14c4006411180a208a4086811111fe217444788cb0286062c0cb8759025222e4080822b91b60e9c0d8c4f30bad04a627083bd0bad04460288229022203dc0ff822b04a6099c1ac812704a2065c386810d025209a41d2821105620e5c03e8c4108b21b0c345820f030618440d8823104aa1c1c20d84b3023a18e416941b184a609a41268133074a049c0ee80b500ca2c2c03f8c050361080621d813307aa0802115c25101ee08ac093424d888209c2115c1970d86060c10885d104e208e42204129824e083c0c18211020208ac133829d004e0d6425d824d089e1dbc038816f025208c2088c0510452044417181250936043430d81cb036a06540d28189030e0a2c0a582a509c2175c3ac875f130a1adc55e86ef05fe067425e8a5d041610bc12c805c85c70444028822903fe043430d81b5032a0a2c0a58277045606fc25d8c890eae175c167c4e302b109e6061800e845713f41a980af0256112c06184b48403030c259412d8c3606d2088c22902020144086861b032a06940c4814b09c20ef42eb8757126205642ae85d10371040621d80c315dd014602881fe81f306540c4818704760cfc0df40df89c613844164051845210c4194811100a2040407b812704a2050c108826904ce065c15886ed0e5a0b4c27284f9053a14c406f853105a60ca4134843104620e445998293070e2cc407c8412820308a4028811108620ca424d8581021a04b40e5818b036a06540c4818702960a9427083b10bae1d643af87570d6e1bbc4988159003a157457181b9020206bc00a839914322ccc167846f05fa09e41a3412d845201440888329021a186c47f885d01b722e446d888f09c20ec40cb8bf680a30ca400e81110456014421880db007a05ec0568101048a00b41518d35070d0146218843d081e0ba402840df81f21cea057c53101bd02162e78270801b02bc1008219157602140068567025908060578200857702bc101410f8ed205ba07ec9ad026600bc55d802d07ea043c07e419f848a04cc01781dd033d00ee01d89ae826f00ec09b410980760422077c03b01dd01ee01d807a83c300ec0f04079807601e2011c0230745079e01d81e68553008c20b4031807600c2046c0230119070601d81c0851300ec14440e9804603a2152c0231a910176011805c854300ec49d429b80460ea213ac02304e90a5e01d87fe8523008c1f6428b8046319a142c03b06c50a0601d835484db008c136427b80762c7a13bc02307c9097e01183e084bb008c1ee425b80460f4a127c0230795093601d834c848f008c1e0423d80460d1211dc02318ed08ce011831c8453008c18b42258046324a111c0231975088601189a2843b008c187410d8046043210dc03b16cd081e01182fa83ff008c17541fd80761f0a0fac03b0f9507ce01d8b7e83e300ec58141ef80761a020f1c03b0cf9074601d867a839b00ec36f41cb80461e5a0e4c03b0801070e01d8408837f008c48241bb8076184a0dcc02310e9049e0118126836b008c42d41af804620820d2c02311910686011890a832b008c47e418b8046244a0c4c023116d061e01188d882f3008c1114175804608920b9c03b0a2905be01d85fe82b3008c41f414b80462232096c2ed0775041e01181068253106c007411f94821662088c3c9086210ec39d8c010ba2056206fcc1b0b2a165c1a580de820f060425540ad826202b2080c1dd02660f7c5168095025200f206fc17b007903760c080c98ba209c2059c03b123d01ce10b842d00e6093a03fc41b00fd011601d835916ce01145ba40ad8432037a027c0c301b500ee05980238046258c01d404d93121be2024c1dd002500ee011803b009a09742e48023009e01240a180ad009a0124128816f04e2060416880dd020211e407b845f019d013602480230192013414e40c98092094c06481d506b60724128816f04e2060416985f1020e09ac3e585c70421041e0ea85f100462b4c024825102de09c40c085c90a7a26cc2e389d504220c4426384bb09fa0782064c0230192013e02780ac819301240a18253039209440b7827103020b441658035053a17ac06480f7047202b429e8101083a0d6c22f80cf14c20a4c5ba836f020e12fc380877712f21b540848612819f033c14e40c98092050c06480dd8a7a05ca024c0230076012429e817302022b040b780dd04ba052c1d9811107ce17242e6839d02ea04b206ec179023e07240248ac1004614f40b9872702de1fcc080803501ba172456989b30b8e039420d820513aa0bdc1888187098e136427e85d70eb21d5c35b86df0cbe25dc5718193189e0a2403788b0830f221c4148ab1110903760c3817903920124560853d02e6) (ReplayFast.packedGroup 6 0x2c2c383853100ca06bc16283e9166a05642a28117038a02e40ee81b8811704ac1a98049030e13f40d2800f096a06bc391829300361d2416b402b8256126c194861b032a0624035818701d2120c015404989060f4425b403f879200ae4d684b2801b0034093814301ee01840868229001609440158269024e065c38686c3030608440a1804904a600fc133806380c60b4c00e81e507e209c2031c253024e08c41c0872e80930434114800b04a200ac1348127032e1c3436181830422050c024826708ce0d84158804707360e841c8807d0266017e169801d017607740f28270809308a4086800b04a2050c4d683c9024e083c0c1821116220dfc4e9806505460bc40c9805f0d761ad435c829d000600643a0876f097632240b983fb02dd00ae093820f030608440a184fd0652094c21181ff015e0a740018019019e12ec1fe400d80160434015841b001a01240da8195029606240c184e100c606941ad8129077a07f43ac84bd130a1adc1b7837105320964571815880c708a44d6802a8093018c006802b0452043430d88ff111e22e40cb8759025226b4465400d8056106c0058229021a0d4c27e8329001a01240da8085015e07fa042c14b0306062c0c3846704ee06940ca804f037e0fa425d804480930124031c61b10b9012600682290652043430d88ff111e236c4658197074e1d640d8400d84520ca4015841b0016043402488ff10ba223c465835b03fe062c1078329119613f405789070976113c64480710ed2208c0b78b350a4a00340084049845200ac20d800b021a186c0da814b03fe0ca40d2835b0306065427e80af037e058439682cf07de06bc02482248057002c086802b00c6015c04088ff01b6062a040c61b032a061c0c4806b89c20ec40cd804680c707fc02b82290056002c086806311fe062c3cc888f17fe22e40cb820f09c21b0c39687590bae309c09483a11046232c4e985d1005e2c44178803d10ee019402f815d1082241c4a284bb089e0abc11b80d680c70994015800b0452126c086861b039606540a5818900c606941ad8129077a1d643ab8761130a1adc498868d01fe00740ac855d03720fc40d78071082a00540be829902a60592031c3c906fe274c15182f100be06fc0ca85d1037213dc0ac405f8a62017660d851e805707fc0158229065213f4005810d015e003c0278057825a2172027c315009e062c028c88f10461cbc465404f862a039401c81830c36072c0ca8187035e069411d81bf08ce01c425d821b089e078c14b82b5041a082c38d81db07ad00e630d814a805708a40ff802387a20d4c5d284af026200443b1800d82f6027a005c229001600340938143004600e403040238452030c005800d024e094407b81970d86050c028800d0452002c011802b03fe173402e844b064a0d4403184128057030c0a085cd0896050c093802b0c420adc09583948047003412880f7001613c41148023009e10dc3b1880b03fd013e005800d024e09440cb86c30286013c028c231010a14e42e68266809f0034134800b024e09440cb870d09e208a42e6805d04ce094c1ac83a518fe0a9c198808f0725008e09380f7032e1b0c0a185cd04ce173c1388539046209e4011402b84f207fa006c00b0452003402780c30056015c278843d00be104c35380c68057030c51c84a7005a034401580510825015e5de84f1007a00e42e6805700560cc426b405789e21d8c02b817503f5017e209840f01a203c2028c43d05e500e602784f1177a00e40988050807313c45de803900a31d8c02f8594807310dc10c8095007100360ff80510116236c0c5885d111e065c3ac8bff001608a408684a7120e003441183b5010201ac45c408191b6062c0cb870d0d16083c3cc83530282232c3f180710e461c1c03981930146113c180841b0d6a12fc5098979010210e2006c0510452002c0c5885d111e065c3ac800d04f2232c45c896d1081022e2e6800a80d70f1c4204051825a002c114805103fd0176353843107be2cac1c140518c3617340c384a7029601440d2805d031209dc1458183037e072c24d810d02b225b43ac8757130a1adc1428abd126227140ce8ae3055a025c21782990b9e0dcc0dc806b159a056c1c6808b02720c4a04bc495147e0a64037405d86a609e40d785cf0372088c3e94051821a05040c48051035e01741e3815880bb01440d781870eae24c429c85cf03710146218814109e204cc39d809508960af463f400d886213c439d83350896202a005c1ff00a200341298211028609440888229021a025c14e801909760b4c02e826706b2002c13482b1074a0d0c27289eb0e6609ec22c869703020e5c138807d14d22b9455d825501860d44257400b84a60b4c02e826706b2025c14e84bb004e049c161835309fa09e41188315003601c4005868b0d861c3439680c904e203e416b82a70726116405484f881f30a7c55d8a68815309e418a84d5028e02a408e80c3072903260c0847c80170d6425d89850e7a2f6c5ad8a4902e6061418082870015017604b8027053a10ec080826909ca01743968ae10191017625d873d02e60b74061840e801b04440288229021a003442e81ff0316232c47f849b012e241c25d884109c6017446d87e3074e175c3ac875f0eae1d844c28bdb129e27143468185184a25c407c88b918820c9c081860081f3))) (q (q (ReplayFast.packedGroup 6 0xd4c59a83e9001e116420d8047024e0b2c12880f704a609c4013829d041e065c11c816f06fa1ddc117876903e206ec4bc86d50211011e3f980e5021a186c0e581b50296061c13b81a502b2088c0dc81bf026e012c02286c30e1a1ddc25f815b065a00ec04140418b9e003201fc18b00a2217201cc0f704a208c43978252805707fc00686a7045200e409580210b9e03040154039845200343538011004200ac55d847f0ec6111c0988cdb007200f42c88d2d066e016200dc01b0c3606d40c081b8805700340a080110452002c01083910b9e00ac0a182d3046203dc13381bd04e100ae3f98391021a008c30d885d11722104411888f03b20f1a011c18b0446006e30d8187035e2c3c0dc40118b9a00360ff80230422050c12882cb024e00340f5800b04520434008826708ce0d8400d82530846006413482b1074a3104597870d052a1b740e482dd05a613940d5829d00f614c4079805c8033049c12984230286099c2338251021a13f400c8231062a01c4524805b0e0202bc36a81f3017e00aa00cc251021a2cd400c8113005709241014019966a003c1f484fd06a6099c1b0814308ce084405783f7053a000c00c80a7066e1d8c00b82d501c60a4c0158777176606ea015c12704a6108c4c2899905820dd40c6816e8037002c011801104ce0d840a1846704220034114849b0b020ca413482b1003608c41c880470e1a1c4436e865d0dde253c01580f304920b4c27280150086048406981c280570ca413481430422099c00d839104620d8416984e5016206ac138829d048a0b34020401b86520122008c229004608440a18251024e0034005810d003609a40158253007e08c41c08071079a1c0438486d50d1e016c2988d3b009e0044095824905a60054052807d023602fc5a482dd0a41016e09383cd0e0219dc1ad821105960a740018019097602cc0e88173042a085c066404f8082306c062403f81ba00fc160829d0a6234ec17c8249009d00fe39686c3003609a406e85d104e20b4c4a284e515c2089c14e804f0a6234ec17c402b845200344d683c900b6274c37e81fa804707fc006800b0452126c2c0810d004623fc3cc885d0056236c1b0803f01e62104271805f11720ac41d885d70ebe1d5c08a865d0dde253c4e2887712d6180403e804315ca208a02fc36103160d4c27e83291196108c1d38c8707de175c14988230eae071c59a89c501b100fe46d83610f32062c47f803f117213841d885d70eb21d7c3ab89850cba1bbc4a789c512d618044ff807d08d2017c4658423127e09840328133016a21040ee811510ed017e47f88db11720ac424d85810092208c42080438c6e005409d816309a500fe46d836103160ca44658423007e208c27983ee807f062c19488cb084613f41a988db166a0fdc19b8841038e138c1498c868057008c42e818b11fe00340058229003622e4270802b049200fc02788cb1046108c4aa402b804623fc114800b001a006c45c84e110ba062c086802b1196108c1ad812907de1d6441186b70ba204cc17c887719b606041028190804704b4005810d0046010c0404049833e007407e404380460994006800b0452126c086804301e6092401f804f0c3606bc0e58195031205640d28c2709c20d6c3b083ef082a1a342128295009218e2027c48302560f540498ced0966046c1a880e30551010e0118265001a002c114849b021a186c0e581950312138401581a506b604a41de87590ebe1d844c2894f0d1a03fc02181af082a0a540ac8639002a059407a804982460214065869c8087174417c82250086010660d803d0dfa05ec0568763023d00ae4d6802a80730a0c13f824503d100ae1e4805b13a60e0c01e86fd02f602ac0568076804708a400681eb001604341a984fd0652186c0e58195034a006c0c3827708ce008c29880af058a03cc0ac854509c6175c3ac875f0eae26144a78b5503460a9c03d81c708360a4c00782208047006c0c38467065209dc0d2835b032a072c086823b037e05642718ab10bae0c6c3af8757056a0acc4a7897f138a133c07d81ba803700e427e80230082006c009802b157609cc6c7404180460f4419484fd06a60b6416d82b9055200f40bd80ac80572cd40998cdb0021003601581270286018401580f7024e09440cb870d0d86060c1088143001a002c114812b008209a4024826708ce0d84158804707360e841c8807d00bd012609381970d86060c108814300c600fe241812b007d010609580f7024e09440cb86c3041e060c10883290072094c13384230e0e08c40078b35022e046416981e504e2077405a827d01da05e2015c1ff001a08a4086802b11fe062c42e888f032e1d6402088b909c204a461385d71196208c1d083b100d2236a020c8ff065200e411588ca805700ac096403982560d4c024402b801a08a4020800b021a00e40c1802b0c3606540d2804f031201ac0c38483010a06bc1ea8093057d02165f58128809f00ac30d81a506b606540e5812b06a613f4024818704ee119c027841b010a14c416281590a8a138c0e2893f07de06e403281af0122077405a404f8306022c105820d02560d4c0248187032a09dc14081a50396003c02781af0a0a01c40ac84e3127e175c21087590eae03ac36e89c50dea13a44b582e6811704ac1a9804904ee061c27e81a5032a072c045841b010a) (ReplayFast.packedGroup 6 0x106c1ac800d01ee083c008829d000612ec644810e802313f41f4800f026602bc04880b914722df2006c22906520014005801904f10016002805680170004114800d04a20b941288001006a06cc0058008801b08a400080350366075c0ab800b80262f52004c231039e0b4a002c71d000300042e38005024e003410980011aa60a7402a847503aa043410884bb003e099c1b081d10925001600085c7003e000400a80551aa607540868005030e06fc083819506c212ec0088189065209dc0054005800207546a98055001a007c002800901ca0434319826d075a218404c80271055001600f8015001a000402a8d5303aa043419480170b96008c319826d101a2244002889b112a218425d83610302073200bc021002b0874006c00100aa0434004801f001a099c13880150b8e07541b08d53053a11d410881610d86005c11880c905a5005e1088d53053a075401880b704d100562e381d5024e0b4420f826706c2354c001829d08ea09c410884bb02c207840f1870d09fa1c6c3b783af011a05bc11882df042a1b0403c400d803e00240008055021a006c0068187037200ac0ea8361020e354c0df84bb02c21b0c00881890062056406481ae80231384150400d8002171c00d801f0012000402a8d5303aa043400a8017001a2344460886d1032108c0c0804c801b0c54072802d097600dc0068181156200440f7882f00e226342118494801b2194404800d104d00de4338027106100b6461881b001a20e200bc1d501ca354c016878f06ae23dc46888c110da20dc1d38423030201cc00b88af12da13b43ac81fd032e0a24297803a802f04cc1a983e9001e06b400b836504fd00b60ea80e5005a00c409280df0bae1d643af87570ec205844a789c5030a06043c3886710ca218c0298826806304cc1a983e9001e2cd40d68017090a09bc19e8d14805b354c46187910c8a234c43788390062138c59a85d708b209bc0ae822c802b006c24d801f0012000402a8d5303aa16040868329006200b41c880370f1e234443688af103220dc0c08087078e13b400a82a10eae1d8425f8931138a1a340b380d5014a019c3294037872212ec06f85d70eb21d7c3ab865d0dde253c4e2803706c225c40b085d9030211a44048863104e0ac402140379152219c4098831027a1042016c01b00020f7c19a802f029223bc099833d04fe2f64016403191ee1e44469886f1162265c41c83b1022a175a011c8f711a621bc45880371035006e00f8009000201546a981d5021a05c401180e5003606e40df8181001600aa00dc0010b8e00040ea8d5300aa007c00d8023001209740728171021a18c44358835004f06045584023803e05c40008023004e00ae2e38194804f000402a8009037206040ea801f030e0d846a981bf021a002a011c0010b8e00040ea8d53003e006c004802304ba043425d80df0c62233c43588ad06c200c2011c02304ba043400081d51aa6015400f801b001212ec0b88631048e097c04d88170302021c0e0402389fa1b0200fc5c90001006e31888ec802320644028ab110350036211817680172ac40ac40098b960002002c759184d00060ff80410016004401580e5001a00040c5814310ba236c4658877074e108c002813f1046098445c808704ae0fbc38483970d1e0b1c0b240058002062c42e800b002200ac072804110ee0604465814311b60e9c03984230f32008c0f5800d09e21324114810d094e2104483800508b22cd445c896d0eb200ec2978008800b21040c5818102860e9c03984230f32001438687590eea2a744b68089054e22e41a981c7052628fc38086d5051a0722002c42303021b740e6803900750006020802b0022002c0008005024e0944118825304ce1c7c1384005862a006c30d8611030e06940d781b903be1c3435b82748003008c0f580410016004401580e5001a1324114810d094e001409382cb04a2094c1338271004e0b4c14e818108ce00041d2807300761b0c386877717ce0ab45a7801f02d608fc0dd403b88462664004821502dd0006093818104ce119c21182cb014209942c08269166a000435286c30e1a1ddc01f84bf008a06ec0d3803b0ab2007a022c4bf04ce119c0938227048208fc022831905c20fdc0e481130d5e1dc40fc816e808b007c03a82c8807f049c21182cb03c61c6c3b781db02de085c10a820903ee1ac439c866709de001c0a74001884606044c289990dba07340b781db0392085c10a806f0002042a002c0e509e21324086861b039606d40c38277034a06e40ac81bf0302119c002818909da25b40fe87590ebe1d5c25f86b70dba24c44e281db065a0384156819900de0e34189816b027208fc54a815102d90016233818105860d4c1f4800f0836011402584bf03ce001438686e9153e0a3c15380e7038e1c6c14989288073142c0e44023808200ac008800b0046011c0ff4023862a00e4011803e807300e40934023862a1fcc30d8022808f08a400684a70082002c008802b09e20434023818b0286217446d88cb1082223c10783a70846065c386875912da22e41a98b3508b22a7415381c7052628fc38486bf14b9011e3f980e5021a011c02481270596094407b825304ce09c414e820f0472108c2338acb06f90126072810d024a186c0e581b5029606240c381a502b206e40df80ef12d9011e3f980e5021a)) (q (ReplayFast.packedGroup 4 0x65c38682110b92099c4d685cb04e207541b08b5f04d20ac453d80210461003612184d2800b00242e38004801300041194005800204340018009039606d40ca81a109b608cc08381d5000a061c1b0871d02b2002c0dc81f5037e057c00685d704ee14742bb826f13420ed40d7400d827a1d643ab8029039a24c42a680330351002e000829a8013000c00082330c5e0a441278009103a20ec271800b0eae24c42e585c910e2032446a400b800220740e9810d184e175c4598be107e60c1c097844700ed0026000862f0f2608cc0ea824f0522000c086800511aa0d8438e883b0b9621c40c08009032e05a412d824b0fb615142ba8615038a04d40aa89ad1add002600084e30c5e04343ac85d7004204d2002c0010b9208ca001c2070003000400185cf0069000e00080350b960004002825100120014128800105ca002c00282670422050c12881270452126c0008035036616040868133077e28b40068269003a003c12980131332065c07b824515ca01b413e80910022081401e800300fe05ba009c359074a139415886ed0e1a1cb459e82ad08e21834269813b028a16e2008c001036600d40998a2d048a2b9413e8091043200f460d818e801f04cc1ef802f165602f2006c001006a06cc114800b000a099c1088251024e0434194800f04a6) (q (ReplayFast.packedGroup 3 0x9c40c08003053a07d41694003800a000c00480070b9609c412581d504221724133836104a2049c000810d001a094c211800f02661bc4137817f002209fc10f82191576296c04e401187d204cc0ea826f02fe0d24259895f015a0c34154400f84a606041338231062a292404387011262271408281d0801b002400280030b96172413389ad03aa0d841088b5f004206da003c005024e094407b81970e5a1c3436186a5041e060c00482110b92099c0ea800104d60b2c2e58271001e094c211870705a6009409e894503da089c11a8237001a15142a685830c32098c0a684590cca3104003400f800a0024001812704a2) (ReplayFast.packedGroup 1 0x411e8003001600d2001c0090b8e0014108800903aa00041358251021a172413383610b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307655 : (runProg 6 (evenMask 217) (s2307655,get4 s2307655 0) p2307655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h64 h81 h82 h114 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2307655 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4013,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2297,Z3204⟩,⟨⟨Z478,Z4081,Z478,Z478⟩,(R Z1638 u128 128),Z2414,Z3408⟩,⟨⟨(R u7 Z703 7),Z4158,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u6 Z1923 6),Z2690,Z3707⟩,⟨(R u57 Z1220 57),(R Z2165 u105 105),Z2859,Z3899⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4030,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1528 u86 86) u90 90),Z2334,(R u64 Z3268 64)⟩,⟨⟨Z527,Z4099,Z527,Z527⟩,(R u114 Z1733 114),Z2457,Z3501⟩,⟨Z760,(R u7 Z1973 7),(R (R (R Z2751 u85 85) u113 113) u125 125),Z3756⟩,⟨Z1336,Z2223,(R u57 Z2916 57),(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4047 u84 84),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1553,Z2365,(R u64 Z3284 64)⟩,⟨⟨Z587,Z4117,Z587,Z587⟩,(R (R Z1798 u67 67) u97 97),(R u114 Z2579 114),Z3572⟩,⟨(R Z919 u17 17),Z2016,Z2793,Z3806⟩,⟨Z1382,Z2239,(R u123 (R u121 Z3027 121) 123),Z3979⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4064,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1585,Z2386,Z3339⟩,⟨⟨(R u70 Z667 70),Z4135,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1866,Z2655,Z3632⟩,⟨(R u7 Z1118 7),(R u57 Z2076 57),Z2833,Z3863⟩,⟨Z1411,Z2263,(R (R Z3104 u122 122) u128 128),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4017,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1485,Z2302,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z490,Z4086,Z490,Z490⟩,(R u1 Z1649 1),Z2419,Z3432⟩,⟨⟨(R u71 Z714 71),Z4162,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u70 Z1941 70),Z2704,Z3715⟩,⟨(R u57 Z1232 57),Z2170,Z2891,Z3919⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4034 u84 84),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1535,Z2342,(R u64 Z3272 64)⟩,⟨⟨Z553,Z4103,Z553,Z553⟩,Z1748,Z2470,Z3515⟩,⟨Z772,(R u71 Z1988 71),Z2756,Z3763⟩,⟨(R Z1346 u59 59),Z2227,(R u57 Z2925 57),Z3953⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4051 u90 90),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1563,Z2369,Z3317⟩,⟨⟨(R Z601 u5 5),Z4121,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1820,Z2594,Z3578⟩,⟨(R Z973 u18 18),Z2042,Z2808,Z3833⟩,⟨Z1386,Z2250,(R u123 (R u121 Z3037 121) 123),(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z425,Z4068,Z425,Z425⟩,(R u64 Z1597 64),Z2395,Z3372⟩,⟨⟨(R u70 Z674 70),Z4139,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1880,Z2665,Z3651⟩,⟨(R u7 Z1129 7),(R u57 Z2083 57),Z2837,Z3873⟩,⟨(R (R Z1425 u84 84) u90 90),Z2267,(R u57 Z3112 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4021,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1493,(R Z2324 u105 105),(R u64 Z3221 64)⟩,⟨⟨Z506,Z4090,Z506,Z506⟩,Z1661,Z2424,Z3441⟩,⟨⟨(R u71 Z726 71),Z4166,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u70 Z1949 70),Z2713,Z3721⟩,⟨(R Z1291 u18 18),Z2188,Z2901,Z3929⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4038 u84 84),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1540,Z2356,(R u64 Z3276 64)⟩,⟨⟨Z569,Z4108,Z569,Z569⟩,Z1754,Z2483,Z3550⟩,⟨Z781,(R u71 Z1997 71),(R u114 Z2780 114),Z3789⟩,⟨(R (R Z1369 u83 83) u89 89),Z2231,(R (R u57 Z2929 57) u59 59),Z3961⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4055 u90 90),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1567,Z2377,Z3321⟩,⟨⟨Z616,Z4126,Z616,Z616⟩,Z1833,(R Z2618 u59 59),Z3593⟩,⟨Z1008,Z2051,Z2817,Z3840⟩,⟨Z1390,Z2254,(R u123 (R u121 Z3041 121) 123),Z3987⟩⟩,⟨⟨⟨Z437,Z4073,Z437,Z437⟩,Z1621,Z2401,Z3378⟩,⟨⟨Z682,Z4144,Z682,Z682⟩,(R (R Z1900 u69 69) u97 97),(R u114 Z2674 114),Z3658⟩,⟨(R u71 Z1146 71),Z2140,Z2841,Z3878⟩,⟨Z1451,Z2272,(R u57 Z3122 57),Z4005⟩⟩⟩,⟨⟨⟨⟨Z164,Z4026,Z164,Z164⟩,Z1510,(R (R Z2328 u105 105) u125 125),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4094,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1704,Z2434,Z3469⟩,⟨(R u71 Z732 71),Z1958,Z2726,Z3735⟩,⟨(R Z1295 u18 18),(R Z2195 u59 59),(R Z2909 u128 128),Z3937⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4043 u84 84),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1547,Z2360,(R u64 Z3280 64)⟩,⟨⟨Z576,Z4112,Z576,Z576⟩,Z1777,(R Z2487 u128 128),Z3566⟩,⟨Z903,(R u71 Z2003 71),(R u114 Z2785 114),Z3799⟩,⟨Z1378,Z2235,(R u57 Z2952 57),Z3971⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4060 u90 90),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1573,Z2382,Z3331⟩,⟨⟨Z633,Z4130,Z633,Z633⟩,Z1850,Z2647,Z3610⟩,⟨(R (R Z1027 u5 5) u17 17),(R u57 Z2067 57),Z2821,Z3859⟩,⟨Z1394,Z2259,(R u123 Z3086 123),Z3991⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z4077,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,Z1630,Z2410,Z3385⟩,⟨⟨(R u7 Z695 7),Z4154,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u6 Z1912 6),Z2679,Z3668⟩,⟨Z1187,Z2156,Z2855,Z3883⟩,⟨(R (R Z1475 u85 85) u89 89),Z2279,(R u64 Z3172 64),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4014,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2299,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z480,Z4082,Z480,Z480⟩,(R Z1639 u128 128),Z2415,Z3422⟩,⟨⟨(R u7 Z704 7),Z4159,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u70 Z1935 70),(R Z2698 u84 84),Z3708⟩,⟨(R u57 Z1223 57),(R (R Z2166 u105 105) u122 122),(R u64 Z2868 64),Z3900⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4031,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1532 u86 86) u90 90),Z2335,(R u64 Z3269 64)⟩,⟨⟨Z550,Z4100,Z550,Z550⟩,(R u114 Z1736 114),Z2462,Z3508⟩,⟨Z763,(R u7 Z1976 7),(R (R (R Z2752 u85 85) u113 113) u125 125),Z3757⟩,⟨Z1339,Z2224,(R u57 Z2917 57),(R Z3947 u90 90)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4048 u90 90),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1558,Z2366,(R u64 Z3286 64)⟩,⟨⟨Z590,Z4118,Z590,Z590⟩,Z1799,(R u114 (R u82 Z2580 82) 114),Z3574⟩,⟨(R Z921 u17 17),Z2028,(R u114 Z2796 114),Z3823⟩,⟨Z1383,Z2240,(R u123 (R u121 Z3028 121) 123),Z3980⟩⟩,⟨⟨⟨Z391,Z4065,Z391,Z391⟩,Z1586,Z2388,Z3341⟩,⟨⟨(R u70 Z668 70),Z4136,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1869,Z2656,Z3633⟩,⟨(R u7 Z1120 7),(R u57 Z2078 57),Z2834,Z3864⟩,⟨Z1420,Z2264,(R u57 Z3106 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4018,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1486,Z2304,Z3211⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,(R u1 Z1650 1),Z2420,Z3433⟩,⟨⟨(R u71 Z720 71),Z4163,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u70 Z1944 70),Z2706,Z3716⟩,⟨(R Z1237 u17 17),Z2177,Z2892,Z3921⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4035 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1537,Z2346,(R u64 Z3273 64)⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,Z1749,Z2472,Z3521⟩,⟨Z775,(R u71 Z1991 71),Z2757,Z3784⟩,⟨(R Z1347 u59 59),Z2228,(R u57 Z2926 57),Z3955⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4052 u90 90),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1564,Z2371,Z3318⟩,⟨⟨(R Z602 u5 5),Z4122,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1822,Z2610,Z3579⟩,⟨(R Z975 u18 18),Z2045,Z2811,Z3835⟩,⟨Z1387,Z2251,(R u123 (R u121 Z3038 121) 123),(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z431,Z4069,Z431,Z431⟩,Z1615,Z2396,Z3373⟩,⟨⟨(R u70 Z676 70),Z4141,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1881,Z2666,Z3652⟩,⟨(R u7 Z1130 7),Z2117,Z2838,Z3874⟩,⟨Z1428,Z2268,(R u57 Z3116 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1494,(R (R Z2325 u105 105) u125 125),(R Z3237 u59 59)⟩,⟨⟨Z507,Z4091,Z507,Z507⟩,Z1693,Z2430,Z3445⟩,⟨⟨(R u71 Z727 71),Z4167,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u70 Z1950 70),Z2719,Z3722⟩,⟨Z1292,(R Z2191 u59 59),Z2904,Z3931⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4039 u84 84),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1541,Z2357,(R u64 Z3277 64)⟩,⟨⟨Z570,Z4109,Z570,Z570⟩,Z1760,(R Z2484 u128 128),Z3560⟩,⟨Z784,(R u71 Z1999 71),Z2781,Z3791⟩,⟨Z1375,Z2232,(R u57 Z2947 57),Z3963⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4057 u90 90),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1569,Z2379,Z3323⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1836,(R Z2619 u59 59),Z3595⟩,⟨Z1013,Z2054,Z2818,Z3841⟩,⟨Z1391,Z2255,(R u123 Z3050 123),Z3988⟩⟩,⟨⟨⟨Z440,Z4074,Z440,Z440⟩,Z1624,Z2404,Z3380⟩,⟨⟨Z686,Z4145,Z686,Z686⟩,(R (R Z1901 u69 69) u97 97),(R u114 Z2675 114),Z3660⟩,⟨(R u71 Z1156 71),Z2141,Z2843,Z3880⟩,⟨Z1453,Z2273,(R u57 Z3123 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4027,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,Z1511,Z2329,(R u64 Z3265 64)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4096,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1716 u50 50),Z2435,Z3470⟩,⟨Z735,(R u7 Z1962 7),(R (R Z2747 u113 113) u125 125),Z3737⟩,⟨Z1322,(R Z2196 u59 59),(R Z2910 u128 128),Z3939⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4044 u84 84),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1549,Z2361,(R u64 Z3281 64)⟩,⟨⟨Z578,Z4113,Z578,Z578⟩,Z1780,(R u57 Z2499 57),Z3568⟩,⟨Z905,(R u71 Z2004 71),Z2787,Z3801⟩,⟨Z1379,Z2236,(R u57 Z2953 57),Z3973⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4061 u90 90),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1575,Z2383,Z3333⟩,⟨⟨(R u6 Z638 6),Z4131,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1851,Z2652,Z3613⟩,⟨(R u6 Z1065 6),(R u57 Z2070 57),Z2823,Z3860⟩,⟨Z1395,Z2260,(R u123 Z3087 123),Z3992⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z4078,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,(R Z1635 u128 128),Z2411,Z3386⟩,⟨⟨(R u7 Z697 7),Z4155,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u6 Z1915 6),(R u114 Z2684 114),Z3670⟩,⟨Z1198,Z2158,Z2856,Z3885⟩,⟨(R (R (R Z1476 u85 85) u89 89) u125 125),Z2281,(R u64 Z3173 64),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z4015 u84 84),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1481,Z2300,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,(R u1 Z1644 1),Z2416,Z3425⟩,⟨⟨(R u7 Z706 7),Z4160,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u70 Z1938 70),Z2700,Z3710⟩,⟨(R u57 Z1226 57),(R (R Z2167 u105 105) u122 122),Z2888,(R Z3907 u90 90)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z4032 u84 84) u90 90),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1533 u86 86) u90 90),Z2336,(R u64 Z3270 64)⟩,⟨⟨Z551,Z4101,Z551,Z551⟩,(R (R Z1741 u66 66) u97 97),Z2463,Z3509⟩,⟨Z769,(R u7 Z1977 7),Z2753,Z3759⟩,⟨(R Z1344 u59 59),Z2225,(R u57 Z2918 57),Z3949⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z4049 u90 90),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1561,Z2367,(R u64 Z3288 64)⟩,⟨⟨Z596,Z4119,Z596,Z596⟩,Z1803,(R u114 (R u82 Z2583 82) 114),Z3575⟩,⟨Z959,Z2034,Z2806,Z3824⟩,⟨Z1384,Z2242,(R u123 (R u121 Z3029 121) 123),(R Z3981 u84 84)⟩⟩,⟨⟨⟨Z421,Z4066,Z421,Z421⟩,Z1587,Z2393,Z3351⟩,⟨⟨(R u70 Z670 70),Z4137,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1874 u5 5),Z2657,Z3641⟩,⟨(R u7 Z1122 7),(R u57 Z2080 57),Z2835,Z3866⟩,⟨(R (R Z1422 u84 84) u90 90),Z2265,(R u57 Z3110 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1487,Z2317,(R u64 Z3219 64)⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,(R u1 Z1653 1),Z2421,Z3437⟩,⟨⟨(R u71 Z721 71),Z4164,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u70 Z1946 70),Z2707,Z3718⟩,⟨Z1275,Z2179,Z2895,Z3923⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R Z4036 u84 84),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,Z1538,Z2348,(R u64 Z3274 64)⟩,⟨⟨Z566,Z4105,Z566,Z566⟩,Z1751,Z2476,Z3524⟩,⟨Z777,(R u71 Z1993 71),Z2761,Z3786⟩,⟨(R Z1348 u59 59),Z2229,(R u57 Z2927 57),Z3957⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4053 u90 90),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1565,Z2372,Z3319⟩,⟨⟨Z609,Z4123,Z609,Z609⟩,Z1823,(R Z2615 u59 59),Z3589⟩,⟨Z976,Z2048,Z2812,Z3837⟩,⟨Z1388,Z2252,(R u123 (R u121 Z3039 121) 123),Z3985⟩⟩,⟨⟨⟨Z433,Z4071,Z433,Z433⟩,Z1618,Z2398,Z3375⟩,⟨⟨(R u70 Z677 70),Z4142,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1886,Z2667,Z3653⟩,⟨Z1132,Z2130,Z2839,Z3875⟩,⟨Z1433,Z2269,(R u57 Z3117 57),Z4003⟩⟩⟩,⟨⟨⟨⟨Z161,Z4023,Z161,Z161⟩,Z1499,(R Z2326 u125 125),(R u123 Z3254 123)⟩,⟨⟨Z510,Z4092,Z510,Z510⟩,Z1695,Z2432,Z3446⟩,⟨(R u71 Z729 71),(R u70 Z1951 70),Z2721,Z3724⟩,⟨(R Z1293 u18 18),(R Z2193 u59 59),(R Z2906 u128 128),Z3933⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4040 u84 84),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1545,Z2358,(R u64 Z3278 64)⟩,⟨⟨Z574,Z4110,Z574,Z574⟩,Z1763,(R Z2485 u128 128),Z3563⟩,⟨Z786,(R u71 Z2000 71),Z2782,Z3792⟩,⟨Z1376,Z2233,(R u57 Z2949 57),Z3967⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4058 u90 90),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1570,Z2380,Z3327⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4128,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1846,(R Z2620 u59 59),Z3596⟩,⟨Z1019,Z2059,Z2819,Z3854⟩,⟨Z1392,Z2256,Z3052,Z3989⟩⟩,⟨⟨⟨Z460,Z4075,Z460,Z460⟩,Z1625,Z2406,Z3382⟩,⟨⟨(R u7 Z691 7),Z4146,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1904 u69 69) u97 97),(R u114 Z2676 114),Z3661⟩,⟨Z1163,Z2142,Z2846,Z3881⟩,⟨Z1454,Z2274,(R u57 Z3124 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4028,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,Z1517,Z2330,(R u64 Z3266 64)⟩,⟨⟨(R Z525 u67 67),Z4097,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1730,Z2437,Z3471⟩,⟨Z739,(R u7 Z1965 7),(R (R (R Z2748 u85 85) u113 113) u125 125),Z3739⟩,⟨Z1325,(R u123 Z2202 123),(R Z2911 u128 128),Z3940⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4045 u84 84),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1550,Z2362,(R u64 Z3282 64)⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R (R Z1794 u67 67) u97 97),(R u57 Z2502 57),Z3569⟩,⟨Z907,Z2005,(R u114 Z2790 114),Z3803⟩,⟨Z1380,Z2237,(R u57 Z2956 57),Z3975⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z4062 u90 90),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1576,Z2384,Z3335⟩,⟨⟨(R u70 Z661 70),Z4132,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1852,Z2653,Z3620⟩,⟨Z1110,(R u57 Z2072 57),Z2824,Z3861⟩,⟨Z1407,Z2261,(R u123 Z3088 123),Z3993⟩⟩,⟨⟨⟨Z474,Z4079,Z474,Z474⟩,(R Z1636 u128 128),Z2412,Z3388⟩,⟨⟨(R u7 Z700 7),Z4156,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u6 Z1918 6),(R u114 Z2685 114),Z3689⟩,⟨(R (R Z1210 u84 84) u86 86),Z2161,Z2857,Z3887⟩,⟨(R (R Z1477 u89 89) u125 125),Z2287,(R u64 Z3174 64),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4016 u90 90),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1482,Z2301,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z484,Z4085,Z484,Z484⟩,(R u1 Z1647 1),Z2418,Z3427⟩,⟨⟨Z709,Z4161,Z709,Z709⟩,(R u70 Z1940 70),Z2703,Z3713⟩,⟨(R u57 Z1229 57),(R (R Z2168 u105 105) u122 122),Z2889,Z3909⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4033 u84 84),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1534,Z2341,(R u64 Z3271 64)⟩,⟨⟨Z552,Z4102,Z552,Z552⟩,Z1746,Z2466,Z3512⟩,⟨Z771,(R u7 Z1978 7),Z2755,Z3760⟩,⟨(R Z1345 u59 59),Z2226,(R u57 Z2923 57),Z3951⟩⟩,⟨⟨⟨Z315,(R Z4050 u90 90),Z315,Z315⟩,Z1562,Z2368,(R u64 Z3289 64)⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,Z1809,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3577⟩,⟨Z961,Z2035,Z2807,Z3830⟩,⟨Z1385,Z2243,(R u123 (R u121 Z3036 121) 123),(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z424,Z4067,Z424,Z424⟩,(R u64 Z1591 64),Z2394,Z3353⟩,⟨⟨(R u70 Z673 70),Z4138,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1875 u5 5),Z2664,Z3645⟩,⟨(R u7 Z1127 7),(R u57 Z2081 57),Z2836,Z3868⟩,⟨(R (R Z1423 u84 84) u90 90),Z2266,(R u57 Z3111 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1488,(R (R Z2323 u105 105) u125 125),(R u64 Z3220 64)⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,(R u1 Z1656 1),Z2422,Z3439⟩,⟨⟨(R u71 Z723 71),Z4165,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u70 Z1947 70),Z2712,Z3719⟩,⟨(R Z1290 u18 18),Z2185,Z2897,Z3927⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4037 u84 84),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1539,Z2353,(R u64 Z3275 64)⟩,⟨⟨Z567,Z4107,Z567,Z567⟩,Z1752,(R Z2482 u128 128),Z3540⟩,⟨Z778,(R u71 Z1994 71),Z2762,Z3787⟩,⟨(R u123 Z1358 123),Z2230,(R u57 Z2928 57),Z3959⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4054 u90 90),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1566,Z2374,Z3320⟩,⟨⟨Z610,Z4124,Z610,Z610⟩,Z1824,(R Z2616 u59 59),Z3591⟩,⟨(R Z977 u18 18),Z2049,Z2813,Z3839⟩,⟨Z1389,Z2253,(R u123 (R u121 Z3040 121) 123),Z3986⟩⟩,⟨⟨⟨Z434,Z4072,Z434,Z434⟩,Z1619,Z2399,Z3376⟩,⟨⟨(R u70 Z679 70),Z4143,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1892,(R Z2668 u50 50),Z3656⟩,⟨(R u71 Z1144 71),Z2138,Z2840,Z3876⟩,⟨Z1450,Z2270,(R u57 Z3118 57),Z4004⟩⟩⟩,⟨⟨⟨⟨Z163,Z4024,Z163,Z163⟩,Z1500,(R (R Z2327 u105 105) u125 125),Z3257⟩,⟨⟨Z519,Z4093,Z519,Z519⟩,Z1698,Z2433,Z3462⟩,⟨(R u71 Z730 71),Z1952,Z2722,Z3733⟩,⟨(R Z1294 u18 18),(R Z2194 u59 59),(R Z2907 u128 128),Z3935⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4042 u84 84),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1546,Z2359,(R u64 Z3279 64)⟩,⟨⟨Z575,Z4111,Z575,Z575⟩,Z1769,(R Z2486 u128 128),Z3564⟩,⟨Z787,(R u71 Z2002 71),(R u114 Z2784 114),Z3795⟩,⟨Z1377,Z2234,(R u57 Z2950 57),Z3969⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4059 u90 90),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1571,Z2381,Z3328⟩,⟨⟨(R Z630 u69 69),Z4129,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1848,(R (R Z2643 u83 83) u113 113),Z3609⟩,⟨(R (R Z1025 u5 5) u17 17),Z2060,Z2820,Z3858⟩,⟨Z1393,Z2258,(R Z3076 u59 59),Z3990⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z4076,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1627,Z2409,Z3384⟩,⟨⟨(R u7 Z694 7),Z4153,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1905,Z2678,Z3665⟩,⟨Z1181,Z2154,Z2847,Z3882⟩,⟨Z1457,Z2276,Z3158,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 Z255 6),Z4029,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1523,Z2332,(R u64 Z3267 64)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4098,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R u114 Z1731 114),(R u64 Z2441 64),Z3472⟩,⟨Z745,(R u7 Z1971 7),(R (R Z2749 u85 85) u113 113),Z3749⟩,⟨Z1330,(R Z2218 u105 105),(R u57 Z2915 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4046 u84 84),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1552,Z2363,(R u64 Z3283 64)⟩,⟨⟨Z580,Z4115,Z580,Z580⟩,(R (R Z1795 u67 67) u97 97),(R u57 Z2505 57),Z3570⟩,⟨Z916,Z2011,(R u114 Z2791 114),Z3805⟩,⟨Z1381,Z2238,(R u123 (R u121 Z3026 121) 123),Z3977⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4063,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1581,Z2385,Z3337⟩,⟨⟨(R u70 Z664 70),Z4134,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1860,Z2654,Z3629⟩,⟨(R u7 Z1116 7),(R u57 Z2074 57),Z2831,Z3862⟩,⟨Z1408,Z2262,Z3098,Z3994⟩⟩,⟨⟨⟨Z477,Z4080,Z477,Z477⟩,(R Z1637 u128 128),Z2413,Z3390⟩,⟨⟨(R u7 Z701 7),Z4157,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u6 Z1920 6),(R u114 Z2687 114),Z3696⟩,⟨(R (R Z1212 u84 84) u86 86),(R (R Z2164 u105 105) u122 122),Z2858,Z3888⟩,⟨(R (R Z1478 u85 85) u125 125),Z2291,Z3183,Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307655 ok2307655)
