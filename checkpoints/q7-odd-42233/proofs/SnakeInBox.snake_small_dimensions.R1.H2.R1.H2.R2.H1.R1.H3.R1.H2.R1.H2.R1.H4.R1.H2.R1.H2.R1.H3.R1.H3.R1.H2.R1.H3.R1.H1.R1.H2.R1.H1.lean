import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s1095578 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139651399532616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737953558553) (lf 1135030266232520860) (lf 3260687)) (node (lf 1234000593027235859) (lf 9298023808193998979228) (lf 1908841) (lf 3457393)) (node (lf 10671579287) (lf 56630687883331) (lf 132507192074417) (lf 13422878792)) (node (lf 8560118009301034107016) (lf 1540282755513507862) (lf 141304358756543) (lf 119858042454056))) (node (node (node (lf 1122437) (lf 138552827412566) (lf 1122437) (lf 1122437)) (lf 136902151184567) (lf 123710025195679) (lf 3473719)) (node (lf 30238650343447) (lf 106115691372719) (lf 132506789404901) (lf 3441023)) (node (lf 8264866511433774596240) (lf 128107132035269) (lf 1024101) (lf 17046757502)) (node (lf 385063) (lf 66526426882073) (lf 70926889590849) (lf 125356405981236))) (node (node (node (lf 6198790635083801870468) (lf 131956697071716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1414164371881811994) (lf 141302345490653) (lf 3424585)) (node (lf 7969822190145161576584) (lf 96718788228420168508112928) (lf 136905372803241) (lf 12483338298)) (node (lf 8412526040113757855876) (lf 15906513101) (lf 1144050660230742198) (lf 15302008932)) (node (lf 106114751783081) (lf 136903761928345) (lf 141304224751809) (lf 136351656640566))) (node (node (lf 1433735) (lf 139101174472891) (lf 128108474179749) (lf 3318163)) (node (lf 4093911069) (lf 13289160899) (lf 1135039063399170220) (lf 16107044869)) (node (lf 8486322021408760414342) (lf 53331750395977) (lf 139104127525053) (lf 117657945423896)) (node (lf 103366241058964) (lf 53332555817037) (lf 3416479) (lf 117660629778496)))) (node (node (node (node (lf 1204359) (lf 15301640276) (lf 1204359) (lf 1204359)) (lf 35737953542185) (lf 53332690034775) (lf 3375385)) (node (lf 84672462880915) (lf 35738356244511) (lf 57731273498665) (lf 3375481)) (node (lf 14966579351) (lf 118210990497987) (lf 141303419314353) (lf 14362402902)) (node (lf 1342104577880981538) (lf 14967054551) (lf 70927023841401) (lf 131952670539816))) (node (node (node (lf 73735) (lf 126458467762266) (lf 73735) (lf 73735)) (lf 101716973658265) (lf 140202699612367) (lf 3277117)) (node (lf 47832446984211) (lf 7084410014100092207262) (lf 136905372803303) (lf 1105925)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 827445) (lf 12215001142)) (node (lf 12819226791) (lf 66526426865737) (lf 70926621089889) (lf 138550545711156))) (node (node (node (lf 1286289) (lf 131956831289446) (lf 1286289) (lf 1286289)) (lf 12617998490) (lf 141302345490641) (lf 3375445)) (node (lf 50031738740763) (lf 106115691389089) (lf 9150666052579048063144) (lf 13422862408)) (node (lf 56628003282983) (lf 1062970472298815684) (lf 17249018089) (lf 16643981329)) (node (lf 132503030833321) (lf 1117015867454455960) (lf 141303956250849) (lf 109963645616186))) (node (node (lf 1695919) (lf 139100906021037) (lf 127558718357668) (lf 3473761)) (node (lf 14832345243) (lf 125907840344261) (lf 140203907735727) (lf 16912449541)) (node (lf 89464347826477860678582308) (lf 132506252353743) (lf 139104060407996) (lf 126454038577176)) (node (lf 1396149973103861782) (lf 53332555767885) (lf 3547567) (lf 131954281152576)))) (node (node (node (node (lf 1597587) (lf 16912449620) (lf 1597587) (lf 1597587)) (lf 35737953443865) (lf 69825498701911) (lf 3375401)) (node (lf 99516071190675) (lf 69823216705591) (lf 66527500755017) (lf 3473785)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 8892402629997261095088) (lf 15301927012)) (node (lf 11879686309) (lf 48934106603593) (lf 70927023808625) (lf 100067638165556))) (node (node (node (lf 1122439) (lf 139652607492186) (lf 1122439) (lf 1122439)) (lf 136902151184553) (lf 1843297) (lf 3440961)) (node (lf 84628054252200188107210760) (lf 9371810785588483047582) (lf 128108608430249) (lf 10201636888)) (node (lf 125905692565667) (lf 745549) (lf 2040023) (lf 688145)) (node (lf 1450033) (lf 66526963769369) (lf 141304359002361) (lf 109963377180726))) (node (node (node (lf 1679533) (lf 136355548954736) (lf 1679533) (lf 1679533)) (lf 35738222026797) (lf 9445746397716005191888) (lf 3408215)) (node (lf 120407060603027) (lf 9445602264933595545776) (lf 139104396091621) (lf 14362386518)) (node (lf 96218610196643) (lf 647239) (lf 16712016057) (lf 17046839422)) (node (lf 8855234388183685070992) (lf 14899970267) (lf 9482770506747171569856) (lf 125356808634426))) (node (node (lf 401425) (lf 139101174472885) (lf 57731273252903) (lf 3408231)) (node (lf 12684861589) (lf 1026932878448541828) (lf 1144046262788145326) (lf 1105937)) (node (lf 128104447402121) (lf 8265082710607389065360) (lf 210015311880254) (lf 139648178307096)) (node (lf 105015642742935) (lf 139103322218715) (lf 3178765) (lf 13422461000)))) (node (node (node (node (lf 73733) (lf 125358687682646) (lf 73733) (lf 73733)) (lf 106115288719541) (lf 69825364418639) (lf 3309867)) (node (lf 810733704834072708) (lf 106115691405495) (lf 66528037642313) (lf 3416479)) (node (lf 123705863938201) (lf 99135754527523827993837576) (lf 1024121) (lf 16643981319)) (node (lf 15906218149) (lf 66526963769431) (lf 70927023743041) (lf 12080283700))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 9150449853405433594024) (lf 106390194929471084095537184) (lf 3547567)) (node (lf 6789122479188201341064) (lf 96718788228421268288241712) (lf 136904835899593) (lf 12080685108)) (node (lf 125906229469349) (lf 663629) (lf 2089143) (lf 14630920282)) (node (lf 62126769446953) (lf 119311441666201) (lf 141304358969585) (lf 123157516910646))) (node (node (node (lf 1302673) (lf 139654620758136) (lf 1302673) (lf 1302673)) (lf 95509714830349899516968988) (lf 9445746396616225063072) (lf 3539287)) (node (lf 837756402579759250) (lf 9445602263833815416992) (lf 139104396091565) (lf 15301640197)) (node (lf 127005338427555) (lf 16040845519) (lf 2072701) (lf 102264782405656)) (node (lf 1482805) (lf 14765744282) (lf 3187075) (lf 138550948364346))) (node (node (lf 1450129) (lf 139100905971869) (lf 1612345848116068390) (lf 3539303)) (node (lf 2080595991) (lf 47834058006599) (lf 1657395039200673840) (lf 12080701492)) (node (lf 8560118009301034123428) (lf 6241820693) (lf 210015244501054) (lf 105564391079976)) (node (lf 31339772813353) (lf 139103322218701) (lf 3293453) (lf 126457259802696))))) (node (node (node (node (node (lf 1204357) (lf 14362001492) (lf 1204357) (lf 1204357)) (lf 66524816023607) (lf 1135028616763637916) (lf 3293455)) (node (lf 10134659219) (lf 1564735) (lf 62129454243941) (lf 3482023)) (node (lf 12819095707) (lf 56630687948871) (lf 141303419347177) (lf 688135)) (node (lf 483373) (lf 1540279456911376406) (lf 17114587327) (lf 123156577386536))) (node (node (node (lf 1220741) (lf 139652339056726) (lf 1220741) (lf 1220741)) (lf 106115288703145) (lf 122610245099727) (lf 3506487)) (node (lf 47832447000599) (lf 140200551866551) (lf 136904835916005) (lf 3473791)) (node (lf 8265006124671624773776) (lf 128107668906181) (lf 1024085) (lf 10201735192)) (node (lf 11879702695) (lf 53332287332425) (lf 70926889525345) (lf 126455917625396))) (node (node (node (lf 7379382255801213173892) (lf 136354743648356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 105016045559963) (lf 123710025212065) (lf 3457353)) (node (lf 7969822190145161560200) (lf 106115691421881) (lf 132506789159081) (lf 12885426181)) (node (lf 1368103) (lf 14832738501) (lf 2039929) (lf 15435874321)) (node (lf 132503030849705) (lf 1117015867454570696) (lf 141304224686305) (lf 138550679928886))) (node (node (lf 1695879) (lf 103916399665325) (lf 130307497435301) (lf 3375457)) (node (lf 10805813403) (lf 1613893) (lf 1135037413527748780) (lf 16107217008)) (node (lf 8486322024707362447494) (lf 62128917192781) (lf 140754468831452) (lf 119856968712216)) (node (lf 846777897163456660) (lf 68725987057755) (lf 3449251) (lf 123158187999296)))) (node (node (node (node (lf 1335431) (lf 15435874388) (lf 1335431) (lf 1335431)) (lf 35737953542169) (lf 69825498701915) (lf 3490073)) (node (lf 1220629) (lf 69823350956091) (lf 66528037642343) (lf 3408249)) (node (lf 14966841503) (lf 127007083520195) (lf 132506789224625) (lf 14630838362)) (node (lf 1417261) (lf 999917878962077846) (lf 70927023841393) (lf 136350717116456))) (node (node (node (lf 188423) (lf 131956025983066) (lf 188423) (lf 188423)) (lf 136901614280873) (lf 140202699612319) (lf 3309885)) (node (lf 47832447049751) (lf 9371810785588751548590) (lf 132506789404873) (lf 1089553)) (node (lf 11141415075) (lf 8560262138234951729288) (lf 696373) (lf 12482723857)) (node (lf 16040452263) (lf 66526426865689) (lf 70926621089857) (lf 139650057355316))) (node (node (node (lf 1679505) (lf 136354877866086) (lf 1679505) (lf 1679505)) (lf 12752216218) (lf 123709890961617) (lf 3391829)) (node (lf 50031738707987) (lf 141300197744825) (lf 8855486620552901755048) (lf 688133)) (node (lf 56628540153895) (lf 1695823) (lf 17249018073) (lf 16644186232)) (node (lf 132504104607917) (lf 6241869851) (lf 141303956250817) (lf 12482936890))) (node (node (lf 927837191354318982) (lf 139100906021021) (lf 129757741613220) (lf 3490145)) (node (lf 10805813397) (lf 918844288368394372) (lf 1144046262788341966) (lf 16912523388)) (node (lf 89464347826474012186542088) (lf 123709085556937) (lf 1153060608667254972) (lf 131951596797976)) (node (lf 1396146674501730326) (lf 68725987057749) (lf 3383707) (lf 136352327729216)))) (node (node (node (node (lf 1597603) (lf 17046683732) (lf 1597603) (lf 1597603)) (lf 66524816023593) (lf 53332690001951) (lf 3408169)) (node (lf 99516339626131) (lf 69823216705583) (lf 66527500754985) (lf 3506553)) (node (lf 53330676293661) (lf 1646665) (lf 9445818464107209818288) (lf 15435874311)) (node (lf 12685025453) (lf 66526426882133) (lf 70927023808609) (lf 102266661453876))) (node (node (node (lf 1237127) (lf 125359358771296) (lf 1237127) (lf 1237127)) (lf 136902151184537) (lf 53332555800657) (lf 3473729)) (node (lf 101715631349909) (lf 9371806279240076607646) (lf 136905372803301) (lf 11274616837)) (node (lf 125906229436579) (lf 745551) (lf 2039991) (lf 1187924)) (node (lf 35737416622121) (lf 66526426767385) (lf 141304359002353) (lf 12214501430))) (node (node (node (lf 918828892453732484) (lf 138554572243056) (lf 918828892453732484) (lf 918828892453732484)) (lf 35738222026781) (lf 9445746397716005191840) (lf 3424599)) (node (lf 120409073885339) (lf 9445602264933595545760) (lf 132507057823949) (lf 14630821978)) (node (lf 100616656707747) (lf 14966989007) (lf 16711884985) (lf 92369177608216)) (node (lf 8855301943827497320592) (lf 122060556427418) (lf 9482770506746634698944) (lf 126456320278586))) (node (node (lf 663569) (lf 139101174472877) (lf 196819561537606) (lf 3424615)) (node (lf 14832345237) (lf 1026932878649892996) (lf 1144045712428351662) (lf 1187975)) (node (lf 101716705222821) (lf 8855378520966094717072) (lf 1720445434923302974) (lf 98967321215016)) (node (lf 855785096552431766) (lf 123709890977949) (lf 3195149) (lf 117661166649416)))) (node (node (node (node (lf 172037) (lf 126458199326806) (lf 172037) (lf 172037)) (lf 101717107974313) (lf 123710025195735) (lf 3359031)) (node (lf 1237015) (lf 106115691405487) (lf 66528037642281) (lf 3359103)) (node (lf 123708011454621) (lf 99135754527527676485861384) (lf 991333) (lf 16644104312)) (node (lf 15906349229) (lf 53332287348761) (lf 70927023611969) (lf 117659824472116))) (node (node (node (lf 40134926082057) (lf 138553498501216) (lf 40134926082057) (lf 40134926082057)) (lf 9150449853405433495704) (lf 106390194929471083827036192) (lf 3211591)) (node (lf 7969714099905612644488) (lf 96718788228421268288241696) (lf 136904835899561) (lf 12214255621)) (node (lf 125906229502117) (lf 6241787981) (lf 1892567) (lf 15033171985)) (node (lf 97318524526761) (lf 136904298930377) (lf 141304358969569) (lf 125356540198966))) (node (node (node (lf 1433745) (lf 139654889193596) (lf 1433745) (lf 1433745)) (lf 106115557187765) (lf 1876069) (lf 3391835)) (node (lf 981871590655615122) (lf 1597507) (lf 139104127590605) (lf 15301910628)) (node (lf 127005875298467) (lf 1071978771065200838) (lf 141304224653533) (lf 105563317338136)) (node (lf 103366442524836) (lf 14899962010) (lf 3195139) (lf 139650460008506))) (node (node (lf 1712273) (lf 7084401006900703232156) (lf 196819494158374) (lf 3285391)) (node (lf 10805829787) (lf 56630151028807) (lf 1657395039200477232) (lf 12214919222)) (node (lf 8560081976655523119240) (lf 12544200349672429617172) (lf 17249067231) (lf 109962437656616)) (node (lf 31339772813337) (lf 139103322218653) (lf 3326221) (lf 131954818023496))))) (node (node (node (node (node (lf 1335429) (lf 14630469716) (lf 1335429) (lf 1335429)) (lf 31339772715033) (lf 1135030266232406172) (lf 3391763)) (node (lf 10403094675) (lf 35738356244535) (lf 66527500755045) (lf 3506545)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 141303419347121) (lf 1106004)) (node (lf 483375) (lf 12617996333166656798742) (lf 1153061708313116862) (lf 125355600674856))) (node (node (node (lf 1351813) (lf 123159932829786) (lf 1351813) (lf 1351813)) (lf 106115288703129) (lf 140202699612375) (lf 3522871)) (node (lf 30238650327059) (lf 140200551866543) (lf 128108608659657) (lf 3506559)) (node (lf 8265006124671624741008) (lf 8560262142083443769540) (lf 1024053) (lf 11275477032)) (node (lf 12819243183) (lf 66526963769429) (lf 70926889525313) (lf 131953475846196))) (node (node (node (lf 7379454313395251101828) (lf 138553766936676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12752224443) (lf 123710025179345) (lf 3490121)) (node (lf 1269787) (lf 106115691421857) (lf 136904835670185) (lf 12885991488)) (node (lf 30239321546787) (lf 15906480325) (lf 8121032793) (lf 15436226662)) (node (lf 132504104607919) (lf 1008925627905540248) (lf 141304224686273) (lf 139650191573046))) (node (node (lf 1433759) (lf 103916399665309) (lf 129757943210180) (lf 3408225)) (node (lf 10537361557) (lf 125907571876035) (lf 132507192058063) (lf 16643981317)) (node (lf 8486322024707295297670) (lf 62128917192777) (lf 140754468831420) (lf 123155503644696)) (node (lf 1499191) (lf 53332555816989) (lf 3482023) (lf 125357211287616)))) (node (node (node (node (lf 1597575) (lf 16107044948) (lf 1597575) (lf 1597575)) (lf 66524816023605) (lf 53332690034719) (lf 3522841)) (node (lf 46731190542357) (lf 35738356211743) (lf 62129454243913) (lf 3424633)) (node (lf 1318945) (lf 127008023060679) (lf 9445818464107210014928) (lf 15033491552)) (node (lf 401453) (lf 1777753) (lf 70927023841377) (lf 138549740404776))) (node (node (node (lf 319495) (lf 136354072559706) (lf 319495) (lf 319495)) (lf 136901614280857) (lf 9371954918370892693662) (lf 3350935)) (node (lf 7896026205551422750854) (lf 9371810785588751548574) (lf 132506789404841) (lf 1187973)) (node (lf 1351717) (lf 8560262142083443769480) (lf 2089209) (lf 12886089792)) (node (lf 16040583343) (lf 66526963769417) (lf 70926620958785) (lf 102266795671606))) (node (node (node (lf 1417373) (lf 138553901154406) (lf 1417373) (lf 1417373)) (lf 1548349) (lf 141302345474265) (lf 3424597)) (node (lf 87421711769747) (lf 141300197744817) (lf 9150634525732254580904) (lf 1089620)) (node (lf 56628540137507) (lf 663631) (lf 17249018041) (lf 16912449553)) (node (lf 132504104607913) (lf 1558297154291458074) (lf 141303956119745) (lf 117660227125306))) (node (node (lf 139273) (lf 106115557138605) (lf 1062977070777794724) (lf 3514795)) (node (lf 12684894365) (lf 8412634141899923931268) (lf 1144046262788341934) (lf 17046683653)) (node (lf 89464347826477860678582280) (lf 132506252353741) (lf 2089087) (lf 136349643374616)) (node (lf 11437260579666835849238) (lf 53332555767837) (lf 3178761) (lf 138551351017536)))) (node (node (node (node (lf 873787397950718084) (lf 119861129461846) (lf 873787397950718084) (lf 873787397950718084)) (lf 66524816023577) (lf 69825364451415) (lf 3424553)) (node (lf 99516339658901) (lf 69823216705567) (lf 57731273269289) (lf 3187075)) (node (lf 53330676293657) (lf 48933703852103) (lf 9445818464106941382832) (lf 15436144742)) (node (lf 15906250925) (lf 48934106603545) (lf 70927023808577) (lf 105565196386356))) (node (node (node (lf 1368199) (lf 126458870415456) (lf 1368199) (lf 1368199)) (lf 136901614182553) (lf 53332287299617) (lf 3506497)) (node (lf 119309428007061) (lf 1581121) (lf 132506789388489) (lf 11275378728)) (node (lf 99517413531813) (lf 745539) (lf 2089191) (lf 14362001425)) (node (lf 62126769446959) (lf 136904298930391) (lf 141304359002337) (lf 117659958689846))) (node (node (node (lf 647215) (lf 139654083887216) (lf 647215) (lf 647215)) (lf 68723839311931) (lf 9445746397716005126304) (lf 3473751)) (node (lf 120409073901723) (lf 9445602264933595480224) (lf 132507057823917) (lf 15033171973)) (node (lf 127005338443943) (lf 16040730831) (lf 136904835801273) (lf 98966247473176)) (node (lf 8855301943827497287824) (lf 122060556427418) (lf 9482770504547611443392) (lf 131953878499386))) (node (node (lf 1187977) (lf 139101174472861) (lf 196819561537574) (lf 3457383)) (node (lf 14832607389) (lf 1630279) (lf 1974385) (lf 10201653272)) (node (lf 101716705222793) (lf 8855446076609906966672) (lf 1720445434923302974) (lf 100066832859176)) (node (lf 1515577) (lf 139103053766861) (lf 3244301) (lf 123158724870216)))) (node (node (node (node (lf 303109) (lf 131955757547606) (lf 303109) (lf 303109)) (lf 101717107974297) (lf 123710025195727) (lf 3408183)) (node (lf 17044108140563) (lf 106115691405471) (lf 62129453998121) (lf 3383707)) (node (lf 123708011454617) (lf 128106595147973) (lf 991317) (lf 16912449543)) (node (lf 1062952877965025444) (lf 66526426882121) (lf 70926889590897) (lf 119858847760436))) (node (node (node (lf 79791760533807327459983364) (lf 139653010145376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 9150449853405299277976) (lf 106390194929469984315408416) (lf 3375433)) (node (lf 7969822190145161576596) (lf 96718788228421268288176160) (lf 128108474212521) (lf 12214902838)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 1892535) (lf 15033573472)) (node (lf 106114751783085) (lf 123709622395033) (lf 141304224751857) (lf 126456051843126))) (node (node (lf 1695889) (lf 106115557187757) (lf 130307766132933) (lf 3440987)) (node (lf 1286173) (lf 581699) (lf 139104127590573) (lf 15435874309)) (node (lf 6715398561535624495238) (lf 1712209) (lf 141304224653501) (lf 109961363914776)) (node (lf 103366442524820) (lf 1810525) (lf 3219847) (lf 109964048269376))) (node (node (lf 1543675923) (lf 9298023808194401632412) (lf 15638257831) (lf 3375473)) (node (lf 12819112095) (lf 56630687899719) (lf 13577380161131920359472) (lf 12483354682)) (node (lf 8560118005452542083208) (lf 1761367) (lf 17249067199) (lf 11274977320)) (node (lf 66524279136309) (lf 1135030266232520908) (lf 3162383) (lf 136352864600136))))) (node (node (node (node (node (lf 1597573) (lf 15033172052) (lf 1597573) (lf 1597573)) (lf 66524279136297) (lf 1826911) (lf 3424531)) (node (lf 10403111059) (lf 35738356244527) (lf 57731273498697) (lf 3252619)) (node (lf 12819095703) (lf 113812943986883) (lf 141303419314385) (lf 14362001415)) (node (lf 483363) (lf 1540282755446259734) (lf 2105473) (lf 126455112319016))) (node (node (node (lf 1613957) (lf 125358956118106) (lf 1613957) (lf 1613957)) (lf 136902151184565) (lf 122610245099679) (lf 3391803)) (node (lf 47830836371475) (lf 140200551866527) (lf 128108608659625) (lf 3539327)) (node (lf 319523) (lf 7969930299079227113608) (lf 827477) (lf 12080783412)) (node (lf 16040468655) (lf 53332287332377) (lf 70926889394241) (lf 136351522422836))) (node (node (node (lf 9887797121271134814212) (lf 139653278580836) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 104466222637210) (lf 123710025179297) (lf 3342673)) (node (lf 50031738724379) (lf 141300197744829) (lf 9150666052579048063176) (lf 13422362629)) (node (lf 30239724216359) (lf 15906611405) (lf 13872528070709319761976) (lf 16107315312)) (node (lf 106114751766697) (lf 1117015867454570648) (lf 141304224555201) (lf 105565599039546))) (node (node (lf 1695903) (lf 139100906021045) (lf 129757943210148) (lf 3440993)) (node (lf 12684861595) (lf 125907840311491) (lf 132507192058031) (lf 16644087928)) (node (lf 1384489) (lf 101553310987325458780586000) (lf 140754468700348) (lf 125354526933016)) (node (lf 1396149973103861798) (lf 68725718605909) (lf 3514795) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 16643981396) (lf 1335443) (lf 1335443)) (lf 66524279119913) (lf 53332690001999) (lf 3277089)) (node (lf 46732801155093) (lf 69823350956087) (lf 62129454243881) (lf 3449251)) (node (lf 53328528793625) (lf 8486466157489772093574) (lf 9445818464107210014896) (lf 15301640199)) (node (lf 499757) (lf 53332287348821) (lf 70927023841345) (lf 139649252048936))) (node (node (node (lf 581639) (lf 138553095848026) (lf 581639) (lf 581639)) (lf 106115288604825) (lf 9371950412022486253726) (lf 3375425)) (node (lf 84628054252200188107210772) (lf 9371810785588751483038) (lf 136904835915977) (lf 10200743941)) (node (lf 99517145063587) (lf 8560262142083443753096) (lf 2040039) (lf 13422960712)) (node (lf 1071961176731410598) (lf 53332287234073) (lf 70926084087873) (lf 105565330604086))) (node (node (node (lf 1679517) (lf 139653412798566) (lf 1679517) (lf 1679517)) (lf 35738222026805) (lf 123709890896033) (lf 3359063)) (node (lf 120407194837147) (lf 141300197695665) (lf 9150666052579047833768) (lf 14362001413)) (node (lf 56628540203047) (lf 5436465223) (lf 16712016089) (lf 16912621692)) (node (lf 7084346957107568115856) (lf 122610379350171) (lf 141303419248833) (lf 123157785346106))) (node (node (lf 270353) (lf 106115557138589) (lf 1892455) (lf 3359079)) (node (lf 14832378013) (lf 1026930679425286276) (lf 1080995317645164718) (lf 17046741118)) (node (lf 89464347826477860678565896) (lf 132506252353737) (lf 210015311880286) (lf 138548666662936)) (node (lf 12819308727) (lf 123709890977997) (lf 3211529) (lf 139650862661696)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 66524279021593) (lf 69825364451359) (lf 3457321)) (node (lf 702645114753925252) (lf 69823216672799) (lf 66528037642341) (lf 3219847)) (node (lf 87046200935750735069642768) (lf 99135754527527676485877828) (lf 9445818463007429755056) (lf 16107233392)) (node (lf 12684992677) (lf 53332287348809) (lf 70927023743073) (lf 109963242962996))) (node (node (node (lf 1630343) (lf 131956428636256) (lf 1630343) (lf 1630343)) (lf 7084382990303170461848) (lf 106390194929471084095537232) (lf 3522881)) (node (lf 101715631349897) (lf 35738356162593) (lf 132506789388457) (lf 12080021509)) (node (lf 125905692598437) (lf 1679437) (lf 2089175) (lf 14362484822)) (node (lf 62126769446957) (lf 136903762043081) (lf 141304359002305) (lf 119858981978166))) (node (node (node (lf 9961593105864873607174) (lf 138555109113976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95509714816837451367415836) (lf 9445746397715736690848) (lf 3490135)) (node (lf 120409073868947) (lf 9445602264933327044768) (lf 139104396091597) (lf 15033475168)) (node (lf 100617059360931) (lf 14966972615) (lf 1153058409375531192) (lf 100065759117336)) (node (lf 8855301943827363070096) (lf 122060556427418) (lf 3162371) (lf 136351925076026))) (node (node (lf 1319057) (lf 139100905971885) (lf 1612345848116068390) (lf 3506535)) (node (lf 2214846491) (lf 56629748359235) (lf 1657395039200673872) (lf 11275395112)) (node (lf 128104984289417) (lf 8855446076609772716176) (lf 1720445434923302974) (lf 102265856147496)) (node (lf 35737953558581) (lf 139103053766813) (lf 3260685) (lf 125357748158536)))) (node (node (node (node (lf 565253) (lf 136353804124246) (lf 565253) (lf 565253)) (lf 136901614297269) (lf 140202833862875) (lf 3424567)) (node (lf 30238247673875) (lf 140200686117051) (lf 66527500509225) (lf 3408255)) (node (lf 7084274890716363292816) (lf 119311039013061) (lf 991285) (lf 16912539772)) (node (lf 1433647) (lf 48934106505241) (lf 70926889590881) (lf 123157382692916))) (node (node (node (lf 110512261243017) (lf 126459138850916) (lf 110512261243017) (lf 110512261243017)) (lf 1531963) (lf 123710025212113) (lf 3408201)) (node (lf 7969822186296669536392) (lf 96718788228421268019740704) (lf 136905372803273) (lf 12482723845)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 1761463) (lf 15301640209)) (node (lf 132503030849709) (lf 136904298930329) (lf 141304224751841) (lf 131953610063926))) (node (node (lf 1302663) (lf 106115557187741) (lf 130307766132901) (lf 3490139)) (node (lf 2214830107) (lf 13356277955) (lf 1080994217999302828) (lf 15436128358)) (node (lf 8486285992611741450374) (lf 62128917192783) (lf 141304224522429) (lf 10201235480)) (node (lf 101167217803412) (lf 53332555817045) (lf 3227907) (lf 12885590080))) (node (node (lf 1812127763) (lf 9298010295745849426076) (lf 1071984270166769830) (lf 3441009)) (node (lf 14966595743) (lf 47834057990211) (lf 13577380161131920359472) (lf 12886007872)) (node (lf 8560118009301034123400) (lf 1540282755513507910) (lf 141304358887615) (lf 117659019165736)) (node (lf 35737953558569) (lf 1008927827197264028) (lf 3211535) (lf 138551887888456))))))
set_option maxRecDepth 524288 in
private def p1095578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e2495c14b08e924a61d1892786ca10da217c42f124b246c298874a9247166414788cb09512486350891f8d1e187a48ec6a10ce71a3c339491b8a3a1cca489c2910af110be399805d00b210bc399852d1225235632b866d0c451a3646a868c885f10b421783f10e9f148c3a749198a4e1d0248bc52b0e6524560518380922714743a549118a561c9a487c1b909f1178e2cd85e2921b0fc42b348b3851622ca485c5b30ac918de2d985628bd317a431b49098a661ca2483c36509ed24161b284fe9203085c2a348f1814623b614281e891d7149c39948e78a5e1d1230dc61b0d3a18222f9c5f300ad233e05181ea8c7b18f418b48af82220a3415f48ab845606022f8c24f0575179633a80a30bca18840f545d98be2011a2ebc5d90bad22760c18187079a031c0658335066221d2444c28b0ae9218e1b688ea84eb09d445746ed86820cf423246d58daa1b861fc84db0ac51b5645b85630aca0fec45746c786860baa361c34305e11aee03b807b0e6e1cf41da84568d6f2064241881a8ca709cc26d84dd0ca51ace3a385970ea11abe13984d909ae194e2ff80530ca309d42b342738ac6159413985ff87ee17fa327c3bd08ad192e13881dc8c8703bc1a388ce8c27145c18dc1a70a190c663418642803f0a4446e401d832e014a00dc6e5113a1abc00e81f5063614cc35d801b0aae007c35b852903f21b6425d86b2803f155c240852f0dba14c4367801f0032184c36585270db212e436382fd063211ca00dc52d0dda14bc36e85310d9e007c00d838d07820efc36586c70daa14ac32582fd08221adc361837f11561944456837a8637007437285330d760c6c35b852503ee1ba42e086c286370c6c29986bb03ea1b2c29185270dd21b642e086c303fe1acc43881390aba119a18dc5870d96148c29386e90db216f42d885bf0b8212e425186e10dda1b5436186c70dba24141d1831a803b1b9400e86b70a561b2a2f1c41109530a3c2b9401d913a1abc47685e30c2600741e083bf09521b1c36a86c30c9714cc297852d0d761b74376828f05fa166c324c41111ba11de44c837e82d71a3c329401d845a007400c85570a6614bc24086bb0dba1b2c29386d9097612e435986c702960bf423b888902d5184e116838d0aae1b2c1c889008bc7178c36a85bf0dd2148c36545e391da184c2c3889d0d5e178c36585230a4e1ba436c85bd0b62170425c84a30dc21bb448386c28bc7161c11685330a5e14b435d86dd0dda1b2c20885230a4e1ba436c85bd0b821b84361828f0ade0c6c34d86a10d8e17ac2f186110c3e24240f386b30286218a309c6cb071e23c2254c89d0d5e08b432483c1077e1b2c36386d50952184a324c5570a5e14b41e083bf0dba1bb436586c70daa0bf430984110c920dfa2f0c69d0c9d12a632585e10952239a484c01d0032123c48149078d8e1b7418d8905851e239a481c1b902dd240629386c709721b6247fc139096e119a47ec4d904ee159247cc27904ee23e247dc48b11c923e626b805291ef099c12248f584b6076a46bc365087518f6337869d0c792346208856e917f035c1ed48ab87ba0fac45e86e88c7f235c1bd431b803e00641b2848d11560c6a309c01f00360dec1ee83eb0dd2159c13888d0895318fc309801f003a006424084a902d60c6c3598365117d23ce0a588cc91e31b542df85230dd123be269805291db14c436746158d1e1852475c4d30a2d23a626b88ce91cf14cc35d4319863219da472c2fd08e522ae455857091c7120c23a48e185fa0dfa46fc2a3048d2376208857291b7228433148d9835201aa46bc64d087a23562f186668953007c00c848109520c6c1b286e091a709c42b548d18a561ada467c4d900a5182e336860a919b15c4465c6a10bc6187c0f3462f8c361a7431748c98bc61a32463c68d0d1e18c2254c4a909821b740a586b2918b0a3c0f348c3851e15c2460c261048d22fe26086e09147228c2b948bd84e2159a45dc27104320b4a45cc267048d185e2f28616916f137402948b58b2622ce2058572916319bc23a489f84e2088c0ed489d913a028c44f48af84e6014a44ec6cf113a14c437248ad8d32192a455c8a10c7922a611188a7827205e2452c5910a8e15c4451c68911431a7434d48718272076a322c5eb10e1179e346868f0cfd0c6618c85e70c89227e35d85330dca227628e86ca913715e444cc6530d1e1a8244bc5c30ac5225613882d891270c0c23948918d3a19ba447c34300a522362348467068a1354029488b82d22226337869d0c21221e05580a910f922160f3888388ea2206310887f8d0619d243ec14d029e176e2ed800090f7035c1ea4879814607a243bc14b03cd192632785eb0c9117fe1fa80528be717fc2eec0470bba17ca2ebc5d7000121d600080470bae1a542f848738d3a186a438c66f08e521be12d82468d2f0a442b84307860e0b822edc0570bb61a5c2ff486d8bfe015a431c139007e05f2430c86310c1219e10687ae90c7218c43381390f5e21ae109877490d3202c245880c90cf218c103820302721de2432c865102e0eb43f9486587320e743fa486383ea076c430c4970f5e08343c8449783fa080c3ca4485890a210c425848310a11216242883f09162102242c485092e212242fc85f10c2200c1cc880690c30e941c9881690bf203c40f838f1071217628d851d1011) (ReplayFast.packedGroup 6 0x66036802900310036006806a8017002c0354009801201aa00ac71700291bee38480148df31c1400a46f78dfe005237ac6fb00291bce38f80148de31c3400a46a98e36005234cc72100291a3e38080148d0f1be400a467b8dea0052336c7150029198638880148cbf1bdc00a465b8dfa005232bc70b002918e637980148c5b1bc400a406180c2005202fc05f002900de01b8014806b00d400a403180620052313c6a90029018e0318014806700cc00a40478c5a011a02bc66100ad17de33d85f68bbf19ec2ef40018d0e00022fdc68f0bf5020634c80808c1b1a6432d46078d32189a302c6390c19180e336865e8c0319b432b40818c0a02022fdc6070101015e30180568bef180402b40478bf6011a2fac5f5008d177e2fb80468003177c0004887868e014a43ec02b110d00b6016887c8c8701dc32146af8b8a1aba4c2c5a3130923e626888f8933f1654461499b846a26c21b3c2351351045e0378116860b00bc182403d80e60d9a00cc019007926662e089b2932f089c47a48958446265a363c5c111291b0e01386c68d3b009c3614311806e0c42187c037061d0bbe01382ee808b00c4022437780f60dda1b8c07b06e10dd603d837486e701ec1b940978046025a04cc0230131074603c81d0839f01e40e741d580f207520ebc07903ad047e03b811e824b01dc092404180620102021c0310085048603b812082c700d40b1415d806a0572056c03301590bae01382ea83a701e40e94141804a0502091c0770245058601a816082cb00d40b2415f806a057a178c02705e10bb601382ec85e7009c179413f804a04fa09ec02502791a0e01189ac8c3f0f043af420b822a082c15d41298e661b344d5829905360a7c409861f0b0e1a0c0e68129102209842b38565138e23a411883fb101e164c4034129839a161c38287330d9a16242c6880f100e08c429784c10252155a341c61f0b0e26ac14f88130e661b3440685910b16165c4078811100e08c434e461f8c3e203c4cf899b0c3f1ccc36682310c3e07342e589c7133104a61df83bb008605fc0c0812902c9187e11887330d9a187c40385cd0d06204434ec261136627242b38799131213744bb469b84c2243230fc231133220344d289ab05321ecc14f8813050614c440184110aee1a6c34e86630d421a3c30f82310e661b3413089c90ace1e641ee89270fe226c44e249cb9012146c40749c984c2265c2b2856711ea25441a3813500a5271e130864305b10d5628783550a2d27163af89c383f621e24e0c03f018526ae122825b04c226ac40849bf81c60b4a4dec3b10ebd190e2b286430acd17f62fe805693771464408499f8446267a2fcc0470cc217e24dcc41506fd0f8e1f1880493332044341c5210a4a2662340c6810d0619a24dbc93311a126d605181fb03d623541c249a58b8220444d58231132e26924d9c2610ac926c626289af8782155a4d6c08501ca02624d5c5250f3124c649884f8935300fc1e080c0934f028c3af49a59012146c290880f0b8220424d1c2e508c926862988802933f147c3cc499b9336203a497c4f70cdf24bc337499d8b2e113622684749337146c28f899990121e644cbc13911e9265617484648bdb015c2fe85ec91df13544774993852209024c8c6970ae2263e14587ae92a3013c02684de855b028c4a8898a85570ab403282aa931b24cc34b498b81460e7c1c146758cea15c24c4c3f907f6014a4c3c04f00a209ea4c2c365091a13da4c1c1df03b603c404b4981804e11a24bfc1ff12fb0a140f348d9806a23624bdc10307b525e6259846c92ef14ac4bac529101125ce38d806a92e314b429b881e9223039c1ec4695830a17ca2fec6950bf923e636d88f90f4124263998919122225c4492804912de1ccc1f8873d071e14bc3a2837d00f601d4379805d07ba25d439782fd0a5a1d444b98411121124461ee892512de01241f8873d0e6625c41c7852d0ea21acc208856f0d361a74331897308721cbc1e08723022a2444396497192de25c4399497589720cbc19682e506211936347864c92e71d1c3a886b3082224a24b8c6bb123119d633a86a29223170444a8910924b249439b496f8e9e1cca320c68f0c81189631c862492db04e4235496b90fe1952319c95f0c6525a649e869e92cf14c439b4965923a15ca493c397124d258e239844d923a15ba201c8c90a8d012e31286390d4e15c2024c0490096100c226895c926b102c49a495f8d061a02226c44d085e01ec03b80490096257c22b83fe92c31234472495f8092012c2df83fe92970bf41b28316921324dc1bf46bb89a201ec03c85bd0966145a226c42f129610c422689090d76257648d874a92b704e4253846892b30a2c2b8490992361d2c02580491296100c1df87230e6611341c687390a561c9c44a872d1212255e2968750921310544a9890892ab0bf423bc4770add254e0518201122a0a3c4a8c8d503d1225603c8077044e22524a7c1e9110e079a4a6c4a108c9252e024804b07fd252617e894786fe195433ac6830cea11ca4a2c49f0a8d250e1c089418cae19b4352856e927f236c21c468d822a16b421c868d0a8d24f634c865b113924ee13382488cd719b43354939822a245421c89378bc2198a49ac56f126713dc498c69b125f1a7433e48b18b520d941d684368bd706e40a588b10bd619f427c492d822a)) (q (ReplayFast.packedGroup 6 0x9d2357c0030d5d17fe00185fe911b000c44640538006014a443c48d12911be617e863d08e506560c981d2827f039c06c4045808a170447c4045800604fc13880610df2011411181d1032a1592022c271117a000c02281dd01e6221c04b46ef8dde19ea37cc2710ace000c13886f9008a249c09f85650c8e0d1c26f819903b51be60018271008a249c113867b0df21592493c2711412249c16c4a0984e203bc2b349798a4e18e209fc13f124f089c47cca2d0cf5190e07480da827f17141388643039a072c2b284d1027e076a321c0030b8a09c432182d88df3191c377c51b0c711b9e0ee81e1045604fa371c2cb11711b7e20884368d9b16d42b1434986d60d220a4c14908e91b1605180ae8d7b13042ab46b9882a15ba356c14302f9197e20a83808be704442f94627882a15ca013c40907010096268846a8007285437385330005008e10d81de800f1a84051891f03d9001613381e08007282435c865f0d8a1af40118007000a000c0128027050a189c0f0826714221a3a013c0270d9a1ab450a86e70cbe1b140038005000600542cc86ee804f28543738a23004e249a36dc39512291b3650486b903ea1be2356ca090d72197c3628023000e001400180250dbe247c3188a150dce077c0f0822b049a18b415c81b90d5a1b8a013c027004a12cc23446ad800e000c00286b9004600940f086ad004e1b3429185270d1e1b6c47c89788dbf001c00280030dbe285433d4a2d8a3a1aaa36fc6bd03ce282435c8023000e0014001802503be08ac316814b0a5e1b7a482c1b9120928ae0d682b08be307dc14285f08ddf14b437749b582960bf44da4a298b9612fc2ab4a27890211a214bc297014302840f44a25881615cc1e68283018a091a50ec5df0c51285e50b867a943714ac355465f800600140038a1b0d1e2874504865e9447001c00280030d550b0e0ef82c303c107ae31281ea941f283c32f4a2181560e0250fc42b07a12876011802504e2078250dc023004a146437385250d72089c0ef40e1857e038415c4121845e048220cc5b70ac90be620c82f8943310242714a178a3e197a50ac51d0d99284e35085728daf06e436b4a118a461b32507c5250d1d28361ca89529417238449b8928941314ac3664a078a461a3a502c52b0cbd280e07f8122924f149c36d47018b361044380488783ba076c2b28567012a066444344e38b5e249a15bc04f009a138a058c14b01460bf424a803b1316195432c86170c0a18940b680b1056e07b2500c4bf065d27fe18083030bb527f613b827900a5223e2b2856304ee09e4447401d8aca158c23380f5003927ee06983d893f30dbc19649f785be0c424fac36f08b127ce295881284ab095439041898342049c0c449f18272119a4f7c1b9093613f2343c73d0016002434349ed8cde13e247ac22511e922de25e803f065511de22f8461069100ce005800d00650be617c84768dff0fec2b346d18ce62392328c5cd077610bc25c86ff0d920fec328407380e601c427e464789b622da217c64700ee01ec21784588c8f01dc03d8456808f1b4439b8653102900f601e80470c8d083e10782090fd5279610889e493d7084408a82be86770a44360431785fa0c5a08bc33b022d27a6233846b09720baa4b1c2fb12c51c5e0398716934b0a2c307c24f134910ee21d83d08bef0f942fb420b8516093c10545f7818e0f3221dc10507b10cee2fb860e852b10ec19d843885270a54149886c93cf03fc21649e58516278e12a811505751c9e3938009001a002c32f43e387d60f8a4f0c00b0c59277e005867a80fb01f41c049dd883211da23cc49508f1276e2b3856509ba17fa4ecc4110701275e3f782850f89275608882ba93a70034004803493a3128423349cf8296248a4e6c4a508d127261f683e90bb90d861f48360938f0d941d78436938b1d0c38985f286c30d8421b49b38dda0dc24d8c1b9057126b625184b3131e0d94424465d8cba22724d5c9ab100e0e443fa49ab871e0e5c3f849a98bd21a9a4d2c1b904120ae24c7c4a309721fe24c0c2330aad230648a87be90eb032c43a48a580e601bc21d47639066206420488268e731ce40068009001601b2390c1b90da91c7e17083450686158a106c71f042608343b9471f8ef2083c3ca41fd83fa081c107879083fb1dcc0fe87748e371c6c38f8825082a205a38fc40b0822205238dc83d10461024418435786a60d5c196471786c60d7c2f9412181fe048238ac1ab02551c461ab82e08e1b0d5c18847018e121c02385c28b05221eba384c5730dfa263a382c10501b11c063e384a90f591bfe01289808dfb0a442b946fb80ca10b237cc0250046077a37bc06300be10b237ac8d503d51bce08480ac808701d402146f18de21dd410087528de308440ff87568dd71d8c05187b68daf0a140ff82b88dab0a140ff814b03ce18bc15c46d383fe052c0b6801907362452340c68109fd1b262e386d48d83122c45246b58b1a234200ac6e300291ac636886fa8d571b3437c46a98d8a1bda34cc6bd0de91a3e37586f28d0f1b5c378467b8dce1aa2336c6ef0d311986364868e8cbf1ae4343465b8d6219ea32bc6df0cd918e636d86608c5b1ad432f46278d82196a036c6d30cad01ae14c88c0808b1ab431c40318d5618b2010c0210061005e00b862680870084022404180420102014c0210085) (q (ReplayFast.packedGroup 6 0x16762ce885494cf06942894a658a4e204a531c009001a19b2530c7ef0b56215252fc00d0012002c35848c78762126c4638a4883a705fc0be819103a507460c881d094bb04ec4f7846a918f231c2a34a5984620b4416981c701de014a2b0c56114b1296e04a81dc94b3077404a88e88a131424281819c84db09bc136805294af102c1cd895294ab086c4f744df84e2076c2b288bd03320d1c26f4a498b5e06e44f5412f825e076a51ac5670ac6135e26b89da82a7056c0a984ce84bf097c12e8052946709ac518c26900a528562b3856304d6191a504c5b313c527962e189e4828b07fc0a288c493271a7c303899293ff09a412249f78a4214943d049f390720f7c4164049809228c24f7c04914650996024826493cb012450a49e3809228224f0c0491469000e024800293b701244ed46478092191a00ec0490039274e02489d284e70124139400b8092002a004c04900110036024800c91df012447749838092260a474c04911d1194e02486528d9301243644275809209d2357c0490d5d17fe02485fe911b0124446404180920102014c0490051014e02480528c87092412281030c85277e20488e0938b01244ed8565033207824e0c049001a277a4b9c049085210ac4b949b7809204e44f88469068a28ca4c4c7b9029620d24b7c28f03d125ae246867488a7114c22b833f06e5098e024826292cf012400689e092cb01244ed84d11329257628e87c092af0a3c14887ed132e1f62492c5271021246e1cb88e0922f15dc48e84749213259447148fb8b3212a2475c1b709f123661428203129d196e32d8856904b0124268899500391ad6118852f0f4614c43cd86b50f2e13142ab85c10f521d4629187988d6b1af43d282fd091a11cc118852d0f5621fc35186b50aae12ec3a5c7a10a4e1e623a3c6770c020e5c20888e08d6b17342e0879f0d6a1ea223cc14b08f11af611885cb0d790e1617e839f12c225ac1c244878202121a3a2c0d3049106fe0df85128bdf17bc024817500811d0611a89c08e7b0e3c20484368e6f07dc476461b83ee08243ba4487810e03621f3c48709061fea019c049001200ca1f1c52b0f4504961f1880707ce2092091c10d06cd02be091812501d600fc05f408f83ee0e3c051808f022a21e430d80ae8e670124005800d00121a3a0d5c1ab00b7012402d40b1873e02c2380c2b50e0110be100842e8d1b0ec434644ed8b2e2342275c04901ca014a200c4eb00d213b21fec3fd009e1002058c1ff01611cbe01789fe8c7b0e7431e449189222922394c59b13c91c962d389e28e471b744e2468d842a1a32363c5ab13dd082e2cd820a86c30e8c1b046b38a5a27ca03dc04900160024006865680f301240058009001a1aa202ec04911b1016e005898880b3204442d89d91041012602e805b00b2012448b872680eb09842b3404992ba1b1c03c8725009214cc0ff872880932574363891b0e9614c448d874b0e8e14cc39486b30e5e1ccc48487450d4223243a0816b00921cf403d80750e6e27dc19683c10e461d3c4ab47418d661cbc475874100921cf424084b90e9616b42a3474592ba1d1439485310e6e012439e852d0bc61d423a7c0a308221d3c4ec474780921cf4492874b0e660e3c4b347458a661d2c024873d0b5a14e429f89b70ea11aee0078133124d1ace4b788eb0e821acc35d895c8c7b126447d82fd0c791ace4ae852d00921cf43a383650a621cdc359852f091a1d12529c5c10ac5294646d86de936f234439b45e789ee179c2a346b38e8e012439e87510d6626da396c65510fe2392363c72d0d8e25ba455c49d120d01e64758741097601e403a81391155293e2798514949b172c4c04a1d84ce15a212bca1d04ad28fe1098546944716dc45e49f785ea012439e805b00b2017439b8a3f06fd17be50089f7065900662f780189427050409549d9871e2762244c1ff091224660a584750cf2189446249038b36102c254474f851e166c0b58a128093012439946d18da21a82108c41511c100ee01d821112050126024874e91cf025c0f04049809216fc4ae442f851e21e2024c04912b901de2958726809310bc39983b5077e1c8c1dd807b00ee012422a840712321cbc39b86bb0e8e288c473404987e20122525c5b50acd290606b8248924b29044924a49873a252251fc407081228fa523c115127d291606b83d8944712345114a438a521c9a061c0c30182020c0564a4187261cca51fc3d10e7128f619689f7065d28ee2c8856e947324ac3d64a3781e61b0c00880969467077c0ed80f1146509960ed826384c609940294a3583be076c233846901e20d14519c19b00a528c6115822d008128be29587908c07180c3524a23873e252250aca0907f6260c4748a1184d21592504c5670ac609ac47449fd8e52002c004800d0d31196e2d087ed0b2a216a2d0c5890b421fba1f6c72300160034004865a86c70d8c1f486de8227044c1f68438910f1e5c3d288870f351b563b987a30f221e943ca87930f3e06e42d786d4911f0c8c36140038006223a4edc00313f900ce00180328c8f000c323401d800600724e9c00313b509ce00182729313000c4e940618006018237bc0030ded017e001805e80c7000c0314035800600d201bc003006d23be00188ee9307000c4c449278006260a474c00311d1194e00186528d93000c36442758006) (ReplayFast.packedGroup 6 0x6740294af193ee2b6c1558ad9858e118429981ef07b226240ef85a0953b2a7456c85a50fdd2bbe400839110452bb640987f1101a200c405896b85fa25aa575c8011046252442749bb8a3a26ea53acae915d629d2044c09301112bae28c8ae990b21ff440f884b0da215c2573c7290a462b8a572c7c70f9a1eb43e487d30eee02c43ac4ae390061ecc3f8880b0ebe06a44064ae18a461aaa56fc7e10fba1f9c4b087e8849f093c12047518ea2204429587a88ea314943a84add8a46204a11ec0bb047929ae535873282a7054c4444adb8b060f42542ca850fd2169c41b4a9f8fee1eec41f881903521d9a1b8c321067a0dc2433c3a3102d16262c4867a858f2a7c1634497892e1f040fb87ea892f125c4334ad78b2620da2c0c855107a16a442c42c7924a160413982c70ad116061e889250b020aac29989ca952304fc2b449cb93962a1e293851d108516062c08562870b0e1442c858b10a1262604289889427214c3f685af107526d654888568b47168c42d88530b2e20ea13ec04f00a209f24c2c85b10a616643f647298ffe213441088530ede06a43e1459d90921e243fd87bf0ed626d440e43858b1216720d4c0a30709054e4d4872880bb054c4c2805d08c206a400580d502160f4a0d4c1a9025501764c2815300260bc41778051150e042c02e8ad7098a249450e8a1295b3162c54e4ad7924a2b5650e87a095a715a412183d895a31e1441f87bb159f15c4566c91d1255294e3d987df1012202c244877c930b054c5298461130907f60fe85469597147c564c52b101d2b0e29587ca930b2614564810b15852b261e980cf158701740954a538026294c1784aa78b7e24922e7c5cf0a251bfe37f881294df1dd4524875694a7013c4c2c98513ef042c08183d2930b003c4c2498981ca036213fc7a30f361e7c3d587a50f2e1d1c13f45a18b422b22432c8650ffa207c1cb88388b431494537459f8b4221642cf885a930b03641ec466f90b61134426463d86ca18f2162c9610cde261213fc7a30f3625843cb42218f0e1f4c3f3860f0f4507c605f80c101d602620b1c52b0f4d056e4c4878282a727dc230816300d2019c009800f14da0acc157815b02a627a4110804f01b20f5c2038423083a04ac0a181f114a6013c25c84bb008612cc0078481155a168c552827f03b6026455380bf071a0b12553ca81058909fe55685a304fe0e3455282c5858a148c226880a858b2a9c411415382c627dc033806914da0acc1578461058a054c1748a95158309d42b44ab584da29e610c81da82a7054c095415b88c2056c09542c580ce058c0348a6d055e27dc2308013001e120425a84a10d5e0bac02780d907ae101c20e812b02860b1442d884d0b421132162c2c50b4221642cfc59f10790b1653c851910b109fe13f82c501821aea4fbc16300d2019c009800f05e2013c06c89f7056614cc0b1806900ce003c00982f1009e03644fb82af152a2a662b482c70ac527de21483d68cb72ad442d452993ee14a22e8c819107e23943fb45a18b422b0c42b45a18b12164c41d44c38b42196a0b1ca990026058c25f84b305dd058e54c80130902130c25a8461096e12841758051067a29b40b18407083a0d642e885630b0e04ac0a18ac714f31134560420d841a151a2e8c0690ba20a6453c4ac790b229ee28e881282c72a642618a6d002612d4175804f094212dc2308069001e0a0c2408a7b07ae090c0b14ac590b2146442d44c39532004c17882ef00a20cf425584c315892af6226884a82c72ae4095814302c60a6455e8ac710fe11d45604ac78d462b1c564c8570a3e1ea2563c5a10ae12b161ec83d10486108c20e842906b201a42b485d105321502561c58d107117460e785d10a252b064258abf8a3a202a55ec8591577147c3d54ab980d2019c0ed81e1012e23d410e82b0825f08ac0974aad8ffe2ab44294ab78456076a55ac521108d14a642285290f512ace42d8821082220ea545ca8b10312ac641a841110352a8642a881d082220da54cca9900d22a7c23084a309762a82557c84f0fce20d440d87870ed213b44d48a48955b216c410883b109a1d1c4b04aab903a2aa64248aa3128d2a9e41e88011026213c1f58a0a954b215422688489547212417e87fa954314cc53c4a9f87b2090c2b489248b47168c42a858d106d168e2c585a310792a7642a858f0fd12a6e0ce81c7099d2a6653683d1083a2a3454a4a978a4a14ac4084a9594ee2a4e28c8a918a46203a547c81f082220e228dc41d0a362a362b4856304c21752545c41110652a0e0ed81e10452025a28dca830a352a2623e812a950f29ec492ca83124a2112542c5a50b461f8a541c5210a462022540ca8115061d7c1cd880695070e3c1ca87649503205c40183a70ec129fe4208527101929f6291880294f70f5c121856894f3058c0954a7790ae29d628e881094e714743cc4a718f621efc3de89850f7129be28c87a68f4325dc3d0451b8a36215a3d0c7a10f4d29b621483d08a37146c42247a18a361e82535c519138129a601681e68203148431c40ad84c61d12043c101010e02b213fc04f00a209fa37fc3a5072620f420d88228d93171c37f86c894c7002c53149119222191a2d0c5a10fd6163c42c487580a609b452d464f86de193a1ccc40907320dfa063c0c710e926c62d5821313611d761d583a90eb9)))) (q (q (ReplayFast.packedGroup 6 0x2bfe0de819c8677081c19d4afd88221f3210dc21b03b52be654a85630af60f42579c83511ca1fd24a5c7970f3e252c3d14af1903624543b44adb85d2276c54c4ad98a3e1e7a1d0c393103e203c1ca876c87270e4c40183a10ebd0c5e3d887b90f6a0d9418b49bf81ce26fa11cc87f08f102e611c80b8959f1ec447087bc862f1ec418b87bc945b27040058a2c9573202c401880712361fc254ec09315e91cee452873a94eb2b0c3c949898f660a143ef497b87d620d2451c13503b516963e3828f0f5904161e8810507b116264c481e08b07208442688e10ffd15fe14887b2820b04144c4450190721db41d3880e858f0a443e042c38fb20a443e142ab8fb21a5c3e1420d8fa20a2c3f240b38fb20a2c3f6405d80ba0d0c10680b305560b1c23085330a5a0b0c28082b113321622285c571123a15c4351895f09fa21243fd88e510391406285826304d21d42161c5ff0586014a163c20d016601741638925092309a42a48564858f17fc49240b3841a01741a180b305be0aac4e5846105ca2a542ff83f104d2274c285800d09220ddc16385010afe0d6a248c0b3041a0aac4e5846100ba2a542ff82690a1600344e9858705ca0b7c141848109421abc48584910562108c56c89ed15d1142e0d2819c89230f6c121819d0a161242161c0f305861d42280c2a508520032248c509033a23e4280835b00190aae085897a8167017410684810d3a1b0c23084a5097a12d405982ab07e22a52155c69d09220a8414182ab13da15f642c878b10962b3c3e04491868603d4132840500060b2c2ea42ab8532175454a85ff04d2274a059c05d0d3a1b0c25a84bd06421184447820d06860aac20f83f10ea20a7c151826304ca078411d857d0166115a166c26304910aae152829f03aa0aac3a885ff04d20672155c34301ea10142be80028543161c2cf86530ae508362d2846100ba0d0c106810b059a160c1508531092210741f983f1001a014c0d2819d0ea214cc13682aa8923042c24845cf8b82194a2b9c5730b9e20dc2cc87e28b9f165c2cd87e88ae720f442a85af0fdd130e40982af8a561eaa150c5830b4a0b34172820d02160174230834315b60a8426185ff07e210b40348ab9055d130e141848109860e1453a44c3850612042b984c30b4115ce08582ab11460acc21681ad034a10fc2e742a18b06169416682e5041a042c02e840708c20d0c1ee82830846106c0068371034a2bc42ff8a9d033a0a842af89db11f215cc2c088db10a2165c41c48db8b2a16443f4457393da203c42c87fd10a220e42b988db12512bc62d0805d0b4a0d0c106841b080a118407a4adb8b06169402e820d08c20d0c29d8adb15312b9e32989f695b7042c29e82ab11460acc136842d034a0674569c3f300a5160e2c1820c859b083402e85a508c20d0c36189e9096a160c54a85ff07e20b3454c4a9d95720aaa166c9db00060b1e16685d4841b0174163820c930b2a744c2496b95da148c3ff8821109a214c4b5885a959715c44094ac583c2076c10e809689872ad42618a7481eb03cc07a81e09147019c45142a98ffe2084426896110a508362d2846100ba0d0c14184810d86223c4f4831d094a12f425a82a9152a17fc1f883f710f6083455cc65304ea0b36166819c953327b4539c163101d27b628f8a728c1f14743e5420d90be17544fb8003158e15c435086a7119217a410687d70f1621443f5860f0f4d0b2616482cb08ad0e4e1d583930ec10aa61a189e913da17fc1f885390daa0aa2533c51d0d22202c3be87b310fe24aa36ac5b70ca50aa64bd82a9034a067412689db15961b524fbc8c70a3a20e442885af0fd5231e40688070b5e1f7a10ac215118d27b61a189e9152926d610e81de91f306b4533458d8b1a20ec2cd87ec8b1b163c2c687e2914701a4159487b8716121c1ed46fd801a0406004873300160402163c011058e0f6a2d2c05d0d3a0044163892507e20f6c0858583139614c4248c42d00d214cc15942c781d2040c06c42c384c607820fec8a10df901761618ad300ba0b1c23082c3153227dc24081fd0966128c25d84910a660ac42c4c9970ea1124652282a3053e29b403c89fd001a1ccc03d8967002a24ac0dc85a513d907f602e82c708c20b0c54c89f70506120443d849105322b6c1e884070b12291447c800d05ce0f6420e824301a6217c55c8053033a071c4da8ac5114607f256dc3d10846003400488f8892321ec4fb849105612a660d28a4507b2018412180d305ce2bca248c5a108c20f442038ad909220ba454c44918a7e291433d853d09212b661738a9983de0992248c6b10cc2124432b487b93ee0a9443d842912e629ae0068009145921ee15289f710f629b453542c395e22a6456d8af1058e118402e848115b22be425984a3097612e41e88751080e27dc1598283044e076c13682e700c20b0c0488a7108362b9a538c5a315ba15cc35086a30ce6257c57d8a710a46202c495877c95f71f0c426892b0f192b7656e885a95f327dc57882c708c20f644c482c30b4128e63e98a390eed2b664fb8ad88b13167c20e8a63001a00242c48732940b28143554aef95de204a1c2c38510b6215c2c8885295ef20d43dc892b0f052bd613681e095e30a0c56d83d1080e2bc42b1856907b2161c12680c50a922b1c2b9869f0c0e2bd428e82410f952bd612087d695e7) (ReplayFast.packedGroup 6 0x169e0d7853302c111661ec85cd0e0a169c071855508b124c6203838b119e0a861508924919f108c213800c854312ec2d182a08ddf0d64278438b883a108400643178b1a04ac1ec843b01a6233c18b85a3071610a4377800c862f12ac29688cf025610ec2c684ab062e01a4298842c862f10ec203800d0846249425d82a18a6614bc56e856f0d421a943358925090219cc57b82e305ca0cec18b8849131e202c150892891b7096c12248cf82560174255858d119e12ec49248cf88761074006852d07b2034c49287a18026128c17385330802058402981af0e2b064c12246ef924a1184173866f84be2bfc029458d8956163425585d1896624922d3c9bf0e0916362de85628b13163442d883d0b4e1fba09fc25f0489033e136813f03c2076c0678225012d04fe09f8588895704ac00884ab152a0f6421d8a908b431fc41d688068b3b22842f0856f1002208c4278aef11c114a63d988cf0ebd146e42885990fd5144e46d8a60896312c442c87eb0b3620e2258c4b10b2a164c3f144b1907a16b43f744ad85fa0e444a344ab82560f640698a9515aa0b9c518856887531f0414787ea86470ea43fa414186a60d64289412b87a20504296812a82af1e94295880c8257008c0a0812b0b0e158c1ec80d3148a101c191852f02ae168c20d8529090212ec25c85330086153c2a88099010e02fc2ce87290b1611f65778aea82af0504191812b0b0e158c0ab412b87a20504320812a85db20643fb88470ba21d1c41941598e8e2392095c1410a5a008c0a0832302b214a4203848108c2128c095814305da149433742ed8f5611343d14159948a283a0abc4b30a5105460a881ae8283050419187a082830504191848108c205640ab82ed153e158c2c383d10256050c20384c313da2af2176ca1f07a210a420f857b06e21c520abc02302b211840a0832305da168454683d1083a106c21081570a810bb619183d10af6158c2d0415980460c8c5228a168283008c191847d02b212ac25682ed148a01440a08a89142d0bbe498856e82b311f4011832305e20bbc02884b1148a10ec1e881410a6a1bbc28d812b02b2002a23ec02308c20c8c522847d02562812557c84f10922abc587c7e7051e1ef2586ca7d10412b4656787b484bb09741224a9f864616824abc7bb0fca0a3c5684927953e2102191c02300ba0c8c1a188e784c60912191c95706460e24473854f07850e261c483d091cf255c19182ef08c2008c52288e70aaa0efc49340b583c202d40ed4957804628744ab8924950b03541254715801604ac38a81a30a25055e00581570255299e24487b29427035421083d292af008c522846111ce12cc25184bb097227a44cb8043009e255c29983d1087614c42a88a030186249a4dec5231015255e4cb8a1d0a5a2c1c4c2853315ba25ac47a828f12ae148c3ef48f58f66148c3e148e78046287454a46c384b623d447340238d86077c34e8641004526ae5298527041b0834568486794ca211a37dc0690df50406030806300be0402422c84d108a1e343f684890f851b0e49281df83be008c25c86c30c8315242b143178ce611cc23a83171546207218bc6730c820c5c433814b05fa1dfa4bdc7db109e21543c787ef0e421f12465c14b040a0a4446586968b3b1fec40e87a50ed60e7c2ce48ad8ee624ac3c8488f8ee61e544bf879084fb089c13681da83bf008c23089e909721b0c230827d0ea21184113810503bd09f613e8751020a0782433c92b0ef51bfe3e885270f950e2e5428a12867726ac3f9886710050a864bd884c810707840ed822d012d008e24089cb08c2008c4478a9507e21b0c18e84a5097a12d445682a10106203c0b1885907e20d0c00185d5156a0b1a041ca9907e20fdc2ff8343000609dc2ea8ab506762bd40ed81f5044a025c041838b14ce101c37f856f0d4219cc28e89bd15ed299e533854686772ad442f860f0a3a204c405880d0efa0cec3d948ad9396008c54a86c3096a12f425283f108c20b8c24086d50a6e217c4fb88ad0fae212c3c587eb110614e43e048ad8daa17fc1ee8b090c1e2c2c4f682770a72078404588ac961728fc57c48ad8d161a24456887306f6202c44cc77d12fe1eca441c14b110625fa432c8390ffa2164432881f1602237444c88e0961314743ef4b0392fe08e4310497f829625fa57cc51d0ef9008e4e58af9152a158c2b4802309422c0c2ea827115312c0e4e5802315f22a542b185690b0e171c25384a1049a2c0c3eb885910a21e2c3f589590d4e17a436b853d0f812c0e3078a7b0a3a1f7c406877d15b70a2c37cc9b113522562011caf913962a542b1856915b6161c2408023161220e442c884b0ffa1f5c1718481101e0e8c37c84b70d5e1e2c3f58b0312b21a84339892b0a7e1f0237cc84b0ffa1f5c126848110a20d9437c881f07b20f4406284070a7e15bc4c987c0961321642c385c7160e2c0a011caf913962a542b1856900462b6c2c38481161212dc3578a7b0a3a1f2c3f8877d100e1f7c1458213075a100c5654b098baa09c44f6402395f2272c54a85630ad22b6c2c385c30b8e133c23082eb130e2c1c011851d0f9626245764023820a008a583c41b07a12bee14589b085572bec48e82aa960b1f3c4ac87e28afb2c0c42c440388061a82163c7d7058e15f24ebc9d70fb52c0e3eb8ae905161faa580ca8f10b1)) (q (ReplayFast.packedGroup 6 0x112423b41bf827a065c52081bf03960a7414d800c841b083454a8859004611ac0ea8aba841b2a54011846b03aa279435784b1096a12dc24081df10961e2c3fe87eb0f4e083c48c87c10a7e2a3c40f86d10add07ce12581af01aa002a0efca95004611ac4f681d5943a04ec2ff41cb827a065c12241bf860e018a0cec22510e9064e00489c082bf0fbc569412b827611aa090c5a1074a0c8a067c0f5158902e60cb8280811f11cc4254023802614bc00985350045017606a83da8047272c0958a9507e2004c02e802302420f6c008834308c2128454c8003019e175202ec9cb02562a542ff826907e20fdc009834308c2128425289d305d6175400886c31531004e047852d00ba023c139812b0686004c17984c5037e0fc42408373017214cc1b840d9841a211a05cc12b011e017424885fe811f004c4e5405d924a004e009852d025601741f882f103be0b94090801307ee0f6c2988343037e09cc25d801101b201940ea85ff08c20f741718373033a276c13f84c3062e14ac403841110050176009852d02560d0c090846105e2077c1728013037e14c425d801100ba12041ed80e901b2014c202806700ca03ec04785cd08a61554169819305ad023e4c281d5033a0934299897b055625ac291870b0f95004e009853905e2077c172805d0256048454a83f707e20f6c243801101b203ec29b86d50172133c1e1806500ce17fc23084ef0b0a157c541819d013205dc05d89ed101e25c43eb87eb0f821db43d38839050a023a05cc5b30395004e17881df02562a541f885ff05ca11841a183dd05c610ac25880b900261754167800313da2c02009c12b152a0fc417881df05ca02e41e1834308c2004c2ff801107ee04841ed80d900ca10ac07d848700ba12dc021815f0a8207cc1e4809904790f264ed8ac4817304ac1a1846105e2077c1728a950bfe00441fb812107b6036421580fb090e03141f882df10f614fc1e480b5013202e2215c6af04ea2a6a05cc4b1017212dc2ea8565049a27b442c87d70fd61f044c9895888531c2c4eb43778fb61f1c4cf87ac8173010c05c40b593b602d21adc77f103624ac3da42f185e214b454a812b0bfe01744ff4321900e0d943f842f188c20484095834305e227a400883db01d2014c18e875104d215244e9431d84c6020a178c2f108c20484095834300ba2a542ff83f707e209a44e985d50cde0ddc18e832108020d6c17288bf08510dde175837705be10041ed835b01aa0032214ca8514590bc62598461024204ac1a183db01d2014c54a82690a12274a0e3c77d02961eca090c12b068604840e384a3095e0bca13ec52b0f29071e13e81c685a314ac3cf41c782560d0c09081bf038e01741b9842905e60bc426282d0885304840e3812b068606fc1b9805d08c212ec16889e886e7168c139857285a3004c1f883f307162614029840105a106fe25981be838f048429881c686e326ac154c2a9109d0d863c488490f7e052c55243198a4e210218bc481097612e419d831706322ae429588870f450c6619d8aa90caa05ac18c887f0cce252c56f8af30a56138c3f84317903a200c40b87f30efe1f84494836503721a020e3c1c704fb14b409041c7824209f40e382a10a92000a154c7ef0f1e1f6c44187c4854325dc3a542738b8209ca0e3c12b04fa0fc42ff86fb038e048420383430902118425184bb097211f42b786a102d6173c0ea819d13b609fc2958ab884fb24940e381210256101c1a184b904fa0a84175427d824212e425d84a3038e04ac203834300ba12041f9841d08420bac029800d002611f4200856f0d4219cc154827d05a214cc4b58523131228e2168c1bd0b4d09f625d87a0838f04ac09084b3068606fe25f82f282831f243bd87f90f6225fc3ee4121824210940958a950bfe09f4467814107e20d0c4e584611532000c4ed8aff0ba906ee28e880c824305040958a9507e20fdc2ff827d068601740df858706c2000c090853504e612c2090c587099206ec41c88510b5e1fac0e381208377161c1b88581085210ac00681bb062e048613a82d502420b421b8c59115ad0d862c3812b07e22b9a18bcad90b5a16a43f441bf939605040958a9507e209f420383dd05c60b940df8535059f217c1678839101e207c425885114161ff2167c51d101a1fc440388030c7a202a0dfc12b152a0fc40a081bf0baa072e0018a98837f04ac54a834308c217fc13a8653033a0b3c0ed8a98828304ac54a83f1037e050435784b08283272c0df812b152a17fc13e8141119e067c0c583f1080e0f7424082e509421abc0e586e50e321d2441c880f10b2212c3fe87eb0ade0e8c4b186a50cd60d8408985f30871072e54a86af096e09f4172812b07e2101c24081cb0ade1a8428e88c90efa1fc440387df075a28fa0e5c1bf14f505060df812b152a0fc42ff827d079e0d0c02e83170b0e12c413a81cb05aa05044f341bf82562a541f885ff04fa10a421585b306e2003427481be862f272c42f840709020b9425b84a10d5e092c2ce86890afa2c2c584427d82560f3c02e824b004504ae255864107a212ac29683170b1a101c09584ab00ba24c4034806506e610b4492848108c20b9425184bb05ce1d4413e853f15ba168c2b786a10ce628e43858a7086e72494498801300220b94173806906e612ec251845908020f64382804d03ae) (q (ReplayFast.packedGroup 6 0x26da105c80710061f7c40987990ebe0a2c10589a911b9190638b843c8c7b17bc3b2462f93121ecc3ef875f0402201c40187df0f661d7c392862f0bdd0b7e2e483bb0aae0b7c2c145f38b9a0efc4c045ef840223c216fc5c906de193c22880b714020cb416f869c8b0717241b7845708a203bc08f806700ca17bc5274097810a039404b41539022204c3be88030ebe054c3ef457f8a4e1eea285c26f01e6077211ecab30b050666295880a832f20d42d787e68027065c296801281cf0fd42ff89db03321592009c197002608f428585bf07e224342b1864701ce0f5a285c013032e08f4298837089931e6c2958802898f13243f843718972173c259857309761204299857f05520dc45878787106a1f9c4d681b90a150dc62b984c70d4215bc4c883708997274c2a089da899314ac3cb44878fe2200c4038747076108f611e82a086e7204c403859b0fbd08f600981970902121c26484cb098a08f42f982ed8afa0dcc17644cb899617ce40585d18a4e20fa243c5bf07e224342b1848713b50bb617685730ba10dce2e083731179174653285810f9a1f240ac87ce8b03264435086730a4e0ec2265c197002615f426584c914fe169c2e885730a6216022e8c5bf0776243419189da8b4f15f42e085a1844e137a2cec1b905dd16062c087db0fa21ddc3d684890f8d16062ce84810b0216843be85270f0916862c8852714ce204a2cec833107a1e0c3dc84890fc516464238a8b0f76052c2c6c1ff124516063f787e10f5e1de438584110296245a2bec5bd11fa17fc51a44d789ae159a2a8c9bd10991526019800903e1004e0098750898f19cc263835a81b3196c06c85211089132629981968027065c2968012858b0b143f8425584aa1f2a162c807058a200a11ec531032d004e0cb8531002503ae13680eb05a5004e0cb89250972004c2648549047a2ab22a4c197124a12e4264853315ba15242c5857c847b154411e815f07a115fe19d881d15422aa22bec523099a2bb22aac67311ca200a2a4c52310190956406877d0f6609543ef41eb814607aa0a9c41102a50c1e4c580a3040a0c1c32c439f87220e7c3af4107823a0efc06080c3020e0b4a277c2fd0c9113362bf87ca898f247c33984c688ef1f643ff878d0fda11dc3e144c98ba2065a263c8e5028109ce3ef87f10f6611dc3be419784e6161c54a84c7032e0f2457384c8832f065c25a89ca832f023c1398587152a131c266801313a613440cb8636898f131c25e89ca898f2a54139858709de0f2457384c68a83136c1fa856289df12dc4e5427384e62a5222cc3650a92212a139c4ef04e60f2441c88511396150425e87fd06ca212c24084590a93207c49788e48a8313bc3c589cb011e1b543f587d7090214e428dc84b0f820f4c440892a825717fc2ad812a89df13bc1e845038ad2191c22f85028a132124283c7e90f7e25fc3c4450381ca0782277ca951396004c2ff84dd025627b226cca2f0f6512ae0af83d489230c0443e4487868e0f421e9c3d3109511de17e8b0288b314dc047427384e6272a0cbc5ff032e11aa229c1c703ce1eca215c5b3141217fc26c8a1087a725fc3e043c987e20f421e1c83f11c220621d9c7d30f9a23843e443b19016200c47287f083db21cc0f643ab93de078404a823a87531a8448f842e86ef0ec41d5880686e7088c13888a30bfd0dc657e8b0486930a0c47b40eb81d603b40ee432387de0dac22843178a42208218ac5670a0615a2183c62503d90b56006868684bf097c14d82d4815b29143554071815a014a037c06f00e20afa179c00912cd0b1e4ed856881f7177412b89d510d9023e04789ca81c703ec071811e849f1d743af83b30fe108f60288a5c8263088c438408f958e2a5404785870ca612c411e85130a35023e1278a95011e04c41638a728263093c09887d704e6023c24087eb05162564351895f05e612f429f8ae885e71fac4288481059f243c3c5424f811e2a5400989ed058e093c09c821b04f2191c23542c7843209c40ed845f053b04ec2ff8568849f023c4f68a950902093c35086a7119217a414e84db08be14fc4f781f5043a0e842a3429d84e604c454a82cf049a14743be880d0f962bec3ef424f93da2a542b78407049e191c22f83f704f2078407283d2849f09cc26789ed152a004c16789db07ea158c1a485d4811f09cc0988a950026120414e884b10a21f5c16387c1052212f434b87fd15d21a8434f86a3123e19cc303895f011e11d417b82fb049e25b4323898d07ee0d94155cb071071093e3eb87490dca1e9c12787eb0ca6171c4838838849f093c39b80f900fe00b214ec27302622a54009848113da0aac25e813912da136c14e822313dd0bc619084f6853b0a7435086730a3a202c40687cb0fe21ecc3ef898908e6263410183150d810b3e2b489d307e21752155c131090214743e587b30efa202c566869712ba1eca14ec99106ed04c654a81310c8e09ac3a2427395322a54268801308d604ec2ff85630ad2141c23b89da847b13441f88896841f14fc40f41e3812a078a106c81f0722203a009c45d0025077e1d4885883970f3c12541bf84d217fa098c20d152a008c23581cb03be2a54011846b03aa0834267820f151a17fc0cb813113a629042ea81bf0cf5083e1f8856904d609a41a48052839704dc2ff8563151a15a4135805307a2) (ReplayFast.packedGroup 6 0x216c3f687c312a61dba13dc57d0e160a8210fc4771041082e059840703321f7c3cc852d06e6204c44486a1041615f413d880906e214cc48f821f016909ee29987df10260a2c406840706e6242422d88890d42142c3f884910212071a105c0b30a6620443ef8813080e0dcc44486a1123e18bc3d9897f0efa0424324419981e22b220c8c23102e713142ab413d8776172425f855706de184c28b8467001606440b9813c81e3066456188450416107c2038a97110e16fc1f885630ace066c0ec827b01da03c4440852b0cb508de2ab8533046d196e3ef88031026203414585790d421a9c48f86730bd21b843be865b12c21fc232dc65b0a6602d244cc3bb13e9223e1dd836f0d7a010451e46138b9212fc1b7861290e3070c438420b8332223c10548978a461f62447ca97110f173c4bb488384660f0451447718ee224543e2487b80120034441420b958621ec422852b041504261e0803f098a0d5c216810901fe0d9a2f8c009001a002c330420b880e07643ef880d118e14b4409828b0ade082c35086a70bd214cc2f8488380161aaa43dc52b10f52206385897690f7149440889750e1716f4259870a90eb0d041ba48718982143a422c0b3159108562d48214904b12d441247f3896a25921b1c59706c51b862cc89a48da7170c47e898314691b262e386c90dc209d207dc1e9015602a4534406f80de03ea277c91b0da50e5e1cb84ee8f930e8c50547b1860627723c4c20912311d2e2cb88aa8e8b01444e24363871e0d8a095c12b09950a6e14d88da8e7b01444734737809e2a72391c3df0e791c0611f87008d5b0e44470463d872e277a214c23f0851160620f83c8892f076424b457f8432192a0a7c14f08e90f9e3fb83e70b011246540857308520fd42b88ab10f7a1a840b58af087eb2a044c886a1123e02d43d089910d4a19ac350816b123e12443ad83f50f5d124648f863d02d619cc48f841113b222941bf801b060612442f7857e85ff17d439182ff0001087e48f822d043e1f7a154c84f0552123c3c7461b8a561e6a2f8c91f0fbe1e643d9861b0a161cdc2f887f10136048a243c52b0ea90fd62f780a313b21f8a15dc79f0eaa1e4405189d882af2a0440e876b15422302046c1150bde0804311891f0c16180433586310d8a245415d82bf06f202342098251036a1902059c0b307a102d640187df0ebe17bc3d940b3816602d42df85c10b0e1d1429680130bfe157c2ad815707ea14cc29887410dfe08b44338a7f13221a8433984870ba208b44338a7f13221a84339848703b604d42c84487901620242438a5311c604d401f86ac87eb055c05a80b30ab617fc00983f50e8304ec23343f5816a02cc3a2852d0a620f742df85c10b0e150c43385330e822a041fa874b0f121e8629388188f132644352866b0d4219cc0b5891f0f121f8c31ec63d0f711e2620889d90dbe229421c837f00360d7c2488115122a1eba248c7690eae1d9c241849108e91d2e540880710061f7c3af8411148e13b21fac8370fd21dac5508a4712b1055e29980b30bfe02d42ad85c10b0e1d14296801305420fd42618157044329d421489910d421a9c48f85e90442186c295888e8c371f7c3cc861b08a50fd609b8466816b02cc1e4853307a202cc00983f507ee02d4323801c816b02cc1fa80130e960a8411680e7016a155a3aec527108d121e405881310120f9c243474b81660fd43a2852d0542039c4ed8ab70b4e14c43a38aaf0b23149c3f287850b2221023a3ca5310251d1605985bd00261c2c2be82a08e831f2c3e787cd0f8e1f6c3ac874f0f591c963cf87950b361eaa38ec00914351c2e2a084d100391c164d38802816714c405946d18da2125424687888da31fec247877a8957155409c818102fa07040b244058f8625fc3c640b3924a004c0598751044e10142f984ab04da0fbc1e844ab83b6077409d809709550c1e405880310261d7c3d984cd0fe21df40e382fd060d101600989250ea202cc113852d080a168c368884d10b62acc2b786a10ce61a0442989b70d0e1e32368c013124a02cc3a884050a461b0e113852d0b46202c403880310262034208856f0d4219cc361853311e91b0e4db869d8efa1a1e247892a8aab04cc4f0450b891a1552202c013124a02cc3a8822707a2142c47784050cdf0d0c232465b87821d02059c925002602cc32d87d9109a20843f687510a5a216c337898512b21a8448f867b0d0314cc3e1467b8bde25fc3b7878d045a26da337c7ed104221342e481190a6614143ff87c30ede193c058878c82a70efc0a9465b8a66249405987510a5a196c00989850a46202c32782548cb714b400985c9023214cc282864f15ca09ce299864f0a46202c13988028c9f04e411589e08a0b0efc116855682a708d42ab41198b920eec1b7855708ae11442c1811902be223447781910a2d02ce492801302a61f644268811107620843f6838f0ea214b42c4885b156602cc44484ef0d421ffc48f816b06fe0c0418185330f8628344bf85050ede1e342e9899a8a0b1d3438e86e9141a25fc4a7876f0f1a07d409c899b007e060428288fe82a7054c4de46498b120cec40388030fbe204c3f8828b09dd0b16162880c82a7004c492852d0ea2148c2c487cb100e200c3ef881305162374350891f02a608b4299821f936e22620a9c589100e1f2c3178153043e))))) (q (q (q (ReplayFast.packedGroup 6 0xaec35082a105661e7c13d852d05ad09ee2a1801f05fe20f413d852510750bfe2b8828f0a661ee216bc5890e1615ca159c2a10a86007c15982d705761a8439288d10f550b0e42d8ab309510aee0b5826d05420bfc27a82c305ae1e7c3d5838f0822276448d837f01361e5c17a84b906a6123c15d877286a713d433983530a6622b21a9c16b0f3e104448d879709720e3c1bf82f513b2026c15dc3530a660aea1a9c235007e0f041b388b7065a02bc174806706e90c66180847285ff09b415082d70f4a1c2c29187a885af14ac13642c38542150c159801e84db0a842a1801f05861a8416b826c85db123c48742d7900e13b415988128587247c2a1801f0542202c13684f50f321f7c40382b31026142c3f884b90586123c3be82d7071a2a0411a8533007e1ecc0fb88c512de050c04d81d306ce019603280ae85af10440b5891f0b5e1cc4365837f0f620c0429981c50f6508263be82090f66071c46242c38542150c00f82b30fbe204c339891f10161e6439886cb0a661ecc449847306020712159c27b0ea10a7627c8633058109ee2d8827393a609be2a08a3284db20343858750838b0a3c0fb80fa837f158c0df8564835b0eec25c855681d702cc210841d0a66089c2e6841f0966155c223844501d6071416b81ad0a2903ae27982b301d50956105892484430e443fd421f877e030a0d1c2a100b205e62e7875080b301643c987cb0dfe065444b410b83fe231202cc059021606540bc8550832b16fc26541798a660654059840702f2107c4c2856f0d42247c0d18197085226142b786a1123e148c47a896b0fda12e433d41a3902202d412a822d097626da0cac0b3083a12cc299818104e6193c10f41818b920eec1b78557009228f20bcc0b3083e2b72085c0b3083e101c49283f10b7e159c12688670a6610a42bc869f0c0e041612080c507b10166150875107e216fc2b189111219007e00f810b10b2207c425880f0fae217c0cc87a700b205e43d88b01011e20e44e58a950d5e09c4428856f12aa1a843fe891f02d619cc4ec8181043215fc0ed813b0bfe04120c0c84b06fe0c043a486e50f820a4448a868710fa079c3b6878b03ea00fc255417990b220e42cf85970d5e2142085c059003e042a0b2c4bd136d042e4e581098daa2a5202cc01f03321f5c02c87a70fd62164047884b101e12c414588650a46215c4e584cb0baa134423387f3053903fe145880f10961d2437287c107a6283407d878b0eda07d401f89cb011b04e42aa810880b3007c3f5885f03321e9c407805910ae02f407f8539107221442d7881f0fae212c38c87490f8202342408013080e25cc0cf84770f1612f422c87fc811b1f5c3e082850b5e207c38c86e502ca1e2c085808d0ed90596425848f0a35042e2d7884b027208a42aa8109007e1ff42468458821306040be81a302c903fe00f89ca817b16cc47e85ff09ae18da02cca93003f066405e801f10161e8c1058194803f05e4105810b0a66082c29680ff0b4602cc203801f1042204441d86e90e9a216c42987c305860e3c2b783970f621a843ff816b0ce6016448a837f015602a43b78301005a042423a848f0f19007e53e852d01fe082c49285230416168c4038813101a1ecc361801f09721a8428587f08217225c3e540ff8a66082c059852d01fe10b41a983590df60acc49280eb8966172c113850d09a603ac47740ff8b96082c11380b3021603fc169826f04da249425988ef08ca0d0c21d420b8b9e169a0cbc523104105e63a885cf054102f60598407033202f4389883510161b743a1881b0fa61f9c3d1838f041621240cb8221109e148c1458889109a1a8435286a7123e05ac33585e913b20dfc1b181130a661ef405580a90a4e20fc0bc878703fe051436b81e704a2051c17f422190161e8c291884d0b62132c2e8420b8f46202c2be81958a46213205ec199017a1e4c29987cd0f961f3c1c787c70e561afc05984070f5a06543ea85af0a5a1f6c14785770d4205ac33989d9122a0ecc1bf875906060c04084887d0eee123c23a41958f9615f444b40bd8a6602f206cc6a102d6276205ec199041609ec29685730166101c06c80bd0f36208c3f0881d0f6a15bc350891f12fe1dfc0bc86b70922042417640bd841614b413d80b3080e065405e883d0fc61ee441b878302b6163205ec195033202cc105827b0a5a088406c84290ae6101c1c7831906e20dcc154856f072e1ec435086a50d4e247c0b586730cd617a40a089d906fe1cec04d801b06020fd41f3822d0782155405e8091012a116c37b40bd83ba02f413c8a0288b7191c4d143f58ef21a1c3d743e78de203ec537437390aa141c490856e86330654105827b0a5a16420cac1990166082c13d852d0442036418c8179845602cc37d8371027215540b28179032a076a18cc1990166082c13d852d044203642b9831906e60bb424683e710010dce08483f50eb908862148573080e1eac3cf87950f4a1e441cb838f12a61e5c3aa81090441036613d852d0ae602cc20385d30ea20dcc22d822d02120f042ab848109720362277c91511aa17ba23bc48f037225fc0ff86210c46247c30b887f0c0218c444984ef115e17b213dc0b30a5a09ec2998589080e0dcc22d81090a46216c3f687c30f1a1c24490897e88b710a42c48523104220ec42d83970ffd0dce54085231042) (ReplayFast.packedGroup 6 0x202c0e3847a818702cc061824504ce2492061c533017602cc003805d077612e420088e706d60ba419780c30081038e233846502760ba403840c38972001c1dd8265045a01441f7836b05d215540eb832502c20f4438681af071502fe4c2884d10b6214c3f6878d0f86230c48e8686817702cc003805d07760bfc262822b154e155a059c2a1000e02643a840b18fc21ebc36d875a81330fc4137405d800e150c04c805d01e201640d180eb04a9017600380990b920174058825b044e0774059829905ae17cc05f84c1008502ce12d886f05a6047404b40b18132001c4f28750810f20643fb883f0f760b143c2405d8132001c4f2805d124901a639382f300f201ec3c489fc80bb001c04c85c9096614cc02e841d084201a404380b1016602ec51581a510c6143c26a80708177092c06988ef0e7a014c1b6831b10c502ce21084b30b9208dc22280b3145602e60d28514810f01a4003805d084210742038533013212cc2e48505010e02cc51581a50a2a143c21f89fb11dd02ce4f2824b01a6223405c8244810f297c2f8887b072202ca034c099000e279429985c90966054c014819680bb14cc04c84b3000e172402e80bb00d20da415880e3010e030c1f9815f11de1c541aa40e386d212cc2e4815301860fcc0af88ef03920d52061c45501c60f5205dc0070132017429989e5018602ec1e883ef07e6057c45f831c816301e452f85f100f627f41f680b105e502ee04384b313ca17240b8823707b6034c477888d017209141e8844b11f1021e02184b313ca17241df850507b6034c0438683111a02ec05c824507a228ac15881a5089e1452061c007096617240a9802902e2070c43180c307e6034c1eb40c3838612cc477805310e204dc0d5817a8167297c2f8807b05860bca04cc0070a8602640788059034614cc12a80070a8603c402c81a30166108420385cf018600a404687290a460c1a04cc007037e107421080990b9a041c22183ef07e2057c0a881718e66148c43d4151837a097a083c0070132173403a8925000e02642e68075037e108429980c3020e0a6c3a8410788421074203838b0012002c52f85f100f627f41f681a90029030e2f98233023a0efc06184bb0085039e119811d043d02fe2e68233020d0266003809907e206fc1f783cf059a1d4204cc361124a06fc2038371080214cc1b08007083a0c3c21085bf0ace09ac1338a33148a1bcc04c83e7077e1c7c1ec8243017e04bc3a380e706e60dd41c88aab129216643f340bf846a155c05f817702e207cc01040e78802039c0058353046a05442ab8177017d0f9e5718527124d0dd640e85990fc10dce3fd85990fb90d860df8407000e09bc4c2853306e215bc3a886a10d460bfc0b5867312be04bc1b08adf06b6243c3c3877d0d5a1dea1b8c84f10020d0642a848d08f909be2df826f0acd06fe00381bf124a22fc00381bf07a2001c1f783f302be1d4418ec13b0639039e33080150cae1ac4354866d0d320bf424680e6837f16fc1f8890d037e01d41358a33068211542288a13077e047a18bc03f05ea082a173c7d9080a1fb2154c33f034f145c28681a7039d0a060df89e304db0fdc474420b865a0cac19e837483ab14243ea419b855221520cbc751011b12ec115808c82f3016c0e940078a62001a097c6d110921e1c24e87f881cf0a3c33a40d78aba091206ac1f703d1020e0cd8280800f020c06a88191006001c18b820b0c35035604180070b9e2c32041c0d5000e020c12a40d58542020e0038543003e020c4cb825b026604ec06a84b30b9614b414d824900e2035c26986ed08ca1434173806309e5035629680070106150c00f88950b9e168c06a880b100e20343be8813091e14cc20881c70899035600385cf0a86007c0418895132e04cc12d824901ae148c2d1884d102220ec374885b15661d34429878d0d1e0e3c3d88943091e0b6c340887d0899020e0bc8007800e200c0cb80071006150c00f826d03aa1e82003c00704da020c2be89248107001c2a1801f04da035449282670b6215942b3895101ce020a06ac007124a001c06a826d0a86007c133812f0a6615cc1b840d5800e0354492423d847a213a06ac543003e09b41338a4104da15cc00380d50a660dc63a383538a4e0d1641f8841108e1e14247895681ab150c00f8267156e04d42ff8071049228741a280d507a20d4c37b4359845613140e943538e2210b2003c52d000d02b62698994809f013c02684e0800f150c00f826d03aa001c259815b015a04cc446804f00e102b60ad80ad00e1056e026813b111902b6269846502b602b216bc0970491056e269815a815b0b9c1a180ac858b0bf423c42c3892a25220adc46505ce0d0c5228a06800f0b5c2a1801f04da0754299815b05fe2abc11e8007100e1f7c406877d0822123c2ce423d8fde21543e2878f091e17aa003c15b05fe08f43f187b9051e1bc4003423d882215bc350816b02b6104454088f5047a2454161875a82b7174c11682bb155a148c162880a800f20f40ad8765000e15c2132c22d04c90bfe25d864e85870e3c20889390a461dba132c26304ca077409d809500a50aee25c89ae847b0e3c2e983eb0fda2acc16186a102d61b6c11e876f09720ace11689ae83ab132c133827b0ab60fdc0ea80839482020a13dca1d09b61374038426d899209b41f1826d04fa)) (q (ReplayFast.packedGroup 6 0x272c03988590f82215c428884b0ade1a840b586730d0e1e2c05a848d0ffa02ac20d841d103e203c36d876d077a00fc51e844904e6132c02a40b5800a101c42c856f0d4219cc48f884b0fd6077c3e087490dca023c33a80ab08360fc4574881f11260c040e287a704f603fc3eb40ab800a17542658a7280e706ec4e580a9152a01cc2458abe80e7101c083841b0a3a02ac2b786a10d46247c339895f00e61b2c3ef87b31016200c14782030632224c07d40ab800a204a054c0a903762142054ca771396101c00280e3016a1c643a4880f10b21f040ef87eb0ade1a8435186a7123e05ac4af85e901d61754218841b103e1b6c3b680ed119a07a4055852b0f4e03dc3c581b901c213ec1a680a8816b02d42408005080e126c24c810708361074210851d0a8a204c3ef87b31006254c3af887b0efa1fc40aa803f0a3e1e6409c822902f9041e00285d5099627b205ac005080e02d440788590f82077c3f5856f0d421a8c353891f02d6257c2f480eb0baa10c420d881f085e1db407688c503d202ac29587a7020e0dfc10687fd059e04261148164820f1db43a4871901ee1e2c0dc80e109fa0d3c05440f7894e030a076c7eb0f8207d424b81ff0f4e1e2c25389b681d7132c0b140b5880e00144f684cb0baa106c20e842101d615bc35086a3123e23244af851d0fbe1ecc401887b0f96080c05a8547073a1fc425282ef121e06c457c813901d903ae0028a7a81c7272c00282730baa110413d8a98800b14b400240df894e27c205ec0f701be045a054c1b9028e045c15f4005952a1604002405583321e9a002c5370a5a001454a4013808a290a002c52d00aa00144fb80bd002614d408340138026020c0028587050227da002c52d0009029e3f387f9120a1e1a037c3770ebe0e943b240058a6e2a5400280558daa272a009c5b7053e09742ff8074800b14e429a8055003e00142158850800b14d402a801f0f821fac00980a7000a07d424b81ff0f4e1e2c13381db026a17fc5364005802614d402a801f014e00143e0405791d6053c38b84f6800b0d2c27a801f10961fac40f883910be2b243d382670152195432c816b10fe18142f486670d0e1e2c02b8485027200140ed808b0452038c3b64057847e1fac40788390e321b942ac8057029e104c088828d022601ba054c7a704ce13d442587eb1072042402b848f090a1e2c09c800503b6022c114876d012e028c07188b907061824141847103d9015e11f87eb0e921c64054862112be21fc4758475029e015c30c818881531e9c133880f150e0d2443c81e70eda052c3c581390452076a053c0eb0325015602a851d02be203202ac53510be029c09f851d09ea1b2c398870310161f2c3ef87b310d2053402a80a8814f04fc27a8535027a27b4133853510be272c43085470d221a4c43f860b0a3a029a037c295057e06dc03740a784ce201c40587df0f6611d40e38139021d00be05385fa805700bc01583830e0d043e00281db011608a4071875e8027058400989710a6e04fc009c013152904262098a2081a7080c435401380260df429a80d30a3a007a069c0130212034c0b141098a3a004e40780130fbe1b5442e40138a6a04dc08c8013021213a42d98171034a143c13683d08213046429a88070212103c40788690f96202c38187310d960df442f810f029b080c2a386910d1221fc439831911b1046640780d313d904264078109023214d4405880f06fa217c0cf82b502be14e40a64119901e0464084c1090fbd046629a880b06fa217c4078137054a05c4434894706020c0c15a89cb13da046413385470a7221820b8c4e90b6616120a6c80310d21f2c054c7df0e621b2c3d989890406151c344887303ce07a40a680a901561cbc32241618a6a0162084c10910b9057e05e89ec82a31d4c2778774826f14b429a8425026e007c4e5857b04e62a5209fc51d100504f628e8868826f217454c8a950af6132a08cc7310d96217c348868910fe178423a838110fa043e29c87b2820f27b400f40fd86422032078c835100e1fd4356881681db055401f817a81d70a9c54240e3822a080436240d5821e1c5a069c2a511ed030e11489b6817f117401140bb85fa11e40a582050bc902e63e687cb0f5a1b6c3ac40b181621f7a01ac037006a0184278847e816f148c39940b3923e035204cc5291005020e297805880bb200c40387df0bc61eca02cc52d000d013e11a81f0800f14c4003854300ba013c07880590346173411381ad04a9013e003805d0776013c04c8a29110612fc1b7888f083a0b240414099800e013c2e6805d0776064404c899704b6089c14d81d105b2077408e82d68133001c02785cd0d361d42041c3bb0b9a0c8c09f404f800e01741dd804f0b9212fc1b785570a66026404181810a0a10742c140998166108407e84568107001c02e83bb009e12fc2e4855713ca0dbc05b82df083a28f404c84bf02ea145c15b8083048902de25f85c902321074210813d09aa23bc0af80d3113203b412340b3945602e41584099846e02dc0e58898809f001c05980bb0a66013c04c8985017e14841a240998b7e0fc41338566809f02cc02e80070132038c02780c304c61384520831c8187001c02e80bb0a66030c04c8107017e261425c828307760dac174832505ea03aa071c4b901c5041e4c2823c81d715c435086730a46) (q (ReplayFast.packedGroup 6 0x432007c00f04ce008416b400f84ce003c2a681dc801f003c0418030801f099c2b28567068e0054007803300a6092404287448067013407986e68063099c32185668043099c11681dd0106025404882670492036c08188f6802f1994331860d1142289200ac2670aca159c32380e90491004e08a83af087900260048162801b16a446b400b930615aa004c077001a002c00480b7002a14c452f80130a5e01ec2968a630b2e166416a8079002e05342f8848d11ca19dc300821100b201b200bc00b001a002417981590016002400680b7002a14bc03d848f002614b4531858b0d1e165c16a859900f20114393853114be00840f2892b029607e4073867903d60fb2009c52f001a002c00480170c7200cc393853313fa14b4531801300f202dc010805b00f6122431683590061005e00b82d50016003400480350d1e16fc2968a63002601e401987270a6627f4147853114be065439c86270d42247c21783ed045a0aec2978031806217c201ac52d14c6004c03c853313fa0a3c2ac803505e607fc29788f300f500d60198727002602dc006800b00120084115817909760402019c00b001200340ac803303b214b4531801303ca0bcc0058009001a02dc00a852f00f6123c034403383b214b4531800b0012003401080330a6627f42978037006a013c1f640358a5a298c0098079051e14c452f804b1385004e2968035002e0b542e6800b001200340098557044e286c393410d8cbe10544a0401380160024006852f021a17c425c80130c710436531803180f614c452f8077006100d62a7852d016e0034005800914c600d401bc53114be005c16a83bb0be201dc03d803180b204f439c40178a5a14c42188a630012002c00680b7021a17c4018807b14be104403b80370042005c2b784810d42082c0b583c10a660fb448a89fc806312bc01a40178a62297c53184110ade1a84339853114be0c64208800b0012003403b8031002e15bc3d886a102d60e0423a887d02b314cc34c410d8a62297c0058009001a02dc00a852f00f61234086815914c504360058009001a02dc00a852f00f614c452f80050e7218f432a887f12c102de298853313fa297c005800d001200dc01080b70be205940bd807905aa1aac0b883c1021a0fb20b8c00b001a00243558037004202dc2f8816505aa12fc0bd80790a6627f403b832d0a5e0d7402c852d0e72298c1ef859b14a2240a086c74f021902de006800b00121aac4bc800b001a0024355831302f605c439384b30c9e02dc25985bd09a21194175833d00a2069a0bdc00d001600240b88727008a2b8439941718016003438e4165877605c2086c52d14c5004e00986fc80ef058c1c6800b001a002401b80210066016c355816514be0e3c1c8839505aa17c41f68171002a01dc0608549021a047429983590a5e01e44fe80590a5a0bcc0dc873914c607fc20a8599051e12a44d482be80ef002c004800d02c61aac0b28a5f072a01da0bbc415124505c625f89f882cb14c40b1407787da08b403b41638326002c53541358b1220ec088813482c3147443484d11375057e09c846300820cba0aec27109a217142b24155868603d41ff415182ba05440aa83950efa202c4e7880c82ab1da40aa875282bb1dfc40d89cf103905464a981510ed205564e7876a823f28f4033835708a2115c077811e829b17341dd8190827f034c1d68546827b10544aa41378fc61ee43b285ef0f9d04d63b787ed0f86204442d882f022a0e9c205893f120504c640c85271005049627787b3022a13bc3e287b70b361c0408cc3df127d03364eb84290b4902ce3b08817125a1f82044c0cd011101f6254828f01661a82013c0a30736009a017c2f705f6176a000c365069e10cc0b583e507c2049c0c682dd079617742fa87170c760004182807d005d045e4f9880e8227202441383df10650446092882f10760f7c408410f8aca158c13489828213014c3238994820f001404740ff83660a1c4f540fb894a119207bc46506aa145c18f89b281db16f400140eb83fe052c445892a81c709c42e08564816b16fc2b2856307f2276a055c4c50c9d01ce03986a114f61a5c3074073957e19cc28e869c80ab001402a838500e6216442885970b3220e43f586c9139501ce0028055070a161c289865313950156203800500aa272c03988590f82215c428856f0d921a8441c8673101e02ac24080b510be0e9c1d1842708461db43fe81930a76212c343878b038203aa05ac0ab101e001442c8851080e15bc350867302d61b243e080b501c503ae1dc803f045e082c0bf82f5028611ea071c481101e21443fe849d0f1614ac05487a68157203c002885910a2101c2b786a10ce61b2441c87c101560e3442f83a70746108c3b687fd0a76023c425868708e60c5c3c540ab800a216442884070ade1a8c4af86a10ce605ac36487c101561ff405ac52b0f4e09c405a884b0d0e04c43c540b58f82101c00284a50a761bec40f86ef06fe1b6c17a876d08fe0894084855502b902ae41c890710a101ce0dd89cb00aa01cc3648a9480e7272c02a851d13da01cc240849b0efa02a611189b680e7001402a89cb0a3a204c203856f0d46257c35088c9100e27b448387f100e6151c42f8427084614ec43d808f101611340a181c7038222a2039c7b303ea081c0b2877c80ab101c00280a9011e) (ReplayFast.packedGroup 6 0x28a40214037804214cc02d80011016071c3d9853110061df402c880505421e6425984d103f21acc2968a4d13320264266803680b71f7c298880300020164402880b0f66016c3cc86b30a5a08241478037924200da02dc7df00021df43d981ff1016071c298880300b2201400787cb131225f448f86a10a5a00de0348812804314c402c8805071a200c000877d101600843f8849505fa00dc06d402180020164402880b07760f041db88070a661d7c060877c80030164402805b124a0a84115800f0a661ecc00084c10b7a14b42ab88130a62133436988030e36201c2bc86a102d62ae4013861e800314cc02d82a104562024492880b00b2203400084830a5a204c03c807b071a019429883c10042200a03dc80b0a661ecc02d89250542003c3e580010a5a204c11580790d2e1a843398809101a120c2ab8531098a0ec203cc80d0b32137c3ef40658fe2202c4068059100a020c40183b5100e03f449a4001901620244068483124a0a8400787cb00b2201436587310e06161c2d885c10b7e01ec40987df0ade201c22682ef051602bc350869f036a19d430680011139016e29984bb05fe1d44077805b09a216f403281cd046228a432880f680cb03bc17f875100b616f44cd853109a21ecc25d8059100a1f7c03283bb06de06b428b8175023d01963af88030b7a201c540840914ae13bc40987cb00f218da02dc0ef05fe1e643a887b300b2201440681010fbe016c4638065046a14c403e899a80cb0bfc3a8879901de203408087df00b601942988a8080b71ecc0fb84bb0b7e1acc0228153051e166402d406585fe1d4407781010fbe1e643d98059100a231c0328235057614c403ec03f0b6201ec04d807d1025019617f875101de040446388070f661f7c02c88050ebe26842048a57127213bc40983dd00ca1f2a080c80d00b208c42e086510a5a14c415d88071502204c4018597004103be17f87990ea21ecc3f880ef0ebe07ec3af87f10f660164402880b0a5a14c44098803082a0bf41cf8ae3055a254c26884cd13321f7a077c2ff0ea212ec02c8805101608d429888030a5a204c07785570b0e16f4041848d101903be25d853110060164402880b05fe1d4417e852d102610541c6854b077e0dfc01b816b091a1a84406805d09a2073407b40e7875215c202dc7b30a6214bc382805900b503060e387b3040a1ecc3af88030132235401340b7845a296a057c93312b100663ef877d03721b2c39887b3038e26244bf81ff0e42188448f825104a6185c31885dd02da292400c40ab89720422021c0430fe21df402c8805101614b429885331026200c3d981c705fa105405d84790ebe19dc33c822d0c021894108838715720e3404d80c1023a042c3ef408391ca247435c406780ce1b2441e406780ce09c415740678b9e20c4204837d0b82019c400852f0aca213c268834080cf173c4188409071e170403385330f1e14bc3e28825109e215434386770c021dc411982ba80cf130c40980ab0eb900fe1e0803f098a07c41b38011015e019c188820a80f716fc2d888070816204a032c5b11429005e298808307fa01e42af85b10b0e01ec00783dd0e36019454084c3016e14ac3ef8807100a005c3af40b795021d543cf879d0f2a005e08a80170871019604183fd00f216c438d85bd0b0e01ec00783dd00ca1e643d2879f0f3a1e543cd87ab071e1ae435086a502d619ac1c084e30872026c091879680cb14bc299808307fa01e42d885bd0b0e01ec1ee852b046a1c6c3ef8805101a1ecc4018813101607dc073817700fa131401f83c10286026c060806503a501e604183fd001e03bc16880ef01060ff4007807b0a6214cc03c8a2f01060ff4007827d0c36020c1fe800f0a561d543a780a98a5a1eaa03cc0ef01060ff4007807b016e14c4299899b0a5e0cec296827d00f21f143da8acf0b36250203cc2af0152240c350816b0a5601e43d140ef81060ff4007807b016e14c429987990fbe201c40287b301de266c297852d1572204c0b586a1120503be4018a810ebe254c35940e78fe2201440388030676286449b88e081b714b440940b78106150c05b8807100a102c2048971102502de29680b6802716bc00940b781060ff400780b7055d004e1b28012816f020c1fe800f0152102c168407b81060ff4007812900f602a6295879c80f7020c1fe800f02520b4404183fd001e04a42e08999068e098452c829f00f6102c157407b825201ec04183dd07fa003c2e08999068e098452c8283053e0a6411883ff01de0b640e680a90d4215e415740a9874e05ac29584d9122a1eac3d286b50f36165c2ba83b70d4a1e5c33589c680f704a404183fd001e121c094808307fa003c2e0852f13320d1c1308a5905060a7c11883ff01de0b640e683e3133614c419d871b00f61a8405b80db0caa21fc054857912c22152054c80101521fea06dc37f0c7a2a8c0548800816f208c40e80a98b2e15da03dc00f02d614ac03cc7970d5a1e6a03bc53b074101be037850080c7211c419840b104d01863fe839107460aac40f405f8a5e017c25389ca80bf14bc05489ca8013017c0318061001101b627384e5001101a620a857880b71ecc40287cb100623b44908626809f134447f4045821e191c1fd826b0acd00de20a8946806b105425640338a5e1f9a018c53d0f65008640287b30e0a)))) (q (q (ReplayFast.packedGroup 6 0x19d448f82dd06a207a414b809f0059016e2da807a809f00042a189cb006e00c4405816100821f7c02780650f9601e414182a300b61ecc06981c7110901e600089bb13da150c4e580650f96005406b803680cb013c02080650a722622032c80700821f7c0008543139626ec01b84d1101a16ac4f684db13b6191c018880b00b61df410982ed042a19fc3af891f012a0194229405b900e01043ef80010a86272c4dd803709a220342d5864701ba27b426d89db0062058440586cb0e0604e452a89ef0f662184114875f00de151c348868912be21fc43980a100ad013e00089bb13da150c4e5803709b6276c268880d00821f7c018880b1026175402e80150efa1f2c09c8a55051627bc43086c1045201ba01bc0410fbe00c440580010a86272c4dd89ed00d227c4232877d0926013c03b881300f2201c02d87cb04ce28741ee85ff06862014029840b01e603a434681dd11721d7c141821d116a248401b405b800226ec018880b0fbe27b42a189cb13e21df4034807700f2204c109849308ca0a2c3ef8001102616542a189cb137627b402d8acb058e1a8417488c90242151a03cc5c31306069c2b5836d13b5013e00089ed0a86272c4f8877d08ca26ec034804100f2204c3ef8001137627b42a180030baa260c50e804e80f300044f68543139627c43be8467025a010429c87df101a06e400080311016124c07587b280ef242c31b85b313b60d0c19f846d0272069a03ac9830d9901ce0488065843a077202fc1550ad1016e40387df000216544dd89ed0d961cc438183dd0bfe2014205856f0d3e18341e680c5127622743e540418002150c4e589ed137600c4020815d101a09c42b285b71026161c43485690d92201c03489f108ca17fc3be8343100a0674205875f00de28ec10b8402808300044dd854313961b2400089ed1376150c4e584dd09b606743af80311016134440681610c8e201c03785a9008604e4231877d042e151c34886891122010423982f512be13dc1ae832901f9010e40685a904e22ad457a81db01ea1ecc0728223144601cc3718074806300042a189cb137627b428c8043101a016c40385a900f21f7c138803100be136c32384dd0efa126c03b86910d12257c450819d0082020c178809900ca00240998555156a2bd407a80e50ace288c1658813117213342b84065901a201c2d4805f0efa126c26d864709ba01dc348895f0a860bc402086890bc21cdc04984630afe0224032880502560344057c05507ad0266172830b01130cac29d83c68107017c3be8647094a117c3f880f50e96288c40940778efa067403b4031806200042a189cb010603ec3f889bb13da01e43ef82710086203402d88070d2619ac2b285690b6e0f7409588131162102c4024031800227b4021880d00b6201c2d485431396037c3be849b010603ec0908547040e00c2041c043101a00042a189cb13da26ec03c87df00b6020a03bc54300ee24043af408381be1df424d8271100e16a42a185650ad216dc1a188130106129403480530bfe03cc07488050afe102c3d9819d0c96081c03b82cb0a8e22e434481fd0f95020e1ee849b100e16a419081210a7a1ecc10385470d2619ac36f853b100501f604981e080f301e429a881280f30ad4021880d0002016c40385a90a86272c4dd89ed0ada175400a84cb0f96201414588b30d421a8c35388c912be17a403e877d094e01e203ec5a90936084c0dc86c70a8e10d415f405b808620340008543139626ec4f6805b094e1df403e824d04ce09c413b82790f961f7c4c186470b561b3456d881280fb00042a189cb00b6129c3be804313761b243ef807b0b6a0174409407b8aca159c26e898280b700042a189cb137627b4034898300b61df406f84db13b6292c03cc00113da26ec2a189cb01be017c3ef84db027229543d98203008620342d58813051e15c4350891f12de030c29d870480b700044dd89ed0a86272c034898300b61b243ef406989ba1d0202dc0430002150c4e589bb13da016c26d89db00ba292c409405d800226ec40685ab093627b4487867d114225642b883490f95016e0218001137627b43668a1d1026013e3e585690516203400085ab049a1be2021c0010a86272c4dd89ed09421344027815b0086170c4c1856b04e2276c37681a6808700042a189cb13da12844dd84d108ce04cc027877d08ca056c40380430fbe084c29a853b0a7a204c401885f00ba1ecc20886a1123e05ac464896f118a0dfc02d809b02860bd43f8847f05ca042403680890011019617a830d0732200a02dc5ad093e04fa021c0010a86272c4f6815d1375008624e89048003203c297880f00b2202c0008021101a016c02188070efa123c29685310a66204c38d81c71339010e40580010efa0084406848f00b22014296881300ca010c36482a08087202c02c880500422034000877d091e14b440980650b9a089c02181ad09bd010e000804280cb17343a88811124a089c298858b035a200c04187f080b7203c010880d00021df440587df00b61ecc34386790c4a00dc06d405b8a66203a010c00100b2201440580210b0e16e42e585c910261f7c403840b0ade1a8448f8533006f1df43d981c702150086000880b004214cc3d981c7006e1d4440889250966155c29681f5044e204c3ef828f0b1e233201bc0210a66000402d8037044e) (q (ReplayFast.packedGroup 6 0x166c3f2401d8002149c00c88330fee0e8c49282a10a3a210c00787d10afa14cc29787bb107e14b4298884700c604c414883c3072e19542cd887f0fca1af40434019924a1b4c150400d8002148c28e800d10ae1d4429784b3003200742e48531035a0dbc1dd8505044e012408f401d8032000429187510a3a215c2978059105e213441d801d11ea007c298888305fe20843b7878d0146009c102814b0de9007e00085230a3a215c29680010a461fb400e88f5107600643a8851d10ae14bc02c882f109a12cc56e813512061a8417f891f015a0994173401d8002148c28e853310ad006600085230a3a215c297884d0ffe00642c385c90b9616e441d853315ba000429187ed0a3a215c47a828f0a620e5c41040198002148c3ff87510a3a215c297884d00b212cc29988f5002e1dbc014808d0f1a02ec2988820802f14c428288210a5a0bfc38d86ad05fa1e3411c8654801b0034000852b0a3a1e9c25985bd09a2158c2b280170cde09d200bc4d10b7a15942b184b3003227941348a33002e0aa200cc4d10b7a12cc4c3801c801b134400684b301da1192006c4d10002147400f800d129a212a006c46f0002147400c81390f16007c0ae87eb0da620e438c86e50e9213442328481020e12d441681170ffa00942d9890b002a09343eb853907a61f0430e8285001a181c0658240804b000428e8859096200ba00fc0190002147400f884b00021474268815d0276118403b885902721e2c3f586d30a7a1f040ef80250bfe0b1c19e853b08760f4403686fb005900960ff80010a3a20e438c86e50e9220b408b840b12061a8434f891f0c1a051446281e9079a051c07c807f066a0ccc2ed401f80021474268815d003204ec230807710b2000c2c381390f161b4c2378025005e17fc29f8a1d003d00be000851d10721c643728749105a045c205856f0d3e18341e680c5127622743eb402d839e1442012c8590fd61f040ef814b03fe233200cc4d108ce000428e84d1004a03b400185b310b2161c4e886d310721c643728749020e20b408b805f0816099c2b789690fad00364bf8b030c42247c43f865d029e10340c3802e800300c40008543139626ec4f6802d0902041c4028037100e0034409840b0b26006413382710f961f7c44486a11192010c40684b7096a1df40908a3e808700c40008543005a041c40289ed1376006413387cb001a204c13887df0516093401b88070816164c444869f0c0e090406580c90d4e17a435086730902202c4e586cb0e621c0c4d8847308ea1df40d08127097a00bc3f84019806e201c000800d1026164c0188543005a041c402840b0902202c4e589bb13da00642b786a10d3e19cc30684750086175402d87cb112a071c03580c50a060f741e6405b8002150c00c800d006e27b44dd89cb005a010c2ea82b50062204c4038593020e2014205856f0d3e183430385190a3e1b2c398870300af17dc1988183009f0ccc020c5dd052617e431582590482032434a4019800200dc0168543139612d409087f1096e1df4403800d1026164c0188107100a26ec4f6815d062a1f7c1ee8213128a1a2c344860d114222cc51287ca801b00b40008543139626ec4f68019008616cc00c8037100e00c40008543005a041c40284811016272c4dd89ed0d961c0c40685a900821f7c0278139043612f40ed87b310c21fc409082290a8e1d7c3488693022a257c43f866b001a004c20683e500ad013e00089ed1376150c4e58031005a00dc403801900821f7c406810710161df426785390f66071c0dc804f0ad2016c1ff82e908d620340dc8481025a03aa02dc001040e00b42408031101626ec4f680f501d204b40b4861110e625fc43b87cb050622e2027c4db0c8e117c1d540438aca159c323845f01e901062db856509b6191c22f80428033000401b8807137627b413887df0b5a00b424080311016150c4e580190fe2048402084b70efa084c4a2869110fe11d429c81c68083000401b80190242201c4dd89ed04e21f7c2d6802d0902203407e85390f66080c2f34019800200dc40389bb13da09c43ef85ad13b60cdc2a189cb04ce1f2c01684810062202c18984bd096a203429c8018806f00042a189cb137627b401b803980b609dc13c864700e900de01880010a8600b408388050902202c4e589bb13da1b2c3988703102600dc126826704e21f2c3ef828b0b2a15c4350869f0d4e19cc30385e908ea11cc12080cb01920684093802f0fe212f425a877d1362203201bc813005a00042a189cb137627b401b800b0fbe00e410d877d0082134402e4041800226ec2b2800113da00b44dd8543139600dc00587df007207840ed821d012e00c440588130b86203410e81f503de14fc12383930f960a2c3604039902600042ca89ed137600c440584810a86272c096813908be04ec230877d1306084c50e856b0f96170c1458959101a133c33a86a10d461b040dc82f50c2a257c1c684fd02de0d7401c83268017171c10c81db08be04ec0054037800226ec409854313961b243d987df051e00042ca85431396218401684810062202c4f688cd0ae2071c3508139097a23240ed85470452093a016c031101600042a189cb137627b4365873100821f7c01b84d109b6058440689db0b56013c02d881300ba1df409c8a5513de1ecc43082290ebe267c14788cd0d42) (ReplayFast.packedGroup 6 0x27c423382e9049a1e2c09687fd00c22c1c12081b9093a00ec40f8185057a0be405e400f8002147429580070f4e2a544e584dd00d2003c011882c801f000428e852b000e1e9c54a8277139613740078568802312f41148a36801f0f74000851d0a56001c3d38a95139601a413b813b009a0144171800d0072216436487eb003a1a8434f864d123e1834198800f0f16004425283d3019e0784039853f01160e841bd401180021474003878b07ba14ac3d38a9504ee272c09d805103161c643728749001a13d417584cf00220b6c067853b0f82207c0a28415018e0f32007c4bd05d600445414007802e249400385bf001d001e00680170002149c00c87e50a5a211c2cc80070fee0a8427a800f0a660eec2978345045605ca007c52f002e0004293800d0a5a0a84492800f0fa200643f28847003a1a7c306873f0e1e1b6402c882700c6044c44e4019802e0a8449285c1044e003427a84de800f005c00085270542249400684f5000e161c00c85a10fc9006600b80010a4e003400385990031001e00080170a4e001c00cc52d108d001e00080170a6204c41c88527000e209c09e852f107d001e2b6852f000d005e29880010a56005c3cd80190eaa0e543a880250a661e4401480450f2614b43d582910056101c20a83c90f3900a6000852b002e1e6c00c87550a661e44051800d0f3e02a406c84ec804b000429580170f3600643aa83950ea2161c2e085bf0b621e543cf87ab022a1d3c20887910a7a01643ce81190add006600b8751001a13d4000852b00321dcc25d80290f3e00b42d887ab0a5e0092016c4bb0052266c297852d04fd00a62df8152804b0004295879b00b21e7420a800d09ea1e8c11a875108620e3c2cb810d12aa026c263803f0b82266a00cc0010a56005c00c85330f210066000852b002e02a40068017000214ac3cd8019098e127429787a300b200d43ce4019802e000429584b90a5a1eac2978167001a000429587a3091e000429580590f3a1e8c0f2800d082a22b443f86a30ade23ec2cb87950be61e7a00bc00d0002148c00c801705fe1e34012822d057614c429786810a5a161c410884d00b22b74247882f159a1ae2012c53100320004291876f10420094000852300321fb400684f50a6614b447a8add130a0a3c073402580320004291876f002e089c01285cd0359009600c852d15ba00042918821072a003427a85a30a5e14cc02c88f5105e028c08640178a5e000429180190a62208401287ff109a0164016853311ea005c3b78029017602343c6402d8002148c02c882f109a0e440068587027a2b742dd883b022210243e440258002148c00c84a3109a12043ff853110420e4417e872d0002148c02c882f137214b456e401f887224f4332401b8ade180c1e640198a6214cc00d801f005a006200fc22d04e2077404a864701c5006600d801f004a15b400c800d09ea15cc3f087e300661f7200fc4b9003d00ce000838f08222554019402d804a15b400780cd0032003427a8573000214bc02c85710e361a84352891f02d619ac01684b909760cec56880f10766050449483df0f0225fc414402d803200942b6800d09ea15cc00780cd0ae21a8c4af86a10ce605ac48f80590e36006c016801f01e20bfc00684f5025e0504053894906b500b619d801f80d202ac13c80b6803714bc012802d001a003c00c8a81003600dc208856d09ea15cc06688dd0d4205ac05c80b100b204943ab82ff003d00de2b680cd09ea15cc0258136803700b400c8a81004a15b400785cf0e36006c3b287b90f9e0a44015c89b1229006e2b6871b056a2a0400680010a46147429585970ade1a8434f86a502d6181c306866b0056276405c83630e76006c37585f70e460d7c0c18040805b00942b68019001e003400085230a561c1c39a86cf102e1f343da8597005a0ad42e085cf008e1c6c018c56f0d3e181c3068056805f0cc4027402d801e1f340128291001a006440b85970ec22a042b680010fc200b402c85710e36205435283df0cd602ca016c00f0f9a0a442518201022a165c2b888cd0d4e050c2f48a49057e1dfc0d8822b114d0096012852d104500962978024804f16bc49c4025801a13d400085330a5a003c03382ff0335007e3788150803b16644ac40198b7e02d403d82790c8d003600085270a461474295800d10a21e944208853001e1f5400c8837032a16fc01c882b10aa14c440e8415003a1414299876b0f7e0e5427786c90fd1007640e8481094612e41108aaa80330004291800d10a6149c420852b0f4a14744288019003a101c0028007094601a42ff83d0803b20ac205852d10a9006600680010a3a214429587a50a46214c00c852d10aa003c3ea801d02d61a84299857905221efa00ec4310a6214cc0ab4019801a000429188530a561e9428e8851001e1f5429388410032161c2e085b10fd2215444486a1123e14cc29782ff03a90066000852b001a1e9428e8851045a10c429388410a620aec19d852f05fe2aac3688848801b0004293851d001a210c49282a10afa16f400c8833003a12fc29881310ec6007c1598766803f149c28e88430a661eec00787d10afa209c013816b0a5a1a844898846803b007400085270fee0064419892505421474421800f0fa216f429685310a5e14cc2a98a35108e04c41e2883f0f761584148839701c6))) (q (ReplayFast.packedGroup 6 0x2c00784f5000a045c00b80198c8e000e27a8005105a27dc41c846b00be000c4ed85d505d225c429a87fd08121f244254017800e000428e87c10016003427a89cb152a14ac3d38005022e20b43f5800f107209e400b80190eda01bc00d881f0a6e03d42ea85668037102401340198452078a00bc007000214743e087eb0f1614ac3d38a950016003427a89cb000a045c41689f71072005c3fe849d004219fc33e8673114224ac481884b0a6a2162002c0050baa132a00bc007000214744e5852b0f4e003c54a827900fa1f0400c881f002e08ec35d801b0011007638c86e50e92007a00bc279002d006e18482e505c1006600380010a3a14ac3d3800f152a09e43f5800b001a13d44fb8839071e102449c876d002f02540f0400f802e14d400b853900021474003852b0f4e272c09c878b001a212c247800b002e001408b882d152a003c3eb88390e321b943a487c1125619c433c860d0c4a0f4c3f582710b6e1594323818306620ccc06e85dd030a2274206886c802f001c000851d10b2003c3eb8017000214740038859001620e438c86e50e9214ac3d38a951396003427a87eb0baa0074265869f105a045c306840b1139005e00680070002147400588390b2e003c3eb852b0f4e272c09c878b02762a5415a8271002220b42ff856909b606743b68017151e14fc29d87c11196212a00bc0070016000428e852b0f4e272c09d8a9504e2003c15a8011105a17fc2b484db033a01bc3b6864701ba003441c85970fae04e43c587190dca1d24291856f0d421a7c35186a502d6181c4af866b03061d2c0c287fd002e0fa44e485df0c52096400c829302090066003800b00de272c22f80010a3a14ac3d3813b152a17fc00684f506960d4443a837f02be0e2440f40178872035421b4011801a001c000851d001620e42cb87d70e321b943a485230a56102c018400f800e272c000851d0a561e9c09d800b152a003427a801504ce003c26d824909d6077400885d50596035a008c0070002147454a89cb0a561e9c00a81390f1604b400685b70fd606e429a853910961f0424780ea801f001c000851d025a14ac3d389cb027204ec54a8015001a002c00787eb09ea17543c581b90022287407480530686119424085350a72212c07587c08023001c54a80010a3a14ac49d87a6801f000428e800713962a5429587a7002a04ec13385b710b2092400380010a3a002c41c8a950a561e9c50e85ff105a102c1ee89cb002a161c062801a8017001c000851d152a14ac3d389cb00161f5c00a85c70fd6161c133800d00721b943a48523001e28741f88983105a062c09d806908d607840ed81f500221e2c0dc80170d4e17a419880190572038412b401984ce078414181df1172021406740178002147429580070f4e2a5400587d71396003c50e83f1105a00542e38587007221642b886b9041e077a007c007152a000428e852b0f4e272c00587d704ce136c26e800f08c607842758248801f001c54a89cb0c8e0374000851d0a561e9c00587d7002a156c26e84db0b8e1fac2c38267001a00e442c86e50e92148c06b82830ae201c412486a7105a140c27585e9066211a40ee813903ea1e2c0dc82b9031e095a005c00f001a000428e80070a561e9c54a89cb0072216400b846508d61204005813902761e2c4c1802d0d46257c00c87eb0b32243a00cc2710b8e15aa00bc0070002147429587a7152a272c01c88590c8e005c00c828305160a443f587c10b8e046c45d401980021474003852b0f4e272c09c878b152a191c06e84db13b6006400680010a3a001c29587a7152a272c01c885908621b943a485710d3e1a8c303895f0306009400380010a3a14ac3d38a95139600e442c87190dca1d2429187eb0b8e194c017882c802f001c54a89cb001e0034000851d0a561e9c01c885908d21204005801712b61e2c01585710d46257c48780288057001c000851d139614ac3d38a9509b6276c00c40178002147400389cb152a14ac3d3800b09b6276c01c808f105a005c00cc58700f5005e0038a951396191c000851d0a561e9c01c8859003215c2007c0070002147400b882d0a561e9c54a89cb001e04e43c586c90fd60034000851d000e14ac3d38a95139600e442c801d0d3e060c351895f0c0e06e4145859906620ccc19a84310e321b943a48187018e13e427d8241093a094c01e400f800e000428e8017105a00ac1988335152a003c4c1800d0a561e9c4e5803910b21c64372874908ce002c016869f0c0e060c0c380c7048209342b4402d803a15c43f5858711a5002e01c885905160a443f587c104e2002a00cc0190d3d00ae00380010a3a003429587a7152a272c01c88590c8e118c00c869f003a00a636487ea8033037400380010a3a0cc419983350a561e9c54a89cb0072216438c86e50e9218340c185d9030e06142eb80c70bfa105c1e6837901020274052876d0f8202544da4017800e2a540078983001a000428e852b0f4e272c01c885908621b943a484cb0d92161c3f5801d0d46257c0c180170c8e157423180dd00321e2c012c1b9121e13ec24e8339069a00f200cc0010a3a001c29587a7001a13d4291821b00aa0f4200bc00d00021474003852b0f4e2a544e5803910b21b243f5801d0d4e17a434f86070d42185414584cb0b0e02fc007898308621c643a482c70ad2) (q (ReplayFast.packedGroup 4 0x137455a807d08d20b94004855515ea03d40ce80970026005637180148027003400380010a3a14ac3d38a950006288c42c82b509ea148c00880af1059001613887fd06ca119c26d864709ba2ad43e0889f0f1612740ed8af501ea06742b382cb012e288c2c388b910b226343eb4003801e001c000851d001614ac3d38a951396003427a8005022e000c13c80188007000428e852b000e1e9c00b800b001a13d44e58a95000a045c3f589f7001e20e438c86e5043607840ed878b011607d410e81b90eda01bc04b811500361f5c0018a49058203fc144825104a61c5c31f843d05c619a44af8a2709fd000e000851d000e003427a89cb152a14ac3d3800b002e003c0f081db043a025c00d87d700de1db40458005022e1fac41c86310c6a1934335837b00260b8c3fe8003139a212a00dc01511be1752001c0071396003c000851d0a561e9c54a80030c8e11a424080dd0fd6002c41c801703b608743b6811500de003410d878b037207d427a8005022e20b44fb87190dca0bb400d829d0cfe1a1420682510ce619ac0a486408007001c000851d13962a54007852b0f4e002c00684f5000a045c001401b801a001c000851d0fd6002c41c876d022a01bc27a89cb152a14ac3d38005022e20b44fb801c802f000428e80070a561e9c54a800d1396) (ReplayFast.packedGroup 3 0x10a5614740038a950f4e003c001827114f2001c54a800f1396002426d846b000e272c54a800909b60014000851d0a561e9c0018271001e002c05f805e8013001c54a80010a3a14ac3d3800304e2003c4e58af503b6089404b80150006000428e852b000e1e9c0078af5152a09c40ed8225012e272c004864701ea004a004c007152a000428e852b0f4e000c1388419000a000c15a80010a3a14ac00387a7152a272c42c8011105a2b04011812a800b001c00789cb08ce000428e800d000e272c54a852b0f4e002c41c800f0006001413884db0c8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095578 : (runProg 6 (evenMask 217) (s1095578,get4 s1095578 0) p1095578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h54 h55 h58 h106 h123 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1095578 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4112,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1381,(R Z2378 u106 106),Z3386⟩,⟨(R (R Z391 u25 25) u41 41),Z1533,Z2647,Z3829⟩,⟨(R u71 Z723 71),Z1760,Z2892,Z3956⟩,⟨Z1003,(R (R Z2193 u41 41) u59 59),Z3247,Z4039⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4130,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1408,Z2412,Z3577⟩,⟨Z480,Z1565,Z2674,Z3883⟩,⟨Z787,Z1837,(R u58 (R u57 Z2951 57) 58),Z3978⟩,⟨(R u21 (R u7 Z1122 7) 21),Z2233,Z3277,Z4056⟩⟩,⟨⟨⟨Z188,Z4149,Z188,Z188⟩,(R (R Z1451 u25 25) u61 61),Z2464,Z3654⟩,⟨Z578,Z1613,Z2691,Z3912⟩,⟨Z897,(R u70 Z1947 70),(R u123 Z3050 123),Z4002⟩,⟨Z1194,Z2269,Z3303,Z4074⟩⟩,⟨⟨(R u71 Z309 71),Z1511,Z2583,Z3756⟩,⟨(R u6 Z647 6),(R (R (R Z1687 u101 101) u105 105) u113 113),(R Z2803 u117 117),Z3931⟩,⟨Z948,Z2022,Z3204,Z4022⟩,⟨(R (R Z1320 u89 89) u122 122),Z2331,Z3331,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4116 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1386,Z2383,Z3432⟩,⟨(R (R Z417 u89 89) u105 105),Z1537,Z2651,Z3858⟩,⟨(R u71 Z730 71),Z1774,Z2903,Z3960⟩,⟨(R u21 (R Z1025 u5 5) 21),(R u123 Z2202 123),Z3265,Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4134,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1415,Z2422,Z3602⟩,⟨Z490,Z1581,Z2678,Z3896⟩,⟨(R u65 Z821 65),Z1848,(R u58 (R u57 Z2955 57) 58),Z3986⟩,⟨(R u71 Z1153 71),Z2237,Z3281,Z4061⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4154,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2469,Z3707⟩,⟨Z596,Z1619,Z2695,Z3916⟩,⟨Z905,(R Z1952 u101 101),(R u123 Z3083 123),Z4009⟩,⟨Z1202,(R Z2275 u106 106),Z3307,Z4078⟩⟩,⟨⟨(R u71 Z313 71),Z1516,(R (R Z2591 u113 113) u122 122),Z3761⟩,⟨(R u70 Z668 70),Z1731,Z2841,Z3935⟩,⟨Z973,Z2045,(R (R Z3209 u122 122) u125 125),Z4026⟩,⟨(R (R Z1345 u25 25) u59 59),Z2340,Z3339,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4121 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1392,Z2388,Z3508⟩,⟨Z450,Z1547,Z2655,Z3862⟩,⟨Z749,Z1798,Z2908,Z3966⟩,⟨(R u70 Z1095 70),Z2225,Z3269,Z4048⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4139,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1419,Z2435,Z3616⟩,⟨Z552,Z1585,Z2683,Z3904⟩,⟨Z878,(R u53 (R u37 Z1860 37) 53),(R u123 (R u121 Z3028 121) 123),(R Z3993 u106 106)⟩,⟨Z1163,Z2242,Z3291,Z4065⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4162,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1483,Z2482,Z3718⟩,⟨Z613,Z1635,Z2790,Z3920⟩,⟨Z925,(R u37 (R u7 Z1971 7) 37),(R u123 Z3087 123),Z4014⟩,⟨Z1212,(R (R (R Z2323 u101 101) u105 105) u125 125),Z3313,Z4083⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1520,Z2604,Z3786⟩,⟨(R u70 Z676 70),(R Z1744 u106 106),(R Z2856 u117 117),Z3941⟩,⟨Z987,Z2059,(R (R (R Z3233 u55 55) u59 59) u61 61),Z4031⟩,⟨Z1365,Z2358,Z3372,(R Z4102 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4125,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1402,Z2399,Z3524⟩,⟨(R Z472 u106 106),Z1561,Z2664,Z3875⟩,⟨Z778,Z1823,(R u58 (R u57 Z2947 57) 58),Z3973⟩,⟨(R u70 Z1102 70),Z2229,Z3273,(R Z4052 u106 106)⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,Z1423,Z2458,Z3620⟩,⟨Z574,Z1609,Z2687,Z3908⟩,⟨Z886,(R u37 (R u6 Z1909 6) 37),(R u123 (R u121 Z3038 121) 123),Z3998⟩,⟨Z1181,Z2258,Z3295,Z4069⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4166,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1507,Z2487,Z3724⟩,⟨(R Z627 u69 69),Z1639,Z2794,Z3925⟩,⟨Z937,(R u71 Z2004 71),Z3158,Z4018⟩,⟨Z1269,(R (R (R Z2327 u101 101) u105 105) u125 125),Z3318,Z4088⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1526,(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨(R u7 Z697 7),Z1751,(R (R Z2881 u54 54) u55 55),Z3948⟩,⟨Z999,(R u58 Z2136 58),(R (R (R Z3237 u55 55) u59 59) u61 61),Z4035⟩,⟨Z1377,Z2369,Z3378,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4113 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1382,(R Z2380 u106 106),Z3388⟩,⟨(R u65 Z396 65),Z1534,Z2648,Z3830⟩,⟨(R u71 Z726 71),Z1763,Z2896,(R Z3957 u106 106)⟩,⟨(R u53 (R u21 Z1013 21) 53),(R (R Z2194 u41 41) u59 59),(R u123 Z3256 123),Z4040⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4131,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1412,Z2419,Z3578⟩,⟨Z484,Z1573,Z2675,Z3884⟩,⟨Z789,Z1839,(R u58 (R u57 Z2952 57) 58),Z3980⟩,⟨(R u71 Z1142 71),Z2234,Z3278,Z4057⟩⟩,⟨⟨⟨Z189,Z4150,Z189,Z189⟩,Z1457,Z2465,Z3656⟩,⟨Z579,Z1614,Z2692,Z3913⟩,⟨Z898,(R u70 Z1949 70),Z3052,Z4003⟩,⟨Z1196,(R Z2270 u106 106),Z3304,Z4075⟩⟩,⟨⟨(R u71 Z310 71),Z1512,Z2586,Z3758⟩,⟨(R u70 Z661 70),Z1693,(R Z2804 u117 117),Z3932⟩,⟨Z949,Z2025,(R (R Z3205 u122 122) u125 125),Z4023⟩,⟨(R Z1321 u122 122),Z2332,Z3333,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4117 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1387,Z2385,Z3437⟩,⟨Z421,Z1538,Z2652,Z3859⟩,⟨(R u71 Z732 71),Z1775,Z2904,Z3962⟩,⟨Z1057,(R Z2218 u105 105),Z3266,Z4045⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4136,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1416,Z2424,Z3603⟩,⟨Z493,Z1582,Z2679,Z3901⟩,⟨(R (R (R Z840 u85 85) u89 89) u113 113),Z1849,(R u58 (R u57 Z2956 57) 58),Z3987⟩,⟨(R u71 Z1155 71),Z2239,Z3282,Z4062⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4155,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2472,Z3708⟩,⟨Z599,Z1620,Z2696,(R Z3917 u106 106)⟩,⟨Z907,Z1958,(R u123 Z3084 123),Z4010⟩,⟨Z1204,(R u37 Z2285 37),Z3308,(R Z4079 u106 106)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1517,(R (R Z2592 u113 113) u122 122),Z3762⟩,⟨(R u70 Z670 70),(R Z1741 u106 106),(R Z2853 u117 117),Z3936⟩,⟨Z975,Z2048,(R Z3210 u122 122),Z4028⟩,⟨(R (R Z1346 u25 25) u59 59),Z2341,Z3341,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4122 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1393,Z2389,Z3509⟩,⟨Z453,Z1549,Z2656,Z3863⟩,⟨Z755,Z1799,Z2909,Z3967⟩,⟨(R u70 Z1097 70),Z2226,Z3270,Z4049⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4140,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1420,Z2446,Z3617⟩,⟨Z565,Z1586,Z2684,Z3905⟩,⟨Z880,(R u53 (R u37 Z1866 37) 53),(R u123 (R u121 Z3029 121) 123),(R Z3994 u106 106)⟩,⟨Z1168,Z2243,Z3292,(R Z4066 u106 106)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4163,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1484,Z2484,Z3719⟩,⟨Z616,Z1636,Z2791,Z3922⟩,⟨Z926,(R u71 Z1993 71),(R u123 Z3088 123),Z4015⟩,⟨Z1213,(R (R Z2324 u101 101) u105 105),Z3314,Z4084⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1522,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3787⟩,⟨(R u70 Z677 70),(R Z1745 u106 106),(R Z2858 u117 117),Z3942⟩,⟨Z988,Z2060,(R (R Z3234 u59 59) u61 61),Z4032⟩,⟨(R Z1369 u89 89),Z2359,Z3373,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4126,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1403,Z2409,Z3572⟩,⟨Z474,Z1562,Z2665,Z3880⟩,⟨Z781,Z1825,(R u58 (R u57 Z2948 57) 58),Z3974⟩,⟨(R u70 Z1103 70),Z2230,Z3274,Z4053⟩⟩,⟨⟨⟨Z161,Z4145,Z161,Z161⟩,Z1426,Z2460,Z3644⟩,⟨Z575,Z1610,Z2688,Z3909⟩,⟨Z889,(R u6 Z1920 6),(R u123 (R u121 Z3039 121) 123),Z3999⟩,⟨Z1190,Z2266,Z3296,Z4070⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4167,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1508,Z2541,Z3735⟩,⟨(R Z628 u69 69),Z1640,Z2796,Z3926⟩,⟨Z939,(R Z2005 u101 101),Z3198,Z4019⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R (R Z2328 u101 101) u105 105) u125 125),Z3319,Z4089⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1528,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3823⟩,⟨(R u71 Z714 71),Z1752,(R (R Z2883 u54 54) u55 55),Z3950⟩,⟨Z1000,(R Z2139 u41 41),(R u123 Z3243 123),Z4036⟩,⟨Z1378,Z2371,Z3380,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4114 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1383,(R Z2381 u106 106),Z3403⟩,⟨(R u65 Z399 65),Z1535,Z2649,Z3831⟩,⟨(R u71 Z727 71),Z1768,Z2900,(R Z3958 u106 106)⟩,⟨(R u53 (R u21 Z1019 21) 53),(R Z2195 u59 59),(R Z3261 u125 125),Z4041⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4132,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1413,Z2420,Z3579⟩,⟨Z486,Z1575,Z2676,Z3885⟩,⟨Z790,Z1846,(R u58 (R u57 Z2953 57) 58),Z3982⟩,⟨(R u71 Z1144 71),Z2235,Z3279,Z4059⟩⟩,⟨⟨⟨Z190,Z4151,Z190,Z190⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2466,Z3658⟩,⟨Z580,Z1616,Z2693,Z3914⟩,⟨Z900,(R u70 Z1950 70),(R u58 Z3066 58),Z4004⟩,⟨Z1198,(R Z2271 u106 106),Z3305,Z4076⟩⟩,⟨⟨(R u71 Z311 71),Z1513,(R (R Z2588 u113 113) u122 122),Z3759⟩,⟨(R u70 Z664 70),Z1722,Z2838,Z3933⟩,⟨Z950,Z2028,(R (R Z3206 u122 122) u125 125),Z4024⟩,⟨Z1322,Z2333,Z3335,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4119 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1388,Z2386,Z3439⟩,⟨Z434,Z1540,Z2653,Z3860⟩,⟨Z739,Z1780,Z2906,Z3964⟩,⟨(R u21 (R u6 Z1060 6) 21),Z2223,Z3267,Z4046⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4137,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1417,Z2433,Z3613⟩,⟨Z526,Z1583,Z2680,Z3902⟩,⟨Z845,Z1850,(R u123 (R u121 Z3026 121) 123),Z3990⟩,⟨(R u71 Z1156 71),Z2240,Z3283,Z4063⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4156,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1481,Z2473,Z3710⟩,⟨Z607,Z1622,Z2697,(R Z3918 u106 106)⟩,⟨Z913,(R u37 (R u7 Z1962 7) 37),(R u123 Z3085 123),Z4011⟩,⟨Z1207,(R (R Z2299 u41 41) u61 61),Z3309,Z4080⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1518,(R Z2593 u122 122),Z3763⟩,⟨(R u70 Z673 70),Z1742,(R Z2854 u117 117),Z3937⟩,⟨Z976,Z2051,Z3211,Z4029⟩,⟨(R Z1347 u59 59),Z2342,Z3351,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4123,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1394,Z2394,Z3510⟩,⟨Z459,Z1550,Z2657,Z3866⟩,⟨Z758,Z1804,Z2910,Z3968⟩,⟨(R u70 Z1099 70),Z2227,Z3271,Z4050⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4141,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1421,Z2453,Z3618⟩,⟨Z569,Z1587,Z2685,Z3906⟩,⟨Z882,(R u53 (R u37 Z1869 37) 53),(R u123 (R u121 Z3036 121) 123),Z3995⟩,⟨Z1172,Z2255,Z3293,Z4067⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4164,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1485,Z2485,Z3721⟩,⟨Z622,Z1637,Z2792,Z3923⟩,⟨Z931,(R u71 Z1994 71),Z3098,Z4016⟩,⟨Z1214,(R (R Z2325 u105 105) u125 125),Z3315,Z4086⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1523,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3789⟩,⟨(R u70 Z679 70),Z1746,Z2859,Z3944⟩,⟨Z994,Z2061,(R (R Z3235 u55 55) u61 61),Z4033⟩,⟨Z1375,Z2363,Z3375,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4128,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1404,Z2410,Z3574⟩,⟨Z475,Z1563,Z2666,Z3881⟩,⟨Z784,Z1828,(R u58 (R u57 Z2949 57) 58),Z3975⟩,⟨(R Z1105 u85 85),Z2231,Z3275,Z4054⟩⟩,⟨⟨⟨Z163,Z4146,Z163,Z163⟩,Z1427,Z2461,Z3652⟩,⟨Z576,Z1611,Z2689,Z3910⟩,⟨Z892,(R u70 Z1944 70),(R u123 (R u121 Z3040 121) 123),Z4000⟩,⟨Z1191,Z2267,Z3301,Z4071⟩⟩,⟨⟨(R u71 Z303 71),Z1509,Z2579,Z3737⟩,⟨Z633,(R u37 (R u1 Z1653 1) 37),Z2797,Z3927⟩,⟨Z945,Z2011,Z3199,Z4020⟩,⟨(R (R Z1318 u89 89) u122 122),Z2329,Z3320,Z4090⟩⟩,⟨⟨(R u1 Z370 1),Z1531,(R u123 Z2629 123),Z3826⟩,⟨(R u71 Z720 71),Z1754,(R Z2884 u55 55),Z3952⟩,⟨Z1001,Z2170,(R u123 Z3244 123),(R Z4037 u106 106)⟩,⟨Z1379,(R Z2376 u106 106),Z3382,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4115 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1384,Z2382,Z3405⟩,⟨(R u65 Z405 65),Z1536,Z2650,Z3854⟩,⟨(R u71 Z729 71),Z1773,Z2902,Z3959⟩,⟨(R u53 (R u21 Z1022 21) 53),(R (R Z2196 u41 41) u59 59),Z3264,Z4042⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4133,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1414,Z2421,Z3591⟩,⟨Z487,Z1576,Z2677,Z3886⟩,⟨(R u21 (R u1 Z804 1) 21),Z1847,(R u58 (R u57 Z2954 57) 58),Z3984⟩,⟨(R u71 Z1146 71),Z2236,Z3280,Z4060⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4152,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1477 u89 89) u125 125),Z2468,Z3696⟩,⟨Z590,Z1617,Z2694,Z3915⟩,⟨Z903,(R u70 Z1951 70),(R Z3077 u59 59),Z4008⟩,⟨Z1200,(R Z2272 u106 106),Z3306,Z4077⟩⟩,⟨⟨(R u71 Z312 71),Z1514,(R (R Z2589 u113 113) u122 122),Z3760⟩,⟨(R u70 Z667 70),Z1725,Z2839,Z3934⟩,⟨Z951,Z2033,(R (R Z3207 u122 122) u125 125),Z4025⟩,⟨(R (R Z1344 u25 25) u59 59),Z2335,Z3337,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4120 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1390,Z2387,Z3472⟩,⟨Z437,Z1541,Z2654,Z3861⟩,⟨Z746,Z1797,Z2907,Z3965⟩,⟨(R u21 (R u6 Z1065 6) 21),Z2224,Z3268,Z4047⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4138,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1418,Z2434,Z3614⟩,⟨Z550,Z1584,Z2681,Z3903⟩,⟨Z873,Z1851,(R u123 (R u121 Z3027 121) 123),Z3992⟩,⟨(R Z1158 u85 85),Z2241,Z3284,Z4064⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4157,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1482,Z2476,Z3716⟩,⟨Z610,Z1631,Z2698,Z3919⟩,⟨Z916,(R u7 Z1965 7),(R u123 Z3086 123),Z4012⟩,⟨Z1210,Z2306,Z3310,Z4082⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1519,Z2594,Z3784⟩,⟨(R u70 Z674 70),(R Z1743 u106 106),(R Z2855 u117 117),Z3938⟩,⟨Z977,Z2054,(R (R (R Z3232 u55 55) u59 59) u61 61),Z4030⟩,⟨(R u123 Z1355 123),Z2357,Z3352,Z4101⟩⟩⟩,⟨⟨⟨⟨Z35,Z4124,Z35,Z35⟩,Z1395,Z2398,Z3512⟩,⟨(R Z469 u106 106),Z1553,Z2658,Z3868⟩,⟨Z761,Z1820,Z2911,Z3972⟩,⟨(R u70 Z1100 70),Z2228,Z3272,Z4051⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4143,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1422,Z2456,Z3619⟩,⟨Z570,Z1595,Z2686,Z3907⟩,⟨Z884,Z1905,(R u123 (R u121 Z3037 121) 123),Z3996⟩,⟨Z1178,Z2257,Z3294,Z4068⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4165,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1506,Z2486,Z3722⟩,⟨Z625,Z1638,Z2793,Z3924⟩,⟨Z935,(R u71 Z2002 71),(R Z3104 u122 122),Z4017⟩,⟨Z1215,(R (R Z2326 u101 101) u125 125),Z3317,Z4087⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1525,(R (R Z2618 u49 49) u59 59),Z3791⟩,⟨(R u7 Z688 7),Z1749,(R (R Z2880 u54 54) u55 55),Z3946⟩,⟨Z996,Z2063,(R (R Z3236 u55 55) u59 59),Z4034⟩,⟨Z1376,Z2365,Z3376,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4129,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1405,Z2411,Z3575⟩,⟨Z477,Z1564,Z2667,Z3882⟩,⟨Z786,Z1836,(R u58 (R u57 Z2950 57) 58),Z3976⟩,⟨Z1110,Z2232,Z3276,Z4055⟩⟩,⟨⟨⟨Z187,Z4147,Z187,Z187⟩,Z1428,Z2463,Z3653⟩,⟨Z577,Z1612,Z2690,Z3911⟩,⟨Z894,(R u70 Z1946 70),(R u123 (R u121 Z3041 121) 123),Z4001⟩,⟨Z1193,Z2268,Z3302,Z4073⟩⟩,⟨⟨(R u71 Z308 71),Z1510,Z2580,Z3739⟩,⟨(R u6 Z635 6),(R u65 Z1670 65),(R Z2802 u117 117),Z3928⟩,⟨Z947,Z2019,Z3200,(R Z4021 u106 106)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2330,Z3321,(R Z4091 u106 106)⟩⟩,⟨⟨(R u1 Z379 1),Z1532,(R Z2643 u113 113),Z3828⟩,⟨(R u71 Z721 71),Z1757,(R Z2885 u54 54),Z3954⟩,⟨Z1002,(R (R Z2191 u41 41) u59 59),Z3246,Z4038⟩,⟨Z1380,(R Z2377 u106 106),Z3384,Z4111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095578 ok1095578)
