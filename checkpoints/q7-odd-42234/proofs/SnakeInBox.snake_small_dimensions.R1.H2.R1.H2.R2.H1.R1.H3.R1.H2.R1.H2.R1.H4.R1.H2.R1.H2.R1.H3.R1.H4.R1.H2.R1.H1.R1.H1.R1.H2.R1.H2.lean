import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2471854 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304359002353) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 15436144742) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3195163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 7315693605)) (node (node (lf 48930482233367) (lf 3424597) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916265447573) (lf 126458199326806) (lf 103916265447573) (lf 103916265447573)) (lf 5436465227) (lf 8389533805)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 66526963769429) (lf 141303419117745))) (node (node (node (lf 303109) (lf 9482770506747171700960) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 12215001142) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751483038) (lf 69825364451415)) (node (node (lf 10403094675) (lf 3522857) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564253893) (lf 1612349146718330950)) (node (node (lf 6789122479188201341064) (lf 3473761) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819308727) (lf 138553498501216) (lf 12819308727) (lf 12819308727)) (lf 14966972615) (lf 139104127590605)) (node (node (lf 53330676293663) (lf 12885426181) (lf 53330676293663) (lf 53330676293663)) (lf 104466155389082) (lf 136903762026649) (lf 696373))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121824393) (lf 15436226662) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744825) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3424567) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (lf 6107537483) (lf 62129454227497)) (node (node (lf 120407060603027) (lf 3506539) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953542169) (lf 139654889193596) (lf 35737953542169) (lf 35737953542169)) (lf 16175079633) (lf 7449927727)) (node (node (lf 8265006124671624741008) (lf 16643981317) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399665325) (lf 121510733373595) (lf 17249018073))) (node (node (node (lf 918828892453732484) (lf 3293455) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 119856968712216) (lf 32438613270563) (lf 32438613270563)) (lf 1450199766641705027) (lf 141302345490653)) (node (node (lf 47832447049751) (lf 3506497) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 131954281152576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 6241624093) (lf 3473785) (lf 6241624093) (lf 6241624093)) (lf 136901614297257) (lf 1540282755513507910) (lf 62129856716849)) (node (node (lf 125905424130211) (lf 12214919222) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 53332555767837) (lf 139104060407996)))) (node (node (node (node (lf 1335429) (lf 141304358904001) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 16644104312) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 9298167940976811278492)) (node (node (lf 401425) (lf 3490079) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 56630151012419) (lf 128108474179749)) (node (node (lf 84628054252196339615170568) (lf 3473751) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366442524820) (lf 139652339056726) (lf 103366442524820) (lf 103366442524820)) (lf 5302214727) (lf 7315693645)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 1414164371881812010) (lf 123709622509781) (lf 9445818464107209818288))) (node (node (node (lf 1351813) (lf 9482770504547611443392) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 12886089792) (lf 26940786663433) (lf 26940786663433)) (lf 35738356162593) (lf 69825364418639)) (node (node (lf 29138736029715) (lf 3326251) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (lf 14564335813) (lf 15638257863)) (node (node (lf 7969822190145161576584) (lf 3424613) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 1080994217999302828)) (node (node (lf 87046200935750735069642768) (lf 14362001413) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026781) (lf 16711884953) (lf 2039991))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 97318121808009) (lf 16644186232) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728441) (lf 9371954918371161129118)) (node (node (lf 7822122132367603810436) (lf 3359035) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 3375473) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 12544200349672429617172) (lf 69826438291503)) (node (node (lf 1306066984232058915) (lf 17046683653) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139100906021021) (lf 999920078253801626) (lf 141303956185305))) (node (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 131951596797976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 111063963566275) (lf 123710025113761)) (node (node (lf 100615582834835) (lf 3178821) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751766697) (lf 117661971955796) (lf 106114751766697) (lf 106114751766697)) (lf 14027432139) (lf 16175145129)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 136902151184565) (lf 1540282755446259734) (lf 13577312605488510992464)) (node (node (lf 99517413531813) (lf 12886007872) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211759) (lf 123709890977949) (lf 210015244632126)))) (node (node (node (node (lf 1597575) (lf 141304224751809) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 17046757502) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 53332690034775)) (node (node (lf 1450129) (lf 3391779) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 105565196386356) (lf 12684992683) (lf 12684992683)) (lf 12027736546106338197510) (lf 127558718357668)) (node (node (lf 84122774184073) (lf 3391835) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (lf 7449862223) (lf 62129722662957)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 15101272279) (lf 991333))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 14362484822) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568160) (lf 140202833862875)) (node (node (lf 83418980840616371656237060) (lf 3211569) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (lf 15638143185) (lf 1908841)) (node (node (lf 50031738724379) (lf 3424615) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (lf 12396716465226540220432) (lf 7584211047)) (node (node (lf 123708011454623) (lf 15033171973) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 52232909840411) (lf 1892567))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545776) (lf 53332555800657)) (node (node (lf 30238247673875) (lf 3277117) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416622121) (lf 138550948364346) (lf 35737416622121) (lf 35737416622121)) (lf 120410416439491) (lf 16175145191)) (node (node (lf 981886983952629915) (lf 3482023) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279021593) (lf 121510330671253) (lf 1144046262788341966)) (node (node (lf 93469629776035) (lf 1187975) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 53332555817045) (lf 2072701))) (node (node (node (lf 1433745) (lf 3211543) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 98967321215016) (lf 102816082649251) (lf 102816082649251)) (lf 14295802051) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 3227975) (lf 118209782161559) (lf 118209782161559)) (node (lf 7084346957107568115856) (lf 126458065109076) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432133) (lf 7315480619)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 999917878962077846) (lf 13577312604388730732592)) (node (node (lf 6641602578041397330052) (lf 14362402902) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956063) (lf 139103053766861) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 141303956250849) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 11275477032) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 69825498701911)) (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 123157382692916) (lf 15906250925) (lf 15906250925)) (lf 14430101703) (lf 61029942616135)) (node (node (lf 119307817394325) (lf 3318163) (lf 119307817394325) (lf 119307817394325)) (node (lf 1396149973103861782) (lf 125359358771296) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 16040730831) (lf 132507057823949)) (node (node (lf 14966841503) (lf 12214255621) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 136904298930389) (lf 1024085))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 15033573472) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 122610245099727)) (node (node (lf 99516339626131) (lf 3391797) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 136351656640566) (lf 11879702699) (lf 11879702699)) (lf 1044953874094915720) (lf 66528037642343)) (node (node (lf 10404368998033204142098) (lf 3359083) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772715033) (lf 138554572243056) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353743) (lf 62129856897071)) (node (node (lf 123708011454617) (lf 15435874309) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187765) (lf 1558296054712582170) (lf 2039929))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 102264782405656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 12986944728738600517664)) (node (node (lf 47832447000599) (lf 3375425) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 119859653066816) (lf 62125695672361) (lf 62125695672361)) (lf 119860593516738) (lf 136905372803301)) (node (node (lf 1946378261) (lf 3375481) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 120960574849172) (lf 1144045712428351662)) (node (node (lf 88253503491431971867082756) (lf 11275395112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 68725718605909) (lf 141304224522429))) (node (node (node (lf 1695879) (lf 3473689) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 125908377182403) (lf 9445746396616225063072)) (node (node (lf 7896026205551422750854) (lf 3178833) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827363070096) (lf 139652204838996) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906480325) (lf 1630363545496010794)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 7084382990303170461848) (lf 48934106603545) (lf 141303419347177)) (node (node (lf 1368103) (lf 15033491552) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 123709890928797) (lf 141304358756543))))) (node (node (node (node (node (lf 286725) (lf 141304359002337) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 16107044871) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 9298167940976811344076)) (node (node (lf 1187857) (lf 3244315) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 13134568226422339960868)) (node (node (lf 48929945346057) (lf 3359063) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 7584194637)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 53332287332377) (lf 9445818464107210014928))) (node (node (node (lf 565253) (lf 9482770506747171700928) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 12482723857) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588483047582) (lf 52232909938719)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 1612349146718330918)) (node (node (lf 7969714099905612644488) (lf 3490145) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 139104127590573)) (node (node (lf 53328528777241) (lf 12885991488) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 16711950553) (lf 2089209))) (node (node (node (lf 11342651529) (lf 3547567) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289447) (lf 16107044881) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 9371954918371161194702)) (node (node (lf 117110136316053) (lf 3473719) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 117660227125306) (lf 12819226795) (lf 12819226795)) (lf 50033081278531) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 3539307) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023605) (lf 8855446076609906966672) (lf 8523735119)) (node (node (lf 1335331) (lf 16644087928) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 122060556427466) (lf 17249018041))) (node (node (node (lf 253969) (lf 3326223) (lf 253969) (lf 253969)) (node (lf 3959791659) (lf 123155503644696) (lf 3959791659) (lf 3959791659)) (lf 13356277955) (lf 141302345490649)) (node (node (lf 84022336846697872777953286) (lf 3522881) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (lf 7315497035) (lf 15638241449)) (node (node (lf 10805813403) (lf 3506553) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 1540282755513507862) (lf 62129722695761)) (node (node (lf 99517413499043) (lf 12482723847) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244527) (lf 123709890978005) (lf 1153060608667254972)))) (node (node (node (node (lf 1597573) (lf 141304358772929) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 16912449543) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 9298154428528259072156)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 139649252048936) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 130307497435301)) (node (node (lf 84628054252200188107210760) (lf 3490135) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101167217803412) (lf 123159932829786) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 7315693613)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 1414164371881811994) (lf 14564384981) (lf 9445818464106941382832))) (node (node (node (lf 1613957) (lf 9482761497348356702400) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 14227767313) (lf 57727649128487) (lf 57727649128487)) (lf 35738222010417) (lf 69825364418591)) (node (node (lf 46731190542357) (lf 3457325) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (lf 15638077637) (lf 15638257831)) (node (node (lf 7969822190145161560200) (lf 3539301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558581) (lf 138553766936676) (lf 35737953558581) (lf 35737953558581)) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 87046201075363972919820304) (lf 14362386518) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723839311931) (lf 9150593986187843240088) (lf 2089191))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 16912449553) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728417) (lf 9371954918370892693662)) (node (node (lf 7822230220957683957892) (lf 3391803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 15638257893)) (node (node (lf 120409073868947) (lf 3408241) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 121510599237829) (lf 132507192058063)) (node (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 120960977551514) (lf 141303956185273))) (node (node (node (lf 647215) (lf 3195157) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 136349643374616) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 141302345490593)) (node (node (lf 118207768879251) (lf 3342661) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 119860995244116) (lf 132503030833321) (lf 132503030833321)) (lf 13758980293) (lf 16712016041)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 14967054551) (lf 13577312605488510992432)) (node (node (lf 125905692598437) (lf 14227767303) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 121510733455565) (lf 210015244501054)))) (node (node (node (node (lf 1335443) (lf 141304224686305) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 10200743953) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 69825498701915)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 116560312827956) (lf 15906218155) (lf 15906218155)) (lf 13893165251) (lf 129757741613220)) (node (node (lf 101715094462613) (lf 3440987) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772698647) (lf 136354072559706) (lf 31339772698647) (lf 31339772698647)) (lf 14027448523) (lf 68727060930605)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 16711885015) (lf 991317))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 14630469649) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779502624) (lf 123710025195679)) (node (node (lf 86321931657363) (lf 3244337) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (lf 1044953874766020804) (lf 62129454243941)) (node (node (lf 50031738740763) (lf 3457383) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558569) (lf 138553901154406) (lf 35737953558569) (lf 35737953558569)) (lf 14027448525) (lf 8523751535)) (node (node (lf 106113677893785) (lf 15033475168) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 1558297154291458122) (lf 1892535))) (node (node (node (lf 1286289) (lf 3260685) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 92369177608216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 53332555735073)) (node (node (lf 47830433718291) (lf 3309885) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688745) (lf 139650460008506) (lf 62125695688745) (lf 62125695688745)) (lf 113263389532354) (lf 132506789404841)) (node (node (lf 981886983818403986) (lf 3506545) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719541) (lf 120960776315076) (lf 1144046262788341934)) (node (node (lf 1351717) (lf 10200743943) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 53332555817037) (lf 1711436585126035516))) (node (node (node (lf 1695889) (lf 3375385) (lf 1695889) (lf 1695889)) (node (lf 95669055742114) (lf 100066832859176) (lf 95669055742114) (lf 95669055742114)) (lf 15369543875) (lf 9445746397716005191840)) (node (node (lf 6715326495144419672198) (lf 3162443) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855234388183685070992) (lf 131955623329876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832771277) (lf 7449698347)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 136902151184553) (lf 1777753) (lf 141303419363565)) (node (node (lf 8412490009117514285188) (lf 14630469639) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 139103053766813) (lf 17249067247)))) (node (node (node (node (lf 1089541) (lf 141303956250817) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 12080021521) (lf 127005338427555) (lf 127005338427555)) (lf 7084410014100092207262) (lf 53332690001951)) (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 15503843527) (lf 61029942616103)) (node (node (lf 101715094446217) (lf 3375457) (lf 101715094446217) (lf 101715094446217)) (node (lf 1396146674501730326) (lf 126458870415456) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 13893198023) (lf 132507057823917)) (node (node (lf 1318945) (lf 12214902838) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 123709622493337) (lf 1024053))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 15301640209) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744829) (lf 140202699612375)) (node (node (lf 117108525670547) (lf 3424565) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 138550679928886) (lf 11879702695) (lf 11879702695)) (lf 1044953874766020744) (lf 62129454243881)) (node (node (lf 87421711769747) (lf 3391851) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136297) (lf 139654083887216) (lf 66524279136297) (lf 66524279136297)) (lf 15101206733) (lf 69826572574767)) (node (node (lf 7084274890716363292816) (lf 15436128358) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 1558297154224209946) (lf 8121032793))) (node (node (node (lf 1417373) (lf 3211535) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 105563317338136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 12986944728738600452128)) (node (node (lf 30238650327059) (lf 3408193) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 16175145189)) (node (node (lf 4093878299) (lf 3408249) (lf 4093878299) (lf 4093878299)) (lf 106115288719529) (lf 990910679573102740) (lf 1974385)) (node (node (lf 88255274414894044026257412) (lf 12080021511) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401632412) (lf 51133398294557) (lf 140754468831452))) (node (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 117659019165736) (lf 3288703019) (lf 3288703019)) (lf 14295867589) (lf 1876069)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 15906611405) (lf 199018987208746)) (node (node (lf 2214846491) (lf 3506559) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433594024) (lf 66526963769431) (lf 141303419347153)) (node (node (lf 30239321546787) (lf 15301640199) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 139103322218701) (lf 17114587327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304359002305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724199971) (lf 16107233392) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117051) (lf 8265136760400524181660)) (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 131952670539816) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 130307766132933)) (node (node (lf 48932092846103) (lf 3408215) (lf 48932092846103) (lf 48932092846103)) (node (lf 103915996881045) (lf 136353804124246) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 7584194605)) (node (node (lf 86441664369572614550798358) (lf 139269) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399003) (lf 66526426865689) (lf 9445818464107210014896))) (node (node (node (lf 1122437) (lf 9482770506747171569856) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 12483436602) (lf 1384489) (lf 1384489)) (lf 9371806279240076607646) (lf 69825364451407)) (node (node (lf 84672462880915) (lf 3260715) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (lf 15638077639) (lf 1612345848116068390)) (node (node (lf 7969822190145161576596) (lf 3514795) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292327) (lf 126459138850916) (lf 12819292327) (lf 12819292327)) (lf 16040845519) (lf 1135039063399366860)) (node (node (lf 53330676293661) (lf 14227767301) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 15101272217) (lf 2040039))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 16107315312) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744817) (lf 8265145767599913156766)) (node (node (lf 117110136348821) (lf 3506487) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 119859250413626) (lf 16040452267) (lf 16040452267)) (lf 6107553867) (lf 66528037642281)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 1744981) (lf 8523735087)) (node (node (lf 2885984291) (lf 16912449541) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 999920078253801626) (lf 16712016057))) (node (node (node (lf 385041) (lf 3391763) (lf 385041) (lf 385041)) (node (lf 3959808043) (lf 125354526933016) (lf 3959808043) (lf 3959808043)) (lf 13624713411) (lf 123710025179297)) (node (node (lf 84023517546408279781031942) (lf 3547567) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783081) (lf 138551351017536) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 16712081641)) (node (node (lf 10537361557) (lf 3539321) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 1540279456911376406) (lf 62129722695729)) (node (node (lf 125905692565667) (lf 12483354682) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244511) (lf 123709890977997) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 141304224751857) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 16912539772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117039) (lf 9298167940976408625308)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687948871) (lf 129757943210180)) (node (node (lf 84628054252200188107194376) (lf 3539287) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103366241058964) (lf 125358956118106) (lf 103366241058964) (lf 103366241058964)) (lf 7449731147) (lf 68727060930661)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 1414163272302936090) (lf 136903762043093) (lf 9445818463007429755056))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 14228267092) (lf 57727112241161) (lf 57727112241161)) (lf 35738221944865) (lf 123710025195735)) (node (node (lf 46732801155093) (lf 3522863) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (lf 15638143173) (lf 131407143297191)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 139653278580836) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192781) (lf 1135037413527748780)) (node (node (lf 106113677910169) (lf 14630469637) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 1794139) (lf 2089175))) (node (node (node (lf 237573) (lf 3178765) (lf 237573) (lf 237573)) (node (lf 101716168319113) (lf 16912621692) (lf 101716168319113) (lf 101716168319113)) (lf 141300197630113) (lf 9371950412022486253726)) (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 3441009) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023593) (lf 121510599237781) (lf 132507192058031)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 122060489179290) (lf 141303956054201))) (node (node (node (lf 9961593105864873607174) (lf 3227925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 11953868503918561476612) (lf 123709890896033)) (node (node (lf 100615985504407) (lf 3162439) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (lf 14832738507) (lf 9150666052579048063144)) (node (node (lf 12684894365) (lf 3391869) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 14564384967) (lf 13577312605488510795824)) (node (node (lf 125906229469349) (lf 14228185172) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956087) (lf 139103053766869) (lf 1720444884026638398)))) (node (node (node (node (lf 1597587) (lf 141304224686273) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 10201735192) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866551) (lf 53332690034719)) (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 117659824472116) (lf 11879686309) (lf 11879686309)) (lf 14430036163) (lf 1062977070777794724)) (node (node (lf 119307280507029) (lf 3490139) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 138553095848026) (lf 34638307581975) (lf 34638307581975)) (lf 14027448519) (lf 110016824881924623227781164)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 14564384921) (lf 991285))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 14630920282) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238511067168) (lf 123710025162959)) (node (node (lf 99516071190675) (lf 3309873) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (lf 972891882010476680) (lf 66527500755045)) (node (node (lf 50031738707987) (lf 3506535) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558553) (lf 139653412798566) (lf 35737953558553) (lf 35737953558553)) (lf 15101206735) (lf 7584210991)) (node (node (lf 123705863938201) (lf 15301640197) (lf 123705863938201) (lf 123705863938201)) (lf 95509714816837451367415836) (lf 1558297154291458074) (lf 1761463))) (node (node (node (lf 1417361) (lf 3293453) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 98966247473176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 53332287299617)) (node (node (lf 30238650343447) (lf 3309887) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 116561118134336) (lf 62126769446959) (lf 62126769446959)) (lf 119860593524939) (lf 16712016103)) (node (node (lf 1286173) (lf 3539313) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 120960776315028) (lf 1080995317645164718)) (node (node (lf 55528357437477) (lf 10201653272) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 68725987057755) (lf 141304224653533))) (node (node (node (lf 1302663) (lf 3408153) (lf 1302663) (lf 1302663)) (node (lf 102266259734699) (lf 102265856147496) (lf 102266259734699) (lf 102266259734699)) (lf 117111747289283) (lf 9445746397716005126304)) (node (node (lf 7895918115861830975622) (lf 3293515) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 136353669906516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906513101) (lf 199018987487306)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 136902151184537) (lf 53332287348821) (lf 132507192107217)) (node (node (lf 8412526040113556504708) (lf 14630838362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 123709890928845) (lf 17249067231)))) (node (node (node (node (lf 73733) (lf 141303956119745) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 12080783412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548590) (lf 69825498701903)) (node (node (lf 1234000593027235859) (lf 3424553) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218149) (lf 126455917625396) (lf 15906218149) (lf 15906218149)) (lf 15503909063) (lf 57731273252903)) (node (node (lf 119309428007061) (lf 3408225) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437260579666835849238) (lf 131956428636256) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972619) (lf 139104396091597)) (node (node (lf 35736342749209) (lf 12482723845) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 16711885013) (lf 827477))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 15302008932) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389105) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3359031) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 139650191573046) (lf 12819243183) (lf 12819243183)) (lf 1044953874766004360) (lf 66527500754985)) (node (node (lf 120407194837147) (lf 3441003) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (lf 16174948557) (lf 8523735143)) (node (node (lf 8264866511433774596240) (lf 16107044869) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187741) (lf 122610379350219) (lf 1693419987324829752))) (node (node (node (lf 1679517) (lf 3244303) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 116558433779736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 12986944728738332016672)) (node (node (lf 47830836371475) (lf 3440961) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446953) (lf 125357211287616) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 132506789388457)) (node (node (lf 6241361947) (lf 3424633) (lf 6241361947) (lf 6241361947)) (lf 106115288719513) (lf 1761367) (lf 62129856913489)) (node (node (lf 95119098552483) (lf 12080701492) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808193998979228) (lf 53332555767885) (lf 140754468831420))) (node (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 119858042454056) (lf 3020251173) (lf 3020251173)) (lf 15369609413) (lf 7315726437)) (node (node (lf 18143619768329) (lf 3342673) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074917) (lf 123159664394326) (lf 4094074917) (lf 4094074917)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 4228128799) (lf 3539327) (lf 4228128799) (lf 4228128799)) (lf 9150418326558640242840) (lf 53332287348761) (lf 141303419347121)) (node (node (lf 56627600613411) (lf 15301927012) (lf 56627600613411) (lf 56627600613411)) (lf 96114251527134608588390430) (lf 139103322218653) (lf 1153061708313116862))))) (node (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 16643981319) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372719) (lf 9298167940976811344028)) (node (node (lf 270353) (lf 3408159) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 47834057990211) (lf 130307766132901)) (node (node (lf 84628054252200188107210772) (lf 3424599) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103366442524836) (lf 138552827412566) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 8389501029)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 66526963769369) (lf 8892402629997261095088))) (node (node (node (lf 1220741) (lf 9482770506746634698944) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 12885426193) (lf 31339370061863) (lf 31339370061863)) (lf 1581121) (lf 69825364451359)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (lf 15638143175) (lf 1612349146650951718)) (node (node (lf 7969822186296669536392) (lf 3391845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855785096552431766) (lf 131956697071716) (lf 855785096552431766) (lf 855785096552431766)) (lf 8781650092566125297862) (lf 1135039063399366828)) (node (node (lf 53330676293657) (lf 14228168788) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026797) (lf 136904298930329) (lf 2040023))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 16643981329) (lf 101716705222821) (lf 101716705222821)) (lf 106115557171361) (lf 9371954918371161194654)) (node (node (lf 6641530511650192507012) (lf 3522871) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 6107521091) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 6241820693) (lf 69826438291535)) (node (node (lf 2886000675) (lf 16912523388) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 122060556427418) (lf 16711884985))) (node (node (node (lf 647185) (lf 3424531) (lf 647185) (lf 647185)) (node (lf 3959775267) (lf 126454038577176) (lf 3959775267) (lf 3959775267)) (lf 13624729795) (lf 141302345490641)) (node (node (lf 87421443301523) (lf 3391811) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607919) (lf 139650862661696) (lf 132504104607919) (lf 132504104607919)) (lf 7315529805) (lf 136905372803241)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 12617996333166656798742) (lf 62129454063665)) (node (node (lf 125906229436579) (lf 12885426183) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956091) (lf 139103322218715) (lf 210015244632158)))) (node (node (node (node (lf 1335431) (lf 141304224751841) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 17046683655) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117023) (lf 1826911)) (node (node (lf 1319057) (lf 3277089) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 102266661453876) (lf 11611234469) (lf 11611234469)) (lf 12027664488512300269574) (lf 129757943210148)) (node (node (lf 88520954929301) (lf 3359067) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163456660) (lf 126458467762266) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 62129722662989)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 1414164371814563866) (lf 119311441764505) (lf 1024121))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 14362001425) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568176) (lf 123710025195727)) (node (node (lf 83418980840616371454885892) (lf 3178801) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (lf 15637979273) (lf 1071984270166769830)) (node (node (lf 50029859676187) (lf 3408231) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772813337) (lf 131956831289446) (lf 31339772813337) (lf 31339772813337)) (lf 12396644407632502292496) (lf 1957999)) (node (node (lf 123705863954585) (lf 14630821978) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 51133398212635) (lf 2089143))) (node (node (node (lf 368645) (lf 3195149) (lf 368645) (lf 368645)) (node (lf 101716705222793) (lf 17046683665) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 1843297)) (node (node (lf 17044108140563) (lf 3522875) (lf 17044108140563) (lf 17044108140563)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 136905372803303)) (node (node (lf 981871590655615122) (lf 3457393) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023577) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 11476983971) (lf 1105937) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 1810525) (lf 1153058409375531192))) (node (node (node (lf 1302673) (lf 3162391) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 139648178307096) (lf 102815948431523) (lf 102815948431523)) (lf 13758931139) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 3211591) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607913) (lf 125358553464916) (lf 132504104607913) (lf 132504104607913)) (lf 15906480331) (lf 7449976907)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 14967038151) (lf 13577312605488242360368)) (node (node (lf 125906229502117) (lf 14362001415) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 121510733455517) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 141304224555201) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 11274616849) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 53332690001999)) (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 119858847760436) (lf 12685025453) (lf 12685025453)) (lf 15503777987) (lf 1892455)) (node (node (lf 101715631349909) (lf 3539291) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396149973103861798) (lf 139652607492186) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14966989007) (lf 139104396091621)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 15101272277) (lf 1024101))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 15033171985) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208974138999439392) (lf 123710025162911)) (node (node (lf 117108257235091) (lf 3375413) (lf 117108257235091) (lf 117108257235091)) (node (lf 91277957943850287122169894) (lf 131953610063926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1044949476048404616) (lf 57731273498665)) (node (node (lf 10404224882845128286226) (lf 3539303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524816023607) (lf 136355548954736) (lf 66524816023607) (lf 66524816023607)) (lf 16174948559) (lf 69826572574823)) (node (node (lf 123708011454621) (lf 15301910628) (lf 123708011454621) (lf 123708011454621)) (lf 95509714830349899516968988) (lf 12765570287955624935450) (lf 1144050660230742198))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 100065759117336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 12986944728738600517712)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 117660629778496) (lf 35737416605737) (lf 35737416605737)) (lf 119860459299010) (lf 15638257833)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 118761551593620) (lf 1144046262788145326)) (node (node (lf 55528894308389) (lf 11274616839) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 53332555816989) (lf 141304224653501))) (node (node (node (lf 1433735) (lf 3424537) (lf 1433735) (lf 1433735)) (node (lf 102266125508770) (lf 105564391079976) (lf 102266125508770) (lf 102266125508770)) (lf 125907840311491) (lf 9445746397715736690848)) (node (node (lf 7896026205551489900678) (lf 3342667) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497287824) (lf 138552693194836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738501) (lf 199018987487274)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 66526426882133) (lf 132507192107185)) (node (node (lf 8412526040113757855876) (lf 15033171975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705567) (lf 139103322218709) (lf 17249067199)))) (node (node (node (node (lf 172037) (lf 141303419248833) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 12214255633) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588751548574) (lf 52232909938767)) (node (node (lf 10134659219) (lf 3457321) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 131953475846196) (lf 15906349229) (lf 15906349229)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 101715631349897) (lf 3440993) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (lf 16040714443) (lf 139104396091565)) (node (node (lf 53328528793625) (lf 12483338298) (lf 53328528793625) (lf 53328528793625)) (lf 103366643761306) (lf 14564368537) (lf 827445))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716705222823) (lf 15435874321) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389089) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3408183) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 105565599039546) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 66528037642341)) (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953542185) (lf 139654620758136) (lf 35737953542185) (lf 35737953542185)) (lf 132506252353741) (lf 7449927759)) (node (node (lf 8265006124671624773776) (lf 16107217008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472891) (lf 122610379350171) (lf 17249018089))) (node (node (node (lf 1679533) (lf 3260687) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 12986944727638820388896)) (node (node (lf 47832446984211) (lf 3473729) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 126456722931776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5167996997) (lf 16712016101)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (lf 136902151184567) (lf 52232775721031) (lf 62129856913457)) (node (node (lf 99517145063587) (lf 12214255623) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 68725987057749) (lf 140754468700348))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 123156577386536) (lf 4094009387) (lf 4094009387)) (lf 15369674949) (lf 7047258149)) (node (node (lf 31338296188951) (lf 3391829) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608667668) (lf 125358687682646) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 7584194661)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 9150449853405433495704) (lf 66526426882073) (lf 141303419314385)) (node (node (lf 30239724216359) (lf 15435874311) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 139103053717709) (lf 141304359002361))))))
set_option maxRecDepth 524288 in
private def p2471854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc143494bf992661a8a5e6c00301b2266408080ff025a2f440d389b10f5e27243c887930f2a1e3c4da89a5132a27142fb87b317f226e44b8884512b21ef45e68b66885b1204030422f8042007416e86c5085a08ba602c83f113d300e4c3801b0f221e4c3ca878f136a26944ca89c50bee200c027c7df0fb60f541eb804e800726a4001838681cb11d42a9400380060f7c4d4812d0f221e4c3ca878f136a26944ca89c501ca26841e78c0113922dcc4ce83f3178930064c3801b100a2ffe3ef87dd0bfe18045fdc72300c103964d480e517e71eb44e44beb908a25c43f34871839a09ca072c17f009a00044bf83e707da04dc072888112d221c25e4c5ff0fb525b64b7896c800726a40018386978f2f7c45b4837880a2dca001c9a90006040407f88371789226630987ea906f008400e883713221ec44dc86bd0466226c44bc845117a0c5a41bc12d0f621eb44dc89c903360c5c45e88c1108a20f44ac89770f7a1ac435c86b5137a26d45f589a105de2fcc4d887eb0f261e3c3078613134a27144d685ed0b8d0ebe1778458809f1c84030400382fe03340278bc901b20ebc4cc899103f20134001800112fe0ac410688971066220409b83df0f5e0c9c4e4835b07ce26821d7cbc901b226645e880cd02fe03fc080804f1792036444c86b1133226440fc819b0f661ebc4dc89c90d361a7435c86b5137a26d45e389a106b60bbc1938be707fe26544ce883707460ebc22c881513892f1e0d389b10fd215044bb883d120e1e4c3c78561134a271430785970bee204c337489993322f1c5e84837809a2614010801f000600044bf82ff116e2114464890307120ab41068897113220cc41b888110ba04e430f806c978f2fec5e34bfd878a27125fdc999132207e41ef8795132a0d541934bc793322f1c4c84bf9834e26c43f5860f0c4226b42f185c6978f2f1c4c3801b0f2a1e444ca89b506aa07b418587af060e27240b88be3137a1b745d14bf78e2e1e325fac3d100c12fce4c38981003616442a0881f0f1619dc33c878d0c6a18dc38c871b01020184165817508a92f264d4804f17920e1a47fc96f11fd2fc64228971179d2fbe3c889b517d7069c5f589b097db1cc43b74beb8b221e4c3c789a5138a2fa623f85f70aa52f9e1b28be583da09525f1c7370f7a1fa45f0c95917bf25cc4b84bdd83da0c1a5edc7910f261e544da89a516ca26525ecc7910f2a26d44ca81ed06ca09625ebc95d12be25325e4c9910f2a26543c88793136a2694478c1ed0dc623c25dac7910f2626d45b289a491e311fc348488b8f2226d2027c04f111603644cc8bd113321af45e3420f930a000c4bf806d041e2174452c9571131222e02789a903560e1e3d389c083571af45d8404f976a03644cc8bd1020203fc010801d11e22ed406c810101fe05fc0268985000600044bf82a7009e04dc440883310b6225c3de806d041e256442288a4809f0a9c5da80d91332013c08080ff02fe01344c28003000225fc5e4806d10b2216c42e882f106620dc445888111321ef409c820f12b22114464890312e20e1c0268985035618442b0869f0fce2f563d789c897a71e544ca4bc99792229442289590f792296153817f009a0004481892d0c3e04e4440883310e2225c4524bbf900a1f6a5dac9a9176a2f12478c237085b227c41f842992c21ef21c3c429085a0e22027c04f070e080c4cc88f10d7a2f42478c999020203fc4784bbd891a158428886a0870f26e41c387b313312ede4838bb392be25da478c021003a08dc44f883f12c22ef21c3c0d9176508ae4ab88f0809f05fc156804f070e040407f822b176e26645df8bc897a31ea44e04bbf977e21144b887af13922f3e39e87e8979b1c5c5e5c8130fb5187e30f848d0ac12f264cc8bc78f6626e25e2c7b513312f0e24286a097830f3c22c4bbf92b22ef63d487bd13812eee4028bb9879e1f725dbc0d9176b080c5d9c9a917631ec44dc48a5800600044bf80e5041e123439f86a0809f013c0268003000204dc1348885128e22925d7c97312592eb62aa8557061205d45d5c4f700c12ea6240854f061a0f345d3c3cb00c12e6e2768b9a974b0a9413448f391e6259c4744ba38d221a3c27c871b00c12e8637f86f6927325cc49c4b9f89de0a4c0304b9d846224b44b9889a973713bc3ed4b998832105c0404b9781c2037c5c84b95862e1a8c5c9c8c3126725444994b918412082c418c83100092e3e0a585c6971b12142934b8b81b20c625c4c203062d2e1e3f987dc911b17c4030484f80a206a4427896911192e1642d8b8380a22e06419884e96ff1cc4351482d905a00125bec00500a220b44b3884c96f70c5c5bcc95916ef25cc45e4b7580da14bc42c896711f12dce1dc839a96e30fcc3f44b6f89261344234483180da20c44b4885a96db216c0364b6b83da010c12c4b698186155a5b3c6b10d721af45428b6588fe2d8e0f6869096c32a7435c8a9e96af2d5c5a74b5f86862aa25abcb5116ae07b45aecaa916b70d345394b5995e21ae45794b5796a20cec19b81ed14ed2d562b98b4516a711fc2a94b5186520c1c5a7cb4d15520d0c5464b4d86620cdc5484b4b96922ca459886b3166d2d265a48b250d722c9a5a4c6b50d7e2cba5a3caff0af62c625a2cb45168e2ba42bd8aec968f16042bb8afc968b2bd45828575163d2d0e3c8879315dd) (ReplayFast.packedGroup 6 0x1e744e289b5101a20444de89a10e6e0fb43f3897112ee211441e889b1182040418b899103f22daa43dc36f107d21e62d487ce908325cc48141018042007435d8100907f261c00d80c3175a0c2434cc29b0615040616e8236809f26943ce86df1369000645c89c1111622e44e08bd3000221fc45c810101b2035c02789a1133227044c3801b06a61e443c9878f136a26944e283cf06120c1c265c0c503de018439085ff0fc1013e4e08bd313321ecc4dc87af139227043c887930f1e26d44d289c5183a013c3de899112b20d540f68845060e23241d183c5133a0f9c1c5420f83da1b74347404f930e006c10789b10bee013c40988970d8a26f2107c01f003a069c30c810d10e621dc43c887b108a20f441f8841120625c448f889f12c6158402687e709961ef41f78bfd0d32083a5d8c3d707aa2ec25e2c5970aa9040645c89c10f2a26a40808bc4912f0d3c010801f003a1ef44b08963107e210444f887b046e043416e81a7137a204c4d843878a0a0e1a080c9951172270443f89870036040444b89a10f221e4c3c789b5134a27141e78bfe875f0d941d74bb18e3a018244bc9a90f5a27245f7833d003e00740868897062b21f43de884312c9040645c89c1067a26544d4887f020226845d889c5100a20544e489bd0f6226e439b86b90f7a2f8c4ac8315108a24b43514bb191723092117c3b9060d040645c89c1135230944e28bef1172270419e887f003e0074086887710f620f442088dd12c61ef444b89c9045e040418a8434912f007400f810d10e621144b883ed112e1fa434d8bb090c701b441c886297a31fbc21a87610cb922e645c8384979b18442da49858e661f9a283c5070a9121fe5e8887e91431c64030489d908622821c2c7a7135106ae3a387e68007257c44e4001800605fc06681ab01b226645e88985138200041c2888b86a20d241a78991132a26841948bcc870b0f7c00f801d021a21e441f889f070a2684600899117a6008400e8353064e1ecc0fc89b90d7a08ca1c2c01d003e043443d884112c60e144ca888b18512ff6010801d04661ac436286c3137a26d43c78793138a269438b8bd588fe1a32445c3550f5e27241f3888b133a1e3c5fe4001800226845ea8c2c98631c743c64c2f8e321e32616c0011342007c00e810d10f621044b18c01185326443d989b90d7a1ef2606c7170fb930065e9835b17992fce38e8c2a97ab0ca41a88349132226545e6c88b079e3032445c30703da222a000c01f003a0d3c086887310ee211441e897111ba00045ea4985835622e606c87a913310e161ef812d068222e41d18385179925fe39b86a08ebf1cdc35986a2855710541cd4001800210d2026c6190fd500060268985000225fc3f587e90c521884155875e97a303644cc857f17a106ae4d487b503552f6e3f38bd997be246a45cc021003e007408682ff062621d230ec2c70101141e480865f047320f448f41ab935204b44cc8239134206ac3d389c10c3a141c4e4461d87be0fcc4ce879516e62652283c78f0f221e4c3ca8bd91389132e30e865d070f141c3f3431392de22e20d5c00301f6007c00e838703f20c4c265810d10f621044b187a7035627025ecc9b5134a26541e78c008357261c4c0801b0f7a06ac3588bdb008906ae3de86b103562f644c8438780062fcc1c3492792de249a5f9c10518522fca615c71f00c130a63d889b9184f30645e74c258f1e2702611c10d1843258c60fc92510f50e1e44b833d070d225e00f801d021a225c4394bb397661fa260ec6b10d6a1af44da8b651321306e39e86a6983325dc41e88c1062d305e2fa8c1588f6154a608c8bd173325cc46c42399352132c11c4881907a257243fc4cb1351216e4b3887e907725744af88dc8997132c1c34833907624ec37d44cb8ae616142c389a5136230342fb855308fe222a11cc999066a000c00f801d021a21cc42288bd18220f7c18b83df10ee20f446e8873108a25c40bf8239138a0f7c4c38981009a2614000897f086210d41d582a7133a04dc440883310b601b427f8b9909962722608c873108a22f460887ad13922ed61f68316845f1ffc40089c1137a1ef411786b10f2a26445da8994982305fc18a8239138a21dc41e88dd025a10c41d183ab179b0e6c4ce44cb8e861fa211cc87b1082258c43b883d11ba21cc422897104721eb44e484cb070d1d7e036813910b625a444044cb886a1fa43de82cf0e5e1ac43af8791137a26d438b8784847310d4153823913921ffc0808bd3138108e60268985000225fc3f587e90a2201b442d8833110204e430989b1101e204c4e089bd0ebe1ef2080c7ff100227044de87bd05ba1ac45da899080070334080800301b22f3411c4409877e0e6a11cc9a11332066c4c38981182226c411c83df0816101c20489c901022f4430c89871302006c3f58977107a241c3c887930f2a1e3c2b089b5134a26544e28485079e0d4c1848307017a03140f781e70032018423c84cb08d108e64cc8bd11342266411c8c0c98271cf43f34239930e1e544ca83cf06a6300c2278307064e205415d829504720bca608c9a113322f4460688170f261e544d289950bee303e1e787de981b1e3c4e24c0b908a25c43f54c03879e0d4c2294bcd834e26c400180d9133204b45e68bd107be1e543c78c03132a27144e483e7133a30261e2839a980f)) (q (ReplayFast.packedGroup 6 0x11fc25e86b10dc232d2620c05300ae1f543df880f193a1a323aacc4100e201cc3ab87ab0ea933a63658bd499cf1b2c3464ce5900619da671c7170126024440686d90f19310638b80930122014c02b8c410d8e1a343c68813193b11fc3024c418e2e024c048807100e61d644008c4098b307b4366869098730f9c3f440838106316461c4c7981b20cd464383ed19420c625e0c091011e0da45e04c5992ba020a620c6db0f1930de18c8b97062d2fde1948c41193a287242ec85d00d92736363868c92bb1e3c3c98a4d0bee28b2041ca3500a6015c30286090b3e020c63c43878e2e31c2041c08314a228542a58a390ae6024404785cf12ba29144e6858b146218441c3879512be287448f8659034e28a44028c37079e1ef422c86c506ca28624e6c57313992576041895d14a1273662c895912e6240c3088c870f5e28824aec801012602443c88a3d0db62fda041c54b0b9e162c51c8613142a15cc518838712be247c4bb8082870f024c046890712ba158424284b70d621ef43c88351147a1b8c50c4083809a184c3f382b5139a020c32c8657033e0e1c036885912ce23e4671895b12de24442d984dd130a14c2671c659034e28a432b804d07be1f9c048808f0f2a338c50e8a21079e0cf422a87bd102a1d745224ce38122023c02686590f2a0f7c0d38a1d14520f3c1a9844e99c32f6432c4cdf8e2e1e2211cc1a70cb208e43de4923924a248a66ec5ed1949336e24b846898eb00540a58c74993f1c043b54c8599b632143d18a48990b321466840f5866e0d3c64f8a21142a03a406180f49997210448d4c8599963214039806f0bda17dc3224cdb99963214039806f0c96178c3264cd98e6e1f9a665cccb1961335e3b48cd592e2334e4b9894899971eb46658cd18f1e2932667c78f149133363cb8a3c99973214039806f0bda17dc3244cc98e621a82663c3a30dfa1f72662c7290fb9330e05e830c81e3023c0468329066e0d3c5108a1501e2163c0944cc1890a12ea1bdc37b01860dfa65fc1a7142932f63c88a3c99770e6c5124cb9812602443c587d50f0d1b3e0498091101a1b3c3c5484592b221144b88984996f1ac43758cb5943232ce10186a2990b32146528cb18f4e2922657c3ed183220f2656c9771957257c46047ed8fda1a8c654c977194f257c4984ca58f2628b2651c3f30fe10d76047808d01e20d740944c9d8122023c1948337178228a2642ca2d00e601bc64e8a2d0f463212650c90b124a231264fc08f011a0ca41a78129142930de048808f06520cf461b42398472257264ec64b0c9a179c64dc799149932660eb82fe992f0b7411a4c958f3a28f2649c0d9034e158c481884512361962648c7a11459323e0d3865881eb023c046806f13a203d407c835702553236420895899171584644c4850969321e06c8562990b1e4c5244c8381b22114481856299030b743b54c7f8bda170a63ec35f144131ee1d187e098f316745244c778bce1f7a63ac4d30b9931ce1f3889898e320043ee4c6f90021f6a471c97d0862210e42188e298db1d643c54c6b8e7a1a82634c6190fcd319e3cb8a4c98cb0f7c1f98455077e2892631c73d0d4531861a887bc98bf1e445244c5d81b2316e1f0831898b3162c5184b7996f20c6245ec8bd12e621ca62bc79d145931563cf8a1c98a70fb4628c317189f2ecc4604c4d92ee1fa25c2c1a511532e1403648399152132441c88f685030a1c14084369897036418d4c498df61bdc27184c8988f1cf40804c4583420fac21a4c4386da0972620c091011e0d0c1988c37145130fe0d3865c987b0e94218484d909a014261dc733148930e62d18a48905f165c516482d905e20b261bca210816115a61ac26304ce16d42d98131026a131c2608b7c98670f9c3f64c2f88ca13ac2414bc9902a30b45fa871d179130b63ef87dd0c022fca615c53f185d2fd61e98bf4985313d4278868c983b3074612c5fb0e421f6a60ecbfb0fb61f742fe8bf4981b13ec03085fd0e59300627b848297df2eb4390872317dd2ffe34889b697fb2eb438f871d17df22340308bd387a61f7a5d6c7db0fba0f44446c5f311192dae1b881b9025126f62d2867693630f3c18449a18c6a19ba4ccc16f09f630aa4c8c551097926363c682bf0f05261e14e80609193084412c489f808604a243fc3f3009920fe14d8060870b010c093410187da1fa2027c9c1000226340808329070a1ea44cc85a90f9e013c4ca879f065a26d43708990870b04044e087a913320e144ca879b0656271440889a0870b0e143d489990f820ca4000898d107e26943cc879d138a26d440889a1066626445ee81ed0fae1a3a1c2c385132a1e7c3cd89b5138a1b844088991067e26821c2c7c910fd04064e08001131a0e144ca889f0f421e7c3cd89a5136a27142d0810111731b7c3e7410180022634010801f06c60dd41bb8999134226443d287a31372272410183ed062e22f4422889b116e040417f89bd0746303244fc9c1070a2654000898d0f421e7c3cd89a5136a27142d086df08fe1a343ea8552912f186441ec3ed0fd50e16000898d070a16a441e488b976e158243dc95f120d20f61b7804f8f9e20fc0274385800226342d483851362203c4e2879910f626921c2c3850002263441e887f809e21ee000887b131920f61b787a90f4a1e8c41f8999137227244d286190f32) (q (ReplayFast.packedGroup 6 0x34b26b7c79115e9359652e8d31865e2e2a49fc951127d1c3638687a515ea34d438687a51a613506021812a8e1b35946b7870d1a822bd45ac82ef1a6a11426a0c37308a20bbc38686b1145a2d6457a83731abe1f3c2d18d409ae334ac57b48bb92be22ea69ac3651a6935be6b68af50e1a2d6440a8d68927725bc49d4d6d90222bdc1b98d2a9ad7058c2294d698f1e2bda6b3c58714b935961dc83bf1a922a4a6b1c47d0d2926663ee89990fbd216642c806c9abb0a4c1394d518a521972159c2b505660c5a42ac051123221526a2c6210ac134f62ea8aea9a571e5c3cd8d2a929f253c4a889208e1b1c341b983651a6a2bd269dc68d08fa18325c0c73d15f122c616f8051170222c2386cd450e1a1b8c6948a931ac634c451687cf0b4635446a04d3380f609ca386cd311ac62bbc6a28d331a7a27b451689a70f4a1e8c37587cf15e22be42d18aed1a760b3c1778af30e1a1cdc6aa4d419a82114a69dc45108ae0ee41de83bb1a6e06f41d0807b1aba34ec12a4d639a8a357c698470d8dfa1c3457b8d61877e1f726afc6eb10f135760e681f49ab7010c0904d57851e09ca6a2cd4515de355c6984cc18a5233026acc1cf0731355e6948a93102235226aacc6919aa1daa6a9c0430b5204a26a8c3bf1a91353e06c8a5c9a9b18644c24d4b976e321a6a4c79b15ed351e14783989a8b1e443cb8af510222bda6a1c2090d45350669b839a9a7f11cc3464d3d9a7234c269dc1cf044534e63d38ae89a5f12146974d37830e058c0de4d358f2a2a4a699c35b0f5234c66968af49a5f14a425a4cd384be0e82483c95f120e158a496ccd3125924c64bb87370d6624c2696c7910f2a34ae5778a931a5307b41174d2788fa1a32450c06d10b2211a393c71b11411c96392805f0e4d23b64b388ec9a4b1e5c57b493192be24c43514d238d823202690c3f30715347e5b887e91a3b0f9c5544d1b80ba016c3944b998bda1f7c20fc5c70b860a7c0b38b9b00c1107620f807b0839240e19a81a7190e10c45cc89029a3318ac3f54bb3976624c268bc2c504e5345630085ff00c1344e2fd85fd00c1344630b865d0a061582687c05d00be0f62686c30b060e05c40644d0b80561a42684c3331a0f0f8418b461d80721872682c0270056155a681c6d90d29340614b83d899ff1e8467ec79f15dd33ee504808099f31e8c67bc7ad160921664b3885899eb11942694c95804e05c45f94bb1936e2ec454d4971804e00ac2ac40538106014c2f68a2d192a25c43aa87a50aba024c04689d100e633da4b8c5cf0eaa1e9402980830bce28e42f68a2d19ea29142ba8a410e621e8c52886190fce25c44b9891b0cb216a450a81a714521e844088bc1143933d604180530bda33d45164cf18dca32d2672c2dd0ee1014e5268cf100a63392644c093011a322267bc6df097a12ec239849e97ef16745fb490192be2402029c05300ae33da494c95f125133de2d1859d0c1933d66718c949963242c492897b0fcd1d565188755196121de4af887699e71e645164cf1993628b2672c79717ee28f266eca390bc628b2463c8e5118d33160f682528eab334466e80838eaa28f462b8755147a020c62f4cbb8ac21a8465cc933121132d6049808d13a201cc25d84bd08e2127a041c08318fb1e8c5284c5599d6237a4c8cc350ded020e65d85f7147228d430987e513221d540418c55148a33143d28a410fce25dc4af8931196a31f43d48a20996b01c40398759197131f635886e719693196048808f07be319463e8456998b1cbc367873d1481315651e8cc518aa28a2632c091011e319262acbc118a9331651a8613198a0e8c3d48a2107da20f44bb897112be25cc49888d919ca1f3c3d28a410e6e32da672c329086210bc0d382dd142a0ddc50c4cc58eb6015402b8cc49323264465fc7a714612f0e359897f19521faa4c8cce5197617dc51c8a350ffe294430988111452203452287d90106024c047808d0b9e33c44bb897512e2257c4b78973120e244446c85b5025a2f0c65f84850ad21584066857d142a04a409187cb132132fe049808f011a12d425d85510dd6286416e84350f9604ac65f4cf1946a33be309898499cb32ec2fb8a39146a1ffc5288613102228a44068a450eaa020c67283290126023c04684b509761544375812b14320d2c50a4ce5947a12143d28a410d661cdc4bf8cdf99521f9a65dc75518ce28f2646c8810f79310639987e88eab020c3aa805700a6182c526878f14922fde36f8c9c97870f7c1f38cba8eab1d545e18a450db632e25e1cc41149225745fb8a51010628d402980571472181464e86b10d962f0c5204bf797ee31045248083146a3214049808f011a014c02b8ce5100a28e43028a2908fe327425a86b10dc6121450c834d0f5a28c4308857b0ac2322e64687bc97ef31045248755010628d46428093011e014c02b86770c0a322c5228bf71939322e049809119bd2fde3588bf70d9629025fbc093011e19dc51c8bf714a22f0e39b8bc297ef024c0478677147202343d687af14622884308857b17ee1ef44ac8973120611fc6454bc38126023430987e712ee257c498847f178612d2676c9790ede33ae4a8894e993b11fc049808d097931066718a45010628d46428093011e023402980570f461e943d487a714a229045108a310e66188462086770c0a26144bb895f1262) (ReplayFast.packedGroup 6 0x138e37b84e30df5376623f85589baf1b1c347470f8e1e14b43b44dd599ea15626e8c3d317ea2e6c27c85cb1ba2156220fc7df083e1f6a6e9c51d19e92e666e2838a92e317b43ef87db053e25c45cc8dcf02e201845cd85cb1ba3028460e4dcf8bda37362ce85549b97080c6574dc98d961a426e3c73316e1371643e897c9b872c6c39b8b1c9b8317842ee8b829b7f28fc4ff88a89b7b08040fe88309b77163c2a94db98d221a3414e81f09b6f0b742174db585ba26ba6d9c20318c536c63f389851b5f1cf45974dad9246195a6d5c8cd122630d41c44da9809a34ac6d3c84312f9261e348868d13ca1c844c34da585ba0cfc2174da386ea1f3a6d0c3f30631367e4ba87e69b3b321c55b42d788f211a2146c3f707ea22a20eac1d5074e0b5c131828c96fb04d45be4d9b8116021c32e4d9996322bfc3088b0c946b28d4008800d001e233a4bfc2dd12fd2646443893913210a36385828c97f3080c5fc4d97952e184454a43439b2e0d341a18a709b2f29dc1a38a909b2b365419d834715193656538833114e536466c88d931616188457e4d938c26186457d4d9196462c243088b169b1f145c29084ba9b1b29dc3608ae09b1714b429588a89b1312a425687869b0f03141e683089b0b3614539835114ad361619e833b14a5360e3838ab29b031c9c03084810d2535fe36d868c9afb1b0c11c4d7b8a4214742344d79834e196a6bac521093d2ff668e8bfc9abf0f9c1f98aa89a3b1fac5068d1c9aa71c1c5964d0b941a261455b4cf18e621bd260ec19302992ff655f883d154d2f8e3808707164d28460148d0a941b0fcc3f54a0980f6192a323c029004e0c2a321c64700fa190a502c07900ea192a500cca1063527f623d84b493c311c425a49d993c227624fcc6c10d8a2ca24fac9f514e60cd452949f586960ccc52b49f1818215524f6cb190b0e29924f4ca6101b22aba4f0c9e115fa15fc53149e58aae05cc2a949e18af6161c52f49dd923215ec4af49d1802627424eccb1f160a15f453549d595322a542bd8aa0930307344c049d1817a273e1858309053607ca4e3c3e1066610ba4d7c1a7069610da4c0c28f03e125fe1f0833304060c5c608842e92e70ccc1018235007e15f4643494f929e1dc24b7c817183925a635c8be292cf1acc4bf4019937e00624afc9ab12cd255e4d3895e92a3268c4ab494793362542492c9c7128d24664d98924922b270c48c491193962452487c9971221242e4c7890e91eb26ec48548e7936e23d2472c99311cd235e4cf88e4919f26bc46b440987fe1022465c98b119d22b64c488ca806b009401a4081803622b2022c025008900fe042803e80830214020403f805a00fa020c02d008100460088080801f003c040400d801a020200cca050031259e4f8801892bf27b400c495793d200624a8c9e10031251e5068018924b27e400c49199412006248aca11003124464ee8018921f275400c490b9402006247ac9fd0031239e4ec801891cb279400c48d793ea0062467c9d10031232e4e7801880ef01dc00c407580ea006201dc03b003100e601c8018806b00d400c48ad9302006203cc079003100de01b801880a3235c028406d923201b2455c91911e9214e4a38852906b251c41a400592ae001244ac957112921b64ab886c9097255c425486b92d221aa451c967114521be4b3886e90af257c42b446192de11820e4c96f039102764b7809c912325bc488488992de232a443c973121d0ade47282b690fb2394467486791ca21f20c2c92503092196492891490c32494485428d92a20a32230c8e708c10ade45682b6851b22ac14641c9912207220c2c8890309217e4438184813b219404e485790ce0272036c86100d9214e42f806c80a3215c028485190a2014241ac85300a1001641a8004975300ac5d44b97805e2e5a5c8c03117212666047899896ab20545fe40f58f722d52078c0f101e92ec638b8bb08923167467842e186ee357a16fc3771aa506a604482e0815f021c0d4401f803e02ba0edc08905bd008601081da83b300840ec40e3805e038a106c0310419123e019848e88db00cc2484023804611b2297c08b0a5d00fe00e803e8163007c0584531811614c2020c01d008135864088d609ae30da41174d2986ca34a25e0c811178130060158c00893f00ec24f45438126150a063c027018d032601380c88197009c06542f381220bca178c09105e10bde04882f685f3024417c41bb811e06ea0e0c08f0381011601a8044974b09ec5d241bd811e06f2079c03701e503de01b80f6844300e4110421d8072087207cc03701f10bd604882f483ef00a40fb41bf811e06fa10fc039043d088e01c8222890700ac24141f5805207d20f9c02903e507c601481f09a6f023c69b4cf589d633d2617c02b185d35b60ef81e904e535962bf8c869a5b15cc3088c870b522972695c1a7068210c2386c70d1a5931363998c4c8e1b28b44d383730e1a0bbc40d8d751ae11c361b98a2d134e1c34576881d1a562bdc1df8d611af21f7c5498d130e4633fa460c3bf18ed1c361b98d7115e635b438683ff1556101457c83df0f4a2bc439b87a715d218643f7897712be23041b98a2d134e35e45498d5f1ac935e61df8d290fba1f7c1178d1b09f607a40304d7799aa1fa26bac3bf133211626b9c5250a2e1e2a69ac7850a321e32696caf51a6a)))) (q (q (ReplayFast.packedGroup 6 0x3b260cd81bf0316061c19789a313360cac0058009000e10c461e83a31d913bc62c785569db716344c7800b0012001c3d089570b1e3412764c39b11ad3afe16584229cdf0cac1f580e10631267e4cf8ec8987b0cac1f08c3c933f16344c7800b0012001c2a28e6f1db506260c480f88b1b002c00480071db2002c00480071db6001c00580090b1a0cbc4d1899f1366266c0058009000e15f43d089571e06233c3088c790f46272a4cfcefd000e00240058eda865f002c00480070052267c78589c31ae2243c77a89251dfa267c003800900163bd44928f0b138600a46b8890f1de2272c4cd802b004e0cbc2ab8ec8865f26cc004800700163afc2b983bf10221f7c2e78009000e002c0148d71121e3c0430c800b0012001c19780d90f42255c78188cf0ac6241448688c7063222447714ef58012001c0058029133e3c2c4e18d711de93c3e40d86e50f9d3c3640e85a30f9d3c2e4cf802700521e544cb83b906193c2601580291e0f1ac434843fb87f63c1606a83189e0700ac0138eff8bda1562773c6130fd63b8e2da83df025a0e6a760c83511a1267e771899f1d8139be003800b0012255c2cd8e6e9d83001c004800b124a3b9c0058009000e3b5448a499f800e00240058ee3124a3bc44e5899b1dce243c77f89b31d820cbc4cf858d92be1e844ab858d1a093b064c785a91e05267e4cf83f30c323b02781c027004a001c1ba87a70256049c0d680f89e0316a44c74eff8012001c0058ee7121e3bf63d0800b0012001c4ab85991cdd3bee22e84c89df3231c18d4ef7845611b2760c57d1d813bd63cd890e9de703842b14ef19dde265c0058009000e1e8c48a800b0012001c7738ed29ddf002c00480070f463b625ffc6b1005600a435f8bfe9ddb167c0914eeb80160024003878f124a3b9c76a4ee98f222452773c02700520f3c1864ee58c8e265a771c02700521e3c4e1879b132e0da41854d8b87720e6200dc9891306006c0d281a11b15057e21a815f085d3b8637e8c7a9dbf20143ee42b385aa0acc3b54edd837216943394edb8f36249276cc79512293b5e40b87de880f085c20383269dab1e544874ec78016002400386cb0dc63b1c47a4ed38f1e2492768c79312292126424803e938f0b744e34ecf8af231e2766c12b024e06240df4ecb8f3e26da71ac4b91c6a12f2764c7a1134d3b1e10188e49d8b1e644d34ec38a3a172a760c0d9063223144308c869d7f164c4af4ebd831a06fa75dc61917f93ae61b78eb781860c22396c05d00b61cb275ac5651d6732e43524eb18dca12f2757c48b091a20c2756c3d507ae01825d5c7dd0fb60f541eb8baa907f1f743ed868f02ea20fa755c3c70792345403084f90fb53aa64b885ed0fbe1f6c1e383c909f201824c3c9870f3e1e84596847f15f13a9e0a185ca9d4b150425d4ea388c6127a4c3ce9d0f8a1f1c4c34ea1890a12e274fc169073d261e52889cb0f3e1e84596898715f13a763cd8b409d370e6c14883a087570eac4bf4269855a071c1344e9987360e7c1618d5c9d2f07b43474e9585ba1b143b74e9386320ac41f588589d1f17dc3ed87df053e3a3c03084f50cde19e42238e91831a06ea747c1711cd93a3620a83988047137c0114e8b9472003c00689189d130d9c11740f3831e03ca158c31905620c6a216c5550aae05d42164ba79b0e2e9a743c6e31d0b010c25c4e8388f6391a740c00f002200da4d0c5391341273624089cc9cff188457f4e7d8a8219e273dc8130fbd39e635f8a809cef219c4864e75853e0f62739c5e30aa939c62fe87de942320742d18c850dbe28444b785fd17a539ae04580890edd1cee39d87e897f71c845fd4c85990a39aa737c0270056269c2fb855a990b023c0498c850cf139b62fb85549cd7023c04986769cd326ac5188bef15f5399e297805111f939964ba89849cc70d1c19f8ae29cc316445f44e5f8b2e39762f18b529c370d2c70d4e5b99da1fa272cc5cf18f5395e1a581a7086939561f989689ca707f435142d985b23946382876a90d721ac00f4e4f8e7a2a72726ce230ab1384e1f38e129c97212c4284e4988fe391e2c585529c8b17b42aa4e438bda2d4a429c58b0aa902be42980ae9c831b7c3474e3f8116362a71ec7a50f522ad271dc887123538e61f38da5874a369271bc3e70fd538d628a85429c671c0c5c14e318b3a2d4a6f0c80d1bc1223e44785c29c57175c7154e2f87ce38b61d28d2a9c5704c42da4e298e7a2cca713ce230b95223e0c985ca90a7214c4474e2599ea172a272c65d09ca1962711c1650142031a710c1650142053470fc46509d601f42694e1d8e662c421fbc73315e50fd61fb83f516d9386e1f38e149c33167c5a94e178d621b0c5ea8a9a9c2b0eac709c1a70861384650e800d0022003c4874e0f8e0e2a6a69ec5df1a7938360b7812a9c17060c0be810a9c13003c4724e07801e2452700ce0115713816298865c812f025c2b14e038db61a42700c6191bff1ed45824dfd8e8621626fdc58d0b42297a6fcc47f0d2937de23f85569beb026c2b1462988f2154a0d5c629111606aa6e8c5ed0fb61f7c6e8841e9be72a7c39b8a9c9be31f7c3ee8723111937be30c85629bdb1ccc58e4deb95ce0f8455e4de98e7a2cc26f3c733166d37960428089046d378e39b8ade9bc326145704ddf8e662c9a6eec1a10861376e008800d0071) (q (ReplayFast.packedGroup 6 0x3c84048808f0f221ef43c98a3d0f1e1e541948a2d149a28740788a29079e116440a8a450e6e32ec23f8c889e431a5c049808d00e61ac4438495d8c3228e4047860f012625743384f1f81861552438c4bb1d4612f21cbc3ff06a6016c78e816502d60e5c22782b910e20c1a78ec35306113c6e17787849e330f141cc4f178dfe1bd278acaa71b662b4a789c01501913c0e185830702e23c0a788c3071e170f041e180609e130c2c183868f0d2205c427c8f03853e018239dc2a90e753c061cd83a102ea0a440304efd975e1a82777c36d06de0112775c7a115193ba6432897a9dcb0b2c212807d0ead3b6e27d817500c13b6676585fd181a2fbc768c3c70fb93b2e3ef87db07922fba764c70309821bd2763c5590d160c32762ca21001e003400889469d871ae43628ab518b229ca756c81505de1e32755c87d12853aa605e80c5029d3a3e76185c6921728540078011001a242a740c32b062d380e29685dd130517860d285e10cb137c60b880c69bb729c454e8a8d153e2a444bf8a8e97570b6c4544007800e2eaa6e8c0071d5136060038eaa974f001c5d34d5d800e3ab268ac0071d012fee0038bfa907f001c41f442d800e10b2689c0071d1d107e003841e9a1b001c6f84bad800e2eb2682c0071bb5340e0038dd0998b001c6c04077800e01da502c007140901d60038074806f001c01b4079800e01e201cc007007100ee003803a9333001c4cc4c2d800e3452393c0070e4d30360038d1297ff001c6864bf5800e30b25f9c00718192fbe0038bf29793001c5e44ba3800e2fba4b7c00712dd2e7e0038bf496ab001c5aa488d800e22325bac007173d269e0038ba280c3001c030499b8c421f9a48cc59f018d232e14b82f48997059c0a6424b800e232c1e7824b1022245448c830706121e4c3c889570996239a48cc0070496205c48c88051222204448a89a700320f3c03b832906ca0d9c1a9844111ca242c4a386c50b0e1ef44ac8bdf1b8e235c4cd83991aba1f824cdc007181201d4465899b02d2053c1cc888d051e0c324cdc00700ea05cc06485ed119e053c3098c09141a235a125c007134e0f3c03b899b04960d9417982990fb9092e4cd89a7079e303c003803b00ee00d4465830706120a540b982f31a2a018412581ed180213cc25b49b3932e24524cdc3cf0fbe001c1e7899b119626cc4d387dd17f613ec39489cb853a0c1a4e1ced112ad266e00383cf119626cc1b4891513361f724d9c007079e232c02d89c308b20da448a89b3181d270e1e7816f0fbd269e1e78815134e26fe38f87dc934f20541e787df000e269c1b48915119626ca4ddc16f037926de0b4814e936734544c949a7902a0f3c4d382ef05da1f7438b81f3060d269e0038815079e266422c49a386ca33124cdcbfb132f1e4447349938f26255a4c7c309061a0db40f94989888230224c1c6190cad243e40187da916714ec27e48a581b2041a2edc6e70f9d00ae3108984804b18442b0401b96da176c5c1400b81ae188c2b140098e7a30e2003c00700160024015801b136e0094452899706b23ba2452c01b1d95191e29484b6865f07e412c417d8c42158a015c01b136e0024003800b0c8e1e7c48740298c421faa013c6110ac5006e00d89c30f52009200dc01b137600a40158dc88037002c0048007065e23944528f09004e00a477589a31166006416e898f12c2259467589331086264c39887030e0a1dbc35086a30a06080400d83a3061a3b5200dc989130610dc217801b02fa2dd24c9c00b0012001c19788e51e1222944c7896119d63bac4d188b300320b742c6498f8056009c0058009000e1ef42b987930aae255a459c00b0012001c01580290d261c5c76948a586520d1c772432f80160024003832f1da91636398876a865f0094013802906aa0c2a012c32f136e00944df802b0052380a197c00b0012001c4e58ee880b322944594025931e26cc0058009000e272c48a832f1346269c4cd80590ae616340128997004e00a45ff830b061a1ef41d1895912ca2ddc4218319085e0b744c9836b121603642c8895e931f002c00480071396245419789a3134e01642b9858d004a265c013802917fe0c2c18687bd07462594421842f08620b740d3899306d6263a4d3c00b0012001c4e58915065e268c4cd8025132e0f8446b89a71da5272e02c8025132e009c01487c7061526ae4bb80d919560c724d3c0270052267e1e2830c80b300944cb832f1346266c013800b0012001c014805907c2235c18683c5124a341476240598b1a01624c5c579190d163601289970652191a02cc025132e0cbc4d1802700160024003802900b232ac46e858d13860c2c186836d0746239421782dd137e002c0038009132e009c014830d131600ac68289a70f321e7449289b71762340a02cc99b00160024003831700b224544cd802b00521e444db8ec70d2116360058009000e1e4c682895680b3266c18b8319004a265c013800b0012001c014830b06da0dbc472890b040603644dd87b112bd009619789a313363bbc4e583ed00b216344cf897d108600924cfc99b1db626ac19789a31dde272c4cf88971365163676d89ab133e26cc77789cb065e268c4cd8123995625dc44b40598b1a263c0058009000e16a476c40259336267c2c6898f065e268c1958059004e009418c80cd1d92048a77ac4170731) (ReplayFast.packedGroup 6 0xe160cd82de838306fc0e0816b0709261e2d186eb09652546029800f002200344924903893e211625c84bb09e2120a417c04304b91d56021825a80e3014c0384753884e3aea22ec34d08b91d4619a8f2e8473161c11c461d80a6059403046078ea201fc3a946038c060174303456d8afa240a248c0331d5d11762c38d7c880f00c46de435d937236fa11cc34f047103ce38c89cc81e30d6c20340938b1239b2011c45d004502463d18986811f028c079408d80a6003c006801111e9020e029800f001a00444a8407380a61872038c00f1a0901be57b8b411aee2c1a02ac1f10d25014e039807100de014c7088491147a01545248bf71921015e1df87de80ab01cc038806f1eaa014e02980551492020c50c8057069a28a202bc0551492014c0418a190676288402b87af14a1015e02a8a490106286402b8a3100a60d4450a80f10b3e3292041c0530652124451e8091011a3c9a02bc0551492014c19d835114420d7450a405580ae310c50c80530f520ccc510405380aa014c02bca29178233ca02aca49194a014c514805514921ac465f87bd12b22f7c02b8cf3010632da02bc491147a20bc51c86db148a2944642856d1ead01565248491147a01545288f63105e28e43aa8a310c3232fc2488a3d0d1a28947a887bd108a291202aca490eaa014c5148491147a20bc0498091011e023402a8057193a12f43468f510e5632dc1e78083100a16ac1b384588eab32942b6c55d0eaa12447248a3c862b0fcc18b4053948229243d38a4114921e9465f87a91442124451e8bf7145a014c18a8977110215b443d882f1472024c0468a31196a333c25d8a4d0b52338c50a8a4517a231f2520ccbf062a25dc440856d092228f43de8f63144b124451e868d0d223d440f68f35148915b62488a3d0d621b7c3de8a48862b32fc2488a3d1eb628847b08a49062a1d546678a4d0ada1ac437186db0d961ef450c8a45148225844b282dd19d6210c7af8a248adb0c545188093011a3d9425e856d096d3d967b08a49193b12447b18a3c862b33cc7b08a49194a3d944178a391ec229247ad8a21197e124451e847f193a020c2ac868d0d22167c0538f5103da28545228a19034e03643628315020d3d967b08a491eb6288465f8491147a1ac437186db0d961ef450c8a451482258416e820319d630141188f5f03a61a4c7b1c47f194928963f083a3078a271c5124f619eb628843d38a31105e28e43d187a514a2290430c83ed19bb1cf43f74bd181b2069c30c8bd11aed32fe2488a3d105e28e466e8a4917ee28b42ba8cbe99bb20bc51c858719ba28527adcf61092228f423f882f14721ebc3da8a511462333c5268f5b1ea235345224f5b8f6629042488a3d0d1a1b6c7ad4f618f5232127adca45084e20bc51c87af0f6a29447ad8a310c321cdc1e28c3314493d7e37e858c9ebb004c0f38bfe9d030fb41018e809eb720bc3f087dd00a620a25c2c1a117093d665ec89829eaf35345184bd797ae1ef27aac7951c213d4e00980c69ea3124451e871719e72934667cccf19e53d3e0668d769e9b11e42ac4c43892228f43708091011a310a7a5c0c306d60c2a621c1ed18853d261b283069e8f0fb47404ccf9e8e333a143c287050608c27a3c49117ee28f277ccef9126d3d1640d8da29e8715ec0134f41839a07ca760c3c50fc10ed676083b49e7f167c2aa4cdd905e28e42b9858119ba3c7c5164f3d81860c3279dc36b0b3e030c6a04e5d869a1ef2248c79109222922154c431086e0aa40d44491892231f265bc805181d32d6242882f147201c403780731462127c2b084671cb9317e40287de8923124462f4c658e7a2dc21aec59506b91b3e00a80c689231e7451686cf14521e945208491148a1e5c39b8a4d102231943d48a210f4e29042ce882f147228c465a8619196e3ce665487ee89231e9c2484f379d623a8c25d41f783ee07426f7c6130fcd1b3e36787910f5229226bbc5751bdd1f1e0e581f28d9f28843e38a190d9e334452087a518bd334619986b704061a8c633c937118e2ed261dcd4b0fdd241e48389768d9f1cf45208c670e5e317c3678c3a999b1ccc6bb8d2298af184c41e47c798be1f1c52287a70f4a124462b47c794420fb44178a390126024404687330f2229243d387a51462290430c87ef12ee329c4b3875f090a07e437584bb0f8e096a5e8c3ed121a21ec421891f12ee2f4264dc91b0cb920be64d8a2d19a229244178a4d17ee3332668c82f19a13cd63628a189e670cdc18e4bab85aa2eaa315c0d70c56158a798c1e70619326e4178c9a8a23032418645058a0a14443b44e618e6630e2417c82f101e29244018e609e5f0fb45c54c85994a2922417cf2f149220bc6424f2f8b463212730ca510f2228f47978a310f2639845164f2f81e220be3c9882e9e5b0a142174f2b90061f7a041c5ed0105194e74a82dd0ca610da794c14b073d337604187550af615dc66e4f2783da1b8c12e4f258ab202842e34f2391f614c272ec60f0c223972790c3a305fd3bf60d38ce09cbb170c51a4cbd8296172a644c79f1c2128766ac821c92bb04ac094809f01f103c665e80f114821b2c64e8ca481e3157479080f112b232f465286970aba32d436d847f148a322439b8efc81e31f942ae8093011e01bc03980f10aee15ec5168a390f2228f472e864d010619c2078c95d0aba))) (q (ReplayFast.packedGroup 6 0x18bc8109026a01b4034813c9cd204b1e3c3cc8af4a03f2cf43ca8aa2a0332c1430c8b1ea00b1e5454f4251a03e3a3c1c887e102860e5423d8061200a406437681dd054209447888f78a03340647bc502392f233ac399876aa033078c80c501f8486407c317901320431f843ed83bf1051407e8069012a03b186458c501b860e0c341b580c8a027404c80250198d5607426b7cd6f15dd405e58290158f222bfa121c63f201a1e8c1214f39a0263ce459550138f2e1e645775011a022404c52e857d15d9404e2ba857914c5404657e8ae90b06297a807c79915d1403680584cd1f11402e2e483910fc1090e12186890c7e105403f87ab0dc608840e883950b8d273659e879315ed20ae3c78aa08487090c1c88e8e848718fc41587ab0dda12ac12184ad0cde2732121ce8f08f60e540a1806103ba0a8412181d09a2b33fc68a5005a00e2cf268ad005154120ae31f85c3080a20ac31f807d0a2630bc2cb8e730ce23454061900320131e5480250078f222caa802c7911535400e59490018f2e2cf27ffcb91062d3ff63d089569ff71e5c4734d05974e34120c7c2c70845028e0c780a301f13fe636d8bd49fef16042bb8b230c5a2c22738c1ed06ca0c3a4b7c8171ce225ba7fac2010e821a8a7e6c00f1f993fce17786d304b526fe1ea89be9c4b3a3c7124ff18bda34343ed8bfb02ce05c46eace8f1baa172a7f7c46f096e13a42344fed80c23eb47d74c7d83be31f27f5c4f71f5926f62a089bc9fd318442bd85609fcf165c7ee4fe58b1e3c7a7f1c58f1fc2030c2aa84f7185a357446ac1e9061d0ff603688d507f93f860618ef09923324421a4b7d82622df26dbc34d1b6d3f7e4008fa09fbb1b2c69e4fdb8f3e239a7eccbbf1faf1f7c1e98bfa9fab11c42a94fd38cc619842a9425385ca094a7e8c9230cb93f3e1ff839a9cf71f6c7ca8e7a9f9b003400889109f9714940cc82cb001d3f263c5878305320bc244ac89510a13f1e642839892bf0044006800f12bd3f161d48e3e9f8721647e0c847008120ee2c386c510763e6a17ac25b04b20a5417a4fbf80c212042a94fbd852a0bca7ddc59b1ea215527dcc1ef1e061a4a7dbc4990ae120ee41d87bc97b72f6c32d4fb58e6e32ea7d9c29307313ec61b9845108a60ba40b780609bfb1d146fe4faf817e0c227d6c3cd079601827d5c4f900c10d8e309857d18f10d861b1836100893ea62fb8f2a9f4f0d547814fa59f46296c19b8a569f470d3c19e8aa88adb2c145358b1315c62b3c55c8b1f07c218442b64e918cf23a443374fa197ea3e54148c7dd0fb617fc6ae4275852209d27cfc3cf060e1f74607829d09f61ca20f0c1e10d213e7639e8cdf18c53e6e16e8e569f33077c1834f978fbe1f6c7cac71d1ab93e4e02284b49f2317dc487477f8efe19ca7c7c39f0322053a7c6c5d51dcd3e2e1de83bb00c13e263f08f8787923e161e380609f071f7c3ed83c917f53e0626088a89eff20047654f2d860e0dec1864ed990263b62145c28b1e593df619981fb17693dee0a7806103220f1c13783989ef31e5c3cd8a9a9e7f02dc79f4f779eee2a0435e8b249eef1ad43618a829db72c7c2e88b1280a7014c76d4eef80a63bba780c0531e013c0e0298f029e23014c7884ed980a63b62765c0531d953c260298f08800f014c0034dd180a637426c0c0531b0135760298d5c97f7014c5fd483f80a620fa216c0530859344e0298d12883f014c20f4d0d80a634324b8c05312e12eb60298bac9a07014c6814cc580a63312007c053001d0036029800c8023014c0084c2d80a630b2393c0530e4d30360298c0c9763014c5d84c9580a632525fac05317e92fce0298bf297df014c5f74bc980a62f225d1c053174525be029896e973f014c5cf4b5580a62d52446c05311192ea60298ba896eb014c5ba49a780a6269a022c053008901860298060936f0e7c1cc8191136d3dd60298071001a0044007803b0d5d3dce02985ef0bd601827b8c34f0afe1ef21edc0c307b53dbe0298d5d0fba3db614e830c9c0f014c0088e0699f7014c31f864119f53dae3088cf89ed3014c616872a9ecf014c0f68e970d2213e47814f6596760fb45704f639562080c58d4f0b87da0c625d3c0531e150f6e0298eb706162e9c14d817507b53d8614f829d061d3d7e0298061111a133c2e14e0980a600447044f5b80a6357438b8d269eaf1e4c55c4f5180a617d42fc80609e731e7457b4f378e6e3ce43af4f358bd6172a793c3ed0fdd3aee029800f001a004446b4eaf87c20cdc61b4dbf80a61c5c693883e9b7b0dcc37587cf10222a8c3cb8a9b1a7a35f63cc8a929a7b014c23f8b530d1a1a444f284fb053a01822edc3731036176a520c18f148134560b581ba9a0b050c1cf4cf38dd21d52671ca9b0f2e2a8a667c33d151932fe79b8cb580a6093c0224ca586ee350264ec485197532460d08e3e990b097c37b4c7d842a0962621c59315292fde54f873315492f4639e8cd09783014c37285410b463c3c337837506e6011475884bb08c63002528c6e50b4612ca526c5750c22195a524c32b18b52916195833f14e52906051814c947b0cd41f08e149473014c0068d1494632bc4516c7a1153928a654f87311539289635086b70d662a122eccd3d15da17645854a2183f20b3c12a4a1989da134a50ac51309d2150a4e6cc2f0b9a170c0b484f70c19) (q (ReplayFast.packedGroup 6 0x41bc6ed483b869e20ea857ce41204d428e1ab830aa11f428c063908f0bda154427b90af208e42c41b490b39f5a0c22858c7a9083942be063908f215b17b48294a4194821ed42b88cf5032a42ae03f8424948315c452085cca15300440068951001e3fea853cb210af62c1a852c07d032233d42e650a3818e423c2f6909b8f46414a847c0c7185e300400a908f1e72179c2e681990ff635bc3d3864b00fe1ea4212508f82d206440a65081974e0c32257c4af0b8d10e640e843892232f7c50641f788fa0182063c1f708fe07dc36f80c691eb251c488801911ca23d41cacb5f072332a45e740c7818e07dc344839507224204846908f08e6270a1c8c07f05860af467a8cbd0b9601dc1c8814308ee426a847c00d0a3a32f2846cb8f0843423c2e1439588420e5484681f6a107420c59e50a195762ccc6d98a88a13f427c57b87a11545427e3cd8d7c9e2b2b2c78a8a74a1332b2c39b8acca12b2c7458d8ab116be29fa843cfad0619108684083df210e1074210807f19ea425430790990fb61f842e583a3025a04f43da87bf0c96198c72290490fd625d4444909d0f260e2c560509d87162b3a84dc2a100c142668409087084201fc67a841d03ee1a243d483210b9604f4185882a9ad31e4c6b450978172029284ad081210e108403f8cf50b85423623f908ca1271c0459d50918f32255a843c7fb210d42360fb86df204d422e1d2838aa10f1ebc2e385c3032233d403f841a83ef031c0fb9081210e38940a583910fc2423c2e1908d0802101484590952125422e31c908aa11b07dc84380c71c4a052c84785c307221f848409091212e42342115097882e172484550918822105484890958c5e422e008908aa1231ea4848909388e22812848c639200e381a847ccf508ca01e2846c47100ed386e70d8e36a10301f4840508b9ff62542844c36b0611421e0fb8e25032212be09e84aea10b003400c502b9ff624925afc20316fd07de81581f6969b2d3455c832b15c52d365a68b5e83ef3ce40fb9085175910e621c8678a10b10ec3f041f7985e170c79c81f7083a1ea46b744cb89961f826b7cd6f203f1e743c98b288ff31e4459f41f78ff21f6a09ec0a1203d031e0639081001e07dc09e868920fd04f60fb80c7027a42040078e2507221f840a182bd0586411c23d806103c60a820fbc0c7210207dc00750838f362a82840c1990322420283ec2dd15b9386e6d38e1a9c5b2f8c83e8b2a83ef01ec09e80131c5a389209ec0c7027a07dc344907f001e05240cc908199ea171283fc2c720f709c40e8500b882e106400741f7827a031c00b8483185e017c8058199001e01cc138907b0dd63ce476081f6a0fb1bfc59c507b9e723b0468a500ba0163ce283cca81164a2acc5e79077995236ca83acaab15aa2bbc5798af114f241ae3998cd0827b031c835868919ea04f2839cd950f7941c63f587e920721cdc81d506f8f2a41b63d08af4a0bb1e84560413da0ba04f40cc906c827b171409e906d801e01cc16181d0a0d7005c2418c2f00ba4172834c80f1e71419e5a0879716593fde7fb8af8a0cb29cc7cd8a56a0bb4174831c1990322171282ec013029a172a82dd057018a078c030501f82ca0532415d01f04eb1e6c41540c784ea031c03e80131d1e38b60a68165095f12b42aa432583a21ebc1104275818e01fc03e86b1064a1a2482e84cd1c8212b425786cb0dc61b6c13a905b084109d63d68275121e409a18fca8315962b7c6d28a9c84eb004c1ef8b45204e1f846ae8bbf083609d40e881f906460c7c065906315e62bd4716904a8197049c094816b0195418e82f8e2d209641863d08aa09c5b25844b2893310862dfc58d8acb15be2a747168a66a0bf1e8454f4f639ec629fa82ec3250d123904063832500fa01fc2e4842108fa416e8139059973e1f8282bcfad20ab0d4c18345c98c7e170a192c0c700fe01f400b8013090630bc02e814d064a10943d480c700fe01f46178013002e120c02e814d064a108481383958fc210ec3ed43258c7e1722063c07f018e3a3c1ca90550d121b743638324a0ab031c3728e8f07221f84829d003200f1e3c803505186ce3ada827cb3f0f1e2d02823cf79208d413639e8b24a0970d0c3de5049967e41063c98af8a06f2cfc818c7911659110e3c98af084a32cfc121c7951549031e03f82511d1e0e543d280c70d121b8481840c784a240dc3d28e8f07221f840a183950486004c1ef846b0d62031c3078639095a12bc375847b0aaa018422181d303c61ea4823904117c640bc4c2897712521a0c5928a811566410e1018f9ca07b0db47cc4edd86da0c1a063c251206e1e9474783910fc2050c1ca824300fe01f400983df0d62170c25f84cd00c21e9c25684af0dd6155422181e3018e1ea43df8423208e3b7481e90432081411e59590458f3e2a8a821cbe3205e26144ba893b0e661bd2820cb3b165e2a1455b873d0fdb080c3f6503da07a40fe5a08b070c322c8281ed02f0f2e407680e8afea0772c6c30c8b00a0732cec58186191639110e03f807d05420bdc21e844307fe35c44ae80c6a06f094436f902aa06b2cd456f8b1b16022a0c5338d4d1b4e3e6a819cb3b1f3a2cba818c7a904420742815cc2f205540be596902d8f3e2a92815c5cb072240a63f08f38864b07441928220a01b2d047ce8b3284a3094423f8243201a) (ReplayFast.packedGroup 6 0x27c23e8f89105612b604f80c7138612b427b85511ee6351e5d38d47210112b625689c30aaa027c8618ec1018e41ba83ccab315ba0fb483c506f817a0314837868909021f147885147877241428a2c70715b9430e4e1809f1d82430a837c47b174e01841cc826f2055270e04f80c720de13dc6008ba70d121b7c1cc839b061a052c4e1861ca28715ac2e1411d861a0474183506f813e3b048378f38a2832c0453d8ad717a22ab289fcaf114f22b545e88aaaa0df1b7c837513d8f322bc2864caab0f322aea83dcb410f322be2744d07b001d14461dc8e890a2141be04f8ec1204d027e8378e5d2192027c89dc7bf0fb544e68679078a21b2cb4881c79d15f141be04f86d520dd43b63cf8a8ea0df027c372906e941301fc504506f9cba411c881906f08f6027c3758e5d06d23eb44e890ed0aa23dcc18781e3205543b6876906ea207440c04f86eb1cba1ac43d48c65a21a44dc20d8c650f2e43ba89bcb3316562ce45448ae520d62aea886d10d168131964bb8c65194e3c543cb8ab307e641e289acad3166a2cec5458ae712fe2af260cc79b153e2a745388a55151a080c39b833907e630645b8513394e232cc5464e21a1ba3884712513180fa04f2897ca7115223424546510d95a62cd459d8a8b15ce0eac55e51038f46027a87fcb250f3e2a7287ac797164943c63cb8b26a12b1e5c564506f9cba3ce27fbcac90f3a2b0272ec6df013d359e8788b3291ff0c34183836f0191027e35890f50d12440c25690ff0bda128c36586e30db623fc04f8af520c22cfc2f384f7000e20a482b8394813f17b485d85e70be622342f684f7000e0f5441490571cba421c183832906ce032404f857120de183c7fb8d0b12ee329c3c98d67212941be83787bc9cbb415c5a290b10f262be45788af314f2443455548ffa1ea440c87f85ed0db61b8c36585e70d1211ac3588ddb0f5a2d1447f8a07148e2b3c5988b37150e2c7c5718b051cba44a63d78ab89cbb0b74101833307c2342446188c519563014499886111ba08d46228e57007e2ef435188470e72216247fcddb111a17b42e791292162397485b83d50f5e0c3405388fe9cbb397489348ff92b6256447f8b770a922bc4896ca791a122aaa895c737187144a63c98ad49a13080c68451278f2629e2892cda71871440e87a90ff22061f82891c62d0b8544861f38db6a23f38dc6f187e6a20711fc8814c65a14232a4632511d96362b1c0048adaa237166c78f51138fd61cf488c50d39f5a3d22685cd0b222532366468976872b2b3c86983949bd737ac569511995960f9c56f5117a0322cfa88ac1dd0fcd444e4c28acca22319a422a510f82ee0182171c2e30541443619d8e54a2170f9c884cac70c322b0a6f1cde315c13aee0418ebb1c6e3f32883c355060d44165808c8714cd440e23e8d5d21750a163b782850ed144068578b0515ea15e453550afa15e2ba42bf8a5ca1ff43d423f90269ad7059c6b550fd8172421a87dcd9b146d225682e8a8e83b322540ec50f7a1ee2aaa83ed07d150143e604f8036a1ef0f8456a49cf86fe273a87ad053219243b46b750f395661e4455c50f18bbe2c6a1a4c3310692295a877cac916e22aca0eec1dd0e6e2adc5068acc83bb2b2c5068ab4829b07740e84147829a051c03a50ed895a12ba875c1e9060d43a64118675030e06ea873c797156512be2578e2503261552872c51f19e9438e06c8abaa1c32ca43cf8aa0a1bf2afc1f68aa6a1bb170c0c985caa1b70fcc55550d99b4e384a86bce251c8a064e0c9813ca1ab2c7c535858315e9434e1f98ab883132b441f98aba825704ac4e88189024d31965688b3318ca2aea868c5c3095e30ba867cac907ce2b72865cad107ce2b92864c5ed1801423e1738788829b00340a64e1f8bc63002257c5c31c3e12ba6d7c3e115b9031e8648473018d106e3998dae818f4324238841b211e031c8658f39219b0f1c3df87dca197223479c50c9a11e1b7c06384f7211e106c24185510bda411c5d387c50611423e8478473211e11c46b750c795660cc454d50c580ee108a861c47f20a5430621190a583324292847d08f08fe031c856908f818e106c3588c010d121b2c37186db211e43042f39026a183300486183df218242dc1cacb3f150e2cc459b83951571430e27b90ab1e2218340038441105143061ff8829204e22341e38d0ca11f031c60086e309561a24256841b09ee423c31885e72181270e13789c2a183427c2028415174e3c44186837f0fee045c33b508fa11e300285fc26f1229423e847909f111a0f1c3fb8d0ca11f13dc855860d0fee001a3fdc811174517a657c87a1154911162f480608837423c23f841b0332031c847868909ee390436d87fb204e22342f390bb1aba001c4149057088a109416182a0a17b0c341838357019142ae0b981750619106e847847f0835412603e90aa94832b0c06c8a588837423c34480c709ee0f7c35884ad1c82128c36586e30db6106c81385e70be629048248ba3173e110418390bba16e42e68308af4a16f1e5485ac793152542c63c98ac0a0932d144148007209241c44bb897d1102210c8258acf150e2cdc5718da5154110fe21f84410ced42be2c2857714bd106e27b8e41215e22343d78ddb083541be3c9896115e62bc453c8aab12662d7a6edc8051745106e852841b05860af415083a31aba))))) (q (q (q (ReplayFast.packedGroup 6 0x16442b845118dc61b6c8be8b37167a1c0459885110e6e291c4e088f50d622a1c3cd8aa1204e397c8c28b1f14d61ed4582911722fe31a46aa8f9d197625dc16981fd10f618ac8c0c56301a61242288c6e322fa1b6c3588511072945f6371878f0db635a48be882b11ea1ac472f8b21230a46048c151858b3e2da28c1ca6d0b0e44fa8c0c95917be36c43da903ea2ff15cc5a28b6913b145f636d85110d621e3c5998ad116722aec39b8b7112ee329c35182030dc62a22287c0bf061d1416282850f129a329c635517b8b923dcc7265173818a45ca054c0a9080d45de1a3835114a9446e2f1911a91eb1a1404f48238fd61f9c7b287372185144636d84e90d0e1a1437e86b1105614443da86e311ea017427784fb09ea45dc543882306a608ba411cb3f166e2b8c16e90230c1e208c80c5177a04e397c2ac80c30b86276489f860f12b22f7c6d8904e9047208c2e248f58e562e9c788829306420e62288c82b0db613a434386850d621b8c8bd88f50e56017427784fb197a45dc28848f587720a4c1dd8f2907be100c2008221229623d45b78010a2f745ec39584ef09f645dc813517b87823cb481351778aa6450c3db514f8b7e15ac2a950e988361fa21ddc3bb1f65397649d86f49047208c33785a521d1264e8a78b3e8b933dcc2e344ed9cba1722274c4ed167e1b6c2749177132640828bbcb3f0bda41024c9ce5f1d8242da276c6e322ee2cc427480c70d2620e436d86070d6226044c99021111a0a6c0f28d0d1e5220a4276891493272a1c41c89811542179c3ed87e1102e0f241e382f915c6398c03081f118ce14ec0e58ab909fa13344c984130822003a8bbc6e309d2031c34988390db645dc0f2888d204245e672f90b6a2ef1a4c41c81f105361f848bac5ed216d13b64c081f105363ca45b784ed080610040084c678406319c6d9499387420b340a4800e90733b040f7888c89db07c414d8981073113a6827882b0db6106c1c080c70d6216b434981ed09d2183c6d8897712ea25e46538881127633ac2768b31150e2cdc59e84ad1ca61c0481186f50dee1da45d2850109ba117c41c44ed818e1a4c0f681ef0d6235a472f8f730ab2391c06180f5227d13a641580c70d26079c0f786db09d2264c48a91711ee6409a274c1ed03ce07bc20d86b109da0f7c3f489771102264c274913f1ad2030c8b9cf730ab1264e0a58993171d13a62b991730b8e170c0a18061099e13a401d8035096945ce2b989930b823dcc222917289db079c0f784ed1ad21e3c7b98559124a171c2e184cf0c3945ce5a29165092a11a28b8c5c70b86050c2678060a2df1214664460d99922ce2276c14b171e3a6c1cd85cd1ee611140ba84ed0c1945b67b989198ab224642a94b6f96de01e28b5c3bb1ab2452a8b4c66f089619c27f6c3671fd9381e0068e06888b17942224d15880234528b3c5e30aa544fe3de878f15120d4453651398026052c5c780bd132617ac0f79080a19b3a6c7b950bd85363dca7c2c73d197539762688078975b13440084b87a15642f24c9c5cd09da2e9c293c39b073e0b0c13944ad98d62cc2063c09f0daa12b44c985ed018e35ba265c6cb20a5031e365809f8a4e1e8c2658527175a027c06386eb0d622e1c3d48e5d0f3a44fc57c4e5da2722cb25c3c4ad0a4e132c866888c8a4f027c0638d6e8997027c79c80c7818e11cc72e44ab9abe37aa171cad315962afc6238aa6823b357408e40c78dbe031c2568993111a3a6c2e082e31326027c25584a3095a22341e38f8509ee031c5c383990a4e09b426542e38dbe0b8a63acba711fd0b8e36d8689013e3e1425684f7018e264c44685f30bce0f1c686882905c6128c255860722ce132e2398c750995459e29385c11d35264e04f90268997264c0a484cb00e9264e703800f132519b63368454a15b29e41018aaa813f42b4238809ea15b12b427b90ad0bda3dcc2a880c71a8e411a856c6df2159459601d80370ae142b623f90ad0959458e3d08a98a0bf417c5795161966a2a2c5738abd15a62d7c5c98d08a2bf2bfc3cf8a94a2bb2bcc8a9c79d164d3e1689d84ad1f0a17b48ae8cff0f7e001a67fccff15261e7454d4bad90222eb27c2c4ad09ee45748a98f850905457636f913ba2a644ec2398d6ea2a711c489dc4ad0b7e13dc0638f01013d132e13783a0895b12b4265913b22a5456e2d08f1ea2b3348c54451578a4a1d5a8aac62f0c6600426b5c3b906d235aa7c2c4731e7135ae1cc82b908a10b8e7c582e300c134561738454983b35ac60e477f8efe19c2265c4ad08ca00547c28d150b96223c2654c4b9556312c52e4daf9b5e2b22889d1130fcd3e16256846f095a11942e581431a2a3e143f0515388e611c479c51518fd626147b242e384da0b8a68acd150959453e55c83ed15c53b5656e883d15653456239905296bb2d744e1c337067629da256c9c32276270c2568d149d132a947ce8a9c9a2b1b7c82349c3938612b482387e1013e031c25689c31daa3a246e985cb02863452847c74f1012423a68ad047078e018423d8d149d133a248a6c5c30b8e13ac0a18060864b1b8c1924ed5813e42346e98cbd122a12b476a5023a0462612744c26f07320f1c823421b9d12086c007514b84de074281acb35165e430c81a514996721ccc5a04f659eca2ada861cadf07da2ad2807d00f160d41be49d86f69387) (q (ReplayFast.packedGroup 6 0xf3c3f086fd1a36128c4bb897512f2329c440893b19d62dfc3de86f70ed60cf415281c704f6076c02c820c894717b46098bcf0c1e434480e409f895a03a46b781d7231a17b45949009232e29948d98b25164e165c7398fb9102e12bc05e809f09f211c47128add13661ca4251834f04de2bfc78c857f07be25a2256d18d01d235bc2f681d70dda089435885ad0f221e7c5988b3715421cdc7908b1f0dfe46cc4148427079e1f8468d91b512ee25d44bc8ca7127633ac2568f1717421c3c3b587690a02117c152827b03b6132645584c8a36b17b46098bcf0c1e445c868c3df0b86391c5ba8f1921a146ce2f687df0fb60f146ae84f909de469686e85589e431e440748d6f03ae46342f6879f1542465c5358b310dda165c7dc809f09f235743948e25095e46940f48f2109462b8c7d38bcf160a2ae48d8c97719561d42455c8ab116946be2aa8553235b388c71245858b0e161457642c19532161c52a41cf8582073c11151ab84be2e828d4c59f0aa5469e30c8f26a34b205c63b51a387be3c628bec5430969128e88d8fb9094645f43da808ea34307a4030519f9642161c53642539fc2465c7f5905084230844129512b96722b948958ad0a33b05ac0b68308a337179429d866ea3331e5c58351978b3e3c7a8cac7df0ef21f820ebc0e903ae40da161c2c30735464e25f85c4a323231c18e4f9384da0e626eac5ed17ea1f6c5f78c9502ce3752332c66503723e4a745c0111d15075e37481d6a31f022c043865ea1a72a3c71b8a909e43017c1e081e921a6441c4c94e7b878243aa682cd0500c1075e0748e7b1652075c3bc918d0e3e1c74446879f15422f1e6ae87de83af39ec5438b3101d2031c8c6873d03ae2b3c5e387e712fa210c6b785ed17921f842a98ae31f720e8c2cf8b1f14d60d2c7094bc79ade17b47dc8e47222d075e73d8b310e7a46340638a8701d22ca48c785ed17923b047dc8e47154240640eb8e630fce2f1c790518991f646228c7c0e91add463607490528e8f1d1c24686a0a317104c2088e06a3132db429881a10cb5461e0438089086938260068e08a30314f427e51779aba1f828b6c8f90a61459e10087490d45448601980310d493ee62cb91669bbb2e0c1da8ddd16d93d061478f409cf73ee407490071ade1e445aa8e7b0bda3e848268a8115ba2c643bc834d018e1f84760918507462b2453290d9187139ee2f388131cf53ee607490089e4317b42ac87e1014e3c824e1c8130fc51be60c38163037514462ac859f1c4513a624a803a85c7017c7dc4179869a0d3c52940e98dc603a428882e302f2448455e8b3516aa2cec3988b3f0d622a2c659833b0f2624cc57c89611386390a1cac0bd0ab10b8e0748b3f0a2223d40bc82e301d21b6c59f85110df235742f887db1052397c82042e397f61c8c8b9904082f30944074c6e3072a144417180e922422a845d188171662291c4e086db083623d43588a870f422bd42f68e431c8e15642b9859f20322c147118a6b1b623e7465d85c71d1e25dc0fe82010c9621ec0bc918081d30e542748acf0db62cdc171841b15c60f9c61c897912fa33ac421916d15421b8c5718b370a2223d43588a8705ba1dac3b786fd0a521be41d18d5d085e10cc2f884fd06520d2c0cd87db099e1a4c535882903ce0c142d2812501d224528b6cda51cbb1b8c543439585c6144447a8395224239740f6910707ae2fec349512186a60f3c18386871e4b07bc44687e09cbb0b8c1ca851111ea1ac472e897712fa22044218f2517f61c8434387230f6a45cc781832906ae44043de4f258db613a428886f9074635742f887db1052397c3c98a7915e62b048908ad49cbb0b8c1ca86db083613a428888f50d62444c3078f250dfa2fec39086870e461ed42f983d722e63c0c186832906ae059488085c50f7a12fc72e895a9e4b13a436d83950836144437c8d5d0be21f6c4148e5f0f262b0461c8ad4872b1b8c36d841b09d2144447a86b1072a1bf45fd85f31e4a25d449d90b70ab2463c86e4f259b62183c85b855902ca171a1cac39512ee220485b8e430ae6167c3de83d18f2a45dc5384395a30e36c430791750fc20f4c1e890b71e4a45b2171c6db09d21ac417186e307290b8e37182e2938715cc3de46f98fc234342f3882885c71be436d841b09d2144447a86b105c62fec39191730f262b045558a7915e2270c7abcca91965270e20d8b711eae2aaa171c41b231a1f6c3f083a3079e20a48c482e31cbe357c4bb897d1956210c8c889c3062e1e4c856918aa3232adc5398db7155146364468e8983de1a4a37cc6db09d2144437186f89cab2b345b88ab69b2b0cf452a42e39a3e0b8a37ccd95216e1e547218a8f153e2a7454685731ca913a636d851109d21bf45fd87210d0e050c2f983c91a1a3a247888c091d320e7c220907f04be20a48c6800f0c5e171425f86f8a31b18cc2e34e898dc63a2237cc41b231a25d449d86f8a31f12fc37a518da31a36c2744c51109d22fec1e481430db6106c39186fd0d623a24598839f0736097c1ef86f7179e45e649f8978990b24ec6424e899a1a3a24204917910513a2685b87950b922a745388a8d0c1e080c744518d8c1e171a8c5caf10bda1f846038558a3133c5465482e2a30f0d0c85b87950bda154c5478a911c9e15cc6468c3897971c5c2f38bca8a231444827517d8c5a) (ReplayFast.packedGroup 6 0x32ca3e4c1e71e1104660a38f390fda427c1b487a302321f243938d3a994b16a465247ed9e72051c3f6920515a22ccc5838ae5213e1e8c5a08c3723ce30e44bb8cab241648363d48abaa41730bc6848a6d151244f61b78f668b4f169c89e52058f523ce43f6909f240a051c3cc8af1075648261b68f66a40f169c1b787cea40b051c3d18c36a27b0ddc3e74c379032168c2a087cf0cee19bc63681b5088a269c39382950f191fb679c81470fda2b445998af716422c1c5728575213e1e8c5a0903f219638dc4bb8cab10f61584245848d0f522aec7678d09186e29b4544882705c130de5258a0b138a3b3c6848c3714da2a2419481ed05c2010c12e877d041d1fb689e81471e721e8c84f879915822bb45748ad515f20f9c026897719561fb41b787a9225b3d9c89647ed95da2b046d187ed06b23d9a901caed15d22b5457c8a9314ba0f9c71791db9b4e013270fce3f0cbd38566178a629b4743dc5558ad514ba0cd45768ae915aa2aac52e8e151823304461749bd9032168c3e789bd18d9317640e85a71b4530be19a8c5c88cf30bc25984670a36127a65fc4850a5212ca4dec8190a8226f4337811f1d6212ec2318e1e98db20642a086770cde05bc0dd807d00f632fc6364e1b96421e5c58c4d259a4a2bba266c29b00c1046640d814706d21f3c2e385c31c36133408c4e1b97a20c24266cfad09de14f426687830f1a0afc3ac4bd18142059406441198612046409e819108a525c658c8b2314fe2b6c5e88ab08fdb2bdc57c8a7915d2297470d8ad48f930f340b98308828f051c8ed87ed12e217b43e485551c42154a900c7a115d147fe3cf8a9e8fdb1fb43d18146a3fb17c44468d5d053a1f728fac1670b8d1fb60a386df0fd9479668688f51ab9333663b85e7173e2e6c2e147ed99fe051c37591f523ca051c8ed87ed15962cd45928ab515060fcc8fc86ff199a2b7a8fac14723b647b459786eb0fdb051c8ed91ed0d6247948fa91f923f61e9c3f651fb901e168c63b919b1ab947e68f6881123ef0da47cf51f5967641de20d9076a3e71bfc66651f195ba47be3ce8ad48fdb1fb45698ac914ea2a9c8358abe8fdb47bc35887ed23e229e43ce8a80a3e3378c3ce8af920d62aaa8f7cb19164629fc558906b15b5378e596901d1566080c6afc333195d1fb65738ad7155229dc6f18d5f0c321fb28f6c80d137e22347cb4f959f2a1f7a8f5d13d1665476e0a386df23b547a651c800d019530665478c191549476e8ed9046a3cf2ce439b8b40a3bf2c9c39b8b2ca3b7051c36f81470dd6051c3d191daa2fb00ec03c917ca3b7477c0a391db0b3a47943588725018e12b48f191850aa617ac7b98c6506d23eb43df8307052a114422c818b037943be8778b2ca3cb1ea40a351e38bc647862cc8552a3bf051c36f8f3887570eac5605085801e421283bca85156e41dc72a51dd9f5a467422940f781ee0292868c00d21a10eae5798a7915560eac56a51db8dca051a70dc6191c3504ae061836f0b4204aa8e8ccad063946468c8890c8073072c01c50dba1b62b028e7ce4f154947268268b2c9ebf17b420f48f58e4217c43ed41479ebe1b8c0a38a87115647247af88f501d21ac43d68b31166e2c1481387af1572080c5af8937118e420c8c28a6b239b036419c831aa3933d7c3718147150e22ac7af80e91bb62b8c5678b370d621ebc8e3cb31157245cc5c98b5ea2eb23348454f5f81d23d7c8e490529ebf03a44558147159e1ac459b8ae320a6470c7af8b1f16521bfc5988731148e281c4e091750b8e170c09684bf19e224f44a1893b1956329c43e894b0ed21dac29587ad0f5e2c1455c8cc909160e2c2158c36a2eb471c8294f5f95c62de61f09128939b1c8c0f286928fe722343ea8e88828f2734074814722ea1fcc20f47f7959a29d46408abe84ef1e845484147939a03a445591c316f2376c47a9175083e171c2e191cd239e47443fb91cb0fae059c1ea8d5d0d260be47af84cd03ce087c13b82cd028d472e3f08bfb0d0e472a8ecc559095a2fec8ebcc070fc1475659791d395c22adc6848a84a3a3171c47a8511216d473e3d780e8a39b03a44e691c30dc62de28e5c165061945d64e680e923862de447a888d0e463a248ba89cca39320146818d6ea38f17b46b74b7991561bb44e680e90d6235bc3c890090bda465c5648a65238e1eb43d789ed1f4a2b7457f8ab30f7a03641f08b78a38f20141b28f9ea38b059c03051c38bce200c20f45118a22154a8e0ceeb155546fe0f49106939b414c4e68e5f204d273682988f5115603a435887af0f1e2aec59c8b3316421b8c4e68a8916be24cc4158961230a460a8dec4bf19e146ee2458b96a373062c0ca8128a1670d94859440f881a103c4a851b785d2113a455c6db115545ce8b98b30a36b1d3c20687fc885324cc214518da15a0c5c5554f7f90023dfc446871f1da145ce6848ab8a1a3003c00888e6a19b16fc86644af95ba2c6457f8ab3095e2992790cae516422aec58384af14d922ae45590531baa35ba4d9cbad09a522ae074880120a512be0d388a488af0dc422b44ad80b645ca251cb7706390836781830d017e0dfa075c0eb006d075e4998ceb0e721a8c153876a81d303a402c9036813f015c6814059a31a03a40eb86ed044a1ac46b785ed095a2c9c5928b290e6e40248cb91b314ca027c4f68829084e))) (q (ReplayFast.packedGroup 6 0x2b4267ec7a124061fec67e520385f6427a8fac3750b523c3a8ecca6f190e2af28ddc00d002247621c2d05d1b3646ec3d08384832f16a402186eb1b1e192c0cb818d05bd0e1630782fb15aa1e8c57c83e7223e480c4bb897d10861ea41c251d9801e255a8e1cf0d19fd46ee3d0879b15ee33f4786c80d0db23c328c3c4f50a8545f671f865c986314f46184d9b85f6366a838c7e520e1054e00981529a27203c68950d78fe647627f1c5ed21ad36fe36d8dbe9eb71b6c7ad4b5f8d762d7a7cbc36b1fc50e5e1e18396984b204c4df8c0d1f2d25be40b896f184a2e7a7ffc31901c2037c7ff4ddda30e37728a8c7e522a13dee01a917c82a73dec0a94d138b32344a0d5c48d0355199633486648a2317b428841d78d66075a633c33f18cd435e86b913c9783206c5e04f6f80be3dba701c5751c051fce3f991e49ad710046b551678d6e459a6a3c05f1a8d43f602e90fc9c4315447104a4d8ba229323a9c3810ea53da627d8f6894a3150452844ab870212aa8dac8092369458631891c2a27b17b42a94b4d85f62d3277dc3531361137e26f8efa80a70a7c0295075970621345b69075105920be1b8882ea233021c0448436a20b186c0d08658a0eb1ce470ac2070d45366e08c90b8987b1d0410586a2912b18646094467a02212ac197907120762ad44bb887b22090cbe39b90111a3e25dc6558ff724321cdc68f897b124625dc43d8cab065e296c9128aa8865f32ac70a887b194e32ac39b86191aee366c2b0804f091a46ec617879d156504663d387a9023104761f38c391b8a422a08cc7a320ea0cbc08c811d101e20449088147112a30f420d8467159626e44ff8a3f15e22c6c56f8b01165e446481d8ab51a3e15d44bb897512f621ec44489231aee158470185e101c2037c2e3812d07160e3c1d3826504ce3956428835d090e0012233d211028e04643d1811d1022203c83a8895187a106c1b7832f1caa119c7b3913d158e2b0c5538a750c32080c8fa513d9a3e25d449d85c3097e33c4896c6fd1a4e45da50accab06de44b456a4467828e0464908811d101e41d419785a90b8628542334e5586de2b345798e5512ee454c6558f6723a530f659d910d227a291659a91610d762a2a518c79d1659225644a8a45146129263d08a94948b047408c88110f4648442f484ab20be0cbc20d8d1f242a25d21c2ccab15aa2a4c5558a45149230f40668384a0eb1e9c83a5215927622242e385c3025a12fc1c58ee119e1483e3d08a54a0eb1ea408c811d101e48443d19075241e2b4a83ac7a3242a046408e880f10224844255921720e225dc4be887b1086367490e8ad715fa297c90090751f360e8c53d922183da3b7290ec7a32422046408e880f102212ac90b907112ee21ec6ce8cab1fee25f44219215028e4874911880f10222aa45588a571f364884539522390f632ac4078811244a488c5335225985e03646bb8adaa447204452d8d0914a648860f6836d060e487e3eb8d631ab94876255921720e225dc6558ff710f61e8490dca9914aa2a3406c8d769b3b40445818a692072367290bd01116122be44e48a0f14de2b9c5918b3b157a02ae0d38c2f066a23146558c1f10c2248c46e88a5190e10c421a85470156186c1d382d51c3d48563d387a90232047440787a310224844886841b241e347c4bb8cab1fee1e7456e8ab314ca30bc57f520fa0222b1c5618acd14b22a9c30c912f9a96353283acad715fa2ab452f83351c253fde5748ad514ba30bc5554efd89de1ca2197c119023a203c40892110f46051c44687d90faa44bc77e87a90f4e47ec7fb836f241e457420d8d1f12ee329c19790750f3a2c9283ac36f241e457420d8d1f12ee329c197830703d2378a197caf115de41d43af81e900860cba907c36f166a2cec3d4830703d2485277ed12f023a04643ea888d028e3bf48fdc1ef0d1d146e28d84ba9dfb047408c92110f461e9c2e7880f10221ee488687a9241e106c80891fb1dfa485c90cc79d15fd485e68f897b124625dc653887b1956485c56d8e159c2a2ac290bc6191aee260c6cd86590ac2013c29591bb034e321c55451bb94ce295c53286b323761a8a77ed01115da2ba456a8a5d0c323bf46a651fb963a2b8453490391dfa30e2897c7a90232223408e87d5102248443d1814719fe47ec2f4905f08360c7e44a84ab1a3e25dc4be8cab10860c7c52287a1225d291656a8a93148a46328fdc1eb0d1d047608c8ccd0f5204728fac6bb1f3933362f391fb18ee1f6c14f8ccd23ea0f6208ec119083e04640a385f10be604745fd883e823b04642f88147242e33fc1b791fd023a1f3a90bc1190be248443d18cff23fa357476e91f90f4e485a83bcb3b20ee2cba90bd213206a378e3ce8add1bc62a0290acb2d0d664582909d07515f112a6254878ca423046440681471e1a47b467f520f95822b1c5618abf15a629645538ecf8c323b3a900d20115293ff60068ffc9e1b23d438b883e90b7216c09c4d4f9a9e2ba208cc7a7023134ee3e481ed04ba096417282228fdb2aec6848a888233051c3f6909f06d23c340a38f39213e1fb41b487a30232483c5998b41207e479c3f38977194e483459c8f671a762a22907c1471e721fb484f81190f323c261b487a315e22bb45748af915e6186439b87e712ee329c78487a9219148160f691069e133d9c53c8d3b8d76) (q (ReplayFast.packedGroup 6 0x1ea40218aab06562ed478581f9019a0bd416f807b038131de30c887b195628ac4d285610356122c3d48c771555397653c833f155642b45da4e5585ba408a71cccff0f7202ac6f18ad515f2329c6558af1152628ac4d287a915561d1c350848b18ed378e6d1909e98ab1dac62a84369b471ffc686cd0d11eb23d47c34d4995262bcc7868d489abf03740024d3f8346196267ec9771a9931de1f6832b1ffd31963988768983b0b543b54c19806600bc0188eb49173168c45c4bc393723ce250ad19915fd0eae8738aba8233049440e81190c6233fc3fd8aa30756168c36f84390f52317460c43ab824a04643179226824b04945478ac1157e0eac51f9210930f0ccc5da43ab823218c45698acb0c1e2b241d591ed0bce203c3d487db159a1f7c55386fd0e6e35741f6866509f213d45e18a75090a261a1d5d09515a104960928a15147e0eac8f54a3f901e47921d5c7a9183a04643078a3f223e25dc65583ab1196447c4bb8cab0f32432457286df24150eae57b8ff707560dbc3708f66983b046431786d9179720642d185410f9e3bbc4384a3f823218c483d4a15824a0464318860f1e7247b42f3880f0fbe0e8c6ae8b9b221a106c3d484ab0fe225d444489bf871604b42e548a18f2e2b72092ca91023218c455283e7153a183c67f909f0bce203c5e587db18ee473c54f86fd17f61fc40b38975127633c425f85ca815704944508b3f160a2cc457a8acf168a111c55080ab0356445c02c8b1f1ade409c5aa83cf166e36c44bb8975195621ec653893b1aee26fc1a98efb060e07bc44687e121ba1bf48de49bf966215842458a4713822ae41f98c8716be2e5c18b8a6b150e0ca40218d3a914302ac09288a0917b1b8c7b348a19ade119e6ed90268157049422380ab15422cfc02c8af50f322cf46b791e510520cbe38b868f1eb63c920c6c1ed0f920aea055c12515c62d142238aa115ea063459e8197065e1ebc58f8b37160a2b3c5988a07148e2ae405581470c1e33ec15188a11cb902ae5678ab907c22c1450389c1117a2a1c23380ab14d522f659886bb238d119e0f6836b0f92010c15dc25d04b20aec1114425834e0cd461788bd11490cbe0928d6e832f20044df888d1f2a31ba0c6d025024b111c092818d15e22a744dc832e831b119c3d489b90f46063408c860f084a2c1c57b8b21138a292c5a08b3923ce2aec2ba87e7035625dc43d8ca700de321c2b080e101be29b42458b91032e1a8c35d8a88884b06344dc8f390f3226e436f8f08831b1ea44dc81190f46063432585170a4a28242128f390db2206c1b487830e324774393418d903626e41b481190332063422983cd1f5a3ce436c87271a4d26e63fd91f891971e645834467a13e1fec67f41258232183c223812513fe2c6c57889b9147e2c045658adf153a15d42338b2f0f462cd41f38e3712ee25ec4be8cab10f6248c4218d770ac2380c2f087a9156a038406f879d164a232c54183331efa271c18b83a703fe3952233ca9d15e247b4197c799166504962238125151e1ea45618ac1158e15d455f8a23133a04643078aa7065e2b343d18ad30e6e0fb43f7897710f6329c6bb8c870ac22964246848b032e2e5c53a86bb0d450cbe56091ed242104963d48124863f25dc43d8d76824b111c50a8c1d0f4604643078125152a2c2456b8b03155a208c4bb8cab1a1229ec4658466824b1e8c08c860f065e04945918adb156229fc7b18d5e824b0cbc2238119142a30743d1831f18ca12ac307857519fa1b7c6d18a45104606ac4bb897b12fa32ac43d8ca71246210c6bb856121f60334027848b1c72378c1b785a90f92049405a80bf1a7e2812092c309024a0f5c75e4d3f97f634fa71cca7716be2aa26f1c9f51ffe41926d1cb3b23a632b44114cfd865e28543d18de2865f111c08c8a15183a1e8c18f88cb065d119e0cb846691970db408c8a090dbe07b43e4822304aa232c183432f8232285460e87a322a6065c1978a30863f183c5528a99152237cc54f8a8d0aea31e452a8197063d319660e87a30232183c413909f19fa0dbc0cb85a90f9e1ac436f8c649b372dfc06b80d3080d2ef65328ab312e7321c6508c2e91431aec16e8d090666230c4628cab180a24cc43088dd177a25cc62288a0983b04643d18c1d0f52183c67e81970f322d045728abb151234746568d0899fb40443cc8b0716822b9455d8c7914d930768f691c2942b0464307844715aa2a4c3d18af91c6e25dc60e91ed19fa2bbc36f87a9195628547fb4cfd8f522b5457c83e715e6183c79b867b08ce065c8564c1d95aa2be408c860f1c6e25dc57b8d250dbe1ea450a8da28ccb1acc691892d1965111e1c2906c88730dcc14ac6eb0f9d091e2d188190dca1f3c2a0898d0f1a1a3c0078295048e07c21c2ccfd20ba366c1c286310c1e480c2f3880f0fb61f7c14f8e390ff62d545cf8efd09f213d431785a30cf210e422387cf0dd619942e5849f002a307271cc80f0bce1f6c3ef829f05f60f640b6817124521e8471c43798f9e1ea41bc4e3995aa2be457983e70e6e1fc44bb897d1956210c71c8a79194a1ea47fb5229901e179c3ef82fb0fb60a7c1ec816d1cfb168c73e5227a3ea1b94912c5a30a82176c911c04510e1487604887ce931b206437285411319485e6508d30a42b1e6c4a84385870a33f63d08af0870b33f41c252118f32) (ReplayFast.packedGroup 6 0xbe408087971f810be640785e7078a1f7a10fd22d00de23d417c85df043e2e9c3958c7505263ca210fc06f20d21ea410f88f51356040436f83df0b4614ec23e84b3090a181a17cc6df05f1181e20d90e912ee329c3cc8af1215a1a9a10fd069245a087c90d83c51e71087e3d49069245a01bc2d186df11ea181c17c8c850a7611f425e8045043e26aa642cba71f661caa17cc68f0d1a079c0f7847d1e19087e20d86df00de168c6b3836f00ba017c2f2853b08fa1f2417c92030d1a12cc10f85c30dfa35d430791550fce0b346428974a4671aec640410196662d0459c8ae515122aec0808ca916bd48c65a08b2b16722b948f98a88a0d348b403785a31d0e1bac1b690690f9d2fe65998b4116722aec7408a8923ce230c35d8bf8a45b48b467f522f8a763a42916c06f11ea427a915cad71552262c52d48f58bce23d2914c3ed244f080c39b8c50a4370e6c1cc814302963d0447f4c679c223824041808d18ce3b1290ccf010b8d02460488aa4a4270af43c55211971e09c4136917100ed482e4a88799237548263cb8ad091eb203c47a87dea40747e434684ef00c148063cb8a6498eb07bc63a51f98d220a743464101883604028f5c1ef06194776021848521cd47565998a891576080c80651c7936a27ec51d88a8a38713ec39551bd8446096a8ccc21704b545661018a7697fb2d043f68cad17f91fb656887ed15c90b0e161839e9d032ccc5518ae515123a0455d42bf8f1a1e0c15f82f0a2a717cc5f7510d9826430c3f550e7897612e42788542a1c7291459d50c1a3aa2b3268ecabf14ea2b246688aa683bb077468e90df0fdd424e370836d03192a0e03882f49433173450c85c680df1e9c0374a25883626e44bb8979194e33ac5128a8315bd3f1e37e87d71f8d0e461c88c6a95072cbc5418d238dfe348a82ec32b066629c2821c79f1519403e3f084fd1f0d3496195831897b3108c1cc4a058cba2f6460949b99dba304c86149078d76319a465cadf208629da1eec29f07b901be13b88cb15fe2ba4037919913722922465c27700de1fec80743c39ada3d0213bc27700de2f0c1e14477965a477c63443c399fe09de03787b901560f0c6b883b903ce07bc13b86d910361e8c6b585271e1a052c38c8c290d1a1e0c23b80790eb109de3d1806f07861ee40558d2904ee2bc45768af314f22be435d87a90c3220e68568f9c84ef01bc3fd87b901560f0c6948d7103ce07bc1dc852702961e645998af7164227145a0903f14962ce454489250aea06ac13b86bb08b648345cb8f9c878701bc3fd909e84ef241c609406f80de2ba4465806f15d21ee4055827710724862037c3c304ee01bc8f68f3880df0f0c3dc80ab04ee01bc79c83c50ffe1f743ef8d1b111a47f41498f2911fd01be1e18a051c36349403790671c5a106c30c87e712f233ac3cc8ae51656456459c4a058786281413b87b901560f1481e905c940b0f0c5028f38935726ac59a406f9a4a386c3d4806f21261e645a050938c32208a037c82712ee21ec3cc82e100dd419658c8b1d23e629fa502c7b9015609dc1e28a0502963ca42938e99051e1f74831c7c3060d281613b83c3140a41763d492130f3a3f065928b27165a2a0435d90789dbb106c3f74a058f7202ac1e28edd03d2223478685271d8213e427781490b863f04502503595ce069c537502586da1bac17a4fc19af6192a1e1c7a30785177e02e805b0e550f0e3dc80ab04ee177c36c87a91ec63f0400b81e7134e017485583c3028634141cd8271084601f426990629f833d8c72a8f0c9ec7016c0f789a69e1b2e9c03081430a4d3af618481ef17a2149a72ac7191a4d378e29e84b68bbf1ee4055827710721ea475e8e87206a26ac2ef8aed15aa2bcc53c8af70c321c0435d8e5493572b9c5a08b3b157a2a2c849892d8e621aec5af892d1901177e75e8e870bbe2b6c55883ed13ea26aa2efc61922a225dc43d8ebd0c32404486485df190e378c52d4ebd904e368a4d5cb231ec6298c4d590709acf0dbc6b34e878dc248226f1c5750c32324c3cc8a6c9acf2e9c788830903de02fc03048798dbe21e22efc8271ace177c57291e7207e3a1c4bb887b131629b46d1c6df1a930dbc43c4839a3ca0f146d187a918ee1f542f885f3111a20e447f8f1102963ca43e58c0904da430434a4c77878a3b045fd87210e46050c6828c091d3209c421181990b8d28b634980c70d1d09de9008c77145a1ee40558cff04ee427c7868da30e62106c59d427798ee09dc6a4897719fe378c54c87b901563af45918da30f362c8275ec7e907da1ea45584e399d3609ca6f1c7b9015633fc6f18d4912ee38e475e4f2787d20b5421a4ebd912a2a92743cb41207e3c9a6a4c87b18ee33fc75e875b1a9238e454c8aa50aea18646bb8561019a121436f8fc10d763a1c5384fc18eb6329c7e087a922653f0643d8a990c321b7c2ba8561090a35dc0668e879d0e1ea490d4e8786ee010c2d482df1d0e12ec0e0847d00fa150a7cac7a915793d6e24586a09e6f07e4792c07b05e901be536806f0f52438a784cfc102153af663b8cff1c722a7c7868799154538e63d08c769a9333fc3dc8de3015531de67f87b9015631dc4bb8d4915da35346f18af898ef33fc5788d490e6232ac3dc80ab19fe2bc46a4875b15262b545768de315f21b7c71c86bb14f231dc2b9901106ee)))) (q (q (ReplayFast.packedGroup 6 0x1e8c2f692371c8e3bfc8bf80a70f561ebc86b8fa5190507963d181e508fe43840f2847f2011079607a87a3064a079217bc6cb23f10ae61b8889e83cb46a4726414d81ea1e8c31f814d08fe44e43d584ad047e1ebc0f285c305ee12fc59b8b31167a2ae438086412405079623f8f730bd607bc1e082b912320794840900b002215347bd42f781ea053431f847f095a08fc3d591390b86171c2ac814905ee017c1e0891903ca26ca17bc61d09de0bdc4cbc1e70d250bde8b88ed2847f17b45fd8ec0829b18fc07a87a3029a0bdc829847b174e1e8c58f85ed246e3b048cb914d15c60a4c14e8f0314d61ebc923839906521eb455c80a707be2c144ec88a5047e21ca17bc7a3029a18fc07a90530f4646145358b1f0bda48dc1e28ec11c8e3bfc3d785c315c63bf41498b0522fe029c55c8335114a0e6443983df047f2ddc5c5414d8c7e03d411f847108f62d44392814d1ee615448d390810296078c4cb414d88f62e9c846914d16de09bc0f1839905423c44202814d05ed2d4631f823f08f62e9c07a87a30bda48dc7609197229a0a743d7924716a21eb43d580a713b2320e5a584ae9233105c7c9423f9232401a0a6c23f02992dbe9088ef492331e8c07a863f0f562d2c8c285ed246e391c77f87af1f4a45fc91f463f81ea1e8c48c847f0c7e0c962f6882a83cb01fc23f8b6f23f20794137832492331e8c479d00921c118fe2e38b8f0286246215cc41902923a6a07ac7a30c7623cc23f80f5166e0ae431f918514d6320c7b98b050f5e47e455c86e30d9603645438b3116be080c19c8ef8990711fc25687a3166e156492890dd167a1eac25f87af24061c045988ab90c831b8c6788a87127a329c5af463f8f4603d415c88f30c7e17b4841463f8f4611fc31f855921ba190400a84d31a06420a320c63f249a491215cc7a30c7603d45828b1f19f623cc23f86410c1e105c927917f230a12b47d98a6b037a156405387af1572320c4528ae307720ae41cc48a5834e0cd44524c83990621ca07ac8f308fe18ec30787a301ea3dcc2f6925322fe46143d78f2123f13ece2df85eb1ee6469c90d83c1058615347d9525381ea17b43d1882a9f67190431f8fb3001e3dea5b3c4a705ad03d6479847f0c76183c5a9855901ea167c92784ad24a22d9c86e87af24063c8635886e3227e25644208c218f1e2c1c5368d6515752d9e479924f24a219045a9859f08fe12b40de863f16ce10141dc839918420ae615c87f508a92d9e479924f0f5618ec07a925116a6167c23f8559014e2d9a610c78f12a12d9e3d7878f1f4a2c1c5998a6d15ca3c845b38c211ee1494623f90d6a49f1e8c927882aa48b11fc2ac8b530b3e388c2e58919248a016c2ef84d317aa1a4c00b86e303e1493e479924d8fea3fc2681c7211a05492e3ca8a98a49345dc920d2470e51426e0cf8e3e91e723cc3d1924120a523ce3d1909b21c1137e01188f309bd14462f691b30fb61f7c288829f0e51491e8bb8d5d1ed9426e84d92412011312e5598daf1895340e6818d0f0fc1491602e847b1231490e593873116491126224844b12b949063fa91b2a47f029c257c7bd12c6307c3c884ae8a2311ec27785110b95393672685c6a47b0bac0f4825ca4770794347523997f601843f0829b0d1d2dd61c98b750fc148de4028f5ea017003c138900b073148d61b58f66a4631f6c3ef91b31ceb346c73a4d03900a340a6c0cd810fbd48b6174844f04760a82915cb391512320457246858d0a031a912c8031ebd488e4008dd4a43702f48d3521396521c1c59e48a191422b92905c1a50861469e84083c1051e0e7a8cdc1a714c945e67c5895ca2ab3a8c8735069867e294a7d9c63f0c8200427c5c1bf02d605bc2aa4f758f3e2b72794c0b70aad304686e8554947b304451e4f0186da39ea6e8cdd1227937c62f691b30fbe37446f88558999b203c6664ebf95a21e6c5474e4195862b04553898b14b138e69158ad49bdb13cc2a14d25995634926b8cb9b197935ae03d8c859c720e8263ac7a502311d5e03b80750eae1b547ba4c6d9536312e57f8ab31a62299261bcb09154a2af46988a6e9797047c0224bc398962ba24decb41137a2aea5e0cddf165926f657283ed24611ab63568786887f2b7421f8b1893571ccc3c548f584de0e7a460c2cb0ead222e39986ff0f171bd48bc87e88eab2ba45768ad5112e2aaa396c81100ad181e03f807d175a170a2f2c79f165911166f68b22887f2bfc5968ab307bb186444591a682331e8c08c43858dd60ddc3aa421f90321b9c2d3412580860ddc06541198f4e040603787b902020e140928119103a0da445c8bc2820301bc2d1810107ba3c3c8fa86e50a820da4912862f178210fc10f43dd80de040440e85a308720f746b883b906d235ac7de88b908b20c247a081b917a20e7a1eec06f02022074460909e85f320742d1843918ba488a123d20114d9087e2d1881d0872466c7c592190732050c4c0806107763902080c06f0b46040440c86e50a821f3c3d48247043e2f2c903862f18d9091e17c8633031619da10fc06f0b46040437288190f9e3b642a08247137a18bc3198871043e1b94127920b0f161e34162872d07ba0e62123c6e5103230dc3178633048e1c6c3938445028639f40b6839a85f33afc9098422843f0de408f8e7d0bca16fc780410180de48b483487a9043e) (q (ReplayFast.packedGroup 6 0x1ac48c860f0d8a271c316862f0c661e4c3dd8af915aa2aac5748c7914ba46ec53c821900861e5454981ed06d609624e3c06b123220a4330d1e5216d095e03589190c1e095c57a8b3f15722b8c56787331a1625dc4bc897d195633ac4218c3d105219843168b050ea229ac3d08aa119222a1c6408ee1138d32461b588bc98ef1b3491a4c4995c62ae4194833312ba010c5434c3da3ca418212bc9190c1e01ac85b91e510521984316862f0c6630f4685897712f232ac675879315aa46ec5608ff70d9644b4365873320463204167912703da095a61ec06b208128660a6891900d63434414866118ee42ea48cc06b1fe217b441486631fa63f8c2408e250d0a050c91c414d9ade0534829806b1fc624643318828923317b491848f78f222c9a0a6c14d20a6178c47b91b31b021f7c89e8eff1f0e166c5cd8e2691ef18cc31785e300d63f4c3318dd31c4a39cc65e847108f63e1c30e87e105260a741cc821b2189053682980f580d620a40a6406b81ea31d403548bf866a29aa453c011210921d63668e9690e729dc1a88a5a815f0b740ff80af086901ae07a902722c201aa223c4471541115e0d684568e9f121435886ae8d3b42ac47f406b8f4601aa31dc889211516160a48a188acb161452e858114c501ae3d680f500d6409a276cb3909471ae435143eb905e09a60e5822280d703d40358ddb1add065e0af8c90828f3574902406d83da487c883406b8f5e1eac07a806b015601b47bf8b3680db1eac07a806b01562ae457181470c76065c0368329169a0cd41998aa114d62a1c1e29089016a0c1c0f481df111a13b2036c63b028e1eac03580f501561d6c0cb84ff160a2cc455c8ae3163e291c50389c1168a01b443a88bf120a24bc4a5841716be2a1c6818aa1078a09a41e28731199230f46a18f5b041212440aa809520363ffc6b691a284131cc46258c3d1c7e2db4719876880db13fc3ad80f501562cc45718b05163e2d1449d8d0315420f141048909121a21ec49988671086247c5af8a8700da09a65a581ed133e0c1c053836b114a29aa036c38115c603d457a8b1f140e27043e8806d187a186c0d083eb0bc23772104caa1078a1d6c07a8b3115c62c7c20b806d0d762d2c54381ed133e0c1c053836b14d62f4406c88a51812159443983df0d3a128a036c73107022b8c5238a070b5a08244618ceb1266312c5bf8c3d1eb6218c03688f7114e09a4624420995420f143988ae301ea2bd480f8d0d04122e2c18b8a6b04062a1c1f4c1ed06d60c1a104ca47140e16b41ef83e91e3230247e3886304be052c76088f71892223422d90be832f3634703406b80d61e4c07a819715e501ae3d580f5168a1d3c74287930eb6269451589eb15da2bc45608ad515562d64398891900d6185c104474f81ea1d3c7424c4b85b639423a7c75b0f5603d473a8c4b078a1eac07a8b451da62d5c3de896112c624cc60f87930e9d3776272843505b637723a7c3c515da2bc456a8aab16fe42b40f6874e9cf3050c5fd4d8d8292106490c85f10b8d340e07a906c99f7037442b4b6f806600bc2b289ee88cf1dbc3b686b10dfa1a34347847d03de119a5adcdaf15651d3e4cf8307014e0dac4528a5c8c63107c59b8631164d107e4fc8e79150d051e07a8d8d028e107c67c4467911a45da20fc7ad028e03d4742414781ea051c81344178c363bca151c33716b5051e0a3855d0f5603d4151879301550a8e0a3863b0546105c83042a38f26051e07a8af5028e2b546ed8b42828f1eac31d8467028e0a8c3a788011e420af43c29153083d0a8e07a84670f562bb4151861701ea2bcc57a8b5915822bc44f58a2b134a15745a2873119f6246619b87bd12c225644998b771eb63aba233c0f515ea18ec85b8417878a2dbc48c888c854703d457a8467082e1eac07a8af115ea15745a282a3084e340c3d78ef49a0703d40cb441781ea2bd420b846788ce2b5220bc7ab01ea2bc42ae8b4515ea18ec20b8f2116b22bcc3988cbb091612342138d6f216e340c1e287bd0f5e2d5a790c74f10021ff277cc3a717053bd65748b591582082656a8a2b134a2aac87b83370f7a25645bb8841062e0c6410480df01c212442b04d8d8f560462233c0f508ce2d0a0cbc197216d29ce529897314e5320e6c68adc8feb410c559463b8f461eac31d80f5190602ac76987f51a1a409a769c0f51add3a163c98ae89ceb1e4c5ac4ccf8f262bca641cccf190603d481387f523c9340e51589a5168a25844ac893310822dfc2b18b9719f71ebc5554ccf81ea2d0a641c0f52172312e07a90b696a31f7c73a87da969f115408b8450915726ec22a489f8b3e3a1212bc2190086095a320c6d1115503d607a847f113d03d632084ad01ea227c4d9c7271ff1227e3d180f52446414a320c0f50f46488c41546318d862a12288cc4b15350d260298f6c864b2d345a78aa083c31b8c0f041e58692333c52a414d9fe2144207ac0f50c621e8c72f922520a503d63d1814d03ca0c9407a847f08f62ca444f900081eb1ebc3d18325029a03d40f28acf157219043d1918514d62c7c2f692371c8e3bfc5718b0522fe26ca320c64120a526ce0538424864b1e8c192847f029a079423d9053113f38842f69248864b07940a680f5064a190625687ab028e480c8fc8f730b850c963d1832520a518fe59c8cf116650c960f2918501ea) (ReplayFast.packedGroup 6 0x96c22783230445096603f807b05ca096c039844e84270dc40218d41097612e40d984f11f5a23540304037806e03e40ef821304b1112e1b88f670c660dc4184844b13623d9c17090528c67329479d8d6e8c37039c0d68d5a85a30b441f18e568a33146429286768c2f11fc4f245fb8dbe167469e44a989521a322d2c80d000d110e1998203173a32ca13bc80f0fba1f6c2fd8d5c847f0db42f441078c9e041c59f8829208234343e8809e820f193c2ae80fb04ee17b47188b2d0f3e041c55241db957a2b4c552855d074a0f840ed4107957a2b9c5378335034e0364327855d149e283c8f68b3b047e041c5698c2f12e6231465586170c36307c46e810b1e4e3e6c7e14107a3da2cec53781a7078a31d42f691b30fc2110c26f836d0f9a2a2c7228f9b014e237443b810689bf0c2478880c5053a0182221cc75078a17b43f0833189f216742a9423fa3da0f7c6f58f1918120f1463a8143029617b411f8df116ea1f842e1829314121ca41e184f9060e1f342a942578c9e157458b8d910baa324a10ecbf50ee61f820edcaa5186e29bc65588dd1a5505360a689772082106c5b890b0829b110c653879316be29e204fc09f20a5038626f863e813f23dc05780e1013e111a070c5ed0b863d7c2e380e1097e01ac2b9913d1c8a13ac710914d20b21bf41dd83df135640da04fc14d015e3d7c2f685c70b86038404f879103b62d2c3d8901d130a25dc43d863283b717b42e18791013e171c0ed901d0b4a162c72387b11c8a13ac2388e21164a0594050905900c245944b4829d07be45aa0edc98512ee22043c885a50f790536035903081c301ac41485ed00d6165c7dc8e4519ea13ac710816500fa01fc7c38b7517b102be307806b015e03840a68b3f15722cf459b8733130a25bc4bb8b1f194e076c57a82570d6208745a285830c7a18e45358e070f622cc45af8a8705ca0cc210ec21d15e90cc62ca804306e2439c12d848503f21a9a12bcaf500d62cfc59b860f130a25dc653896f163e2ae410e8573168a160c31c8a6b0f6203a45988b5f18d64774543421d80d62cfc59b860f130a25dc653887b12de2ae43d08aa1079e08745988b5f150e07b47a4421d9572183c03586cb0f62282458291570ac2262c2428a6b0d5e0d9c64887c90439076e0358b3f166e183c4c2897710f62cf44b781db0ae6162c2cf82571609076e2f6806b227a39147f18e25204205945fd414d83b6333c0ed80af01c22ce40a6900483b7038405781db1cbe25bc81341db83b603840578793216e0cc435886c514f219861b28f668663076c03580af01c21e4c57c860f130a25dc44090b706621ef45a2863d0c721ec48dd80e915e23e740fc90ad05ca2f9a198caab06520cec45e8a7883b70384307806b03b62d0455d8b21130a25dc440882b06621ae43628b33151211fc62c433188fe461453685870e9d076e07080af0c1e076c3ca814d151a0cc44c287bb16c225dc43d8fdd0b16167c54a8c8714a90cc60a68a8d0c1e0cc46d889771102390c2b9859f1b2a1ef2198c60f029a2a344c2897711020cc426487bc86630cc419e8a550b3e3f72264c5731fb9076e07080af00d61e54552814d8bda0f3c86b87e11ba638945fd868b061a050c86e40e1815e038459e814d013e35ba0a6c06b167e183c55c84270b5a2c7c0ed814d1add076e59b8733165226144ba893b17423c5c4bc8ceb12ee329c37f8b4b1662408c387876903ae259c5af827b03b614ac22f84c8829b2ca40358b3f166e183c2f6814c84af321c535414d930a25dc43d8ab90f3e2a848cb8a6b0f622c1412b8c8681c3414c330814d1ade23dc2f68b4b0c1e03843c88ab3130a25dc43d88810cce40247f289ed14ca1d3e19e87bc8ccf18cc5594661815e179c40b8c0f2011027e40b85e7013d05366b788f70bda183c035814d0d7e2cb4559898512ee21ec3d88633968e2bfc8048c8707b91696559833d07ba431a0a6d0f30c1e03840a685ed0b4a0cf480487911fca29922d2c14d0bda01ac80487911fca2f044f680f4829b0534223c791156505362f6814d067a1e4480483dda32e299212bc57313b23c7c4ea414d80d61e445e08b4701eb32343f340e180d640da057c60f00d602bc07480e101ea2cfc55c8b3d166e2cc44dc897710f6329c5af8a87029a18b43178e5f160a2bd44c58a6b0b4a010c43886671a1a4794223414d80d620a47f891e5217103d607080f5167201ac3c98af31cbe20a47f840f581c201ac05780e901ea2d0455d8ae516660fb419b89690ae634f481340f581ea1ae40a68e5f0885053603588291fe2110a07ac60f01ea18b43c9814d083626e44bb89791956329c6758e6b1cbe269456a8aab15e22ba41f683371eb61d1c7ff414d80d6397c57c40f580d620a47f8866081c302bc829806b01c218b43db40e181ea35ba057c14d015e2cdc59c8919199d02be307806b015e2d0459e8abb15ca45444bb887b11020384316879315ee20ac88d8c2081c30cdc0358b4107da1ccc62881f90f622c8419b8b4114122c1c853915707ba1d3c3de40af829a183c03589191432095c4e38a07148e2bd459f8ab913262b8c3998d0b12ee25d44bc897d195621ec49d8ceb108630f4414866b0cc6193c3168633160a262c5358c4918a20c6407087a11542324454382dd02be119c05787630a021bd24e3c2570d62))) (q (ReplayFast.packedGroup 6 0x2042a18f7b096e15cc2ce859f0d621b2c3718e07121602340878e0906a228d43de896112b224cc4208fe9004e187c2458d9a97b301e403a807708fe30b48fc87230dbe1a4c70381ef1ea92e76723858b0bfe3dea319c59717d116f672f88ce899b2f8444a42b991021e4c4ab807500f201dc2bd87bd0f1e1ae44928223114d09a62a985bd08d1048e59087a7024506b659081ad0c65048e5ce85a1160e2d0430c864f0572048c17088270dd609762d0804305c20ddc8bc807d00f621c43c08cf304d20972091cabb15ca2d040918e808573030c2ab82b90f4a2ccc1b780c308e211ec4928eb906162e9c0ef8bfc85730dbc0618f3f05723ae418584f702ea13325cec64f0c7f18fc5834b7f97de03140494b758f262d6438b8d6896d723645ef87eb206d2d3e7f5855696373ef42274a7383da1a2c02284bc94a703147634a19879e1c5c40a87dc938f13dc18690ab0aa218124d5c9c7135628642bc8a791b962bc250cca671b96294a4e3ca7b1b962c024d5cc7914e6372c53349a3957a2c2457c8a6f15ce2b4c2bc8972837721c403e8d8f0cde19dc0b781ba8e7f131439f86f4931720742d1843892330d9473d49038c32184455e806b155d23260d2815b086d20be6d6897a8f771cdc6f7476389f22e7a342c68523c51d4e27b86088e9f166473946ad87523be2353cb410c262c5231fc63f14d9199e3cb856314ca0364559465195b62ac45318c2f158d18fe572863f1575192e57e8b070baa2bea322d1b1112d18fe5a0903f236220f2319ca6d15ca2aec57b8b41162a069c2c1861319c2315a30dcc8710f625dc01445d995fe1e7457444e992e62aac0d38973157a2abc3a984ab8ba2338224dcdeb0956437a24ccd83157511be6a98b4088af2abc1f68ad8889b297c57e8c8f15ad112e2558316827704ec84b44499682479c3f343eb907a0fb4692897687632b34564896715950c3e1878ab08647347c86f87e8861f2a3452b8aa91c5e2a9a174d0eb00c10aee06c857d004d0ae62d08f28850307bc030425b92e62af2111c7171ff102b61d886eb068210dc14082db05fe2cec0568af90b3a48744068e9c8433175c69f40978a06194443d85d70ba62e8467881c704f6117c2d78b8310a238fc4778005091e025c67d42119db62bd20facb1d1636336459141b395de2c342e88b18835b176458a8b210ba22bda0cac6351f6d04863ee87db078e303208aceb71e3e014c14840f19d72030c3ec8d5d01df11ec2ad40ed978243ba073c49708e612da059c06117f6349a01cc04306e208648fa82ef1fe620bc03881ad00720a74147829b245a11648dc881501dd00e6021803705de0dc47f9882f042a039c0d6806103ea02cc01c849708e612dc076845708b206540b8812081db1dec67340b386e202cc30d40e780ba017c29e81f508fa1c9c35684b6806f01cc2cf85a901da03c401b80730b3e16a408a82e900c206cc05a80e7049611bc5b18d6e83670dc44d8411580e6167c2d4844b105d03c603985a901df167c8134037806e0dc405f81b31ab503a61b8804307d6096a039c03706e2010c0938b6b04460ae406180b5035a01cc07480ef04220aec078811501e203bc01b82b9035a010c1b8812701861b5c63b82190022211208ac11510e212e487384f1247a0182078c03700860dc409380730186045401b82b900860dc409380b5018601cc07781ad042200ec24b801101e234ec79c42bb8ae212548b240ef81d200dc7db80ef0446010c36b849b097614cc03081e905d220ba077c07f006e0ae40d68371008603bc37587a905c21124226903d237903be039803700860dc409380c3204d03a601b804306e2049c06180e901de363a074c037057206b40218371024e02d45b582e5042213a40218371006e0ae40d6821116d60b9411180e9057508460ef8211001d0aee039804306e200dc09380b5018624943d887b505761b8c7fd42bb9a762112074c2e5002e004407887b10f5a1e9c32480e905763fbc8d042e58c8a01ac3254073861e00dc0218371024e02d4061822301ce092c15c81ad09260044172832300e6268c1c28d6e864700dc15c804306e2049c05a80c30446039c12581ad0926004417283cf169e2044191844b83da35ba191c04306e200dc09380b50186088c073824b057206b4249801105ca0f3c5a7881101da20ba187c04306e200dc09380b50186088c073824b079e2dac187806103d20ba4077882e861f11bc25c84b50dd214cc8c384f30fc1096627d860484470dc405f81b31a81084e59b8b7f1661045637586e3202500de08a80370186155c8cb84f72165043e03580e8806f00dc077c6eb01db1b8c6b740e783be0f3c80d403781ce04541b88043006e01f407780ed035a34ec79d810f002e240a087c11506e200dc0d68d41017e3cec07780e701da010c69d807d10e20aec0f4830500c213cc27a9028806f112c073811506e2010c06180b5017e043c01b90f9042612e42498495147203e41729198806f005c0ef87c91192003c01b84991089084e87c846f1f5a0184174822281cf04541b880430dae08640738a390936084c05a87b30f6203e2073c6d706e2010c63e811501ce06540d680751a82125c05f84bb097213c47d691b700c1086610c82e504b504561b881150b3e16a412c830f079e409a12cc1ed0b52167c6b7422384b2) (q (ReplayFast.packedGroup 6 0x40f48758309017a031474c814f00f606441398f18824f0f1440891f10bda3b04093836d0662137a093c811101e2b6c3ff8ae7101a47c464187a715ae18642ce85ed1d8220443ff8ae7078a44f427c87a509be232c09341299022203c56d87ff15ce296c309812b02521e9c56b412b90221ffc6f08ae6825325dc43d82bb0f522aa2093c359155102361e287dd0fbe2fec39181692156020e0f3852681031bfc57740718dfa1f8201dc33b04060c5201ac73124650066101896112661af43514011801a07c2007cc0d0fc500363d28011001e003401d88e7025238443d48ec50f463f340408083024e006401a8071011a1cdc668902511c900ee01d8e8b001e0044006812b124a203c3d18fcd0102020c0948e110f523b141f687a712be28fc51a802912ee32ac3a88da3121504ae3d18fcd0102020c3d48ec507da003c0068011024e00643e8812b1c120ccc3d2922701190d7e1018c50825704a47088081024e0044007800d006a0db454186e1205504a601d8e8b0252203c90a4129801e0034008812902560bec3d18fcd01020c44704800f001a004409380190f4a023435d8c6682571e8c7e6800f001a004409380190f523b143d2808d0e6e04ac170890a82571e8c7e6808101060fb43d3895f189e34c208bc133033a0f9431180d70c76217a040c7a3010200ec745881d0f4e257c007800d0022049c00c81171f9a04ac62e87cf12160ca41b9835f06d238247628e1101b21e9404682030636230c462893310c21e843af817d12ae16f486841ab82fa1884658412b801e003400886df13fa239a040c03b0b463a2a01dc7a3001e0034008812700323f343ab808d0e6e1e9c3278fcd001a003c00881270eae02344af8619022e00ec01a80810fce1ac44bb90e710f616a43d4890b190e3b12040c7a712be3f3430c87e712ee329c3d3895f1eb61864007800d0022045c45680810fce06ac4bb887b0ac61a8c5cb81298f52251a093c7a7001e0044006803b006a049474586e50252020c3d48ec512be0b941c2859d0f4612e47e68127119e3e2c2108011001e003401a8a390aa23bb4322890a824f0044007800d070a1b9401a803b0b3a12e423f88e7024a3a2c09480830f463f344af81270f523b1462b897710f60aec485812b19110e163d48ec512be003c008800d007600d4092812901063a2c08b8957070a16a44858ecf1f9a01ac51a85d103710e160078011001a255c01d8035024a3a2c372812901061ea4762811709761e9429481190f4628d47e685d11eb2315a093c6e5001e0044006803b006a01c4453857112be049c48585a905c20e143c084ba8ae3003c008800d007600d40928a390f62164c08c85710f461922093c00f002200344538957007600d40928e8b0252020c3d48ec51d9e049a453c00f0022003401d8035024a3a2c372812901061ea476281170b3a1e8c3d384bb1f9a257c29483ed0c32092c48581a71816326a125c6e50f4a09720dcc611192504a63728011001e00340948e1106d2206c3e7824b12a21674848412982522f2490a4129801e00447fe41258b462f6208bc1f10f5207c408b8125024f1e8c7e6411793ba242c08b88a723ea07c2092c00d001e00442b981f1037227744858117114e00ec01a812506de384437284b908fe3f6a092c9dd1216045c45381f1037204942b98011001e003401a8a390f4a04a409380c302d606fc10f8c6693bb045c453800d001e00442b981f10f4e257c01d80350afa2f6474541178eb627740dc81f10ae6003c008800d007600d42fd87c50f461e9c3e190e7215237442fb8e6d1a26193408b867293bb07c40dc8011001e00342fd88e713ba020c4fed0a9049632224eec011001e00340f881b90bf6239c3d2808d0eb6109c4fe8e090f521e8c4ee8ec493fb0044007800d006a1bac54149dda0d63f320dcc1f10ae6003c008800d007600d451c807112ae27744af85750af23a2c4858bd9003227f409491e9033606e43d490250f4a020c76281190f46382416e8a351f9a0ccc31083ed107a369c21a49fd801e003400881f112ae27744af857912160dbc4fe4bd98dca3a924fec7a11c2127763d381f0922b3ea42fb829f121d211629d89fc83e3381c007800d00221e3c3c88793124a43440f88956824b15cc0078011001a00ec01a86b1122a02340928e070d6a1ae45ec4125922a02343588573001e0044006803b006a28e442280190d661aec86888e509721ea423f909312ae049448585790f4e257a422c7a70ae6003c008800d007600d435889dd108a245404688e70d6e23943d485db09761504745895f04ba15f448549dd8ae6003c008800d00761ac401a84bb0a823a2c25c8915147211fc3d1811912ae19242ba857112bd24560078011001a27743d2891493bb00340078011007615cc35887b112be00d44ee8577097200644ab86bf08fe43425ecc8a721a212e425d847f0a82255c2c08e8a93bb003c008800d007600d44ee85410da212ea5cecc5d103a388c1b487ce91af1c5c63741f18c6607c215cc6210e6e33b43f341f1844601e403a807708fe2e744af8e8b17b22f9c02e805f0e4202cc67486930d621b8c36f808d021e38240f88e07146a092c76089dd0c22020c46b834d05721ef44bb89591d762ddc68487af128d2f9e03c807500ee11fc5ce895f00323a2c01d88ad006a) (ReplayFast.packedGroup 6 0x160e2c189d118ea180c06487a91dd5160e17087a713a21c342c18c750c0603242e7901122c6277463a86030192483a4eec9dd1491278668d87dc93bb1e846498a9093a31c342c18ad515da173c17087a90f4e29748088aab19262ba2386cc750e1a2bb457586111a711c3663a860301921e9c8b187a11b2d160e63a860301921c348b18c750c0620446b084fb077e3ec420285830f4e36422c1c70d13a231d430180c91022358427d83bf1f620f7c20283ff0b0625dc3f585e88b07160c43d87a12382321c6218dbc93a31c3463a86030192483c63a8603136f2044170498f87360eec0b48060817702ec03a444988922cca4afc47f03c1255e24b84b388e212ca4a8cf511f7d132626488fe928f1a3c34681ef09020182492c0c50bf21552485cc0d0cde1f6c27a872891ff1ec488045658aca4352473c29d03e50ba61748b0c91cb2cb458c86131619100e20183988d7f100c00843c380f60f0a1cacb3f160a06ac58940778dae1e9403b86611add0ba635f8b1080ef0d9403c84f909de13ec1ca8077079e0ba418342158f222c3203bc07909f213ec1ca8c5906ca01dc10a81df0e4a1b4c177825480ef01e427c84ef00ed0ba60ef807799b601d603a807680f30d946c38fad05d101de03c80770021233e59f8a6b16262ae45678b050c42352c50648cb89f215623a6c74d0e960042456cacb15be2ad46178a66914f1e6c59c485f95562bac5608ae918b632b401447cd818a01823e5c59716a51f1638b820e8f87030c2cd8e6c8f7f00a45db817c8c933dcc8cb461b9b662e4c01d45bd86aa39ec6168ec08a87071c5d0449395ce01ac56c44219ee646921c2c02f00620c6c4ef43598bee1f7a15ac7e7056a1faa0eec57b0cb106f63718bd4824304845fd85fd07921f7a0a8c6211f0904f655e899b155904de1b4881d0f9d049e3988af281ef2bfc56e8bbd159100363d18eb90d2e032407b80c5024e01f40de813d0019049e34b80f7018a04dc02f8eb90a86049c18390eb053a01143ee87bf10e1049e34b80f7018a04dc02f85431dde1f14438400d8d2e03dc0628137017a3ae40648127001a40f402281e3060e0da40ee85ed0aa236440a887c30fb9054634b86fd1f82438c5128d2f02a1077634b87df0fc23a3c3e586fd1b223f048718a251982054634b81dd083625dc4bc8d1d195633ac8e986b30ed104de61680610fc204ae27c8552824f0324824807f0d2e3ae423884930aa630b4093830721d63ef4022844f09722784358852920ee3f043988a45064625e467586ff18c9049e238869701920da41b68eef0972278435887cb0a521f7437e90770e62291466b832281ef3ae40648309061a39142aa85571dde30b430084711ede078c3e5800d22aa01f40a880f681930f14210880f10221ffc40680c90026049c34b85bd026e04ac05e87a70612263c1ac8eef0f961f3402f8557243605148aa807f084504ae2de8421062a0324009880f070a04ac5e885e08b7b0c5406480130842203c2de85e1062a16f4210880f070a0f149108045019204fc0508bfb06123b043e587cd0c0a13cc27b84bc8bc30f141cf852700b61782093c7a7024d178602f82930c0a3b02095c3150192004c210880f078a263c02f805b0c0a491a093c1270f4a2c02093c127025616f60648421078a02f4661830903de1f34616855482570f141c280c9024e004c0958ebd060d04ae3e18420824f108440787ff062a3644064880d070a0f14093813707be04ac5918a6f165a440c2be80bd06120d643e68abd0aaa173c6494315819231d43118b8f197a374c1ca41378192004c1e28c090142351c4c7412b9b2202541c081370f5240440958b0b14c6186c558412b825629845758ecf155d04de00980bd0612263c1b683590f9a017c8d38555025a173c832831514d204dc55b43159a9a25d44be889110860c542da8a7c862b47cc7cd8a64826f15f4649412b805225dc4ba897b10f6224449185610ac604ac6a78af10f662aaa095c5e10ba2293488285b50b66140c09b845f1dee220a064c421101a0e141e285bd1d8204ac18a86490612346c064478195d62bcc5558d4f0e6e06aa324c421062a04ac63a85bd1d8220341e2836d0c92346c47f46499e82346c0f84315862a16f47608723078a04ac210838517a2149c3e18f5c8c7741bc4ba4315878a18ec210412b8b7a3b0421083c502562fec39080c509be267c3e6868b0ab504ae32485bd1d821084406859d0e5210841c284f909ea44f40958045062a1f2c25e47578b3a44f234ec5530aaa13e430e46498b7a3b0421083c500be1f0c26f45bd88420e141e287d50c4626dc2de8c2d051e418a2dec69d039a0a3c2de81730c771f0c18445bd81920184184898f09ee1f2c3464421878a1f7c2de84210c4717b463a45bd878a1f743ef84fb011a004c2b880611d3202847b7457180b605cc4c74421878a1f743ef84fb011a26dc1498c2d00c21a740b981cd131d0e161e2836f1d6e0c1c1848c75017e02d40f8828f00c20e143ee84fb0fbd0e161e2836f061202d41838eb718ea02fc0f881cd051e20443ff87a91a66053c16184230735003603c807700ea00320f8c3c503e10cc61cf82c3025307346ab412790220f1456e812706de3adc8f741279022049c0948ad8862b0f14183830913a23d0406281f19f1e3c62095c3c506da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42dc3c7813b15e60cac1fb8ad5079e160c03b872117f61c8c53c86c50b2625645ef8fed008a1b2c36080b900ea079c3e49057210e42ac0b287df196e110457c8c0921b6310205ccaf315da01dc53c86c50e422fec39185930f7201144ac884121fa02e43458efb0caa0a5457587f3028202bc2e346c188e6125c32ac4b90f6216aa2c9ca791fda164a2c1c0810f7235bc673813b15e602043dc8d6f216e35a41fb8ad50656160a2c9c7b911fe318452e458390ea29e436283cf15da1ee43ee87e1100a13dc57c86cb07d60184446817302d22bac77d861315563fb44d8833b11fe11043de8c0912b22444560449d81720c321fbc3f70f562be21fbc42702762bcc040832b15da1ee46b78d69216e1f94414808d23ca2b0457583e718e625dc4bc897d110233ac42183f70b0629e4366849c8b071b141a682dd1d2a1ef432a8434865702043dc8d6f0d960caa254c7dd0fbe1c8c606432b81021ee46b78d69216e0fac606832b14f221d43908d5d1e56127604090b71ad21ee46b7887500ee2b5439081ed1f4e2aac19b813b15e62be41f68c4112ee32ac78592350f62353a195c0811ad242dc3dc8d6f07d63034195896f15a90fae39191fa865704ec04087b91ade35a485b832b0e4235741b18f2b15f10d8e0408d690dfa2bcc36290b707ee32044a5894912762f7c37b8c390fd2097c8d18ac0865704ec0408d69216e243c7608af9049f2b043f083e715e602041d18db711b22f7c1fb8c38827702043dc8d6f1ad242dc36387170f8a3d8c09d8813181a1f8c1e78d5d18520afa09dc0810f7235bc85b86c71ad21c5c34781e70f8a29e43468f6315da093c56a834d0f561ec43d98af915d22d143aa8aab0c3225dc655887b1e162ed42b080cd03f21214357847301661d3409d8074852b121424e8fe915d1093e04087b91ade42dc50c8d6881032bd43d28af502322bc4040824f15e60a541958a790d761e8c3d387a915f2364441c40a9868a042c084819f01510cae1958363142233fa1b1c24f065620741b488b91f3d0cae40e909f1e720da445c429595ea093c579808114f22bc456a832b15562d7c49b88c7052a1e8c57c432b8f522bd2127c08102322bac578824f100e206c40c8af915aa2bb43098c1312ee32ac3d4829594f22aac8568986849f0204578824f0f522aac8568295213e3ce436c87cf0f460ca41b48af91702314c56a4295849e1ea41958295065b0da47874295849e1ea4195808115e242b455587a715d229e408c8aeb19fe2a4c36c8717065a48743d18f451ac22f0c86d829486572b543d38ae9049e020408c8aeb15e22aac1958cff15261b6490e87a31cba0fb414accad05290cae56a808114f22aac1998af1215a1e9c574811915d6032456090f71a0e32ac4bb87a3052b2be45c086210fe1093e040811915d62bc42d185a90b262bb43d48a5d109229e2040c11915d62bc41278f3919fe0db406487a915560204373880d0f461f3c57c8b810f4e436c6128ae91b222bb43f8897710f634b2040c7a915e204643d18af9010215cc3d385a90f0102061278cff0102025e1b6829481032bc45778af30d6602040938f3919fe0324560811915d6269451589eb0ffe204440789dd15f22b5488f8aed1f3a408c1f386c112ee25d416a8391112224ec5d080971869093e3d486e11d0e427c1958717101a093c177837309523c3a127ce87213e0cac40682e10f4e1c5c55586e102322bac56a83630b46150445c878d049e06ea1b1ca5d15d2203457690110c220d8c4b98af91582160c637432b9d0e2a4c84f8aab02322bac4bf8ad50656217c1bb87a707d60b8242fce87213e2a4c4bf8ad50656268c3d3901086572aac19586e1101e27f409085a707da217a4d1ce87213e25fc56a8a931556046457589a306ee21e43d383eb81961ffc4ee80cd07d62be24d1ce87213e25fc5768aab15aa04645758a5d1a7218441b18c9312e62be42e789d1158125fe578811906e6204450887a30f4e21e48088af90f031e04574485f95561e9c3d28d4f0232217a424d0ad15560ce45558a5d15d22f0c65082ba85e70dbc7d742bd88a6116415e82f28e1b18444b946c199ae30e22f4cad514f20b744d28a2b155642b487b8d09066625fc4618cab074e0ea460288dd170608d47cd884886271b7c05942578afa095a0edc1db14222c8a0edc7fb162e18442ba881100da1ea454587a5157a36fc59a8b3b16be24d443091d906ea21e20e0c4f70aad041e06081750aa902b616e86c1046101b6375806d154a27f40e08af90f4e1ea42ce921d101a204418987a5015a010c8bc807d0e1a45542a940ad83822be42ce86eb0f4a01b4552921d10222b9c4068b3b0f522af43d38b0913fa2c8c537857d015a041c0ed431380da0242056cb23034e2c2406c857d0656283c4e48b171b220aec6498905121a21ec2eb8313118e210c48f82b11cde02b48be41c18a8a17a4036c6eb06da01b43e7859d15f23a1c518406d8f4e203c406806d15f21e943d4859d0bf62cd400687d9182a3572036c80f0f4e15140368d910f4a01ba036c7a70a8a204406486eb0f4a07044d1806d1461070602187a9212628c2065c5a900861bac06582df002a070403e849f21cd27f640785a32439277640787ff15da184c57c49d18ffe3e0a0c8c39f07320644211470d9bda21c2301c7371335) (q (ReplayFast.packedGroup 6 0x2ae05c80070f2602ac59880070f261c5c50c81ef0d121d5459f81ed150e2b8c61282090f662ae44c98127111a45dc27887b1111e170c3a68a090275049e19980070f262c7c50389c1148e2c4c108861318ae25dc4ba8cab11223df45da83190b6616d40ff817f0136131c26288308157001c3c98717143202e40f786890eaa2cfc0f68a8715c630940f381d30d2e049c0e4888d0f6a3b0405541c9800e1e4c39e8b1f140e2704523879d0f322c4c1088613182625d444488910b6616d426084c7098a04b42f08acf07ce30d409a81330712101c1d381c907ed08262758465065e135a09dc2f10f0d049e59f8ae31572264c1018333184d02e638b86db0d1d001e04087b91ade001c05c86db15e502e605c80810f72001c0878aeb216e35a410483c5158204ec57c83cf15aa0f9c1d1812715da184c71b897d108635bc6db86e314f108260938aed010204ec57c80b90f72001c0878aeb0c261ac45788d6f1ad242dc1048af30e6e1f9c4bb8975194e2244351824f10520d8c5608d29215a102409691cb0b9e16d21b1c0810f72082409d8127216e35a46b78007049e20a421380b915e21ac457c8af30e6e2bb40878aeb0c261f9c4bb8ca70d461a844ba893b112222243c78795134a28ac4f58e2b0e6e3b241958363052b2e0c1fa885511a60edc1c5813305290d8e26284890df616ec0e38b7c86571c1413186f6852b213442a828d10b2234c13283b70711083676486a10b6a16cc61a8133026a14242638294841302043dc80070db635ba09dc00701021ee46b78d69216e0824127880101021ee40038d6f0dc6020485b8d690f7235bc05c8007024e082409d8ad515e6043c5788a790f5e2aac85682dd041a1f84195860508fa1a4c57982dd0d62074c3c0432b81020cec00386b101722bc46b490b7215605a40e9823111362ddc6848b8915820f7c604420d8e422fec343820c849f1f743ef8bfb0d0e42aa09dc8050fba1c845fd868702750826040812715da35a485b83cf1aba136c3dc8d6f078a2b0400386b101722bc437186db15e61ebc2f4412781021ee46b78d69216e049c0a6c24f07aa0f5c5fd86c0824f02e404087b9000e2bc46b78d69216e2be45c0812707460f141e78ac115aa0f9c3f4897d10861b8c36d8a791b6e2bca093caf9000e02043dc8d6f1ad242dc093800f15aa05348838a7904121c5c1b14209810235a43ee8081216e001c6b487b91ade049c0078ad5029a0c34183835717a202e45788af910262bcc1ab832906421ed41cd90af15820f9c4b4414d95f2020485b8d6901722bc45c086b10f7235bc0e981ed0d0e07bc3448a79181a0d3476087e31582204c1f38c3915e60e444bb897912d20b74242800319d615cc3b782370a5200f425a400f902e0d4c183868703de003a093c0811ad202e45788b8115f21ee46b7896f15562b541f680810f7235bc5ab800701722bc462886e32159001e05c8af101021ee46b78d69216e2694515814d15aa001c37e87170e422dd40938d5d0412093c57c836314f207b47d38f0315562d5c1b58a5d188e0fb4628897707221e2c655845f0a120c641fd80d11721093e40184a8841302043dc8d6f1ad2001c38b80b915e2049c5ba814d15aa093c1958ac10b060f7c20a820915560a8c8568b948b0702046b490b70f7235bc1958ac1011a053456a80070e2e2bcc3908d5d01722bc409387230dfa3f1c1cd893b0c3a252c4cf92330b050cae127814d06561ebc87b4647817e191a195caed029a2b5404087b91ade35a4003871715e642dc3908d5d17f61bf405c8af1041229e41a680351076253452e8cab017e191c8c64209849e01ac5758aed029a2b5404087b91ade35a4003871715e62fec0aa90b70e42357405c8b750dfa2bc44d28a2b13d607b47d38f0315562d5c1b58a5d0aca1ef44ad896112b224ec675893316ee1cfc7828208849f02046b490b70f7235bc00387211aba1c5c579814d15aa02e45788af910520d8c0468a79158207b47d383e71e062d5c4b4836b0ac9001e0a68007010235a485b87b91ade3a5c1f58755049e1a3c0f3868d01022be43dc8d6f1ad242dc19587c588fa45da127c813181a0afc3f1853f1ab9001e04090b70f7235bc74b8a790d1a35a41f5814d0f8a2be456a80811ad242dc3dc800710523034760824e8f8b020485b87b91ade3a5c53c868f03a605343d78ad515e60b7404080b915e21af45558781824e110a3aacc7118de20046ae84f709e61a540f682be8d833034487465585ba110a05ac0b50c8f0d5c1844593938e1f822c1c1ed14f10fde0988b7d00a2131c4a287150f150cae57680b915e21cf456a80810fca35a485b878f0f221ee44d28a2b13d6173c4468aeb0c261f9c4ba8889112224ec2d985b5098204b42f08ac107ce38ac61a83890dee0e8c1d387dd00a220a44a2875b0e290a5637b870520e9053604087b91ade42dc6b480b915e2053450c8af3079e1f744028af90e6e2d643f0896f15da0fac74b868d111a29e427b8aeb1fda184c52e85650fce0d44646414d810235a43dc8d6f12de020485b8d690f7235bc39187211fda297405c8af10e2e049c5798b7517f61bf42b2813b03da1a2c53c83510f7a25844ac8baf008a33242428ceb0c8e1da209dcaf3079e415c843830721562aac0b28365196e05344c48056817302043dc8d6f1ad2) (ReplayFast.packedGroup 6 0x53459f8733140e27045238c390f1625d43828703112224ec37d826503ee16ec2dc86270c4a006a0fbc04f000e1e4c05587a11542409c6b7814d167e1ccc49d86fb04ca099c50389c1148e04cc0988b7d109a118442c848709122c140d9c7b11661025e02780070f2602d458980971ade06cc0fb400f829a2cfc1f383f315c62ae41e7800e836706cc02780070f26409c04b8c0d0f422a8402e91768367013c003879301561e8455090271ade053459f87330dfa2fec345809d12ea30e406dc96f15c502760aa804f000e1e4c26084c5098e02ac3d08aa1204e35bc0a68b3f0e66281c4e08a47112224ec19586f7109a099c132882d16fa216431385b50a8e027406780db14d62ae405f90a2816b013c8138097181a02ac00387930f422a846b7814d167e1ccc32789c1148e47944b78ae3187225dc4ba8979195624ec675832b016a1bf45fd87d70d161bd40aa84bf03662a1c16e8467040f13742808e668367001c3c9804f204e448c5828d6f12de2b8c3d08aa1029a2cfc8838ab90ea2324453540b5800e1e4c02787a11542409c6b78097181a1f1204bc04f000e1e4c3d08aa1204e35bc1ea87230fc2173c00387930f42013c55090271ade0fac1ea81ef08d602ac0a68b3f0e6625bc5718c3912ee240465586e3150e1b2c8b98b87061a02d43da80a722021522027c04f1e72025c40781b2812f02ac02780070f3a09843d18cff0eb606cc3d485a30f4a025c7e041b38f4a013c003879d163202ac3ad87a3178233fc79c80c91592098456e8b2d187225d449d832b112225dc653897d219e28ec4fd89b5164a046458688e503663b241278e2b186a16d442684c7098a083437b813316fa21643b28207056d09663ef82590fb911961eb89e084c3013c67f8f3910220da4055875b1f3d04e61c583891bea04e44418885000a098441a43f7905e38da027c7a7009d0c7e54a8d970c3201ac552412181b20ce46438ca11b41013e00387a1009e2a541fb8a550af2427c055875b08ca1ea4546831f02422a3c3d18aa517ee0fcc61d860f0c42333454b431f800e1e840278a9507ee29543d48a8d01b202ac54c831f0f462a9218fc31f1a99119600387a1009e2a541fb8a550af2427c055875b1022203c3ff8a9115322a940d38ecf0c322a343d981191be62a5c25587e687ef013c84f80070f420fdc53886e109d22a6417087ff154a1e9423244e9901e169a232c0070f422a5408c8a9701561d6c6f98377213e193c2ba81ab019a26dc06543f7800e1e8402783f7082b1ea454643f7800e1e840278a95009e001c3d087a3154a1e9411280ab000e1e8454e86bb000e1e8408c8a97153a0c44055875b1be6188466f9132809f02ac3ad80070f32013c7438a890f4e1e9490687a3160e2ccc08c907b23ce1aec58a8f5713350d8e43d8cfc865f02fc706404f8f4e013a189c659123e24746538891127638ac10642f39dd216d2127c5d10c26444c104cee90b65013e3d4804e83b71b7c0ed404f8dbe013c0edc3eb06260f5c179404f8f4a076c12780ab0192049c808804f065e18643f2849b009a25dc43d8e411c7204642748a571d0e0822197c7e509361d6c3288cab12ee1e94838404f849e049c80881db0fca0324055875b0ff63644027844514c62ac456383f31875013e3f28d91084e4044055875b000e1e643c987a11a1625dc4ba897b10f62224448893b12462dbc6bb8e411c0643ec02789e91c56293429587a508360cac14a424f83b61f9409380c90156001c3cc87a113de28bc4d48afd15862ab4127842710221fec7348d910ba2261439982f192ea2224448893b1c5616cc1958ec9098a0a52127c0c91586076c1f980ab024e2bf452f90110fca1d6c0038ad7049e04648388d9115f625ec2e889230899093e0648ac307e61b2419a81a70e663104628897d03f2210c7cd843514f60b3c1b68be483b7076c3d18b0883b71e94055875b000e1ea43d180c903b63a1c871420993ea26aa093c80f04ee12a41eb8bfa8157001c3ce87990f261e840558b37153e2c9c59c80c9159a049c58e8a3f101e05345888b3b0f4e2c0c31086df240e1ea45348ab70af225cc4b78ae0824f001c0558793166e049c63a8b110c2604ee3d18b3a824f001c0558793166e1e9405580070f262cdc3d08a9f0f322ce409387a316760324566813b10f625dc3d48edd07e62ada09dc64f0f4e1ea46ce41278156001c3cc8b390f422a7c3c98b3701922b343ce8b27024e20443ff8ae1167638dc4bb8cab0f521e9474390c0824f001c3d080ab153e1e4c59b836f0f3a21e459340ab800e1e743c980ab16523ce467f91ed101a049c58c86e50f4e17646cc813b1a92299209dc79d0f262ca43d48ab301922b248f68b0d057621ec3d187a512ee2cb48e48ca2824f3ce46128cfe8157001c3cc879301562cf484f87a50db2049c40c87a7117215042d1920706d23bbc0dd4127800e1e6484f8793167a1e9408c8b1516662c8409390c902761e9c8fa8e87160e29b454481c981b20aec19c8203140104ee00387990f262cf43d1813a835b036450082ba8277001c3cc8ae5024e4324590909f0f262cf43d28119162a2ccc36c907b035a315c4bb8e87195639546b387ec824f001c3cc87930f522cf2055c0070f261e840558aa1017320346df40ab8e2e02ac36c85a50d1902ae05587171afd))) (q (ReplayFast.packedGroup 6 0x2a8404e800f01561d6c6b79027017e0844571801b163e281c4e09107061a0c1c54380a706520d5c16e8a6b0aca2f440d3820d159e05ec7cd843705a20f941d383a91c7e141c32f846b1242081c67586fd1e0e1dc20bdc0070f26013c055875b1ade409c3d08aa1001e027400d830d060e0d5c5e8820d159e159405380bf04222374480854908d605ec6e48b30841b0234155882882f7013c6b7801b000e1e4c3d08aa1204e081c5fd86910d62055437e8ae3001e2c7c04e830706ae29ac0d385650156441c54382dd06521d6c05f82111626281c4e08731006a05ec62a894d12a618541d38ca712463fd470f4207809e001c3c98d6f204e006c3d08aa1001e057c055417b81561cc402780070f262b8c0078b1f14d6069c2b2875b1ade409c3d08aa1017e08445898a071382291c189409d81561d6c0278d6f204e001c3c987a11542003c05f801b013a2fec0bd81f78b261a4a0bdc0070f26013c3d08aa1204e35746b7801b013a2fec23e869282bf1d6c05f86930b2611f46ae409d809e001c3c98ab9001e02ac3ad8d6f204e1e8455080bf04222c4c571801b163e0f5c04e815f14d615940dc8b050f5a42ac41487de82bf0dac28740bf80d620a48f2409d809e001c3c987a11542006c81383d7093a02741bf8bfe813b0f5c05f830c803702743d5809d0f5e001c3c9804f0f422a846b781ed150e02ac59886bb02be003c04e806b04222c4c813801b159e2c7c50389c1148e2ae4659892f126e224449d88c722e62b8c1e788050fba1bf45fd832b1d921cfc37b81551706099461a861516d9057e003804f0f26027405580db8e6202d63d58b30813b013c003879301562cfc399804f000e1e4c59f801b159e02740038793009e2cfc0078b1f140e270452387a11542409c6b780ab0eb62b8c41483e7187247944ba8b1304222224448893b0c2630d437b8cc70711027602780070f26003c00d8acf0f422a846b781ed150e07bc8138427079e0164589888d0fc21c847f68a6b013a40643da87b115722cc41f9833906bd0276027800f000e1e4c3d08aa11ade07bc81383cf0036109c02c8b13111a1f843908fed0aca29ac5fd81550dfa02ac58f8acf140e27045238799130a25dc4ba897b10f6222449d892306561bd437b84bf04ca020c2ee8dc1106a23441db809d07ea26fa04ec4bf009e003c2b28d6f0d0e001c3c987a1154207bc813888d01561d6c27f8509230e158453991431609020e32c909b0cad0166055804f000e1e4c0078b1f159e281c4e08a470f321e842e8861305e21f9a00dc04f1ade001c3c987a11542079c0f7800f163e409c055875b011a0f1400d87211d323c3430e812d16260844184805910522cfc22086130e663f1c2da88651281016602780070f26409c6b787a1154202340f68a8703a602ac4028ae305ba1eac3d78b3115721cc435d84428037013c003879303a61e845508d6f03da07bc813808d0156003c00d8ae30eb620a454382dd00b23b040b4806109ee1a3435887ab0f5e2cc455c8731088501660279027000e1e4c3d08aa11ade07bc1e280828037001c3c9804f1ade409c3d08aa1011a07bc1e281e7100a2cfc293804f000e1e4c0078b1f204e1e845508ec1111a2c4c30985cf015604b42da88911cc9003e02780070f26409c3d08aa11ade003c567808d102e2b8c1e280ab029a2cfc39989c1148e1e6400d8ec10bce3034589827903de0fac18383290dc62a1c16e805912ea25f449d88431d920274217815f076902761e2830d07be264c60480a1170d016600387930f42013c5509027001e2b3c6b7801b1d82179c589808d102e053459f80ab188200ac6ff89928037013c81380070f261e845508d6f001e2b3c1e280ab029a2cfc39986fd0e421c8c00d868b061a1874604839f07be097c31d8c408037013c81380070f261e845508d6f001e2b3c0468bfb102e053459f80ab003624fc4bc8c4107be264c6048143162600ac6ff401b809e409c6b78bfb02aa001c3c987a11542003c567808d0faa1c8c39086fd102e2b8c1e280ab029a2cfc39989c1148e1e647e386f707be097c6208d05073e25f458991cb0c3a210c7648691061207b41948a8705ba10bc13f83b4801f006c05580070f26013c3d08aa1204e35bc0a68b3f0e66193c02c868d0d261ac400781ed03de2a1c6068c4112ea25e44be8889127633ac421832b013a2b8c640870318f602ac16e80070f26013c4e08a47071610bc219834b02ae05ec427409d879e025e40b87e280b3013c00387930f422a848138d6f029a2cfc37e8bfb02aa01640f68a87012e0f7c1f383f315c62ae440b81b71805025e05580070f26013c3d08aa1204e35bc0a68b3f0e66193c4e08a4718821e2c4ba8979111224ec675832b012e0b74103876c812f013c00387930f422a848138d6f029a2cfc50389c1148e1e64571881717462c4c26284c10529016602790271ade1bf400d80ab000e1e4c3d08aa1029a2cfc39986910d62003c02c8c59150e31044bc8ceb1902036a02cc0070f26013c6b790270f422a84007814d167e2cc402c8b13009e409c6b78bfb0dfa02ac00387930f422a840a68b3f0e662f3c3c5809d12e9006e0038793009e35bc81387a11542006c0a68b3f07ce036a00dc097009e001c3c980b51626409c2358d6f01b602ac0038793009e1e8455090271ade) (q (ReplayFast.packedGroup 6 0x16962a280068b2730ac38b8b9f1bae1f8c0f58c0c8b230fc468c45838b1634f22bad12120e909768fa825c8acb01bc7cf43138afa0c4a125c21f0495095e322825688970c4422544258d7a186a0a7c57d114905160a28d6a820315f421240bd80d6040203ac0bd00e904fe09f8074828b051403a40b7816e01d20a5c14b00e902860508074812b025403a4015802a053a009c013029d152606085f908fe156a2a3cb151642184458344498d4e112228dc7e7223e4262039c07314d1144618a8a8c8a1f2c8457281a714d906e62be81b88a0f27d452d8a7706722aa227bc1e703a105060a0807489e31abc3db44e98aa247ac7b944538b3e34f20cac59103290a3e5fd8ce883e305cc61685ed017a0a3c0f84451879e303c3ee817323fa2fec14e84fb17e63da4302416f89f6114c228816f053201820c6c55d0c9e18440c6903889570f3c03b87dc893b32dc27d87dc890f13947024467818632dc1b382911ec230b222cc60117f506360358b108223030c8514073831a01cc58887a5023217ec59391ff06ea192406183cb061101ce0c6837500e6116443c811088b3063422c8073891206342d487a316761e9c58186210f522adc3d28b2f153e01cc5428203164e1adc819418d831a1ea455b418d890e1bac02183770f4a0c44233818d0bf6417a233d0f108cd121e3d18487091317ec00344878f522cec54287a5165e2adc5708b270836334223bc9750fd5119e59c8477153e119c00344778b52076c23b80f122b911de0ed836f0b5204548ae44678bf60442230c0c10ab5116640888a6882b23a447588a310b201445d286151c550fd67b985530aaa389423d861c868b030c76641238f521a5c08c80a3068a01ac8e480bf0f2e048a1f5c0a30dce001c2cc88190f9e001c1bb836d0e9e478c2f191ac868b16742ed42df86da16840618f1f211242f418540a38dd602fc051836d208d028e05f9047000e028c2ce87ce81470d1403580bf000e028c413903d0f820c2403c80bd0bd6039403a40a3868a001c2cc874f23c6178c3e787a91c42389405080a321d640f4786847500e9028e00387a723c6178c71280a30e9e166471183eb0b8619ac16f43eb99ea144c021851a868b02fc8238007068a478c3a78e21070711ec5d34345817e411c1a280bf00d61e9470d83a31c5a001c1b687a7142a1e5c8e48b2508ee25d44b6893b0b3a1bac3e986f50f9e173c25f8827077230421a2c0bf00d61e947168b4116562ce459986b3068a074c823836d0f4e40fc3758f9d1442408a1a2c0bf0f4a01ac00385450b5a1e9c070cb3916562ccc3598b411c3638b450a8d4d12ee25d44948ca712761a0c3a380e0862b2a441f68aa4837f2ac44818aac83171164228818b1375044e02e8d1b22ed02fe05f800681f305c414d830507b102fe05f87571c42373a05fc7570bda1cb405f8315152238940a183831ee902fe03780bf062a2a7c07c81118f3e2c9a07cc5ed01f216842a98e4501820e0a07cc315068a1f042f691ae817f16741f58345101e17b4396831500de01ac2a98e451c4a050c0a581491c4606fc1c187a5017e03e43d482df0f3e3f0207cce45062a17b42a98e251c4604440898345101e05243968143037e1ea43d3895c817f2a6c05f8a710f4e03e21f5c3150bda01ac552859d0aa638940a183830bc903e616f87a901f10e0e2408bfb1f110d163118c751ba21f7c2d08f871ae237c2189c65d1996321a163cf83185a1c8c7684221858e0882187c73718a50bc634b8a9114e22a946f983ed06bd0ade15b8a5b20d2295215bc2b7068a0d0453b42b795220d2c53842978c26304a14ac4c51f0101be372806e84b72b4c537825b15cd09865388a95151a2a3c0908a54849f0fcc5c5420780fa01ec3ac406f80de203410387df192a373400340a5814a01d2108c59d000d083654a8a991b2e2a444b98a54840f01bc38f8c2d000d05d61f98cdc80df20343ed806f0bfe001a037c80d0fb61f740ba80611aba2e7c7c382970f1a150403740b99cfe2c32037c80d0f0a1cbc3d487a309361e9c3d280b900de18146c8859d0f9e0ca404887f112ee25f46558843040e092c288830f0f3e295454887511529081e87f87f5171229c43cf8a8082f71e7c559406f8f4a20346ea806e82bf0f144cf839f014205940f840bf8f221e7c55091f307da1052055c6db1ca902763838a8080b313ec029898e809f17dc4e1401b87c60f941d38fc4801f0b740d38731006a31544a589551276210c37b83831f35001e00387a10f26013c8138aa10036003c1e79055009e409c00d8d6f00b21c84349804f1ade11f402cc04f204e001c3c987a11542003c1e7801b1ade421c183836717a202fc00780070f261e840278aa10036421c81383cf060e0d9c5e88d6f00b21bf45fd90ab013901660279027000e1e4c3d08aa1001e0f3c76f815f001e109c00387930f42013c55090271ade02ac59f873300b22c4c82c80c70fe5057e027801b1ade1a3c0038793009e35bc81387a11542006c00783cf0dfa1c845fd872320ae1274348847300ea1f2484390ab1fda2f4404e80bf9312023204ec0ab009e001c3c987a11542409c0078cb7167e1ccc55c84270eb61e64567805907e62c4c3c580af2325003e02780070f2635bc81387a1154202ac007801b013a0f5c5fd815e813b001c3c987a1009e) (ReplayFast.packedGroup 6 0x2d42036c06d0b4a2be42aec5f7101e47841ac827709f2357216fc5a50bf62be2036c5a515f217ec2d2906715f21e9416f855d00da2a2a2aecb350276157440883750bf61594817455d96762b9c3a386ff0cca3e5216fcaf90f4a2cd416f87a716110b7e05f806d008a2c5c591855d0c22167416f8aa5019217943d483cf0bf600322f2cb230f52096a16fc2df0bc91d3606b80d310611d1e2fd8b2c84b729bc2be825a8dc31484357413b8f4a04ec31587a30dc104ee315813a8e7f033409680a48c571e9420d45918b222edc315472d80e62c4458e8b03153e2adc90b82ba8e2330b4029829903151c1e7e888e08dc31cc459a46d996661cc459c46cda3ce2cca222cab1164611145b846c98e663c5a216c30b03de10b418446c18f1e1e443ca8ae515ba144454844938c22186424946a79262180a16fc47f0dbe167416f45118a22083661683d504191446288862397f615e606283d71d8d14466ec847f23ad083661681ef041a0c321afc4790d25083661681ef0c022fec2a8869283ef0b1c1068c2d0bda1f540f781f6841b3b045298bfa80ab017c390805482fb188c2bc8aa314e205f45508511153a1af45488a8d000e40241af8aa5041a32cc49b8933118e25846848a8f058e200c160904a841b2a8c5508a2910021c5c1638f91151e0b043d6820c86bf14445468a9120ba0d7c53846238a222a34548905d14e201ac552835f9c9e0d7a2bcc17d04e914462bc817d1542295454687b1152a15fc06c87ab154a14443df461b8d8a385c38b8a9e8af305f45508a55151a2a4454b806b154a186c3228a990f221e4c54d8e5f152505f63d28a55151a2a4482e8a71153a188c1018a9302322a5c3d38a9501b215e43d18aa50a2246440be462394e22a3454e8203008a2954548905d0bf62a6c35b87a30f4e2a942888a9501b2191418e8a99118624cc35286a3090a04946f9435f94aa1f942888a8d06be2a743f4897719562e2c30dc7b1152918165c98b8885e31f945488a9d151a417417845e9904625dc655831b06320fb48ac90c2836306c4008451b80de411a24ccc8108df33544cd421f903216643e7409d8fa21e3c909809d0a361c1c10f409d8fa21e3c90987a70fa21e3c9098be30f4617a440c861b013a451423784990c0917a63e8878f24262f8c3d1846f01f602748a286a70dfa1e9c2f486050c3612663d48645093117a637285410b461e343e78cb503750d161b583448967125425945dd86ae3ada125c0c723c502763608e0f0fa21e3c90985e904962f8c31186a723ea1e8c2ce87a70f52146c23785db0c0a126404e85dd01b2080c18d8cab0f3e25dc8e487e68d8317a43e8878f24262f8c1b4859d1e1d17a63cc85e884971f443c792130d82092c30d46c18fa21e3c90986c908de186436046c98fa21e3c3d192128d831e9c30246238d4e188a125c70704951a9e3e8878f0f4a484a347c6e90f0d19ae31e8639002118ee3c28d350eb1188e3838b2485f332b443f424b8f4a001c10f8be30b32176c022881b0dfa1e9c3728541024a0be42918782843f1ee43e89213043e0dbc7bc421f8fa2484c0038be30fa216843d287a90f4611bc1258819043e47d43e786b120f1092e3d3860517c61e943d191c90fa211bc3d485a10c3631a44bb8cab0c46176c12546238fa212645928be30bba02741018f0f176a2b7230dc707163118163838afe8bd31c1c57745dd9c5a17742f491f520a517a63028a890bd22b92302c09d0e0e2b742f4c34d0666484c3d484988bbb177424c86050a3617a404e46058bba12645448a6d0bd30d443d492128bbb1774544833914d9177604e83390a371c1c53245158cae19642738b8487631b3408742f58b36156a170c62707e21faa065c7a50196001a16fc4bd097214540edd18717a9032e2fd87a31592032c03792088197425456880cb017e2b12065cacb212a2b445698acd0e6e2b2435982df0ae6076c563861301961f9c40887a912ee329c17a40cb95a62b2c84a8ad105be15cc0ed8ac7159a1cdc56486b30a3625e467583b101960b821d8cac714b215f43d38ac285c31bfc3fb41db83b617dc4078e6d0aa61f7c3ed8171053e3eaa16fcad3159642545688acd0e6e0b7c56383b105c21ea43d38aa7158629040d542e195961ea41708d1c87632b241d890ec8bb3203c2fb85990aa61f7c3b187da8763203c8fb42df95a62b2c84a8ad1159a1cdc56486b303b6184c3f38977194e0b7c408859d0f520bd621c8f1485bf2b4c3098acb159a1cdc3f3897719562afc16f8a590f4e2b0c3a887a9154d0b7e5648acd159642545688ad30c261cdc3f38977194e25e4675897b12460b7c2eb8abf0d661c3c43d899d1446278c0658a751a3a1fdc16e91671ca61ed4388876f158638fc42880271eb6357a16fcabf15962b4c39b86b30e1e267451189e30cb2195c0d381a5034214ac52c8bab01961dac53a871122ce38fa0edc5a51581032e56982e1158e0b7c562806f0a3625dc43d82f50bf6076c06542f595962b4c16f8ac505c22b1c037851b12ee329c5668ac907621d7c24281f90f4e0b841bb80430b521bac25c915500fe0bd2170c5d915a2203c17045d98fa2001c2ec8ad085bf0b7c05f8ebe8bb317ec84a42df85be046228dc6130a35032e560864f0f4e0ddc3d18ac301963d3c56945b990061f6c2d3c5f7000d)))) (q (q (ReplayFast.packedGroup 6 0x176c1ae86bd0112021411a8de50406074c50f85a3144e19342f283c511b2288c5ef80088c9b018c032804900ce011c02585db06ba0224042866f148e1af411a8203143e37940e98087060e0c341ab80a71426161c61187bc8b470f3c82a425d8cde291c3328a4f04ba290c2d18a4b10023e8400345a38cde193212ec66f148e17a43378a470092012c031806500ce011c527867704ba05342d146778c92286a12eca4f0cde291c51b8677144e1994402866f148e018c032804900ce011c02585db06ba1af4044808b196e0f3c12e85cf0fba463c37e894e8cef19bc523806300ca012403380470096176c1ae86bd011202141a6864914361d2411a86c70ced1d263378a47069a018c032804900ce011c02585db06ba1af40458c050006237c4a685e50f2233940038a3b0dfa08343f046c7943619bc523834d00c601940248067008e012c2ed835d0d7a02240458de503a61d242f286c711bd1d2651b866f148e0d3403180650092019c023804b0bb60d7435e808b060e0d5c3988a131d2a161c5eb46498cde1922363cceb17d919be3638a4b00de04ec3638a4b00c601940248067008e012c2ed835d00de19bc52147478c2636c2337c6bb1cd625346538cb30cdd1b1e00386998f2e19e62fd8a3a8cef080c50f466f8f52287a332c795143519363c78a468bb70124025806300ca019c02385db238e1e943c88a468bb71e9452387ab0f661ec45278a1f145e0cec2ed8a371fce19322edc087011615ec30c865d123e22042ed85e88c9b1e4c51546498f2a291a315c47f000d182e3d28a468bd31e3c52545e587460f3c88c8a268bb71ef436280070446290a2d1c791238d09de7d685f501dd09762c085870af628ac5098253145d095e2bf85771456030c509422f86ca08ba08fc597182d02460308f51182901b612b85a30122047c0364091812201b211fcf5100c211ec8f0411f84ae047c40c823e8123095c2cc811f10321b9c04887ce84af01b4003811f0dce095c3d287a70f520972083c557020e1d4a12bc11f0422176c573806f16822c8c537827706da1e9c3d4825716122af451e83f51cf62b4a12bc11f0422176c3d387a904ad169650389c1106115c636e8f1a847f1b9c11f87ce8a9701ac4f9427784ee2a92048c11f06da0242291c5510a9610b228cc6c7021d12ee10c80d30ae9027e3e883cf20aa027a0dac58b1fc2391c2ab89e5008a01d40308495036903ae07580a48973223c17285c2893f1a348fc872a88c7118c82744838d96043a239c20d08df030c2ac446384a220a43fc8b2d000e115e23f820d0ab203145fd8c070fc5104e05b8556882317b43f04379853605c40304361828202ec7128efe8607459c3a483ef17650c0650a80b90c421e5c58a42d999722d7a15fc6bb12ee25e46538ceb1fea0b64454411f8912047a13bc06f1d39047e81787a50f4e419c08f800684b7030c75b83830aad06be1b781190c92030c34c8eb6823f16743d481af166a047c03780c9001a0e8c89a425794de2c2455e8ae71646364412b825b01922d020dac4f3096906be1b480070b3a3c3c0364125818610b208fc1af023e1b94036411f8b46047c09b8125154906be40c806c824b3a74037806c823f046c08f853b024a06bc13b883f036906be2d187a90f4a047c29d87cf02361e8c0d781190bf6478c3a7847100da44dc15f892506020c0c03a80611c42452c1108d58835f046c3d1806d02361e8c2d187a70f521e943e78329035e01cc7b28ab7150a2cbc5888b0301b200a410191d0835f046c31587a90f4a047c29481af15b229f4587845705ba1aec72d41af8f4e1e9408f852906c22b945448b33160e0b7435d81ae86c3046c2d187a70f521e943e783290f360bc41b7800702361e8c2fd8a150756480431080d90bd10b7e3cb8a80835f11bc3b74125823604949038489036a06ba0ddcdd1023106d62b28006824b047c29d85a3023604941bc8bc7035d049e1cc841308220042092c053008a047c29a85a302361e941bc87a7024a12e424f812723f212a48e14127802e014c2b888e7061a3c4c2fb8724824b0494029801708e611c42b888e71e260c32092c7a5024a15740938c00824b14ec39285fb0232177c305411f8236047c09281af89121c92092c5a30f9e169c33786791796049208fc5a30f9e046c3d181af023e19bc33b8bcb097a12ec23187a50f4e06ec90381b50bee20fc60041b58f520b7c5fc411f8b461f3c0da80451dde047c33c83610f4a169c08d87a30b462fe43e782df81220afe3cd82f0836b168c092cd8f024906be2d187cf035e12f4022811f0cf217d400341af88f6001a092c5a30f4a1e9c438411b8dca20642a085230236017c27c82be8237148c08d82df0b461b9440c87cf0a82146473e866f023e06bc0da8d8f024a0044231898d0e4e120a28cc11b0b461b9440c82df0a8201bc3d187a50f4e046430581b50a31148e52888190a82168c37287cf05be3ac408f86770a42046c3d187a50f4e0464326807b0eb23f2208dc2df0b461b9440c87cf0a82148c2ab811b1d61148e40c86e50f4e1e9416f85a30f9e15043d18523024a046c08f874f0a3319dc28c807f00f6193228ccfc90a321d62291cea300fe148c7e442df8a82206437285a3008a1e943d381ba80db0b7c83382df165a01b481645658bee203c2ec91e11b02) (q (ReplayFast.packedGroup 6 0x101e0018490851b000c016828c87d700b471f43ab800600b46d54005805a00121b1c02d10590d76016800316d90cb6016800310b90c8e001802d10b1092e016800310c50886001885480a3000c02841bb800621420d7c0031705063e001884c8247000c20340e1805a000c61a40bd80062e5a051c003172102763d387a5017a1e8c3d4809d06ba1d3c8f185991c4a38840a480a30d3a0a7c14e8293073203843428629173a02840c781d081c3478c1f58221229611c40a540a38f4e1e9405e809d23c60d7471285990e9e092c5ce80e107d6046c05140e182ca18a44a8923b0141028e3d387a5013a0d740dd87a30f520fac4de879b06c6338a04ec7a70f4a02f42ce80a307560cb43d283ab035e1e9c05e85fb01c202742ce83f5017e05ec3d1806d0f520d8c2e7842d06da3c0487583a30fa625ac5ef910d0646048c81d442d8a0e10b44bb8cab0f2e285456e8f2f14c910b6886903b203a0e144b8889722810d8e3d387a5017a16741fa805f0aa6155471284711c4202845d3826f03c60d8a1d5c7a70f4a02f42fd80bf208d0e1656d849315ad038605180bf0f4e1e9405e859d0bf61e8c3d48b2b208a06bc196863e814702fc3d387a5017a17ec2a285ad0f4601b43d48a151c36028c30c8db112ee329c1c28b2b01c219fc85043858f4a1e9c05f80bd0bf6386c82387a300da1e943d380bf017a17ec50a86191b6225dc43d87a9035e091c2be866682f712243d48ab320861ea41c28abb02f62ac42ae800682f71ea4327848902f62a3400387a9070a2aec0378e3d0f4e0036006859d07aa35746168c14801b16740064385800e1f443d485fb07550d8e3d187a9032241fc1cc435d8bc602f218fc573168a3c7c4ec42b99ea21f345e24119878a3a7c12c408b9f5e0182033c07f20922c6a032c06707960192033c0070b3e030c7f6847b0aad0196828800680671e3c55d40318906127a017c6350c6e0042016c067140e0c7c003806513fe0d74674802f13ee0d7401689e7000e01944ff8717140600c44028a0f1fba00cc2b98363057100ce00389ef00ca27fc36585828063019c503835d000e1e5422b89da805f0d74016896f13cd00b60338a07063e019c503856713be0cdc1c2800700ce281c4618c050f2227ec0168223140500b60178067140e159c4ef8337006200b43628c96805f001c0458a0b13ae00cc4e98067140e159c4ef833700ca27fc018802d005e1e543c8831b13b627ec46284c903da307c08480a704b9022e03381188067019c503831f085a283c03589f30116276c0338a070ace277c19b8007006200bc01987c31f2e27dc4f78a011fd110b621689f700ce281c2b389df006200bc1f68f33195625dc03289ff112e15a2216c067000e022c4ed80c306d6166c3e1842d20a515a63d889ee8acf01943d989fe8117019c045435d93f6019c1ae454b85de1b4c2c94371900a12aa15cc02f0066159c01386190a96283a033c0650f4a27fa032c37113f60ae44ed8067140e01944f7879313d6162c5a9820d063d157e1b28bdd0dba07b47d687191ac50dc6033835d8f22281a15cc06701171e54503406780ca1e9c4f7406580ce283c3d18a07063e019435a89fb0d72280c0338a0f100236fa044cdf903d630b2033c06713e600c401780330c42022c2b4406580ce27cc018802f0066019450380891d6615a2044c6210f4601b2032c79313d63064044857300ca34f2033c067140e0ae44fb857b00d6283c019802f0c32159c018808a863f1e3c50542b980ce281c3c989eb1cbe022208cc78f140d019e34b811900ce16642f181bb14161e5c15c41bb8232166440781ba85732d4c4fd406780d6283c018803300ce022e48489331835019e0358a0f13ee186401780330ad1019601980310d62022c4fd86a5126a21840328a07005e1e8c5078797141602fc033408b80ca1b7c503406793e618842b4406580ca1e544ed406580ca019c044c79113f5019e2bb89eb0afe274c2b9847f16d101963588c1880c70c7c54c404b8d621a345a5404980f601f40938190808f1ba478d401d8006007472580408007001c0238a4b00061a6452340478006291c02380bf1465011e0038003148e01bc521806300ca0124033804700960dc41ae808b149e022435986788117000c3d18a468113157c517806300ca0124033804700960dc41ae808901160ae22afc0030f4e291a1b8c0030c150d1e0a185c684ef162c30b425d841a15642408d5d0619000e0018a17000e1e543c88a1b11e228ea12bc2ef06e233ca043c3bf00ae01643ee408586aa22f2004c0c31e9607a47dd40038cde291c001834706760d341a88a1b143e289c5098009145e02142b985770af6095c5158a3704ee1772042c009145e097403180650092019c023804b0bb60d74043808b010a28dc30c8a04810b19bc523800306a2284c1a38a1b0f2628ac3c787c3149500263378a4700060cec3da8a1e800719bc5238003001217a2001c25d00c601940248067008e012c2ed835d0cde291c35e8089010a290c39b8e6b129a25240018ca711022f7c11a87bd0406287c3f386a10abe1ed451740098c92286c0048c25146d00263248a1b00c601940248067008e012c2ed835d0cde291c35e8009180a25843c887bd000e28ec2b9820d16a5002612e866f148e192450d806300ca012403380470096) (ReplayFast.packedGroup 6 0x17ac2df83c1038105ee0a4807d042209a431c85250a2e14740e8817b1ee617ac2df81c1a34e23d403a417b80fe05240358e8f0ab207040618241048a043c36886ab0e4a05ec2ae861c848b12dc02281df060e441c12284f08483079c16141d180d609a4317851d0a2e01f40a4821107822e9c1dc8f731e6a13f4412855903820e4c18281d104821c94161c4830d21090628b852500fe19046b984b704823f22134c07d002209a48a7856b0586154c1e08f7284d301f41718010842301ac290856f042200420a4c06b00fa052482984791af60044180856b0ade09a2180ce5f14110b8e03582119f7228220a4c07d029208441808f730b820b8a180d1710c0e0f040089211024d084610885c31ee60b8e829847923f20b5c354810e842305240a1807d175a13442e084cf19ea48448b88ba70ab20e64200905305c6480c1d8837a829301f42e485cd07820b0c5d6407d80f60524108807d002e32140cc85c70bda0276006905280fb027403e41458b3e156a03ec07d0b0a0664866888f09a601740a481451c4a15642a983010422052460490528603167c7a94211829201f404e821106023a6c1d08f73111e134c0a284ef039a28b2180c017013a08440a48d6a842305240cc85c9214a47e408781990292172485282f683eb1ce460e417b911e13f42998010826f34341e287d7000e05ec09b41c18296172a0bdc5191a1a1f5c7c384810d1904de0358007105604dc2f68d0d20420f247c383c712a21204331859b22f504de00384111055046e58f8b05222e18440358b12822b33a400340f19c560a52064d06f129501ce58289c114d627642f2839480df06940d0885b031d0036006800700e601bc2d0800d02360274078406f800e1ea408d87a300de1e9c006863f01921ea408d87a300de1e9c00681370c7d032606487a302f6046c037806d0bf61e5c083cadd0c8a2c62064c11b0f460034037809d0f4e36440bd806d0c962b5c41e897b1246041c22680c92021041e3d3800d160e027408d879b152a03ec0038dfb01e33ae4061810722b501be003800d0f4e01bc064c5fb142901be006806f05f6122482340738bf6411a037c06f001a027458a879709122c32037c00d023605ec3d1806d0f4a01bc06480f10d9a001c08a8dc3057601cc0e087370b42299a08ac11b0f4602743d38d9100da1ea43d2890510f622444bb911503ea0ee47c640f1823600343d18369013a1e9c6c8817b00da1f9c4bb887b01e22c8415d8a6d0b52045400340f18f460274006806d02361e9c6c887e712ee21ec0bd80f10ae6001c0e082bb0bf6386a0e0c00d06d2045409bc5fb2401045678f9147018607041ed40f18f460274036811b0f4e36443f3897710f603c40038eb9018616845a7915a81e305ec3d187a7013a046c6c88c8709124802064c36904223c3a043c005065901be0068aa319c617ec6be400d800e1ea403780870f461e9c04e811b1b2201b43d289b912ee32ac09b80c901e2003408a42df8ca22bf208ac8ad16010036037811b0f4e1ea42fd800c81e31674078836f022904de04387a300da05ec09b83ed05be0c5209bc087026e2a4416fc79f060104de3d28137153a1e7c16f41378f4601b40bd8087063a1ea403787a7013a046c6c887a5137225dc65587510e5a17ec2ce813705e22a5c52a8a9b06ee010c37586a71e6e45e209bc59d0f521e9c04e811b0e5a05ec3d1806d0f4a1e7c7a3813718da07e41bb80430dd63c948bc431d8f4e17ec8af43018bf62b7216fc5fb1649096e1d9920a810f021c408806f0f461e9c04e811b1b2205ec03687a90f4a001c123813b0fe225dc6558ca705be096c39642df9022091c03791f684b704ec003825b0f3e2a742ce84390d6644ca12dcb2518da16841ba8b5f0f9e1bac5404087902205ec3d1806d07be0fcc04380ca848f091c2ff8c2d173e1c8c3ee42479fae1f6a08dc11b000d08fe1b1818e843f0c8c0c74137964a2b7454089071535046e2fd823f048e087c2cc811b0dca04da10fc6e706da087a08dc11b047d091e28d823f8bf60dcc823856505be1e8c1b987a500da1ea43d3809d0bf60c044118977195605ec45083ed142a1664492825b0aaa456c12380d9185e0cd418e80cb03f208fc23880750abb078c8a5425b85be1e8c1b987a500da1ea43d3809d0bf60c0441189771956228450a817b0aba17d42cc836f04b60f6a2b2c2df0f460dcc3d2806d0f521e9c04e85fb0602208c4bb8cab114228542cc817b0aae411c061855d8ea2091a1b9c5fb0aba159216fc5fb05be0dcc2ec85a515021e5c54445a585be17641b487a519c60ca40bd87a7142a0dd412380d90b4a1e7c59245a582f602743d1806d04060c6c655879f12ee2c343018b2685bf1e943d387a300da02742ec85fb060204ec2cc881d0f9e1ac40bd87a91b6225dc653898b23aa0b7c65990f48977036419c831c8007000c2d242bf800612ea016c02d00060afa2f2c02d00061d3228ac02d0006145220ac02d0006105214ac003005a0a522edc0030d59006e016801a8153000c0544083805a020a09cc02d000604e20ecc00303b1065e01681968aeb000c2ba4593800622c22bec02d00062eaa2bbc003005a3aba2b4c02d000646221fec003005a0ff22b3c02d00062df2249c02d000637f21dac003076912460168003132110b6001802d1d25))) (q (ReplayFast.packedGroup 6 0x253448f88cd15fe2c9c0b08add136a40243dc826909ba0b343b58b4b083e1ecc84480f6859b1d9c2be87bd07ca04cc215838a84d3195c32e876d0ba606842be41618f222b7480480070a1a14242808561121221ec675891f0eda197483e819b034e3cec53240b18fca1e445648aff013e26d480480310f2a001c26384c5098202c45d88bef179230940aa8add219e09fc58c8b4718e60e9c13887bf12ee25d40c78a651956222432380dd156604cc2b383370896081419140b18062130426284c70fca1e445648aff013e1bf44da90090f2a001c2a28b27178226144bb89751112224449d832b0dee038413282670b5e0b3407d8161031e06ec06e836310da02c442b41618bae058458c8269060f205c60742cd95fe26d453283010bca06aa146d197000d03760c7828d071e0994133832301ba0d8a13fc79115922b7471b89751122222486789b5006209fc13442c3871609fe1c485af01c109c601884c1098a1e4456489b515ba433c1a781a718e625dc4bd897d1102248c42187bd0cba10c421a85db0ece3c8a04fd009006216b43c887b9000e45dc04f8e83000e02e46cc8f91206d027e3c890090fc20f3c76087b9013e2d6c86787af206d09b63dc88810f7a09063d98b4a813f00c43c890090fc20f3c56e83a31d822b244da809f165a38dc13489750b5e0746444889101c20e2204fc79120121f841e78add07461f6c8bb8803163212fc003847b20121e4400385530ab213f42b980c30a5229940d3834f0e0e10c2018c7950f2212fc0038031013e074403585ed0822170c2e583a30c1e04b41209009165a3b041e7826995922b74867838b1b8a38da120c0070bda172c09685c30c1e223c3ed824104d2120427e8eff227a3f4c28b8e230b1e0b92134c06b154a001c2f68411074641647c38a9121a62a3c122c3e7173109060039177090208420e8c09f00621e543c884bf152e2c340e88211800e08342ac80c5128e1a4c0f781e700c201d427e84a505ad0746003879108fe2c3204fc0310f2a1e44003809f152e2c3406fc20d0c45027e25f80070bda172c04f8bfb02ca376204fc007097e17b42e5812d0b86183c447806b0f2240244da8b2d23661f5c04f871f0e3a2d545f78813043a1df434e861d15ba050c58c85731592433c71b897712ea32ac43d888111120e3c12f86f304ca099c0e88ab3083a0cdc5da8f0b03f20b34335801115fe10fc27f841701be117c04341d18ae60c2419483550f7a1ecc7bb409f800e40248d9879100d62cb425f85ed0b86183c3c787b9164e027c02f84f9015e2f042108fd3130a20a44ba83ff12763f1a04fc791164e001c80491b300d62cb44da84bf0bda172c09685c30c1e1e543c787b903a22c644148427013e0a74030869d0c3a05540a185731df62b2455983f3141a25d44bd888912460e3c1c5827f076e234c110852d09c2195a04fc7b9013d074600391b30fae17b444785cb0b861e3c3dc862f0cc60044608869d04da049c05740318f1e2c543c7800703a21e44595821100621f2a0e8c4bf03a20844018878f0f222cac3dc806b209e20ac003824122921bcc3938719018a12b43459081061a2b441d1816707121714444860f08ed09063dc806b209e1e3c01887911656001c41587e912ee21ec120872708fe12b2120c7b900d61e3c0038791165620ac5a9847f232e391c24185730ab22c1c81f8c210ac20214120849f090a01147f7807480631e3c3c88b2b0f72001c27d85ef0e4e11fc01842118f1e1e4459587b91056001c1088245018a09a2122c0070f1e1e446ec8b2a84231ee43c78791165620ac108800683a31ee4035904f0f1e1e44595882b000e0744122807d219606241a98d8704d3001c2418946848b001c2e182119ee607bc51641d183a201ac3c7879116561ee4415904f04221c9c8a486fd07be001c3f3897512761bdc12f8245073201f402985c2848b1ee4035904f0f1e1e44595882b04221c9c00390cb03120914134805f084109a6395829d20ad091627c868b20ad0846003805d018a12b43459081042107463dc806b209e1e3c3c88b2b1056001c30781d100ba17bc06284ad068e1a2c108d0872195074630783df0f7201ac82780070f1e1e44595882b0e4e170c2e685e300a613a47b98821207e3f8414c82931a6e0e6422a90ca83832a5c78c8ac482971cdc28287e712ee25d4653893b0d42142467840c98e6e052c4bc8c410e760abc0648c9e82971cdc67589330ed60a9c631413b8276379a0a4c6e301123762063c7190d2901f60bd8383018e05240bd81c11c4a052c0a1807d073209bc161407d864201f2063c14902f60704712814b06120c1c2a781d080fb05240bd81c11c4a052c108824500d6050c307807d04d209c417180c704360c34183807f0a4a14842a783150d5e07e450e83df087a11046b9904f015e1fac4bb8cab0f1e29ac5828a8709762ae218ad13b0d56452c34e40c78396078c0e68061073213e47e58401018e1b8400842e383be08ba138c21100d61eda134c14902f60704712814b0422050c134827105c60e62180ca650afe2bfa171d07f03c60b0e23d806084d301f403580110846064429285211ab209bc03084f90f6e031c357424580d6451c061911b0bba0c3450481cd03210846335814902f60704712814b04e20e642b5907f03a3078c1fa41c19ee6) (q (ReplayFast.packedGroup 6 0x1e443dc8007201226d400e85cf0bfe30b42fb8d5d04f22c640b08aff1b322d1c1298add0172030c0588b27040a244c48f85b503ba441432b812d033606941f58f3b0bba2a0420f82a3234e2acc0ff87bd16b62dea102c79101622c9c05c8007003a17dc58c825315ba05845a380310b5a366457f90090bfe35742e787b911020814448891d03ba066c79d85dd083e0a8c3de42058f22058457f8007003a17dc5a380310b5a366443d85630ac2117c2848cab201202e406180fb1632094c56e8c2d04f217fc2e785b5025a37d48d38ac91c5613040bf89b50ace471c0c7886f01c60cdc1028d0681731e44003801d0bee2c641298add02c22d1c01885ad1b322bfc80485ff1aba173c53280b9069e06e448f891d12362acc4488bdf04da3f7c5968ee718e62b22129c007003a17dc3c88161168e00c42d68d9915fe2c646168279201217fc6ae85cf136a1ee40438b2704a6299413882b3165909c65328b190f7220145dc8299053a062c2d1832906ca2acc20f8c8b0575094e003801d201217fc6ae905082c31e44003801d0bee30b413c85ff0b9e402401885ad016209c40b0827f165a094c3c88b19164e26d480487b9000e29944f682b3810601e4540841f18c1020e4ac896317be248c15a8219010509fe00387910b5a40240b085f70bfe357461685cf136a1ee440282ad1772119c37e829905260a744f6818b02be0ca456487bd12b21ec4921849082c317dc0b042718f2202c4003801d0bee30b480485ff1aba173c01885ad01d605863d688e481d71e4456e87b901d605843d6903682c31e444c28b2681d71e44003900912ea25ec44889230b6a02e409680c31de211c418681e301d502c63c88007003a17dc80485ff1aba30b42e780310b5a1d6c7ef8b2d11ca021c05840b981722c62058c79115ba2c6413c90090062001c26284c10162058476a82b51dce0b842ee8891238e29944f6891d043105863c88b192012001c4ba897b1122248c2da812d234e030c05cca6513da323a058c03109821e4456e89b50f1e2b2413f8e37075225d40c78051112224ec4a285b501c21c5404fc13309261bda043cbc9000d007680480310b5a001c04f801d010e03b43c89009196e0f3c0038fe5017202c476b89ec81733b5c47240b18f2240241e7800701622acc77d9055018a0a74741806081631e448048cb7165a2c9c0038fe514ca1ee419e80b10fd625a44bb8b2511020c72058c7912012001c65b8b2d07be0fcc5648c090776162c34e40878f224024003801d1fca299404f86fd00622b740588161156609c405c8d5d010e3ea458c89ed05660f7c6d78f1905261ca2159c1a70f222c9c1a789b50f720ab411c87bd0bae25844ac896312ca33ac5bb892310860c64159865d086210d406a828307d50ab63d88b4a810f1e4456e827102c22acc0589009000e00747f28a65069e027c37e89b500622cb41f6883d195e25dc4ba8cab12760c641fd80d11782131c26286f7055a071c04342718f22058455980b12012001c00e8fe514ca2b741a7809f136a00c43ca878f0f722fbc5bf8fdf02aa2c644f68b2d0982069c13883ed07022dac218843505060ed20b0c7b5003903b65f780c510a502c600e87b50f222b7400e80b1201200c42d687910fbe03b44008c2511c903b63c88ab3006216c42859009000e00747f28a65069e26d42d68b270172391c2c587b108e215545928b4900ea029c062815300c2490c47a84c702c21ef44f68fa9165a03b4313830f12ee028c068885682c325645ef87ad21dd02e67418006816340240038e831ab9007680480310b5a1e443dc8007003a183c05c8d99206e245461288030b2e242a00ec79115fe027c80480310b5a1ee4003801d078a1f7c0588817179232dc8288b19168e2c9c5968a6502c22acc19e80d9057606ac43091df12c62c9418ec7bd048301dc20f4161878a3bec7e783ff20aa3aa41e18f188163007480483c50f222bfc04f86fd00621ee40038add01622c9c12090371f522c645a38161051a299402087af156501060d3833701b20aec486886110ce231c4b1810b085a0c6c7b88847045a0102120c0b10f222b7480483c50fbe1ee400387e510520904061859b133e156c14e84f90e5109063c88aff0f7229941808c791566377c3f38977110209047b840b1a0120f143ef879115fe001c38e8bef1002309426f80c5165a42040588a65020e2acc1aa8f4106423c62058c28d2011007680487b9016240dc65b809f0062001c00e87df1f422f1c23283a309b613e427a84c508de1e445938add159226d45328301069e0c7458c836904d10c7600383158b2e3a42134c91311ba069c7158431086e0f942be401d8f2240243dc80b1206e32dc56e8ac915fe027c37e89b50062001c3eb880310022c645a38b2702c20da446e8913123e24f44a682691c560c7405380c309ba29941a781a7068e2434430886712c6043418a8f7106561b1400e43698f222b748048007232e299407b834f04d909a63c88aff164e058456e8ac9136a402401887b9000e2374489891f129a38ac18e84dd06d209a44ac884107ba0d1e005834f034e15f41a343698f222b744da90090ec20a34532834f034e0d1e21a801b086d0c7659389b50cae19742e9819b034e0684532857d0ee23cec20f43158eba3dc41ee42698f222b2401889131c56) (ReplayFast.packedGroup 6 0xcf406c890d10c2219c463896306361ef43588559014e0424348822d03da2a2204cc0310b5a00743c780070b16151c583859f0ae62c840ab879116561ee441584bf0b9e13ec2a680530c1205540b481d11ce23c746c2809883a31e3c590879116561ee441580070a1e077448f887b061a3fa401381e7016d02663c7801d14da2c1c3c88b2b0f7220ac0188795000e15147388a891e3a2aec61080d9120a243443d88611122219c463891f12c616d418c82b10636195c3de8181045a1404084835d013221aa0cdc0c51d1201820abc78f003a001c3c88b2b19d22ccc3dc882b00822a2435e847f006212fc0ab805d00be066c0f381b5160e0744061807514da2f5416b857f090a129c89f895112b22c844208fe883a31e3c3dc882b00be001c3c88b2b008211fc2d6819b03ce06d45838ce916662a2435e85590aae173c2fa85730b3e2c842a3913f12b6256444888410b6a3fa4013812d016d066e3c780070f222cac23f869282af1e3c3c8801d1656001c23f8031097e1a4c3c780070f222cac6748b330f7220ac0208a890d7a11fc0f781e700c206d406289e5160e15642b985970b3e05a4590913f12b221047f48027016f1214066808385ae0292020c1ed0dc637e200ec795097e001c00e804108fe020c3198a98810702f41084041803a12fc32780410af6001c2b9879508fe2d4c2ab8c2d041a27341608a9502c202da020c01d00621e5425f8007008209a454a815708fe162c7248fdd0aae30b454e89cd02c2020c54f86db1a79020e3ca8007016e295461682790b9e26543ad86b903361b044028aa50c26020c3de87b503c9066e32787b9084e1eb44144161892a0b5a0abc795008212fc00e8269152a001c0ab8bfb0c0239220abc7dd003a055c003847f0039055e00387db185a0a6c349411581f21a4a06ec5ff1d0502c60038087841a021a020c01d097e001c0588040817b037c003408782c21f8a020c007003a00c4308804110f6158422f85090ac622046538795010e0acc552819b153e037408a8ce90f2a26540668007153a2d846f987bd0d460ca40fc80bd151a0c9c3f0843b048d04563ca819b153e00740188611008221ec440808705662a944ca84bf000e158424282d708be14242b18ca70b9e30b413c8115153a2d84301897512f611fc4488923139a16d432c8657012a05fc0ab84dd0ae9066e0038bc90f2a00740188611008221ec44080870566001c0cd87e10db60224538861b2095066e3ca80310c22007425f800703a2066c240918083370e8c3ca8a91154a26540188f87151e066c1f389751112224416141d187462a445528995000e173c2ff8f87151e066c1f381d112e90ace3ca800704fe037454f829d98e231bc616829b05331b6c6fc427f800e20145df87dd04e317fc5cf40dd800e33a43ca8a910eb615842428271000d021e00e80310c22010443d85610ac6117c2848cab0f2a2fec390871702aa09fc1d18b9f07922a4454780dd0f56021a06ec795151e2a4454f899500622a945fb819b07ce25d44448891127603741c4427f8f2a007438b8a9f000e2fec30081550e461c8437e899500621844020887b0ac2121422f85090ac6220432787b904fe2a945fb802b12ea2224448893b0dee097c23f80dd151e3e0c1cc8829073e0ffc30e8a8d0ab603642cf8a5481bb130419580e10b5e037213fc795000e18043ef880515221eac138cb6120963dc423f86e3113e2952043c995153a15dc3d78a8c808300c4308801d0f2a12fc003897700821b04134808717f61c5c30083d3153e261462f8aa4810f12fc00e80310c2225dc00380410d8209a448f88cd0f2a021c1d183bf173e2a3c24085ff09fa2efc2948aa513061f9c2d786f30719021e25f801d006225dc00380410d8209a43ca8087153e33a454e86031dbe2a92134c007016308340b0847f0421010600e84bf000e01040588d5d09021c8410840b1808200c405885cf084e25dc308801d0f2a001c134827118de066c5528f870fce03cc8e742718162173c018804104d2184400e8795097e001c54f8ce916c228a43ca800719d22a7423f83a30b9e109c48f8cbb090a09c46ec86e31bf2227c07c8a55201e069c6a84271884e253446e8a710686194a136c50d0a1232ea134c01d04a72fec102c17102ed010601880b10bae13842e7891f0c2200743ca80070fc22fec0b084c502ee030452a81a7008219720cdd0d3154901064bb88dd119a18443ca800717f61c5c0b08995153e00ac552817702ca030452a834f00822a341558a8f04d20d1c00d8861086a258c16641779bb2001a0b0cbfb0af2001a058c91f122600c4308801d0f2a12fc00385b50cb2195c096819b034e14a426e85010162295410680b91aba1f845fd80c502ed02e6240872109f902c648f86110cae14a432c81a50336244c2da812d220a109c4bb893d0f2a02c44ca80b902c2081437e8bfb0e2e0f2454790d301c22a9437b87ab145108160038c2d084e11fc2cf900f0ab605c41ec41618746265413c83c7035e2a3c1ae83e3075502e63ca891f0cb2066c05889950cae14a40d2910512ee001c05c82790e4606bc1ae82b5154a31c454f847f19d2167c4e68a9d16c21ce42098cbb090a0b5a05ccc2d01722fec030848109f902e606081768163001c10684730186120412e8d5d03de443a00ec0310b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x27c00f81390dfa1bdc0038bfb00621c5c59b8601097e0e04195800509c2130426e8b130cae15cc60840318c02116c26383611625001604f801f02722fec0aa801d001a27040dd826704ca0e0400386010e4612fc01880050842156458980a701820a542b38857019e29aa152c09f000e11fc15242c395c62cdc4e08b3f027630e408e89750ace24ec19542a5813e007c003813917f6180415281710fbd0a9604f8139003e2fec00386010ab104e6003809f0d622f52018c26304ce00c2083c09f003e12fc134409f803a027c00690e0813f007c00e8007001a041c582809f167e01ac7ef8b13166e2d2c4fc841f06e204e43d98ab9232e06cc7d48597100635741eb922e836700745828a6b01b22b8c19a8b1f023627640d382bb062624342808867118e10b4784413995c6001c2e785ff0bee357458f87b305062ae40dc8a6a813f007c006801d020e2c1459489c1097e001c0d98ae302722a1c20f86b7166e2cc40ae82a50b9e17b461685f7162609e458f811b013e0bcc5678e3712ea25ec4be88911246210c71582c3230a29aa161c2d105850bce00e8b131aba12fc179812d0b6a22444ba88970f662ae2179c00711ea469c170ccdb00e9027e083801d003e003400382a50bee046c0d98b1f185a09e409c841f166e17b458985cf097e2ca40ae8d5d15c62c1433e89c10aa2271c7a084c1013e2b3c78c91a707be04b4179804c813f38dc4ba8891127638ac2da80e1013e063a152c01f000e12fc00e800d0272107c59b8b29150e05746ae86b716621ac415287e1000e1c7c5f780c5061a1f1c10e80070d5e12842aa42a5801a107c59b80070fc22fbc062855882bb17fc38e847b230104e600e801f001a06cc08384bf000e0a941d183c51aba0f5c56784db0bfe0b8409c847b0b2e14ec74887d709f904e600e8a6b15c60f9c58289c1163e046c4ec81a7009a16444bb897512f621ec44489230ac20e2c32c845f0b5e057409c42e1800e030c57183e70bfe2c143e1831f0ab22c7c08d8475009a25dc4ba8f4b10f622240ef85630e7e0e2a152c01d001a06cc5718107160a0a94141801d160a007c53582cd803a12fc00382cd0b2e2c7c3228ab906aa43ac1848c2d018a153c5f7918100c10b3600382ad009e2c7c3228ab906aa43ac61687e0855b001c38f8bef185a03142aa42a5801a2b8c3f28b3716961ecc55c8993050629ac3a88cab18990a0e0038241818642220d9c01f001a0074083824103662c4a120c3cf001a001c2088b55166e09045a541b3800e00342d681b3083e2f2459b418b97de1f8c61682ed031506ce00687e5160a00dc53581b3102a205c5a5813b13b21ecc1ca80d9157106ce006800709562f245a54107803e0034003801d020e2cdc7ef903716520a0c54386b703650a0e003858b003e007459b8fdf097e08947cb8a6b0f622cc46128b1f04ea1ed47d08bc91572264c1168ae3066a20f406281a712ee25f45f78cab10860fec18b843508621a6c1058283074606a43f088af0b9e0c8c2808bda84eb2c7c307861318fe2c4a0adc2c302b610c2116c0070aaa30b43ec81e90619041e006875b055902de0838ab2803f027415286b1001a09d400f8211003a0034543801f054a09d43588007016e03145ea8727166e1aec3d98b30816f00740068007054a09d435881d10b3e29ac2cb858b02362c142b9847f003e156411681ef03ce3dcc05b868c8563247c48e887b1122158c39f85b4816f173c00e8b1f04ea12fc003805309f63c743048ae302d2069c32c891f10f6158405b8562845b001c23f85591bf2068e029830c803f1ac40038453003d042e061836b03da0c2a00fc01d001a2ae415282750f3629ac1668a87067200744e086b1097e001c2a2847f03a2162c2cb8573160a2c7c08d80d9190e243443388c717160c6c158820303f608b45988e0b0216042417b869119b6068c05381e70ab202547b9801f162621a419184c306c50b36152800d04ea1ac45b28006818f120406342c39af2137428081af0ad10ace62b8cad17690a9600e8281801a2cf2123c6dd04230d547b341f98502415a0abc00709023eb48f58060813304c414a4031890211e4030809502aa08fa00ec78f0f22007459587b9105600c425f800708fe055c37e80990b2e074435886870db61b2c3718b6916722ccc36c8a8914da011426284c103f215fc89f8961003233ac4998abb2456332482b8485108907e63c7879116561ee441580070b2e07443718a890d0e11fc5b48a6d06a21b6c36585df0db22ccc59c86b10c9e1bf4583855712a2058402f829300ea3c0c27b81f909da24bc49b8ca71276231c4a686f724561dac3b482a506a614bc55d88f917120c6c0c183228133055c3c78791003a2cac003847f0f7220ac01885ad164202640e886b10d0e1b6c36586e30422460c061830d00a6156a108ca8916662ce44b0895912662f7c5af84490f5e2aea0e8cd3d000d026600e878f1642055c3c88b2b000e11fc3dc882b006216b42b9858b0b3e2c1c2a3809903a2021454482110a1e091c3628b390ab203143934247808a1bf423f913f12c225644b18ceb1082248c7f4865d090a14a425b86db0d961b6491542118f1e2a243dc882b0f222cac00383531b0e1c9c59c86c5227e25645ef8d4d0f5e413a0e8c78f14da2c1c3c88b2b0f7220ac0038abb1842) (q (ReplayFast.packedGroup 6 0x1b8c5828a8705b20aea03ec01d003e00c425f8269000601f4041862b000e04445358b3d16262cc44e080050ab2154c06285730f6a1a4c3d78b0502361bf43938b3f010a2cdc20d81ab02a203245438f9d01ae034c0fe84068107001c23f8083000e079c00184bf0ab2154c03a8b670d19020e00381e700fa000c00e801f1662001425f868b0ab2154c3da87af018a01d42b98b0502362cfc39382d70836327203ec003004b1f2c0034003803a000c01290ab000e007c01884bf04d218ac04185f503f22b8c5898b31000a01f42cb8a8703a21b6c34987af166e1bf43da8b3f0e6212645824083a156182427d8692804b001c0f381ef1ea207b4001862b003a007c5988005097e06d4582811b004a030c062807513b201843d780ab05ae2cfc59b84851f69009600381ef1ea200740f681e70c5606d408d8b05163e2a1c00185cf097e09a459e80311626007c59889c1000a155c2b9859f04da29ac022802503fa08040418027120a21ec4b6891f0432195c32c84dd034e067c57183231e3a23e40c783a30a621c4c3e94083803a007c598800504da00c458989c1098e1792012c01d000e155c2cf8a6b0ae6074c0188b13003e2cc400284bf01a203340418025090a0b5c15880a50cb204b407f80fd0b6a08cc44e89168107001c00284bf120a242444889330b6a1a9409684850105034600e80311626007c5988005004e3ad4484887b090a24cc48f86570a5212dc36d8212800718ac00e80311626007c5988007157201f45438203000607bc0f38f51036a2c7c58280cf0aae167c53583390359033e00e8b05000a12fc00380c300ea29ac4ec82d701b2121475a4003803a2cc403e8a8704062c4c00284bf000e033c06180c514d61a4c19c86fd0e4e084c59b84c7098a1cc449789371276231c37b831b17120abc06a80d901a2000c58281c302c201d2067c1a30d2501f63718b628063007c003810f006220ac829807d0bde3dcc2f591fb0e4e014c274849e80fb00c4829882b000e12fc03e90dd1bb101f603e85c2806300740358b3f000e007c25f87d10bda170c307803121c246cc0678ec11d4e2fbc20d80af1b6225d449d8fc707fe462c3178828819f001c00e803121c212fc2f685c30c1e172c096806b167e2b3c06787e107460f3c57182451c6d033e003801d006243848d987d70dfa17b425f90dd0ab211ac2e18b290c1e01ac59f801f16620014609897712521a0c0e9830c806312fc00385ed1bb217b42e590dd02ca04dc5fd8410803f00740678031003e1b2c8704121973e3e1c5718acf07ce44946d24107800e1f7413887da81b70dac46a401f81b612fc134801e81e701d42aa40db819e132c01840cf8daa00c205ac18d1605016623d8d5c80630074003800d0f561ec43d98b3f160a2ae4018882b20a602d40678661150e036c08d805920a20d9c02985230d1901660038a6b09920ce40908c87159e24344638b8b07be2dcc02c8169128d036e0038f510bf247e42a88156819f007400687b315721ec458287ab167e001c571899301e229ac26480d90c8a1efc58f85e3162502d6006803120a600743d98ab90f622c143d58b3f097e001c0678ae3132602d44bb8cab0ea2114c53540cf801a00c4829882b000e033c06d80f308fe001c34691f914a60182079c00d003a1ec458287b3157229ac06c80311056414c26487ab167e12fc003848101e6156409d839521ba05ec2e140db800e3eb42408691060a1562067c007018641442ac84811f5900c600e800d0f662ae43d58b3f0f6212fc003801f019e2f244b7827508a62c7c59b8b05167e00c453540cf81b6007400687b30f622c143d58107019e29aa083c01f01e3114c00340db803e001c300828e803f007400687b315721ec458287ab167e270425f800721c2007c2e785ff0bda30b42fb8d5d162609e458f827501b62b8c3228c5714d625dc4ba80c31d6e32ac448908906522ed42da8a871e1607fc096817f234e03c456740db95722c1459f80071792414453589d901b204ec1ca401f803a003487087b315721ec458287ab167e12fc003828d14d6007c0678b37060e2c7c13a831f225d033e00e8ab9167e12fc57189930ea232ac4bb80b5907a00a430785c31625027e0038349185900c64ec912e803f30945e48b1f0c8a2b8a002c007013e11fc04f801f02722fec0038601000a0a943eb86b10d220734018839f02ca1562018c01d013e007c09c8717001a2fec003860100622cfc09d80051c922c140e182a50e461bf40838aa1097e2b3c2108b13098e1314260899b058625d440b893b0dee0994039859f13e100c600e800d000a027c00f81390e2e2cdc05a80070d76257c5434005803e04e415287d7013e2fec0038601003a00343918005159e04fc2934005803a003400f80cf0272027c38b8b3701b6007400682a5003e033c4028ae316f20074006810715420a9400f80cf100a2b8c1d281390dfa001437b8eab0711001600e800d013e007c09c80cf00d62c4c26082a5100a2b8c0038bfb0062041c55089c104c6099c002856722e9033e00e800d167e033c006809f003e04e438b8007054a18cc41440cf803a027c00f81390e2e04ec00382a50fae003459b8bfb0c021bf425f8817163e09d44c2897712ea25ec49d89230dee097c0678acf073e04fe00381651e9a04fa067c01d001a) (ReplayFast.packedGroup 6 0x2de484540998982131c00281330ace04c414a87411c2902260448389071a0f941f18098811322447b580e081071cc426084c7111224ec19586f70ace09941c583e5052901ce3198006805b00740418a87167e000c870882b00622c4c00f8b3113820014003847f098e1314260873d0112027c3f08e490dfa2fec38b8b0502aa2cdc3108603014a00b47ce8ae300d207f44b780730b3e118204fc73d09821314263801d1382001425f80070b9e30b42fb8279139a2c7c30982971f3a25dc4ba81fd194e224435085b5090a0b5c04a812306c604bc0c74089803a000c870882b000e088c00e801f000620ac8708aa1167e2cc425f8083000e1cf45438b37024217fc05c85330a76076c2588b528107007459f80031542438441580311626007c59889c1000a12fc003808301121cf423f86e3004a008c0a485530c6609d46fc8b050ae6167c58f87e706f2131c26284c1072a29ac4bb897912f602e40ae80d7194e33ac4918529166e0a1415f408993821bf45fd871702aa0f241e9841b166e2b3c57184c509820474099857d0b62408a041c225003a2cfc00190e1105600c4589801f1662270400284bf000e18cc13a80230fc21f7c37e8bfb0e2e106c6d8882902aa2cdc2608f9d204625d421382a71276164c13d86f680471b8c3008022804b1b8c724827700472fec0444003803a00c4589801f1662270425f80070006414c0128023166e3f7c6128fa117922cfc58f8ae30c2605746ae828314d60b340d38b050b161ed411682ad1572264c06287e118ae0cd403085cf12ea25f41598279013e2244421820b02b616d2011c0250006414c00e80311626001c0118083163e02ac148827f15c602b453580c90b9e30b43ec91bf157206e467b40c9803a000c8298023015609fc04180ad0062001c3f091771d820e8c74187af0ad902b6003800320a602ac1488025232e030c61687d901b502ae0418023004a000c8298007015a0d9465b8805015502b6012800320a6001c05680c306d63d846169196815b00740418023004a00c458987ad003a08940d991288107008c0019053000e17dc7d48f91019a3572011c01d0006414c011808315c6001c2fb864f003e2cc459f8737004a2ca40188b131382001425f8597232e29ac06486fd019e35740688471015a2c1404982b900ea09e40f491bf0526070c55c899302be1fa41c884c7098a13045678975091e159c44488ef0bb63482056c7370c42266c4bb897912f6329c056896681a3154c00340cf800e17dc066c597025503262fb917708f622ca056c45f0a1233ac39b876b03ae1da416d84dd0a5e23e447d88ed064606bc247812f033a0fc406b81848047007400f8b31167e1cdc3ad8025044a000c594905305f600c458989c1000a001c2a28b1f0c261f9c4bb897512f224a46538891127633ac3af89670e1e14240568ae310520a4437e90231742312c0eb825f038e1054011868303a607640af8e2b159d02b6012800320a60f3c141800320a60f3c00e801f16622cfc594873700622c4c58f86130fce25dc653896708be14243af897912ea24ec0128007015a1f8437e81d700f23a0c2a18072815b001c2ff80788157119c38840a58e6e1262041c00700fb17dc1834025803a2a1c001905300622c4c00380250f5e2cfc3da8b050c4201f42e785ff0bee357458f85dd14d627640418ae3034e196404fc91d123622445ef8ee71c6e2b3a041c7b5000e000c82985f70bfe35742ee89d9003a1ebc59f803116262c14310801f1662001425f8bc91df6416c59b855100ea1cdc64e846880fb007459f803116262c1431080031652414c00f8b3113820014003807d17920f3c1839051166e0c7c535873704da0e5465d86a701ae034c22f812280fb00745828b3f0006414c0188b13003e2cc4002800715c601f459b873709321bf41489177023e20a203ec01d15c62cfc0188b13160a18840018b2920a6007c5988005184a0c7c136830300fa07f414684c70e7a01ca03ec01d00622c4c310801f166200147ce4025803a2a1c001905300622c4c00f8b31000e2ae41018025185a01f459b8fdf184a2f2459f8b1f051a2b8c28382b280fb001c0019053004a30b400e801f16622a1c55c807d167e32dc571873105ba007455c80031652007c59880051966110c6538681129a48ca03ec01d003e2cc4101800316521cdc3af89371266231c4bc807d130e2b8a03ec00320a6007425f8007060e09d43f34025803a2ae454380031652414c0188b13003e2cc40038025163e01f40528ae317922cdc041893312f2027c3dd8b3e813f32dc04f827e814b007400f8b310006414c5948ab9004a2c7c10180311626001c19982b3167e3f7c59b8083126e227446380ad22e6074c4cf8ace8107007400f8b3104060014109407d803a007c598800320a62ca45438ab9004a2c7c1018007018629ac19c807d167e001c00190531fbe00740618a6b163e00c4589801f000a084c49a87ad10c20aec582407d803a007c598820300622c4c00280070c2636cc159893315c625e45e48cd9166d009600385f7184a0c1c48a8b3715c641ac59f40038006009400e807d1572000c00f8b31000e020c0f681e7150e080c23f8e47019e1562041c00708fe00c400e8b1f00fa2ae40018b13003e2cc400385590186031453586930d221c9c59b80071c8e))) (q (ReplayFast.packedGroup 6 0x2aec5838a6d01b22aec5838b211682038456840218f561ecc36585831a7a16745ea809f17f611fc17b8c2d0ab20314390859f008a039c2b98fe70d2200844148f831fe2028c4674021818a0df44c0816b06f2388c616839f00ce094426984b9004209843ca88ce813f056c04f40e79fce11fc3658bd501ce336c289918682b71b2c23f869103ce0bdc5ea8f690bbe156490182e0813f1b2c69e859f08fe0bdc5ea8db91ed2177c04f40a381461e54044817c82af2f5438b87a5105500ce2b9800d1572167c2cb858b02b625640198a57001a2ae43ca8a8d1fbe2adc0068ab90f2a2a343c88ab308fe055c7618fa30f79056e0df806b155e003455c8841110e000c3c88795184216cc5598a8d0b9e11fc0ab80bd0ab21f84760811482af003455c878f01122aea0a9c0030b6505462408472819330b414d8fa101920a644794119878a096408c90ab02d207342f0414982f221ca0a3ca7f15622a640a38b18827f000c37a41398c22077209ac6db08fe165c2a0812b097a07ac022412b8b2e3d445a94121976e351208fcbdd18b211f47d6411d80061b22087c24b11f903f6191916c81c30be46d040d78a5e014447e4035806a03564a5893b000633c205ac0b5163903461f380cf80061e2a03bc3cf00ee1f82066c791060103263008bee816317fc61685ed1f0e054c47a40af8f7202bc3dc89d9168a030c2b98557016215ec3dc8b4508fe03063c88b188173010c1b5832f068902c63dc8b4513b215cc80a847f0aae030c057c79513a902b6425832c815701fc03d82e4801f1eac40280ab100a1f74057806b001e346c12c846721c1003e40287df0fba02b4057840b15720f7c598806b166e022468d82590e220ca40078a8706ca4382056c0ad015f3ea400340ad900a05bc59b8b310e6201ac5898b1f015a2a841b3835306ca29ac55c8a870d7632cc49a8861057633e2056c8050f3e02ac59440a38f2a2fdc552878f0f7211fc67482f701463da454b80af1c99028e0018ce90dfa1ec437a8a95127e25e44cd409f9ea6156204cc339049e32b46e34097973e025a041cb7f009d01a61e780b080631b6c0e8402d84ca098c14a40218c1e17146c8401f84560cb200ec1c50041003e3028b5e800b002c15f4003801a0074001882b21c200b40448ae300d2235c59b800f125e24ec0188b13003e2cc44e080070e62001458f8fa910063e441d182c70dfa2fec56786f702aa099c0414005803a000c41590e1005a02240028ae2811320140554005803a001c001882b00d243847248b05003e2cc401688d7166e1cc40188b13098213140078ca7129a24d443089c1000a022437e8bfb0ed605542be8dd916a603042b9800b14d5022600e8007000601a48708e49160a11fc0078937118e00b45508031162602242d785d7013239bc894409980d2000c41587e10746007400f8b3121c200b446b8b370e6200140078ca7129a312c0188b13098213144978889138212fc14a857d03ea1dbc3788529071a403c5674089800e01a4001882b0fc20e8c00e801f1662438401688d7166e1cc4002800f194e2534625864f1c92046c23f8935124624bc44880311626270425f85b501122b3c80785290ede196c16a81a503420a52044c133026202641d54069801e329c4a68937108622744978891005a00740018aa121c220ac0188b13003e2cc44e08005000e173c3008c2d0bee2fec13c8b1f04fe2b8c0448b370e62008c5438e6305ba1dbc051809f00d218540cb81810b69028e2fb8b1f034a0ecc21b833f00462a1a04fc4c1098a007457180070bee2c7c6168279138200140dd857d052a212c0118a871cc6080411a8231007e0bf46da4089803a00c45898003105600b487080070c022fec13f8ae30bee2c7c61682790b9e003c4978889138220045fa82c707460224567409987c60a52007c01d000620ac0188b13003e2cc44e08007013e2b3c00780a3185a09e404c40a3803a027c56780311626003c09a81330b5e16c401687e500062a84870882b003e2cc44e08005098e131404c8263075a235c59b82130e621c1419580a30922250c4a4887d18961dac1c482a707f9027e016801d0006438441580311626007c5988005000e0b1c40188051002084c04f87ad0f5e2d4c55c859f040606ca04fc0031056001c00e90e1058e1f543ec801f166200b44008b37000a1cc423f80230d262a1c4c08cb31d1a2ae2007c02d003a000c550882b00622c4c56780ad10062014571800f0b9e007404f85b50f5a046a007c01d005a000c41580ad100a2b8c4018acf154243840188b13000e003c04f85b51c92046a007c01d00062b3c016882b015a20144008b3710062c7c870801f1662001425f800701721f8437e8bfb1992121416b801d15c64384002800708fe05dc05d80c103c229ac15b800f150d02e600e8031162600b4001882b10062c7c2eb84e110022cdc40290e1003e2cc44e08005097e001c3eb84c70e623324102848507b20b5c13c829b031e11fc6fc89cd0dc602545438e5306c502b600e8acf005a000c55090e1105600c458980ab15c6027c05680b90b6a173c12987da8173000c415801d21c200b405580ad1a1e001c30780b90bee2454030816d0b2e19ca05cc01d005a00c45898f6b163d02b600387dd08b21f7a055c007014b09fc5fd860117a5027e48b887d003a) (q (ReplayFast.packedGroup 6 0xe2136c58b096509a61e7849c84c7167c2a44261900a119a12ec597108909668cf828084a70c040bb401d84fa0072128d0a70501093e1608184849b27b40bb424996c2061208fc79506862a441a78a55000e40240b0859f023d084e0ce817b03861aec109400d801a37a2064c00d019109160068324847f0034479423d801a18c208dc00d023508b60068274801f0034007422b801a273a10ac00d08c5012e006804a84270034109420b801a484a102c00d132507fe0068b4c83eb003484e41e1801a40da0eec00d203d076e0068f2c83b3003480b41d7801a40820e8c00d1cc507360068e00838f00344ec41c5801a0dfa0e1c00d150d07060068b1e837700344e041b3801a2b8a0d6c00d1051068e00685aa833f003455c419d801a2cda0ccc00d104106360068b04830b00345504181801a29aa0bfc00d0f6d05ee0068b3082ef0034594416f801a1bb20b5c00d169505a60068fa5157222fc5714165801a400a0b0c00d1055055e590850f090d04de006882b048e401a090c00d15c61b04003411f80462d4a08cc5670b7501ae03580248217466c56e402d8dee00b437a410192ea22440a940e78c26367c070c8910baa054a065c121005102fe0d083f1086102f67c180bd00da184c01280bf0c1e04dc3f08e790b8d02f605987ff15c502ee0658ace80db01b459f40b9898e130411f409f85d60a8204dc735183902362ac825d09021a2c8bb4069835e3c8a033c6570ac2140c28a402582d20094562800d162605bc0b283c5000e07dc10a4025801a2c4c0348ad9013e2a5c012834d069e29f453080671e96001a033c00d1626027c0b58a96804b019c58a800d162605bc585809f152e00942c0858715d629848cb820d042900960038067162a01a456c800d162605bc04f8a97004a1f943c8808d161a1ef4106895917be38dc7248d90811b00345898791161a02f400386b102ae3a5c53e4025801a2c4c012816080df162c6fb4025813e2a5c0708b0d01762b140128d5d0e42136c1eb83a3162e0034589816f161601a456c89ad011a29842c3834f013601bc073409b801a2c4c3c987bd15d61ac44a3408d813e2a5c0708b0d01762b140128d5d001a2c4c0a880b880df0f844ad895912ca22245bb884318b60e241c58431085e09ec04d806e804b2c5c1c38b11001a2c4c0348ad9004a29841f48a7d069a1b1408087930f7a2bac106808c82032c5c0128a6107d229f40348ad912b22ddc0808aaf1a121eac5874101801a2c4c2ee80b8804b0e1c588816f161601a456c810b14fa07b41869107014e2abc0808afb001a2c4c3c9802515d5042e0348ad902de2c2c0068b1310760f84073c7af155d02ee04f8a9701c22c340b783c503ee001a051c6c5046d01a60068b1300d2028a052c805014902ce4028fd8811b05bc0068b131c9202ba034c06901ce047c08c8b1080d300345898215011a2abc0348b1700ce2c542d18efb100a28642284069801a2c4c0b0806902de2c2c0468aaf15f60f3c059895917be22543d98b0e81670034589879302ee02ca046c00d162605bc03480af15f62c2c0338b15011a2b1405d8d9310fe25dc43d8881190e1e4c3de8a6115d60cec08540bb81122c5a046c067162a0034589816f00d202bc57d8b0b011a02ec6948805162229f458b8d4d0676323200fc01f08d901a603481198302059205dc81500ae2f2408c4069962201a408f80e680d305bc5858b1102f60bec0b283cf017601a470e817f12b625844ac893b12662f7c6208dc707be2b140e0825f17422c346948a7d16be1ec4587406982ca2c5c402806883032054034c00d16261e440348b0c82ff003458987930f7a1e44575833d161a08347f28a6081cf2c3c0068b1301ce1ae4588417b8f6a2aba073c00d16262c3c35a86bd01ce2c320bbc16f16160034589858700ce1ef43ca8b150f220d4454b81770b4502c630080b082f3166c1ab812482ef2c340f68a7c8217042c53e40f39faa03ca0b7c067162a003458980070f2218cc586416d800620ca0b5c1ed042905a604f8a9682cb003458981618f1e2c52008c7750eee207c38e8bef173e17f40db84550cea0b2c0cc85250021057e20086be82b7207c29c853f00223eb48da840d05ce44420abc00d16261af43618b0f00422c3208fc75b001a2c4c174800d16261b1453e8365023d039e2af8a7c81cb039407940b98f262baa01bc0370b3e02e48cb40e1801a1e4458940bb801a2c4c2c0858701672bac8288a6081471e5454b409f801a1e545894067801a1e3c5894053800e0086010895f08fe31643658d3d0b3a0bdc5ea80671ed23764051809f0d9634f42cf847f004231645ea82f700ce3da46ec8e2312be336c36780b300a6345c28f839d0f56230204fc09f004211fc62c895f0d962f5417b80671ed2376469e859d0f561ecc77280b3014702ec05140b380421b2c23f8691092e039c11e86ae813f1b2c69e847f0042316417b859d0f56027c051c0b31055027e01086cb17aa11fc17b80671ed237644af8d3d0b3a3f9c34885df00a602ec0b587df01ce20a41268249089d019e010847f18b21b2c0ab405382e2014c6ec40218d9634f42ce847f0d222f54010871700ce079c41540678f661b2c5ea80210e4e1c5c69e859f0b3a15cc7f3858308fe36e406284ad0ab2014c0b4830906521eac74c88cf0f1e) (ReplayFast.packedGroup 6 0xa4c06441238b1611fc723899713ca08340da805f0571034e3828703031d014602889450e2903261468060814701ec094804880d319ec0ee8068813f1f743ed828d173d01a633d820b012602045e4867b0416020404f806d01261bf40d9806905221f841d180a301760f9c069817b179e25d444480fd0ab215540648025025a07d207ec06d036602ec1f3817b179e25d444483a3023204342a980fd054e14742c5860f0ae601b41f3817b179e25f442181c101561d642cf8181034e384c2198a0506960b3c294868f038503f605d83a3025a0e2a069c06d036602ec1f382910fc20e8c0e080fd0232048c153812d0f620634069804c8247147409187b105c9048e03681b301760f9c33d81c1050a0634026897d1086048c061823e82470e8c0d981811c261ecc0b44119855a064c012410d9ba633d489882a681fb01b40d982910fc20e8c2ac855501920a44012812d045a02ec1f387eb01a725d444481f48193374c27590e5054e45dc6c481671a01028e14887e107463b047c380a3030202fe2cf8c14814706cc03680a307be081407d8291038203740c687b302f6003444a89751276057423d84bf0ab21bec7118cd2814706140e0806d1b5203740c640698cf6082c040809f03821bf405180c900d201b430981b307de1fbc4ba889102a602ec33d80d280d3032433d820b0102028c05d81c1013e01b437e8069017e034e2e78ec1047d02fe262861304121f9a034c0c90102028c05d81c1013e01b430981b30cf6082c38587090dfe06ec37e80d302f6304c4ba897d1122210c05f80fd17b601a429888f902320c8a07ec1a50342087a05fc1b30376173c2eb87e11d8208840d783a3030a22d41ae83f1034202fc21981d10351034e33d820b014602ec0e0809f00da184c0d9870b0e121bfc37e80d3021a069407e83f1049623f40e0806d0a622f6a07ec1b30382069403686130fde25d44bd88911246196c07e81c100da184c08cc12f0b69043637e80d30c2606cc0dd81af06ba0fc43f7897b124615a2069c613036606ec2e785d70fc23b040d783a306ba0fc40d087ef01a6238a064c1c1013e01b4309800d0dde03242dd81c1036622444ba8c570f66067a064c6ef013e01b43a2800d0e8619ec1058081014602ec0e0861303661c2c38486ff037604b406483df07e23024249818501a622bc0c785d7034a0ecc0ac85b31226245c45d884319320aa2064c1c100da184c37e87eb12ea25f4448884301923b042e785b2819306cc0dd81850192034e0c287b303fd0326309825b035e0d7405f8e590b65028e0e0809f00da06cc0518003013e01b40e0861303761c2438580d31276224433d820b01261bf437d85b304ca099c2e785d7023216ec3f081af08b604cc1ae80c909fe3574158815c81a7224430987430e8a1bbc06985d7035e0d7409985ba81a71d0c3a286ef0b6e04cc098821e819319ec11f40a392ea31ca04fc67b0126082c37e8801013e02045fa80c918dd027e33d81dc800b024c7f48f430c2205ac9218b2514ca3d6c3828703091a0012049c19d0dfe05da033c65d1a2201a201ec7010339006e00d8007004208fa00dc23f007a006a031c1eb013d010e02182631365010e09a812b0e360a6201ec00702c2009e38b829c8037058400d8a99030a02245488a9f04922a7440184a9004e1bf45fd8171000e024c54a800319e224f44408f7104c62952013c5b91531006e04481850c9e047c5488a9f04922a744ca806b01a600f400d804314e20b743d68a95015e018c3de896112b2258c4b28ceb180a21044918843046a028c7f4802704021a7c74a8c810512019c0cb85d703060faa021c06b059a02240c2864f023e2a4402186e314aa093c0d387bd12b2258c42089230f5a193c0c28a9500c63fa465f865c8037034c01e806b049206140448a910c9e047c2b9801b0f7a010c4b18a55183e248c0d3810d014e1eb454a81a30272173c6ec40d380d609240c2808915222a7c166811f153a0b442b987bd12c2258c499892300361b8c06985950b16295454981a70ba2197c294916f096d034e4b1892312b221042b9864f030a2a540318fe90f26121454984b70b3e14a461f8a54803709240c2808915222a7c327811f0ae61ef44b2884312c6248c4ac884112c2301454e899500d629c416e817d152a018c7f480270c3e122c16a859f14aa069c41d89af001608e410c80d30cba139400d81230baa0a1c1da42d5a16a06120bec0890b2a1ebc0be42d18f5a01ac124818501122a4454f82cd05a229c43278a95015e412c4b0895919d621047f48485096a14a45148e9485a3193c3718e35097a13cc5a98006859b061423f90b481130584044823e85470a8c0cf833303850b0e3b584e70edd0b060e3844c84f717dc13d42bf80be491a004c009006d09a64028268857316b430440138b5a004a00ac5ad00290ade2d684d6856716b426a42b18b5a1362157c5ad0c8500962e58024855b170c01242a78b8e00920a0c14100490a962f58024852b17bc01242938be600920a1c14300490a462f68024851f133c012428d8be20092142c63d00490a0e317802484ff18b4012427d8bce0092129c5e3004903de12980f684f71f543884277a3060a0213ac29f139502462cb8090811b08340464271866648a2024c4030091000600085e483ef0f140fb40398dae)))) (q (q (ReplayFast.packedGroup 6 0xf1404d806d0f5e00fa065c03f00ce03f2056c0d10175026e05d83a302760f9c70988db11b222245ef8c330c26051a033c181038206cc0048fdf00da019c1d183c51aba02ec06e83e71c26476c0c6406780ba05dc7ef806d0eb607040d98181034e00fc0dd87e10e3e2fbc38e8155018a0c341848355038607cc7a0801710a6063408d81c700ce02ec765821d0ef6026a033ce3712ee25e44bd887b03aa248c27280668137049c1cf8f1902860f7c15b82af171a032a01fc0ef01da01b47ef803f0bee3e447d488030226357427c84f5062a030c17a403f81da01b47ef819d009603bc0bb819f036600240e08101185a0f5408280fb0186036c0e1823d05ba167c79e855703a611ac341892b124e2274421894b046e3114672809b007e14ac05641058202173c0e080ed00da01ac0cf81b3030206e467c410181da01b47ef80ef0226040406180f9057e0182080c0ef01da01b47ef8113038201ac0cf81b3030204040c682bb121a219c0a780a7057e018423d8558820304c4076c04b033e06cc1f680ed0276033a076cc25033e06cc0e080ed0b9e0a4462b8613020103b60d9819f038204140d980090382067c1f680ed179e04d2082c18d0c8a465c0c040ed92fa210c7f28181034e10c41d180ed0fc103be04680ef00d90236106814d011a07dc0628bfb22ee1f84240811481df01740ce819f03660fb4620897d108618cc3f281b3001207040fb81ad0176021c1d18d5d1c2605440c0405d8e2e08348bb808d0fc2017402f8305198901663ef8bef03590026004805901de05240428105069e0482082c79114c903fe06180f988f6051202cc05901df03bc00440598366002419481810696070c0b380591aba0184062830880b30ca400481b303020d2c0e18167185a016402e8009036606041a581c302ce30b407c80910fc201745f780fd8f5e064a07cc0fd08f603e207ec3c5017600240d987b302f61bf464a819d0e621ebc068806c81f30f1405d80f9074601741948009036606041a581c301fa1ecc0b38c2d01fe04143d7806d07ce03740c680910382046c026897b12fa248c421865d086614a416784fd0fb606b437481170f0e085c28f875881fb06cc00480fd03860d2c0c080ef8222030c2ee859f0536357461680ee81fb00241948167185a465c3d7806d0f661ed402c818d018a024403081c702ba05a40d6871d0fc216f407e41698fbe2e6c1e2811880b30c2402c855882cf0f548df415d83561ecc006404f818a0a441e28e7b009e1f7c084806109de11d47e982ac801305a4004815c81b70f5406d415d85462d740d9414785220e8c32787e50c1e186415682a7028e04b40d683cf173e13ac2ac8e231b760e2c56140b5816a1faa0acc47119b502d644c860f05220ab425f90e900421ec480e888b0169051e3ed87df053e0ab41538b9b2389045e374825482133e6403a40398072011a05ecdc70fce02f405d40e98046001a01cc2570dd20bbc16480e90e9600e2059c6bb0d72070a000c795000102a612987ca80030bec01080230376012c0bd819d030206340e1806d0e621aec0b08633038e070408d814b112a3e74811897703fa08041148877194e3d6c00080a88067067435d873100da06340c081c70382046c0a588951f3a408c4bb81fd040200b61148877194e04247ad80008047008423f86e302b205740b386330046071c2a98dd9014e06f45b186910dfa2fec3908e2303a60de40aa814702fa05ec0ce81850302063408d8731005a02cc036818f1b6100b60e081bb0366064c035802d01760aac0198c871cee053a016c3a5022e0bfc0168939116d064e0d687de82fb051c0b3847f0dc62d8c010815902ba18cc0e3817c828f00840ac815d02ce008c371847f16c606f439086fd0c66089433d81a103ca047c18880b30f2a473c54e8aa5152a064c0a341a1804205640ae816700461b8c23f8b63037a1bf4319817b033a06140c0818d03821cc41a081b3016601b40c9c895031f25d40c1c93b027d05f63ca801b02e3092454e8aa5152a2a6426687bc82cf23c40b0415d8dc6114a0acc6e30b0504e63ca81530c262a62049c075124a13dc13589508103010c003406985ce0b143c44051850619c2027c27d1d81012e003804b0dfa165c028820b02ee024c2fb804f0aa611ec6ae879f030901460258043007a18cc140404b8dfa01a40bb805100da02040bd8139007a06741408731000e02940d987af033e11fc0ce817b037a1a4c02581c303a6195209cc06902ee1bf47fc800682631eb4036412f8b6638ec32c40bf86120c340f681c4810301443d5806c80c71e840404051800e0144097828080ab080c8e6405180c6014437e80550fc202fc5cf405580c6014403481770dfa1f841e78b9f07a612042ac8f53037a0152031c06902ee00840bd81c10522184c2e7810118250146034812f027205ec00681c1036604c44be884312ea24ec44889771956014418881cd0502018c2e781530521018e14081770fca1bf40314051850206cc0bb87e50dfa067c02880bb1a12070c01180638fb63fe40d640518fca08140cf8281036605dc0e081bb0dfa07dc1638185048a06b412d828b17121d6c02881c309b6138c7c3825f0fc2018c616413980d200840bb41358f6205ea098cbcf18260fb40e6412f807a01a40bb86fd1ff104ae010817a8193) (q (ReplayFast.packedGroup 6 0x1246858059037e0174884403f8056012411f807311ee00fc3c88977203a2acc5328aff10f63592039c00900cf037403c402b809200241df823f06ca246411782e3136230b40158331014601d46c38077002a05ac20d82ad0f22183c5598a65067a03d202ec3f3016901662228ac6809301cc0038049047d00fe6858621007e2b0a027c9851882183c1ef82ad07763bf201fc733007d012603e8008807f371c09e40378012205c2fb8057013e25bc1ac829f1dfa2e7c08c88ca806b012c2c64027925a05ea012ccef1531007e14784fc80370b0c00d40098012001a00dc0d70edd002600f80090366006c013802102f606740258023006a070a00dc009003e008403681b300960034056801f004a0b1c11181ac801300dc0048795003500de090801f044600dc0048025003e08540d682c700461e5408f8a9f153a0bc454783e712d21ed405740378042007a015cefd03ad00960048633047d007e004823e802f000c3ca8bf70de9002600b8d5d0bfe03fc00487af0055002601280171aba03742ff80d1078a0e8c00f800902421e440f08a6516322bfc01f8ac88057005c6ae85ff01a20f1400f802b00d6009406e80c10f222bfc30880f68057005c6ae85ff01a2007c01280dd016d00a606f8554804b036c00bc01f0012005c0358fdf011a3ea401280c30bba167c01b8f3d03a600a42e78c2d04f2078c2ab8471012a1eb4060823d015e1ef43c8895b12c225944da8add15fe2acc5938a8120fa22446028843179a184411888c90b6607ec05c4029818603fc92087e0804b005c3d78025002e02347ef802901da30b2014c7e10ab211ec0768728804b005c3d680170f5e005c7d4801f011a3f7c00487ab014e071c0b584ae802f007c00b80c30bba00ac1208f3d00ba3d0401285cf0522012401487b103c23ddc3c89078805340c4043802880930f7c78c849a804b465c00bc017005601740128c2d00921ed40764049804a30b414885cf002e00ac02e801f009246fc07e81c700061e4458c901d021604ba024c0b7003d009600b8853002e00ac012804900ba007c004821d232a013c18483550f66014406090310f22256404d904d17d5013e2aa855909420c3418481c504761abc0bf40498056064a012c0170056017400f80090fbe1f8402785550ab206b43bc877308e212841868025028605040ef81cb0d5e0144818879112b2433c5f88b24804b00946e982a6805717dc5e24017802e1ed4015805d002e01642e7829100ce007c04181e10f620124043c97511221e440a986131631020e2a8829101ba02c40f881db00ea1ba424a826d0a6e0acc234406780ba031406e8061003e0854060861301d5016601580c5009d01467bb87bd009b1e44126404980ce4472015c0c5002e0374030858b0bee03cc01580490f6a020c00f86330bee40c43d8849b0836000c038878a809309bc47a8049002500ae2fb8e4701ba01842c5827f01be014447a82ad011e065467a4017803e002400b81c70056017406585cf052230b42ff85510a9a46fc022808701fa016402687bd0d621e4409084bd16324074564852907ed01360e3895912c62f7c4208923009a03343688ea11a89016600f801700ba032c2e78291005630b48df80fd038e17fc2a8854d008a021c00480b100ea03e43de86b100b23dda07cc95b12b2258c4488bdf124603e406640fd96462b9c5968a6f1516026c22e40f98052188477140cd95fa026c16040879c6a1ecc0b7405d810e01740d640cb818a005c027c0cd03250136889802922160e12015c017038e031400f800900561ef435880b717f6251a015c017038e25644b18bdf16ee248c01585cf0522013416f849b013600a407c404d802e00ac4ac8bdf052201342a685ff016207c403a81db0dd201640bf404d842a013c0268ad6805725645bb8bdf018a00ac16f849b019603365f787e0819702d410a40b78f22078453280b715fd01664ab81590a6e0aca015c0591d81005e00f80090bee165c079801701be18cc06680fd184a032c11e87bd12b22f7c01581e081fb17dc2cb801f002e037c81881d90c421e4407b40df823204342a940178bee165c07980c5002e0244028c26f11ea012409386f9002614d402840178012007c2fb8ec101be3b642cb80f3018a024400b805f03c609bc47a80490322004c03f84d304360ab40b5860f019a40c43de8be1137103e681a865881df106400a40ed861a078c18681e90455026e30886131611019e30991128057019c56b802b15c1019e0338b031cc22b0a033c6211c6e00ac566404f8c424542026caad16060fb46204029913200a457e403f87ce4364026401f807e1ebc0d9804b009e17dc0e0803f185a0f5400f819d041a46fc11e81c305ba0a4403686132045007e02785f7038206cc01f8c2d07aa17740c081a70522173c7ef806d0c26019c0c681c70b221964097891f1236131c262887b17be351414b82b5003d019e3da803e809f019c01f81b30136013c06dc3d507ae0242068cd5d078a1c8424081150ab1013e0ce8fa900da18cc0bb859701e6013c05d83e723e6070c065c1df220d013e0bb8fa900da04ec0ce8113009e070c69191f312960f7c49d91ab1e31013e7d4835502ce441c0ef83090212149c0518015009d026e6128067807e019c06185dd01f23572033c009036607040c080670196) (ReplayFast.packedGroup 6 0x3c0158009048e004435e8067187225dc44087bd0ae600c201dc0070f1e00ac01d808f004a002405a804900b2314410180b98046004205ac05100121e3c01280b50076023c01580330d72021c0bc80390f6a005c301857f1919021e01486130fce25dc44080870f7900ee0038009008601443c780090abe004405a8025001e00ac01486130172012401d8cad141902e60498008816b001c00480a90f1e02d4019802500560024038805912d2021e04380b9013501c6028804d005600cc35c808f004a016c0fc8481054a154c2b987bd12b22f7c3f380b100e102d6004878f001e001c028802b0abe004401280930169007e0288481054a15642a98bd5132e12c400f8074818301443938946812701441a98d871365016e028835300b60f348ce9205057900be0288589124a254402f81f9079607bc40f872705da0d7c15081cf210e024c0cd802f134e15444d081b10efd02f60288e4909f6048a05cc05106ce163c09240b780a2165c07940b5884a0122058c2a51d0502be17d8050815b008400440a58db6162c037847f1c9205cc25e853d000100de3c98036814700ac0388c12813f0a541528060813b124c19183f90fd1000600082b88137000412c40998002055a04bc001026d02560008276811f0004366408d80021b62045c0010a1d0226000860c810f000412840838002403203ec001245501e6000840e80ef00048954073800244fa038c001207d019e0008e2880c700040b2405d8002428202cc0010311015e00090ca80a300040b0404f80022712026c001033101260008aba808f0004140403f80022b9201cc00114d900de0008af68067000459c402b80022cca014c001164100960008b40802f0004583401180022a22007c00115a100160db80048013000404e4005877a00aa000c049000a001c2888005000e003c00483cf0066005c01c8291000206743f0819f009601b43999051030200440c7804e802300440e18291017600a404c858b0319003e0048bc9001d005e01b8177038201b43098017033a00944c24017802e001a01bc00700122f2400040058012022411f800500da001c0e08011038600cc0cf8009084e005c0ce813b006e261405e8613052100de4bb8ca716be04aa002c009006e0012019c009006600fc1a9800700120f3c40a90511b0e062a01bc037047d00fe019823f001200de40a8717020d00ce000819d038200fc007806d0276012c0268001009600fc007806d006e00242d181ef1df6029c1a983cf0022070c0ce80c90f661ed43f0817b02361c840598f9d0116408c1138032807f00dc0008009030a00fc0528062807f00dc00081c1033a01b409d804b007e0634023804d8c26063c4c2404780b2001a01fc00100da012c09d81c1033a063c6a64037806e00040bb81c1033a01b40128d4d0f6a0632008c011000d00e60048815007d0046008801797920022008c0070046000400b80110f5e01b2008c017000205dc008818d033a00240038003047e1b241e785a3237e01e449f81df185a25e40728d4d0b2e070200bc001002e01b401bc23f001f000400483cf001d005e000819d002e05ec0bb8011031a001c01b8039038100de000819d033e002440b80370bee188402b80bb004a05d200bc0010012005c0368371047d005e0008177002e0704008818d033a00e66a6802592ea24ec08e4017804a08fa008c009002e20543d6804d047e1c5c00880390f62011a008c009102a1b7438b85710a960042026c009102a0f3c4cc83ae80731ed401c404780120bbc374881518622e7c023863b0fc6081c16588aa802300241778815002218ec75682cb0a7e2e7c3368096807f027c38f8bef01922f4a015c15f08a9005e0268016804b002440b84aa802f001c011823e800300240008005196e169c003802500120004002880508ae098400b832906a61eac3c88b251566490c540801900a100960048001000a09a45dd8365004a09d40304025801200040028cb717760f3c0b98e711a35005e0048bbb196e098413d400580120224000c00700021444002400180020782002c243000300040028065001100160038017000200141488e18802f001c802800101f60124004802b0622492c30980030f2a26545fb802512ee25d443d8891127604e42dd80170bae04b406987b5081221bc0578a95151e06ac6fa813301c500ae01f80490f2a2a345388bf7004a1b144bb8ca7110232cc8398a9d0f6202ba000c007000a1444002804900560a4401f83d108fe391c000402b800a0124015803f07a2008423f80011c8e1d1c2e78975112204e2000c0af004200040b840598522392201fc023000900ae024924a800b23dc0158009047e0f3c00285dd168500160158049000a08f43c8824d14ca2a041a887bd12b22f7c4c287b5203900160158009047e0d4c77d83cf009246fc3c889b5163209345e087b302d6013480e8aff130a25dc4ba897912f6001c001887b194e24ec675892300f2042461686f5000a00fc1478118809b00240338006807f00241ad83bf07fe102469b8143089e46dc03082cf051a01c43b5402b801200ac032823e805723dc223802b1b0a08f40248791049a2a043de896112b224cc5ef8b5f130a2c943d8901c8057001c024804d001200ac01f82910052162c02c8975127608fc1e780770fc2106c37e813e80b3))) (q (ReplayFast.packedGroup 6 0x704073800700160004006819f038205ec036873700c6003c0c08013031a046c0e38d4b18d1005601181c28027002c002800100c611fc0bd806d0e6e008c058806f0386034c10186fd042600460c1892e801b0014000804d00c6016c068800700020014005806308fa07040bd806d0e6e003c042801f01620a940c081c7038602cc37e818d023615646aa8db1014e0b4c0a58f9d12ee07f4113802c80170014000819c800b001c05680070012010c0008003001a06cc002806b03821754004800b0236038448e803b0002046c0e08181038e323a006c0090102001c00080050016002406481c302f61ebc0cf80030002046c0c6806b038217540a989131956003c02a818080171eb4002c007000600040068005001201b4073804303810016003800b00121b6c23f800500c1002e000806d0176002c00881b2801b0004006806c8017001c000806d001a002406481c3017605ec049819f07e6080c628800106520ce4005818080230f9c025800d019d000e02380018002014c00440018012000c000878f00561ae435e8033002200c401b400581160302001c00700120084003878f0006005400b40038f1e004c046800500061ebc0248041007200fc01580091ee2006405c40158f5a000a009c78f0002001400480310026027c03e801b002a005a00dc009000200140188013013e12043c7802b00061ebc02480110406010402280390afe036475a84850db6378a00ac00900ae0192002c78f005600040018009080a025400280cd0022097c3d7808d009232cc0b6892e8027000400480030f5e01040e2805100d602fc052808b009e004c19880ef0141004e0358399073609cc050807b002900160008003080a03340628079001201043d6880900262f440658089016e345c09487fd00fe0b9c68a80ab0cd20014393908e8027000c4048001080a0334062806b0012010400d8163030e34dc3938013002a02bc034827300ea02da00dc07908aa345417681290112022c6624003800e0024010878f004a00240158003007e006c019801d009209c405c401d8006006c3c78033008200e401f802b004a00743da80171ee22f84301401d801202a43c780410072000c01f834f004a026c3de895917be1ed4051401b80020024018878f000600fc01580250036012402e8ca9188d006e00480030f1e00fc012804100721ed400b8f7112b22f7c02180a280071e3c02080090002025402c80110056009401c867b005e023c00d805f0092080c02e8083125e24dc49986270c4a24ec44e88c712c225e404e800300e6224c18d86fb003a040c119405f80121e3c012802f011e0104000809500b2006c04380450132019c068401b805e1e3c020800900020254012801b00ba24cc4b080730152026a00dc0410002025402c801b00e100be3c780410012000404a8059004a024c06b802f00ba026c21440578b1202f403b405180be015c061403180621b7402880c70e4e022c05a40d7812605fa030c559054a0a5405a805700c10146107805081a7066c02840bf817e0142057c15b00a10076057801c81a307e402840cd9b160142065cf3100a1021604280508193157c02840c5906e014203ac07500a1030e7888050817b249402840b79a8e014205ad08100a102960ed8050813f2e9c0284099872e014204bcd8700a10256694805081230d4c028408b818a0142044c30d00a101f61e0805080f30ee4028405783de0142027c1e700a100c60f6805080030004018804f00ad01de2c4895080cf01442fa85970042392429d825d016e18a46ba81e722d24152018c001009e00c43c7805880cb02f4058404f800e0024027802280b300441a88038809f013c02c80010f1e00fc19b804880b3013c000809700af1e3c01f834d0021013e3c78001006200e41a88011067a025c024401b80a2094c2cb80b70aa6155423d905a80170144061830b03de027c028800b06120f3406040018012014c000400b80a215642aa8689175100063c78041009e005c00d800b0002001c01c8057007e00cc01586b90afe1ef44b0893319d6165c004802308fe0044022808d011234bc74a4057800e202c01c857f006600ac35c85970f5e012406c8009004611fc008804500aa080c46188c51d6a24cc43084850946158c25a872f0c1e14d403c87fc809f1eb400d402980be0242000c78f0082006c00580390136001c01580330d721ef44ac8841001200a4035847f0f5e012415d8017004639242c580bd13ca0002020c0090077001c007c0510186167c6fb400b809e1e3c020801b005601ac014800f00221af401d809512c225644b189331082248c7fa80090136022c01c80290eb61b6c0038583002e18440058d11021e026201dc0090db603c2007c78f0052010400d80570136002436e8039007e003c035803b0092001c2c1870d002d015e0288c9100110106020804f81020022020c78f00360144014802b00d600c401c80090abe004402287af0092001c05281c9002d00ee108805080630194028401b801200ec3c7802b001e009402b8031011e00cc03b86b912ee25e44be8007194e33ac42184a30d42008c01986b9007e013c008807d1d2a36dc16e82010516140c1d48197003500c6028878f0062012400380250076015c007802b0012019c21280cf00221bf4020403180a21e3c012803b007e) (q (ReplayFast.packedGroup 2 0x2cc16e800f01aa00d2006c00102f6002400680050002002c001819f0e6200f400981c301660044659400d8f5e0014000800b000605ec036873700c600340cf803d0026070c05980111b65004e00280e8801b00040068063000e024404b802901a1003e0028003000200f2006c00b000600040bd806d0e6e) (ReplayFast.packedGroup 1 0x480070042001c00280010012005400180050002002c01e800f033e003401381b2801f002c0008009001a06cc0bd80850386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471854 : (runProg 6 (evenMask 217) (s2471854,get4 s2471854 0) p2471854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h53 h58 h64 h100 h123
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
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
  have good : Claims4 f s2471854 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3292,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z3968,Z905,Z905⟩,Z1562,Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3443,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,(R u58 Z2559 58)⟩,⟨⟨Z534,Z3710,Z534,Z534⟩,⟨Z1307,Z4126,Z1307,Z1307⟩,(R u7 Z1962 7),(R u53 Z2755 53)⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2235,Z2905⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3311,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z3986,Z949,Z949⟩,Z1584,Z2394⟩,⟨⟨(R u65 Z399 65),Z3515,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4060,Z1105,Z1105⟩,(R u100 Z1827 100),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z574,Z3761,Z574,Z574⟩,⟨(R u123 Z1355 123),Z4145,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u71 Z2002 71),Z2796⟩,⟨⟨Z749,Z3913,Z749,Z749⟩,(R (R Z1480 u89 89) u125 125),Z2265,(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3337,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z983,Z4004,Z983,Z983⟩,Z1620,Z2424⟩,⟨⟨Z460,Z3575,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4079,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u53 Z1860 53),Z2660⟩,⟨⟨Z613,Z3808,Z613,Z613⟩,⟨Z1387,Z4167,Z1387,Z1387⟩,(R u100 Z2054 100),(R u53 Z2819 53)⟩,⟨⟨Z790,Z3933,Z790,Z790⟩,Z1512,Z2311,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3388,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z4023,Z1009,Z1009⟩,(R (R Z1661 u41 41) u49 49),Z2464⟩,⟨⟨Z493,Z3618,Z493,Z493⟩,⟨Z1186,Z4098,Z1186,Z1186⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨(R u6 Z653 6),Z3862,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,(R (R Z2191 u41 41) u59 59),Z2869⟩,⟨⟨Z875,Z3950,Z875,Z875⟩,Z1535,Z2342,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3299,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3974,Z913,Z913⟩,Z1566,Z2379⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3465,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1758,Z2583⟩,⟨⟨Z551,Z3721,Z551,Z551⟩,⟨(R (R Z1318 u89 89) u122 122),Z4131,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1971 7),(R u53 Z2759 53)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u25 25) u61 61),Z2250,Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3315,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z3990,Z957,Z957⟩,Z1595,Z2399⟩,⟨⟨Z424,Z3525,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4064,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1836 100),(R u123 Z2628 123)⟩,⟨⟨Z578,Z3778,Z578,Z578⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,Z2011,(R Z2802 u117 117)⟩,⟨⟨Z761,Z3919,Z761,Z761⟩,Z1484,(R u100 Z2269 100),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z989,Z4010,Z989,Z989⟩,Z1626,Z2432⟩,⟨⟨Z469,Z3589,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),Z2675⟩,⟨⟨Z622,Z3826,Z622,Z622⟩,Z1391,(R Z2139 u41 41),Z2824⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3937,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1517,(R Z2326 u125 125),Z3095⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4028,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2470⟩,⟨⟨Z503,Z3632,Z503,Z503⟩,⟨Z1200,Z4113,Z1200,Z1200⟩,(R u70 Z1935 70),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1414,(R (R Z2196 u41 41) u59 59),(R Z2880 u64 64)⟩,⟨⟨Z882,Z3954,Z882,Z882⟩,Z1539,Z2359,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3303,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3978,Z925,Z925⟩,Z1571,Z2383⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3479,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4050,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1769 u36 36),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z555,Z3735,Z555,Z555⟩,⟨Z1322,Z4136,Z1322,Z1322⟩,(R u7 Z1978 7),Z2766⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R u100 Z2254 100),(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z3996,Z973,Z973⟩,(R Z1610 u64 64),Z2411⟩,⟨⟨Z447,Z3546,Z447,Z447⟩,⟨(R u7 Z1127 7),Z4069,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1842 100),Z2647⟩,⟨⟨Z590,Z3787,Z590,Z590⟩,⟨Z1379,Z4155,Z1379,Z1379⟩,(R Z2034 u36 36),(R u53 Z2807 53)⟩,⟨⟨Z775,Z3923,Z775,Z775⟩,Z1492,Z2291,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z4014,Z995,Z995⟩,Z1635,Z2446⟩,⟨⟨Z477,Z3602,Z477,Z477⟩,⟨Z1168,Z4088,Z1168,Z1168⟩,Z1889,(R u100 Z2679 100)⟩,⟨⟨(R Z630 u69 69),Z3830,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1395,Z2161,(R Z2853 u117 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3942,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2330,Z3158⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3424,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4032,Z1041,Z1041⟩,(R u100 Z1721 100),Z2483⟩,⟨⟨Z510,Z3645,Z510,Z510⟩,⟨Z1210,Z4117,Z1210,Z1210⟩,(R u70 Z1944 70),(R u53 Z2710 53)⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,(R Z2218 u105 105),(R Z2885 u64 64)⟩,⟨⟨Z892,Z3960,Z892,Z892⟩,Z1544,Z2363,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3307,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3982,Z931,Z931⟩,Z1576,Z2388⟩,⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4055,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1777 100),Z2600⟩,⟨⟨Z566,Z3756,Z566,Z566⟩,⟨(R (R Z1345 u25 25) u59 59),Z4140,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1994 71),Z2791⟩,⟨⟨(R u71 Z732 71),Z3909,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),Z2261,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z4000,Z978,Z978⟩,Z1616,Z2419⟩,⟨⟨Z453,Z3564,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4074,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1849 100),Z2652⟩,⟨⟨(R Z602 u5 5),Z3801,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1383,Z4163,Z1383,Z1383⟩,Z2045,Z2813⟩,⟨⟨Z784,Z3927,Z784,Z784⟩,Z1508,(R (R Z2301 u41 41) u61 61),Z3052⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z4018,Z1001,Z1001⟩,Z1639,(R Z2458 u64 64)⟩,⟨⟨Z484,Z3614,Z484,Z484⟩,⟨Z1176,Z4093,Z1176,Z1176⟩,(R (R Z1904 u69 69) u117 117),Z2684⟩,⟨⟨(R u6 Z638 6),Z3858,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R (R Z2168 u105 105) u122 122),(R Z2858 u117 117)⟩,⟨⟨Z866,Z3946,Z866,Z866⟩,Z1528,Z2335,Z3200⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3436,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,Z1727,Z2487⟩,⟨⟨Z526,Z3689,Z526,Z526⟩,⟨Z1215,Z4122,Z1215,Z1215⟩,(R u70 Z1950 70),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,Z1422,Z2227,Z2896⟩,⟨⟨Z898,Z3964,Z898,Z898⟩,Z1552,Z2368,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3293,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3971,Z907,Z907⟩,Z1563,Z2376⟩,⟨⟨Z315,Z3445,Z315,Z315⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,(R Z2564 u49 49)⟩,⟨⟨Z536,Z3716,Z536,Z536⟩,⟨Z1309,Z4128,Z1309,Z1309⟩,(R u7 Z1965 7),(R u53 Z2756 53)⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,Z2236,Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3312,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z3987,Z950,Z950⟩,Z1585,Z2395⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,(R u100 Z1828 100),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z575,Z3762,Z575,Z575⟩,⟨Z1365,Z4146,Z1365,Z1365⟩,(R u71 Z2003 71),Z2797⟩,⟨⟨Z752,Z3914,Z752,Z752⟩,Z1481,(R u100 Z2266 100),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3339,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z984,Z4007,Z984,Z984⟩,Z1621,Z2429⟩,⟨⟨Z463,Z3577,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4080,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1863,Z2662⟩,⟨⟨Z616,Z3809,Z616,Z616⟩,Z1388,Z2061,(R u53 Z2820 53)⟩,⟨⟨Z792,Z3934,Z792,Z792⟩,Z1513,(R (R Z2323 u105 105) u125 125),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3390,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u53 Z1013 53),Z4024,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1670 65),Z2467⟩,⟨⟨Z495,Z3619,Z495,Z495⟩,⟨Z1191,Z4099,Z1191,Z1191⟩,(R u6 Z1915 6),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z661 70),Z3863,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,(R (R Z2193 u41 41) u59 59),Z2871⟩,⟨⟨Z876,Z3951,Z876,Z876⟩,Z1536,Z2356,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3300,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3975,Z916,Z916⟩,Z1567,Z2380⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4047,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,Z2586⟩,⟨⟨Z552,Z3722,Z552,Z552⟩,⟨(R (R Z1319 u89 89) u122 122),Z4132,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1973 7),(R u53 Z2760 53)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u25 25) u61 61),(R u100 Z2251 100),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3316,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z958,Z3993,Z958,Z958⟩,Z1598,Z2401⟩,⟨⟨Z434,Z3531,Z434,Z434⟩,⟨(R u7 Z1120 7),Z4066,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1837 100),(R u123 Z2629 123)⟩,⟨⟨Z579,Z3783,Z579,Z579⟩,⟨Z1376,Z4151,Z1376,Z1376⟩,Z2019,(R Z2803 u117 117)⟩,⟨⟨Z763,Z3920,Z763,Z763⟩,Z1485,Z2272,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z4011,Z990,Z990⟩,Z1629,Z2433⟩,⟨⟨Z472,Z3591,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,(R u100 Z2676 100)⟩,⟨⟨Z625,Z3827,Z625,Z625⟩,Z1392,Z2154,Z2838⟩,⟨⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R (R Z2327 u105 105) u125 125),Z3096⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3413,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1031,Z4029,Z1031,Z1031⟩,Z1693,Z2471⟩,⟨⟨Z504,Z3641,Z504,Z504⟩,⟨Z1202,Z4114,Z1202,Z1202⟩,(R u70 Z1938 70),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R u123 Z2202 123),(R Z2881 u64 64)⟩,⟨⟨Z884,Z3957,Z884,Z884⟩,Z1540,Z2360,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3979,Z926,Z926⟩,Z1572,Z2385⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4052,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1773 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z556,Z3737,Z556,Z556⟩,⟨Z1330,Z4137,Z1330,Z1330⟩,(R u71 Z1988 71),Z2768⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R u100 Z2257 100),(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z3997,Z975,Z975⟩,(R Z1611 u64 64),Z2412⟩,⟨⟨Z448,Z3547,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4070,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1846 100),Z2648⟩,⟨⟨Z596,Z3789,Z596,Z596⟩,⟨Z1380,Z4156,Z1380,Z1380⟩,(R u100 Z2038 100),(R u53 Z2808 53)⟩,⟨⟨Z777,Z3924,Z777,Z777⟩,Z1493,(R (R Z2297 u41 41) u61 61),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3376,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z4015,Z998,Z998⟩,Z1636,Z2450⟩,⟨⟨Z478,Z3603,Z478,Z478⟩,⟨Z1170,Z4089,Z1170,Z1170⟩,(R (R Z1901 u69 69) u117 117),Z2680⟩,⟨⟨(R Z631 u69 69),Z3831,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1402,(R (R Z2164 u105 105) u122 122),(R Z2854 u117 117)⟩,⟨⟨Z845,Z3943,Z845,Z845⟩,Z1523,Z2331,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3432,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4033,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1722 100),Z2484⟩,⟨⟨Z521,Z3661,Z521,Z521⟩,⟨Z1212,Z4119,Z1212,Z1212⟩,(R u70 Z1946 70),(R u53 Z2716 53)⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1419,Z2223,Z2887⟩,⟨⟨Z894,Z3961,Z894,Z894⟩,Z1547,Z2365,(R u123 Z3242 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3308,Z35,Z35⟩,⟨Z937,Z3983,Z937,Z937⟩,Z1581,Z2389⟩,⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1778 100),Z2601⟩,⟨⟨Z567,Z3758,Z567,Z567⟩,⟨(R (R Z1346 u25 25) u59 59),Z4141,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1997 71),Z2792⟩,⟨⟨Z739,Z3910,Z739,Z739⟩,(R (R Z1477 u89 89) u125 125),Z2262,(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z4001,Z979,Z979⟩,Z1617,Z2420⟩,⟨⟨Z454,Z3566,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4075,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1850 100),Z2654⟩,⟨⟨Z607,Z3803,Z607,Z607⟩,⟨Z1384,Z4164,Z1384,Z1384⟩,(R u100 Z2048 100),Z2815⟩,⟨⟨Z786,Z3928,Z786,Z786⟩,Z1509,(R (R Z2302 u41 41) u61 61),(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3384,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4019,Z1002,Z1002⟩,Z1640,(R Z2459 u64 64)⟩,⟨⟨Z486,Z3615,Z486,Z486⟩,⟨Z1178,Z4094,Z1178,Z1178⟩,Z1905,(R u100 Z2685 100)⟩,⟨⟨(R u6 Z641 6),Z3859,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1406,(R Z2169 u122 122),Z2859⟩,⟨⟨Z870,Z3947,Z870,Z870⟩,Z1531,Z2336,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4038,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1730 100),Z2541⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,(R u70 Z1951 70),(R (R u53 (R Z2726 u49 49) 53) u61 61)⟩,⟨⟨(R u7 Z688 7),Z3885,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1423,Z2229,Z2899⟩,⟨⟨Z900,Z3965,Z900,Z900⟩,Z1553,Z2369,(R u123 Z3256 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3294,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z909,Z3972,Z909,Z909⟩,Z1564,Z2377⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4044,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2579⟩,⟨⟨Z537,Z3718,Z537,Z537⟩,⟨Z1312,Z4129,Z1312,Z1312⟩,(R u7 Z1967 7),(R u53 Z2757 53)⟩,⟨⟨Z709,Z3899,Z709,Z709⟩,Z1431,Z2239,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3313,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3988,Z951,Z951⟩,Z1586,Z2396⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3522,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1113 7),Z4062,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1831 100),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z576,Z3763,Z576,Z576⟩,⟨(R u123 Z1366 123),Z4147,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u71 Z2004 71),(R Z2800 u117 117)⟩,⟨⟨Z755,Z3917,Z755,Z755⟩,Z1482,(R u100 Z2267 100),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z188,Z3341,Z188,Z188⟩,⟨Z985,Z4008,Z985,Z985⟩,Z1622,Z2430⟩,⟨⟨Z466,Z3578,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4081,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1866 53),Z2665⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,Z1389,Z2117,(R u53 Z2821 53)⟩,⟨⟨(R u1 Z798 1),Z3935,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,(R Z2324 u105 105),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3403,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u53 Z1019 53),Z4025,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u65 Z1673 65),Z2468⟩,⟨⟨Z500,Z3620,Z500,Z500⟩,⟨Z1194,Z4100,Z1194,Z1194⟩,(R u6 Z1920 6),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z664 70),Z3864,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,(R (R Z2194 u41 41) u59 59),Z2872⟩,⟨⟨Z878,Z3952,Z878,Z878⟩,Z1537,Z2357,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3301,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z3976,Z919,Z919⟩,Z1569,Z2381⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z4048,Z1079,Z1079⟩,Z1763,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z553,Z3724,Z553,Z553⟩,⟨(R (R Z1320 u89 89) u122 122),Z4133,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1974 7),Z2764⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1453 u25 25) u61 61),Z2252,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z3994,Z961,Z961⟩,Z1601,Z2409⟩,⟨⟨Z437,Z3543,Z437,Z437⟩,⟨(R u7 Z1122 7),Z4067,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1839 100),Z2639⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,⟨Z1377,Z4152,Z1377,Z1377⟩,Z2025,(R Z2804 u117 117)⟩,⟨⟨Z771,Z3921,Z771,Z771⟩,Z1486,Z2276,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3372,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z991,Z4012,Z991,Z991⟩,Z1633,Z2434⟩,⟨⟨Z474,Z3593,Z474,Z474⟩,⟨Z1158,Z4086,Z1158,Z1158⟩,Z1880,Z2677⟩,⟨⟨(R Z627 u69 69),Z3828,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1393,Z2156,Z2839⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,(R (R Z2328 u105 105) u125 125),Z3097⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3415,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,(R Z1715 u36 36),Z2476⟩,⟨⟨Z506,Z3642,Z506,Z506⟩,⟨Z1204,Z4115,Z1204,Z1204⟩,(R u70 Z1940 70),Z2695⟩,⟨⟨(R u70 Z673 70),Z3874,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,(R u123 Z2204 123),(R Z2883 u64 64)⟩,⟨⟨Z886,Z3958,Z886,Z886⟩,Z1541,Z2361,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3305,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3980,Z928,Z928⟩,Z1573,Z2386⟩,⟨⟨Z368,Z3491,Z368,Z368⟩,⟨(R u70 Z1095 70),Z4053,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1774 100),(R Z2593 u122 122)⟩,⟨⟨Z557,Z3739,Z557,Z557⟩,⟨Z1339,Z4138,Z1339,Z1339⟩,(R u71 Z1991 71),Z2779⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R u100 Z2258 100),(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z3998,Z976,Z976⟩,(R Z1612 u64 64),Z2413⟩,⟨⟨Z450,Z3550,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4071,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1847 100),Z2649⟩,⟨⟨Z599,Z3791,Z599,Z599⟩,⟨Z1381,Z4157,Z1381,Z1381⟩,(R u100 Z2042 100),(R u53 Z2810 53)⟩,⟨⟨Z778,Z3925,Z778,Z778⟩,Z1506,(R (R Z2299 u41 41) u61 61),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3378,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z4016,Z999,Z999⟩,Z1637,Z2453⟩,⟨⟨Z480,Z3611,Z480,Z480⟩,⟨Z1172,Z4091,Z1172,Z1172⟩,(R (R Z1902 u69 69) u117 117),(R u100 Z2681 100)⟩,⟨⟨Z633,Z3832,Z633,Z633⟩,Z1403,(R (R Z2166 u105 105) u122 122),(R Z2855 u117 117)⟩,⟨⟨Z858,Z3944,Z858,Z858⟩,Z1525,Z2332,Z3198⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3433,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4034,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1724,Z2485⟩,⟨⟨Z522,Z3668,Z522,Z522⟩,⟨Z1213,Z4120,Z1213,Z1213⟩,(R u70 Z1947 70),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1420,Z2224,Z2888⟩,⟨⟨Z896,Z3962,Z896,Z896⟩,Z1549,Z2366,(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3309,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3984,Z945,Z945⟩,Z1582,Z2390⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3510,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1102 70),Z4057,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1780 100),Z2604⟩,⟨⟨Z569,Z3759,Z569,Z569⟩,⟨(R Z1347 u59 59),Z4143,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1999 71),Z2793⟩,⟨⟨Z745,Z3911,Z745,Z745⟩,(R Z1478 u125 125),(R u100 Z2263 100),(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨Z141,Z3333,Z141,Z141⟩,⟨Z980,Z4002,Z980,Z980⟩,Z1618,Z2421⟩,⟨⟨Z457,Z3572,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4076,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1851 100),Z2656⟩,⟨⟨Z610,Z3805,Z610,Z610⟩,⟨Z1385,Z4165,Z1385,Z1385⟩,(R u100 Z2049 100),(R u53 Z2817 53)⟩,⟨⟨Z787,Z3931,Z787,Z787⟩,Z1510,Z2304,(R (R Z3077 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3385,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z4021,Z1003,Z1003⟩,(R u1 Z1647 1),(R Z2460 u64 64)⟩,⟨⟨Z487,Z3616,Z487,Z487⟩,⟨Z1181,Z4095,Z1181,Z1181⟩,(R u6 Z1909 6),Z2686⟩,⟨⟨(R u6 Z642 6),Z3860,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1407,Z2170,Z2865⟩,⟨⟨Z872,Z3948,Z872,Z872⟩,Z1533,Z2340,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4039,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1731 100),(R u58 Z2552 58)⟩,⟨⟨Z532,Z3696,Z532,Z532⟩,⟨(R u58 Z1287 58),Z4124,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1952,Z2753⟩,⟨⟨(R u7 Z694 7),Z3886,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1425,Z2230,Z2900⟩,⟨⟨Z902,Z3966,Z902,Z902⟩,Z1559,Z2371,(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z3973,Z911,Z911⟩,Z1565,Z2378⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3462,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1757,Z2580⟩,⟨⟨Z550,Z3719,Z550,Z550⟩,⟨(R (R Z1317 u89 89) u122 122),Z4130,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),(R u53 Z2758 53)⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,Z2242,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3314,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z3989,Z956,Z956⟩,Z1587,Z2398⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4063,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1833 100),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z577,Z3776,Z577,Z577⟩,⟨(R Z1369 u89 89),Z4149,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2005,(R Z2801 u117 117)⟩,⟨⟨Z758,Z3918,Z758,Z758⟩,Z1483,Z2268,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z4009,Z988,Z988⟩,Z1625,Z2431⟩,⟨⟨Z468,Z3579,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1869 53),Z2674⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,Z1390,(R u58 Z2136 58),Z2823⟩,⟨⟨(R u1 Z804 1),Z3936,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R (R Z2325 u105 105) u125 125),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3405,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u53 Z1022 53),Z4026,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u65 Z1679 65),Z2469⟩,⟨⟨Z501,Z3623,Z501,Z501⟩,⟨Z1198,Z4101,Z1198,Z1198⟩,(R u6 Z1921 6),Z2691⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,(R Z2195 u59 59),Z2878⟩,⟨⟨Z880,Z3953,Z880,Z880⟩,Z1538,Z2358,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3977,Z924,Z924⟩,Z1570,Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3472,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4049,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1768 u36 36),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z554,Z3733,Z554,Z554⟩,⟨(R Z1321 u122 122),Z4134,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2765⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1454 u25 25) u61 61),Z2253,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3995,Z972,Z972⟩,(R Z1609 u64 64),Z2410⟩,⟨⟨Z446,Z3545,Z446,Z446⟩,⟨(R u7 Z1124 7),Z4068,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1841 100),(R Z2643 u113 113)⟩,⟨⟨Z584,Z3786,Z584,Z584⟩,⟨Z1378,Z4154,Z1378,Z1378⟩,(R Z2033 u36 36),Z2806⟩,⟨⟨Z772,Z3922,Z772,Z772⟩,Z1488,Z2285,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3373,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z994,Z4013,Z994,Z994⟩,Z1634,Z2435⟩,⟨⟨Z475,Z3596,Z475,Z475⟩,⟨Z1163,Z4087,Z1163,Z1163⟩,Z1883,Z2678⟩,⟨⟨(R Z628 u69 69),Z3829,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1394,Z2158,Z2841⟩,⟨⟨(R u65 Z830 65),Z3941,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,Z2329,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3422,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z4031,Z1035,Z1035⟩,(R u100 Z1720 100),Z2482⟩,⟨⟨Z507,Z3644,Z507,Z507⟩,⟨Z1207,Z4116,Z1207,Z1207⟩,(R u70 Z1941 70),(R u53 Z2703 53)⟩,⟨⟨(R u70 Z674 70),Z3875,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,(R u123 Z2213 123),(R Z2884 u64 64)⟩,⟨⟨Z889,Z3959,Z889,Z889⟩,Z1543,Z2362,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3981,Z929,Z929⟩,Z1575,Z2387⟩,⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4054,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1775 100),Z2594⟩,⟨⟨Z565,Z3741,Z565,Z565⟩,⟨(R (R Z1344 u25 25) u59 59),Z4139,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1993 71),Z2790⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1475 u89 89),(R u100 Z2260 100),(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z3999,Z977,Z977⟩,(R Z1613 u64 64),Z2415⟩,⟨⟨Z451,Z3563,Z451,Z451⟩,⟨Z1132,Z4073,Z1132,Z1132⟩,(R u100 Z1848 100),Z2651⟩,⟨⟨(R Z601 u5 5),Z3792,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1382,Z4162,Z1382,Z1382⟩,(R u100 Z2043 100),Z2811⟩,⟨⟨Z781,Z3926,Z781,Z781⟩,Z1507,(R Z2300 u61 61),(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z4017,Z1000,Z1000⟩,Z1638,(R Z2456 u64 64)⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,⟨Z1174,Z4092,Z1174,Z1174⟩,(R (R Z1903 u69 69) u117 117),(R u100 Z2683 100)⟩,⟨⟨(R u6 Z635 6),Z3854,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R (R Z2167 u105 105) u122 122),(R Z2856 u117 117)⟩,⟨⟨Z860,Z3945,Z860,Z860⟩,Z1526,Z2333,Z3199⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3434,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4035,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1725,Z2486⟩,⟨⟨Z525,Z3670,Z525,Z525⟩,⟨Z1214,Z4121,Z1214,Z1214⟩,(R u70 Z1949 70),(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,Z1421,Z2226,Z2889⟩,⟨⟨Z897,Z3963,Z897,Z897⟩,Z1550,Z2367,(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3310,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z3985,Z948,Z948⟩,Z1583,Z2393⟩,⟨⟨(R u65 Z396 65),Z3512,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z4059,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1798,Z2613⟩,⟨⟨Z570,Z3760,Z570,Z570⟩,⟨Z1353,Z4144,Z1353,Z1353⟩,(R u71 Z2000 71),Z2794⟩,⟨⟨Z746,Z3912,Z746,Z746⟩,(R (R Z1479 u89 89) u125 125),(R u100 Z2264 100),(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3335,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z982,Z4003,Z982,Z982⟩,Z1619,Z2422⟩,⟨⟨Z459,Z3574,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4077,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2658⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,⟨Z1386,Z4166,Z1386,Z1386⟩,Z2051,(R u53 Z2818 53)⟩,⟨⟨Z789,Z3932,Z789,Z789⟩,Z1511,Z2306,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3386,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4022,Z1004,Z1004⟩,(R u1 Z1653 1),(R Z2461 u64 64)⟩,⟨⟨Z490,Z3617,Z490,Z490⟩,⟨Z1184,Z4096,Z1184,Z1184⟩,(R u6 Z1912 6),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1408,Z2175,Z2866⟩,⟨⟨Z873,Z3949,Z873,Z873⟩,Z1534,Z2341,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4040,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1733 100),(R u58 Z2556 58)⟩,⟨⟨Z533,Z3708,Z533,Z533⟩,⟨(R Z1290 u25 25),Z4125,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1958,(R u53 Z2754 53)⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1426,Z2233,Z2902⟩,⟨⟨Z903,Z3967,Z903,Z903⟩,Z1561,Z2372,Z3291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471854 ok2471854)
