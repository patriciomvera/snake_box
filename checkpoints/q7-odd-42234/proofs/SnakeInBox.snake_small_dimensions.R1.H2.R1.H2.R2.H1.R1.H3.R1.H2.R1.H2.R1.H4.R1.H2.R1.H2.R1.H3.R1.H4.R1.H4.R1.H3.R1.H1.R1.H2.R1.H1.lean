import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1720445434923302974) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826474012186542088) (lf 11274616839) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933327044768) (lf 69825498701911)) (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 16644186232) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 66527500755045)) (node (node (lf 101715631349897) (lf 3440961) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 139652607492186) (lf 139100906021021) (lf 139100906021021)) (lf 136903762043081) (lf 141303419314385))) (node (node (node (lf 1122437) (lf 70927023841345) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 14630469639) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 1220629) (lf 3227925) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 126454038577176) (lf 62126769446959) (lf 62126769446959)) (lf 129207314768067) (lf 66528037642281)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 109964048269376) (lf 136901614297269) (lf 136901614297269)) (lf 8855446076609906933904) (lf 62129856929839)) (node (node (lf 8264866511433774596240) (lf 3408255) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738356211743) (lf 136354877866086) (lf 35738356211743) (lf 35738356211743)) (lf 52232909840411) (lf 1024053))) (node (node (node (lf 79791760605864921497911300) (lf 70926084087873) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082649251) (lf 17046683655) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 106390194929469984315408416)) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855234388183685070992) (lf 126455112319016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432133) (lf 1117020816129196200)) (node (node (lf 6241624093) (lf 3490139) (lf 6241624093) (lf 6241624093)) (node (lf 9150449853405433594024) (lf 126457259802696) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1540279456911376406) (lf 140203907735783)) (node (node (lf 99517413499043) (lf 12214902838) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 53332555816989) (lf 8121032793))) (node (node (node (lf 918828892453732484) (lf 141303419248833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 14227767313) (lf 12684992683) (lf 12684992683)) (lf 57729796874311) (lf 6778560549)) (node (node (lf 1253401) (lf 3359031) (lf 1253401) (lf 1253401)) (node (lf 1396149973103861798) (lf 128654940913716) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 3359083) (lf 6375612447) (lf 6375612447)) (node (lf 35738222026805) (lf 119861129461846) (lf 35738222026805) (lf 35738222026805)) (lf 48934106505241) (lf 62129856716849)) (node (node (lf 88858040197222780681601030) (lf 15435874309) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96718788228421268288241696) (lf 123709890928797) (lf 8389501021)))) (node (node (node (node (lf 1204359) (lf 17249067247) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 12214255623) (lf 101716168335525) (lf 101716168335525)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 17046839422) (lf 12819243183) (lf 12819243183)) (lf 58829979639883) (lf 62129454243913)) (node (node (lf 7969822190145161576584) (lf 3547567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953542185) (lf 109963645616186) (lf 35737953542185) (lf 35737953542185)) (lf 101553901283135817486237712) (lf 139104127639725)) (node (node (lf 35736342732825) (lf 3473785) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472877) (lf 131956428636256) (lf 139101174472877) (lf 139101174472877)) (lf 136903762026697) (lf 9445818464107210014928))) (node (node (node (lf 73735) (lf 70927023743073) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 819207) (lf 1400875) (lf 1400875)) (lf 918844288368394372) (lf 9371954918371161194702)) (node (node (lf 99516339626131) (lf 3424537) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 138548666662936) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1053962173263995074) (lf 132506789404873)) (node (node (lf 120409073901723) (lf 3211601) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297241) (lf 123158187999296) (lf 136901614297241) (lf 136901614297241)) (lf 121510599237781) (lf 69826572574767)) (node (node (lf 1335331) (lf 3539327) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 136355146301546) (lf 69823216705591) (lf 69823216705591)) (lf 1558297154224209946) (lf 2089209))) (node (node (node (lf 7379454313395251101828) (lf 141304359002305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 141302345490593)) (node (node (lf 47832446984211) (lf 3424553) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608667668) (lf 138549740404776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480325) (lf 59930564976683)) (node (node (lf 14832345243) (lf 3408225) (lf 14832345243) (lf 14832345243)) (node (lf 1414164371881812010) (lf 138551887888456) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14967054551) (lf 131407411994831)) (node (node (lf 810742502000967812) (lf 12885991488) (lf 810742502000967812) (lf 810742502000967812)) (lf 9371810785588751548590) (lf 105181121517887267174711324) (lf 17249018073))) (node (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 14630469649) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485861384) (lf 1612349146718330950)) (node (node (lf 84628054252196339615170568) (lf 3506487) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1396149973036613654) (lf 139650057355316) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 16040730831) (lf 62129722712165)) (node (node (lf 86441664369572614550798358) (lf 3539307) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221977629) (lf 128657222615126) (lf 35738221977629) (lf 35738221977629)) (lf 53332287332377) (lf 111225898279995991999184944)) (node (node (lf 100617059377319) (lf 16107217008) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744829) (lf 139103053717661) (lf 141304224522429)))) (node (node (node (node (lf 1597587) (lf 141304358756543) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 12885426183) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 102264782405656) (lf 16040452267) (lf 16040452267)) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 50031738724379) (lf 3162439) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953443865) (lf 123157785346106) (lf 35737953443865) (lf 35737953443865)) (lf 132505178595529) (lf 1135039063399415980)) (node (node (lf 87045020344130017658339344) (lf 3219847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7084401006900703232156) (lf 15435874404) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 123709622395033) (lf 9445818464106941382832))) (node (node (node (lf 1122439) (lf 70926889590881) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 15704342535) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 117110136316053) (lf 3162395) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 102265856147496) (lf 106114751783085) (lf 106114751783085)) (lf 5167996997) (lf 128108608430249)) (node (node (lf 981886983952629915) (lf 3408215) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973658265) (lf 131954281152576) (lf 101716973658265) (lf 101716973658265)) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405495) (lf 138554572243056) (lf 106115691405495) (lf 106115691405495)) (lf 999920078253801626) (lf 2089191))) (node (node (node (lf 9887797121271134814212) (lf 141304224751841) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 12214255633) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 100615582834835) (lf 3260715) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366442524836) (lf 105565196386356) (lf 103366442524836) (lf 103366442524836)) (lf 5436465227) (lf 1630362445917274154)) (node (node (lf 12684861589) (lf 3391845) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559963) (lf 123159530176596) (lf 105016045559963) (lf 105016045559963)) (lf 53332287348821) (lf 9372026984762366017710)) (node (node (lf 56627600613411) (lf 14228168788) (lf 56627600613411) (lf 56627600613411)) (lf 9371806279240076607646) (lf 123709890977949) (lf 16711884985))) (node (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 819217) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013061) (lf 16040927463)) (node (node (lf 84122774184073) (lf 3440955) (lf 84122774184073) (lf 84122774184073)) (node (lf 855785096552431766) (lf 116560447045686) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972615) (lf 68726792478821)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (node (lf 106115557187765) (lf 139652339056726) (lf 106115557187765) (lf 106115557187765)) (lf 66526963769369) (lf 141303419363565)) (node (node (lf 8486285992611741450374) (lf 16912523388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557171361) (lf 9298167940976811278492) (lf 140754468700348)))) (node (node (node (node (lf 73733) (lf 2105473) (lf 73733) (lf 73733)) (node (lf 101716705222793) (lf 14227767303) (lf 101716705222793) (lf 101716705222793)) (lf 55530505183301) (lf 140202833862875)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 117657945423896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314784459) (lf 66527500738633)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 94300641405253634983526424) (lf 131953878499386) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 132506252353737) (lf 1957999)) (node (node (lf 106113677893785) (lf 3441021) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356244535) (lf 16912449636) (lf 35738356244535) (lf 35738356244535)) (lf 9150593986187843141784) (lf 991317))) (node (node (node (lf 1122313) (lf 70926889394241) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 16643981319) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 106390194929471084095537232)) (node (node (lf 7822230220957683957892) (lf 3490079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 117659019165736) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 136904835670185)) (node (node (lf 2214830107) (lf 3539287) (lf 2214830107) (lf 2214830107)) (node (lf 136902151184553) (lf 116561655005256) (lf 136902151184553) (lf 136902151184553)) (lf 990910679573102740) (lf 132507192090855)) (node (node (lf 55528894308389) (lf 11275378728) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691372719) (lf 139654889193596) (lf 106115691372719) (lf 106115691372719)) (lf 1810525) (lf 1892535))) (node (node (node (lf 1286277) (lf 141304224555201) (lf 1286277) (lf 1286277)) (node (lf 7315267629) (lf 12885426193) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 9445746396616225063072)) (node (node (lf 6715326495144419672198) (lf 3211569) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846777897163456660) (lf 119858847760436) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 130307900137643)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (node (lf 104466222637210) (lf 131955623329876) (lf 104466222637210) (lf 104466222637210)) (lf 53332287348809) (lf 1974385)) (node (node (lf 30239724199971) (lf 15033171973) (lf 30239724199971) (lf 30239724199971)) (lf 35738222010417) (lf 139103053766861) (lf 136904835801273))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 15704662122) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769540) (lf 15503777959)) (node (node (lf 88520954912905) (lf 3309885) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772813337) (lf 12214632502) (lf 31339772813337) (lf 31339772813337)) (lf 1712209) (lf 62129722662989)) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (node (lf 103916399665325) (lf 128657491050586) (lf 103916399665325) (lf 103916399665325)) (lf 136903762043093) (lf 132507192074417)) (node (node (lf 1384489) (lf 1105937) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 53332690034775) (lf 70927023595583))))) (node (node (node (node (node (lf 1204357) (lf 14093889002892771967038) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 11275395112) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602263833815416992) (lf 53332690001951)) (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 91277957943850287122169894) (lf 16912449553) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 6789122479188201341064) (lf 3473729) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772715033) (lf 138550679928886) (lf 31339772715033) (lf 31339772715033)) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 35736342749209) (lf 3408249) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 15033204832) (lf 106115557138605) (lf 106115557138605)) (lf 123709622493385) (lf 141303419314353))) (node (node (node (lf 1220741) (lf 70927023808625) (lf 1220741) (lf 1220741)) (node (lf 8560118005452542083208) (lf 14630838362) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 83418980840616371656237060) (lf 3162391) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416605737) (lf 128653061865496) (lf 35737416605737) (lf 35737416605737)) (lf 981897982156300482) (lf 62129453998121)) (node (node (lf 120409073885339) (lf 3293515) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719529) (lf 116561118134336) (lf 106115288719529) (lf 106115288719529)) (lf 8855446076609772716176) (lf 69826572574823)) (node (node (lf 8265006124671624773776) (lf 3441023) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823350956087) (lf 138553901154406) (lf 69823350956087) (lf 69823350956087)) (lf 1558297154291458122) (lf 827477))) (node (node (node (lf 110512261243017) (lf 141304359002361) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361715875) (lf 17046757502) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 141302345490653)) (node (node (lf 47830836387863) (lf 3309863) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497320592) (lf 128654135607336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832771277) (lf 1117024664621220008)) (node (node (lf 10805813403) (lf 3342685) (lf 10805813403) (lf 10805813403)) (node (lf 9150449853405433495704) (lf 128656283091016) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 12617996333166656798742) (lf 132507192058063)) (node (node (lf 99517413531813) (lf 12482723845) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866551) (lf 53332555767885) (lf 8120901689))) (node (node (node (lf 253969) (lf 9482770506747171569856) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 14228267092) (lf 15906218155) (lf 15906218155)) (lf 99135754527527676485877828) (lf 13134568226422339960868)) (node (node (lf 31338296188951) (lf 3408183) (lf 31338296188951) (lf 31338296188951)) (node (lf 1396149973103861782) (lf 131953475846196) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027448523) (lf 129758144315562)) (node (node (lf 2080595991) (lf 3391851) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026797) (lf 123159664394326) (lf 35738222026797) (lf 35738222026797)) (lf 66526426882073) (lf 62129722695729)) (node (node (lf 96218610196643) (lf 15436128358) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228421268288176160) (lf 139103322218701) (lf 14020102025498287898684)))) (node (node (node (node (lf 1335431) (lf 17249067231) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 12214919222) (lf 92919941079177) (lf 92919941079177)) (lf 1450199766641705027) (lf 69825364451415)) (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 92369177608216) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 62129454243881)) (node (node (lf 7969822190145161560200) (lf 3424579) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953542169) (lf 116560715481146) (lf 35737953542169) (lf 35737953542169)) (lf 114912858317001) (lf 139104396091597)) (node (node (lf 53328528777241) (lf 3506553) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472861) (lf 136354475212896) (lf 139101174472861) (lf 139101174472861)) (lf 119311307448473) (lf 9445818464107210014896))) (node (node (node (lf 188423) (lf 70927023743041) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 1106020) (lf 32438613270563) (lf 32438613270563)) (lf 954873085387358340) (lf 8265145767599913156766)) (node (node (lf 117110136283283) (lf 3473689) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 139648178307096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053962173398212802) (lf 132506789404841)) (node (node (lf 120409073868947) (lf 3375445) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288703145) (lf 12885721152) (lf 106115288703145) (lf 106115288703145)) (lf 119311307415701) (lf 69826438324327)) (node (node (lf 2886000675) (lf 1105925) (lf 2886000675) (lf 2886000675)) (node (lf 69823216705583) (lf 138554169589866) (lf 69823216705583) (lf 69823216705583)) (lf 122610379350219) (lf 2040039))) (node (node (node (lf 237585) (lf 141304358969537) (lf 237585) (lf 237585)) (node (lf 1053937981860438178) (lf 11275477032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 141302345474265)) (node (node (lf 47832447049751) (lf 3457321) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 139649252048936) (lf 103916265447573) (lf 103916265447573)) (lf 15906611405) (lf 61030076604459)) (node (node (lf 10805813397) (lf 3440993) (lf 10805813397) (lf 10805813397)) (node (lf 1414164371881811994) (lf 139651399532616) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14564384919) (lf 140203773485263)) (node (node (lf 810742502202318980) (lf 13422362629) (lf 810742502202318980) (lf 810742502202318980)) (lf 9371810785588751548574) (lf 123709890978005) (lf 17249018041))) (node (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 14630920282) (lf 12684992677) (lf 12684992677)) (lf 119310502125765) (lf 1612349146718330918)) (node (node (lf 84628054252200188107210760) (lf 3522871) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819308727) (lf 102266795671606) (lf 12819308727) (lf 12819308727)) (lf 13893198023) (lf 68727060930667)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311925) (lf 131955757547606) (lf 68723839311925) (lf 68723839311925)) (lf 66526426865689) (lf 111225898279995991998988336)) (node (node (lf 127005338443943) (lf 16643981317) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 9298167940976811344076) (lf 139104127525053)))) (node (node (node (node (lf 1597603) (lf 17114718399) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 12886007872) (lf 128104447402121) (lf 128104447402121)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 105563317338136) (lf 12819226791) (lf 12819226791)) (lf 129206509478091) (lf 66528037642341)) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023593) (lf 12483067962) (lf 66524816023593) (lf 66524816023593)) (lf 123709085556937) (lf 1080994218401956012)) (node (node (lf 106113677910169) (lf 3375485) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401632412) (lf 15704342628) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 136904298930329) (lf 9445818463007429755056))) (node (node (node (lf 1237127) (lf 70926889590849) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 43435608825923) (lf 9371950412022486253726)) (node (node (lf 117110136348821) (lf 3195163) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 105564391079976) (lf 132503030849709) (lf 132503030849709)) (lf 6241755211) (lf 136905372803273)) (node (node (lf 981886983818403986) (lf 3424599) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614280873) (lf 136352327729216) (lf 136901614280873) (lf 136901614280873)) (lf 120960776315028) (lf 69826438291503)) (node (node (lf 93469629776035) (lf 10200743941) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115691405487) (lf 139654083887216) (lf 106115691405487) (lf 106115691405487)) (lf 122060556427418) (lf 2089175))) (node (node (node (lf 1286289) (lf 141304224751809) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 12215001142) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 9445746397716005191840)) (node (node (lf 118207768879251) (lf 3457325) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366442524820) (lf 109963242962996) (lf 103366442524820) (lf 103366442524820)) (lf 5436465223) (lf 1630363545428901930)) (node (node (lf 14832345237) (lf 3424613) (lf 14832345237) (lf 14832345237)) (node (lf 103916399583387) (lf 14227898452) (lf 103916399583387) (lf 103916399583387)) (lf 48934106603593) (lf 8855513644349823500462)) (node (node (lf 30239724216359) (lf 14362001413) (lf 30239724216359) (lf 30239724216359)) (lf 1581121) (lf 121510733455565) (lf 141303956185305))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1187940) (lf 3288719403) (lf 3288719403)) (lf 128107132035269) (lf 15638257863)) (node (node (lf 101715094462613) (lf 3506491) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 59930565189709)) (node (node (lf 10671579287) (lf 3375473) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 123159932829786) (lf 106115557187757) (lf 106115557187757)) (lf 66526426767385) (lf 132507192107185)) (node (node (lf 8486322021408760414342) (lf 17046683653) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115557105825) (lf 9298154428528259072156) (lf 139104060407996)))) (node (node (node (node (lf 172037) (lf 70927023841401) (lf 172037) (lf 172037)) (node (lf 128104984289417) (lf 14228185172) (lf 128104984289417) (lf 128104984289417)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 119856968712216) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 102815008792731) (lf 3457353) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288719541) (lf 136351925076026) (lf 106115288719541) (lf 106115288719541)) (lf 8265082710607389065360) (lf 62129856929895)) (node (node (lf 123705863938201) (lf 3539325) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356244527) (lf 17046683748) (lf 35738356244527) (lf 35738356244527)) (lf 1794139) (lf 991285))) (node (node (node (lf 40134926082057) (lf 70926621089889) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 106390194929471084095537184)) (node (node (lf 1237015) (lf 3522847) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 119858042454056) (lf 132504104607917) (lf 132504104607917)) (lf 13758980293) (lf 1117024664621465800)) (node (node (lf 4093878299) (lf 3359067) (lf 4093878299) (lf 4093878299)) (node (lf 136902151184537) (lf 117661166649416) (lf 136902151184537) (lf 136902151184537)) (lf 1761367) (lf 140203907735787)) (node (node (lf 88253503491431971867082756) (lf 12080021509) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117047) (lf 53332555817045) (lf 1761463))) (node (node (node (lf 1417373) (lf 141303956250849) (lf 1417373) (lf 1417373)) (node (lf 90673421238059478307651620) (lf 12886089792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1646665) (lf 7315726437)) (node (node (lf 7896026202252887867526) (lf 3244337) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 131407411765419)) (node (node (lf 2214846491) (lf 3457383) (lf 2214846491) (lf 2214846491)) (node (lf 103366643761306) (lf 136353669906516) (lf 103366643761306) (lf 103366643761306)) (lf 66526963769431) (lf 70926084202605)) (node (node (lf 56628003266595) (lf 15033475168) (lf 56628003266595) (lf 56628003266595)) (lf 35738221944865) (lf 139103053766813) (lf 1153058409375531192))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 16107044881) (lf 3154468903) (lf 3154468903)) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136309) (lf 126456051843126) (lf 66524279136309) (lf 66524279136309)) (lf 53331750412361) (lf 62129722662957)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (node (lf 103916399665309) (lf 131956025983066) (lf 103916399665309) (lf 103916399665309)) (lf 119311441764505) (lf 141303419347177)) (node (node (lf 22542605918217) (lf 1187975) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595545776) (lf 69825498701915) (lf 69826438225983))))) (node (node (node (node (node (lf 1335429) (lf 14093889002892771967038) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678565896) (lf 12080021511) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1597507) (lf 69825498701903)) (node (node (lf 401425) (lf 3227913) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 16912621692) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 57731273498665)) (node (node (lf 7969714099905612644488) (lf 3506497) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279136297) (lf 139650191573046) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 53328528793625) (lf 3424633) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 126458870415456) (lf 106115557138589) (lf 106115557138589)) (lf 136904298930389) (lf 132506789224625))) (node (node (node (lf 1351813) (lf 70927023808609) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 15033171975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 140202699612367)) (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 131951596797976) (lf 62126769446957) (lf 62126769446957)) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (lf 1744981) (lf 62129856897103)) (node (node (lf 8265006124671624741008) (lf 3473791) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823350956079) (lf 139653412798566) (lf 69823350956079) (lf 69823350956079)) (lf 1558297154291458074) (lf 827445))) (node (node (node (lf 6198790635083801870468) (lf 141304359002353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 10200743953) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 123710025212065)) (node (node (lf 47832447000599) (lf 3375401) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497287824) (lf 131952670539816) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906513101) (lf 1925227)) (node (node (lf 10537361557) (lf 3318163) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 131954818023496) (lf 1531963) (lf 1531963)) (lf 1540282755446259734) (lf 132507192058031)) (node (node (lf 774711505958748292) (lf 12483338298) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551866543) (lf 68725987057749) (lf 13872528070709319761976))) (node (node (node (lf 385041) (lf 9482770506746634698944) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 14362001425) (lf 11879686309) (lf 11879686309)) (lf 99135754527523827993837576) (lf 1892455)) (node (node (lf 48932092846103) (lf 3424567) (lf 48932092846103) (lf 48932092846103)) (node (lf 1396146674501730326) (lf 136351522422836) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027448519) (lf 130857655943338)) (node (node (lf 4228112411) (lf 3441003) (lf 4228112411) (lf 4228112411)) (node (lf 35738222026781) (lf 14362116182) (lf 35738222026781) (lf 35738222026781)) (lf 53332287332425) (lf 62129454063665)) (node (node (lf 100616656707747) (lf 15704563818) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228421268019740704) (lf 139103322218653) (lf 141304224653533)))) (node (node (node (node (lf 1597575) (lf 17249067199) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 12482723847) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 98966247473176) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 66527500755017)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 117660227125306) (lf 66524816023605) (lf 66524816023605)) (lf 132505178595533) (lf 139104396091565)) (node (node (lf 53330676293661) (lf 3539321) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971885) (lf 138553498501216) (lf 139100905971885) (lf 139100905971885)) (lf 136903762026649) (lf 8892402629997261095088))) (node (node (node (lf 319495) (lf 70927023611969) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 15435874311) (lf 58827831877675) (lf 58827831877675)) (lf 954875284410613892) (lf 9371954918371161194654)) (node (node (lf 99516339658901) (lf 3490073) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645356941328) (lf 98967321215016) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1679437) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 3391829) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288703129) (lf 126456722931776) (lf 106115288703129) (lf 106115288703129)) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 11208532131) (lf 1187845) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705567) (lf 139653681234026) (lf 69823216705567) (lf 69823216705567)) (lf 122610379350171) (lf 2040023))) (node (node (node (lf 368657) (lf 141304358772929) (lf 368657) (lf 368657)) (node (lf 1053944579064430763) (lf 12080021521) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393167559) (lf 141302345441441)) (node (node (lf 84022336846697872777953286) (lf 3522857) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (lf 8707854109071898132676) (lf 1630363545496281162)) (node (node (lf 12684894365) (lf 3490145) (lf 12684894365) (lf 12684894365)) (node (lf 1414164371814563866) (lf 117661971955796) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 1368103) (lf 13422862408) (lf 1368103) (lf 1368103)) (lf 9371810785588751483038) (lf 123709890977997) (lf 16712016089))) (node (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 15033171985) (lf 15906218149) (lf 15906218149)) (lf 128106595147973) (lf 1612345848116068390)) (node (node (lf 84628054252200188107194376) (lf 3178809) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (lf 14966972619) (lf 62129722712141)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (node (lf 95509714816837451367415836) (lf 136353804124246) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66526963769417) (lf 111225898279995991730552880)) (node (node (lf 100617059360931) (lf 16644087928) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744825) (lf 8265136760400524181660) (lf 140754468831452)))) (node (node (node (node (lf 873787397950718084) (lf 17114587327) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 13422362631) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 123710025195735)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 109961363914776) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 62129454227529)) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023577) (lf 126456320278586) (lf 66524816023577) (lf 66524816023577)) (lf 132505178579145) (lf 1135037413930401964)) (node (node (lf 123705863954585) (lf 3391869) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808193998979228) (lf 16107044964) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136903761928345) (lf 1024121))) (node (node (node (lf 1368199) (lf 70926889525345) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 16107044871) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 1843297)) (node (node (lf 6641530511650192507012) (lf 3244315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 109962437656616) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 981886983952621714) (lf 3473751) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614280857) (lf 138551351017536) (lf 136901614280857) (lf 136901614280857)) (lf 118761551593620) (lf 110620845065368920025317422)) (node (node (lf 1351717) (lf 10201636888) (lf 1351717) (lf 1351717)) (node (lf 106115691405471) (lf 138555109113976) (lf 106115691405471) (lf 106115691405471)) (lf 120960977551514) (lf 2089143))) (node (node (node (lf 1417361) (lf 141304224686305) (lf 1417361) (lf 1417361)) (node (lf 4094009387) (lf 12482723857) (lf 4094009387) (lf 4094009387)) (lf 7896134315035445444742) (lf 9445746397716005126304)) (node (node (lf 100615985504407) (lf 3522863) (lf 100615985504407) (lf 100615985504407)) (node (lf 101167217803412) (lf 116560312827956) (lf 101167217803412) (lf 101167217803412)) (lf 6376005711) (lf 131407546245323)) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (lf 66526426882133) (lf 9372026984762097385646)) (node (node (lf 56628003282983) (lf 14362386518) (lf 56628003282983) (lf 56628003282983)) (lf 35738356228129) (lf 139103053766869) (lf 141303956185273))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 15435874321) (lf 3288719399) (lf 3288719399)) (lf 128107668906181) (lf 15638257831)) (node (node (lf 119307280507029) (lf 3522875) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558581) (lf 119858981978166) (lf 35737953558581) (lf 35737953558581)) (lf 16040845519) (lf 59930565189677)) (node (node (lf 12819095707) (lf 3408241) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187741) (lf 14630551642) (lf 106115557187741) (lf 106115557187741)) (lf 123709622509781) (lf 141303419363561)) (node (node (lf 8486322024707362447494) (lf 17046741118) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197728433) (lf 9298167940976408625308) (lf 1153060608667254972)))) (node (node (node (node (lf 303109) (lf 70927023841393) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 14362001415) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926090784102505085681668) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 123155503644696) (lf 62125695688749) (lf 62125695688749)) (lf 129206509461699) (lf 57731139051561)) (node (node (lf 120407194837147) (lf 3490121) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107974313) (lf 138550948364346) (lf 101717107974313) (lf 101717107974313)) (lf 8855378520966094717072) (lf 69826572574827)) (node (node (lf 123708011454617) (lf 3359103) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356244511) (lf 128658296356966) (lf 35738356244511) (lf 35738356244511)) (lf 52233044189259) (lf 1024101))) (node (node (node (lf 79790579942186610048679940) (lf 70926621089857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204227498147) (lf 16912449543) (lf 129204227498147) (lf 129204227498147)) (lf 47834057990211) (lf 106390194929471084095471648)) (node (node (lf 30238247673875) (lf 3277089) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607913) (lf 123156577386536) (lf 132504104607913) (lf 132504104607913)) (lf 14832738507) (lf 1117024664621465768)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (node (lf 136901614182553) (lf 123158724870216) (lf 136901614182553) (lf 136901614182553)) (lf 1540282755513507910) (lf 132507192090831)) (node (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117039) (lf 53332555817037) (lf 1144050660230742198))) (node (node (node (lf 1679517) (lf 141303956250817) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 13422362641) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 7047258149)) (node (node (lf 7896026205551489900678) (lf 3309873) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638441930775) (lf 12080414772) (lf 34638441930775) (lf 34638441930775)) (lf 7449731147) (lf 130857723322570)) (node (node (lf 2214846487) (lf 3506535) (lf 2214846487) (lf 2214846487)) (node (lf 104466155389082) (lf 138552693194836) (lf 104466155389082) (lf 104466155389082)) (lf 53332287348761) (lf 62129856946225)) (node (node (lf 56628540137507) (lf 819205) (lf 56628540137507) (lf 56628540137507)) (lf 35737953509409) (lf 123709890928845) (lf 2072701))) (node (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 16107315312) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 101715094446217) (lf 3375425) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558569) (lf 128655075131446) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192783) (lf 110016824868412175078228012)) (node (node (lf 14966841503) (lf 3506545) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021045) (lf 136354072559706) (lf 139100906021045) (lf 139100906021045)) (lf 123709622509769) (lf 141303419347153)) (node (node (lf 57727112241161) (lf 10200743943) (lf 57727112241161) (lf 57727112241161)) (lf 9445602264933595545760) (lf 53332690034719) (lf 1720445434923434078))))) (node (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 12080701492) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 17046683665) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 66528037642343)) (node (node (lf 7969822186296669536392) (lf 3522881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136281) (lf 105565599039546) (lf 66524279136281) (lf 66524279136281)) (lf 101553310987325458780586000) (lf 139104127639757)) (node (node (lf 53330676293663) (lf 3449251) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 128657893703776) (lf 139101174472885) (lf 139101174472885)) (lf 123709622493337) (lf 141303419117745))) (node (node (node (lf 1613957) (lf 70927023808577) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034107016) (lf 15033491552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7822338331541218279556) (lf 140202699612319)) (node (node (lf 117108257235091) (lf 3375385) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446953) (lf 136349643374616) (lf 62126769446953) (lf 62126769446953)) (lf 1053962173398221003) (lf 136905372803303)) (node (node (lf 120407194820755) (lf 3178833) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297257) (lf 119859653066816) (lf 136901614297257) (lf 136901614297257)) (lf 12544200349672429617172) (lf 62129856897071)) (node (node (lf 8265006124671490523280) (lf 3506559) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 69823350956063) (lf 131957099724906) (lf 69823350956063) (lf 69823350956063)) (lf 12765570287955624935450) (lf 696373))) (node (node (node (lf 7379382255801213173892) (lf 141304359002337) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167022243) (lf 10201735192) (lf 129205167022243) (lf 129205167022243)) (lf 113812943986883) (lf 141302345490649)) (node (node (lf 47830836371475) (lf 3408169) (lf 47830836371475) (lf 47830836371475)) (node (lf 1482805) (lf 136350717116456) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3375457) (lf 12684861595) (lf 12684861595)) (node (lf 33539064422427) (lf 136352864600136) (lf 33539064422427) (lf 33539064422427)) (lf 122610110881991) (lf 140203773485287)) (node (node (lf 810740302977712260) (lf 12885426181) (lf 810740302977712260) (lf 810740302977712260)) (lf 140200551866527) (lf 53332555767837) (lf 17249018089))) (node (node (node (lf 647185) (lf 9482770504547611443392) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 14362484822) (lf 12685025453) (lf 12685025453)) (lf 99135754527527676485877768) (lf 61029942616103)) (node (node (lf 84628054252200188107210772) (lf 3473719) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11437260579666835849238) (lf 138550545711156) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966989007) (lf 1941613)) (node (node (lf 4228112407) (lf 3457387) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311931) (lf 126458199326806) (lf 68723839311931) (lf 68723839311931)) (lf 66526963769429) (lf 111225898279995991999184976)) (node (node (lf 127004935774371) (lf 16107044869) (lf 127004935774371) (lf 127004935774371)) (lf 96718788228420168508112928) (lf 139103053717709) (lf 141304224653501)))) (node (node (node (node (lf 1335443) (lf 141304358887615) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 12483354682) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 100065759117336) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 66527500754985)) (node (node (lf 50029859676187) (lf 3342661) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524279119913) (lf 119859250413626) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573321) (lf 1135039063399416012)) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971869) (lf 139653010145376) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930377) (lf 9445818464107209818288))) (node (node (node (lf 581639) (lf 70926889590897) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 15436144742) (lf 58827831894059) (lf 58827831894059)) (lf 954875284611965060) (lf 9371954918371161129118)) (node (node (lf 117108525703317) (lf 3522841) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 100066832859176) (lf 97318524526761) (lf 97318524526761)) (lf 5436448843) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 3359063) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184565) (lf 128655746220096) (lf 136902151184565) (lf 136902151184565)) (lf 120960776315076) (lf 69826438324271)) (node (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672799) (lf 136355548954736) (lf 69823216672799) (lf 69823216672799)) (lf 122060556427466) (lf 2039991))) (node (node (node (lf 630801) (lf 141304224751857) (lf 630801) (lf 630801)) (node (lf 1053944578930204834) (lf 12080783412) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486189767) (lf 9445746397716005191888)) (node (node (lf 87421443301523) (lf 3162411) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 102266661453876) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 1630363545496281130)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (node (lf 105016045559979) (lf 119860995244116) (lf 105016045559979) (lf 105016045559979)) (lf 1777753) (lf 9372026984762366017742)) (node (node (lf 30239321546787) (lf 14227767301) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588483047582) (lf 139103322218715) (lf 16712016057))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 15033573472) (lf 15906349229) (lf 15906349229)) (lf 110514274869385) (lf 1612349146650951718)) (node (node (lf 88520954929301) (lf 3391803) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292327) (lf 109963377180726) (lf 12819292327) (lf 12819292327)) (lf 16040714443) (lf 62129722712109)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (node (lf 95509714830349899516968988) (lf 138552827412566) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 53332287234073) (lf 111225898279994892218925104)) (node (node (lf 127005338427555) (lf 16912449541) (lf 127005338427555) (lf 127005338427555)) (lf 106115691323553) (lf 9298167940976811344028) (lf 140754468831420)))) (node (node (node (node (lf 1089541) (lf 140203773386943) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 13422878792) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 1234000593027235859) (lf 3244303) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (lf 129206375243971) (lf 62129454227497)) (node (node (lf 10404224882845128286226) (lf 3375433) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279021593) (lf 128655343566906) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353741) (lf 1135039063399170220)) (node (node (lf 123708011454623) (lf 3416479) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 16643981412) (lf 1564735) (lf 1564735)) (lf 8265118743802991411352) (lf 991333))) (node (node (node (lf 1630343) (lf 70926889525313) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 16107233392) (lf 102816082665643) (lf 102816082665643)) (lf 47834058006599) (lf 53332555800657)) (node (node (lf 7822122132367603810436) (lf 3277083) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 116559507521576) (lf 106114751766697) (lf 106114751766697)) (lf 7315529805) (lf 132506789159081)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 139650862661696) (lf 106115288604825) (lf 106115288604825)) (lf 120960574849172) (lf 110621361574202983892762670)) (node (node (lf 55528357437477) (lf 11274616837) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200686117051) (lf 139654620758136) (lf 140200686117051) (lf 140200686117051)) (lf 122060489179290) (lf 1892567))) (node (node (node (lf 1679505) (lf 141304224686273) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 12483436602) (lf 4094042157) (lf 4094042157)) (lf 8486466157489772093574) (lf 9445746397715736690848)) (node (node (lf 118208171548823) (lf 3178801) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241058964) (lf 117659824472116) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 131407546245291)) (node (node (lf 8117414157133615939732) (lf 3359079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104466222637226) (lf 128657088397396) (lf 104466222637226) (lf 104466222637226)) (lf 48934106603545) (lf 9372022478413690945710)) (node (node (lf 56628540153895) (lf 14630821978) (lf 56628540153895) (lf 56628540153895)) (lf 35738356162593) (lf 121510733455517) (lf 141303956054201))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 15436226662) (lf 4228259887) (lf 4228259887)) (lf 128106595131529) (lf 16040911015)) (node (node (lf 119309428007063) (lf 3277117) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813353) (lf 123157516910646) (lf 31339772813353) (lf 31339772813353)) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 14966579355) (lf 3441009) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472891) (lf 126458467762266) (lf 139101174472891) (lf 139101174472891)) (lf 119311441764553) (lf 132507192074449)) (node (node (lf 8486322024707295297670) (lf 1187847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728417) (lf 1826911) (lf 2089087)))) (node (node (node (node (lf 565253) (lf 70927023841377) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 14362402902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 84672462880915) (lf 3424531) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416622121) (lf 10201366552) (lf 35737416622121) (lf 35737416622121)) (lf 129207314800843) (lf 66528037642313)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107974297) (lf 139650460008506) (lf 101717107974297) (lf 101717107974297)) (lf 8855446076609906966672) (lf 62129856929871)) (node (node (lf 7084274890716363292816) (lf 3383707) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 69823350956091) (lf 131956831289446) (lf 69823350956091) (lf 69823350956091)) (lf 51133398212635) (lf 1024085))) (node (node (node (lf 79791760533807327459983364) (lf 70926620958785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 16912539772) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 106390194929471083827036192)) (node (node (lf 47830433718291) (lf 3227941) (lf 47830433718291) (lf 47830433718291)) (node (lf 7084346957107568115856) (lf 11275108392) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480331) (lf 1080992019110232232)) (node (node (lf 6241394717) (lf 3440987) (lf 6241394717) (lf 6241394717)) (node (lf 7084382990303170461848) (lf 13422592072) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1540282755513507862) (lf 132507192090799)) (node (node (lf 99517145063587) (lf 12214255621) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 68725987057755) (lf 2039929))) (node (node (node (lf 1679533) (lf 141303956119745) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 13422960712) (lf 11611234469) (lf 11611234469)) (lf 48933703852103) (lf 7315693605)) (node (node (lf 7896026205551422750854) (lf 3375413) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 126455917625396) (lf 34638307581975) (lf 34638307581975)) (lf 7449731143) (lf 130857723322538)) (node (node (lf 4228128799) (lf 3539303) (lf 4228128799) (lf 4228128799)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (lf 66526426882121) (lf 62129856913489)) (node (node (lf 56628540203047) (lf 1089636) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268288241712) (lf 139103322218709) (lf 8658067565))) (node (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 16643981329) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 62129454243941)) (node (node (lf 119309428007061) (lf 3408193) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558553) (lf 131953610063926) (lf 35737953558553) (lf 35737953558553)) (lf 53331750395977) (lf 110016824881924623227781164)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021037) (lf 138553095848026) (lf 139100906021037) (lf 139100906021037)) (lf 136904298930391) (lf 141303419347121)) (node (node (lf 89464347826477860678582308) (lf 10201653272) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595480224) (lf 53332690001999) (lf 1720445434923434046))))))
set_option maxRecDepth 524288 in
private def p2195390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec2828a8914ee015453e4cd5909e1fb2669c7af14a533260da808d0112332453b879715021abc113833319a31e945274889831a1d06444806880ab023c046805700aa1d0444387150f19333e06282e4999329e46648a7d0e3619fc0da854f011a02243cb87a50f4619845408a4f14c60ccc2c485790b0a087452f8a6714de073421d85050cd6279c2314ccd8ece25cc5f5c99f17d533260da8cc89997061c1d083e49993023404487970f4a2a0452786b50666089a61bc36107c1221e047808d108a30da435c88700a121a64358868998f10ec29e496f8806296a39ac0690e6a226c4a2896e998b08b411885a50b46044408a848b090e2fd2661c82b073e200a48fc98f123d330620784bb0859316e42b8cbf188e1c2c62d4cbf8fe21fbc2f48c94988f0e2c6234427898e109a65ec4c7085932b66568cbd156a1a5c59f4cbd8d461a5455f4cbb8116023c5338a6f0afe195a65ccb650cfe2d9a656ccad172932de53e8829151132d6658870d0e1630040308cb387161fc2658c7ed0fde0e246004caf96e215e45af4cad968a1a745624c85990a2d0434e8ac0990b1a0c3428ab49803176c6004c5d866e06740844c4f8b22195a617c38705a527be0a784cb19092766296848293a70a5411249cb83c6088a4ddc97b123524b61d48c8c90eb0e8c3ff45c58fe21fbc169815317d1149e4f58c43136621d417989ef0a4e24b461745278f5227cc3d589e10f5a274c00f801b0a9e16342ca8593139e272c4ec87a7195a10ec30089bb138e14f42e28931189e149a4f7c87513d61ebc4df8c5d13761e8417a89ef10a6271a62ec7c905e6310c49689b290eb27ac43a8c2f93761e944ee492b8c0224661d1880090eb310c4d98c5d123224ac61785950b2621d44e589d9138e32b63d787ab0f5226fc4f089f3074610ec4168cab8c023234653cc410a79324e4c3893292570cd42a7892c92331f244958c43123226ca617c335125b30bc495cca7139d246619a8c2e90eb310c4d98335125616342ca8593139e272c4ec8875123124ae3ed87ab0f5216342ca859313c227cc4e789cb13b210ec48c8601125614f2463c99f125d21d64968875118e324a617c9ad002e02c461782d3195309ac16a4ca78f462772652c70d071a1fba64fc38f071a327a651c43b0cd1135e2ea87f289ab135426b4ca18a5a0b5a62bc32b18ad327e3858060913b0dc4168487380d221cc44e4c6d8a0a18fa4f3c957133e245a4dbc5f90b4917162dc85c518d627ba48cc01f0036149c2dc85c513de1fc41c387a71375231e48c88c7003e007400c867d13ce080423489b70a0a31b264ec7310ff9326e1be87f299330ddc3f848cd90fa2332464c9871191325e1d88358992b1c2c6424c938f5e26fa648c7230cd1323e21d866c991b18044004c8b8ffa3226624894698e70a4c03e487790ee252a26bc4d70ff9279e00f80190cfa31cc234850513cd321e4cb8950990b1c340304c83934621dc47282e0915b253c4564c818e5619ba63fc5dd18fb10942974c7b91c231e64cf88fc98ef21dc4c248b1931e22c263ac985130e2402639c6a70d6a27840eb89b698e305f41e744e1900213843ff4c6f87460b82459c991116531b635a89e698d70e1c3f84c698a7a137c3fe4c6790fe26744004c6586fa0d62631cc130cd5232e43c88ca98c30ddc1ac4c5f884614ba62ec7ad13a5316e2f387ec932b265c4ca48df9892237a62cc8250bf6200262bc2bd080531561c38c4586560b42621cc451885314e2e585b298a30ce415e8224988f0e240304c4393a6310c6234c4f932e24b2626c8230e461f143ff8c4b930231264cf899c918325fc4604c478f5a27aa622c0c51889247642487ec90f721ec48e4c45937e1ebc4f58c438f2e2772620c933187f261c4d1491592fe245261ec72b0ffd30ee42a87ec8c131824220853c987316e42d14c378e821e4261ac387080530ce4248c31870e1fba468c8b712da2342617c5330a6a0b4c0aa8c2d898e0182615c38300c1306625e8c18846709cc1194c29923e263c4864c27848e1b92612c6e90d9d308e39c86e4984306d416b4961933e258260fc4bf04c6018260ec4bf0b6923160ff8957133e231260dc5af183312fc3f64c17819603246084c1591ce304e4bd895a982307740ef886d90da0002607c35902fa16ca606c12b0b65302e21884f6981303141714c0783ae0b82495c92b125d301626586dc980720243f7492b90fe24aa600c5d900c12ffe1e2835c97fb0e045f44bfb8dbe1b9413784bf00c1225614981b291132254437c05110de22225fcc71b0cd521a6434800097ef12843714bf580020144434898f110d2fce1708bf193022fbe4cf88e097db098c1ab4beb92ae19a25f4c7090e0e01825f3c49f17cb18942d74be386e20d625f0c3a90ffd2f7e24d841290db01a4436899111292f7644a806897b7267c4c04bd9881e1b725ebc0ab0a692f560df82d497a702c429a4bd18f2e2caa5e7c301179b1e5c57c430d861a2bb25e5caed17930c4c5574bc796aa1a1c5ac4bc5978a2d8c2b68b3a978b156c2af8b3c97870bcc1688bc115da0c345664bc185f60c045684bbf977a2e5c5d0867f175d2ef65de8b910d0e2e525dec6810d262e7a2b3cb650ab62e0a2aacbbd0aaa2d342ad8b508aab159c2aa8b62977b2d6c5b6855117152eee3cb879916a5) (ReplayFast.packedGroup 6 0x177c5378a6b10862a242fd885314b6213c53e87e91032014c047808b011216e44a6892b134626844ce8987132e267c499893d11fa1694086896f196e297c65d84310a8a14f405d855d148e042408287d513b132ee40c808f0116022423d84810a5a1ae452582a707ca1f540858d28996f1564687492b9256334a4a6c5fb129930d64fb85df14de29ac4218a890bf6214c52d884f14fa1fa440c80530b721eb45338c35196e297c2ac85050c7225364a4894d132e253c49e89a70b4a3234086896e996f0bcc047808b011211ec240852d0d72042c5258311148d30d653984310f5629dc33f872319222f6e68987fc94af1e7454249f7950a1e7453949ad8ae61f124c2c7af150125be1cb839f1a11256e68087c492a31c74452cd3919f5225e4d2876d0e7725ec4bc464b8d1215642f9c43b0a0a118a0b3c7c70fdd01ae3d5875480ab34b468d853c80a7340c02a86350c96014c65d806b1501015e1cf87fe80a7059c540805700a601542c285f30b26291c531864b0a9e29ac3d38a4f07aa296c39d87d98f522a2239dc60b08c2334a2a5c7230876329c3fe4461818a0bfc67f83a308bb341c17143d5811a022c1978c3482cf01ac02a413985c6305c170407f912e01a2035c7950f322a142ef8a6280ab153c535808b0112014c02b8a6f0bda17c4677806b07aa040c2bd858b0b1a0bcc5338a5f150217e402a8a890e7601fc3e2879b107e293c1968a5a80ff26044cf892f0a7a10ec3d88a7680ab1634540857b14ce17e42c58a5f01c2153c2dc8139104a015453e869f10ee34b202ac8250b72153c2fc845d191a059c3fe82810e3227dc03f8d250cfa1f144c18981132e267c49e892f0b46169429e84d9012a01a444c805512da215c4528a5b1232033222ec9a3133a261c4cf8933130a251c29e87c508c218e202ac8250a9e023c046854b0cfa1f145398983130a26044cb8987133e25444a589a3125e18e43fe853d08ba1c643c786e70e020154331454b811e02343c8871914e61ff434c84d5933a2f6c3e243d594de153c2dc8a4701ee2a042c4857914be299c2fc87a907aa1eac4278a890a9e023c0468a77087614f449a893712f6253c4ad89a709aa34943c7870119e629e226ac84f1512023c046808b00da01bc38c87570ffa201c380882d072e1e4c52d87d908010f562fc8a7d196e141431c894b130e24cc67140f78f2e29ca035c54f00d627ec2dc80bb01ee2a242fd8139148e152c53380dd0f5e14fc540892f126e267c4a78947134e25ba09cc5fb0a9e27dc03f85b901c215ec2c5858d14ce297c54088250a7e24c44978937132e267c4a7893d128e26044d385a51a5a18ec31c8c8d0ffa29f409c815b09aa1c641408d2500d219f444c87c512da0f5445e819092df02340458825191a18ec3cd8397031e293c52d838706360fe21e1cc890c7503de2dc83c314ae152c07b4887831e20fc31d887790ee1f1239dc67d0d1a1a7c53b888714f903de3da8a670bf202ec2a789f7011a022c03f806b13f626b452980dd0b16163407b853f14be2a04498892f126e265c4cf894f11de24f44a388e91a5a29f4422873b14f233146a0834905c60d7c180896e9a83023404583970732100452d43c380d627ec1e187a90f6a1ecc54080df013a31943cd8a4e878702ec2a7806b13f60e5c1db83c314b6294c2a58a6701ba17e42c6853f150224dc180894f11d20b8a69fc94f129934f60c78cff1a7718ec68dc8c7128d340e6818a851a761ea469e4d039a36340c037806b0baa177c3154d3d9a36340c037806b0c62172c3194d3b8f2a2a02698c7230ff9346e6988d1a9a731d9c69bc99d1a6b267c4b94d338eaa1b72698c7b31a621e545424d319a0601bc03585d50bbe18ba697c71b0cd134b641d85050ada18e2695c0ab05ad0d061a080b1068534a60c78a469a4f1e8c5394d25811e02343c887e50f19348e047808d109e1a9c3c84d21831e18ea68fc67d0d72292c68ec1d70cd5343e28286389a07340c6878d1b8f5a2a0268cc82b0746320c48c4d17934634564c388e49a27268c688c98712b1343e3cc8a629a1b0ea44034d0b8e021d5a684c35914ad341e49b894f11d1340e5318d071a0521de43b89849a0f298c037806b0f5218c431985cf0f3e2a12682c7a91501340e3cc8a809a03231c4c04cff818a14fa39dc08f011a1cec380878e99fb0a9c3b44cfb8e3a1ff267cc82d125533de2ea85ae864b0c945294cf586be1fca679c67d0d4e33a453b4cef80ae014c6774cf18b9e1fc2677c5290bd933b642287ec99d71eb4533490793520f8443ec87d120d338e671853e99d310ec673c72b0cd1339630087fc99c703146694ce18a0a1d9a66fc8410a0a1dba66ec39707520ffc1bb8a5699b71cac3354cd9862e1f1202ac05519af1e5c5404cc981620b5a5f8c0c512370e6417147f590aa1fd2455c6e70fe519860eb866c88cb2fc417140559992292c0dc8a4f036a198402a846514ce15e443cc7a314c511962a787a314c616242c2858d14be29bc523869d00761e7454282d501420b441c38a5b0622063c07688ab10f2246c232843b0f5629da470c0eb10ff23844cf88a680ab1e8c02a8a630af2299a02ac335148e0cbc52d832114a61f64179854f018a1e8c53185890b0a297c537869d0076063c07588a7115621fc43c892f123614fc2a084690c02)) (q (ReplayFast.packedGroup 6 0x23c28f451d811e147205ac023016902de01180b68173008c05c42c1811a0b0215fc08d057d0b1604682c4833f022c0cf41a581160692022c0310089069e04581a6808f00c4023423384a608ca0d0c08b0341036601980d881bb00cc06e40db8066036a0fac03503e9037e01980de8587023416141cb804a072a0d1c08b034507ce01a81f283ef00d40fb41f1806a07c2216c027085910a60138428885f009c21741c9804a07220e2c0250389071e01281c699a3022c6ad4cc189763342531c027198125e60df81c30495239612e82c28fc3165454b430b831e0c2c1f045c594c627443f083b107660edc5af88e51032171415e8d6916ba0ddc3f887ef12f2325419c85e516b620945a84d69857a206450d8a6313a2206c40f8b5b16a20ce43d586b51ad21f6a2e2c8e510321f841db8b5f14c627445ac8823103a2d6c5ae83390b89365e021810891cb23946a94d578e3a349a472ca6313a20ce447282bd10ba25e46ab4d698b26163c0238225044e06b40fb497986ee27bc20148e58672298c4e888e516a2217c4bc8b5d0b8b17146758ad4933b0ddc67848e59aae2d646cb87e107622bc41db8b5f072e1eac5aa87230f5a2d343008805133a267c4a389a3130e239419c8a6313a20ddc2e287f115aa16e465b8b391b0635a22e2c3770b8a1fbc3f8889d1a8e132c0e180609b3b34dc3ff4d9b89ea139c3c84d6d8f1613a43c94749893e1d2436e4d69952e359e17c8c0892cf25ec4b34d5998921ff25e3c04302151f863f08bc7167235645aa87ab16b61a645a94d598fc21a0c5a94bc79ada35a43f08d59057a2d645e387ab16b61a4c5a94bc78fc219f45318bc716b60ce46c187db0b1e359a6accd691ab1366636c85b492c7265c4b14d7796a619fc6bb4d9790a6355a6cac14307f935666ac83fa9b2708dc14c4d6d86e20ddc6b68ad49b2305241ac4d8f82ee0d624f7c7ef13de1fc26c6c7030e0a01826c5cbe90fdd362611f83569127224c0344d8784c6092a13fc28104fe0b823f0c7e11aa5223e0288945111d357e305853c8fc3298c4e883390fc2357c6abcb5d12f31e745a9484b903a141469c8ce48fc31eb45a68d5716722064425885d10a6217c5af8b5916ba2d442ac85050c02361c67289a5133a25ec4cf8979128e1d9c3f086389b0f212c5af885d16b235f63918d778f562d526b1c0c505f20b9468385429abf0ddc3f787f107f60ff413484cb029e01826abcd571ab30ce41958d5916b5355e6a98d8916a635a46ab8d631436298c4e887ab0f521ae43ed8b5516be163c5a88d5f05360af45ac8d8710521c8c6bb4d679ace0ff26afc3fb08020dc41ba83731ab606841ae80771afa357c10f4d899ad2360c6a94d878dce1bdc5ae8d8586ee1fba6c1c6b91b0316543ed4d7f8dd22d5a6bec1af039135a66b48b529af713e421884809af306c41ab4d7799ca35d669b87689ae7010c2ca81089ae3031454b4d6f988233fa6b6c7a116b935ae12f83569ad31e5c3ce8b5b10a62d720eec1dd0cd5359e6ad83589acb1cac3fe4d639aba354a6b0c37107f9357e0d881f69abb1eb45a64d55886235526adc16b028606826acc79b15a9355e3d78d539aa62d6a6aac4f908f534d63b389579a6a255a6a9c79716a51c461ae8357028e2fea387c70f00be1c42488c98f12213546391866a9a9f1a5c67e4d4d87520d2a6a5cbe10ffe35261cf8aec9a8f017402d871298f317543f8845d8b6616bc1378147183201821e5c0c508ba35021e4c3cb00ee0f22497c2ff031e33fc1f08c79125d351630988009a8734e45f04d41818a15842a04d2993b21ffa4acc959130e349e4d187fe9a4b17a42f380609a47178c2f280608bff17fc31f84d30a79347e02e805f0721343e0be83cc9a17131428d4d0985fa34061cc82e098e700d46394cf38046009c29a4cef84ce0e42675c7a70f4a2d4a671ca3b00f933763d487b316d9334e0a385b49127263c4494cd1881e129265dc02302a2325264fc9df193e2b724fbc023004e14da07bc0f71501014e02989f70baa30fe6938a6287ab214c1ea8a4e80df1acc0374c35854e1dba4a9c98712a522a64c388a893b327644d24a798e563472475c90911d52766609866880a729cc43c8a7300a6335a4b7c43b129b14f4334892b982624d2037c08f011227ec03784810906108422c47d998961ff2192c08f011a1c64395878f0e0229e2029c7d913ee177c5378a6b0bf61fdc49580530b72253453e896f0f5629dc1928a5b105a1ff44d1898712b232ec047808d00da01bc6928d0b0f250c9602989f7125616e42ef8a6f129a29f43d5896f14d617ec3fb8325100e30fc61a4325811a022c1cb89d9064a100261ac959125627dc047808d14ee30d43c98cbb8cfa1acc3348a5f087633aa61ac08d011601b403787eb0e02100c3ab87cf1a4925be047808d0e321e3c691870114ee1cac53c494d94e625344b78a5a93b302340458cdc92df0f54668494d905229ac2fd894d06be1ebc52983a31232268c4ce8987133e25644a388fd12de1f6c3d687ab14ce29dc65b87231a3e297a4b7c2f307c20f7c0c782a7148e0cf4525494d94d617ec53987ef0dce25341d18cd2929b20a404780890f5629dc33f87231266200421889a512f625e43b387690a0a0a9c52f8a4b0d721202495c92b19d524ce33f8c911a262002495cc3513ee) (q (ReplayFast.packedGroup 6 0x1eb450e4c698c2231a2715c611194e32724a1c5d50fda1fc44a1845c9c532b8c3918ade9c4f180429f4e25970a388e3958b869c432e2438e8b869c3f075c70ecc830ffd386e3d68b709c332cdc1cc8b049c2f1ebc5824e158f6e2e82709cc7711e123463918b2c846b046446882349c232e5438e8b929c1f2cbc38e8b309c1b1ebc5764e0b8f5a2752704c7ad16c9381e3d68b249c0b1ebc5044e03847a1b7a700c00d001200d237cc6f90a061d9a4a1c38b188e306426485b51c0214da2e4c0511286172222ec7f108ba1fb26e4cdc30bb2176c6e44cd389da330263ccdfd069527de2ea87f10fda09bc4fb8c7919a605440308c190b6a380604d8a3299a709bc2ea89f70a6614dc2c484c9085201842078cd29bff1c745f04dfd915e26a26fdcb850e462e226f3cde716a937e6282856f0c712546374850512a137de53a8a2d0e8137d63db8b909be71a9459f4df183aa07444364def8af614ba27fc5bd09fd37b63dd8b0089ff13fc31c4deb854e0f7a6f4cba70a0a2d0a6f3c7b915e1379669f86389bc7378c5a885531679378e2a885591671378662087fc9bbf21f44d44ddd854e0c241ef4ddb86761f6a6ecc3a905c5375e3dc8b009bab1eac5c84dd3875a0eac3a042a38f562cb212dc7ab15f506de0db8363054608b412d4dd18f5e0f225fac11517e9373e28284669b9b021c041863e9b97370c2f485e71b932fa462387ee9b8f2e0c5b285f916e929ae535800d0012002c48449af854e26ba4b0c8b912c2331436748b39166045a12dc6f504b537163d78acc9b871fb43f8838b17d1370660c84130992131c3f64dbf832221c445e4dbd8f562d9a631c1d718c522ce4598bdc9b7736ec6de8b730c162d8a6dec5fb0c022d826ddcb8f16e217e45c04db989ce13c42404db795661a5c5984db5848e1c426d9c50309fa1d02238c47108ea1e326d8c79512d936be059838505a536b606285429b5736ac5578317151d36ae1838305151536a657e86f115f1369e0b881a09b4b0a4414a81b29b47363436e4da180f613b437289b10491367e34d88869a9313c427684129923139c2904c61831e18f2517ca43145d31361cf83a915d9290e4008a2b1a9128fe5d686f1173528ee5158aff19f62bf251bc71b0d9928ce0bb812c945f2c1c48c8aea8dd71bac5d386f1172928ae1d48800944f141401d8466944713d43aa862d80ee18c2314c62d00f218a250fc07500e218c250dca1b143e15b42b98a9c943f2cf42b88a9494372e2c553856f168d282e210847a93ff282c4ff4a1782f6037a509c6970d422e5a024c08900911bde37b8aaf05fe2a2a37bc31105fa2a3a375c6eb0dee2e4a507cb830ae22a7a505ca0b16c6158c54e49e99a06174c4f44a0b8ab615c454c4a0792f6156c4cb4a03881e108c4f849e5801e27924ffcb8b16da157455349fb95b62b5c2ad8ae493f3017409649f18dba26c438b49e98b56175c4d8806093cb02ac4f1c2d505a609ac0e249d7894212642d584290a5d27361cc82fd07bd26e6250841293631b7413186e4935f0e6417e81d705c231ec1ef46878d0e31324d5c81f19c9267e33f8c90802b27a400a499793aa267a4c8c9d1132d263e4e48990930f27044c7497f93e2261a4bdc9db12fd25b64f6897a929f27d44b6494593ca253a4a0c9cd128924f64de8940927726d449e493793c624ea491c9df126d24864dc892292172714490490993ae242a47dc3b118c123d64d8890891cb26bc47d4031804200c200bc01711e901f614288e480930084024404580420112023c021008d00fe040803e807b020401e40418102010201fc029007d00f6014803c808300a4020400d801a01f2005c00b00f90026004807c802b28dc00a499f943e00524cbca1b002926465098014931f282c00a4987947e00524bfca27002925ee51d801492db290c00a494f946600524a2ca17002925065038014927b27fc00a493b945e005249bca2b0029248e50180149243283c00a490b94460052484c9fb002923ee4fc801480e701cc00a407180e2005201bc037002900d601a8014806300c400a48f59356005203ac075002900ce019801480a323ec0284069928a01a2477c945124522364b6888c90e325b4438400192fe000245fc97f117d22864bf88a0910b25fc44248d593222482467c98f119d228e4c788a28817261c2054097930e025a469c997127922ee4cb88ee9173267c49d428392120a0a0b4c90902d122be48488f4913f24244574891929e224244dc94f128122664a7893684b725ec12d440b9216102a141c8d50505096e469825a82d322ec0b44891917205a204bc89f012d01a644d8068911b2264034405191220142445c88b00a121c64468050800321c40004d858996018260bc02b182d30460168c1093df022c4f74cb590ae32d2037c58900dd360e19e8d829aa319fc6a84d73867a35ca155c08505550ab604282ac8323020c0c842a9810a0aa20ddc01d0375033601580cc83c300b40f04443805e110a222c02f0889107600f841c8a0f021c283403f803200fa01ec0190079028e00d80a28a13021c2844041803201026b4c8531b09356e197889c91cb02344724d0b811e342a213c027084d32f60138cbc8a43023c2904459806e116222ac03708a9115e01b84568857009c215404980620122291c08f0a45146e047851a8a3f) (ReplayFast.packedGroup 6 0x17e429f400380063bc43d789ec804f16bc012c4f50db900860af81611001001e4958540800b0c7416a400393be001c002800300423bfa011c8c111b500860138021137a008c01287d105a901661be82d6804f33cc4e84021804e27244e089c513b63bf44fa882d074601644da89d5135221f401049d593823b5c4ea802713923bf44fa89c519f2276a4daced713aa27144ed8efd13ea009c4e489c1127b34544d18cf880b324f44da879b1e2627b2010c9c1138a24f44da802713920bd402c802300420b8c05d8d0302093bce1e283569a0706040d1816f02d6340a76bc93d136a3bcc76b4d03804e27244e082f5000e001400183e1186e0d7c6814efb8af614d201ece6b00793bce2bd8cf29dbb0a5c1e74bff848a2ffa63acc7507c1184630884370a7927164e28ed6986f0bd41cc8c369c171c743ff4d0386b2242a4e2c93d136a161c679416d82da037a49ec007000a000c77d8003000a001c7838007000a000c7868027139224f44ed89c1000e0014001855d0f4e264478789090bf211843d489f4927b340c003800500063c1a013c007000a000c01289c51e2227b46ad893d1de625fc68189c5000600140038ef312fe3c444f680251ab624f478189f51382009c0118e0b0a6a3b5a705c9db1c16153c1bb88530fe216e40028003000e00946ad893d1e3226d42c689d19dba274278cc601000e001400182f9018a1e9c4c88f0f121214fc498893911d60b8c4698db09e2f10ec6b14ef3800a000c0038025138a3c444f68d5b1de53c5642e86b30fb53c464e28023004a1e6c4de837105ad0ebe396889281830ebc06082e29e1f009c0118ee89def17ec4008db18b4a0e5c086835891ef21c447b49c59b6227140018005000e25fc77b8007000a000c780cf0112d927160018005000e36c44bf8f0313ea270477b893d1e1e276c78882f9138a265c3d389910af233ca788c003000a001c6d8897f1dee24f44da8f111e27163476bc7a713a127164e283a90c023b5a788c0230042000c19d87ad0216041c0c980de9e1f001400180071dee24f4681c7a71a053c363d689969a07001c0028003132216146814db1800e00140018db11de71e8449e4db1800e00140018ef31b613c2e203848c9e1323ac1724ed78aba3b5a783c7a112fd3c16065853e9e07001c00280030f5225b477e89bd1dee1e544bf4ef3804600947794f018f3624f277fc79712d93bf60038003000a1ea477dc79b12d93be61bb83569def008c0128ef5870e0b5a779c32f05a93bc63cb89de9ddf17e465b4e8b833a194c32a85911d153bb62fc8ed09dd721643f843b983d20ee41784ee98baa14da773c2a703fd3a3674680e8939b0a9c4e64ee5887634ba771c55708c13b86085810702da068a76fc7010db9139623f84e509053b763d189de9db7060431d4ed989da16d276bc0c505c623a444c8cfe9dab05c40d14ed3905a18045174d8585a60b443f787f1015a09b46c24ed1908232da767c5750a653b3619a8ecb81620b4a764c05d00b61c52763c5411d8b24ac33649e788761a4401d866d13ce119a1ebc1d7018a10ec348803b1a8224d449c88cb113e23ac10180eb07ae0b9a761c6b309053b061c6838f00c130b63f787ed071a0e3c6164ebf8f4e2d7a75ec37f0702349403084c90fd93aee4fb85d50fe21fb41bf83810992018275cc1230b693ade28c84809d6b103422c4eb38a321962758c7a517353abe3d08bb89d5b0d641ae826107293aae1ac826106b93aa61b389ae9d4f05ac3284d8786b20d6c1478d8687430b8c13e83a111253a8e74385cb1c9616cc4eb85b487e3177c3f687f104de3a8c03084c50c9e19641f88ea582e2067a751c1511cfd1076258841c9d4329bc005800912f53a7e3d68a7e81b305cc06c427d85c609f41724c2b9b5e30aa74ec4251cc93a6e005800d00653a662b9856116d93a5e3058b649d2b145c32c4e9385761e3a748c8550fe13a3e3498abe9d1b227c49c4e8b89c61472744c26f07213a1e2e585329d0b34446514e838ffa33ec3918b9c8713370c2f28388840306e41004e81810e02143b64e7d8e521ffa045c08b1cf9340e011802713a2177c29c408b8116023c68186589cff177c29943899b86362c1c48d229cfb022c04786569cf7177c3f84e79861e0c245994897912e1ffa67ac5b919e939de188818f07c939d637d87689ce707443354e71881e39be25d84289cdb16cc72585369c870e7c7214e6b910a222a734ce5f08c5399e21a853c9ccb15dc2974e638af614ca730c5d50a6532762bb853293b312ec2da44398e6210e44ec8c9c9b67021c6d94e5f918e245a6eec8b9128d0d861b08ddc9cbb0e7c40044e589ca147a72dc8ab0ed10a8e59887230545223644685ae9c9f17047274e59873e0c2e1b0830a9caf1edc5b64e5587523022729c7b7177d394628086ed0ecd393e08885a49c9b169425985a8917b392c2da488d82ee16d20c8c191111a22f225ac63f096a18ea725c145013602d26e7c02f0052373c50a4e49807a119a1d6c3ad07562f72723c4b90a3539161b38e43831e0f82720ca4f00120034005893c9c7f1eb46dd4e3d829e042a71dc7b9172138e600589209c6f002c4b64e358f5a2992049c0930a7d38ce15d84009c631cac5d044fb89f618fa528c7af14a1006e00d8019188603a212dc7af04b538be04a853e9c5b)))) (q (q (ReplayFast.packedGroup 6 0x17ac02e85ee8eb71d6c3ae492f8aba24ba1ebc2fd07ad367e2b88d9e9be300b46f849e78ac2279a721c82d1c85064641c8e448107020c0c84df793c237da443c315110d39664168e589b4313d46d04ee58d123b921dcc323077110762ba8e7e880f101c20e4f1b8f523ac2681c1af1a05036604e80d89c4f01b40058009001a24da700c06d00160024006898e98e701b46394d9d80163802682c3a303ae3c6a444c1871111335e64489ec951333042d74a858c0233ea540c5431882323253ec011025929de0588a7386620b52537c3a31e35299e784895e80db01b45394a5f90ba376a52dc55b02c123de0d781c486db23dc1b64a57816214da529c58b0a65293e198858b01622f1a036c06d15121e5c6824971909231aa39bc9710e6d01b60368cd687ab0cb4765406d80da296c3ce87a507aa2a12525cd13100926167618eb5090113ee30284fa9107220c01f406d80da1e5c4c243258aa2389a044c1ad038901b6529806d149602247b5808f85fa1a140eb866b011b257c4758c6e81133dac52b872314fa0c944278cd680df1c746ce8d4e80db023c046808900da3db453e806f0e321e5c54086b50f22213c54287a1149e0ccc1128a5f0f5607da52fc08d0112089c0d68224811720b42fd891880df335c52983a3011629bc416806f0ffd21e638087ec80df3db453e89a30d6a1eb43d58a7714ce1a0c52f806f10f1299e3d58a770f5a299c688808f011a022465186690cd6297c21881cd1edd3db652983a3011629bc416808f011a02247b6879715021eb43d58a6714ee180433f880513463444651899f1aa2297c21881cd0d723dbe24087d104493db63918f6b94ee1eac66b4f69928e18fa7b3c6010aba30246838dac811729cc0458a569d0b3a144d14f6597de30227b1c60b198d3d86007812c985b0a846164f5f8f5e0f3a7aec7cb05a5184e06186130a7d31a64638c4918d103de38e80568117022c42880f6987f12842d7408b81ee022c2c28c3e9eb70e8c60443dd87ba337a7acc8470fe11d76373875d0fe60d7c1ef4f5782560d6a7aac9290a113d4e60989a513550b261af82c88787063c1e14f51825616d27a7c6891e4d3d363d08e409e97042c084809901bd3d261cb88009e8f231c6634f45816214ca7a1c4811d6a120a7a0c45908221b72461c0691186078279fc3b11e7e05145f14f3f86360b4a79ec37d06ad3cee37486cc9e73208c3fe4e6f97b239ba79bcaeb163e29e458b442782a6109c79ac011016d3cce12386e29e5b0b5416881511e593cc61688f2f86f20dec0304f2d84de01824b8c87312e1225636a826d112a1c4273ec24506ae0a5c36f427784ee39f2795c35906ba055413080609e530ccc19a80449137226c4d34f278ac225ba792c5790a5d3c8e265815500c122ce79085e51a4632541bf87ee82cb16a42d18165027a22ca790c7f10fda0e0464a4f1f97d20e3c3f84f1d8dda121c366427994a6002c004800d130d00860aa805304c22fea00fc7ff09c2008413c8bdc803b007c00e86629db302ac059812e948f3b642d9493b948e002c006800912753c6e17a82e08b87140c2e189ec8b8f06342e3863a9a4b054405a405380a6349278ccc0716cd30b615287408007000c6164ebb80063aea75ec0031d7930ae0018c2a9d83000c7604e9b80063a6a6c5c0031b15372e0018dca87e3000c1f8445d800611726e4c0031b9132c60018cb09c03000c70049438006250a6e1c0031b8536d60018db480e7000c0394a1f8006287a6d1c0031b4527a600189e880e3000c0384033800600ca03ac00300e900de001803693df000c4f74d2580063492691c0031a451c4600187109b1b000c6c64cbf800632fa64ac0031929316e0018c5a988f000c6234cb5800632d2600c0031801307e0018c1e80c3000c0304bfb80062fea5f4c00317d12ff60018bfc9e2713242144f118c161ff2787c58b02093c3625d84a29e0f099c1614ef1828e04b26c2c5df187523d647a88531e05340e12f824891eb000c778838700e6340c47a832b058209a43f748f59a060e1c635800311ea0b44169826502a634946c280b69a070e1c3f88003070e3c1c47a8d031b163bc43f784cb0e2609b41684f07865e3c0e4fa896c9a07000c1c388f500b63c0c201832f12da31ac6928d029e070e1c0a787f09de30e1c42b8ef10e1a1fba778c857070e1fc40018ef1065623d442b83870fde32540a981c505ad3bfe0a781a09dfb05240974ef1870e3bc415e82bb038a0b42778c00310ae0e1c4f784029a071e644c8403592463bfc00188f517d20e3c384803510861fc44bdc15312070b4c16b8333038900d600180350f5e261c47a8be9071e1c0400a87070e121b9c03880730062253c68183cf131e0b0c41583a312060b4c1688153028a07143f88c65044a2144485867d0d5e1ae44bd893712821c8c76bc5051a85240e001838f002a248c01b803100ea0cd4199893b12420714153869705ae02cc0a9842d0fe221443eb897b0a3e11ec73b894112061cec66f4d03871e27d44b6832f10a61fc4679c15305a527d63cb89228713000c1c449ed8c0218e24efc8470fd9276e28984cc871321641c449d586460bc2073c0c501cd27462c78f1493931ad43ed49c58c1633ea4e0c43b137b17e429e416982260e740b449b5839a088a46dc60b0a7d2306305880082c3) (ReplayFast.packedGroup 6 0x15a454c505f8b5e12447f487f2901b20341a88a46901b189440687b10d7a1aec239905f08ea193c7b7505f948e10941aa812300c208460de8271042206ca7e1cfc317622ed441d8b8ca0bb41645da505ba0ae2b9282cc7971731415e3cb8adca0ab0e0403050538f2a38da828c12302a20d6a827c7a713214136006904b9ed61e74491504980c212646d14f938dbe1c0c6c681739e5e3e4a04ec173013a037a815c7a115d13a56005902a90c3218474a5047948e33042da5045948e16d466085368973368c6c68e6e88fb107c23e84b908253e160df8f84a087131c8064c4f8a32313a820c5f90ab614f281fc57b1e8940f62bd9039016214cc26380531d8240ee0e182d8807b06340c7803c97eb04445fa4deb907a0c4c6f5503981623bea81bc845200940d663b89aca06707a417850318a6e03d429746438c8e190c297445388a600da1b5c36b07c140b60c78b8ea05340a4816502f9a7e18fa417c82f17653fd6144878e9d231fb47fa8e90a05b05f427a829720570024006894ea05313d40be82970015409e59b883d176540963c8878904d20afa45fc8bf11153e1e7c38356a0470034004800b132d4086592883f16c5407e1b28db2a03b220402042c3844a088c13282c2a0373c4c29b42c184ca0b0280cc5871f7e14ca80bc44d0a994056645863c9b23132c4298d9107fe053c5f680609b23132c1348d9100c1404e19c83fb07fa0adc0a78060875f1cbc1d750118fd60b4c0568c94a01f1e0c3bd8270a01b0e141c18060a017132403043298b6616bc091849900c10c9e1948327008936261bf8d889eb3177c7ac5009863a3cb2803d00715260c045475007862a0c1c576492f96da2a9c5be8baf16662c6c5808b8b073217e4420892e9d4b1964752864ea00b32fc7fa90038fde1fb42f38ec0849b09841265001870e0b443f78c6b04da132c3894ffb90823fea7ffc72b17b6336a7fec8531b953fee1538e769ff306fc1684ff78fe21fb47fac70b1d81090e121800a9fe7177c4ef4ff18f02194a7f7c35b02ea04ba7f6c5bf1ded3fae0cf865086eb0dd41b980609fd30e047f3c37f00c13f96243874086830b441a082d6916721544594fe385fa073c6374fe1934222ec6a64fdf825e01840ba837f1fbb08ec1ab4fdb8f3a1e8456e4a53814e294a036c06d157e1a3c5c8406d8d021a6c560402180da0082791c06d1e453ca60368f289e5701b47954f2d80da3cb2798c06d1e613c7e0368f1e916701b44594f2180da3c821c4c06d0711000e03680029d7701b475d4ebd80da3af2760c06d1d81362e0368d8a9b9701b46e543f180da0fc222ec06d08b927de03689f6996301b4658494380da250a6e1c06d1b8536d60368db49b4701b46d1400b80da002a004c06d00110036036800c9a4701b4691471180da1c426c6c06d1b19327e0368c9e997701b465d4cbf80da32fa64ac06d1929316e0368c5a988f01b46234cb580da32d2600c06d1801307e0368c1e808b01b4022404780da011a030c06d00c12fee0368bfa97d301b45f44bfd80da2ff277ec35b06ae05d477e4fd98e021b827ebc06d0bae174c0304fd5862a158c3e24c2b816230aa7e9c06d1d821fbc7e8c26d05ad38de036800d1c6d338e03686250c4e338a7e7cbb307462cc27e6caf703ae2e127e5c3a305c534a639186891a513f26329865709861472797c06d1e5d30ae0368ecb05aa30ac135815507253f1e137826d05b13f160368be90dbd38e6036800d1c713f0e7e1882f10622e227e1cb8b106a2eba6c7c17d1b1d3f0629985370b0610a27dfc06d0bba17840304fbd8bee189430b8bb9171a20a45254fbb8ab2331a7dcc8051f6f344c3354a4b8e46292c6a84fb58ba616d27d9c82b1f630e8c4024faf80da002400680349f5b1b8c36e829104913eae1cc830102713ea603685d90bb63b046c54fa780da3c7c3f64fa5960e209c58d4dc980da214c6e44f9d86721eac56f87ad15ae3e7456986b90fb6214c7d1cae70f3a2b727d0c79f15a93e763d48ae913922b8c21d87230d1219a403687a915d227245718723182626947ce8add0f3a2b9c7cf8adb0f462b542ef852f0fda1fc42648c469f3f257444c85590c02331a7cec85f10a62b6c4d58ae69f37075c348866c93930ce442e89c89f3310ec2b08ee5125724ac2a14f97802612741254f7b82e63dea7cac17d02ea16ca7c9c12306b53e463958ae09f1f1adc6cf45019912323220cc5010832118a7c6c17d0ca926164c28f8b80da08640224e47867a2f1a271c4e31c8d0ba61d482e89f1310c44a64f8784521b3a7c2c1e70445225603684a10932048c0958061112a01ca45cc72b011d1cd662488b910021ff42d1828109ba1cd27c1c06d0d6614642c78f150c9e0cec19c80451d8612042068cbc9f0315442fc86389eff1e945894f7d85ea0c245574f7b813a04b27bcc2ff073206427bbc6830cfe2d1274dc06d00123a6a7bac6690d0a19fc5624f73839a0a6c10f4f7189c612e428f4f6f94c616dc2d78149098e17d27b6c1811ae539a60d181a50296010c083441b8aa219fc21d841b0a0a39a46634f6b80da002c006800912fd3b4e22c8e4588fe1204260842c9b3f010c1124d9d80da36721ebc56107ad2a161e98ed2910f0c4c6cf475d85fe3d6a2b8c571110d1d464148a848e9f01b40a280608bdf1d3c03d87508bd7)) (q (ReplayFast.packedGroup 6 0x2dbc5818b4917462b2455481d713cd42b68568821134643da87fc72b100d43e640089a31a2a42b459a8b6f16061d7455448638c2a1edc87587ad10c61e3c35d50e98c2e413286eccc1081e01d2544ccb11f2a2a243f990470fda43041f48e6108ea39c42d788110c8e0f3486e83c8951332c47ca90e921fa0f4454490ff214a161487c50ff9f2a43f41e8807b0c621eb48524f919f222b7a825c009209543f63d790a4a1f739c42d750dd80f6437287cc5332182411a87bc80721eb2cbc3958b2c951301ec54450f397561cac5d150e9902a43a2878cb3f15f22e4c5c88b650a8e2a7a877cb130f2e2c6a876c33105a543ae23984c10a3543a6658904702ea43042d784bb081e42e421450e780120052872c56516c5438e0eb8bf8996332c453185b506a22f063f98fbc861b0c3458082f516650c365e0830ca1c320945c450df97662e3c41d8bb6a1b316d44fcc00d001227e42164cb19f7a436465883e90fe5436653185af1f7a43641e487af1aa7354c3d18799172d43763dd8630a1b320443f6481b90362edc40e8baea183026c860507ba0f62ee45d888291719418e3ce8bb89f3310ac217801113f10bbe23984c1085d02d605a8f95001642f417780b520c63e54005904706a21fcc0918289051e0a5c7cc90d92125436e5dc8bb110562cd286cc7ab00261f1c853909f0d7e109403081c104e1429e359878f098210a27ccc2ef214e411a177c0b51f2a0bbc005482f96922eac5d18b6f17622aa42a38b029037206c4174547818a3e6222ac54708a90bbe85e82eea1af0a9c59542ef80ee418c00782ef08ea14cc860904685df02d4660801305de10a2868c6eb21a22e6286ac8150b5d433e14990cd848206ca831d063016a004c2168a630856017c2d7817d001631cc12090cf0d724332869c81d20f143465d586e91761433e7de8c9b20b733ac82d50cd8366072c865cc9b1f79432655f8b9117262be461e90c79a2629e2862cb5715e22c8c5a98b5916aa2adc38e808ea18720043ff83ef0e46423285ec297051e1b7a831c013085a298c177c05d05dd3ef68318fbc85df0bbc5f2c17d02ea16c2177c00f05dd02d605a8be5217a11d403c800f148e43042995071a0e202cc0e08060a183051409650b595be2b5c56d8ae915c62b4c7cf90b4978b2f145a38b6d0ab22e2a85fcc49187942f603c80b50026003c214805d025a291a85dcbb917563ffc5d150b988ea14ca85bc7a5172942d656f8ad715c23b9456950b383661ed40fa50b195822c54596836115bd42be0838109029602e27e6cfcd157942a662387f2a0e34034712c31b05a12f9605a807914c6003c009842d00ba0bbe09685b4816b0bbc52383510fe602d400983970cfa42a435986b50d4e10a402f84bb1e662f942d785f70c3e185c83881cb1d9a1ebc8478e2516922dbc5648b0315522e8c21d83030795389671290ad9a2242ae3ce8ce8a11f423c5dc50718d4e1ad403d90709c4b268c4008807103e3892674cb9316ca2e446748b3ea153291c853c3510fe6429685290598f2a4162852cb9721431e745da50939fb6426a718ce31175120d65c9872b17210bbe05a801305de1acc21542ef816a004c2168a630856017c26086a90d6e16d42d783510c3e185c31284f505dd20365db83eb8f2e2e6a177c07b0fe60bbc1d887bc85df0afc431878e84232e843cc8b54816b084417787ab148e0d443f9812306aa20340078397082a19f405a85f70c3e13b430b8f33214211d423b86b9084a14cc03083eb036a07043d7909b21261bac84588351d06268c4a9866317262e4455f8af92147075c7ff50a18d7e42147ed909f86663fe2842cb49210a2ec284ecb6517223b9459f509786660b42847c79d17353a2e3ce8b94816b084417787ab148e0d443f9812306aa203403d80790026003c1cb84150cfa16bc2428491093e10a403087ad08ea11dc35c853307d606d40e080b50f5e1f1c1e7909b1d16423c84b9092a1372e6484cc7a515cd425e375883521163a0c4d189a112a6258c3318b93212b1c74366509397662e7c5d38bb1158a2e2457f872b03ae207c7dc508fa11e42465dc8b6f0c022e32847d08b0f3a41ce8398b64a11b2e143008b66a1172e6c844c7a515d10fbe5d98b6b0c022e221f5c07b00f209c416283eb07de0ec46ad8f4b0169421e5d28b2d170a2d9c5608b9d15421d446ef8ffaa10b2ee45b78bab171a2e8c7cf8ee4a1072dac5d98b9f174e41fc840c72b129941fe5cf843b168941c62da83550f5e07d40d942ef84222034009842d14c610ac02f84c108da1ab435c82ef20e13ef65cc87a316b90bbe1cb85b506aa0bbc0e58c9b0f5e418c5d88b9917462b2458181d71f790bbe03d82eea0f720d45d9881f171120d640e883485df06cc17781f4906b20d45c750799766208459850719e6617bc27b505d96da18045c54211a0e2291c1a887f302460d5483c842500c2417483d82110d7941ee83d8fdaa0fb159c5cb507b838241a283cc6bb0d86079c0d981bf20ef3f6c82e507194c641c283ac7f30fda0ddc43350738c022e0a838c5b506a21fcc836506f85a20b5c19880b6a0db418c82e506b972a1e5c5d750698cea06ca833cb830f2e2e2a832cb6d20bf1e5c5b2480d8c4a417c3d4880ca0c71e743cf8b52a0c341848318a970aba2d42831c5510aae2a72830cb63169a) (q (ReplayFast.packedGroup 6 0x1c28acce0300c1090e3a48cbd085a298c02f86e3111a090c7d6515583860b428a8c79d15f11ab635690471a3e14ca899c4ef1981001600290a5215a44cc002915108ea42948568879196a1fcc3ba9155084a39847608151072209847e25157960e0e8c575514d847a1b8a899d1330d6e017402f84bb229a44e276ac11d024e3b54030515594c61b72672cb37164a339459451538b5e347c2da51519ce21b0439c86dca29f10b4531805d00be16bc8a6c5b51466452e0078faca25f16cc887874f01363b56701807098772dbc5d18cc716910a5e5b48b87226a3232002d0a5215a30ec00241f187522bc2002d0a5215a44f40028475228e10b402f8a630b6a0174519800f049e1aa489786b708ee02d40f881f30f7a05dc30f900f0fda1dd414b41f1a15a451c53185b5085a0174519809b001e05dc7bd85f7101a1eec318807b03e20bc417987ed196a1fcc40c8ed506be2eec0828b1b17162ccc5538e5d2293377c7215147a08e398468fc177218127963cb913a800b4294856913d0bee44bc05a867d1ce210a421585b500ba1fcc62d810d14663dec3f6835f1a3e026c40c8e610a9e00144f286ab0a921ef24f2c9e505e6203451789a3134231dc45d87c5163645166a68b00800b1ee4360831d000a083417851439a26201a8a0ca990abe2a520b6cb1d07522c0a085c10b13ca05b4083513f963a2e8c5d58b030e562f8289ec5af0d5a298a89dcb13073e2caa89cce710852131c2d751378e56015a89acb17073e2cba897d0a519da42b62ea8cbca01f002409649d98b9632f2356c5af221e01e466042978f060a620e3c3991655059e0b387230e3a2e720b3cb9f0e562e9a05ac6ad226e44d405a84c702ce14b42ea8fd70842071c3d586bf215a0fa484941c78d5a44d489b80b502ce1ebc7eb852d0b96403c4ec80130d6a1ea489783cf06e60a5c0e390d5865e0b4a14bc0b502ce3f5c3569135226e1ebc80789d9081e10343d485cb225e0f3c1b987ad0baa175c009801121aa0a5a897c7c7225d059e3569135016a44e47de837f02cd44e66008fbca26f02d426391350d5a10b429685d521263cbc3e782d286ab1acc21442978b6e0d541a882710f0a0a5a89ac0b5209744146a9500f881e1b8c85e8bd906aa16dc0be904a85f72be417d8adc8ef308fc3714297a01e09c414b877909ee0032899c6b7085127660be89d8a26301cc1e7512f80f643ac14b483190622e345da883f166920ce5b78ae71606359c554483190622ccc41c8b8a906320c44198b28a25b42f411f86df0dc644ae24f8754a25301d43aa511b95d22b8c56f8ad322362b5a78bcb1115d62ac458f8acf16122c545868a9103ae18042ac8f16a24f16ac36e84f50ea944964d58b0ca247448c8928b8910562ca2892c829105a2cc2891cb8f1766210459b512196be447e3d38ae8a23b2ebc4148b8aa1b7209c4118b308ba317440305079a0f2436a88dc43b1a51445e0a99116a2332c340628a90a22f055416b511597162ebc4208b32a21b2d645a888411645414e18f82d4a09713d40064dd182f237427fac00b209537460ba809f00e1218e7b5800920a50a5e14b8ff48d5b218c05a86ad0baa14b4263910d212637441979113a01a0b4a888d111171a20b459a51119042207c594510d816a1ab4882c5d521493a4e42e8e929cdf2e342ad8b6e93b301e40ba8cc10b6d218e05a86ad102b1754409c7a921491ab605a8a63197a00443568fbd0b9e16dc0be88151aa61eb4318807b0f5e0f42356c14902ea04b21f4cf2f05ad02d61f489d91cde3e541f486ad221a441443180b5102610845f2c9230f3a25fa409ce7117c91ab67ca83e910c602d461f8c0d065216cc2d7823f06a239c43f988130dbe01cc03a86ad2229204e43183e9065208fc40986de9cdf0fa44318a6317cb1b8c1aa85b48d5b1acc356875487d3218c05a8be51f2a443473787f30fda443c1f48811079939be88680b510c62f947ca910f2222002452384f5218242e47375111a21a02d44318be51f2a44441e89113084201d43d79115a0b238da889ce710b6a04b402d8faca22302d44318be51f2a20548874e6f9cde1b72887c5af0b6639c486090b8a21b42f4431510b972e44263d28ae4a0af1e6c82b50d995f20c1c54f4be594c62f9488490d91b4216ba86cca6321b1442614b86dc93b31fcc1a8837f0702276403051079a2630f2882c00909da3d42881cc0d21bb43742d7510197562c0c5d18a7915913e867d08b5d0f4e2b9a7d0c7a11f413cde58a8f37156143a68748b5e9037206c5dc8bb510462ec287ccb150e462c6278ccaf31e322ae287bd00d05ad434e1a58b1aa0f341e48698837166d43a65a5855316e132c65d68b4b17662dc45d2843b0e3625324d9cbb717522d1c5b68ba1187a10ec6898ce68037006c4d9454796ae2d345788b3916aa2a5c2a38b5895132c945908b2d1dca2cc24f3cb2f187a2cb2431c0b519623e54544904702560d4409187f321ba16bc43183b3076e279c85290e921ab18c450f84f509ce108421180610f561f1c74990850d7e3f6c826c1c3212d279e30f904c90c732c454480b5208e04ac86e85af0bee0d443f9812306aa3e541cb90fd21aa0f3c76e807b051201cc210842300c209c443190a50f561f1c4f386bf215b070c84949e78cfa1ad43c781c709f23b3484790f9215a) (ReplayFast.packedGroup 6 0x411c09186c3084a018411d835704d619d48d151b3800a0afc216842b14c6017c3588f51111a16bc0e587b11e06433430b90751f79433686681ef001546b61bf87f2a34708ec0d95087974a2e7c6d39086a1972e945658b4b16e22c1459b83d7155543265cf881d174908361068298a14f085414c4fdd9f9e2bfa6d3cb2d07462bea6b5c24706b90afe00280b521960afc263852d1fae20be7978d6b07d10afe8d687cd235a1eac86585330156468c00291ad193602d47ee91390f521eb450f91ad000a432c64d91a31e8a02d42998fdd227217dc73887a91e6620bc0598da70852017c446863100f613d415f4d6195f22cac1d190c8857f1ad43e387cf214e358415f482f8f5e1eb4417879d21e343c45ca4fdd815602cc7ee51a3a19646b42c28e87015602cc05a917d000a326c7ee8e71085244e444684c10c2e2f94005824106ae0dc48d14fdd884a3cbc0308fdd17c946c61b883d4a35f2cac3788b2ea35b001464d90a4a19732f486551ab85ae03fc16850cba19600128d4c671053107b600581ed2199469e5b38ab9164a2da445c8af2a27f04a430d85b0a19b433400550ad96022ccc1d189b299071b748b38754800b001464190ad233d339689d90c8990700143d580051f7a3394641462d80f618b2672c6b31ce2469c1aa4297a22244fc6728297145e1cac8464c83800a3ef46418e710852469e26391a69fb73f6c84251a78f9a46968a985329907424c0028fbd190614b48d0d18b1fad466e5d18b9917622b2459a8b03231f1c8c047518b8f9e466413582d2a2bb1e745894c8388ea3ef42998c83232544fe89f89a31a223cdc3ce91a099073ef4212800508ea14cc05980610156320c8c5915d0f5a287c5118e029d533aa45dc4c83800a1eac0028fbd0b0a3a1c4ec8c830d66463a641c0051f7a161474389d91906463e7389152990700147de858513b2462c23986b9234a320c42f87af0cb20674845919b1eff3e8c7bf87a517313dfe40e90b6990700147de85851d0e27648c9918b000a1ae48d2908b20f23ef4212858513b245742fb87af145e320c4d18d15231e3dfa8d2cfbd084a00142c28e87016a02cc03091a5065e403442f83fb04ca0b428d2c0051f7a161474380b313b23d1423991a38f8e3a928cdcc8323363dfa8d0caf9075243221b0caff155e0d84576519f8f8e1fb28cecb1f174a2ecc5658b37135e2c12641cb1d17462ec45648ae7160605b40eb872317c20bdc641519b8f422b8c56f8aad151a2b340eb872306060ea46418be0a3331f3c16a5197a0562ee28cacaad1a3a2b328c9d153208e33048c8c0792181463e3d08adf231b2ab45688d0915993d9e1818f669a67459c0138d329d532c7c5d28bb315962cdc7548b04a3171ea40024f7f9efe2b3a8c4cb910f4a2b7a872c3fb07fe0cec0d04de39bc62cec8728b4ca30f0b5c1688335016d46163da8b008a032e2c5e28b6d0a0227b28c1cb8b168e2edc5e28b6d22ea32346208cc6a3031c8c02b49f99a1227e44734d0983ae34222f9cba316de2ec45c685f3169145fe72e88d10ff944fe8808d13227d44de5c28b11226e2ca2200c785080145068a08e990ac62cea8bec5871e8945c640091350e5645e2622d00d188928ee51d9171162d386670c8b1ea2f72c6c4d9839f166545e658a839f165945de1d18b06a2eb41745db5173a2c61ff28b8ccfb163144963ca8ba299cb339402b8b1d224a2c42013c49f004d45be11c82b104e1009624f8024a2db0e7c588914f8c022c32468c8d11661452e18e82d0a25f18543de50d7944616ba819c49f0c2e16ba807c5b30b6a18946604f1996ce33fc55042598eda09643b34ea7823a01826cac1471b2927e66098f9a93cb10ec7cd49e3961a2bcc59283991e3122fe5778cc715f519265aa8b4d16a23eec59c41bb917e06ea23bcb3107322bfa121c47715e1084686b8abe800b42948568005042201e44468cc1093239c43f98c4708ea11cc3f6824310ce186c75385b2848742948568211111a298c73884751cc21fb403c8cc10932189c404912e842342948568211048619243f987ed221e191c743915309323b044ead05722151d264f283ea8c93084485290ad085a298c02e805f0b6a452c096424384224294856800504861aec32484250fda443c854880b10cd026604c80328c9342b48a7447787322c8a121c211214a42b43a48243221e0fd63db87b10c61084685290ad000a02d489e82110c32185c30a8cc10b6a454c23b842d13f20fd402e805f0d7a3dec3f687f310b21ef41c8831d206511de8a386470fd90fd6216842b00ba017c23a84770d6204b47bd800f0fda1fcc3dc88590c920e44082824f8686278a108d0a5215a44f42fb8005016a19f48b686bb0d7a11d48a3842d14c6017402f85b5025a3dec007824f22de0fd43f6881910ce1ef440689d502ce1ff40e689a31a2219ac10843f58bde04342fb861f0f76403c3f687f31032219c1af83f5053220340e6816722d61ff44d189a11a2222ec3358d4d162945be40587eca2db4294856913d0bee00143d887f3208e1fb41af810d10321ee4406916b21de3f8451d516b95f245a63cb8b00a2cf1b7414886e2a2cb2c4c5f08af8a2c7458c3918aff14562c628b1cb1514562bea8b0c23900e6078c0d9515f837a06ca8aec5af093e14cc887912f22b701dc3aa4127824e))))) (q (q (q (ReplayFast.packedGroup 6 0x162c72551f186260c5454551ef962a1cac58b51ed815614da8f5c7bb22e947a64c1898912c61cec36691e7974e2e1c6f48766a3cb2bfc5578deb15d9478e58c8be115fd47864b389a4a3bf18542be854c97a7162c5e940d181a200ca8eec54f0aaa2f4c4ff4e49910a39228e5c0b32395476e2e5917ca3b320043fe8fdd0e46369a8ebc1670ffd2fb61b98beca3ab12fc26585aea14f429c5db51d39fae16ca8e8cb4908762dba742ce850ff902360eb808d14f10d761ae82990252002a8e7c4a108261b742798c82a39b3ccc12381b3093e1b7c14a8754a3973f5c29b4eab8b6616bc091849500c117d60958c0d1d560d642db8fd70ba2055425e85f4a3930dcc6bc91a29c6f002471b51c78016003400490230abe25022e8c5cd0ba1471624f873d0db9470e2e5852ea383152429751bf8a5e14dc0588598a36b09ac7eb519f86b20d6c147824aa1d72e846738ba88ce3000c3d58670a01f003409485b6800b17546a94003a01e43ac002800299cb33945cd50eb800a354a807c0051f793fc60e1906e9f931f343e38fc89d27313470c442f9d8246aa1aacab916ce3474579429796a2141459c41f39e5e461a0e5cab703ae2bc2002c1f30f52001205ac1c305a900160f9842f03961eb42e582970baa175c33e80b5000a004420784210b6e04b403c8c83201d02d60e584c70baa3f5c29680b5233d0a5e0f9842f0396131c3d6835500221acc35a8e710b9617547eb852d0bae02d433e85b71fe2467c096807900ee43ac3ab8e93211e1ebc14b519f905e424a7f8c1f30396131c7f851998de22caa888c03700661532217c6710f5a10ba870cba515962eb459b8b05163e438c60a8d0892573a2c5d8442f8ce21ea421745ad994610ec495442f8ce2072c21785d5000716ac3e380028b5733ac56a87a315b910be7de86710f5643840e58fd70b5a1084217867d144616ac807d08517b31e743ba8b908b5b072c2d680b5201d16ae0e585ab17b21b8411f8004a1c3072c2e58fbca01f3aac002442f839619c426386b3085e17547eb852d2316424a7f8c5d51fae14b41aa8bf704be46648494fdb96122ad45a08aef1a122c827ccc82321c13bc641d8b309b2716b479546719aa607ce88281cb8396103c338919f03e616ba66ac58d1e892a262c28ef083e707cc0e5840f004e19c47de87cd0d591abe30b861b001907ce33887a903e508365448b2e83e708340e5840f111a07cc01386710d5e103c2da8123111a003430f8fbd0842108c03087ab1fb61afc797904c8d5f01ec3d68630855f0dc41978a32841b072c207888d0c2e003401380b50ce21ea42da812303e63ef4210842300c2335435782af0bde0834797909299ab1eac35f4a3386ae0a141fd41f38396103c0f986710d66004451986710f9a072c207802703e61ab2519c42f00ba28cc2da41f38ce233540f94785a2222ee45c78839166d07ce7de81cb081e16d4091842300c219c444687a903e602d43d6863121263cbc3e3900e83e719c442d87ed039619c40f9840f0c361acc3c28f990b691e162c291a485df154c2ab8a9483e7072c30d8617001a19c420785b5024602d40f98fbd0846018411b91b5033e45f484941f3881e16d4091861b0c2e003442d81f305de1f3432c41f390b61a9c35a80130b0a108c3d7865900c207cc3c287771b253bc67f886508ce3072c20780110ce242942da888d1de21fca667caf1199e2a5a0e3c1c7162545c68b887fca1b7409c5db8baf10562cca813d0db204d46f68de8bb7166620b45c551bda37a209c4128b28a37b2e3c41f8b36a0b710ec2a9894c9fcf1fcc2118fe68ce3072c8528c9b0ce2108c82d51bb8f462d6a338c1cb081e16d40918671214946d61ba8356a1d320044d98cfb1fb9429e58083a3166541a6595891915f1083611b820d04e12f2e5e58301060a2aca807ccb104ba0d5a780c23706ad32c627384f50f1d26ce597891915f9009e446802722ce0032461d0e919611e0e40f8b871f9a336c5c241cb8396467c834477596ca2cfc5cd8ce91f3e2e0a215cb9d175a2d0c5b48b8702ce0afe7cf8ca283db206c30c8fc2839710ac00281cb057e07b2215c2bf0fe641da0f6c1ed09763fa483b41ed8b6a0d4c37141cb839620643f69068839707b40e5900f1e0206a400282bf016a19f485385f719a616d44469069236a07e435b842b0fe6316c75e83530eea1e0c8db800b099e187c4069057147229fc5d48b33174226cc1d283a70746230c7ff51b783c60a628dad069000a429c66985b50246072c15f86c1236e1fca853c0051e020afc05a91b483db0afc84987f3016a001415f81cb1e02403c8da8cd3111a16d484985ef0d7a0d4c83a86170c2a002c3de81e3214e07b28dcc1670ff946de1bf8061084a416a8dad1b304760d5c1bf9092a36716bc2d984bb024601828d4cafd07462cba807c0051e020afc05a900f0b5e202c3f69076a01f403c09184bb00c208ec1ab837f20ed3c0600282bf2206334c7a88f008ce346b403041cb8396001405a90690ce21fcc6c486dd070212ec0305069857e424a33ace41042b1e847b541cb800a0afc10a86a90d5639c421490471ea2017c0e58f01214a1fcc1a99068842b001415f80b52366411c094812b0f623c0c33a86b12272085483a90929aeb33ec38e8d74842b079c30b800b219a090410a91a88ceb) (ReplayFast.packedGroup 6 0x301624c8c04a47f0adc1fc520da41a2e8291ec8450f0148ee21d89f8a4730f1c2fa8070a46f05ac860523583960b84578521b893e486a8e2cd8d238948366848b00810329d40408a5ca1d7002c00689229e072cac5c18b6515f23c0c54f4ce9a1d633a28efcb91198e2d928e5cb15161a331c584513d96aa2d346518b38a21f1ed457c50eb80062114852500997223ebe55f8b2b1a122be2781c18f01cd23be1e28db500e51ab6887856b8b66430429b40278942009a236c05b2395078605690ec81a7034c019400380062032002cc130e761c9c33582750ed1000e002800303c22e544118b9683c3000c40c90a5000a1e5c5d7882b10522ccc5c585cf18d64422011cc991285000e85280050d7a07e435d867d1aa617544778b9517222e5c39190572376453c54f8003141e40244338b9307a60e1c3f986e71a8e11b44d189a1134a344463b89630e762fe43e286cf0ed20c1c13981ab04a60aa401181e088db2e4c2ea8d65187a17dc89e9072800723bc6a980050d7642942ea8b9720ae46ec54f914f17222e5435e85831d0e470c2b588590d5a02ac00184c90842411c5958f030e2611b418a823b16ca3cf42b183970d0d23be8528d530baa001435e81f90d7619f42cd87970f4a2e845d78ae50e463ebc5c5900917521ba48a7886707a60e1c3f98d4723be268c4d089a51a22258c39d90eb1e76309437c87690ece1344204827304a60aa4246c8ef0919477e5d485d51aca30f42fb9175227b0e5c2d78e65183e3cf489e514f8baa1fc43f6837d1d82132425f90b9a2a614da804c5d51f4e219c1c387f317d21c2485c4faf8f2e354c00286bb214a17543d28ae523762a9c5d086bd0b063a1c8e180b3000613248ef8ec10e262ea482386ad229e070c906846d1666402461e8b6d160216464d18d150eb915ae8ef838900b616447d78b2b21722a7c89d83150ad62d4a477c8ef11b948ce2e7845ca463241c61e522f97d2176c5fe87f0a45b392c823522b9ee2147c27486dca45308fc7ab52278bb23fa43f741b1851a06c40fb522584523092911c58b0a5d48865f487f2a43f13bc3aa4d99824636640b951f986560e1c8aa8c00a29f21646785055a29e44da7d7c5cf00ba480402d905502e60ca414782470c2e186c7d751df8b9e2fa433891df0fe516462c88331015a066c5e351df8b9e3e9c76087e70a2647e27d4cfa91f4d11b68ed91c308da477c3dd80d8a43b070c030521b936248228bdd1bb01622f4c8bd8fd6a43348147eb5217a2aa018290ad0392376410c1ea521398963ce28c0cbb1166a460458e456b8ad61a1a905c5cd0a26193a8e0ccbb0fd946ee2c58f44a2f73f1c00151458e063cca856c1c5035e1b02002c005101941163f8877b0fe540c614783589d4309b47964ded91d60b9a002c005103233a66a990a50f03175465f88790fda325465d814720890dd60a385b283c7003475041b986ea0ecc1ff40ff8656070c10e40058cfa06e435b90a50f0200145d08b4717521cac6a985d501fe17dc6b289a31a22328c5b681e3238215248a341e38baa3c843bd8671238103fe8528d5318b617543c0800517522e840dc86b70cfa16cc2d7845d021a39c43bd88550fe60d7c07f8b1b22f633a44d088bb0f76451207fc5d50b6614dc04d87f30a5e16bc64d812906fe3fa41a88e4b1d5612442bd903101fe25b471b90ad03c60bc2674cb1b0e561ff45f08ded22e900163c090a503721adc33e80050bee1e5c5c88b3f172635944d18d1118ee33a45dd86150baa316c5c18b2b0ada1f1482b8315207e2a7a002c781214a00143cb883523762c4c5dd8c5b0b662cac89d845d021a015c3bd89a10fe622ec1af834aa3773c843bd8c9b20ad1e06852920b172e46ec88487010ce248047d3878123f146ee2ea91baa41742943808671000a1fb43c091f92415484638c89b0a41f17542974081810e0204532843b08cd483602f8379038631148a590a68a2b1c1428a471589921c52902c37922a947ae0a2905d9ce214da799c4991e65237e67980608d8305cc24c86e282e705cc030451586f20ae411f81c304e106e628a8b9703721dec852870d0e1630043d28ae505933b043f841b98a2a2b1c5d086c10ce242949028ba90e5606e458d82c90ffa26a443e8d530baa316c3f9852f1666470c1af858b17162a9c1888e4285932b1c5cb82c9196a2cca164cba117521cac0478b010f4a47ac57241b98a2a2e849028ba90e5642943388ac7172e1b046a985d518b6326c8e18e6515ca41740dc8e790ffa237c164463d925218f28f5ce9123d5481685286710a2a2e5c36092051aa6175490091088e631cc42208668a3ef0f041df8e368c7b2f7428481870c7914568fb85150e02429228ac6c123ee354c28a90a50baa482e9009056a4133f5c19450b99fae472c05990b8a3fb0dd48fe45158e06126428a84250ba6133271cc0091c71481e2698668a40b1c0424c85150bb21332901c515099941568fe8d8920a9480676087f2a3ff3cbc8fec35906ae048c8fe41d583aa1ccc33551fd847e01828fdc02f005a19b28fcc4990999470e2c191c291ef097c47b51f7a0ae1b0482c8d530f2e32d474885d5200a20d455f8b2b17061dec18986710fe6326c5e9835f16262a7c8a480569d23173c42a8e908593175429b87f301420b228fac16b0286067a8f9c52f0a6e)) (q (ReplayFast.packedGroup 6 0x31345ca5267a2462c4c58c867f24cd43865cd867f21c14a868628b5e9adb1e4c6b6851aa53f3ef494ed22b0b554a6e592882d16c53b8e3008ee2916322c408c4d719ae22d3294ccb51103e2d7a94bd2970d221a245625297968a1a2c55a4ded96aa2d345af8a9715e207c459c8ab7039610ec6f6524f8e461a249274e478b2a391a94ac59325214a4e2c983350fb54a4619e87daa51f1e146f18b51169a2c8c5af8b39251b0e7c655403d986a0a9401e4d03a2ce340c371528b9bbe3232944cbf1153906461218af116462a5c17f8b51169a2c8c5788a9703224a1e63d8bf0989f216c2c787db189e26126edc85f0b26376a5f8c2ff17e13aa683c8ea894c7298c23c841109d61162627c85b0a32313c32781011d86120420689d8930b216c28c86570c9e053c2e8819f00f201dc4c292858f261e443828756a5071ebc57552818f522e9293fc7a916bd49f63448b3ea4f72e343ce8b82a4f309ac0304cf38136051405b48b997062e3c55e8b29170e22e457b48d18f462be21c2c38519e504e63488abe816b04e405a88d113ee17543e985330b6614bc0a2867117d2464a937c7a515c5234609c87a911a141562ec8c011d8209b43f7442b8f4e2b7a1aac167224610ac1aa89a321d2352c82a4c1b99e2173c60d8c469f3f2ce45a68b511f3e44f2468c8d10b5549966758adca48f2d7c5a8882d1645412e3d287a315a9234605a81390cfa4754923926511a21ae48259277046b48ac939823524dd2346468927796aa49d63d18b90a4cb04e493280b4a3ab21442e78cf10fda4754760526f8eea448c937423590a608d2939d2651f52372440c88511bc649bc59f8b9b20e6152c5b2526fa4de49c63d18b5ea4df1c8c9368b0d16120afc588526d8e46352c4d18d110f4644f2932d22b24c148ce4289232a417180420d48d1827202d491586bf24ca491c930926b2416448c3d688d0a41721442c78cf124163b02935d22b10a649a61979000a4cf2c3458f8b1315622c4458b8b070c020a9c3748d74a4cb04e405a922b20963ea46e4881910a249843d788d191a22c7c5898ab115d6463c58348d1a4ca19f44689267156e1e8c55f5267989a1e8c5af918f15e149965c18b8f157a2bdc8c78b28989b2e6c8398af903ae0bf468c48d1966e2c945768ab311a23134300926383ae3ee2930cb5924a71e8c5ca522b909e32946008ff6816b02d477851618f3a2e428adce9b001242ba895cbb10e462ee2672cb950e462e6a544c07922b51d4e2658716816b02d484943559a221d4c1aa40b582721ea409c8ce50d723ef4544867d016a1c3c33891e30f5a1dd43ce9084816b04e419986b9151202d473891390ce216bc21187170a5a3f1a05ac1390d721eb41998a8908da48ac05a8be5037e427c3e6852f0ba63f5c8068f2d22c245348958392816b47b405580b51fad48ae4dc925308ad339609c87a91f7a04e454486bf0b12491c33e922b0e1e19c423691e317a614bc83d85d31fae3394197900d0f8e0b4413283fb080605bc0d05165a2ca2e6a672d08f19ca1e748cd525f82ce1c6c5d6522b95121afc09c922b0ce2109438b826d0f9e3cb2915ca89209604e435f858923c62f4c2978535008a174c7eb80ab0f9e497c1688f2d04c248ac8e786e308f6127c22c525f84da07048e78be4a3c7172c873c5850a5d431e00590e6974f2e9c5628aff218e478a06ec0dd013d493e6888ca31699491e3d78138a1d700248754f678f522e6a544ca891de13c260628f08951304e43d4908f02721ad4359924716923ef454487ad171a2dbc21d909315921ebc8d08b0302da3d9c554410b81620cd42c6810aa48f04e43598fbd0f5a2a2435a879d167e2c4c55f8b8316ca10ec84987af23422be454f83a91ecd48de68b82e6a34302c42c691a11e8937b66a080c5060637b449c440190b61acc35a8049067606742c981090cae3d2c0bc8400995710ec65551f98c0236b2825c7ad02713bc65c8879d174534be5b7879d16c92a262e58c530b0a2a2491b853283e307c45854ce996861cac5a54969906a2e6a457cb570e562d7a3a9cd151a22328c7ed4139827220648528d530d5b175422e4465907a20fc5c442739de22ca211ad1f918d504e6674823502721d4c8258464846b429409c8003046a497a093cc3f024e16ca09cc00302721ab48524139800633a41398b1b0cfa2ebc9238b33214a493c9308b8b172e2ea43748ba10e3629fc51c89eb209616cc2d7810d090a28dc4b2896912c6345468888af12ea1d9c3b484fd0f661ed45b68b011a5e10fc1a583d90271498659983992309497e139910aa48f42949238d52a4bb2c645588cfd160d496e5cf925996622bfc6848ac4a4af2da46048aa284e74294001924f04e549562ea856a8d5b21244a18d5288cb1ab46a9427399d21aec35e8273214a000c33e8d530f2e415c2ea91bb16262a7c92a87b30f6a283c8038b2b16ca2be43e280c50732119292ac84906564002929c0790022126c09685b6a4a3051c030437586ea0e42139d0a504e6000a927c5cf108e1172139cd5320ae491c11ac8091f51056e1ef83e104e6056c11a524d95e2492e3d38acca493070c8a552478baa16cc3568c3f0b5e047424c8be91da91d4e03c80770ea549161a182d293e3127c4f85243887e305a1c9cbfb04c20e4a920c16f02f20422889c32b2225) (q (ReplayFast.packedGroup 6 0x298a626c2fd18dd298e8c98b0a9497457458e487f90b6163c28c87db1e523d0a1aac5ab06aa18642fb8fbd2456173c42887f11f4e0d7c7608c1908ba059c3d78465100e268445d834b021a16d22e1c79d165510be1138223050e07da192c18f05fe2fc443f80e68323354c0c882358b563ef46e4926a832349dc6758191159e1ebc5868b0b162215445838a5513860d542fb8aeb046a2c6442087a9163e1c8c1d188051346324c688832519fe472c29e8a91088210fc8718c1715621a2c3354235961648ac89441918f5e33ac0c88a4b0f52448c1aa85f71f7a10bc56b8b71164a2dac57991d9134634546848ab91972170c8718234885f10bc0c88a4b0f523132293c7a3170510be67583550322292c3d4842f1f7a448c9298527046a1a245318b4a8a4f438c29391d4885f119489185f715d22b6c5688e2915c62b34655855108c22b4c54690e3085d493e54f8af9248733fc6838bf094970d543d4929d0f5e1e142fb8a4b2486438c3cf8bb9166a2c0c5648a431a2e3422921c4650f0a1e7c5b78b8d177232ac5a44a4ba0c21e7c5b78bb9166a2c0c2308aa883230d546758ad50f5206449158b530f5e2c8c5af839f16b217dc9238a4b1cba268c9278b390b86438c0e5419186aa1ebc5ae8b2316be17dc9238e5d134634540c88af11a122adc871928e92af19fc6a789571a3948d619c92338d721f6a905c12102ad47ce35a9290a3271e8c589433f8fb61ebc19f4eb38b1e3aca8bcc58f0a3227248a3c0451e8545066838d669a171e44685878aa2531e7c58e50e98676165478a50b18012003485850e38b2a010c35c8db90c6205ec0b88d72a1870024006800b128142c60058990999b19fc38d86e91999421e38d8b56a0ab4a6c5b8504d898a147a01ec841007940f63fb90c280df1ba40374fb3801e3eca1f8c85107e13e0e2ea8f828fd71fac6b450298d06328a7fac68b21c53f7e198903c9d271d647494f3f86f63cfa652c855194a348c7fb403d803200f26cccd9900c13f4e3fb90e8803f021400f4cab8ab232aa7d9cfdf02650fc62c283f09c5711047154f978baa47ca002c67f000910062008dda811b0c240464a33876628ca7c1d147241d36460068ff48fd71fac6c848958db222527c0c85d1f053df602f8fd2855f0ecc15741d58d0a0752417c05f105d3dde296919288331a5420c4f238b763e02542c34515093c662a98cc691df1d3447740ff856e03fa749c66524bd27062ac89c088cb0d14749427388ca09ca186c2c706193c3618d8c2e9e171efc8a0445589e211526e6c07b1f2d12c62588f0a884f14b42134817902e40a25fbc40f1e1929d61378f22936b21bc4358bdd136a21a24f0c603030e18ea4dac72703b619aa21ec1df0cd50dd63008d6486ab3ef491987ad24ee4a7c7de83550f5210f44da85ab0f5e3724891837513c2298c344927294c72cfc7bb926c93c32c2c5888b0d1612482c58943759bc60dd45cf49b586aa4a7c3d48fbd016a16ac7d489b5066a298c60087e90fca0b4c16880a504be07045fb86df00e644a24dacfbd06aa10f43d48dc9253e1efc83092610f5e170c58a8b11161a2c1c5488aeb0e4618046b78fb28b8741848918e930a4e430c8468afb1346324c78c45278e4641846a589a31a2a3df48c687231a96269c69f89a3192634542938a93210e2bb2293cd152162324c6888d150e4618041928dcd0a7a149c220905517e2234221ec7a908b90d563d687af06a90dd65c48b1916d62cc49468b4486ab1ea44da8fbd06ea21444298819253e11740b38355162a27845168a7516aa2e145968b67173e45e48468b9d15f6352c2a889a31342269c64988bb1a7e0c9429e85c30b8e032c06485b3021a0d2c1a68363045e08c44458df7087a00021aac0b51f7a4a7c3d4837510a6214482685ab08ba49844da835514c716542d78f7114c543868708ba4a3ab1e8c5cd50c58f4e2b6a843cbf1018a0c94594504d8f5a1ebc7de837510a21ea44298819253e11740b3904d1a96268c68a8f7d0f462cac57c8a9f17e22d92826d06116222c3458c8a9115d62c5c3008d6f0ea13e7e78c8afa9efb2d345918a9717e22bc260dc4bf0e2526d67de837510a2214c40c929f0f5202d460087e90b56306c3d787ad066a26d458a915524cd26d619a8f7d24c2059c6a589a31a2226d493a83351efa49840b38d4b134634444da82d1038631321aac3550cfe49f21aac23506a926d65aa8b531f3e43146a881c3008626d27bec335174a2ecc3d782d10386438260dc5ab06ea3ef494f87a90f5a1fa460085b910a2214c40c87bf08ba1ebc60d8b15209a499a60dc16720c2306c7be9087231b1e8c5b250879a96269c69f89a31a22324c68a9087165242c69448af6a10f180419289ed1b9a18ec29e852709fa41540c78cff15d941565508a8f153e19fc921866a9efb41845a88b4d16462a5c5ab860107861d4260dcb8916622a941f783c300ad11769388b9a885f10bc58587a7159d10be7498d4b134626a468a887d216210bc3d3918c885f2c8c56a8f7d24690dd67de83750f5e10ba1bac5cf23aa33c43f6826f18360dd2217cfbd08ba3ef42ec80b5210e16ac19a9055085e1f6a7cfcb5516be22bc5a98f771f3d421e7de85d9253e1ea42d590551d82425c93587ad210d2e9e5d98b9f02ce2e9a843d2a1210e31363d18b2b157e) (ReplayFast.packedGroup 6 0x185c4c242418482186c0b786568433151c01280b90b1e07cc359885b0fb622cc28c8c4f0c2e186c7a185cd0d6608642db87910f260a441a84547804a02e40f986b310b61ebc28c8547189e186c120cedd04820f3a2a3c0250172163c0f986b310b61f6c45985190bea313c30b8f430a8e173619f81011d6617346c945478d6608642db873f0f2107ce01285ab13ca1ebc2a381f30ba241e443ac8750f3a287a2e8c8510b9e0a3e1be87f083e700944c785d1051e3cbc38b805b245207ca147c5cd093244fc76e83cf051e1b922a3c9e50b56151c1be8fbc942f1a2c67e4875a0f22e8c5dc8bb1166a2b245818bab10ea344c7fa45d1a17a44b41e785d10c360ca24f2c5ab004a02e42c786b906661f6c4288fbc932f1254266493797462ee45d88b031a0a2b2489588e70d16318a461caed10562bfa351c5131d4917d630d85f48cab075c3918e1c8173009405c821a8273321409c8b3e8c8b2d9459f8b9115f2279455f40b9817200944598fbc8a8f0d641ab8123025623dc8c3413982722e421a8cec906a107ce13681f2872b2cac4108d6086bb36a48d483a3233102367208e391c020034713808d04f10d563d28e40811b02344a24351872a0d5a158cf1b15d109061448790846b303412082371d5601ca05cc0250172086e11a835483731e7458e40b9804a195430b861b0172217c10d86450b9a173c2e885b7056206e210dc0250172217c64c8fbc84270cec0ce8a628173009405c85cf1f7902e67de86550bee35ac46185ef0f5e009430b84570c3621443f887ed07020df47f484bf1ea2285c05c85470b2637042da835106a6084c35192a102ce24dc4cb8cf10aa6420c4b7882b1659084e19e87db020e086c109835d006124de2f789370016300419e91b70fb6086c08345478a8e1e8c8784d6b804a263c7de4cf196d620ac5924997968a20ac590498f90a23522461cba516962ecc34488c28cab009432a8fbc929f12fc03049418f3a2a7a49bc9451282005449b8997131e253c4c3843b0d12425a43ac16710e90f5e5b78ba316922aa456483d7160517d667881290bea35ac0384cf180ee01e4807465590a2173c67890e319320e047f484c518321954327913f0b26067a931cba317722b24581912b02da498a85dcba315922c0c0eb90ba8e8327745148a710e811b0642986c0804b1eb4012525b83d20892917c1d7156547365dc91771a2e28ba8c6cb1116522bdc6848abca2ef2c7459a8ac91a122c0a818d03106b534165d18ae7166a2b246828b0287870f0c40051678de22b820e4c1c9085d26ce4d98da7100126ce6b289b2a2c718fc3b283e4a28b120423f84c10a3d449e92d8b18a20f2c1c5588b13011e2baa858c2e31bb245da521d1631486455c40250ad9b3a0b0a351d297173e2b043518b40a12f0e8c6734f7582ce237c4d189a51a221cec7ba8b2d212e2e72851cb911ffe2e4a7c3c6e70fce3e1a673d10719cd425e5cf8ac11f2b1ba46a74f9385ea0bf45564f6f8f4a2b327afc2f505c53d5e57c8afd0dd22bfa6ccc3cf06ad322631f8c891ac9237e46f8da711be35948d44d8f965a2acc8518b2e872b09bc1ca4d49a45e438a602c7a516c925e64bc88f6804b08d401247eb973633944d546c18fd632622dbcf6b0f3e42c20c8d18d169900962d585b70f523ef436085ab0f7e06441be909f0f5e448c0128c048d831b047de4c1d97062e245c3806f15791b063df81910b560df401286c102563d5c8cf8d8704be49d43f746c18b56448c01286c10f5e30169508c018f46287e5c88b9517362afc3458d6091bf059c40246c18f7e06441be909703863004935919f1936132425f81290b5e352450f437b848e0dec7c9873d001604a41ad91451e5d00962d580250b6f48ac7de437b8e7e09147c9434f966e063c55540258f5200920b9c3330d720b0a054c37d1b3248a46c4807300e23d7a012c7bf032216ac0128247015247340d981730f5e07d414982950e2105ce3df8191212e0de41bd8a75069e2fea054c7bf032216ac01280a9048e06fc0e090ad02e61d4c25f8c27069f288c19440a9848e003c1be8f3d213e0d6c0918be9230e44b485640258f7e06442d587af24e60d3c01282d105ae0cd4679835b06b208fc12283cf1ede01e40388f950eaa02a46028060804b3cbc1bc84991ede2f9409588df0b6e0094641434f8f7e06441a781c511ee09b4135912d06ad0d3e3df81910666070c7b78be50256237c360834f004a18c46418d8f09323cba46fc7170ea630721a7c12b065217d42db834f0932237a7b7c4a11ede1c5c3a984c9187e22346a4cd490c613dbe2508d33239e459c8938f6ea4e70df47d4927324eb1f2c1685273a4e60714136912d1b1149ce0e18d999802326c3838d98a4db34d4590526b9e5e0184091919e9b030cd46c052678f4e2b5a724c9bb1c9201fa6e2c3a31b89497e282925e9f6318047d8525f985a1db2929c7a715a110fe21f8668a4730734913c0770585289e21d8a26a03b40740754e6980ee39a28e5c0c70001062e0c5863a9a6b1c6c2828ee50d1234d28c9c2a10ed144a6017802b005a3b1a871d2270fd92ffe3d48ae88c4f3dac1e3862691df23bc0958bfe8c4f04a46b580770c4e48e4807c4a1201d23be3a6824511de12843724ceb90021ff41cb87191b6932e68a88b0294c7164c7a5435586aa)))) (q (q (ReplayFast.packedGroup 6 0x338c096423594ea3f420a1c8150285083e3348ba283db43ac3cb8e368287050c07c80550f522f9c61f85af0b66126410791bb08da47b42978e650a6e01842a780a1046a0c942b580710f62070411e87b521663114453879703d90c9607c87a90252338c431423580ee23bc096420f846a050e409862101f201543d485d5241e3ba42a7858b0286454c24c820f08da2fa4900420f814217cc3da905703db2e2c58d8b3316022db41928aa68287202c6a440f980aa1ea407c88190c4a07b47e185cb0b0616bc327850f1982470a07cc055041e172c30c858318a643c42d7870f1286330433880790a1e13ac3278651090221340a1819f01f23a1a4a1c20f23860152107c0550f52083c8828d93128610945cb8bc32141250e3da87a91b26083c4a1910516362c0485287a900aa2f4c5538b8b0baa47847328ee916662db48ee80a10649364e3d480551de6083c8828425214a2f0e7bb85d51f2d27d65d58bb1146e2e8a453cd93165508d611a8054858b0cdc6cb4235a44639b2107d10512861ea41078b97046a428402a84251e5e1ea45c585d523c2326c8dd91b31666098c1368f2d154e1ed483b835705e61ecc58080a1072e2db44ff80e71eca229a11ac7a9041e44144a190a50f5201545e98aa7171617548f0837d1936399477487b50b5e2ccc60d826316da47740508b0105fe039c1ab88a7072e3d92107d105128601547798421084a2f0c387820f1fae14b41bc83e9025607044fa420f80aa10947979103236608d411d81c106ae09c479883b7041e0b125e1d10500aa3bcc2128f2f12861ea42ea91e1193646ec8d9826d0f6a41dc5e187b30f6202844ff8bbf22113c061e28f009de7449482c420f841e457a11ac2351de544963d48943220a1ec45df805517a617548f08e651dd21ed480391dd014244263e2898b115a1e5c78151058f522752073c18f05fe039a7cbd201185341dc3894185830a36ca4a1cc290f52250c8524c298f523e5c88544b1880e30a425846258baa453c3f687f10c4a09bc3895077a4023b047e84f979026250c82b4f478896104a627caf9038e313a76ac58b0a61250e405914e8c4b109425f8f970b6901563d4862500aa43c485246258f5244143d48625172e01544a18c3f0f6644e48df91088c4b189402a9272991f2d246478b6e9d932c2458990291619189e53192088c4b1ecc312805512861ea476a90588c4b1e5431387a90c4a41da313c055128648244778ec919c6189a76ac5d5187e44e48df480996c640a45c1462580aa250c2ea86ad0b6630fc2d78625093204745f488091da9338e2ea8709235918962ea9255187e44e22f9c8491b95118e05990f680ab1ea48bc87a90c4218645e287b10c4a115c2fb894300aa2d1c6718b8b17422db45d788ef0e9a10ec34485050d1a118c20a85f320ee27a48df468d9e8e245a2f9c5d51dd2483c4dc91530b32126405380af00e62fa48ac40558f52188430c8bc50bee1ec493b85f30b7201522f9c7b10f52188430c8bc524ee4a1c892927d0d1a17dc8df84150f2a30ec72f85f2a50f1ea493b9076a4fb1e545a452779286175440587ed0fe22fa40a381510b6a39c47745115838608824a1c943222a20643568812a22b250c88a9273a1e2204a936c43b1a8148f615c81c3044d486e1798ecaa22b1ea488287b3128616bc73887a9222a46fc90d52298d021a3459f521b8f5248f483b51158f661ea44a185af0f6239c488a435386a6307c3f951e190921ab28dbc187185945e691e90a485b302c416c4943928648f440940558f2a2e8c5b78b49087601524a1c7a9220a45e43d490a51286202c8ccc7ed0fe2453c744cd471d1144568df9114928721244a151798f5244143d487b10c42186440591791d7a42928bcd1bf214a451e64c8273222b415c8a3427384e644528a3cba9175e2e5c37491469d7b3af43f85147968e2db45d48b8b175e34d45d0513f8d3e2cfa896c695172d43c642386aca1c72bdc6808b2880ab2ec45c68b6f00aa2d2284bc0ab06f1420e5d48b970de22ed2807c6990d362ad27d8c18d07c10de61f4837904be0d6a7d0cb2916562c8434a8ce09f03063c54f4f799c423d2a7afceb522893b26312874b243538860d1814b029e14ca70ec0a70a6937069438f78994329d41368ca08dcb39c43724d9f86664812674cb3119d22cba1b5c2e318f60daa6c9cb83153e2be4589832516c935ae5968a93164a2c845598a6715d9349675d920e99e317548a787f11d76349429b4ce9965a2ca49368b2481d302840744a278aba1a2c5134a678876075c18180c514ce3e6a667cd151ebd329e60c8f50990b1eac2a34c6395ba313e5b28af91ace2a7a600c10100892d766678b4c94c708fc38286de93cb38445cd499d96ba2e342a88b6e8b6f2cac2db8b82931f1c743c8498584760d6a43fc71d0dd21e4636691e10ffd17d64298c988ba338845c745cd874638722dbcb6517362be43008ca71f61151e3d481f286a31ae419e8d9e852333a45a0421b90b61ad494a41f38f5a02e6012821b004a02e40f9829121d21acc8bc86171f010a4601281f310be02e42c792350522356c1b8832f055e0b0420182d311ee0674679835a852300940f9885f133a3e82120c85f0b1e48d46ed91468433250455441f3804a02e42c781f310b61acc28c87db0f5e090410c887f2526) (q (ReplayFast.packedGroup 6 0x6645e340cf975e2e845fc8ba8806703d401980b10a6a46ec2639112806700cc35c8d52813306fc1c3906e8067033c07a8043006601e406b8193149e02640098ed2813303d419b803303262f1c0568a4f01ae033c06a804300f23d0c21781c3059e018426184c5178100ce1fb80cf01ea0cdc02180b1014a02b40778033013205e423f844708923a6c06f82b524b500ce00981bf1396002c019844d1c8905e604c841f201a018415b82ec819f03d419b80430d6207ac0678e9b089e231405287b90f6e037a067c6b1066e010c7c280f5019e05e40c98071178e112c056848108fe1304806923f00c107ae0f582b5044903d62c580f50b2a0cdc617906c85db23bc11283f905da07da477c07b00ee0ad41128c7307f1231619b8043178e120423f81990982403481d8060806700cc06f81bf03ca088a1fbc8c5066e0b4c1fb8c2f1b064292462ce47149e354a14fc29f073639da40dc4e909ea195a3bac46d0166017475d8ec10fae0b4a356c32f1b5d18963d587ad2195186e17e81d7118a34722f1c38710a61fba2e4c8510fde1fb42afc5e31d8113ae19982b089ab0b4c79880b304da0182258c6350a762e046dd85bf1a790bee65f87710fe5000e00190a4827f12c44fa40039d121234001813f1799000e2ea85af0d5a16cc2af80231ee2121401a854f241e39846608e7109763ddc8d984eb215209b43738bed072e0fb47988e4b101a263c5c3855b16d21edc2a6800301e2120209fc13f0f2e2e4a09fc4d5091a1ab42ea85b30b5e157c0118797027e2efc4a187b720e633ec4d18c9313f504fe2ea85af0f2e008c2d9813f0b9241cc17d85771cca1edc73084bb08423ddc5c88145013642a403091110d0e09b41cb91c88b931c7401185d50b5e1214738920f0f2e41cc59f857b1cda2a7c1c38307135a1fcc37391e8827f1c74292859b19f6268c4d289a718ee1cec69f87970f8a3a044ee8b8305f604fc59f455f806a219c30d8e71241e161c2ba90070abe2d145528bb316622bfc5ca8b6b0d3226b44c08bef0eb9157e738920f0b0e401c2a78485006a250c3e2898312c6157c5828afd1eae42522afce71241e153c2c390070f8a26045f78575090a00d42af8bad2352172230dc5d5006a160c8e18e61198212ec7bb814500f201ec7f483531b311726738920f0b0e495a2afc55f130231244c1896309aa1c743ff8f3b07462caa2afc79711de1f1226ac03507d5123601a848d103613545db8baf105220ac5c5861b1665135601a848d1036409c30d815f9f32437a0aec15f02ba0b8a09fc56d0a0a34b43b3863f027e1bb437785c8891b157c26a8bb5091a186e0118d52891b2ea401a8bb70bee2c041e9859b1716123430d8d52891b2ebc38e8b9719f626844b18c251e76269439d89a31a221ba45df8ba11aea1be43b38005133e3fd412982a909fa1024246461b972e2ea401a8bb7175e17dc67d85d51346324c58086250c36250a312cb8b0e3a33ec4d2873b1346324c3748b010ece14145a3861b8f4a2b948dd8aa70f6e2db43128cfe89ab429476b84d51aa63a242ea8bbf0bee00d430d879717262be467d89a3192631dc3ba9057207e283c54f83070f891dd65c88af913f61dd276bc55f0b9e21646359056804721642e7802289ab354c74485d50bee00d426a89430d262e6c5c98af919f6268c64987b713f7159c5b2905719fe22f217dcaf9060e0bec45ed1bb153d13562fb855f0c361edc5e685d5006a1354183879720ae27945c18a9f070e46c48dd87f316262cfc3738ed68c4b153c4ff8f4513f5135601a879713ca159c26a8f388c3700d4406455f8abe429401a912f1aa600d443385d50c36453c31287f11d7a3fa49078ee918323ed48a3857b1c9511a601c84688abf354c2af90a50c3700d47c1861b0c8e219a30dc5d52331157e8358ef3214a172c2af914f1d7a1fc49078ee91fd2161c60c88bc8abf186c30b86150b9617dc01a86430c8e334c8238e871ea220348b58f0512863f4c4d18d1518ee41947cb8b9716562cfc180855f0f893e5e3cb87a516662b943ae91db154d3c1621084251fd21d3c3f9826304da0d5c86691309de7429401a8867229e2752753c2ff154d3a3e3d189229d131e5c5ca4e51801a431a4a2c00d0012002c4a24db795660c5c54940358f5200d26cbd117230d364e8c68b849a9319a45aa4c53835a07da627c25f0495311615286ef0ed1287606380968a8300bc01585411439071e0e38af8987f063c54a462197ce2ebc3108b9497cf284c7478ac69793250c5d78b950d322d124a1c943225a2d1a5e1cb1115ee0e6459449438d2644fa477c3011655180e3018f0490c70c045e4484d9ca2497a40ac3010f8a26244c08c1317de10fc7d54035806a354a409c36310dd202e9148b410d322e4234dca8b24862aba30ccdb716550ffe282843719be46dc31f4297a1c62c420a1c29716b1049e3f88e890fd903e65c28b51167a3c645b1405587fe03ec1fd40358f5245e401a861924e500d607c80550f52050c21291050d3600d4852800f0baa049c40540358f5201540a1869b220a109421080f9214a01543d485d523c2480476091bb17d200d405987b505ae0b4c0df8342901702ac02a85d50be648047608a53034a482c5f4469ba20a03e43d490a510163ea2310c69b158915ae75391d2864b313c56e412d80c2) (ReplayFast.packedGroup 6 0x268c459808b03c5281e35a87a91d2a1a4c3308e010f5e09e42c881e310b616143ed83331e991e7e34986610f5e00340058009006216343d6879f109e216c7b58a07067a3de2503c0090016003434987ad0f5e00c40858f4c8f3f0024005800d0d2616343d687af006247cc1aac10b06a91a4e005800d00123a3c4c846618f523674006800b001200c461d8e390f5e09e43498e410f56198435990c3140e389c33e81d71d2a0234006800b001210ec336895d11323d8c48481f32342299c49d46618f3e1984861479f801a002c00486931c820cbc42e87db11ea3dac2c4879f132119866ce800d001600240188c3b0d2639043d69023065e21743ed87ab1c4e3a5471c87af04f20234348843b0cc2257444c8f63121207cc2c68585127647e40f14c3b8d6a3142349c69300160034004904e8d27316c10a40fb8b1e3412046c1ed0f5e07b407d808d0ca71ea474a40fb8ca624ec07d8e510012002c00681ed0f5a408c01890e90426430c2ac81e2811b0024005800d03da194c49d808d066a39043d2892287e31eac71341078bbe21e2046c653127603ec72881ed18761a4c2a7800d001600240188e9b0f56042408380b107e2052c4bf81a310aa177c10d88790119194e07d8e510012002c006854f03da1eb48118037006215842ae90c31a0a078a1f8cc3b0a9e0034005800900623a6c08380b11e9903ee07d90c303da0034005800900621ebc3d587a90f5a09e47138e95204610ec2ac856103c624ec1098e0110560e8c69440fb8eb2377c61d81ed0a9e002c0068009006e00c43e787a90f5a1f2c8a28d911a4a177c73f83f10c6603ec3294ddf801a002c00489231bbe3804737cd9111ea0d526efc00d001600240f689230f56389c3ac83d31bbe38e43d787a904f2463c74a4ddf801a002c00480310d7242b261dc1ed0a9e002c0068009006e00c474d8d9d132230ec81185510aa6155c0f190c31276341400a8e6f0212456c0c0819d0f5e05cc3d58e0104f2151c3d48e39054e29ac74a82fd0c1620ac1d189191bbe0f92737c00b001200340f689911876408c2ab893b066a1e9c7204e378c163462682c6b31d6d30ee3d681ec833702bc0cd810492db3d642ef826f13bd1a4e3498e2712da38dc34090ea92db1a4c713800b001a00244b680150cfe43aa503c7ad204525b63d6896d2186153c005800d001200dc018867d1c8a1a4c71389230d0a24843d789c9090214640f19023176a157449d496d8d26389c006800b00121a4449087ad204615642b081e3043624ea349c00b001a002434987ab12d91a4e004800b001a153c3db8a07002a1a4c8754a078016003400480370062471c50385190d521202529cddb10be392c19787da933b016c11f8fc4927b0b6c5c68a531346324c49e87ad2122267461d493d8f5a24f2529c7ad166a2e345dc8cf916dd24f679c858d16de2ee43008b35105a18d4529893d1b06219435c8bb58b1a010c6c1833d1a09267679c8b6f1772180459a882d0c6a153c4ce8e6f0ab22ed45a48a530f5624f402186b91b060cf44328d059ef201e403b8f430f0e3e3c629cc53044d24f65818b35177224f46824a53816214d452987ab17460cd40588421084a25fc76682d51e5e06fc8e64a53866a02c452983b91d9a0b54263815524f13ce631a8a3f96de1e1451f4f05982e19b2779cc950166107276ec8fd189220044064ed7a08614d2769c4c705ae445c29685ec88031eb43d78ddb033a100410980791f913aee2ab92429d0f3d0c03c8db90c9e195c0a7819e9cef217c2c792349cdb0cac9024e5994d200d45434e478c0217e4582803515e938760c6813b07cd3866431856d0f8937966f289a69b3320a439185fb0ff9289e1768a269a631c8c3448c5c999f13246234c7382f6042262ecf5319452fe626385f0978f16147434bc18c6e00d4318481386ca204a51fca3f15512d163ce853f153e031457c4a8f96522bdc54e8bf1162128fe59a8a3f160516462c88cf8947f2ee484885911231287667c8d1717e127ee4d18d151bb127d62dd8d3c931f0d6c1ab81751db9250e1cb8357122f3864232915691df2c1c4108b1c918b36a45814637947e2ee2318cb7516fe1bc45bc462b95ea0e8c593461d95322d8c6908b248a731194170450b86ce1f8a261c6170a1e193a0a6c14d02d6068a23dc9190746333c4d1444f96322c4c4cf8b14883f107c57b444d9a96455c3ff441f959a2a3c5768e5915d50fde7ff91351f710c2e6ef830a877b03142ae81608773163470e4337992649b2176c917118e2702162d2431609062e2e0818a812714142698637192617042de8c25146e06ac12984090b3e21bc4458db312260004221809314390ade5c48b851a622e3a15acb5316ea16ec5c141998c3a405a0bccecb1e8a03d653a900281df3b3405887e91d820356212853880ab27948b240338066162c2ca8d52806700cc0218337020e02c402a8fbc813318ac01a863080ab03bc0198043066e041c05280b101aa026447a82c50326111c00683b9056a11242258055077a31cc1a887bc80ab00cc1628043066e041c05280b101aa026447a8193088e00341dc82b50892112c1c380551092214c3de40ef80860cdc0198107014a02c406a809911ea0e1c62e80ef1fe20182077c41f08fe11ec35b850b209a130c3f940d7899617b206ac337015a))) (q (ReplayFast.packedGroup 6 0xccc19087d700be09b412f83790a66263c08681250b720f3c03d84a30dc2307426985c7154a0afc57f45c78ea226844d488d310fa171c2d28aba8b8f01bc7fd8a9e89a72a8c57e82bf8aba34f208bc8c1134626844d38c9311a634fc29e853f022e35c46f341178b8e16ec79189e10b4a168c31d84d3022e10240c788b5154a24547768444816f0294427884310a201ac05b81ed0f5e321440c87ab0f5a0644146c28d1b76418432982bf160a2d7c5c089f515550afe15f862e8ca72a7457b8d6f056d18be5a78b5915e235c43918660857f234477187a3153d0a365508ba516ce2d5457d8ee3170902de15f80b7193618bc14680a51936213c32987130cab1324297465386aa2fa2320c0b317d10a36052884f10a601f4035837d0fae1f4c2c482d109aa011c0d788f70e0e092c14682248c5f029405b8c9b06fa3cf41ad81750f960b4c26a8ed9099218663e4920e8abf14bc29984c90e9d0afe05b8c9b014a0df402f87cb09a902de052806b06fa152c77e80b700a6097c93a40b79b2e06bc12f80b702a63d7205bc0b7120502961be87f1057e02942a5c5d519090afe1be87ef0fe2132c00782a31b1601846c3809b1ef90a8e02d897a814b0df43f787f109963bf4131805300c2365c0a981af120501ae1be83351d960b441698c85015a029413c825f00c201ac3f784cb0fe101ae1be833505a602b47658c85014a09e416881af04be214c42187af054601dc1258be90012018403c884f092e01ac36e42a3825e40c41e78358801301d40398071001109e61be82be83db214c1be8b2b03da0cd4765827883db214c0f682a3164d0d560598532857f3fbc79e41ed86fa214c428884f057e20642ea8c9b0dce07b419987ad09aa1c1c26487ab0a5e162467441ed90a621445948843166e213c15f85d519361b9c40c86190f5a2c9430081ed0eea16245f487ab19d107b62ea8c9b10a6210c59b881906fa398490780b309921eac5f484d51b1e07b2151c85310a22ca44218b37152617ec15183551c0d0a8e4298843166e213c40c82a30ff90d564d18c93077a383215fcb2b04f31e8c59142159292251c4698c491ded07b61908aec83c72c2459d8a9516723aec5774173831e15bc32041658bf63972096cd7f16a5023e3ec87c4811b1c6c50b4031908e277c2af87ee8047075c4c48c130d1e19aa00bc60b02ca14f4204848e802b0974110400d801207b2005c83b18d90026046800d0016002409680150f5a408c00b87ab1c4e1ea474a88291056207439181e31c0225fc0188e7721861a24651895d11323d8c48480230a8d00c6005800d001238e41aa800b0012003409680150f56389c34580170f523a5440e897f1052078c4158e010712251447a8e410f5a408c01882db14f2075c17b821312be3c2449d40178f56003400580091246005c0f1865512fe214410a8e410f5e09e43d48e950ca63804096801500623674713854b0e46023c490833302e6430c15f81790c5d19563ee8d90842b005c0f1865510a2085232ac00b001200341aa86531c0219d471c83090f523a543298e01074638e40058009001a04b400a87ab0caa389a33ac2c70f523a543d6902300160024006812d002a02340188e9b0f5e09e43d58e270a961c8c33a893b1b060cf486190af006e364469289088ceb1ea474a86531c020e8c3d690231ace3454693466191b6182c6f04653801600240068e6f124518be7138e950f5a408c0058009001a04b400a808d057e00dc4848cf117c90afe71387ad2046002c004800d025a005404682be8a971eb4811800b001a002400b81e30b0a163c861812d002a023471382bf8a8e29ac01bc60b0a95005e3d4800b0012003409680151d2a1eac71387230f5a18d474a80090016003409682bf21861eac71390230c02023401b8031002e1ff433e89a3228a324c2ca87af127633fc13c40178f5a408c74a86010ffa268c688801687e317546718328802f1eb4811843f0c02002c004800d011a239400b87fd1c56268c649853f0cd6305c1aac7af130d0afe3d6902300160024006812d002a1eac71386890f523a5439182be825b1eb4005800d001200dc01883f1218603ec0f186b30cc238043d782792046026432985890f5211fc74a83cf084a0d544848e210c5e04b486e462f801a002c00480311d3614b47878591127504b600485b30a660514860812d23fe19d21aac00d0016002432983f1218600c401b892301f6078c3308e010f523a54811862f0f5e09e404589a319260ef41aa893a8ca71ebc13c902300160034004803700620fc486180fb0cc238040f189910d261654329893a8d27002c0068009132200dc01883f1218603ec0f186b30cc238043d78279011a12043d584f90a8e1ea45358e950b7620b466b808a8c5f0fc486186b300160034004803700623674485862f20461a4c49d85951b060d443c384808c5f0fc4861800b001a002401b803101f63a6c3db85810a8e15343d4862e8ca73b8c329490b80160034004803700620fc486180fb03c61acc3308e010f5e09e404685890f521eb42408e95204613e41d1882d0c021e7c49d818f18ce3da23cfc6b30f562ed21f8d0eb0f5a408c3d782790f3e24ec3498e3914ce0fc2349c7a91d2a1a4c3308e010f5e09e4046800d001600240628a0712fe213c3c08a6b0c16236c9218c931216) (q (ReplayFast.packedGroup 6 0x2d54256867d0d721acc5ac910d0f5e2c8c55b82a7139e298457881cb0486342417e89af11ce34541b183651196240443782031ff6220a54dc04916722adc2a38b4f16aa1ea43d687af16be2d3457881cb0876182c5338f9b152e25744af8335113223ac7b185450c92153c05d8109033a31345914a4393822d42503cca31a263c42258c8390aba12c249ec73d0e7e0032468c67f0e4a481c3b341ed80f207b234bc93d160517ae263853488f702bc0aa853288bb0a9c34b81fe88573fa442785e71e410f3603c807b07990f3e15886b906660f3c3ed858908b90f3e3d68851109e47545af87ab0f5e16245d280090fd231f476043b790a2210c5a885fb16bd001e5ca8b3f17222a7c5c98af908763b94062800685eb2d243ce8b3e842b32142f5842b0fd2210c40c83b700d616e46dd82f520c244841e787a716462d445a78215152d0f3e8308a8d15b62b645688215831e085431d42f5990a17ac21588431b76213c40c83b700d616e417a8ad515c62b6c56c8ad115ae2ba42a883cf01163c4456687b91c510f3e4d189a7192634fc29f8ed10c7602ec7b68ad285eb1eac3d78c850bd610ac421884f10320edc2dc87a705e905d61ad835702ea0f3a17ac33d1b762c8c5a78b5915e22d345af8b5505ea281c71b847b0d72010c2ca81cd0176042473482c28b8b1c8c788442b990a17ac0358a43218a290c64285eb00d60edc3d687af0856492c64285eb00d6494c9338c850bd601ac3d38a8d1dc62ffa215ca43190a17ac03583b70b8a1eb43d78d830f561ea492988d1223e10ac4fac08b1346324c3d389f515bd290e64285eb00d60edc2e287ad0f5e2b545918b51169e2bc45218d830f561ea43248b5f192629ae4d1808a94872d348308a9708c23c6a505cd470fdd0f161e383c50019281e59c8b4f16a22d346f18eed1a36331a401d0611a7917163d485c482e7210428281728b8b321471f442b8f4e2b621dbcc850bd601ac2e290c5190a17ac4298d6909960ddc80983b71c7e17145038c850b7217ac03588530f5635a4265837720260e5c1db83b1067217b40a78403057a10ac40189a32242412c50548038ad2324c3d3924d19fe2ba45718e291f3a2b5c41488030b02269c5698d3f1bf1281e2e28c850bd601ac50387a71519281e2e28c850bd601ac42987ab1ad2132c1bb9013072e0edc19c85ed029e100c15e842b1b061eb46dd8a0713461e8c5cd8a0b99ca201a503c06b19261e9c4facad31e322b5a4efc5d70a8d05261ac8bed029201824c8cba5166e2c145658d09163d261e57b8a2b162100560de801522bd112e2258479884211e24bfc42917ae01c24bdcf0b16da2a9c2b08b468bc302cc2f0853292f3348c3278fa70fda1314389494584da071249dcb9b170617ec5ba401d803a2772491c1e7036524861da835692130ed4006467380ee25e2229cbb716da19845be44518f56354c0f5c32b00ea132425f84c5099647b4484838705a23b2c0df80711e8e104c023845108a619cc0f5800d12421eac8df492190b2065c7c683fc92171c745d740738f2e2dd2038c07100e524263d590a480eb0cac6d7900d242d01ce03a80730019240e5db8aa716fa2c0458d8b6d0c1635bc51548f5899214da472c05d1d8207823a2c0b30a6d089635a858d0f5e011c62982248e871d143a1800c8fb3182c5bf4557814a2a7c2ab8b648faf2c545968afb17e22a823eac69715911f4e05980608f0f02c42c38e7e8eeb230462088da8dc33f5c8dd4693863a48140298c9a8d1f06ac6124675966e00d459346539fae42e22f2c7fd0502200228fc55b0c75134e305905a888f182c840428d865e217c3ed4117a52645f4058918b1f7d03763f885e51b1502de8438b58814b2d94595924f162500263d4866500d6029405b80792182002205bc665014a02cc06e805f1d9a147c05b82d122aa09b402287ef0f8e3d0a05bc665014a02cc06e805f0a3e3ca43e78f428013199405280b301ba02ac766806b016e002484f804503820b441979123088e17542968dbb022e1f2c3f741178cca1b9c3848a1f051a3dd46aa8116888f448c33287f10fe6291c3ea86e70e1236ec50f828d1eea35ec08b428da1c22eca08bc6651486059c4d189a5220e345439d92590cfe1d9a06ec05300c219543f940b78cca02940598ecd0842111c2978053016e0b448aa826d008a1fbc3e3847e816f1084332806b065e0ccc794912308fe282c33e87d509f21fbc6c586e7174e3a4c8708d3908990296766806b05a60b5c73085330a6a3ca402985e908423df40e087d500123d7c03c813101b901ae1be80a510a2214c421884f016e003c00881170cca134c03580ab0f5a0b4c48183211e521f543eb805f0a6a425c21481251ebe07b603d83ce80d7134c1cb80a503da045c33280a9109e210c4298851103201ac3d787ad051a194a08bc7ad022e36f2329cb7116c22d8c6dd9061169a16ec30e85c798ce251a08bc0a510a2210c0548dbb016e213c429806b06fa07b42698397022e2e3c5558b9b24e2157440c80ab05a60c843eb8b050a6616e469e40a9816e004400780a51086214c642854b181a3d448f680a919a5134e05b800f06fa319404d882f1205045e6dd809110320d1426987af20c2045c5b98a9d15ee35bc4604117822e2a6c5a78ee315e9134e008800f103202ac69582d31206) (ReplayFast.packedGroup 6 0x1ba190c37d00b20d6c04d814504f10ad63cb87a515ca371403742a195861bc455f42838f7201b20a4c4cb14ea0522121c60b1cb908ae2ef87f483e70e6c1ce8363203d076e69f8172839717e419041858c76061431c41158e321b745d440b79aa63ef42d58115016e06464288556816f02dc3d1822b165607cc59f85ab1f7a01ac58981cb170621043d58b910a8e2dd415a87a9173624ec0b289a3134e34546498d3f03b62a7c2ca87af1f5e1ae43d68043032215446af8d7b1e45076e3d18569048504567de81db10a204520edc1cb016e1e8c1158b2b0f522e6c41581f3167e16ac3ac81150f5e163c3d58a1f066648ca08ac7ab016e1e8c5c181cb0eb21ea44f285ab1f7a01ac5898b9304562cac5cd82a11342258c09688d3134634444d4913b105629c451489dd1722151c5ba893b056a3c741db8e4f198a1694435848b09120454367811317ea224c3b181db0505035e3f880d70fdd15961c78a0a845716ac7de822b042b214c1c38dc3042a362a115c5ab1f7a214c19781cb0eb240020f9c0b70f4616ac7de81cb0eb207cc40c822b16560cbc3d48b9b10522e0c1c49000845702dc3d181cb03e620ac7b341f3816e1e8c0f98f6682330d2c1a48e2f023222d445b8001045621c20f9c0b70f5a06442a987a3039607cc5ba80371ba907ce3fb81f28aaf3e9c06e8a750b9111f66f28e5c87ef03141818cff1a0e3762056c0ad1c790f0e44d85a4876f16ec2fd91711136168a1a8cc3f16410c864208d3c854320ac02b41cb816e1e8c0e58b9483e31ea45d941cb816e1e8c3cc8b971f7a16ac915884f03962e0c0f886b30f5a06446e382a11b022a7a150c7a30f322e5c3d78af900d62c4c9158b7501c20ef42ab8c930f520a843d589a3173625a468642a18e02178a121cb2b227620b41e141f183e202dc3d18b3f03962e0c7de85ab0f322e5c0358b13109e1ea43d687ab0f5e1f447fb8b9b0322165c5c88af920220ea465585e3105a2caa0f8c0b70f46072c5c18b3f0aca3ef42d58799172e01ac589922b0f5e1eac57c8b910f521eb45cd893b03220ea48ef8cab126a20b46098b2b139219120e5cfbd194a16aa096c6ef045a1b3a08acf1d0cd216942d18cc50226045426c848b025905a6056831f05a504b636786ef136902de5dd809396b61eac5ad816916ae151c5aa8093016e2d6409681f116a22adc34587a90f5a1ebc5af8dbb039620a47ff41f18b5602dc0b48fbd03c3217c934412d96b602dc5ac8093156e2d540b48b57164607845788ff512be23ac096927e83c31ebc5ad414389ea0262096cab715e2072c62640b79f7a02dc3d78093025a16ac1978f15153504b62d58b2301262adc57882fd16aa072c3d68b4d0a8e2d3c0b4806b1616090c6808d1513461ea45af88af0c16201a05bc7ad02d22d5c2a38b4f0a9e2d340498ab716aa02dc59c86910876111c93f40b78126151c5a78b550b1e16542c08b510f5e2a5c0f08ab68127151c5a78b5502d23ef42d5833300d61ebc57880930d6a213c3d487db16be22bc3d681f1194a2d346dd8b51100e268c6498649077a1f82049c7af0b560ccc5a98fbd16aa151c0b48b59012604b433f87a916be0a8405b854f02861eb42ca862f169902de0b48b55016e1ebc5788fbd0b5601ac58580930f522d7c19982a117c2268c6888b5316b219fc3ed87ad0d7244f2150cb5910564004591420382e6063c2ce863e82872ce40b48b55016e2d642a38b4f16ae281c5a6857f16a2050c2fd88a481272d545a98b590cfe05a409680b71f7a16ac0358b0b0a8e2d3c5ab89cf14c2286440c884310a621441db8b5f164645fc5a883f71aea0e7c23e89a313420a8467388d312c630940498cc482d305a47de41e183962bc41818af1152e2d345ae8d07077905a60b482030b563b043f787011f523e9c6c580dd02a616ac10a910d03c10856197838483c32c8c3d68b510b722d3c2d58b4d0bf20b4c190833515e2200c54b41699086213c5af8b591afa08544288b5110a62c8c4278b5910862d7c40c89cf14c228640f086e717d204dc5a985ab00d62c2c02b89a3134a26a4688873b0f56353c2a38b55156e2d3c6a8867f11a20edc0e687690df21eb414d8c2d169a0d440c3816901862a5a0f9c7ab03e507860f0884f1aee2d620f0c85116a2214c591884f16b2210c5af88190406273c5308a1903c213f428185ab00d6480458585b900ae268c4d089a51a22234c39d8b530f56151c5aa8d49169e0edc72785a5110604540898409185a39d44da4883876e168a0f0c8531646213c5ac884316be214440c82030b562d440358ec124022c2c2dc8057134a269c39d8d3f0eda0a9c55b87ad169a27b483087ab03c2151c2f642158f56085223ecd3900ad08564278b3916b2210c5af88190a8e2d545a787230d12281c6ae42038f56151c5aa8b4f1f7a080c59c87a90f5a2d7c5a682151032213c4288b591bc600da10ac47d0f522d7c3d58547169e1eb45a6860b0f5e080c7de870700be1fb460c87ef1a460854371835f0c922c2c0f88229126222ec1a4447d84061eac54d85aa84073ef438387ab16aa151c5a985ab00d6178c2e48b0b16462d4410187a90f5a1ebc5af9247032236ec5788243145e28744d18a971a2a165419a8d090fb62adc427804316b224cc218847d1c89080e38385c916a201ac58585e308b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c6199858d01623d1487691b505a910be879879d12d102d63d58c85015200d4868870f0e9610bc33e86b90ce2478c93d892b21260ccc847816705ea33844b98c490d823a0c69785f71e4a486405a41a3a1a2068c0b382f518ba212c5cf4521978e478c2e5922c885f02a42178333212510be054842f2125068e5d681a3176510be05487ab190a1d34353909f0a421f6c3d7858d0b1210ba290c6a7006a02a4642874d0ec62192217c0470e1e10bc0e18fd70f0247b429b846d00e2018424a89971922148475591910b611e0629582d28ec7427c3e482d300ea02ac2e98c5f00e11d363538c85178e478c2e58f77208e026c3a19155213e49ac21180708e9700d440c907b20f216148f183390ce21f6a353c0a90e1e321435391e30ce22f1c2e58f77208e04a404d874323b60ccc16792051e5e46cc21284230c2e011c03889cb00191d0e05490928d4f02a484986a7015200d483d87ab24f60d7c8688c8506661eb4697879d172a2e6c5c9896917221fac69889a1167e26544b185890d721f8c36687db0b721214432837123491b0630091b88d4f02a401a907b0f5643445dc8bab17322ec45d1867f0d4e06d484983330f5a421484886b91ffe3dcc6ba46a781521eac01a8c850a4a166c3d6813f97622e645d1867f17562ee493d90d1210a34bc22d8751134626844a98d1112c6198c398813e8d371d0c33d464995a20e8c574461995ee391c579416f88060fec0b78efe815302a464245f580ba351c90042b586662f520d1cb4b1a6a2e9206fc15104d60b3c1c840a9815227dc06f8f770f92398206fc0a90c3227da054c5d50bea037c05480f395a203c63d28b2a81bf02a406f8ae10f4a2e4a06fc0df00422e54054926e81bf19243e4869b0c92214440c85d50bea02a401080350a5e39848238123025604a472581a30f56037c07887af01e61eb46b98e710b5e17dc8dc89a31a221e9484e40f38f4a287a078ce610152175429790471c9603c4079864910a204a42fa812303461ebc3d68f4a81bf008456e82b5155a1eb406f90b48d3702a401a908a81bf35cc3d780de8c93152c6428d250fe216347f48ca719e118be31f8d1b19fd0a4e14981f48b9b1c8c2e646258cca2b445568ae91c5217b61d18e1e8b8743245d145bb8b862cd22d5d1811745165e3a5874d00190c2e5c18b870dd22e22177c5fb1ac9078e2448fe480431ebc010402588763b1466340218afe0c2c01286b50d66012417787ad021600840f1884f0b2e1ea4845860b0b750c2e2bf830b0bc6078c01286b30d6a2ce45a78ab715e22c8c6ae843b1f3627e44ae8b0b113222cc521457f98b602da185c5e3004a1a9c5aa8c5b004a1a9c3d692810bc600943538b5505de078c35986b50092042c2bf802085df178c01286a7109e0bbc185900516a90c2e177884f200a178c01286b30d6a2ce455b8af1152e299c6ae42ef83c6009435382ef15be1eb4185857f25010bbe2f68f6f004a17b435a85ab004a1acc2f682ef0f5a18945468a6715ad18963d285ed804a1acc35386b5157e2cfc5c88af9153e1eb45338b648bc7149405b45bb96ea1e9456c459796ca1e948028ad686171e94185442b956a2ae46638ac08617008456e8af91ece00943538b910d6a2afc17b81d706160b841cb83a90d822c4a185c0250cfa1a9c5c886b5157e075c17b830b1706078c5ba86b3167e23a444c89c11c110c2e459838916262e4c1d482e1182a336a010c7ad004a1acc18580b70856009435386b500422afc5898b6515f22cac91d8b90804300843d28ad68043009435391891ede213c01286b50d4e1acc02481e3004202dc2c6842b0b2e10ec7cd85ab8f4a2ab22cbcc13134a257c475895d113210ec7dd85451b2602ec2ef819b10f23254676891721161e947c8880686172cfc177c7a515a5078e01286a7109e1e042a34021804a1ad435386b3109e178c3d4862503c610ac48b82ef061616ac01089a31a2a2a3c2ac8fda8043213c65f88070b2e1c6401088788b5716ec3d280a485df32fc2ef91c11cfd078e2d5838b03c622cc9328f6f05de2ce454b8ab714ce2d52177d25313ea43120f1c38b03c60bbc6f641e38bda078c59045ed814a3dbc1c585ed0f462a5a2f6d18914ce35ac34d8ab08bc71f34012442b909e10ac65f430b922e2c345b18a9920aa2b5c5928af306162462162cb1f15560b1459b45bb955a2b5c5668acf07ee2a322d5cad90f4e2d3a1c5cc0515ad072603c80770ead00960e48025192a213c2d587f119760e2c7fb8f210e021ea43d587af0f5a245c05b87810a6616242c2858d0c4a3c5c2cb89a31a2a0c942a841c9804a213c2d587f119763fdc38687af016e1eac29985890a6e1f442c680471e26004c0e4409f813e01c220fc41f16090c9619287a515ae2b445f88a8c8b5700943868053016d165e3d487ad1b761ebc3d588070b2e1cac596825b170a022c5bb459795fa2cbc5c3808b16f105561d490fe804b213c3f680250bce02da012c84f0fda1fbc0aa80611d82311c7f48267004a16062ef80b68aff2d9c3058b768ad33a5c5ba4025909e1e2c38c87af0f52245c3d687ab1ada00942f68dbb0b121f6c17982b1100e268c4d48d1510fa15a43cf8325083e1e945468ad10eba2b5a2b4d1890aa2301c55687a5157d154656683b78f4a2be2012c7ab109e1e04012406f9056) (ReplayFast.packedGroup 6 0x1e543d5908293eb1edc83949ed990a1484360461f8c46187c00646f197221bc45ce49d18f5a0c3a4e7cd17125926d638c86608f3f1eac3cf80b6935f1eb4197830f13a2299c4b9479f8fba0e5437585851392011415087af118a26545c8885d0dce1eb41878a6712e61acc28c80fb048213cc3c443958f7e1f748418395066a1e844cb46458f5218da1cac7dd210602dc37587dd0b1a1eac3d787a90c6e191442d821b04261f6c33e83948c8b1eb418786eb0f561ea44b487dd0c6e1ebc5c8858d12fe207c4d589a31a2a344432289c90f3e0d7465589728c8b1f744628b910dd60bdc150864503ae3c546378b2a92ff25fc5c142f785ee42924bfc6f1170d0c3e5b486f116c90bde17b89af12fe434487487af13690bde18782a105ee265a4b9cb430de22cfa187cac9139e2b9c17bc2f7061e25ca4e7cac9135e25fc86890fd118a0c1484190e9136b200c05b49af936a2b244d78b34936b0a844da89af1655272e62e8b64936b0a843788b2f135f0c4c17e8972932f459c56e497f92fe0a844ca8303062e36a43d79082932b2a8c3788a9e92ff2b245548317060625ce84189338f5e2312444c1c105ad12de31c863b096e2222083c855020d22fe2c385309067183c1d3880083731eac0dc43098e4620ac184444f8b1a297a161c5bf058506e63d481b8858717e469d89c081eb1e2c07a8fa6842716144e490e90092084a0dccb13058600840dc42c3963e2c648ae8b1d05862c3c58a87230f5e02dc4fb8851162202ac5838b1515d6441c49987ad1522164458642c3962a457458e8b1f16321c8c589867f016e0b0c2a78973162217ec22788290ffa214c3d78dcb1346269458b8d110e761ba479b8ce1246a2c22227cb1f22ba2c74161854f12e62c4458388bf162a20cc4d18c9316321c8c3d787ad15d6441c586844f077a2a424b9c0b70bbe214473f852f0fe21fb40a8826f20150b0e58f8b1522ba2c7458c8723016e0b0c58886fb160e22fc4b987af0f5a2bac58691190cc125ce58a87af12e6441a37dc8510bbe161429787f1199e1fb2161cb1f162a457458e8b190e462c4c33f80b70bf620a43fe89a3134a344439d82c310a6372c58b86e919c22c242c487af246a3cda161cb1f0bf62c5458c872310521ff44d18d15160e0b0c54887ad161a1d7494142c396262c6458a915d163a2c7c2fd872310521ff44d18d11134a1cec4d38d3f12fe1704583867f0df2324c4e18a55141a0b0c558910724ba0a9c0ea8e730f761bec3b68b0d1b66222c0b0843f239525fe5838b15163e1c8c33f88290df2270c52a8a0d0c7618e40c7818d030e13f45488c2d05861da455886fb03aa36ca227ca4b0f520b0e58a8b07163e22fc4998b0f12e62c4401088331346344458c87231626113c6a88431039a1eb44b9833d162a3b2402185950d7211fc7af807b058525ce5838b1504362c643d48b1f117e1c8c8ae8b1d0f5e214422687ad1b06268c6888ec89267151c2f6893307222b3c3d08b1c87231634200833d015217f42ea920f1cc246945f480df072219c41338227008639c2499c0ab149517b62d8854686130c242f648338bf620ca487c7a921dd23be0a88be891a31da43b5869f0a0d233e1d38d44917f0f4c4778fa51056008458c48b7a3f626d2426c84110991a362ac868c916b210492f48afa1d22ed23f0c0210fc10c961a28324914b1fdc8ec46f78a761bda317c55d0c5d173641585cc88fb20b423e489b8c022a023cfc21b0f3d220e01a91ce90f300d469944b18b2212c23a3c83f1c3114e616d853882cb20b40b2400b8ada002a073c55d01cd02e601a80b882bf1d1c36e41338f7e057a055cdc9015101c60558070823f047c0384125824a01c2053c0a700e104ae09580708137026c0384091812201c2008c011026504be008812e826b004409a40db8022036a007c00f026521c6007812e90cb0c44773484f918e3502425cb7b16fe20745c040378ac200da419c7fd22fe43e215ac2b515490f5e1eb8b34839715740e546f79f3e22fc29f8cc7018a2a52356c6f715262acc1818aec8b571a2c61a457d8d5a02da1fdc5fb16ed0fbe5d191771a2e16aa0b6c16d106504860908070833315f40cc42798f722efa0a9c15300a61754055825f04f1053e26583fd07f6053c1348060877314ec31a85f907720fba421c38708a21fba3d1c97109961fba3ccc5b92441175e0588971065a400c7e38052856b0ad405b4401815e175c29942138f5a0cec0ce821318e6100215ac2b50f450ee601a8b7a856b163405885350f321ebc40183b901620cd42c68a771d960ad40e18071084611ec03043b98b1a003c00883b91e8a131c4bf480380921eb408547f58162414a3f5ce7114063c4c36e420183ae0bdc34282008fc3085480042c186e2227415782c108051e6674587988f4f45ec2a3479997621e643d1d0b715c51e662ca879901de49823ccc3350b2a05e4930437f8f160dfc5fe80530fd91e2e3f885e91b1517f62c680a90baa398405792208467243448788cf1126014411985fd1c9d1e067eb852f0a66411c212874e8ec702c4770474d815200d484746978f5e19942a38719016a1b0401a896901521e7434b474b8e962e12290c0b50d6a32142c2885b0fb6321419e83330a411d2e7118b8e8d831ad419c89c910ba0af42c4822500f6342a353c18d0c7d)) (q (ReplayFast.packedGroup 6 0x3f43d483bf0fc23aa41588f2f1e5239f43aa8f410dba2fdc23f43bf81fa1ea483c858f0f5a1ebc3d587db05e60efc15a8fdd15fe2b145cf8b7b16d6031446081d7246d0efe07e87a90b1e1eb43d580dd0202143c3ed83bf0e3227444bf8f410dba2fdc23f87a11e523e8a1dfc7a901fa41e43d787ab020213e41df8b2715762ddc31582a70d16225a1dfc0fd0f5241e43d687ab020213e41df8b3515922e8c5b782a70d160a8a1dfc0fd0b1e1eb43d787ab0fb60bcc3d08625066a03f43d48d2f1972250430580c50dd50e563ce8abe85470e543b640dd81fa0a8c2c7929301ba424a19fcd250a8d037619f80dd17d211ec05b433f824e02da151c1010a2613e42c787db05e603f43d482a30f560cfc3d787ad05920d9e373870f0e2e34bc02d826d04c609bc16b836706ae263c0ba835b219e26c403b809b112a04ba1b3c219197241e40dc8ea907de39542dd88e70f3a1cec4958b910b562afa193c35707820efc00642a3808a040428785130b1e1f6c17980fd0f560cfc3d787ad064e11fc22c8411002629d42dc86e70f520a8c4a2806105ae098c79a89430bbe41e43878d2f1362263c0dc8ea907de16ec1b3850a864f1eac53a85130f52120419385ef01ba10b46508752890329d400984210546251479a82d6864f0c9c5018cbc864f143c289870f0ea6276425189b08203163c3ed80fd0f52040432786571802120c240840d0f561eb47439293064e177c65e43278f5e206a080c58f0fb613cc0228f290202196419387ab0b0203f43d4881b926e0ac43b9c7a10c4913ce2c78db90b1e1eac3d68f4281fb02dc505858f0d66216c3ed851909e614d407e8ec289e7216c35987ad0f56282c2c787db0a321ea4210842509e603ec07e8101178e406432b877300f601dc3194773a04a206c25192850eae1dcc12e86e289e73ad403d84f32049282e28c885b0d66163c02287ab0f5a3a1a3f0d08f0bc62d7c3f08a0b024f177c42886fb21ce3af40934a0b8fc2178c5af8a038bbe21448738e7b0b92255e2648ec08fc3178c8478b8f176607c405487ab174a280c3f08acb079e1eb45a58b711b761a244ab47e18fc22e924abc43b0ab225323f0cbad03e2255c429833b0fc2422a4abcbb3166e448c5cd86e912ae385a501c7ab174a2d7c70d81f1176602a45558a0315962e045c7853b144e17e45a585891d622ba40358a0b0f5e0e1c0044a0b971e1ebc1624a03879e1eb45a58b711b763d3a4fcc0c3017e21b2162caab0aba0b1215fc5f9057d233e05d810d013d184e4678c410c2527463d5816693970ad45bd8b8916d62b8c57f9141077926f60298a7504d205ba482d02f1209266e5c88b930e362e520f8c7ab03e1266606289978ac21dd24cace93174907c60f8899502ce4a024cac7a91d2507c60b381f092ff44ac5d1497395ee2e3c2e88be092d31ce436f4933918a40c42d985b509da0032462c129181d20de38e8f3a834732b40d146758bf2180433a47df8b8a344c6a8479f887615846d6470388762c821bdd1ff06f6126438185d30b6a009c0954763982a301a312cad10fee2b8c41586248de32e6440e8b948c4b2b4456f8acd1f261892375d07923b2268c68a82e505c60e8c9178da68c8b01847df864f098214ba1b3c3671332266c68a887d224e20dc1ef82a7155e3024545463797263b945ca463199fa0e5669b8f10861f2e444b48b3f1736272c5c142a190b616143ed42138fba1e548418213132a1e741ca42138fba1e5484187ad0fba1e5484186eb0f520a8442d897f042646bc31b8645061d0a863ee879521061bac15089730f5218dc0708213235e27e437387ad0c620c3c4bf86458f5e164446246318d6614642c787930fb63e2c743460d8c1a030c29f451786621d8a23cc44908f10a863ee82a1214910be18f8eca86bb017428b84c71d490a8615089d085ef19c48f142a188b6084c8d786f10fba10ec3d788c505ee18c401a863706ba10bc4d18d111f360a84290897f0b221a5c4ca9029072910be10991af0fba00d431b882113f2151c67c880112fe17dc8f185cb21f50bde3ee87af118a1bc421d82f705423e6c60989a5085d0bde17b897f0fba1ebc46286f108761bac10d89951a82324c4d1842f8c8a084c8d7835d1042230217bc7dd0f5e2314378843b042646bc2ac883905ee26f464989a31232191217bc6010bf22f02109c7dd1406420c49986f105ee25cc3ee8a03210602dc3cf8579061e10ec2c68047132a153c217899704261bac5338d630542073461d479f8fba280c84189d10fba280c84186eb0f5e23144e482a105ee25cc21789970de2299c4ca87a507290bde21789970fba280c84180b704261bac3ef86f113f243a43d485890f5a1ebc4ca863713920c3c46282a105ee03140eb82e51a2a1e944d189690ff910be05b87dd1406420c375832f085e25cc2c48f14885f1bac3ee8a03210602dc3d6830f08b626bc4ca85610fba280c84182130fbe27e43cf8c9313461ea431b842f0ff926be3d7844f0d6a200a3cfc7dd1406420c3d6830f0426331c37842138fba280c84189f9141618dc10985470c62182c4e842138fba1bac50190830de228344bf879f0f5e161446282131392265415087a5135d28363ee8a032106282c31b860113a1282e3ee8a030f52420a378c9f90de1280e3ee9058935f26bc4cb49f98fba) (q (ReplayFast.packedGroup 6 0x20452480b7009629a405580a90baa0b0c0268a450bda17f42c683911fd21f9c730842d1e66029a026c47b14ca0a8c53f804b14d202dc05482c310a229b40558a591cb21644528404b854629fc0108a7b00c6019402680670096013c1f78df70af22a1c042867f14e1021623d8a650822018c032804d00ce012c02783ef1bee021404384b088f70a8c74f4411854629fc71a806300ca0134033804b009e0fbc6fb82a314fe11ec541802114f6104452c8579150e20a45368081149239dc52e86890e4602ac53484d30df629822bcc2a30f5229fa23dc2a314fe1d4c1518a7f0102292423d8a590ee629ec35a8339054202da275c5dd10c105261bb8c9902921fba1f8c11f00c10f3e0588a7703864062176c3871c490a8e3cb8a70810329c41e780b7098e2a0c0408a6d0df6131c541808114da21441f78585067e29a40318065009a019c025804f1bee008453d87a9150e1c8c3458085010e296420882a31c6902062638a83004229ec04085791cb102062758a5d07e213ac52e806300ca0134033804b009e0fbc6fb84c71506008453d868b0f5a2994176808089d71ccc2758a6d098e2a0c0108a7b0af320a40318065009a019c025804f07de37dc2638a83004229ec391868b1d0225dc6888d1d14a113ae2c78e350f522a1c2638a8310a20fbc19f8a6900c6019402680670096013c6fb8741004229ec391868b010a021c151882b14b20e240f087a51499131e3ce8a7089631c8c1514481884214ba1f7c04d009e018c032806700960fba23dc8210e651046415873287e3156471a43ef8e821eac1e7c79714fd0aa613b82a886ff034404f43379842198a15cc32b11390ac62c18c7e852b01847df8c7c837b048c49940dd816e2e6c84480dd037a1f8414a85c9211d03760de858501ba216c2754295837a3ac4574908f10a2177c78f41bd8f562e6c3d68ba5016e06f43f08bb3052a03740fc867f20c60f3c7fe8b4b05620ae49078e710b5e16d48d28a230246309c208812a85632dc421d8bb3171e14142ac8b3714822a1c5c08dbb056227044a68187031e24d439387251c9106f605b80dd052a00845dc81bd20560cf40588ecb1e8a16c4162c53508f62fe20dec1bd07de1d3416241bd81ba0a544e48b3700422ee45c781bd066e2aac3d78b050962386a19bc1bd066e008406e829517720cf42998535098e17c423d87a105a62ba219bc02117720cdc058902a866f00845dc902b058b037414a89c90f5a0b120dec0dd052a0ae42998337234a12642408ae9016601843d583330f5e06f4387433785720a5429980dd00422ee43d08ae90166367c1bd9209102e412214ac7ab05290b0e1bf89f6852b02dc2c4858d008e03741618339066e0af461d86c1052a089219bc2c3016e1f847fe908e858702dc2c682c315d21ebc1f842b1971e2e046dd89c11a360ac2161c0b7058600843f087c901e90b0e5c780b70b1a2aac59b818f05822e942c48b4b0a4a32bc2a780dd17720b0c5c082b90af21f843d78b051b820cdc58f894b1b3e0ca42fb82b08af32ee43d780dd0d6a02dc2c4858d008e0ccc91e8b8f0a9e14946578b4b05822aac59b818f174a0b0c5c082b90af22c143a68dc1163e0ca41bd862d18e10b163d782c487e32e945558b050a9e2e3c29285790b1232bc5a5884f128e23f44368b370582063c3d08c3717722c7c01087e1056217dc1f88dba90db3afc3d08bb900423ff43f0484f8876213a40dca3913d621b2275c6b509d61f6a17cc2f913f628aa3b9c81d0e651d4e536881f0e671ea4543436b90b2372a15cc035190a175484741bd806a008406e858913921e1459b8b8f05722ee435a8b050f5a2dc44578aab0aba031417f8dc1031e2c7c6cf8ae906d60e5c7568e4b0a6a108409581bd2346089c0e6803911c20b92387c6b50b62011c91e46eb831602fc45b46e189423d1c44140038fba0e1c71292210005193e069809e8c57223404c85ae8203004c08045ef8e7e1b7c11c90488b57043c2d2455783aa1ccc1d289588a1734bc2b4860b0f3a2dfa279c58f051911fe5bd85fb171111be5528b3115fe2fc45b5410588de041222cc43108fd03765cd90890f561eb484780dd016d0efe0588ecb0a6a10947974215866a151c37080b119523b2a06ec3bf0b121ebc10a8ba501ba0084035912300120d7c8ce42c595562dc45828b37171e36ec25882c500d62ee210ac32f077e02dc2c48f150fc2085484743bf8f562b2c5a5845915561eb41df448180423aba22cc7af016e200c845442d8a6614bc057841197d23f9a160c7850042448a158cb8f1766448c63640dd959603745a580b70f562e9434882b10f5e200c55587ad05810ac61588bb307df00848cb43bf974a1a443d782c085630ac45cd42c196e215845b88b05018a10ec0eb8ec685631d643f0879d177221442ab908881bb0374428908e81bb037435987e11d622ba42ab908e855f163c1978d5b055e0dc416088f721aa0d6c490819d19e63b6400685cb098503762c780dd051a422a080c6df0dc613bc25140dd81ba04042c087ec8203163c3d787ab01ba040428785130fb603f43d483bf0a8e478c5e385cb08420ac48cd87730bc20b2c166807100c20f047018f7723460a4c6bc43c19b4a1d52158c7af0fc23aa41588f2f118a39f400643bf8b1e1eb43d787ab01ba040428785130fb6) (ReplayFast.packedGroup 6 0x1f8c4c98c491366113434b908c84cb1ab413289a31a2a1e746978b2b1eb62a7a132c9b3211a41cc12d88b919f2469a130c7ad0f5602e42c4878100be14bc299904708423ddc04d8f2f04760704208425b965219d459241a3809e02d405487ad0f5602e42c487a90f5e04fe5cc9099042a28fc085c32f1e2902d605487ad0f5602e4292859b0f5203743d78d2f24f602d430091b9134634440858b99027e1974880410b8152013c93d90930f5203743d587ad015234bc30091b91346324c3d78215043215745a240afa3ce2e743448b42809f1eb43d580b90f5e096c0d182a3057a1cf422b804f00be1c1428d80af0c561de4371914d1a0606c4130825d04ca0124849810b05ae109c4dc807084cb1ad43c987cb043d07d66899028815f0a8c15e86db1ce212840d1873d009e017c28d87050e7e096c3d687ab017202bc29a90930f5a1eac05c87af00e207040d981f506661c3a057c7c90f9a1f443c9826504ce0b44849404f83460a8c15e893d0e32096c3d687ab017207843d480dd0f5e3f5c44684991ce21b6c23d80610ad611b405790510bee06e40278a2b15ae2b4c56f83b513450af615181a30f5a1eac05c82bd05be3f5c1b0862b0b5e1b74329842d1b410d8615181a305be41243d687ab0172096c738846d21250b7e38289b10dbe138c12e878f0f8e1e3215ec7ad0f5602e43138a6313d2412409185b51266054423d42a384b60af4151927a857b1eb412d8d2e8547096c0f087a901ba1eb43d5860105462e8c5cc8b4921e62eac8e885590d0616b47ff82df19cd0a8e3d480dd0c021eac0d1825b0f5a02e40f087af054604e411289b31346324c15e85ed21250af61db8559057a0d821dbcb210b222a521dacd1119261e7c8148a9e86c32a843418a9e857b18042c88dad0e062cb2151c7a90f561eb45ec42258d6a27244f68339057a113c112804713a5068e12d87a90f5a1eac697927b054602d40d190848547096c3d587a924f61eb469780dd05ea156405c81e106c20a8c2c682190b2203142dd832914960ea444d843b1de10ca63d687ab01721ea41da805f09323ed419488790c56288c27884c9184e14dc5ef809a876b1ea43d687ab23fa0ecc1da800d13e2127c86b43618f52037430087ad0f5602e40f087af0b72174c1b0892d037247647a491fc86c3268c4d38c931a7e32dc5cf879f05690a8e12d87ad0f5602e43d4852f0fd639c486b425b8f5a1eac05c80210152175416187c9241e39c443c85b50e12157a0f0c7a901ba1eb43d787ab04b6130c581802115fe1c8c26981b903c202e405580a90322175416182a31a961f244d4920f234a21f420783610a32275c89c4361837202ac23282a300422b3420f839106c107863d480dd0f5e130c581802115fe0edc461882915ee0e2457c81e11edd0ede3d78af91ede1ebc2618b03076e2bdc50180b6876f1ebc2618b0300421eb457987a901ba2bd430587ab09a645cc4d18c9304b618d44e08aef076e2b3405b85198f5e130c581802104b61eb4004c0090b120e34760805318f900262c4800887030e042a581bc89a71ebc2618b0300d61542263cce300c1130e3d7915089631b044e48339057a1cfc2c4822488f714dc29985891ce110b60098f128213042449e44118f521ebc0ba90cf06ad0fbe10d90e901f90426024810902f506562e580b882f700848494109832a216c2c98335252604243bb817b0cad0dee2a785551e8a27fa19fd00f1be62afa174cfbf0fa63f02151caf715da210441c8aff00422c0a142cbbf175e2e845638bb716021c8c0eb83a91f7109061b88a3284030ecc1ab828507f105b63cb8abe814f1a7c670402f86fa3d62014c029054500b61be842e80572124421402980521eac5164029854638b40148a410f5228e4120802c805300b40148241147100a60178029144200ac3058545126a304c0b68a3500420802016c0a7147200a4510802d005600bc336895d113215143d4860b148100a601482a3814e28e2120c681145100a633280290322080651e879d145106462a3858510a20cfa092c85b0a8e172c5e385850a323acc261814b04823a92014c6650a8e00d45208029005a00bc5128601024a24d449c8c93182623ac4d18c81146205b451a8021147a064440f89fd191a15741cb8e05006a2904016802b005e358c1748a0506f606e20c8c58d0f5e282452f8cf9142105b6016802f0e4619ba092c03514822894300802b005e1512014c0a7147228a40148a3500421e7451e4029805e00b433e8a290cda257444c8029140a029c51c802b024a28943d48a410f3a28f40c880a904010496017802d0cfa19b44ae889910f600a450280a714721994015816d225215142ae85f913fa288419a87a6823720a43fe4029814e28e433e8665005a00ac0178a290cda25744af887b113223340928a3500521ae450a811b143205b451287a90b0a29043ce8a3d10a20cfc100ca210c1615120b6ca150ab2373a08dc53b0aa61502014ca290052046a092ca2900521ad408dca0104023812053c7971451021e1e3835706b2046c0428be918061b72042c247047e049408d849700c1020603b8079064e05d2033c85700cb372c05b404f8372013c4d18d150f4205b2031c7d916dd013e5f086190ff90136492848e8033012c00c8e6b0081012e02584c71505012e1f782a314fe)))) (q (q (ReplayFast.packedGroup 6 0x49047198fd682172b2440f8abc81531eac3d680b9004e206402782c30f5241ec16080dd0152207c54e810b167a162478a8b83065e0b9a085c1e10f5a2d8c3d58a67170902a63d4802710321eb43d580b9009e0b0c0f08ba316de424455481d701522d24348879f126a304c64740a98f56009c40c87ad0172013c16187a920f61ebc2c4813e809f009c3d687ab017207843d480dd0f5e02a4027819520f60b0409c89c902522dbc5c6909115920aec554855d027e2e8c5a4869102150aee4e487af21d2200c84d41298152009c3d487ab0f5a013c0ca907b058204e44e480b903c203743d7881f16c62af47e6835d12be23ac09487f905762a7422790e90cfa0c3c4d782e78f4a2b6a15dc0c506060b9a094c35d182626943d587ad009e065401387a901ba207c5c3874b170a02a483d80b91fae0b0415d85d313be20640f0880702aa0e5c0dc8f2b02520dcc872435d804e1ea406e881f0f561eb40278195015241ec160813913922af45c287af0f061a145c141398152009c3d487ab0f5a013c0ca907b01723f5c16082bb0ba620643e687d10b1a16246b68a7502dd013e054802710321eb43d580b90f5203743d7804f0f0a41e45e391e30b0a14847bb904701fa04a473881390b5e17dc30b800d2126476c1ae874f046e3cbc4a18403100e268c68890ab2201100e879882121e9012e025881a87ff012c37543ef809636fa014c029009627e21e8c029009612da119c029009608ca0f1c04b0052078a1d7c04b102507ce01481f2830b00a40c241198052012c08c43ad809600a439b4017809600a400b43a180963c120ddc04b03750e4e025802907fd0e46014804b10290e06014804b109900f6025803c86db00a402588b486cf00a40258c2c86c300a4025863c865300a40258bf4864b00a402583ae85bf00a40258734857b012c1b642a38052012c4b0401f8052007a149c04b00520e82144c02900960eb2133c04b0052374a041c029010509860148db2800300a40004225805221a210dc02900962f7203fc029009601fa10ac04b0052224a100c029009621ca034c029009601a20e4c04b111d014602580508347012c4454191809621ba0bec04b10d505c60258df0824b00a40258cc481f7012c608404f804e20643d687ab0172013c2978533208e03ec33887db065e0cec72540fb8f5a1eac05c804f0a5e14cc7bb90470152157c1368d5b2125013e054802710321eb43d580b90f5216143e687d10b1241ec07d8537009e291c2d985b50c5a02640b8817d09c61d5c1fe878902a209bc4a7404f8f5a1eac05c8027103202a42c287cd0b121ea483d80fb0a6e16343e887af19a2013c7258125032204a41b88201001a100c15d80610922143426641918f5a1eac05c8027103202a42c287cd0b121ea483d80fb0a6e454c86084e303921e22092c7ad0f5602e42c68027103202a42c287cd0b121ea483d80fb0a6e392c3e881250257017c75041258f5a1eac05c858d004e206405485850b121ea483d87af0fa2334402782250272153c0f080dd00c212fc2d785f717b2042e5d18b6f169243cc55480c50b5903ee738862b111a16bc27381431b361e241348714809f051c091811d1b2a100c14483d0804f1eb43d580b90f521ebc0278195178e478c2c28027208e3ddc07d855f04de09b4131835723c6064406e85210526468c095910308421abc2fb8139076642ec3ce8d6081f71eb43d580b9009e478c0ca8027208e16145e381910f5203743d782f714a6148407d80fd1ce204e42d78d610bee1e7485d40fb804e1eac02781910f521ebc2908874804f1eac027819101f6424c3d687ab017216148f185e10666009c264921d1e59009e19987ad0f5602e42c285e1016a06548198bc703221ea417b802710f20a340388499037e427c79883c1072503ee02780b50f561eb40ca9033017216148f18bc703221ea407d85e123b60424013887900e2126403081c10782380a084c7a90f5a1ebc3d584c900c209bc13682d105e61f2c197836709f23a9207dc04f0f56064484940b58f5a1eac05c8585016a086c35a82a1024a0ccc75140b58f5a1eac05c858523c602d420083ef021212e205ac7ad0f5602e48f1819520663ad42c2804501f63a8c73885e1111a02ae49e8da2809f07843d587ad0f52037405c804f0156042c10a8589016a068c132927b0b76098469742658baa4804109c6411cc1042e05587ad0f5602e40278589034602d40f087a901ba1ebc08590930042084c0dc8917072240f44d18d15064909862c88218821702ac3d687ab0172013c2c481a3016a1ea406e87af02f6042c1098917207a18940dc87af0f56268c68a91890f4a3eba109c7ad0f5602e41c084c682173e8c3d0919a8157042c055909282171eb43d580b9009e16240d180750215068e2e98c7c82171ea406e80ab0f561eb405c804f0b120cbc78a8d2f24f6180410a8219016a1ebc0d181b90216498c5cc87d51761042e0f087a901ba042c4d18d151caa0c0c1ca41a38f5a1eac05c8589065e3c5405583711ab60ca486a88f71fae14b41ad826d03821b84095410b8f52037430087ad0f5e1eac81e917313560e5c6ad871911ee1c4205ac7ad0f5602e40278589016a1d0c085804f0f561d0c10a87ad0172068c10985890f0202a40f087a901ba1ebc13085b904ca0ccc6cf915506be) (ReplayFast.packedGroup 6 0x2e6204dc7a90f5a009c0278dbb0f56002406e806b103e2e8c5a48fbb126a304c0f090f30136042c34881d7191d026e3d5804f096202da035c0090f521eb4013804f1b76078406e87ab171a2cf403589351826026c3a580f10962149c94c40f1970a10ec7cd810a8003000403f409b809e1eac5c287ad101101ae59e809b1709018e3d480270f5a013c6dd81e101ba1eac0318b85167a01ac3fe89a31926026e3cf80f9135e2a72035c85d065e1ea401387ad009e36ec0f080dd0f5e1eac38c874b00d6324c4d1898710020dc45318ceb072e43541ac83fd02961d3c04d84971b4501ae59e8b850f3e03e454e84b11005018e03187ab00123bc2031c7a9004e1eb40278dbb03c2037403187fd1346324c7dd83bd152a26bc05b406390ba0cbc3d4802700121eb40278dbb03c203743d5871900c62d2414885bf00d624c44a489a1077a24b46468a9503720e5c8d8837107fa378c76d406b8b7e1ea401387ad009e36ec46985a3090a15f46d1406390ba0cbc3d480270f5a013c6dd81e101ba3eec6558931072e0ea446981b917c6090444e8371021a36541ab85a9035e097c12584851b4500867d18009816e1ebc01080fd0f521eb4013804f1b7603743d582c1114a268c68a806300d603c4077800901e72a3c5b140ef8fae2d9a004c9a3192603bc0108d1500d606e43d787ad01e211bc4d4887d134a1cec68887a9009e0b040138dbb03c20374004872301e61a24670812919461b9c54c87f305fe0d7c7214139859e0b2c1134129934e34fc4d185b9076a049e0b98a9881e70edc59d40f18b1a0cd466a8ecd0fd205e2004c021009e1eb43d7800881df009c0f087ad0f562c945938b2d13820ef45908a930b1203bc19a817880c703f43d480dd03c2018c1d180f10c91018e027806315b61e945c1406381fa03cc3d591890f5203740f080fd024e1ebc01087ad004e013c6dd87ab058222944d18d150eba272c6498fbb02521624031862515b22a3456e833d00861ae43ef92391ef1018e2c487af0f5a009c02789cb03c21ea406e87ab0f4a29bc0318c63039a0cf402186b9244e3de2094cb3f0f4a446a093c7ad0715045e02987f282130da47d840fd81fa214c01087a90f5a009c0278dbb03c203743d787ab016e3ff40f888071346345468881170212272a08bc8531ffa0084934410983e202dc1c581090f4a42d456f8589246a19fc8ca41099722318c5c986370b1a0cec7fa8b3f0fb61ae455f40fd90a607843d480dd072e0ea40a481b8809f013c05b40b98dc62e4a05ac22502f902a610a817c80c72e445958abf06122b72027c04f10b6008401381e10f5203743d687af0f5602a408b810900c62e8c5b38b771542031405a80fd165a369c5a08821132d02d63d5804f015204240318ac103c2216c08b8aa106061eb45b380c5004e2ddc2c287a901ba0a3405a86b321aa2d04050856100763a3446d4063809e02a408480210b0a02e414686b305ea013c05481090172018c2c2828d0cfa216c08b80210f5a049c69740b58b0a1784027885b004e1ea43d6900d070613ac32280b5032e0fcc6588632824f078410c843b03ae03142b08ec680c7013c05481090042018a084c6b506660a8205cc04f10b602a408b8021004e07843d480dd0f5a03f405c8ab315722aec5648ab515160e8c41089988173013c07e885b0152045c0f087ad01722d9454f8a67167d02e63d5804f01fa1ebc42d80a9022e00843d6879d07ad02a60bd804f8152424c02787a9015241e43d580dd0f5e1eb4013850b23b2268c68a81e10b7634bc0848cd50171042602787a9015241e43d580dd0f5e1eb4013850b23b2268c68a85bb1a5e078405c85dd0b0a1ebc1e7833510060efc61540b98eba086205acfbf0caa0182054c5851cfe214450185df0fda1fc44778126809f013c37d832f2125013e2c2885f0fb6013c05481f90cfa1bec3d480dd0f561afc37887a90df6009c3d587ad01ba142c0f085c303ae02d405c879d12fd02e68a1866a816b078437d87a903f2217c06e83a903720abc3d28fa28153013c2c2885f0fb602e43d480dd0df602d437d87ad0f5207840eb80dd004e142c33e80a881731eac37d8ef081533edc3fe404f8df6013c031c3951591013e2c2885f0fb619f43d480270df603743d687ab246a013c031850b22c21ea406e86fb015202d6391892a81531ea406e858510be48d437d87db05ea1eb4697867d1d09018e5d1806312fe47445ed820e809f1ea406e87ab05ea1eb469780271096170c305892b103a1c8c7938aa9079e424a013c7a901ba1eb43d580b9004e206402782c30152161405a9079021204e491a833902521f6a09ccac5103a2b22094c02710321eb43d580b9009e0b0c3d480a9016a41e40ca90330b0a478c17b87cf0fd639c426487170eaa46941378a328213013c05480b50f5607e408486bf009e02a405a802710321eb43d580b905861ea40fc8109032a41e40948585051a3a8a084c7ab0f5a02e401388190152013c05a82c30f5241e406e810909e63dfa084c7a90f561eb405c8027103202a40ca804f016a0b0c83c81f902520ac42c291e305ee1c5c02d8109212504a62c291e31bb6067435f84730cb102a601388190f5a1eac05c804f05861ea406e907b058212c408580a90b1a0cec22790e9080201248e28d8d0bde19c4006852f0326)) (q (ReplayFast.packedGroup 6 0x14f449a8c930e76252c053876b0c7e2cfc1088181031e293c54f40398f2e2c4c5b2800f0dce277482b819701462e4c7d3870117d220643f38b950296268c4d288c919261cec0b48039018e137426c84d10a7a1f043b340398f2e2d9482b80b7081214f42a282d705a6153c3e187c10ace04a405d81b50662066c1c48abf042200e410241698f2e415c0078b13032e028c5c98fa71032052c4d38d3f1342234c3f38be916ca000c05b84b31c9a04340ab81810a3e2e0c32685e082972c4c4008a2b22763c3457c40c7826e000c2478925123e23540288927051223044d089a5134e22ec39d8d3f018e0d3412a834a818f0434089859f02ae08040c08729053a147c46840a38fee1e5c5898b65001e277482b80030f361efc05b848b0912121c0518c9f192a316c6528137237a2cac89d817b1706159c0b2836302f21dd44d189a102fa2a7c68a88bb02d2031c57c811306520c0429c81d90429028e00184870912122c36287f70f2e2c4c5b2800f0dce277482b879b016e14945ca89e5104633ec4d189a11176234c4b1812d0d9e049411782310b3e0674070814b02fa068c06382251142028c04b414b8b8205045c1814b03c32164635419d96ca277454f8129005219820cbc7f70f2e2d9437389dd20ae000c05b80b101662a7c0948be9192a2e4c5ca89e5091612244118cfb0cc226844b186cf045e08c40144195816e02c48dd853705ae43b4789826d00260712063c17d04ce0d341178231042a031c112417b8f2e2c4c59588271cba268446988bb22762774001814b0692167c0924179904a000c24384890f2e2c4c4ee8b2b22760c540c78165134626844d389a918ee22ec69f887d0f8a18ec31f83e107ca167c1b183af0eca0d3446c8929045e0aac3528508801f415c64d80030b361e5c3df80b70fda1fcc900881906be0e1c595800f0b3a16840bd903f1d3a2a7c59f8573062a05e45c1893b19da2e545e4887702e505e63cb8b1320ae1efc05b8ff3194a2e6c5e4913b02f105ee05b85691b8e3fcc406400f8f2e415c3f9838719361efc00781c722761ed440640b98f7e31dc13c87c4801f000c3cb90570fe60e1c595835f0fda206464d8b1313ba12140078b9b1cba052c4d0859f1176234c1a48229024a02e2007c0030b36003c3cb90570fe60e1c595835f0fda20649008c9b1626211c6768b830f2e2e5482b87bf090a02dc0bd8423084a2cfc5e4856d03262a7c05881950f8a0bcc189830105aa2afc57c81bf06fd06560018983131622ec69f834b0b3e34b20c9c18f062a31d44d6417ba0ae1e5c05b852f0a6e13342a780b109f22a7c0c78315120a0f82007c79720ae02dc3f9838716560e3c1af87ed1032480464d8b130f7e0434007801100e214cc29b854f084a052c4068ced17921ed457c81c7060205e61a58e130f89000e3cb8485016e41640018073006a175426b85af0fda16d41af85f71032043482b8b9b19360e1c0a5cb13165644ec1a58dfd1cb905261cf8c78800741643cb814916ea02dc24285d50b6a04342d785f7111a00d43cb905713ba2e6c8a787e700061c343858cb5192a215438082fb0efe157c3a78b2b02462e0c5c9854f162644ec72e89a3134234546498c7711760d3411486cb045e08c40a58af907920c046378fcb039a0a6430f800d16ca16dc267860301921024000414b8a9e0b4c179831d05061f12001c0b720ae453c3cb8035173612142ea85af0bee1e543df8b950006017c38384c9091a2e4c4f286530c8633ec43389a10762258c7c340038f2e2e5405b9057229e00d45cd89dd090a17542da810d0b5e17dc3cd87950f7e052c5c1886707a6000c13680610abe1d3c09b81230a9e3c345898af9075228ac4d089a7117634fc1a6834b04aa0dbc47c81c90a0612cc31c40038baa1efc00180b31de9052e05b914f0fce175444685b50b5e1e543df86170c8e00348d2855f04ca08dc193848c829302dc40c8073229e415a07cc1f101f104fe0df82b882532a7c2b18b64821719f488a833e81fb002485240f992162ea204dcb8b16da45d42fc803516f901ae72781e2809f2db44f58aa713fe00a42294027831a061c458817c8043215c4f78c568013002405b909300421634004804f004e026a010c7af009e1ea401087ad001228fc03587af009e1ea401087ad0012250451f406b80d61ea40f0804f004203743ce80f1965616445c1409b9d9a02c41628cd480d71eb403540218f5a0084035c0091a5d018e3918c8b1bf100860048021058e424a010c0210012009c5bf879d16e90086004804f03c21ea406e87ab0042018c035897f016e026c6fd83bd056a03c4391858d1541026e02780090f5241ec01387ad1b7603743d787ab1262324c46989a322e60adc1b88fec80d7013c00487a900c641ec19780270f5a36ec0f080dd0f561ff44d18c9300d62e8c5c68fbb077a2d245548595013602da035c7a9004e002406e804f00c641ec3d68dbb0ffa268c64981e100d6153c05b80f1077a49ea078c009065e250404dcf45236202c42f58c2a80d71ea4013800901ba013c031907b0f5a36ec3fe89a3192601ac05b8ecd0162163476b8cd4809b0144026406b83c21ea43d68027009e36ec67f894080c70cbc0318f150b1202da031c7a9004e00243d6804f1b7603743d5806300d6207c5d18b491f7624d4609809b2052) (q (ReplayFast.packedGroup 6 0x2dc00090570bce3b041ea40978f2e02dc00085df1706014c12885e70b72415c001859b0f7e025c5ca817b02f2065c5cd819b016248547ef8f0d167e2f2455f8af9060a05ca0cdc79717062e5441d89dd20ae1efc05b8a9f141e06160c28075157e2f9c66c41859302262c6248d3f0bca062c0c24197816e1e5c2cd905702f2177c5c18b951076179c76080530b7227743df88490be6394c61885d717261b9c134826304da283c0b7832105e62c4c3e289810f6e266c15141798bbe05e20bdc797012e02dc00085df00a6415c2f38ec10b72000c2cd812d02f31ecc49d412d8f2e2cac5ca87bf025a05a43d9880c82e720ec696856d10ed05a63cb8b83172a20ec82b87bf016e1fdc67d886701ea2e4a096c797170620ec05b90571342269c4698d3f0b4a34b400c810d167e02c477d842105ae070432740978f2e02dc00085df1706415c2f38ec100a616e4001859b090a1d6481b8b9b127620942bf8b2b001e2e4c01c8b131cba268c4d38d151a7e006405b80b116261eec87682d71f5e097c6118b90803300645c140398f2e2e0c41280391e923622007c79716562e0c412825120ae000c05b8489090e003c01c90690bca3bdc419842f11a61d0454f8a0f1292062a01cc7971706415c05b89a1134e234c69f85a5021a0de40588019953e283c690400f8006121c3cb8b2b13ba1e54589817b1cba0d944d0817d00a2234c4b1896b0b4a049437f800782260c9436740018006166c05b800f000e000462d879720ae25c41c380b7207e00e400c8eeb141d00e6775893a8033415c1c38eeb0f2e415c4b88b9b172a208c1c386e7016e2e0c00c8af91e1a3894059826d17d201845c989e51d3a33ec59f89a50e76029a00cc79720ae25c45cd8b95104602dc81f8a9f0f7e0c1c00c88010d0e268c5c88c77025900663cb9057016e40fc54f8307170625c45cd8b9510461b9c3df839707522c4c6328bed0abe15dc59f8bc90f8a262439d80a719ca37d2000c0070f661e5c5958097172a20f401c8af90032415c05b8007207e2a7c18a800f0dce27740018b9b0746246468c89a31342269c4d48d1518ee258c69f887d05c6030405e81690aea17845f48b9313ca122c24486cf04f606ac0004169907a2a7c18a8b83141e063c8b187c4812f1e5c01c8af90032415c05b8007207e2a7c5958315001e2774001879b0f2a1efc64a87011de640dc09b8b931706283c8de8b9b090e063c0bc83a3068a3b741f083e50083095c15e40398f76001a00cc0070f76000c2d087971656001c007801920ae000c2cd87970fe200e44228ca5127500e63f888190f2e2be400185a10b3a136c82b80b7000e40fc54f8315001e27742cd8b950072010473285770f6e10842998b91177a01c405080b31f662fa40308b931336261424581690f8a283c7ac8b9b00aa183c2e689a301f602f404b4169930231243d9916480831e5c5ca9057016e40fc54f83150f7e2cfc5e489ad1302262c6248d3f02e62e0c7678f5901662e6c5f483a31c221ffa01cc797172a415c05b903f153e0c543df84c91d3a14bc59f8bc90aea26b45c181db131500663cb9057016e40fc54f8b2b062a1e6c3df835f193e0df47608b951626071c74e883d06962cfc5e4903511e1001e82b80030b361e5c3df80b716ca00642fb85691b8e20344b68ca5108e25e407a854f0b0e160c3da87b1000d00663cb8b65001e415c001859b0f7e02dc00c837d0fe2206401c885918b625c41ea8b830ace2e545cd8a9f00822be418380c5077a198444c8ce513162e44096c7c5014711445f3404186fa3cfc7868c97076238945f48ed90ce63cf201cc01920ae0df43f888190f2e2d9400786e700061efc05b8b2b00722e54096880d1eb22e0c2b380a302d22a7c887818f060203141de862f12722264282889f11d6262c075829305ca3f5444081fd008105a61be8194825b00e43cb8b2b20ae0df43f88819032a1e5c5b287bf153e04a42308af9025a1ff44d18c7704f23f52096c7f719ca38ea01cd05706fa1fc43cb8b65016e1c2c64a8845194a13540598b9b07d200e454f80f115f20c7447b82eb1e7900e60ca90568033415c3cb87bf016e00e440689711656006440c883d200a2e5200cd0570f7e00e44068971001e02dc00c82c90992295c3cb87bf101a04a43da80a480331e5c82b87bf007220344b88b2b16262d9400786e713ba000c05b87e7108e21145c18567172a028c0ce8901127e252c4b2897702d2393c0cd80a1016202cc2578505153e2fa418a818f03462e4c49c8899113e262c07681971faa04b43508018833b1e5c5958b6520ae02dc6498c77033a46ec54f80a5062a02e20cec7bf167e2f2466387c517220c043dc8af882d31e5c5b28b9501462cac58989dd20ae000c3df80b7120224fc4a589771c9e066c2578505167e06740b48981118e22f40d1c60d062a063c1b381a2833b1e5c2828b3f1656277482b8761033a2a7c18a818f03470f940f983e6833b46ec05b419b972a277431c863f0b7a06040c78187153e0d9c3b78bc9149e2f9a0cbc5050ebe2cfc7ea88bc82d31e5c5898003127e393c4bb894b11e22d945ca80a31656277482b87bf02d212bc0cb8769177e2f9c3dc90ed0149065e3b283670f8a0e7408983d9069505a631c863f0ed616f4063c18706cd028e3cb8b2b20ae02dc26e84d909a2) (ReplayFast.packedGroup 6 0xca2003c001000e0106004910a800f03f400080b700122e5c0208b6d000e2edc01a903716fa2ebc5e48bbf14262f9c34a802b00ce1ee458091bb012e3d642c188471d820e3c351409780022db455380c516660bfc5c5809b04e627fc0c783bd0c5e24e4268889f11d60a4c80e4067966602dc2dc85e70bbe3b045c582730f72050458082bf154d001e07e8009000201045b68b9713d6121405b87f700ce2ccc08c8ac717ce1a1434e8baf17422d1c09e814b0b72175402985df16fa09445c591bd0136001c0928b1b1cba26844d389a911a634fc43e8e4f012e2f4c5534097853e025a092c00116fa3b042428125021a169446989a119f2375a092c0b7130a0de47a38070800f010400080fd001202dc0a585df0136019c3fb91bd1716014c128811917ce2ebc2f48c950baa2df42dc8485172e2b1c34e8b47027a3b043428ba116662db432d89eb0a5a3b4c47b89691752121c0038b1b1e7a0de41cb810d07863232003ce5d1342234c4b18e4f0b4a0494003817c829703f405b84850002002408c8be7175e2e5c563869d168e04f47608685174219f40a587f3016e1c3464a80b305ae022417d80b70cf611ac299414b80122f9c5d780b70fe61d1464a413d8bce1c2c21292028233000407e800900ce010424280b702960d7c1be8ec1071e2c6c25685e702f6046409e8bc9084a160c2898ea50fce133209ecca501f904660008aa716660e7c3fb8b6d13d62e2c8de809b13fe063c6468613134626844d38c93117634fc29e834b0c7610242cf813d023105ee05b80b116660e7c2f387f716da1e1c1bd8537171646f404d8423191a268c4d08a77192622ec0df853f119e0d2a0a5c00101fa00240338b3300822db45cb80b70296028c0008b6d01fa2a9c0b78b4712f61a0c5d087b9160216442308b8b0c163a445be416f8002121405b816f0b062e2c2c88b01063a45541698053016614ac64a920300c105be05b816904562e2c2c88b01022f0c748aa811682d302dc3868c9500a60d520a5c00916661fdc05b8baf17922efc86d87b91602429c0a08aa70b221d745c58d150bbe160c4d187f31c1623045d4821316f9050605b80a3816243b2033c0fd001200040208b6d090a02dc1c380c701462df40a080670f160e245d78bbf10322f9c3dc803308a22c0455389ff0dba03144da40a3870e002405b84d7196a2ebc0518bbe828302dc004859b02822f9c62d8bae828302dc00480c70fee2db40198aa70282206442b8859177e03e44ff87b908a603145804141801202dc4218c5b177d031e62d8bc88083000407e8009172e02dc0638baf206e20340a58b470d3a1a0c5638ba1200a03f405b8fdf00022a9c5a3903713d60b1c3ee84851032215442b8b8b0276286c599818f0f722c0485382ff1232268c4d389a91a2a34fc43e80c105c218ec27d84b507ca0f8413a814104360ebc020414b81fa002405b8001018e2ebc81b880d172e052c56386851c29052e05b857701fa00045d79037090a07e47ef8aa70f6e2e846528b8b02761eec8028c5b1602429c40c80cb16660bfc48c80b3031e268c4d48c951a2a21f406082e107ca0f8433381df04ae0d7c15587f311ae16e410a84d1202904ee5c585f70bf633dc5be40f1812e04ec1f040cb816e14cc02987e903860b5a063c0090eb2394a05cc0f115f1012e17082e3039e074c06480cb0095025e0c78c610c7612bc268856f03220d82028c08b1a2e31ba000c7950f2e00045cc404d84fe10f201cc5050d3e26944d3873b1a7e1d9c12c8d2d09fe1bf42e0805112d5006605b8849123a1fbc2f38c46801f137426c894c800725dc4a5869f0016031c66f40018006166c3cb87bf016e415c4ee80010b72179c02985df1d8209445c1809716ca371c2b3816f165620fc00c80b1001e2e5401c893f12961694768851f13c218e40868b3f030206341308a4f085e2afc5f3886306f22be40e987c5038e2fca01cc797001e2e5400c80b70002177c5c1816f165620fc04b85670006166c6e38b6520ae179c76085b90f7e31dc01c88d312923b4428f8b3f0302293c2178be710c61f1201cc0390f2e025c5b280b70002177c2b380030b36371c649853f0a7a102426c8d1520ae006405880e1170605bc595805304a2179c76085e90b7212142d2810d1c5e0de45898e4f009a121c5c98be902be43b42179008809b058c4ee83290e8205f445180cd0602076468040398f2e025c5b280030b3602dc00085df1b8e159c649853d081234540078b9500322e0c0b78b2b107e014c12890570bce3b042dc89dd0f7e2e6c433816901ea26844d38b9311a634fc24385a51da2147c7178b3f03020634527817d085e2afc1128fe315f1003e82b80b7003202c43cb80010bbe2e0c0b78b2b107e025c2b380030b36371c5b2805304a2179c76085b913ba1d6481b8b9b001e2e4c01c8b13029611f44d189a1095e134464988d30a7a393c204804c80331e5c05b80010bbe2e0c0b78b2b107e025c2b380030b36371c5b290570bce3b042dc8a9f00320c5415f894b1292251c57c88d3189202e481b8b9b1dee0594589416f816e00042ef8797012e159c001859b1b8e2d945c1805304a2415c2f38ec10b7227743df857f172a20ec0bd8a9f02de06145cd416f953e2e0c41d87bf109230c4134826d02de0bb4179832b15f22f9c4ad83bc82f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae68e8a790e3226c45d4404b800e000405b91bb1e8a2d1c2a7857b16da026c0124041a14a000401a8bb7016e005424287dd0baa16bc2fb910b229e20640208c9b1d722fa464a8ba902ce12348dc89a112c63e1c1d891f70c2e219a020c0b70002442c8a78819090a17542d785f70b6a043401a8bb7163601043f9835f070e2ccc0a48e5c808302dc2ea848522a614dc20a80012216453c2d781d90c8e2e2c58d8819172e1e942fb85b5021a00d45db8015174227ac00386e70fce01043809221175e219c09b87231e1a1ff45808285134626844d283a902c607e44a98d1111761cec1a584af0cc607743b482570375010605b80012216453c3f386e70baa12148a98537082a16bc40c8b970bee00d45db80151742001c5d48d651346254c19b40158002010400487b7016e03ac00a8529214a00045b6804b154e1ec43dc806b176e2c0403e8baf033a0e1c0f087f30296114456340158f7242940008b6d00962a9c0758015016e05ec35886ab0b32177c0f080e90a6e067476084c91fe505ee852804b01d600540bd81850b323294361418580022db40258aa71602031485280eb0a9e005405b86a908ea160c5d785371dd22e2c2dc805303ce1fa45be81cb105e0b4c1f68b3282f742940758015016e401480186c308ea046429b404b81d602dc2c690a501d602dc2c380010b1a15ec04d858b0a9e0054025818502f6074e1c384510fe505ee00a800101d6153c05b858d0af6162c2c3809b0096061435587b1176e219c16487f106be0df40bd8b1a830b2d1c5b680b7158e1b0c81b90050ef61ee40c2404b816e02c400085b90bce014c7608197158e1b0c81b8c5b176e46f4599804b085e2c02025c3a30095065e198903a81d703f405b80eb1e8a014c0588f7d032e01aa075c0090002395c0008009154e03f400a80b70a7603ac4ff897b0bbe32940f086b1175e2ccc5638311054e1ee458081d316360e645f88d15120207c41af8ec1071e0f7c28988191d4907c600480e901f9074e1be80e881d71ee407e81f106fa14ec0008009154e02dc58080eb0b72175402985df16fa2e2c04d83bd1262234c2d2810d130a01aa075c00100122c0407e81f106fa074c29d8aa7172e005464d90450dce2ebc075897103c211445db8b8b01362b1c67f83031272324c47589a318121d441cb8ba91e7a2f8c5f6870711ee1d3c87b40eb8fe220640008b01154e06740008aa716660bfc5d7853b000e02dc29280351eb22df45c5809b077a063c49889390c5e321c44f88eb09a21414075829305ca025c0fd890d080e198a0f8c1d30a7600040048aa7090a03f405b8b1b03b22df43dc8b0103ce07c459992430bee026c3058ca5176e25b4423897883e331ac4b881f083cf00045808b7d163614ec55380b70bbe026c9218b3303ce2b1c421802b03e3206448141e78b7214ec00080b70bbe026c5c583bd1262234c2d281131c9e24e447592431666014c12889eb06060fdc13e8bb703c617cc5d441db80e214ca0ecc0b70baa46920e9c00100122a9c0628dd683471fcc138805283370ee45b541639052350a092c001154e2c045b6839917e2238c47488bb11320d2c1af80e9013627fc67f40e9800202dc2ef8ca522fa3d640f0819d154d005600480152149012e17e8001168e2db45c5809b0a0233e426889a31a2a324c0254015802a01ae00080090f722c043db8b6d0f622edc4f58485016e442c07485b90bce175402985df1d822df41288b8b02760494599859101162a9c4d189a101623b2c68a88d321da046416b82f318de169456388f71f96074c08681630dc60de45d4806b163504965c58b7d16022db45db80b718b60f545d78aa713fe20a406289030eea114c1cb8d8901f103a6000800922161ee458087b716da1ec45db8485016e03a40cd8aa700fa06745d7845103c225145c5813b06f63bd467f80b319262fa44d18124833b00045808bb7090a2ccc853875d1a2a268c86d8919118217dc2d78b7c833702dc058819512ae14da074c00122162c045b68bb7090a02dc80192010fe6326c40c805f06be0e1c58d8fad1666429c5d480e9158e05ec553807d17e22ebc68a8d5681d3000488580b70fe60e1c8538b3324022e5c5b68bb7090a01bc5d78ca5027a04ec0cd4015800200243dc8b010f6e2db43d88bb7016e005456380fd221603a48018819033a2a9c062807d06062ebc0a585df10b21fcc64d8b3306be2c6c8588c7b1399067605b900300022db45db848501621e1c09d81972376066e1bd8185168d065e05b80530fd222220c2c0b7200620645808bb70fe6326c1c38a2f1666429c4d182fd1a2a324c308804b9cce012a074c0010012442c00980b701d202c408c91bb2035046605b823500a503a600080092216004c5808b6d176e02dc55380c500fa0c0c5d7814b0bbe078459981190eba2d1c4bd8f1311d200ec29b88ad01d1052e0008aa716da121405b8b8b027627fc4148cff07ee324c58d89a319d604963a88ba8802b002400090a503ce004c00487b916021edc5b687b1176e02dc88581bf14ee2a9c00a804718aa046600480b7176e2c04885807d175e2ccc85390db0eba164468a8b8b1346177c1588e0b24020ba43848ba880fb329462d8b8b0b222cca00ac0b7037e29dc55381b30446088400a832b00a62ccc03e8ff70b2221545c540678462) (ReplayFast.packedGroup 6 0x167c31d4007816e003c0518007000201045be80b7214a00145d79037176e32945c585fb200a206400a8ba1168e10e462d8b33001e2a9c50d804d16020064535404d816e0c7492482d300a602cc01ecc950fe500666888d1500022ccc0c78bb70bf627ac0038b01214e022c17f804d134e26a40608d3f10fa086c25a818b07c20f9412b8190800b003c852800100822df405b8005009e2e2c01e900300322ccc0748aa7018616e402987e924922c04075c1cb19b9030e00090a5000a00f400c804f01d21d6402080b70fe6480464d835f01862d1c74e87b5125d030e000800500822df40278b8b002a2e8407590a5007a006459980e9154e15bc06140e9816e429401e90030002013c5c580eb001e2e5c00a8ba1000e12147ef8b6d0136025c8dd8b47178a141421d896f199a045204bc0b100a61fa40cb403d809e001400790a5016e00f419589711092046201ec6e70002013c5c580eb001e2e5c852804116fa00545d08007016e2ccc04b80b106623f7c7e38b6d0136014c8dd8b47178a141421d89c1126a324c346873b1296119c20c8cdf007a18fa04bc001166603a422d804f000a003c0208b7d0f6600043ac81f9012e4612074c001154e013c5c5800501d601045be801517422d1c50d80c380d6252c64989c119b901ae2828202809f00148528001016e3d647f9806b1d8203a4599400581d61d6400790a5000201045be80151742001c05b8bb70e46013c2ef806b1666001422d8a070d762db420e85751fbe14bc2f08aa7008e030c3f982cb059e04e411182871e0d030e2648ec100c2070c92482691602088417f81cd0b99001600090a5009e01ac59980b70bbe18d400a8ba1176e1c8c075800f172e01045be89eb000e12145a3858323762a9c06186e7021e3b0408d8421000a2db420e82e900e209440e192490e12098c0d48b01214e2ea419087ff19ce122c24484871636268422183291176244c1d78d4c800b1c8c3058f11134626944d38d11000a267a08dc52f016d043e05b85df0b061952061c5df240210944ed40058812136439d87230ed200143b382a5095e141c4938929122208540c88443021e060c1d380c31121013e000801517422edc39180eb0eb2003c0fc8b97214a0b1c0208b7d13d6001c05b8525171617ec3fe89a3134226944a98d1111a6258c39d8d51133e1be426c804f1666219c07a900317521b9c6ba8c25188a33840028229035608cc2038663036a06ec1908e4f1635013e00790a5070e05048528387000200545d08bb7172e1c8c075804116fa2e2c2fd87fd134634444cf840909b235444d2873b1342258c0078007016e046c3f986e719c200145a380750e0e3a745d4868f009d046e05b85e700e903ae3ac90a5000203ac5db90db105201ac5c540eb816e429440c9003001e00040758b33065601ac63581198bae26f2075c0b7214a20643ac900307a609cc2ef82c901d3132400090a5016e3d641be8b1b0bbe1ed43c3852f0a9e15d40008aa7160242940208b7d16da04942d0924280d702dc025c5df03c1003e0008ac7214a01045be80b700961ed45db87bb16da182c00785b90bce177c7608b8b085e2a9c4ff806b166646f40c7863b019f25244a388d318923bdc72e8b1a80d71eec05b90a50bbe179c760842f13fe00043da8bb700822df45b6860b002a2e84003848518b63c348388baf0a5a01c43918f890825003e0008bb700822df45b6860b172e429400a8ba113d6001c05b806b18b60e1c0f08c6b07aa2ebc1bd8819154e1c8c0078453129a1f7c06180bf081205c2035c00116da2edc852804116fa00545d08007016e2ccc0358baf21b61c8c5038631168e1b9c80192010562219a035c00116662edc0208b7d16da182c5cb90a5002a2e8400380b7194a40141bd91bd001e155c03581d100fa1f9c38081951752122c395804e80fb42946528001176e00545d08485016e480464d813d16360e7c8c1406b800201045be860b214a00545d08007090a02dc0128fff168e2ea409e87012401012e0008ac7214a01045be8015174202dc58081d700d6014c03e8baf206e329462d8bb71716012c59986ad00a101f605b90a500d6014c000801517422b1c58081d7090a01f45db89711666033c38c871b175203d436e88470fce2fa402580b32489033e153800116022e5c85280151742001c68e861b12be344432f88eb12ee285c9068819051e2c6a03ec001002a2e840eb8b970e4635444af8c1311d6269403e8c4d166501f68528001090a02dc0f08c6b027620643fe406b80022c045638b97214a01045be8015174202dc03e8b8b00d603a45998c5b175e033c60989a501d636645db40eb92e2046400c40e9800200545d090a5172e2c0403e8b8b03ae01045be80b705fa01445db9037175e033c4af88cd11d6117490681b500b22c6a067c001002a2e840eb8007090a033a035c001002a2e848528b97158e2c0403e8b8b00be075c0038485016e02c4553830300d62edc81b8baf01d22ccc1a180eb12be033e68e9211019d03ae5d08b0103ae23344758865241a06d47988b1a81d302dc8529037000202c45538b8b00822df400a80070be6033c4ae87b311320ef45b6406b800200545d081d700822df40038485016e17ec035805118262ccc4d28c5b175e1c8c08d407d816e177c65281e112da2ebc599918f176d)) (q (ReplayFast.packedGroup 6 0x15b441f869f0f8a262c69f800b030e05cc2dc85050d4e00d427f898d10fa260446389890e761fdc820843707260db41d682810eb50ab6431823305fa092a154c2a9055904a60ef812880d7210403542b784ae0ada162c5df05890cce02f9076865f0f3c02142479092091a008c59b00210cb62cd8870825f166c09741358b3604d2192c59b09510c862cd84a6861f166c251430d8b3612aa098c59b02610c262cd862880e716d403943058b6601ca090c12100e50bfe24d807285ef176c039411d823a01ca091c12300e50bd62ea807285d7125403942e98bb201ca173c62300e50b9630b807285c7185403942d98b9e01ca167c49f00e50b3625080728513126403940af8eb202ba094c2891e0501ae2b7806a814b04a405242b7856e1872165c289114d0b163f289bc832720fc0c942c380fa25ca160d1e504650a562c18294833720b40cd40a79076029a0b9c69f02e5020649080808053310c01442bf80be0de215ec57708f1091e1c387a2843321242eb41f183e20862042c247010904a609481fc80c7018c11542bb8bce3a7215bd02104450ad650781fc856316bc03942af83e61e5c8514009801238c20a4c009029105060048140854b00244ea42a38012188204dc009013504ee004813a801f0024007424f8012093a08ac00902290a86004837a853f002486d429d80122f2214cc00912f50a4e0048edc84e7002413942918012420a147c00924190a3600490a6851700248df4289801241f2143c00906190a1600490d280fb002403e42838012203213ec00921dd09ee004834084f300245e24271801241d2133c0091cf109960048e9884c3002450d4257801227fa12ac0090685092e0048ac6848b00245c54241801227aa11ec009166508de0048866846b00245d4423380122c02115c009175d089e0048b46844b00242cc422380122db210cc0090aa9084e0048ae4841f0024553420380121ef2100c0090d7507f60048b9683f7002435e41f380122efa0f8c00913fe010c5e241e78a6614dc2bb8f1283c312142d341df8012401c5808ea7166507760048bd116650096341802483b70ca42d44035806a01ca0eccf811655075e21d811a80cf08b403341af835e313a0e8cb25077a2a4a0e5c6390c7614141a841bd8dae263a0ddc4f509d219420dcc4cb0ca9068600085a2833b3cbc26a411b823623020cdc187074e0f820cad12307463e847e7418b83722c6a06ec0dd176d02d62458487016906163909192812b06447aa401f873e007c1ed819104a60d22013c399130626044c688bb17de21f448d834906960f841ef8253012a009a0bdc357047e014a0bcc4e30f1905c61b882d705a60cac0e2401980321112010c3870041035e2f480d682df12040ed40fb918e399c21d8beb0a861c941d040bd9bb2030405e80fa810b091411f8085001a124c6e683f082d30ecc4844073801201cc5be416398be076a021c0330b16010c8dd414f8e42086a0a5caf9001245a20a4c83104e602dc40c8141a00a275209cc819200904ce8f88db6824f00245d0412580021b32034c06911b9046e6208d5e821f273c6ec4101824e2cea07fc19b1711031e000879080c72cc41808afe8073372c08080390fca2fa438380b308c614dc214801300ea251201cc10100b20e1c6e58819018e17cc1b58ffd18b61b1426b87f3019e014c031825f04720bb40fb811b1436011c07f880d007245cc4d18c77022a36ac3e240399b76043c01c411b865a0b6208ccb3d10122e1208ac2851635043e6fd810f08fd018e0808c5b06d617cc1c387f30bd2014c1ea811502323c3426b80591b9620647fe86c50dbe1ef438c880d0073419c50d85b900722ebc5a38ba1154e2df42fd806280731f743cb8b9502f22dd44ee8b3f0072459208cc6df0dc62a2427781a1001a45bc14582cd07f104562f98c5b0dbe1b8c85e921e80b30e1c2f9836b1b963ff462d811500b241d4029823f1b120c841f68153185d01666e58be90e0e36bc059807507da016447b8f3c822b17540de9220818f3ff4063410f8e460fea080cffd13a903c63cb812881d317a464a40d78bce014c2ea8fe91f662612067c5e700a6175411e81008197417c2ad80ad8f2e2e0a021c043066202b428b407f910a01fa061c07b00ee0262007c7b110921fbc03280cb006a003c6a380d70bae442a007c8490fe21fbc03280c301960eec580839717522e8401a8baf1a8e035c4de82f3001e2b1c195910a8187030c065cf59016d030e424814f17522ebc5d0871b006a2df45c580c315ca0cb418d832b154e2c04563868b1a3a257444c83bd19b9030e3d28b9680cb2124032407da1be04cc88e40518606395468b8dfe809f3bcc115404d8876111a020c70d0455005600a86f70ab22a5200cc91500fd00060048000802b157437b400f8ec63fd2002c60d07fd000600080052215001e0c6818707010016000804116fa00545d089eb090a02dc852800f000a2ebc81b8ca5200a316c5db8b8b10322ccc2fd8007027a3b040a08aa702de063c5b685770f76032c0b48b01214e02cc3f9808b05fe01842dc89a11352014412880cf11a621f40ef80f10b49001e000804116fa02dc8528005175e40dc5db8ca5171617ec62d8b33200a2064007800706be0df43f487e7163601f41cf8e5d1fbe26844d38aa7143622ec69f818f0696) (q (ReplayFast.packedGroup 6 0x8cc111818b05aa0e6403180dd06f61dd404e807280c70dfc16a81df055a3f7c197822704461e1c122823d027202c40cb80530a6e10540f88301206e14fc031829d126a324c39d89bb1296192c0af8126827304e413942d583be0ab4058819700a614dc1c18ec1084602ec17982d5037e027c086835f1fbe1e1c0f8830106ea0cbc11982450446089c0c5814905ba0dec06e8035206e018c14e834b070223ca1c1d21b03bd065e1c6819682bf089c28280351dde18fc2dc83dd0a6e1b9c0548e7102bd0e06282887b1a7e3bbc31f85b9030214dc081841508d10dfe5e781dc8603026c12d83010c310dee17981df06ea0ab43c38fdf016207745e78233013624644d088bb03163b2c1bcc35f1d8235342f3810d0a6e108c16a81bf013d0dd61be8eca86e70cbc058873901ea3b7c04b905c855b0ab45e5823c86e30bd43c391bb046e0a2c80184c9059107ae152838703d61fca1b3c0092052049a0c4c18906cd0dbe29985370c8e12ec158406b848a08f411582350152049c10782270e3633844ba897d12c634fc0358a3682a31c4c03080530a6605443f9436d854a0da61c383d4823b0bd41af86350fee17dc30082b1060a0da40868237070e311c25d85371c9637bc1a58b0c81ff3e6462c82f506da047462388010ffe32342fb82b10512059c3db80fe823b3e6408e880083df10847a3411d98b20bd47cc85f70c020ac4182811d03de03fc7cc87b723ad03fe07f8e0b16d107be17a91eb2441047617a87f3060a0ac47cc836f24421c2416782cd0daa04740a281210abe003429b81e708d611d481e81ef0cf50dbe2428f9923ae1edc83980ff10fe2da21b6c2f51f321fdc11b83690bee20021b4c7ed0fe209bc1588305183249421b2c5b905ea17ec2e38df886c7206473d807c843f12f4192421d843a087c35b804686c33fe403841eb85e607ac765824b0606083a1aec82912a10d5e2fb82b086a31ec4093434d8372311a172c4c50a390aa67778cdc84ef0b9415840698c0e18143fd876d04b209dc03482a8868f0a2415843458e323f121a1c12300e50d0611b87f0824b26844b1812485b326545d9404d8a9e15d4026822285670b94328429185b2326a0a7c25d056605d2054c0b701521b9c1488d85029d02a605481fc867b168c6ee863a86771ecc06e43398752062a17bc227048a090411182791cce13fc19442ab85ee0aaa19bc7b501b90cd63dd822485cf121415842ab85d201820d7c35b206206ba142c077035e02020cdc7ef0fda0ba462340a98bc6053c148809318b602a20a0c177026102a61488093046a050406e814f0dce08f40a480a905ea1fcc1af819b03160e7c1338127187a268445d82870a6e14cc0a38073021a0a12143c0dd047a062c1cf8149046a049c61e89a111760d7c0fa81db0a5e0a1c18284ed0a9217dc2a780dd073e08d40938c3d135221f41228223018606443ab82270b16083c0c78e4307c63224188829b09f2092c35b878c850f062c1af810d0695099e06e823d03160e7c17a87f306be052412281b303ea099c182810d0f6e088c64689a111760a12133c4ed07ea037411e818b073e052412282e7044632344d4887d04ce02c4152426786be08f41078e430f72077a0fac2b11a3e01ca0edccd31982464418241b381ba08f417a87f306be052429b8533028e062c1cf81b30f7208ca0a3ccd3097639c48998305240211c40a38cee83670bd4039813b021a3f84400419b85ea326c3d28212832308d4093800903ea0dd2084c58b18f902a60a482910126050412286e70366042405480dd0bf608f41d288051342234c0d0819b031502a60848291012606cc0c58245028203740a486e7015206440cdc5b919360a920c8c2350bf61ff44d088d30912168a054c109012606cc0c58245028203742fd8149047a0a4411a86f50de61ba412086e703b6049c6b289a31342269c4d48d1111a634fc43e819107a202a480a819b012a142449385ab042902a60c68187015107263dd822283371a0c22f8668832308f412085b90b821fcc64d81c903220d7c10988dd04360e9c0c3819b07c6099c15541db852206cc0c58245028203740a482350dea1bcc37381db050e091406e85fb02922014186c9a105fb234c0d041db8bf608f412085b90b821fcc64d819106be086c1d38187100a076c4834109846a1b1c0a080dd0e5e00243968291012606cc0c586f50de60424143c7b90519042612280dd0bf605243738801134226a4469887d021230e464d42818f6e088a084c23d0482084c08481db84261ee414341098bf604240c8821b033633d42d141b3848a050406e823d03b606ca118c349069a0ebc17e41db8002050406e823d073e09142fd8149048208d437986f5066a20144d1896311a622ec148814f0dce1b4c2d1822f046216e42e081db0b521fcc0c8840502260d1c10d82a50502133c7608227061a04f219ac8d30bf61cb439786c7066a17040c8821b022616a219ac72d0e5e1b1c2d38113022202a217ec11304350a0637986f503220d241a586c9045e08c408983290436105c219840a836726840b24141829e0a4442285e30282024a002c14f2082296c2fc81f313362e4c5c88a9f087e1bbc37684410009053e11a822b0dd207f2053c24d0365000e2b6883f0a0a1a9c001871f014d001e37786ed031a001c0c8814e82e7) (ReplayFast.packedGroup 6 0x211c06e85df083a088c13280c50eea39fc29b86471ce20ac2063c03f0456002407a8233047a08dc06380c900a617a43f4809704960a8c1538cc90f6206d412f8127068a186a064c0b1048a08ac731822301923b040718227006a14dc3d88415024e270472f864a819346ec3f9922100b602c40518cc9038a004c80d40c7807e002407a8237006a09141158233047a083c06385b901d5031e01f800901ea08dc119823d0116062c3d9820f0446095c04d9242813b488405985330f660892045c37d1936021c91087090e0e06740d280b304aa055c1f481bf023e157c29b87b30842089201fc00901ea1b14119823d005a041c81b8701048a0374146803f016202742dc82f500a617a43f48097011617ec12589a31342345446980c703160a3c39c8fc504be09ea063c23f057e263c08681e11fb1027605882450466326c90087f31cc6062c071835f0446026c542810f134626844d389a90192345464988bb1a7e21f41708d4d06920f841ef81ab031a094c17b815a807f40dc14680dd0012041c1228701046608f4016820f013a00fa03fc701019e03d43f480530a2a09ec0a9824e807f08cc64d92010fe6062c1af8e4311fe23f445d8c490696022c086828900e50026119802d046a02a400480dd006a40dc01f85df1fe63d640178847121e17d41af8ec1095a13242628067016222fa033c23d073209041078ea50aea160c111822717e2238c00083cb1176258c368843500ce0d2a01fc00901ba40dc11580a9046a07f4119823d005a091406385b900a60e3406880e10162065c12582a3054e035422d858b199214d40da84150cc6255464388cd10fa25d41028ccb186a061401f84fd00fd0356115824b054e0a8c01a822719be25f469f82a881a3031c2dc82450012037481b822b006a08cc11e80eb041d031e00480dd206e02a411a85f5018e02c406880e306660182068d03f0446091481b822b044e34d41a840c78012037481b85f5048a08ac01a8233047a083c0c780c70446026c1de862f1272141444f822701ce02841998061084a14da063c33b001302a411a8233047a0e8c00480f9018d00266528233047a0914004809d8b720bd404585fb0619002611e8233048a00241118591041e3fdc04e870d192a1f9c8dd80cd81623d1429b8f13002623940e291aa813b08d411e8233048a00241118cf9134222ec4d18c931a2a164410780b101360e8c3fb81fd048200b464d92010fe6062c25680e306be31bc11382791a9a0d240c88e67035608b41948266801308f411983a3015208d43db8009018d026649e8fd8809b325411b402d809a00b406a4063844a14ca016c09d0bce033402e806305e61fd4058802d085e40fc08481bf0a6e12ec21180d1013e0534081820b05e21ed46e883cd026202641584109809a2f44189816c81c7109476a40cd8f0e0134066831517a10336066804c81ab2f4418a80cd8f2e2a7a04ec04d00c60bcc760842f05a60b440598061038604ca044c0b31929013603187b5009a0524035cca5053d013603182f301aa02ec02687f5016210bc1358ec100a6398c111806b01120bc43dc87b5072e45f4084812701ba0914655822680d701340588063085e1fd413580531cc6088c1c78ec1005a038406a80bb05b60b1c0fc91bb037e0c6429b88ed0846228c048809f019a056409880350139013611e806305e6083c188824b03be0134760806101660b4a026c2f300c608f410783110496077c029804d05a60a4429b853306fa13240c5813d1fe60cd2026c05d05e6018c11e820f0622092c0ef805301c60b440df8163009a0a543f9805d192a1ed41a0404d80c608f410783110496077c0299221046a1ee409381fd05e6089c3418117192a05143f8806b01ba08dc02681b2828b018c10787b9024e07f41138683031604f4035c0351eb201aa08bc063047a0c4408b824a81c7018c107837d0316051407184250f6a04f20a2c37d03160174031823d0f72049c3738cbb17d208ac11a871b0f6a0374072c39f018d038e1be818b01be0d7c02e82f300c608f41078311049603543dc81df00a6038c07287b501ba04f41cf82bb04460a54122809b191a269c4d48d3f10fa18fc1f184f9053613343f682370d6e08743c681e903ca13bc03884970ead04f611e80dd073e04f41398222827b0374113806301aa1ee409380e503ae027206ac23d00c6057c09e824b0622083c3fa80b1085e162c1358ec100a6035209ec15f03fa08f403182f303be014c8dd87b501ba1ee43dd8291044602cc14a806104ae051415682370e1604f43f9869305120a1a156c7f118320df40fa429185a614dc2128ec082bf018c3da806302be0722139c7bb00c507c6142812e83bf0e34924415f81ba08f403182f30a7602740a282790f0e0a620a2c6610eea0e5c1cf818b06fa0d6416982d1028a054c3dc92210011027606e853b03fa08f417982f5013a02cc058820f0622092c0af8ca5045606cc0c581f5073e121443f823524420a2476041b381660bd41be920505221fc41b08061097e108c32182b082bf02c417a8225051639c40fa8073240a157c64d409d85ea14ec06e822703fa0bcc16985330a6e0df47608e71099201cc15887ed02ee191c11b8143048a1b740d9819080c70bcc0ef80b1055a3f7c197878706ea07c40cb80530a6e39c409c837f047a)))) (q (q (ReplayFast.packedGroup 6 0x1d2c08c409d8f2e0b2a02dc0e900a6177c06b814f02a601c413d86ab044219e433b81790825015e14180c703b9006600c805700b600643f98701053a002401680571eb240fc13c87c51302231c01a87b1015a018e3cb805d967e2d944e08b9080b73d6404e405780321fcc38092210166017407a823700b60b5c169831d00ae251202dc0190fe603d438082370f0e4884059841d00b60174004802d019214cc29b8fc10c9a191c738840d02ae0ac40768063040503b614e82990f8a2604624813500ee092437287190f2e4592031c19d07d2093c1048217037a19ea00cc0190f6a00643d980190fe640dc7ac8009005a018c058828b099230a2031c29d04f21f144c588ad00c602843cb812881c717ec8b8408d84fa02344d18c7701c61f12046ce5d1c1e1ff2044c0f70211006600c87bb0fe61fc400c842f011a018c0448236811b0a0c004802d003210bc14c8ca5053a1f144c08c4901da0234084cb2f164a2714598408d803203b4004802d085e0a64652829d0f8a260462489890e76023407bc10916d22dac07b8b0c8213182c4608e5d226a271458c408d8fe632942fa86e702121ee40b38f1116d22dac5b3808d157103b6004802d085e0a643f98ca5053a1f144c08c491306258c2fa86e70fe203b408b8f130a6e190c0fa8071060a12fc7b080790949045e08b82b100e605dc53e4117890a1ee40b391d70d9a44d2076c7f3194a17d43f880ed1e26190c1588c1f1e7a1ee41cb91d681db1fcc65285f50fe2004c6c380ed064e0d4c13182b10c8e157a076c2ff04ed031e14e87c51302312408b80ec8033031c00c81dd001200b43f98ca50bea1e1c141829d05321f144c08c4917de03b47e985f7022e0ac460f811a823b11bc58c411b81da250c08d8e0b24ae2bf208dcaa50eba2bfa08bc60b1fa503b65b48af316d60e8c70540cd98b223045b140c780321fcc3f88237192a02cc031870d019900660048019018e0faa071c797153e15cc59f40c7801240fc2ba852f083a02cc02780470fe606e47898151002609b413487b704f6080411081cd03ee0abc03d80770bee0b947f540c184c202b448b8c590bf6268c4d089a7052622a468a88d31a7e006c3cb81a1153e2cfc57c81d9162616f427d8d0101820f841f283af04ea086a01dc261009a26046248283122e31643a5844c8033002481f8261005a1fc43f9823700323254385870d1ce210a400987b7015a0fac01d8917009a2604624917118b20d5a026c80b0f8900ee8cf8343021a17ec4d989a111a600042d440378bee0b9a00cc5370a5e02cc2ba804c801300b411e8009003203d401d835f06fa3b043f487e7006e1ed476080f50fd200fc10782bb04460df40c5838f071a0d7c06e8095052a091204ac39f2292323201fc0b101c500de3da80f501ba025408387bb006e1fd40588587007e14c201bc2230456089c10787b9024e00dc14481f506dd02560c580dd073e09143dd8223191a26a443e8e43041e1fd4058806f8a6e00fe7388d028077006401d803f0bbe160c2f09220807f00243da8009085e083c11e8245031e006407a80dd046e1c043f985b905ea17ec3dd825700dd00ee0048019047a00b401d803f0bbe1fcc91087090e0e02cc16b82d3063a071402bc0131f8100fe07a87b5046d00ee113842f041e041c81b8701048a098406e87f3031e16e417a80530bf6492431d824b1296251c01d88a9189203b40b288010142062c1cb882e803300243da823d0152015c2ef82450012014c1c6801904564924151824b054e0bd411a80dd0bf635d200cc0570bbe091411e800900a60e34217820f031e08d417a85b9206e03742fd809508b600fc11182570c2618ec19e894b128e122c2448c931892357c17785e500310256122826100df18ec17e894880af0254004823d018e01bc1c6838f052a08f40048095018e01bc0fe837d0316089c3dd87b5044608f406e80f900ae268c68887b906cd03960df914a80df3d6406e80f9015208d403780e5031501be0fe8f5901ba03e411a822b0bea04241258f9500de25d41cb8963244a3cf2084cf59063a077c8a581bf05a60d848cf8285025e06ca063cca5012b08d40048245012a02c42178e631d8207f4111809b01c6089c063822b053a1ed4075c35d01b9031e0fe8245001240dc06e87b90321025604a820f048a002411e802d018e0df419b818b06be08ac07c839f1c8623fc47e88bb1892330c2fd811c818f00243da8341012b083c122823d005a40dc06e80c7012a0d7c1be8ec103160aec1cf8e432516088a04ac0c703fa116c81b80dd0eb2091411e820f031e08d400482410fe61c3464a870b026e02cc16b82d3063a092c0e288f70026079c111809b04ae02540c58f2105f61df407540959cba268c4d289a7192606dc69f84b50c7e17fc04a40eb864e0d6c79e8123072e0c941848c0b0235031e11a903701ba091411e820f031e00b4063835f06fa3b040c5870b073e390c91888fd024e31240b28266818f00fc11287f306aa325201fc7bb0013031c3c38009018e177c01f858302de0324073c38d071e0a52064d22101660b5c16981bf04a900fe107800901ea031c423828d01ba177c01f8233044e0324059922117d20df476080df01a2088c13280c50eea035614481f481a315d429781631ce21b743db83c11512067c0dd40c9844e) (q (ReplayFast.packedGroup 6 0x40dc006809d0fe614dc212803b0e25020600987b300261ed40098f59001240dc01687b1014200f612b81f32211004e0068009002602c421780150146332447b803d0b720bd403c80810f6e0a0c03687971ac102061f58099019901e61cb8f3d122d00f600991bb0019004e009803d00a601e43dd803a80f300f402982f50b7200340098015001201e492480c704ae00043cb8b8320e6076419e403d8026003464e803c80f73c443fe85fb16c500f60068013002a00f403d8009005a0bec822808105a60c743dc804f015a0fac3cb8981019220d46ac40818a6614dc23582d705a60954104867b040501ee00a8340807b00340098015001200b43f887f3007a14cc29b82370ef61dc4210846b05ae01040918121037e06b433d804f07d61e5c4c08b93227642fc5c8404180e6334c18240158bbe160c299401380261eec0068015002601ec2dc82f50102002404482830f6e010404cc9a111a61e5c0d085fb1705022629682f50576035c0a9827b00e21adc22482bd0a220c842094081801a02cc15d806100120a0c05685fb025901ee00a80b30079013e03687c5008b1e5c15a404181c644dc5c340158166003400982bb00c215dc2ef816f002a01043dd804f0012177c1f587b7122e059c0008797172622ac3c8404184762614040832c802b177c73282bb00c215dc1718019002a261415880d903323302009c00d001200b4009825700f602242dc82f500a6179c29685292492011404c80c7008202f43e2867d0f2e07742418b8320e62c4c27c847c817b095c4c0898b1892231c69f808701721aa422c8d5e80830024009800d011216e417a807b00a6492406382570bce14b42948045013200b406b8071017a1f1433e804100d902f64c189811316234c6248d3f017a02e2063cb8f166e2e6c5558acb0192221a05ec0cd0c1636c205ccb6301920ada04cc4e50f7207ea044c0b3002600f601e8340810f45c4066916d04b501ee00980798012017e3cb8283153e02e45b24041889607bc288832080270034004802d0bbe160c0b78013003203c40208ca501ca0a8c023c7c5130231240448282808300340598295008200342ef858302de070413d802d001203c400980190fe6070448b86e704c6248c0f987c5130626046438c4917de231c00e91d701de2cdc5b88b0505b22c7c3048390803307d40ed852e802700342ef858302de02cc0098295002b08ec4c28081064e47d4196850f0565004e01680090bbe22cc006858302de02cc14a801300be070411d8985010205d4196807b094a433415881f30bee03c41f587c51896237a006c009005a00640069037053a177c02980470f6609e43e2898b1a7e26045f780b1032e10bc17a85b90f6200547ed912713c63bbc6c940158032014c006801500c7021c2cb899c808f00343da80c7001a1ed43d98046801b006402980150e1203d42f385e905ea177c004802d046e0034058842f032e0cfc0088063207239c46818cc880c7245c13c87c500b7260462480628023362411f82bf010207b4097830f0131003600a8019001a00443dd8019001a0272008c0530e12177c11285351ce21de468182d6801b005400c800d0f76006400a800d00a61c240678071080a177c13080f5046e0bd42dc8009005a01fc3db8917009a26044c58c4917de22b469f801b002203b462c834f0c75004648b8b8f153a2bdc5888297170a138405e400d80a617a407a85df046e1c240678071001a01e421382610eb21b1417a85b9001200b402d80c900221ee402684571306104c46984850b4500462ef82f50612014c2f480f5046e00340d3807f01b60f24008817e801b24f46d18fc5093a08e4006405b84c22e3c59e8b2916c62a745c186991faa182c3098981118e3d8c16f4015802a1ecc00c8015206e016c0588053032e10bc2f385df0a460a742f482f50b72002401682790f8a26244c0898b18262fbc4638d3f015a03a43d8820d224e278c7768fda81d30afc4178f7d078a0f1c4078811025e087c27b84312082417a02dc0150f6a016c063c019013b00ec029405b802a1ecc00a87b5008f00240168019206e0a742ef82610f8a262c69f898117de011c17a85b900b6047407981cb0bf2040412d405ba06e17a402982f501ae3c040a980710f6209ec10081f7044209741ad8f3d078e04ba00ac0190bce17a402982f50bbe16e4004802d002a02c42178197067e016c81c8429013a02b406381dd0e8e1e5c59f40c7922e26046248c59050502761f481f1057d016e19f82790f8a260c4c088d31892016c48b8063819a0faa02dc2bf105e04341cb80cd171e03242d2405790022e3a00ac0190bbe014c00a924905ea1eec016826100120cfc3e28981118e262460987b900c6031a00ac01900a60054296803a802b0064029801500770b5c0e08056802b00b400480190bbe0bd400a805b0f6e00ea02dc019005a00242ef82f504c20274074804700a616e40a7815300b6068c02681b11302042c62480ad01da26cc59b8571155503b62fd83ea813b0a7414187c51312260439d8c491fa617ec2e8830b15ee06543ff40158032179c02980150a5a10a4009805785ae070c1274015805a002400c85b90bbe0bd400a826100ae089402385350142016c04e401584c201344c489811316304c4638d3f018e032400a82b6819317e42fd8b70818f) (ReplayFast.packedGroup 6 0x17e44e18b1915d62c2407d8172800700ec81f905f007e0a7481f82790f8a263443e83e1131634fc4c088c713121cec63b8035095a02b42fc9041030e1e5c4ee8b3f172a2e4c21b80070005004e0ee800d1d82179c008803f01620df400b87f500261c1c0374013805a00240068ec10bce004401f903f002609e400b803d1302231c624831f06fa005402d83970036032400e8b711cba2c3200ec0c902c202ec17887b9039a038c02e8ba5004a2d2a00dcb8f073e2c4200ac011002e0c7c3fa8013001a3b042f3903f007e02c41c7837d06e2005429b870b028e0104158814d1ef6030c687810305e2082c0244017801a3b042f38011007e002481f801304f20df40168917002e03d411b801b00b601343e28373067d006e38385e705120ac40398177127a1b7200bc00d06fa245c76085e7002200fc004903f002609e4058802d002e0a0c06689a31342324c63b88bb0f8a0cfc3cb833117062d9457c8b1302c202ec1bc4017801a3b042f38011007e002481f801304f202c4256837d06be00b41b880150a6e1c2c0a380410846130415881770bee11540a18017009a1f1433e833f0f1a1a6c1038a72802f245c4c08c4900ae28bc4f98b05004e2c7a009c787002300443da8013001a3b0400b82bb06fa0d7c004802d03ba1e5c1418a9f17062d9404a8b12802f00443dd801304c200440068ec10bce12b41be835f001200b411281630352005401e89811892231c02186c5002e2c8459b8a9316522c1c592825b019a0eac52d8c691cce00a200bc981118e31244c188d304c2007400d804700f60e7c00b84df1abe2c32021c9811892017c0218b3680bf26044638c490352098400e801b0086011e58f8b4b16e22e3c1cd85f92082296c73384370051010e3dc8086807b1ee4026401d93022634624887d0036033481683e0802b179c00c80d50a65004e006838f071a0a54652800d06fa002400a87490025006e54c8a9104862aaa00bc3a7074a0e7c10d8b0d11aa236c05f8016802b1eec0084013801a3b0414e8011095a0d7c004802d05321f144c0898b131a3124456887d0036004c00a803d0086007459b88c1164900761ef801d07c1010e3e2898118921384141403d95322304555401d8306062200acbb311822daa009c0150f72475c14140118026004481b800d1d820df4004802d003a0aec01a80ad0f2e2d942fc80a4803b00d41af87b30039007e23b8b18803b098414e87c5131a21f44c088c717de03cc00f801d00771e5c0e3401f83a22bb200ec3e10f2e0762009c011206e00d40068ec10bce12b41c7837d06be00240168847006203d437384c501ce243c752814b053a153c2ba87c5130626244c08c871176258c6098bef003a047400983990f620832009c3490696495c116822f022604440f1817d042a1c7c3664011801a3b040048013007a004c006837d001200b4008803b05050046009801101ea08dc0068ec10bce0e3c14482b100e605dc0554013801a0e3c1c68295001a004400a81071d821c1c2f384ad071e0df4004802d053a004c20e80df01a1004e48b82990f8a260c4c0898b117631245f788ad023a006c00f8b371556004c582401f8ffe138446087190e522c945868bfb045208c200acec10bce0df414481f5002900460068ec10012004400f803d8576017a01dc0c103b9007e0168009001a0df4760801100be12b41af87b710160984026898b115a006c4c6887d130231244c188bb122e02b400f8b4b166e064c555401f8ffe279c8f783df07c2063400f4019803214ca008c00d01ce32940084013963e2fc45b84011801a0df448b8ec10bce0d7c004802d053a004400985750a5e1304141808d23ae17dc4d4865110fa06041f081dc80270a7414c87c5130231243cb805480231edc0068ec10bce0a741be891706be002401682990f8a26044c68bef10fa004400a801903ea0ab406f80130c8e0bac160830500e20b8486081cd00ee029a00ac5e70a6e0dbc264900280273b042f3837d01be00640fa82ad0c8e0bac18280712182248c03b824c80230a6414e8046801b0024016800d00260054058842f0b160b5c0518011206e3d6401d85b900a6070429a87b108421ecc151803501961f144c1898111a62fbc46380631b26278c52d80bb013e04344db4011802a0034051801301620b5c47b858b085e03d4004802d00f200ec2ef82f500a617a42f387e5046e070429a8011084225a4036803d01a6027c0a081310a9a05ac082403d81961f144c08c4917de03344c8403b801a46ec00ac03b0f6a00b400480150bbe004c01d87b900a64924027898b1a7e2604624898311a603d417a85b9046e1eec05c80c70c1601ec2d18719090a3b7a01dc01500a600ec00a85df001200b40508043206e1ec43d9803c8087004c00a80f505ea177c2dc8009046e01fc48b879717062e6c04c8c58802b00543da80151eb2004c3f98701001200b404587b30542052c3d881f30f2e1f1454f8b65038e3d944c040158026488405987f30e0203d40068015046d004e0068009005a004c01a90371eb20204058842f0b16010c66481b5011216e40298251038214d421080910f6602b415180cb0f8a1e5c4c18989131a27745958b9316ca2be45ca8abf0422234c465887d136e17e40ff8e1d0b46073c05a4089816200fc61487f28103004c3da80810026))) (q (ReplayFast.packedGroup 6 0x14ec30087fd1346324c68881d51ce610fc39880b707aa00dc12b820f0052236a004c57f0005001e00188570039000605b800118b6000a000c005001a0cdc00680050036049c0fe8007044608ac0018723016e002411a8001054a20dc1c382ed249201d44b28967037e014c68889a502c640a43a882270b060912004c0b7000a006c3fb81fd000e000c00a801700121c1c03a82a480130bd400187f3188e0a240048425099a139c6414017800e001400180b706d6026c6e58819003608ac093800d0646088c2e289a111a60a940d083871b5e1e62006c005001a0374152800f800a000c1c3800e801b0014115801b024e005c11a81fd000e088c05b800d004a0912006c005045608cc0018859001a177c3058c990316008c0aa4017800a000c00b806501b9005e003800503fa006c00a81270456000c39180b7002e00cc1524017800e000c1b5809b1b9620643fb82330446095c10780c50cc20bd400b802d03160be41094015800a049c111822b0006089c01c8093002a091404d841a80371ee400280030036008406e401b800a07f400d801f046a09140038223045600963a880239342258c0008836803f007c00282330036000c3d880dd00fa02dc1b68245000e088c0018257041e031401182f5002e07ac087818a8047001c11186610eea1c641cb83a9004a062a00fc005000e006c04d824503fa08ac001829d044e007c11a80eb004300ac152401f804202dc00f82a48043006c3d8807d000a03741138233048a083c05b82a5000a08ac00181d300b20ce41b2401b80360a92003c007054a0084001401d83361c3464a82ab1965001e00182a5000a0e1c007800700fa037400e80a9046a03e405b802303e6009c018c00503fa091411582270062338409d8975090a258c41b4023816e001400e8235000e091400182a5070e003c06e8023004e00c60fe822b044e0a741ae4023848a000c2fd82f503a500761528003016e1edc0138038800f02dc2ba801c800b000c00282a512e2160405b80310006001415285f30432001c179831b0f623a243cb8b8317222be44cd8abf1076008c027403180060014152824718660cac018812b00c100c60018005054a25c41958384800f000c619897104320b12002c2831d12000c1528387000e001421780b6800b00ec003801100fa00141518797056a2a7c5c98abf062e1f144c08c490061001601d800700060a9418d8f0d070e004403e92490f2e27745c182b513ca2e4c3dc81f30f7641cc5b28cfb134626844d289a7016e00046498d1112c61cec69f807506c2014c3668005006a0bac0fa403b800e0a94008807d00761e5c15a8a9f007a0a8c55f87b90f760c5c5c890730f8a1c8c909403d854a001c0018f0d070e492405b80b300a6488201dc003070e001c2178bba806f000c1c380b305ea488201ac00306460ddc1d888fb19a2048c1fc923f00c20a6c1748e5a806333ec3dd9072800f001c15280b7005f0da4001401f8006372c01c809703a5001e744801f000e36ac151801100fa1e5c57c82b516261f141d489810d0e31245c889f51455007e7448bcd003e001c6d582a3002201f43cb8b93056a2afc3e289891302304c6248ff519f627d45c8401f803e02da00bc2f5002d007e00180590549001e00380b6802f000c1bb87f324420d0c16786d902d23be2003c011008a001c17a8017005a0a92003c007002e0a94008801f005a16e404c402d8006009c0e98202803f000c013801100fa01ec06687fb003e45ca013c003057601d2003c01100fa000c1bb82a50656016473682b9027e30bc0298007035e0a140388daf03a604bc0f9816705621e5c2fb8af9153e0c1c047402580060ddc6da817b24423be41ac808503de047a00bc2a50006005c01c801f870e0cac0e9915500a5005e152829d002201f474480170f2e43643e24017853a07e4008807d00060f4c4c189891302258c39d8c49003e28ec02a802501fe17ec0348de905ea005a012c2c31621007e4c08c4913121cec001832b070e01f473682b9027e014c0d7828502e201c46d7827103a604bc3738167002602ba00ec5df0006216473d834d0fd9006e00188591085005e67d8037106d00561c48002802733ec70585f7072e0ac45f68c1a802302dc152804b0005003600188590bbe32641b5819b1cf609bc60d8c4703ea23d2005c5f700130ba41a34003800602da003cc1b04e1000e15280030f6a001a001c0030272177c40c80f5005a001c01a90371eb200bc3c38031059215941af890f0dce1314256814b0012019c11a400983ba20f47444007800601ac09c400380261ed4004802d001a3b042f38011007e004c81b829d207e1e1c13c87c5131634fc4c088c717de262439d898311a600d407084ad06fa000c4e38b07164a2c845988b2904b62bb482085051c9e002c0ae843701060fbc13f825880070024016800d1d82179c008803f002640dc14e903f0f0e09e43e28989182626041be835f00061b1400a8bc3003e001c57983991619001e46380350bf2001c1cc89bf15de27040b940158012003476085e7002240fc82f802d001a0d7c0048ec10bce004401f8013206e0a7481f878704f21f144c6887d06fa000c3838981118e00d40569041002a37ac01a903f04f21f144c088c70bf202c41458e711a061ec4539842a802b1ec483f4007806a) (q (ReplayFast.packedGroup 3 0x374017820f0002026c2fd800b027600dc17a9201059a079a000c2a5016e003c001800718b6001406e807d00b2062c00682331456268c68a8001022a0ea4125830318120a02003c2a5016e003c0018387001a0004004800705ea0d8c002822b05461fcc11980a9046a037438e83d50062083c00a81250025005611a800104960bd40c5801900a215dc111400f8006316c0074009802a08d40fe824501ba17ec004822b00fa008c67d4015816e000c62d8004801b00243da800503fa091411580dd001a08d401187510391003600280dd054a00040018f0d00fa07f4151822b0f72049c39181c900060e1c12280010496) (ReplayFast.packedGroup 0 0xfd0022000c15280b7001e001c62d8005048a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2195390 : (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) p2195390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h58 h114 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3234 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z975,Z3945,Z975,Z975⟩,Z1638,Z2388⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z4010,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,Z2649⟩,⟨⟨Z570,Z3616,Z570,Z570⟩,⟨Z1382,Z4074,Z1382,Z1382⟩,Z2023,Z2781⟩,⟨⟨Z739,Z3858,Z739,Z739⟩,⟨Z1517,Z4139,Z1517,Z1517⟩,Z2257,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3268,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,Z3961,Z1000,Z1000⟩,Z1721,Z2420⟩,⟨⟨Z421,Z3415,Z421,Z421⟩,⟨Z1172,Z4026,Z1172,Z1172⟩,Z1895,Z2665⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,⟨Z1405,Z4090,Z1405,Z1405⟩,Z2062,Z2810⟩,⟨⟨Z787,Z3882,Z787,Z787⟩,⟨Z1540,Z4155,Z1540,Z1540⟩,Z2291,(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨⟨Z164,Z3284,Z164,Z164⟩,⟨Z1041,Z3977,Z1041,Z1041⟩,Z1763,Z2461⟩,⟨⟨Z480,Z3501,Z480,Z480⟩,⟨Z1212,Z4042,Z1212,Z1212⟩,(R u70 Z1944 70),(R Z2697 u114 114)⟩,⟨⟨(R u6 Z653 6),Z3739,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1423,Z4107,Z1423,Z1423⟩,(R (R Z2194 u41 41) u59 59),Z2837⟩,⟨⟨Z876,Z3910,Z876,Z876⟩,Z1572,Z2333,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3310,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z3993,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1805,(R u58 Z2561 58)⟩,⟨⟨Z527,Z3572,Z527,Z527⟩,⟨(R (R Z1344 u25 25) u59 59),Z4058,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3801,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1482,Z4123,Z1482,Z1482⟩,Z2232,Z2869⟩,⟨⟨Z919,Z3927,Z919,Z919⟩,Z1610,Z2368,(R u58 Z3175 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z3242 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z3949,Z979,Z979⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4014,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1866,Z2653⟩,⟨⟨Z578,Z3620,Z578,Z578⟩,⟨Z1386,Z4078,Z1386,Z1386⟩,Z2034,Z2788⟩,⟨⟨Z751,Z3862,Z751,Z751⟩,⟨Z1522,Z4143,Z1522,Z1522⟩,Z2263,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3272,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,(R Z3965 u114 114),Z1004,Z1004⟩,(R Z1742 u114 114),Z2429⟩,⟨⟨Z453,Z3434,Z453,Z453⟩,⟨Z1184,Z4030,Z1184,Z1184⟩,(R Z1903 u69 69),Z2679⟩,⟨⟨Z622,Z3690,Z622,Z622⟩,⟨Z1411,Z4094,Z1411,Z1411⟩,Z2156,Z2815⟩,⟨⟨Z792,Z3886,Z792,Z792⟩,⟨Z1547,Z4159,Z1547,Z1547⟩,(R (R Z2302 u41 41) u61 61),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z190,Z3294,Z190,Z190⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,Z2471⟩,⟨⟨Z490,Z3510,Z490,Z490⟩,⟨(R Z1290 u25 25),Z4046,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u70 Z1950 70),Z2710⟩,⟨⟨(R u70 Z668 70),Z3759,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4111,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u123 Z2202 123),Z2844⟩,⟨⟨(R Z896 u114 114),Z3914,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1582,Z2354,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z3997,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1825,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z551,Z3578,Z551,Z551⟩,⟨(R (R Z1348 u25 25) u59 59),Z4062,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z1994 71),Z2754⟩,⟨⟨Z709,Z3809,Z709,Z709⟩,⟨Z1493,Z4127,Z1493,Z1493⟩,Z2236,Z2881⟩,⟨⟨Z929,Z3932,Z929,Z929⟩,Z1617,Z2374,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z3953,Z984,Z984⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4018,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1880,Z2657⟩,⟨⟨Z590,Z3642,Z590,Z590⟩,⟨Z1392,Z4082,Z1392,Z1392⟩,Z2043,(R Z2801 u114 114)⟩,⟨⟨Z760,Z3868,Z760,Z760⟩,⟨Z1528,(R Z4147 u114 114),Z1528,Z1528⟩,Z2267,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3276,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,Z3969,Z1022,Z1022⟩,Z1746,Z2433⟩,⟨⟨Z463,Z3441,Z463,Z463⟩,⟨Z1191,Z4034,Z1191,Z1191⟩,(R u6 Z1912 6),Z2683⟩,⟨⟨(R Z630 u69 69),Z3718,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1415,Z4098,Z1415,Z1415⟩,(R Z2165 u105 105),Z2823⟩,⟨⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1561,Z4163,Z1561,Z1561⟩,(R Z2324 u105 105),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3302,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z3985,Z1057,Z1057⟩,Z1784,Z2483⟩,⟨⟨Z503,Z3522,Z503,Z503⟩,⟨(R (R Z1317 u89 89) u122 122),Z4050,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1962 7),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u70 Z676 70),Z3776,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1457,Z4115,Z1457,Z1457⟩,Z2224,Z2854⟩,⟨⟨Z902,Z3918,Z902,Z902⟩,Z1586,Z2359,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,(R Z4001 u114 114),Z1105,Z1105⟩,Z1836,(R u123 Z2625 123)⟩,⟨⟨Z555,Z3593,Z555,Z555⟩,⟨(R Z1369 u89 89),Z4066,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u71 Z2002 71),Z2758⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1508,Z4131,Z1508,Z1508⟩,Z2242,Z2887⟩,⟨⟨Z947,Z3936,Z947,Z947⟩,Z1625,Z2379,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3264,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z994,Z3957,Z994,Z994⟩,Z1705,Z2411⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z4022,Z1158,Z1158⟩,Z1886,Z2661⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1399,Z4086,Z1399,Z1399⟩,Z2054,Z2806⟩,⟨⟨Z777,Z3876,Z777,Z777⟩,⟨Z1535,(R Z4151 u114 114),Z1535,Z1535⟩,Z2274,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨Z141,Z3280,Z141,Z141⟩,⟨Z1034,Z3973,Z1034,Z1034⟩,Z1752,Z2456⟩,⟨⟨Z472,Z3465,Z472,Z472⟩,⟨Z1202,Z4038,Z1202,Z1202⟩,(R u70 Z1935 70),Z2693⟩,⟨⟨(R u6 Z635 6),Z3724,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1419,Z4102,Z1419,Z1419⟩,(R Z2169 u122 122),Z2833⟩,⟨⟨Z860,Z3906,Z860,Z860⟩,⟨Z1565,Z4167,Z1565,Z1565⟩,Z2329,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3306,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1073 6),Z3989,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,Z2487⟩,⟨⟨Z521,Z3546,Z521,Z521⟩,⟨(R Z1321 u122 122),Z4054,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),Z2736⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,⟨(R (R Z1477 u89 89) u125 125),Z4119,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2228,Z2859⟩,⟨⟨Z909,Z3923,Z909,Z909⟩,Z1598,Z2363,Z3098⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4006,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1846,(R u123 Z2640 123)⟩,⟨⟨Z564,Z3603,Z564,Z564⟩,⟨Z1378,(R Z4070 u114 114),Z1378,Z1378⟩,Z2011,Z2765⟩,⟨⟨(R u71 Z729 71),Z3829,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1512,Z4135,Z1512,Z1512⟩,Z2252,Z2892⟩,⟨⟨Z951,Z3941,Z951,Z951⟩,Z1634,Z2383,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3235 u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,Z3946,Z976,Z976⟩,Z1639,Z2389⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1132,Z4011,Z1132,Z1132⟩,Z1851,Z2650⟩,⟨⟨Z574,Z3617,Z574,Z574⟩,⟨Z1383,Z4075,Z1383,Z1383⟩,Z2025,Z2782⟩,⟨⟨Z745,Z3859,Z745,Z745⟩,⟨Z1518,(R Z4140 u114 114),Z1518,Z1518⟩,Z2260,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3269,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,Z3962,Z1001,Z1001⟩,Z1724,Z2421⟩,⟨⟨Z447,Z3422,Z447,Z447⟩,⟨Z1174,Z4027,Z1174,Z1174⟩,(R Z1900 u69 69),Z2666⟩,⟨⟨Z616,Z3668,Z616,Z616⟩,⟨Z1406,Z4091,Z1406,Z1406⟩,Z2063,Z2811⟩,⟨⟨Z789,Z3883,Z789,Z789⟩,⟨Z1541,Z4156,Z1541,Z1541⟩,(R (R Z2297 u41 41) u61 61),(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨Z187,Z3291,Z187,Z187⟩,⟨Z1043,Z3978,Z1043,Z1043⟩,Z1768,Z2464⟩,⟨⟨Z481,Z3505,Z481,Z481⟩,⟨Z1213,Z4043,Z1213,Z1213⟩,(R u70 Z1946 70),(R Z2699 u114 114)⟩,⟨⟨(R u70 Z661 70),Z3749,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1426,Z4108,Z1426,Z1426⟩,(R Z2195 u59 59),Z2838⟩,⟨⟨Z882,Z3911,Z882,Z882⟩,Z1573,Z2340,(R u58 Z3068 58)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3313,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1093 70),Z3994,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1820,(R Z2564 u49 49)⟩,⟨⟨Z533,Z3574,Z533,Z533⟩,⟨(R (R Z1345 u25 25) u59 59),Z4059,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1988 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3803,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1483,Z4124,Z1483,Z1483⟩,Z2233,Z2872⟩,⟨⟨Z925,Z3928,Z925,Z925⟩,Z1611,Z2369,(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 Z3243 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z3950,Z980,Z980⟩,(R (R Z1661 u41 41) u49 49),Z2394⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4015,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,Z2654⟩,⟨⟨Z579,Z3625,Z579,Z579⟩,⟨Z1387,Z4079,Z1387,Z1387⟩,Z2038,Z2793⟩,⟨⟨Z752,Z3863,Z752,Z752⟩,⟨Z1523,Z4144,Z1523,Z1523⟩,Z2264,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3273,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1009,(R Z3966 u114 114),Z1009,Z1009⟩,(R Z1743 u114 114),Z2430⟩,⟨⟨Z457,Z3436,Z457,Z457⟩,⟨Z1186,Z4031,Z1186,Z1186⟩,(R Z1904 u69 69),Z2680⟩,⟨⟨Z625,Z3707,Z625,Z625⟩,⟨Z1412,(R Z4095 u114 114),Z1412,Z1412⟩,Z2158,Z2817⟩,⟨⟨(R u1 Z804 1),Z3896,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1549,Z4160,Z1549,Z1549⟩,Z2304,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3297,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1053 u69 69),Z3982,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,Z2473⟩,⟨⟨Z493,Z3512,Z493,Z493⟩,⟨Z1307,Z4047,Z1307,Z1307⟩,(R u70 Z1951 70),Z2716⟩,⟨⟨(R u70 Z670 70),Z3760,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4112,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u123 Z2206 123),Z2846⟩,⟨⟨(R Z897 u114 114),Z3915,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1583,Z2356,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z3998,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1827,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z552,Z3579,Z552,Z552⟩,⟨(R u123 Z1355 123),Z4063,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u71 Z1997 71),Z2755⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1494,Z4128,Z1494,Z1494⟩,Z2239,Z2883⟩,⟨⟨Z931,Z3933,Z931,Z931⟩,Z1618,Z2376,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 Z3255 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,Z3954,Z987,Z987⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4019,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1881,Z2658⟩,⟨⟨Z596,Z3644,Z596,Z596⟩,⟨Z1393,(R Z4083 u114 114),Z1393,Z1393⟩,Z2048,(R Z2802 u114 114)⟩,⟨⟨Z771,Z3873,Z771,Z771⟩,⟨Z1531,(R Z4148 u114 114),Z1531,Z1531⟩,Z2268,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3277,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1747,Z2434⟩,⟨⟨Z466,Z3443,Z466,Z466⟩,⟨Z1193,Z4035,Z1193,Z1193⟩,(R u6 Z1914 6),Z2690⟩,⟨⟨(R Z631 u69 69),Z3719,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1416,Z4099,Z1416,Z1416⟩,(R (R Z2166 u105 105) u122 122),Z2824⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3903,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1562,Z4164,Z1562,Z1562⟩,(R (R Z2325 u105 105) u125 125),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3303,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),Z3986,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2484⟩,⟨⟨Z504,Z3531,Z504,Z504⟩,⟨(R (R Z1318 u89 89) u122 122),Z4051,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1965 7),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u70 Z677 70),Z3778,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1462,(R Z4116 u114 114),Z1462,Z1462⟩,Z2225,Z2855⟩,⟨⟨Z903,Z3919,Z903,Z903⟩,Z1587,Z2360,Z3095⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),(R Z4002 u114 114),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1837,(R u123 Z2628 123)⟩,⟨⟨Z556,Z3595,Z556,Z556⟩,⟨Z1375,Z4067,Z1375,Z1375⟩,(R u71 Z2003 71),Z2759⟩,⟨⟨(R u71 Z723 71),Z3826,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1509,Z4132,Z1509,Z1509⟩,Z2243,Z2889⟩,⟨⟨Z948,Z3937,Z948,Z948⟩,Z1627,Z2380,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3265,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z996,Z3958,Z996,Z996⟩,Z1707,Z2412⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4023,Z1163,Z1163⟩,Z1889,Z2662⟩,⟨⟨Z609,Z3656,Z609,Z609⟩,⟨Z1402,Z4087,Z1402,Z1402⟩,Z2059,Z2807⟩,⟨⟨Z778,Z3879,Z778,Z778⟩,⟨Z1536,(R Z4152 u114 114),Z1536,Z1536⟩,Z2276,(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨⟨Z161,Z3281,Z161,Z161⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,Z1754,Z2458⟩,⟨⟨Z474,Z3467,Z474,Z474⟩,⟨Z1204,Z4039,Z1204,Z1204⟩,(R u70 Z1938 70),(R Z2694 u114 114)⟩,⟨⟨(R u6 Z641 6),Z3733,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1420,Z4103,Z1420,Z1420⟩,Z2170,Z2834⟩,⟨⟨Z866,Z3907,Z866,Z866⟩,Z1567,Z2330,(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3307,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1079,Z3990,Z1079,Z1079⟩,Z1799,(R u58 Z2552 58)⟩,⟨⟨Z524,Z3547,Z524,Z524⟩,⟨Z1322,Z4055,Z1322,Z1322⟩,(R u7 Z1973 7),Z2742⟩,⟨⟨(R u7 Z688 7),Z3789,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4120,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2229,Z2861⟩,⟨⟨Z911,Z3924,Z911,Z911⟩,Z1601,Z2365,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4007,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1847,(R Z2643 u113 113)⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,⟨Z1379,Z4071,Z1379,Z1379⟩,Z2016,Z2766⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1513,Z4136,Z1513,Z1513⟩,Z2253,Z2896⟩,⟨⟨Z954,Z3942,Z954,Z954⟩,Z1635,Z2385,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3236 u59 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,Z3947,Z977,Z977⟩,Z1640,Z2390⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3353,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z4012,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2651⟩,⟨⟨Z575,Z3618,Z575,Z575⟩,⟨Z1384,Z4076,Z1384,Z1384⟩,Z2028,Z2783⟩,⟨⟨Z746,Z3860,Z746,Z746⟩,⟨Z1519,Z4141,Z1519,Z1519⟩,Z2261,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3270,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,Z3963,Z1002,Z1002⟩,Z1730,Z2422⟩,⟨⟨Z450,Z3427,Z450,Z450⟩,⟨Z1178,Z4028,Z1178,Z1178⟩,(R Z1901 u69 69),Z2667⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,⟨Z1408,Z4092,Z1408,Z1408⟩,Z2117,Z2812⟩,⟨⟨Z790,Z3884,Z790,Z790⟩,⟨Z1543,Z4157,Z1543,Z1543⟩,(R (R Z2299 u41 41) u61 61),(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨⟨Z188,Z3292,Z188,Z188⟩,⟨Z1045,Z3979,Z1045,Z1045⟩,Z1769,Z2465⟩,⟨⟨Z484,Z3508,Z484,Z484⟩,⟨Z1214,Z4044,Z1214,Z1214⟩,(R u70 Z1947 70),Z2700⟩,⟨⟨(R u70 Z664 70),Z3756,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1428,Z4109,Z1428,Z1428⟩,(R (R Z2196 u41 41) u59 59),Z2839⟩,⟨⟨(R Z894 u114 114),Z3912,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1575,Z2341,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3314,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),Z3995,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1823,Z2594⟩,⟨⟨Z537,Z3575,Z537,Z537⟩,⟨(R (R Z1346 u25 25) u59 59),Z4060,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1991 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3805,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1484,(R Z4125 u114 114),Z1484,Z1484⟩,Z2234,Z2878⟩,⟨⟨Z926,Z3930,Z926,Z926⟩,Z1612,Z2371,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 Z3244 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,Z3951,Z981,Z981⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4016,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),Z2655⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,⟨Z1388,Z4080,Z1388,Z1388⟩,Z2040,Z2794⟩,⟨⟨Z755,Z3864,Z755,Z755⟩,⟨Z1525,Z4145,Z1525,Z1525⟩,Z2265,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3274,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1013,Z3967,Z1013,Z1013⟩,(R Z1744 u114 114),Z2431⟩,⟨⟨Z459,Z3437,Z459,Z459⟩,⟨Z1189,Z4032,Z1189,Z1189⟩,Z1905,Z2681⟩,⟨⟨(R Z627 u69 69),Z3708,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1413,Z4096,Z1413,Z1413⟩,Z2161,Z2820⟩,⟨⟨(R u65 Z821 65),Z3900,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1550,Z4161,Z1550,Z1550⟩,Z2306,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3300,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1054 u69 69),Z3983,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1777,Z2480⟩,⟨⟨Z495,Z3515,Z495,Z495⟩,⟨Z1309,Z4048,Z1309,Z1309⟩,Z1952,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u70 Z673 70),Z3762,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4113,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R Z2218 u105 105),Z2847⟩,⟨⟨Z898,Z3916,Z898,Z898⟩,Z1584,Z2357,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z3999,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1828,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z553,Z3581,Z553,Z553⟩,⟨Z1365,Z4064,Z1365,Z1365⟩,(R u71 Z1999 71),Z2756⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1506,Z4129,Z1506,Z1506⟩,Z2240,Z2884⟩,⟨⟨Z935,Z3934,Z935,Z935⟩,Z1620,Z2377,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 Z3256 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,Z3955,Z990,Z990⟩,Z1693,Z2409⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4020,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,Z2659⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,⟨Z1394,Z4084,Z1394,Z1394⟩,Z2049,(R Z2804 u114 114)⟩,⟨⟨Z772,Z3874,Z772,Z772⟩,⟨Z1533,(R Z4149 u114 114),Z1533,Z1533⟩,Z2269,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3278,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),Z3971,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,Z2435⟩,⟨⟨Z468,Z3445,Z468,Z468⟩,⟨Z1194,Z4036,Z1194,Z1194⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨(R Z632 u69 69),Z3721,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1417,Z4100,Z1417,Z1417⟩,(R (R Z2167 u105 105) u122 122),Z2829⟩,⟨⟨Z845,Z3904,Z845,Z845⟩,⟨Z1563,Z4165,Z1563,Z1563⟩,(R (R Z2327 u105 105) u125 125),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3304,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1065 6),Z3987,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1794,Z2485⟩,⟨⟨Z506,Z3543,Z506,Z506⟩,⟨(R (R Z1319 u89 89) u122 122),Z4052,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2729⟩,⟨⟨(R u70 Z679 70),Z3783,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1468,Z4117,Z1468,Z1468⟩,Z2226,Z2857⟩,⟨⟨Z905,Z3920,Z905,Z905⟩,Z1593,Z2361,Z3096⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4003,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1839,(R u123 Z2629 123)⟩,⟨⟨Z557,Z3596,Z557,Z557⟩,⟨Z1376,Z4068,Z1376,Z1376⟩,(R u71 Z2004 71),Z2760⟩,⟨⟨(R u71 Z726 71),Z3827,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1510,(R Z4133 u114 114),Z1510,Z1510⟩,Z2250,Z2890⟩,⟨⟨Z949,Z3938,Z949,Z949⟩,Z1628,Z2381,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3266,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z3959,Z998,Z998⟩,Z1715,Z2413⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1167,Z4024,Z1167,Z1167⟩,Z1890,Z2663⟩,⟨⟨Z610,Z3658,Z610,Z610⟩,⟨Z1403,Z4088,Z1403,Z1403⟩,Z2060,Z2808⟩,⟨⟨Z784,Z3880,Z784,Z784⟩,⟨Z1537,Z4153,Z1537,Z1537⟩,Z2278,(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨Z162,Z3282,Z162,Z162⟩,⟨Z1037,Z3975,Z1037,Z1037⟩,Z1757,Z2459⟩,⟨⟨Z477,Z3472,Z477,Z477⟩,⟨Z1207,Z4040,Z1207,Z1207⟩,(R u70 Z1940 70),(R Z2695 u114 114)⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1421,Z4105,Z1421,Z1421⟩,(R (R Z2191 u41 41) u59 59),Z2835⟩,⟨⟨Z872,Z3908,Z872,Z872⟩,Z1569,Z2331,(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3308,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),Z3991,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,(R u58 Z2556 58)⟩,⟨⟨Z525,Z3550,Z525,Z525⟩,⟨Z1328,(R Z4056 u114 114),Z1328,Z1328⟩,(R u7 Z1974 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3791,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4121,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2230,Z2863⟩,⟨⟨Z913,(R Z3925 u114 114),Z913,Z913⟩,Z1604,Z2366,Z3158⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3339,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z4008,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,Z2647⟩,⟨⟨Z567,Z3614,Z567,Z567⟩,⟨Z1380,Z4072,Z1380,Z1380⟩,Z2019,Z2778⟩,⟨⟨(R u71 Z732 71),Z3831,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1514,Z4137,Z1514,Z1514⟩,Z2254,Z2899⟩,⟨⟨Z961,Z3943,Z961,Z961⟩,Z1636,Z2386,(R (R Z3232 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3237 u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z3948,Z978,Z978⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),Z4013,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,Z2652⟩,⟨⟨Z577,Z3619,Z577,Z577⟩,⟨Z1385,Z4077,Z1385,Z1385⟩,Z2033,Z2787⟩,⟨⟨Z749,Z3861,Z749,Z749⟩,⟨Z1520,Z4142,Z1520,Z1520⟩,Z2262,Z2905⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3271,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1003,Z3964,Z1003,Z1003⟩,Z1741,Z2424⟩,⟨⟨Z451,Z3432,Z451,Z451⟩,⟨Z1181,Z4029,Z1181,Z1181⟩,(R Z1902 u69 69),Z2678⟩,⟨⟨Z619,Z3689,Z619,Z619⟩,⟨Z1410,Z4093,Z1410,Z1410⟩,(R Z2139 u41 41),Z2813⟩,⟨⟨Z791,Z3885,Z791,Z791⟩,⟨Z1544,Z4158,Z1544,Z1544⟩,(R Z2300 u61 61),(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨⟨Z189,Z3293,Z189,Z189⟩,⟨Z1048,Z3980,Z1048,Z1048⟩,Z1773,Z2467⟩,⟨⟨Z487,Z3509,Z487,Z487⟩,⟨Z1269,Z4045,Z1269,Z1269⟩,(R u70 Z1949 70),Z2703⟩,⟨⟨(R u70 Z667 70),Z3758,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1436,Z4110,Z1436,Z1436⟩,Z2201,Z2843⟩,⟨⟨(R Z895 u114 114),Z3913,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1576,Z2342,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3315,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),Z3996,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1824,Z2601⟩,⟨⟨Z550,Z3577,Z550,Z550⟩,⟨(R Z1347 u59 59),Z4061,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨(R u7 Z703 7),Z3806,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1485,Z4126,Z1485,Z1485⟩,Z2235,Z2880⟩,⟨⟨Z928,Z3931,Z928,Z928⟩,Z1613,Z2372,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z3952,Z982,Z982⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4017,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),Z2656⟩,⟨⟨Z584,Z3641,Z584,Z584⟩,⟨Z1390,Z4081,Z1390,Z1390⟩,Z2042,(R Z2800 u114 114)⟩,⟨⟨Z758,Z3866,Z758,Z758⟩,⟨Z1526,Z4146,Z1526,Z1526⟩,Z2266,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3275,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,Z3968,Z1019,Z1019⟩,(R Z1745 u114 114),Z2432⟩,⟨⟨Z460,Z3439,Z460,Z460⟩,⟨Z1190,Z4033,Z1190,Z1190⟩,(R u6 Z1909 6),Z2682⟩,⟨⟨(R Z628 u69 69),Z3716,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1414,Z4097,Z1414,Z1414⟩,(R (R Z2164 u105 105) u122 122),Z2821⟩,⟨⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1553,Z4162,Z1553,Z1553⟩,(R (R Z2323 u105 105) u125 125),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3301,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1055 u69 69),Z3984,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1778,Z2482⟩,⟨⟨Z501,Z3517,Z501,Z501⟩,⟨Z1312,Z4049,Z1312,Z1312⟩,Z1958,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u70 Z674 70),Z3763,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1456,Z4114,Z1456,Z1456⟩,Z2223,Z2853⟩,⟨⟨Z900,Z3917,Z900,Z900⟩,Z1585,Z2358,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4000,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1829,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z554,Z3591,Z554,Z554⟩,⟨(R u123 Z1366 123),Z4065,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u71 Z2000 71),Z2757⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1507,Z4130,Z1507,Z1507⟩,Z2241,Z2885⟩,⟨⟨Z937,Z3935,Z937,Z937⟩,Z1621,Z2378,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3257,Z35,Z35⟩,⟨Z992,Z3956,Z992,Z992⟩,Z1696,Z2410⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3385,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1156 71),Z4021,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1884,Z2660⟩,⟨⟨(R Z601 u5 5),Z3652,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1395,Z4085,Z1395,Z1395⟩,Z2051,(R Z2805 u114 114)⟩,⟨⟨Z775,Z3875,Z775,Z775⟩,⟨Z1534,(R Z4150 u114 114),Z1534,Z1534⟩,Z2271,(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3279,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z3972,Z1032,Z1032⟩,Z1751,Z2446⟩,⟨⟨Z469,Z3446,Z469,Z469⟩,⟨Z1200,Z4037,Z1200,Z1200⟩,(R u6 Z1921 6),Z2692⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨Z1418,Z4101,Z1418,Z1418⟩,(R (R Z2168 u105 105) u122 122),Z2832⟩,⟨⟨Z858,Z3905,Z858,Z858⟩,⟨Z1564,Z4166,Z1564,Z1564⟩,(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3305,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),Z3988,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1797,Z2486⟩,⟨⟨Z507,Z3545,Z507,Z507⟩,⟨(R (R Z1320 u89 89) u122 122),Z4053,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2730⟩,⟨⟨Z682,Z3784,Z682,Z682⟩,⟨(R (R Z1476 u89 89) u125 125),Z4118,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2227,Z2858⟩,⟨⟨Z907,Z3922,Z907,Z907⟩,Z1595,Z2362,Z3097⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4004,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1841,(R u123 Z2638 123)⟩,⟨⟨Z563,Z3602,Z563,Z563⟩,⟨Z1377,Z4069,Z1377,Z1377⟩,Z2005,Z2764⟩,⟨⟨(R u71 Z727 71),Z3828,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1511,Z4134,Z1511,Z1511⟩,Z2251,Z2891⟩,⟨⟨Z950,Z3940,Z950,Z950⟩,Z1629,Z2382,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3267,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z999,Z3960,Z999,Z999⟩,Z1720,Z2419⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3405,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1168,(R Z4025 u114 114),Z1168,Z1168⟩,Z1892,Z2664⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,⟨Z1404,Z4089,Z1404,Z1404⟩,Z2061,Z2809⟩,⟨⟨Z786,Z3881,Z786,Z786⟩,⟨Z1538,Z4154,Z1538,Z1538⟩,Z2285,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨Z163,Z3283,Z163,Z163⟩,⟨Z1039,Z3976,Z1039,Z1039⟩,Z1760,Z2460⟩,⟨⟨Z478,Z3491,Z478,Z478⟩,⟨Z1210,(R Z4041 u114 114),Z1210,Z1210⟩,(R u70 Z1941 70),(R Z2696 u114 114)⟩,⟨⟨(R u6 Z648 6),Z3737,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1422,(R Z4106 u114 114),Z1422,Z1422⟩,(R (R Z2193 u41 41) u59 59),Z2836⟩,⟨⟨Z873,Z3909,Z873,Z873⟩,Z1571,Z2332,Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3309,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z3992,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1804,(R u58 Z2559 58)⟩,⟨⟨Z526,Z3563,Z526,Z526⟩,⟨Z1339,Z4057,Z1339,Z1339⟩,(R u7 Z1977 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3792,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1481,Z4122,Z1481,Z1481⟩,Z2231,Z2865⟩,⟨⟨Z916,(R Z3926 u114 114),Z916,Z916⟩,Z1609,Z2367,(R u58 Z3169 58)⟩⟩,⟨⟨⟨Z315,Z3341,Z315,Z315⟩,⟨(R u7 Z1129 7),Z4009,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,Z2648⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,⟨Z1381,Z4073,Z1381,Z1381⟩,Z2022,Z2779⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,⟨Z1516,Z4138,Z1516,Z1516⟩,Z2255,Z2900⟩,⟨⟨Z973,Z3944,Z973,Z973⟩,Z1637,Z2387,(R (R Z3233 u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195390 ok2195390)
