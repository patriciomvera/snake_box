import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132506789224625) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 3416479) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14161633475) (lf 69825498701915)) (node (node (lf 401425) (lf 16846250203) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 14630838362) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 15772442819)) (node (node (lf 48929945346057) (lf 3219847) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 123157382692916) (lf 101717107859607) (lf 101717107859607)) (lf 8043744303020015894674) (lf 66528037642281)) (node (node (lf 12819095703) (lf 3178821) (lf 12819095703) (lf 12819095703)) (node (lf 2072757) (lf 136354072559706) (lf 2072757) (lf 2072757)) (lf 136903762043033) (lf 139104127590573))) (node (node (node (lf 172037) (lf 1859763) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 1089553) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1026937276495052932) (lf 140202833862815)) (node (node (lf 14161240211) (lf 210015244632126) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 12886089792) (lf 62126769446959) (lf 62126769446959)) (lf 5436448843) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3162383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772715033) (lf 128655075131446) (lf 31339772715033) (lf 31339772715033)) (lf 990909030104334484) (lf 136904835899593)) (node (node (lf 106113677893785) (lf 3375445) (lf 106113677893785) (lf 106113677893785)) (node (lf 69823216672815) (lf 131956831289446) (lf 69823216672815) (lf 69823216672815)) (lf 1558297154291458122) (lf 69826438324327))) (node (node (node (lf 1122313) (lf 16712130743) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 14362001413) (lf 128104447402121) (lf 128104447402121)) (lf 127008023060679) (lf 53332689952801)) (node (node (lf 7822122132367603810436) (lf 9445881521099734106334) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 98966247473176) (lf 12282405043) (lf 12282405043)) (lf 16040730831) (lf 131407277777123)) (node (node (lf 14698143899) (lf 3195163) (lf 14698143899) (lf 14698143899)) (node (lf 106115288719529) (lf 117661166649416) (lf 106115288719529) (lf 106115288719529)) (lf 9076770979996205891734) (lf 131407546245291)) (node (node (lf 15235080355) (lf 3514795) (lf 15235080355) (lf 15235080355)) (lf 140200551833759) (lf 9224371956933029609626) (lf 140203773485231))) (node (node (node (lf 94568470151300) (lf 141303956185305) (lf 94568470151300) (lf 94568470151300)) (node (lf 1053937981860438178) (lf 16912449541) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527523827993837576) (lf 141302345474257)) (node (node (lf 118208171548823) (lf 141304224751841) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 109962437656616) (lf 99517816152213) (lf 99517816152213)) (lf 101553901350691461298487312) (lf 66527500755045)) (node (node (lf 1810589) (lf 3375413) (lf 1810589) (lf 1810589)) (node (lf 1564843) (lf 136353669906516) (lf 1564843) (lf 1564843)) (lf 53332287332377) (lf 62129722712141)) (node (node (lf 125905692598437) (lf 3457393) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744817) (lf 123709890977949) (lf 13577312605488510992464)))) (node (node (node (node (lf 1204357) (lf 8892402629997261095088) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 3383707) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692867) (lf 52232909938767)) (node (node (lf 1450129) (lf 8389501021) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 15704580202) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 7315693605)) (node (node (lf 84628054252196339615170568) (lf 3326211) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 131953475846196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 121510599237843) (lf 136904835916005)) (node (node (lf 1318945) (lf 3375433) (lf 1318945) (lf 1318945)) (node (lf 12953493661) (lf 126458870415456) (lf 12953493661) (lf 12953493661)) (lf 136903762026697) (lf 1135037413930598572))) (node (node (node (lf 1220741) (lf 991333) (lf 1220741) (lf 1220741)) (node (lf 57728185999399) (lf 11274616837) (lf 57728185999399) (lf 57728185999399)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 46730922074131) (lf 141304358985967) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446953) (lf 14630920282) (lf 62126769446953) (lf 62126769446953)) (lf 7315497029) (lf 1044961022799544484)) (node (node (lf 7969822190145161560200) (lf 3326223) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (lf 1540282755513507910) (lf 136905372803241)) (node (node (lf 8264866511433774596240) (lf 3359063) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114341567) (lf 136355146301546) (lf 17114341567) (lf 17114341567)) (lf 122610379350219) (lf 140203907735787))) (node (node (node (lf 6198790635083801870468) (lf 16577781975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 15033171973) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7896134315035445444742) (lf 12986944728738600517664)) (node (node (lf 47830433718291) (lf 9445881518900173848766) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499315) (lf 117657945423896) (lf 1499315) (lf 1499315)) (lf 14966972615) (lf 128108608413863)) (node (node (lf 2214830107) (lf 3277089) (lf 2214830107) (lf 2214830107)) (node (lf 136901614297241) (lf 126457259802696) (lf 136901614297241) (lf 136901614297241)) (lf 53332287348821) (lf 131407411962027)) (node (node (lf 1351717) (lf 3359079) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 53332555817045) (lf 9372026984762366017710))) (node (node (node (lf 1433745) (lf 1153058410315186392) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 1187847) (lf 11879686315) (lf 11879686315)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 118209782145171) (lf 141304224555201) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148056213) (lf 125355600674856) (lf 12148056213) (lf 12148056213)) (lf 1008921229322158224) (lf 62129454243913)) (node (node (lf 6375612447) (lf 3424567) (lf 6375612447) (lf 6375612447)) (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (lf 66526963769417) (lf 62129722662989)) (node (node (lf 8412490009117514285188) (lf 3252619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248559265) (lf 139103322218709) (lf 13577312605488242360368)))) (node (node (node (node (lf 1335431) (lf 2056439) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 3506559) (lf 100617059360931) (lf 100617059360931)) (lf 97926681115943859833552900) (lf 123710025195735)) (node (node (lf 10134659219) (lf 17249050875) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 16912539772) (lf 12819226795) (lf 12819226795)) (lf 12175328519691929477186) (lf 130307766132963)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515577) (lf 105565330604086) (lf 1515577) (lf 1515577)) (lf 117112149942421) (lf 132506789404873)) (node (node (lf 35736342732825) (lf 3490121) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980025517) (lf 139653010145376) (lf 16980025517) (lf 16980025517)) (lf 136904298930329) (lf 69826572574827))) (node (node (node (lf 73735) (lf 1024085) (lf 73735) (lf 73735)) (node (lf 89464347826474012186542088) (lf 12214255621) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687883331) (lf 9371954918371161194702)) (node (node (lf 99516071190675) (lf 141304358887647) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 15704662122) (lf 132504104607919) (lf 132504104607919)) (lf 6376005711) (lf 61029942616103)) (node (node (lf 87421711769747) (lf 3277079) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953443865) (lf 123158187999296) (lf 35737953443865) (lf 35737953443865)) (lf 122610110882003) (lf 9150666052579047833768)) (node (node (lf 2885984291) (lf 3490135) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117039) (lf 138554572243056) (lf 140200686117039) (lf 140200686117039)) (lf 121510733439131) (lf 132507192058063))) (node (node (node (lf 368645) (lf 2039929) (lf 368645) (lf 368645)) (node (lf 129204361732267) (lf 15435874309) (lf 129204361732267) (lf 129204361732267)) (lf 1646665) (lf 123710025212121)) (node (node (lf 47830836371475) (lf 141304359002337) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466515) (lf 126454038577176) (lf 1466515) (lf 1466515)) (lf 53331750412361) (lf 9076870068535266394310)) (node (node (lf 10537361557) (lf 3227943) (lf 10537361557) (lf 10537361557)) (node (lf 101716973658265) (lf 139651399532616) (lf 101716973658265) (lf 101716973658265)) (lf 53332287348809) (lf 9224444023324234498218)) (node (node (lf 55528894308389) (lf 3506535) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047604256) (lf 68725718605909) (lf 9372022478413690945710))) (node (node (node (lf 1695879) (lf 1153058409375531192) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 11275395112) (lf 11879686309) (lf 11879686309)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 7896026202252887867526) (lf 141303419248833) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 138549740404776) (lf 34638307581975) (lf 34638307581975)) (lf 14698586323) (lf 57731273269289)) (node (node (lf 6375858207) (lf 3350935) (lf 6375858207) (lf 6375858207)) (node (lf 12013887643) (lf 131955757547606) (lf 12013887643) (lf 12013887643)) (lf 123709622509781) (lf 139104396091627)) (node (node (lf 30239321546787) (lf 3449251) (lf 30239321546787) (lf 30239321546787)) (lf 5033746499) (lf 1135030266232520916) (lf 132507192107217)))) (node (node (node (node (lf 1597603) (lf 2056419) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 1089543) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 10403111059) (lf 16980484317) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 11275477032) (lf 16040583343) (lf 16040583343)) (lf 119860593516738) (lf 130307497681061)) (node (node (lf 101715631349909) (lf 3178765) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136309) (lf 119858981978166) (lf 66524279136309) (lf 66524279136309)) (lf 121510330671253) (lf 128108608430249)) (node (node (lf 87045020344130017658339344) (lf 3342667) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356211759) (lf 136354743648356) (lf 35738356211759) (lf 35738356211759)) (lf 9150593986187843141784) (lf 62129856897103))) (node (node (node (lf 1122439) (lf 696373) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 13422362629) (lf 92919941079177) (lf 92919941079177)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 117108525703317) (lf 140204578693311) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 16912621692) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 100949364644900102929465414) (lf 1612349146718330918)) (node (node (lf 120407060603027) (lf 3473689) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (lf 135804653068439) (lf 1630363545496281130)) (node (node (lf 12013838499) (lf 3408225) (lf 12013838499) (lf 12013838499)) (lf 17114325175) (lf 122610245001371) (lf 140203773485287))) (node (node (node (lf 1417361) (lf 141303956299961) (lf 1417361) (lf 1417361)) (node (lf 11745452195) (lf 16107044869) (lf 11745452195) (lf 11745452195)) (lf 48933703852041) (lf 141302345490649)) (node (node (lf 84023517546408279781031942) (lf 141304358969537) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622771) (lf 139648178307096) (lf 12416622771) (lf 12416622771)) (lf 62128917192781) (lf 9076870068535266164902)) (node (node (lf 1319069) (lf 3457321) (lf 1319069) (lf 1319069)) (node (lf 136902151184537) (lf 125358553464916) (lf 136902151184537) (lf 136902151184537)) (lf 48934106505241) (lf 9224444022773874507946)) (node (node (lf 125905424130211) (lf 3285391) (lf 125905424130211) (lf 125905424130211)) (lf 17248559295) (lf 68725987057741) (lf 62129856913457))) (node (node (node (lf 927837191354318982) (lf 2072827) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 12886007872) (lf 15906218149) (lf 15906218149)) (lf 128106595131529) (lf 15369789603)) (node (node (lf 18143619768329) (lf 9482761497348356702400) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437260579666835849238) (lf 109963242962996) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14430134467) (lf 66527500738633)) (node (node (lf 14966595743) (lf 3473729) (lf 14966595743) (lf 14966595743)) (node (lf 1581213) (lf 125358956118106) (lf 1581213) (lf 1581213)) (lf 123709622509769) (lf 139104127639725)) (node (node (lf 56628540153895) (lf 3187075) (lf 56628540153895) (lf 56628540153895)) (lf 15235326147) (lf 1135030266232471708) (lf 132507192074417))))) (node (node (node (node (node (lf 286725) (lf 141303419117745) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 3441021) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15235375299) (lf 53332690001999)) (node (node (lf 663569) (lf 2056427) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 15033491552) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 15772442787)) (node (node (lf 48932092846103) (lf 3227907) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015642742935) (lf 125356405981236) (lf 105015642742935) (lf 105015642742935)) (lf 1744981) (lf 62129453998121)) (node (node (lf 14966579351) (lf 3162439) (lf 14966579351) (lf 14966579351)) (node (lf 2072749) (lf 138553095848026) (lf 2072749) (lf 2072749)) (lf 123709622493385) (lf 1135039063399416036))) (node (node (node (lf 303109) (lf 1728691) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 1187973) (lf 1384489) (lf 1384489)) (lf 1026937276696404100) (lf 122610245099727)) (node (node (lf 7748434236364146507923) (lf 210015244501054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 13422960712) (lf 35737416605737) (lf 35737416605737)) (lf 5167996997) (lf 130307497435301)) (node (node (lf 7969822190145161576596) (lf 3211535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136297) (lf 131953610063926) (lf 66524279136297) (lf 66524279136297)) (lf 990910679573102740) (lf 136904835899561)) (node (node (lf 123705863938201) (lf 3391829) (lf 123705863938201) (lf 123705863938201)) (node (lf 69823216672799) (lf 138553901154406) (lf 69823216672799) (lf 69823216672799)) (lf 1558297154291458074) (lf 61030076833871))) (node (node (node (lf 40134926082057) (lf 17114783975) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 14362386518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 53332287299617)) (node (node (lf 7822230220957683957892) (lf 9445881521099734106302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482931) (lf 100065759117336) (lf 1482931) (lf 1482931)) (lf 13893198023) (lf 128108608643271)) (node (node (lf 14698111123) (lf 3277083) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719513) (lf 119860189937736) (lf 106115288719513) (lf 106115288719513)) (lf 9076798002144061472918) (lf 138004616011947)) (node (node (lf 12013887651) (lf 3539297) (lf 12013887651) (lf 12013887651)) (lf 9371810785588483047582) (lf 9224362949183415074970) (lf 140203773452495))) (node (node (node (lf 647215) (lf 141303956185273) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 16912523388) (lf 3288703013) (lf 3288703013)) (lf 99135754527527676485877768) (lf 123709890896033)) (node (node (lf 118209782161559) (lf 141304224751809) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622757) (lf 117659019165736) (lf 12416622757) (lf 12416622757)) (lf 123709085573321) (lf 57731273498697)) (node (node (lf 2214846491) (lf 3391797) (lf 2214846491) (lf 2214846491)) (node (lf 1564827) (lf 138552693194836) (lf 1564827) (lf 1564827)) (lf 66526426865737) (lf 62129722712109)) (node (node (lf 125906229469349) (lf 3482023) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744801) (lf 139103053766869) (lf 13577312605488510992432)))) (node (node (node (node (lf 1335429) (lf 9445818464107209818288) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 3408255) (lf 100617059377319) (lf 100617059377319)) (lf 46734412161093) (lf 69825364451415)) (node (node (lf 1712273) (lf 208915598770268) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 16107233392) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076626847213796245654) (lf 136351522422836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 119311307530437) (lf 128108608659657)) (node (node (lf 35736342749209) (lf 3408201) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980123829) (lf 128657893703776) (lf 16980123829) (lf 16980123829)) (lf 119311307448473) (lf 1135039063399366828))) (node (node (node (lf 1351813) (lf 991317) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 11275378728) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 46731190542357) (lf 141304358985951) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 15033573472) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 1269787) (lf 3277077) (lf 1269787) (lf 1269787)) (node (lf 66524816023605) (lf 116561118134336) (lf 66524816023605) (lf 66524816023605)) (lf 1540282755513507862) (lf 132506789159081)) (node (node (lf 8265006124671624773776) (lf 3408215) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691372719) (lf 138554169589866) (lf 106115691372719) (lf 106115691372719)) (lf 138003676373211) (lf 132507192090831))) (node (node (node (lf 7379382255801213173892) (lf 16577781943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 15033475168) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486430125394151096454) (lf 12986944728738600452128)) (node (node (lf 30238650343447) (lf 9408965512754617893054) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 119856968712216) (lf 12282388643) (lf 12282388643)) (lf 16040714439) (lf 131407143526599)) (node (node (lf 6241361947) (lf 3391779) (lf 6241361947) (lf 6241361947)) (node (lf 106115288703145) (lf 128656283091016) (lf 106115288703145) (lf 106115288703145)) (lf 48934106603593) (lf 131407411765419)) (node (node (lf 29139809902627) (lf 3408231) (lf 29139809902627) (lf 29139809902627)) (lf 35737953509409) (lf 53332555817037) (lf 8855513644349823500462))) (node (node (node (lf 1695889) (lf 1153058410315186360) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 1105937) (lf 11611234469) (lf 11611234469)) (lf 128107132035271) (lf 9445746397716005191840)) (node (node (lf 118209782210711) (lf 141303956250849) (lf 118209782210711) (lf 118209782210711)) (node (lf 828761849185206420) (lf 126455112319016) (lf 828761849185206420) (lf 828761849185206420)) (lf 1080978823360086160) (lf 62129454243881)) (node (node (lf 2080595991) (lf 3473719) (lf 2080595991) (lf 2080595991)) (node (lf 12819259563) (lf 125358687682646) (lf 12819259563) (lf 12819259563)) (lf 53332287234073) (lf 68727060930637)) (node (node (lf 8412526040113556504708) (lf 3375481) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602264933327044768) (lf 123709890928797) (lf 13577312604388730732592)))) (node (node (node (node (lf 1597575) (lf 2023651) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 3539327) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 123710025195727)) (node (node (lf 10403094675) (lf 141304224653533) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 17046683655) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 128108474425541)) (node (node (lf 101715631349911) (lf 3547567) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953558581) (lf 109963377180726) (lf 35737953558581) (lf 35737953558581)) (lf 121510599237829) (lf 132506789404841)) (node (node (lf 53328528777241) (lf 3539273) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980025501) (lf 126459138850916) (lf 16980025501) (lf 16980025501)) (lf 136903761928345) (lf 62129856929871))) (node (node (node (lf 188423) (lf 1024053) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 12214902838) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 117108257235091) (lf 141304358887615) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 16107315312) (lf 106114751766697) (lf 106114751766697)) (lf 7449747535) (lf 57731273252903)) (node (node (lf 10671595675) (lf 3375385) (lf 10671595675) (lf 10671595675)) (node (lf 66524816023593) (lf 125357211287616) (lf 66524816023593) (lf 66524816023593)) (lf 122610110881991) (lf 1925227)) (node (node (lf 1306066984232058915) (lf 3539287) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 140200686117023) (lf 139654083887216) (lf 140200686117023) (lf 140200686117023)) (lf 121510733373595) (lf 132507192058031))) (node (node (node (lf 630789) (lf 1693419987324829752) (lf 630789) (lf 630789)) (node (lf 11611234467) (lf 15436128358) (lf 11611234467) (lf 11611234467)) (lf 44535120453701) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 141304359002305) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 128653061865496) (lf 1482805) (lf 1482805)) (lf 62128917192783) (lf 9076870068535266394278)) (node (node (lf 1286299) (lf 3375401) (lf 1286299) (lf 1286299)) (node (lf 136901614280873) (lf 117661971955796) (lf 136901614280873) (lf 136901614280873)) (lf 66526963769431) (lf 8781713157805590528170)) (node (node (lf 88255274414894044026257412) (lf 3539303) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 11806208975238511067168) (lf 53332555767885) (lf 1974385))) (node (node (node (lf 1433759) (lf 17114833147) (lf 1433759) (lf 1433759)) (node (lf 1450157) (lf 12080021511) (lf 1450157) (lf 1450157)) (lf 128107132035269) (lf 15504023779)) (node (node (lf 7896026205551489900678) (lf 9482770506747171700928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1396149973103861798) (lf 139649252048936) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14295916739) (lf 66528037642341)) (node (node (lf 10805829787) (lf 3375425) (lf 10805829787) (lf 10805829787)) (node (lf 1126004372394033306) (lf 138552827412566) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 119311441764553) (lf 132507057873069)) (node (node (lf 56627600613411) (lf 3473785) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 1008927827197329564) (lf 132507192107185)))) (node (node (node (node (lf 873787397950718084) (lf 2056403) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 1106053) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 954873085387358340) (lf 140202833862871)) (node (node (lf 12013723795) (lf 1153060609606910172) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 12080021521) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128656686538946) (lf 125909316706469)) (node (node (lf 101715094446217) (lf 3195149) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558569) (lf 123157516910646) (lf 35737953558569) (lf 35737953558569)) (lf 990910679573217476) (lf 136905372803301)) (node (node (lf 87046201075363972919820304) (lf 3359055) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356211743) (lf 138553766936676) (lf 35738356211743) (lf 35738356211743)) (lf 9150593986187708924056) (lf 62129856897071))) (node (node (node (lf 1237127) (lf 17114800375) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 13422862408) (lf 101716705222823) (lf 101716705222823)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 117110136316053) (lf 140204310388927) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855234388183685070992) (lf 17046683665) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027448523) (lf 1612345848116068390)) (node (node (lf 14698127515) (lf 3490073) (lf 14698127515) (lf 14698127515)) (node (lf 101717107974313) (lf 138551351017536) (lf 101717107974313) (lf 101717107974313)) (lf 9076798002144061571270) (lf 131407546245347)) (node (node (lf 15235063971) (lf 3440993) (lf 15235063971) (lf 15235063971)) (lf 17114325167) (lf 9224371956933029675210) (lf 131407411994831))) (node (node (node (lf 1286277) (lf 136905775456473) (lf 1286277) (lf 1286277)) (node (lf 129204361715875) (lf 16107217008) (lf 129204361715875) (lf 129204361715875)) (lf 57729796874249) (lf 141302345490641)) (node (node (lf 100615582834835) (lf 141304358904001) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740197) (lf 98967321215016) (lf 101716973740197) (lf 101716973740197)) (lf 62128917192777) (lf 9076870067985174806694)) (node (node (lf 14832378013) (lf 3506473) (lf 14832378013) (lf 14832378013)) (node (lf 136901614182553) (lf 126458065109076) (lf 136901614182553) (lf 136901614182553)) (lf 66526426882073) (lf 1941613)) (node (node (lf 99517413499043) (lf 3375473) (lf 99517413499043) (lf 99517413499043)) (lf 106115691389105) (lf 68725987057693) (lf 62129856716849))) (node (node (node (lf 1187857) (lf 17114816747) (lf 1187857) (lf 1187857)) (node (lf 1941677) (lf 13422878792) (lf 1941677) (lf 1941677)) (lf 8560262142083443769540) (lf 15772475619)) (node (node (lf 31338296188951) (lf 3162371) (lf 31338296188951) (lf 31338296188951)) (node (lf 101717107957927) (lf 116560312827956) (lf 101717107957927) (lf 101717107957927)) (lf 14430134419) (lf 66527500738601)) (node (node (lf 10671579287) (lf 3506497) (lf 10671579287) (lf 10671579287)) (node (lf 2072769) (lf 126458467762266) (lf 2072769) (lf 2072769)) (lf 136904298930391) (lf 139104396091621)) (node (node (lf 56628540137507) (lf 3219847) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 1826911) (lf 141303419363537))))) (node (node (node (node (node (lf 548869) (lf 9445818464107210014928) (lf 548869) (lf 548869)) (node (lf 96218610196643) (lf 3506557) (lf 96218610196643) (lf 96218610196643)) (lf 8338874188302428700867) (lf 69825498701911)) (node (node (lf 1187977) (lf 2056411) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 15301927012) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 8634112179769926238370)) (node (node (lf 31338296188937) (lf 3252619) (lf 31338296188937) (lf 31338296188937)) (node (lf 7010591510958326464662) (lf 126455917625396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 51132995510293) (lf 66527500509225)) (node (node (lf 14966841503) (lf 3227975) (lf 14966841503) (lf 14966841503)) (node (lf 2072733) (lf 139652607492186) (lf 2072733) (lf 2072733)) (lf 136904298930389) (lf 1080994218402152620))) (node (node (node (lf 565253) (lf 1126035161941164210) (lf 565253) (lf 565253)) (node (lf 26940786663433) (lf 10200743941) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 140202699612375)) (node (node (lf 1220629) (lf 1720444884026638398) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 14228267092) (lf 62125695672361) (lf 62125695672361)) (lf 7315497035) (lf 1062977070778040516)) (node (node (lf 7969822186296669536392) (lf 3244303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (lf 1761367) (lf 128108474212521)) (node (node (lf 123708011454617) (lf 3424597) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575607) (lf 139653412798566) (lf 12953575607) (lf 12953575607)) (lf 1558297154224209946) (lf 69826438291535))) (node (node (node (lf 79790579942186610048679940) (lf 17114783959) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 14630469637) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023044291) (lf 12986944728738600517712)) (node (node (lf 1237015) (lf 9445881521099733975230) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 105563317338136) (lf 12148170915) (lf 12148170915)) (lf 14966972619) (lf 131407277777095)) (node (node (lf 981871590655615122) (lf 3178785) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184567) (lf 123158724870216) (lf 136902151184567) (lf 136902151184567)) (lf 9076798001593970114710) (lf 130307900137643)) (node (node (lf 15235113123) (lf 3375461) (lf 15235113123) (lf 15235113123)) (lf 1581121) (lf 9224371956382669815962) (lf 140203773452463))) (node (node (node (lf 9961593105864873607174) (lf 141303956054201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 17046683653) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485861384) (lf 141302345474209)) (node (node (lf 100615985488019) (lf 141304224686305) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622741) (lf 119858042454056) (lf 12416622741) (lf 12416622741)) (lf 132505178595529) (lf 57731273498665)) (node (node (lf 2214846487) (lf 3473717) (lf 2214846487) (lf 2214846487)) (node (lf 1466539) (lf 139652204838996) (lf 1466539) (lf 1466539)) (lf 48933972287513) (lf 68726792478821)) (node (node (lf 125906229502117) (lf 3506545) (lf 125906229502117) (lf 125906229502117)) (lf 17248559289) (lf 121510733455517) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1597573) (lf 9445818464106941382832) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 3441023) (lf 127005338443943) (lf 127005338443943)) (lf 55530505183301) (lf 69825364451407)) (node (node (lf 1204243) (lf 141304224768237) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 16644104312) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 6778560549)) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9076653869361651826838) (lf 138550545711156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 121510330785989) (lf 128108608659625)) (node (node (lf 53328528793625) (lf 3424585) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980123821) (lf 131956428636256) (lf 16980123821) (lf 16980123821)) (lf 136903762026649) (lf 1957999))) (node (node (node (lf 1613957) (lf 991285) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 12080021509) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 46732801155093) (lf 141304358985919) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 15302008932) (lf 106114751783081) (lf 106114751783081)) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 1270031589472165906) (lf 3211543) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 31339638497305) (lf 117660629778496) (lf 31339638497305) (lf 31339638497305)) (lf 1540279456911376406) (lf 136904835670185)) (node (node (lf 8265006124671490523280) (lf 3424599) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691372703) (lf 139653681234026) (lf 106115691372703) (lf 106115691372703)) (lf 122610379350171) (lf 132507192090799))) (node (node (node (lf 7379454313395251101828) (lf 16577650871) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 15301640197) (lf 1400875) (lf 1400875)) (lf 8486466157489772093574) (lf 12986944728738332016672)) (node (node (lf 47830836387863) (lf 141304359002361) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 123155503644696) (lf 12282388627) (lf 12282388627)) (lf 16040845519) (lf 127008828350631)) (node (node (lf 6241394717) (lf 3178789) (lf 6241394717) (lf 6241394717)) (node (lf 106115288703129) (lf 131954818023496) (lf 106115288703129) (lf 106115288703129)) (lf 66526426882133) (lf 129207851638955)) (node (node (lf 29140078370853) (lf 3424615) (lf 29140078370853) (lf 29140078370853)) (lf 1441187619047669808) (lf 68725987057755) (lf 9372026984762365821102))) (node (node (node (lf 1302663) (lf 1153058410315055288) (lf 1302663) (lf 1302663)) (node (lf 1417387) (lf 1187975) (lf 1417387) (lf 1417387)) (lf 128107668906183) (lf 9445746397716005126304)) (node (node (lf 6715326495144419672198) (lf 141303956250817) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 128654135607336) (lf 1499191) (lf 1499191)) (lf 1080987069898670224) (lf 66527500755017)) (node (node (lf 4228112411) (lf 3506487) (lf 4228112411) (lf 4228112411)) (node (lf 12819259547) (lf 126458199326806) (lf 12819259547) (lf 12819259547)) (lf 66526963769369) (lf 68727060930605)) (node (node (lf 1368103) (lf 3408249) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 139103322218653) (lf 132507192107241)))) (node (node (node (node (lf 1335443) (lf 2023635) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 57349) (lf 127005875298467) (lf 127005875298467)) (lf 125907571876035) (lf 140202833862875)) (node (node (lf 12013707411) (lf 17249050861) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 17046757502) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 128108474425509)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (lf 121510599237781) (lf 136904835915977)) (node (node (lf 53330676293661) (lf 3162443) (lf 53330676293661) (lf 53330676293661)) (node (lf 1135012671294636188) (lf 128658162139236) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 9150593986187843240136) (lf 62129856929839))) (node (node (node (lf 319495) (lf 827477) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 12885426181) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98530627489893313900199942) (lf 9371954918371161194654)) (node (node (lf 117108525670547) (lf 141304358756543) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 16644186232) (lf 132503030833321) (lf 132503030833321)) (lf 5302214727) (lf 61029808136231)) (node (node (lf 120407194837147) (lf 3408153) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023577) (lf 126456722931776) (lf 66524816023577) (lf 66524816023577)) (lf 135804653084887) (lf 61030076604459)) (node (node (lf 11208532131) (lf 3391835) (lf 11208532131) (lf 11208532131)) (node (lf 12819292335) (lf 138555109113976) (lf 12819292335) (lf 12819292335)) (lf 138003542139035) (lf 140203907735759))) (node (node (node (lf 9887797121271134814212) (lf 141303956300009) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 15704342533) (lf 129204227498147) (lf 129204227498147)) (lf 57729796874311) (lf 123710025212065)) (node (node (lf 47832447049751) (lf 141304358969585) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557072917) (lf 131951596797976) (lf 3557072917) (lf 3557072917)) (lf 53331750395977) (lf 8781695141208057757862)) (node (node (lf 14832345243) (lf 3408169) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280857) (lf 119860995244116) (lf 136901614280857) (lf 136901614280857)) (lf 53332287348761) (lf 9224444023324234301610)) (node (node (lf 95119098552483) (lf 3391851) (lf 95119098552483) (lf 95119098552483)) (lf 1441187618644951072) (lf 68725987057749) (lf 62129856946281))) (node (node (node (lf 1695903) (lf 16980599019) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 12080701492) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 15772459235)) (node (node (lf 7896026205551422750854) (lf 9482770506746634698944) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396149973103861782) (lf 100067638165556) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14295916691) (lf 62129454227529)) (node (node (lf 10805829783) (lf 3408193) (lf 10805829783) (lf 10805829783)) (node (lf 1581237) (lf 139652339056726) (lf 1581237) (lf 1581237)) (lf 136903762043093) (lf 139104127639781)) (node (node (lf 30239724216359) (lf 3506553) (lf 30239724216359) (lf 30239724216359)) (lf 13624713411) (lf 1135030266232520860) (lf 141303419363561)))) (node (node (node (node (lf 1089541) (lf 2056371) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 139269) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1026930679425286276) (lf 123710025162911)) (node (node (lf 14161207443) (lf 2089087) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 12080783412) (lf 1450033) (lf 1450033)) (lf 128657491869899) (lf 130307766132933)) (node (node (lf 101715631349897) (lf 3244301) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953558553) (lf 125356540198966) (lf 35737953558553) (lf 35737953558553)) (lf 990910679573217428) (lf 132506789388489)) (node (node (lf 123705863954585) (lf 3440975) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956087) (lf 139653278580836) (lf 69823350956087) (lf 69823350956087)) (lf 1794139) (lf 69826572574799))) (node (node (node (lf 1368199) (lf 16712130791) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 14227767301) (lf 128104984289447) (lf 128104984289447)) (lf 118211393167559) (lf 1843297)) (node (node (lf 117110136348821) (lf 140204310257855) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 17046839422) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027448519) (lf 13208364209916567142438)) (node (node (lf 10671579283) (lf 3522841) (lf 10671579283) (lf 10671579283)) (node (lf 101717107974297) (lf 139650862661696) (lf 101717107974297) (lf 101717107974297)) (lf 8191327264458147414166) (lf 138004750246123)) (node (node (lf 11476983971) (lf 3473761) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 8191345281055680184474) (lf 131407411994799))) (node (node (node (lf 1417349) (lf 136905775456441) (lf 1417349) (lf 1417349)) (node (lf 15772016811) (lf 16643981317) (lf 15772016811) (lf 15772016811)) (lf 99135754527527676485877828) (lf 141302345490593)) (node (node (lf 118207768879251) (lf 141304358772929) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740181) (lf 100066832859176) (lf 101716973740181) (lf 101716973740181)) (lf 101553310987325458780586000) (lf 1908841)) (node (node (lf 1286293) (lf 3522857) (lf 1286293) (lf 1286293)) (node (lf 7084382990303170461848) (lf 128657088397396) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 53332287332425) (lf 62129722712165)) (node (node (lf 125905692565667) (lf 3408241) (lf 125905692565667) (lf 125905692565667)) (lf 106115691389089) (lf 123709890978005) (lf 62129722499121))) (node (node (node (lf 139273) (lf 17114816731) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 14228185172) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 15504007363)) (node (node (lf 48930482233367) (lf 3187075) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 117659824472116) (lf 101717107957911) (lf 101717107957911)) (lf 14698569923) (lf 57731139051561)) (node (node (lf 12819095707) (lf 3522881) (lf 12819095707) (lf 12819095707)) (node (lf 1482925) (lf 128657491050586) (lf 1482925) (lf 1482925)) (lf 136903762043081) (lf 132507057823917)) (node (node (lf 56628540203047) (lf 3375485) (lf 56628540203047) (lf 56628540203047)) (lf 14161600707) (lf 53332690034775) (lf 141303419363505))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107210014896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 3359103) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 69825498701903)) (node (node (lf 1319057) (lf 2072701) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 15436144742) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 1876069)) (node (node (lf 84628054252200188107210772) (lf 3285391) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653869361651925158) (lf 128654940913716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12544200349672429617172) (lf 132506789404901)) (node (node (lf 8191210140627843104918) (lf 3342663) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953493677) (lf 125359358771296) (lf 12953493677) (lf 12953493677)) (lf 123709622493337) (lf 1135039063399415980))) (node (node (node (lf 1122437) (lf 1024121) (lf 1122437) (lf 1122437)) (node (lf 57727649128487) (lf 10201636888) (lf 57727649128487) (lf 57727649128487)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 29138736029715) (lf 1720444884026638398) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 14362484822) (lf 62126769446957) (lf 62126769446957)) (lf 6241787981) (lf 1062977070778040484)) (node (node (lf 7969822190145161576584) (lf 3260687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953542185) (lf 139650191573046) (lf 35737953542185) (lf 35737953542185)) (lf 52232775720983) (lf 136905372803273)) (node (node (lf 7084274890716363292816) (lf 3473749) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575583) (lf 131957099724906) (lf 12953575583) (lf 12953575583)) (lf 122610379350227) (lf 132507192090855))) (node (node (node (lf 110512261243017) (lf 17114783927) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 14630821978) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023109831) (lf 106389051217826615441096736)) (node (node (lf 30238247673875) (lf 9445881521099197104318) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 109961363914776) (lf 12148170899) (lf 12148170899)) (lf 16040714443) (lf 131407277777063)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 136901614297257) (lf 125357748158536) (lf 136901614297257) (lf 136901614297257)) (lf 1777753) (lf 131407411962059)) (node (node (lf 8338730055520019054755) (lf 3391845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356228129) (lf 1810525) (lf 9372026984762366017742))) (node (node (node (lf 1302673) (lf 136904835801273) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 17046741118) (lf 7315234853) (lf 7315234853)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 118208171532435) (lf 141304224686273) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 123156577386536) (lf 101716973625493) (lf 101716973625493)) (lf 132506252353737) (lf 66528037642343)) (node (node (lf 4228128799) (lf 3359031) (lf 4228128799) (lf 4228128799)) (node (lf 1466523) (lf 119861129461846) (lf 1466523) (lf 1466523)) (lf 66526426865689) (lf 68727060930661)) (node (node (lf 6641602578041397330052) (lf 3539313) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248559281) (lf 139103053766813) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204359) (lf 9445818463007429755056) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 3473791) (lf 127005875314855) (lf 127005875314855)) (lf 55531042054213) (lf 69825364418639)) (node (node (lf 1812127763) (lf 141304224768221) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 16912449543) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 13134568226422339960868)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 121510330785941) (lf 136905372803303)) (node (node (lf 53330676293663) (lf 3457353) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980123805) (lf 138553498501216) (lf 16980123805) (lf 16980123805)) (lf 136904298930377) (lf 62129856929895))) (node (node (node (lf 1105927) (lf 1024101) (lf 1105927) (lf 1105927)) (node (lf 89464347790445215167578120) (lf 12080685108) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 83418980840616371454885892) (lf 141304358953151) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030849705) (lf 15436226662) (lf 132503030849705) (lf 132503030849705)) (lf 5436465223) (lf 1892455)) (node (node (lf 10404368998033204142098) (lf 3227927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119913) (lf 119859653066816) (lf 66524279119913) (lf 66524279119913)) (lf 12617996333166656798742) (lf 8855486620552901755048)) (node (node (lf 2617548835) (lf 3473751) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117047) (lf 136355548954736) (lf 140200686117047) (lf 140200686117047)) (lf 121510733439179) (lf 140203907735783))) (node (node (node (lf 237573) (lf 9372063017957162926262) (lf 237573) (lf 237573)) (node (lf 11745468587) (lf 15301910628) (lf 11745468587) (lf 11745468587)) (lf 8486466157489704943750) (lf 12986944727638820388896)) (node (node (lf 47832447000599) (lf 141304359002353) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466531) (lf 125354526933016) (lf 1466531) (lf 1466531)) (lf 1712209) (lf 131407143297191)) (node (node (lf 6241361941) (lf 3211559) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184565) (lf 138551887888456) (lf 136902151184565) (lf 136902151184565)) (lf 48934106603545) (lf 9224444023324234498250)) (node (node (lf 55528357437477) (lf 3457383) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047669792) (lf 53332555816989) (lf 9372026984762097385646))) (node (node (node (lf 1433735) (lf 1121531562716496056) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 10201653272) (lf 15906218155) (lf 15906218155)) (lf 119310502125705) (lf 9445746397715736690848)) (node (node (lf 7895918115861830975622) (lf 141303956119745) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 131952670539816) (lf 31339772698647) (lf 31339772698647)) (lf 14430150867) (lf 66527500754985)) (node (node (lf 4228112407) (lf 3522871) (lf 4228112407) (lf 4228112407)) (node (lf 12819194011) (lf 128657222615126) (lf 12819194011) (lf 12819194011)) (lf 66526426767385) (lf 132507057873125)) (node (node (lf 25841275035683) (lf 3424633) (lf 25841275035683) (lf 25841275035683)) (lf 5033730115) (lf 139103053717661) (lf 141303419363565)))) (node (node (node (node (lf 1597587) (lf 2023603) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1105925) (lf 127005875364007) (lf 127005875364007)) (lf 125908377182403) (lf 123710025195679)) (node (node (lf 14161191059) (lf 17249050845) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 10201735192) (lf 16040452263) (lf 16040452263)) (lf 129207314768067) (lf 130307497681093)) (node (node (lf 119309428007063) (lf 3227913) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (lf 119311307415701) (lf 136904835915945)) (node (node (lf 53330676293657) (lf 3260747) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (lf 8265118743802991411352) (lf 69826572574823))) (node (node (node (lf 581639) (lf 827445) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 12885991488) (lf 101716168335525) (lf 101716168335525)) (lf 98531217821735768159698950) (lf 9371954918371161129118)) (node (node (lf 117110136283283) (lf 140204578824415) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607913) (lf 16912449553) (lf 132504104607913) (lf 132504104607913)) (lf 6375989319) (lf 1612349146718330950)) (node (node (lf 10537361555) (lf 3424537) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 128655746220096) (lf 66524279021593) (lf 66524279021593)) (lf 122609976533143) (lf 1630363545496281162)) (node (node (lf 11476967587) (lf 3375457) (lf 11476967587) (lf 11476967587)) (node (lf 12819292319) (lf 139654889193596) (lf 12819292319) (lf 12819292319)) (lf 122610245066955) (lf 140203907735727))) (node (node (node (lf 1286289) (lf 141303956299993) (lf 1286289) (lf 1286289)) (node (lf 15772000427) (lf 15704563818) (lf 15772000427) (lf 15772000427)) (lf 44535120453641) (lf 123710025179345)) (node (node (lf 84022336846697872777953286) (lf 141304358969569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387139475112755220) (lf 138548666662936) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 62127843418185) (lf 9076843046387410583718)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184553) (lf 123159530176596) (lf 136902151184553) (lf 136902151184553)) (lf 66526426882121) (lf 9224435015574619766954)) (node (node (lf 99517145063587) (lf 3457387) (lf 99517145063587) (lf 99517145063587)) (lf 12953575609) (lf 53332555767837) (lf 62129856946257))) (node (node (node (lf 1695919) (lf 16980599003) (lf 1695919) (lf 1695919)) (node (lf 1417381) (lf 12214919222) (lf 1417381) (lf 1417381)) (lf 119310502109321) (lf 15369789635)) (node (node (lf 1253401) (lf 9482770504547611443392) (lf 1253401) (lf 1253401)) (node (lf 1396146674501730326) (lf 105565196386356) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14698602707) (lf 62129454227497)) (node (node (lf 12819112095) (lf 3440961) (lf 12819112095) (lf 12819112095)) (node (lf 1581229) (lf 123159932829786) (lf 1581229) (lf 1581229)) (lf 119311441764505) (lf 130307900350637)) (node (node (lf 56628003282983) (lf 3539321) (lf 56628003282983) (lf 56628003282983)) (lf 14161584323) (lf 1135028616763703452) (lf 132507192074449)))) (node (node (node (node (lf 73733) (lf 1859795) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 1187845) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8412670170696942895236) (lf 140202833862863)) (node (node (lf 12013756563) (lf 210015244632158) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 12215001142) (lf 62125695688745) (lf 62125695688745)) (lf 128657491845314) (lf 130307766132901)) (node (node (lf 6789122479188201341064) (lf 3260685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023607) (lf 126456051843126) (lf 66524816023607) (lf 66524816023607)) (lf 972894631594852500) (lf 132506789388457)) (node (node (lf 123708011454623) (lf 3178833) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956079) (lf 128658296356966) (lf 69823350956079) (lf 69823350956079)) (lf 52233044189259) (lf 69826572574767))) (node (node (node (lf 1630343) (lf 16712130775) (lf 1630343) (lf 1630343)) (node (lf 101716168335497) (lf 14228168788) (lf 101716168335497) (lf 101716168335497)) (lf 127007486189767) (lf 53332690051161)) (node (node (lf 6641530511650192507012) (lf 140203773386943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827363070096) (lf 92369177608216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14966989007) (lf 1612349146650951718)) (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 116561655005256) (lf 136901614297269) (lf 136901614297269)) (lf 9076798002144061571222) (lf 131407546245323)) (node (node (lf 12013854883) (lf 3490145) (lf 12013854883) (lf 12013854883)) (lf 140200551833775) (lf 9224371956933029675162) (lf 140203773485263))) (node (node (node (lf 1417373) (lf 136905775325369) (lf 1417373) (lf 1417373)) (node (lf 15771984035) (lf 16644087928) (lf 15771984035) (lf 15771984035)) (lf 99135164195684672269221896) (lf 141302345474265)) (node (node (lf 100615985504407) (lf 141304224751857) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170917) (lf 105564391079976) (lf 12148170917) (lf 12148170917)) (lf 101553901283135817486237712) (lf 62129454243941)) (node (node (lf 14832345237) (lf 3178801) (lf 14832345237) (lf 14832345237)) (node (lf 1564851) (lf 131955623329876) (lf 1564851) (lf 1564851)) (lf 66526963769429) (lf 68727060930667)) (node (node (lf 125906229436579) (lf 3441009) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744825) (lf 139103322218715) (lf 62129454063665))) (node (node (node (lf 270353) (lf 2089211) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 14362402902) (lf 4228259887) (lf 4228259887)) (lf 8560226109437932765320) (lf 15504007331)) (node (node (lf 31337759301641) (lf 3195139) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091751) (lf 119858847760436) (lf 105015777091751) (lf 105015777091751)) (lf 14698569875) (lf 66528037642313)) (node (node (lf 14966579355) (lf 3547567) (lf 14966579355) (lf 14966579355)) (node (lf 1482909) (lf 131956025983066) (lf 1482909) (lf 1482909)) (lf 119311441666201) (lf 139104396091565)) (node (node (lf 88858040197222780681601030) (lf 3391869) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15235342531) (lf 53332690034767) (lf 141303419347177))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32840cb8a4918c607b46328829149a327c50b882b104e28f453084ef0ae217a429f85410c32112c653c4170a35327e5208829149a32760cb8a49193715e44158827147a298427784190bd2146a632cc651472327c012801f0dae109463dcc7b08c1318e6318849108a29445328829194a3272631c025003e326c5288829149a1c9438f8a3914b232944298a6513e6186c487898f08c210942a284ef18c532963cb8853114227ac651ca09140d328651a882d104e31445164c9f8ce6325a64eca590e3e293264dc70d192f20a45264c7993de241e4f889de83eb263c4f189f280a307b407d816b018a01440fa80cf146231e452e8c97120d3266164830a992f12ac0f68c57145a21040278a1d004600840008a15025a0b244a0830f12020e5c1dc892314ca019414188a1192b281c642c91512c3258416b49079082241a63cca310dba07b437786fb0e0a29445268a39109619cc36b843f120d31ae50b801d18d30b34165801a92a327a44a841f580a205ac0278001142a29040fa8c90989f238c4a1c34510d507d60f6894314ba20fc36e80fd0312031450f8a1700a62874012801f142a0bc40fc81f514a2313451c86fd0e06293452c86730dae1b4c21284470f1a1ebc3d98a6500f2228450389151312117c6358065124223f44cf84e1032e28d44768bbf90d621a41a7899b8aea28b44cbc8391479250e3778c6914a101460f680fb02d603140118021003e313c0678a3100a2297462b8a2d1286257e11a894592aa242c4b182d6928707b4518827d009e28740008a15190e21042558907859204bc18747a3990a253a248c841143e285c1a2830d075a0eac03c405181fa03ec011801f00a208d4155cc7912b1066e1c58a3480a3313c0678a3101fa03ec0c4816b0256031450f8a17009e28740018001142a09f409682c912822404491892d129e214c032820313d612ac48a89a91392014430487a3032e291452a8a49110a04bc1b9825d00f2185c0c3412f943e285c1db83b500f1014613e816b00a601440278a1d000a00044cd89a913921824097893f1282250c47e8901120e25144af892d129e265c0cd82ab0f461e642488bbe9927234c44d4c4f82d6013c0008a15189e324606c8c851259323e51e8c8d9472322e2208c5a991310642424c7d88c2319e63f895a989f29040f680fd01f605ac06281f903ea29446338c7d14ba313451c8a4114a2013c50e8001142a313c643c0651246321648089410259313e0118021189e262c485896305ae28b462a83751469320e384886898fb03140b580fb01fa07b40fa81f914a229046328a3918fa2874012801f000a28540328925120a2614429843713ea32062308c7f9222264263ec0fd01f6313c63dc98f18f3243c4f9885298ef110462d8c6298eb16244344c73946a065c5244c71935a31be4f88a0c98db0d3c476886a98d7133c2688a490af623ac30e866e98d31b7442486fb0e0a293451c867308821b5a633ca4114a228740128023003e001450a823512b624444c88c651472313c2308065086e24944f4898498cb21242208c4d18b62974631c82b1479318651c842f08c1182630484330a51317e29484250dae19cc62ec8371499316e27785730a8131663d7880c989f009400f8c4e98ab212462a4c578582210419f830a98ab065c1548a4914b215ec3878c5391d621a2628c38b14c1313e23084af08c9313642484410e2a15f436b881f0a811e8e0018001142a036410184330f461ada625ca091391312640a8c478a3a31160b08060988705842fa4c419076235c2c8886c987f13bc2ba853e987b1a9c61dc77d00c130e620d86a8985b132c6164c378f8a132c03c4c3584be1d62619c2090e2e1b5a618c7a70eb130be41e8824985b0a6403c4c2b907623544604c298cfe006a60dc6771835309e3c78b88984b08b4611c9c9184328244a94c1f86c6170260ec82306ce16fa60dc679003530661de83bb00f1305e33c8824982b1ed446788c0982703540698c0c982325ac607c9e3139d30360fd81fd17af2f5c0034c0b908a0ef431788ca8bdf17bc0304c09828616fa603c0cf05e930160fc82f297ff2ffc4d44c039086300633d882497ff24544d04bfd8d561a9439181e697f713fc27e801a97bf0e145ef4bf9859e0b4400d4bf7870a1de25fac75117e709ec0304bf18f821efc03c4bef9246246e02a890112352fb63c786b891f723ec0034beb8d02125c3ab4be98d021a0c00d4be7800e015447d89f912312f96504896697c723344614be193921ada5efc38300c11de63bc806097bb208440b8bc897b7110429d4bd9892610125ebc06511fe27ec4914bd5924601925e9ca0913d52f461fc83f50e9d2f3e27c84fb00352f3610486d69797038c2a04bc9841e1b5a5e3c2c910492f160ef82c705c2006c5e1c4170a3d2f060f18047048d2ef641184f309ea02ec00d81d783ae0baa5ddc8970a392ee605d851e962b2c5459c8b1117822eec191832506222b7c562882910562ccc5e18b2a962b2c545918ba1063e214c36e8bb90dda20ac3528b4d08322ef258acbc106220c7c199833506562bd456e8ac3105220ac58e8b151787078c05d82ea9783214c36e8bb90dce1bfc41586a516b610645a44bbf8866180c26984b8977b2d6c3738b5e97770c6418f8af697732ee45c986e7172d2ee637086f31741) (q (ReplayFast.packedGroup 6 0x31450f8a17032e292462a8a65199211aa62ac16b009e000450a839d19212fc61bd8a6093ff1ebc461438f94c20e361c7838c9337287c50b84f70c4a21f42e28545030e232c1fd84c317e2126a3ecca0113fd0146520800301f605ac0278001142a014452e8c7314a21f641798c908fb332a45148023003e259c4b48915121a254c506822b04620a7462a86dd146a266c53288a1198e1e343ec8a2d14b220dc41988ed100e29343bd8a60933732a45148023003e08ac62a8a3504621b7441f88d9198a266c4344cd5907e15ec65ec8ef10d132a641f8717195229240cb8a3506ae21ac43788e30aea298465dc831147932d64708c9a98e7014452e8a41000603f407d816b009e000450a8c910faf20fc011801f05e6259c48a89530fae28a463982308faf0bcc4b5890f139e259c48a89c513120094011801f197a1ae465d8a3506ae32d439687230e5228e45268a5908ca1f5c3474cbb832e32ac524872319762932666c57510dd31ae41f834718d508f611e8ccc8d670d1441f88d9075e0c241868823042e1aca669c345107e285c00e82c118ae326414a821b002a06d4175838907b20304668c57510d9333e011801f067e21bc43686dd199608c4610cc21140d333641f8189142e11ac5248197146a0d1446c83af06120c341f582cb0512086a235c83f0af6235c30d866f0a7e150c27c84bd10d211ac2254c6b841e1c5c1858c6b088a2f72665c8eb11421e5c52c4c9d979e187429f423d868e20fc0c48a17193a29240cb8a3511b20ebc18683eb047a21aa664c83f0af6235c30d866f0a8612f422088690e1e13aa663c83f0046007c4b38969122a24344a98a0d045608c462a86dd146a22841a787d910d623b452c4cc5907e008c00f822b0462315436e8a3511b2330e1a7886a98e71b7437586f114b228e42be886911d623b46394cc1907e1b7437586f114b228e446a8cb98afa21a264ec57b107e235c30d866f0a7e150c25e84f910d21cb422540519482000c07e80fb02d603140278001142a01446484c9985820ce41844c7789de15c4631c61b0a7d311650f801d105a209c5168a6100c70e441c9806080a3008c00f80511452018c4248a510dde23c611886b112a5018e0288a2900c61ac648a896705e5018e011801f12a608c4377870514a231dc51c4051825601444088815109221145288a6503120bcc4b38969122a24344f58a0d10a61b7437386e10dda29645268a39193a28d415b88f11492228c41588270bf6180451e8a61148a178c2df4051942e0074179896712d2245448689eb141a01443588a5104122f3c0318ca08d67287c50b86b30f4718b431780788d67287c50b8545088e1b3c03c83b31191018e0cb8a4900c6299445185fb105614fc2b88a3c8d63214c36e86e70dc21bb452c8a4d147220ac4168827147a28b4530841903c61dec356405190a61b740288a511942065c524806314ca20a45268673114207fe3c686d280c7186c4158a3d09de15c429f4051988a214a001c16b00a2018c0678003018a014403180cf146228a40f687a3018a05ac07d80fd00a2018c06781ff146228a40f68c63102e212c4238a5114ca1ac435986e70dda296451c8cb9032e292445084e7141a24344d6882b104e14a451e8a610bf6160c2f488e50ccd318e5188a2903da031463141ff946228a40f681ff0f4729741f0c347108232620ffc3e10007013c0018001142a0a043d181fe87c328c451481ed07c132e651a8341074a0c12652c2d714590f861f08a511096318e65c882d14590f8650f801d105a20a45168a4d05820cec65c81e305d6204c4238a6502ba329452c871f1879018e0b5804f000228546488c631482014451480fd02d604ac06282f100c6297436e81ed01ee287c50b801d197a2944626804b14720f8452686f514b233045248197146a0d5c15b8248998320fc65fc57b18a50f8607b8a17143e0074626804b031232ac51a835704920ab41f04cbd907e1b746558a3506ae21ac43788ed0afa29643748a3880c7018c4248c4514a1253e31288c489c318bc3db807880c731140318ca084031dec407406394a2065c5248063103e19cc52686f9147211042bc854080c7294436e81ed00a6013c50e8025003e000c0008a150dae1b4c21284410f1a28e437f8a590f5e29944508a07122a04b44c4893f1282117c47e8901133e253c27080630401311637086ed149a28e464e8ca0871b0e3403048f1943e00742bc84e711e219c4407877d1889318e0b5804f000228546318c9099730b0419d830a98c729040288a2903da03f407d812b018a0bc46318a5d19721c8c5268cbd1976292265ec83f032e28d41ab8835105e28f4530857511c621b265dc83f0af620dc4178a2d14c20d4c470886c997320fc0c480f7143e285c00e8cab146a0d5c65a8a51189a012c12482ad07c2293441b8a2d195a15d441a8a3c996f28044d143e1907e287c50b867310de21ac36b83e1088e14cc0c38078996b20fc012801f10de21ac2bd857d11b223b45248a3914ca296426d8cb38f2e1194658c8a1195f328c4c44cad86a621ba655c197149232a62bd883f10de21a41a988e1193f28b464dc83314c1319631385f498c72904012801f1942065c5248c63109221145288a651052293442989eb13e624544878a07131e228435a8461193628e2631ca291482) (ReplayFast.packedGroup 6 0x1564293810314ba292451c8cfb11c23244530839719ae34ee4198a2c99f721046738869145a1c8462e4c9191de235c51a8cfb14c9119e0b5804f0002285423382ed192134e6265880c9a6f18b469ac7c3118134ce22086d09a63227c697cca3136d258e0118021003e043416b89631269138646184e1118934b6426886c9a570a5403c49a5934a34a63278d27921a26ea671c70f10d1331e21286b688cf119c66344b38966227a4a2c9450a8e20fc011801f1a4e28e42b58a4919aa21b436e835719c5349e41f88691a4b008c00f86dd0e5a338a691c34f10d9328641f886910da1c841a78ca092c728044b14ced804a007c36e8ced08ca136c52c4d218c2214fa68fc8391459341641f857d1a09344e6898c9714b9344e2a38d0f907e21b4434834f06ae28b451481f914a21c2462e4cff8a8e344c2a384ef18ee1504524844119fd33d650089c68eff1dfc03048f18046007c41f886d10d20d5c36e88f1145131be5f28952989b316c2208a5103f228a4626835710dd24ee4e0893a8d63008400f810d0d6224ca2ffc83f187d159e2b385610bfd315663788a08adf15ac2b785ff949223bc52e446794622904001816b0256031450f8a17009e287400e8001142a17fc2338d0f072e31541cc8a65025a211443f89411202248c03284ab0d7e230c462861b0c5e292403c856b0ac20a4c51c8a3d06e6316c21c8bf88d7f33d452e8845194a235446b8a6114b229242b5856109a628e451e8c5b187e109422085fb0c4a294452287990b9a192c35f8d1d989626da689ca3d0ac215945248a390c36344a68dc8690e4e1c546848a5914a21e5c4504d1999ea297442285470046007c63b886914921b742b58a390e4e1cb452c8a2912f308c4154895912f20f4a68bc72710d1342e41f8d0a9a1f343c5184c8f8ad615846474d15907e332c4518a510bf6344e22085429a231e8435f4d0f863a0f3c35889729a1b29242b08a3d1a1730fc2fd88a31a132834486896905e5341e4b38a0912e5119e52085ff1462000c06282f108cd2fce41f8c3f10da21a42fd8cd917e5340641f85471a0228f42b28a391a0b31344344d01907e151c63b88691492313467fc56b147131360f68c4d19fd33f648689ee99f3151c42288b519ea14fc52e84ef11ae28f42b08a4888cf151c18e8cf91a0229942338a61104e297441f8cfd09de32ea681c9f112ed33f61e7853f12e617ec66c446783da151c18e83c508ce297441f886910da2fcc48a8a0719da296445188a10bf61e5c61f8a51147a31342b28a3899db1c3c3948cfd14a12fce4a98cec88cf151c07b8a1f003a159c2b6856f147a292451c84ef0bd2146c28e84671022226c0ae8bf288cf13bc62d853f08ce18743388157034d34062a3831d004600844228cf514ba0f3c4ba8977121624344b1895705ae28b4434886d00a20d4c5144cff94a21cb467ec1f9145133e618e8cf914ca325c52e883f19fa29841e78973122a281c45185fb187e32ea67ec83f19f2299418e88e11492158451e8c3f0bf633ee4518ce9940e24544b983ce992f151c2b3856d0ade28f45248a3909de33a42f4851b0832325a67cc1ed0a8e0c740118021108a0f3c4ba890b12c60b5c5168cf514ba235c524856b1472313452881f9145233de3968cac99eb21142b3856d147a31dc5244ca591a22334524856d14b917fe518831d000603dc010801f021a24dc48689770bfe1e8e1cb83ce8bff24dc48689bb12ee24d44858963126624544b3812b19ea329453085ff19ee24d44858963143e285c0118021108a0b5c516887f0586230c462837305261e8a2ffc5ff19ef29944cdc39d05e517fe1e2816b0256031450f804f143a008c0108001142a21141e782d7073228b4096894112020dfc4918065104e297446a88d714b229240d684d3133619342ff8a44994b008c0108381194933d61788cf3926e33c64868cef92ee0f3a676c05114520d4c3918ca198ba28b2028c6dd0046007c0fc823514a20aa43878a588007031402880cf000628d451883a5194133ae3948a58994328d45188ca114ba21041a28cda99d3209c5304cd9922a281c4514003832e292402880cf1462000c07d80c50046008400f8cd9072e0f246228a5d1082335c516883310720b5c5308a3d12c623842c2890b10da25541a3822b1451336e164830899b3065c5248051019e28c400180fb031203dc0628cdb188a29744208ccf19b229844188833147a28b42c28ce7867e21b266cc841143e338451688371072293466c8a3c99c3210450b801d0582315c19f829510da21ac2c28a3d106a29343848723043600540da82eb07260302667c84111ae23845328a61105e20c44198a4d147a28b42c28c57067e21bc67087091452333c5284ce585d21aaa671c231145125e6487897899c31b7446b8a65041e1cb45288a39199610bc5078cdf981e1aea66ec461145210bc1078a5099b7065c5248051019e28c40c480c5143e311452e884119ae28b441b8833107229345308a3d11c233662c285e910d219ac33887210e3612fc2754cd790820b0419f83089993243c4ac4c738c46066e24a85c480a301440cd8a5d18e6331e51a8375145a20cc5f8419b80a220ac4168827147a28b45308cc703351e063c08060998f2904062819718aa2924532884518ed331638b8ca986ae21aa639ca410312))) (q (q (ReplayFast.packedGroup 6 0x7c029857b0aea15f45248a3d1472065c0868935126e24e4485890d121e268c4dd898f0a0e17542e48a61148a237c27b8a5909b6193422f85fb084a1512029c0030042007c0298a6511ae2924293c19719e60432029ca41000603140298a3d107e149c4bcca4911c225164188a608adf0cfc4374527804a008400f8197021a24cc49a89151216281c4d185070b92291427b853f0bf6228a029ca41107e000c0628021003e13bc61f85410bf610940298a390a4e04340cb8a4911d62964012801f1146281c48a898908c21b743818cab1451149e66c893281fb0cfc51640538bf613bc010801f1146281c48a8933021a065c52488e10ca6298428d841900a5000e07e85270005159e0a183728007000c52e8c971481040e489895c800729040818547018a008c010883f000628d42b38d23145a1afc518856f05e2251235fc3451a5915be2a380c50206159c68988f08acf20fc2a388ef11b223b42b785671492299452c8a39147a323c62d843d187e294421285fb0acb1e5c44f8a07141a24544868953139a12445188c4d0d7a3494375886f06ae28a2248c345092221bc0f68d24800b20fc62682f28007290441f810301fa151c0628a1d000228540018a31000a339c51686bf149215945328979072e05bc1cf80d9125e0b24482830f124a019411784ab0c1a2454503896117e729444c2c7a5113d258650f8a17003a085c10a89608acb20fc67f856492f3151c69683471452159441f854710d2008c00f86dd0e1e296415483d3196208d24abc9f112ad159635f8a49107e151c67380f7142e007467d8a390aca28f42778c3f0a821864225801707e6147c28d85eb017d1afe2a3856b19f628e2002c0031462290408180fd018a000450a8005072e05bc66b80d9145a24bc48289250d7e29946528c9a8d7f0e5c66b8a2d107e151c50e8a15073e01941178915140e183435f889e92c3327403c46bf907e1e943ce8a5114b2323c4758a488c1b17ec3068435938a14fa117c02300422582002c00514ca33e46528cd7193d00160028a2d107e08bc514843514a2323c65a422f907e08ba21ac005145a20fc011802118c229242b08a3d187e17ec64a88a2845f151c1a3886f0e463172002cc57067e20fc2a3886f0dba07b4011801f188a28a41188cf112ad000e520883f0a8e031450f8a17000600141cb82f1073a299443f8cff118a230c528861b0c5e18b452480790ad615843db8a39147a296462d842510d208bc3968a28800b20fc08180fd0a8e03140028a651a0233fc68c8a51147a15842b28a49147221a430d87270e5a150c52c8a29084a08ba002c1030a8e031421a8d0517e6001221ac83f0a8e346c68580059472159451e40038196290441f810301fa151c00180c5143a001450a897905e20e741cc8a650d7e33fc46b8ca511aa01945288a4914c22964492856b120a28e44c28435199608be011801f19820aa41178c230d7525e641f85471902299467f88d7194a23545288a4914c229642b58a3912f2332e5148cf71a7525e6011801f198207e44bc4cb19a06255a640cc81145a32c465accb5149132c641f85470ad6158451c8a3d09de30fc2fd88a31416242c4da8833106e298452684190a36171c2f185a31489320641f85470046007c6228a29190229446478a4911d6296415483d312e625dc48a890d140e255c68a82350e0628e2640c83f188a28a40fc8d0d18c3332c4758a0714b22454154897307a531162a38cad19ee1c8c51c8a4d0ad62924470882f14c11e8e3d18cd6938b13dc52240038006119e6228a5c825b1064352404f87b23262001c00308ce149c0678a31018a2104027839719ae28b409684df946a04be1a28d42825b0ca44b1404f88ce033c51888410006149c0628d3d0622013c532812d128228d41d7812f19ae0c3448a8a2d13920cb443584df145125061888841004a007c1948331145a28a462b820f10d6294436e872d147224fe26f842f02d732044e8412d9a7a236451a8329145a0ee466b404f818a05ac0018467019e28c42938d3d06222104027812d1247350c51a49018f2e1ada26fc6dd03da083c3968a51147210bc35d412f8622210407b898909be28b41968a29025e21aa26fc9c51312254c42080250046007c1608c5719ae339c0f683ab10d61b740978a29045e137c52887150e121c3c51c8a4d14b211943ee868e89bf285c012801f003a1abc10d8015036a0bac1c480c10b123182097c6dd004a007c662872d18c22942096c3111082009400f8329066228b45148c57041e21ac52886dd0e5a1ca451c8a59085e1e5c6588460809f34f41888841009e28d447788e311da29245308a590c0a228c5038915136e193432484db0baa28e451e858910de1c84029c82f1499013e69e8329066228b45148c5719ae083c528804f1146332c3028a48809f083c5288a0d121a26b45038915136e25cc029804f143a000450a812d025e24fc4a084ab11fa24044cf892300ca0f441508a5911d62924302864d09be351e21785289a7b008400f810d126624dc49c8915121a243c503897712b2263c69e8d4599ba34fa6a1c3a519b5350610786d299bb21040128023003e315c19f81ed10d61b74692823119ba28e2670cce119ad34fe4b18a2c9a7b0f3c51a88ef11b229245328c918c0a228a293c0cf146203142a3855b0aaa) (ReplayFast.packedGroup 6 0xe3c4a08922871f0c44420838f145a0ca449143d189b619321c7c38f19ae315c1cb83d1146a23bc47188d911da29245308a6514b218146488a07122a26dc326864909b6175451c858914790f460f682c110c20c4407b83311452083c52883d11492238421a8a6087a30e5c1608861086a298446f88cd14b229943cb86051922281c5068915121a25cc4db89cd0c9a1ae43ef83d0886b287c50b801d106220bc51e8a4d0b12078c02582eb049602f41398060871f0e3c5168329146a238c64d438f90820c444378cd718ae0e3c514833107b228d21c7c6dd1082009400f8cf70e2e28e449f8a5085af2724504898881b300040678a311082000c06280d905ae137c07b838f032e29242c28a3d1a3e33844a2438f8042007c0868939121e25644c78d4485af28c442084df1082339c51680230042007c4368869068e1b74514895f0552296438d8c5c81b328c406c8a4911c229844198a2d19ae315c1cb81ed199d0366518884101b2065c26f40fd9082013a06cca311082137c00f8021021a24dc486897714621e8c69f400589ee3482000ca410006031400080fb000a03642ba8a3d1a3e0c4441f886b0dba03f451a80d90afa28e42ba8a3d0af6292407b80250042007c11e85071346242c4c5846509b62964394870f1452334c1908a30847b175462840fd81b215d451e8311107e0cc4514886b0e4620d452640d9862220fc4364005800a15ec2ba857d149228f451c80fd146a0c7419480d9146228b41cb8cd681fb009401088e311da03f206cc0050af629242ba8a3d0afa28e411e8a65063a0cc45188a2918d60364528423d804a008446688d501fb298452c85d509b6269428340d980a6296446f894480a7009400f84db0dd232ca002c83f004a00840028a3511de238c46c88ed149229845328a5900a628f42ea85071346242c4dc86490bf6180421a4053800a28d4188883f004a007c2778c3f0a8217ec43784250dba014c51c84db08c21934693898c80a703dc38a872d14520c841968a3119a628b2002c83f143e285c00e831d06520cc45188a2d1452335c62b820b040e2f3c2a0853f0992061403c4001948220fc00180c5004a008400f8005000215ec2ba857d149228f451c80d9072e08f451a819701fa04340298a64847b20fc11789a3121612440978a30845f287c0128021003a141c2ea838e81fb0e5c1ce8a3119ae347a06cc57d147215d451e857b149208bc53282d7146a009401080d901fa141c4d1890b092228c4359823c892320fc5df846b931625540128023003e1b74676823108ca28a426d8cea845f15ec5248575147a15f451c82d7146a20fc0128021003e036407e85071342268c48a890b140e262c45185fb0c82180422f8a45084a13dc2a240fd8baa2fc206cc0250042007c08689351216268c28385d514c20e2c69f4001800a290441f8003018a000451a8d230d7e28b451880d905e2265c41f80250046007c2778ca10a8221b44348a39084a0d5c36e8a2918fa08c206cc6bf1462343c4784001800a290441f8003018a0094010801f01fa28f42488397000229942358a49032e0434029c9351216268c28385d50b9229845228873129d0006062800314820014248816f072e20fc50e8001142a0e7c1ce8a3101b2339c4978a2d120a08bc492891500ca281c255860d17e620fc6738a2d0592014c187446b907e287c50b861b0a7e150c40d8869118a230461686c502ee11aa248c0fd147a20fc4368869107220d45168a4d067e0d4c3848a31145229440fc87d70d610b5e010801f0a4d03f641f80230042007c2778c3f0a8217ec4368961121e24e44b2810d032e292463b8a6509220e7416b80fc92c320fc43486dd09de15042128025003e25644c78461147233ec6928d051461124621284908acb0fcc225449190d21b74012801f0aca28e4248846081fb03f4518456590d21c543968cfb14a228a451881f91a350016520883f000603140128021003e00142b2857b0aea15f44328a49147a28e44b08a3511c623644768a6114ca271452c4961872e0094010801f032e043449a890b1346141c2ea8a61119a29941ce8cdb146115965208003018a258451a88e314c232ec4768a5911b229944718a6111de292441f8a17004a007c2778c3f0a8217ec21284c90aca28e426d845f1312263448a890d140e26ec32285c70b9a146c52283f30896285c00e889f0f222fe44428c0114a9159641f8c3f09de150426484250bf611042b28a5092c3290441f8003018a0094010801f12c2299446b88cd149229840cb810d126a24dc485890d134626ec4b18c3f147a175428349638bf6189432485cd14892586002816f072e290441f8003018a28740008a15073a0e7c51880d90592335c497830f145a2414492822f00ca2454255860d140e2614528805392c229240cb8962800b290441f8003018a0094010801f00a628d447788e311b223b45248a6114ca296400285750afa28f451c89c58baa136c28389a31216262c4dc845f0c8a10942fd8601138a1512002c83f004a008400f80051472136c6228a3d0baa141c4d1890b131626e422f8645084a17ec2a14c4589b620fc012801f09de30fc2a085fb084a117c248ccd91311001665d883f187e316c2fd84c91146281c5068915121a254c4b48491000a28c2029ca41107e000c06280250042)) (q (ReplayFast.packedGroup 6 0x1bdc5a349418e061bd4574493f807600fc2a28a7e912b22545cb49358dba00ac0168a3b0de21bf45298a4f125f19cc3544923865a010c086490596ea15d45b24895969a1bf457747a38f462d2437e8aea8f471b8c3728ae08bcf179c03046b3875e21cc4624643887e1b42306c81f0a3d137e3d786d089671c4436944b193c6263a22fc7b10da10f2e10a830a85df1974093423d8bfa19220b5c39d1141014e1aa886c80070d54435400194ba000451280030622014c1778841146208f4438816b145a20dc18a8a4d0e4628a20b5c8710dba20ec532883d14a220fc5208025003e12c42598a3d106a293438d872114b228e43cb842f02d61ada11ec83b14ca20f4528883f1482009401085470b1a164c2c88a3d1472292441c8905085e18145168a350a5208f44d58cb70a0d0bbe1888001144a0314012801f10d621b436e85470b1a164c2c88581147a28e45248a41107220d45168a4d0e361c2452c8a5109b610bc2328989122a272435d81ed05de1aca117c1ed0615036648a89a90a51014e0018a5d00a603644208a31045e28b4419831314c2238c51a422f80a603644208a3110ae204c1888001144a12c451e8831106a298452688e3146a0c6c51481e3112a1a9a029c053145a20dc4198a4d14c21c8c4718a29064e28d2029c861018a1e8c51e8831106a298452688df119a238447187210e1229645328a49146a28e4528860d0aba014a06cc311000228940628025003e21bc2a3858d0b2616442c08a3d147229245208839106220d45168a61149a237c46688e314b2299451a84db0c1a014c3028c9114a2281c3398915131226dc4ed846508be19343818425079628a436881e30f1a248c3534051994627f2001ca5d000228940018a2d01b220e441b8a3d149a1634028886d10e2210441e883b0dba1c6c3908723146229445328a59147228a40fc8797045e308c35c4051800228942c680c5004600841a4835906b628c451a8a290c8629040288869107a20ec5288a6503f20e741798c8512cd014636e87210e12014451c8a5112a610bc26f4643907e13bc43485410dba1c24028842514a2254c26fc1f9122a272435d422b8f5230aa028c023003e1b7402840d994ba000c5168001144a20e441b8833147a2934530858d11be233447088e314b229945248a3501b22904302822b09be21bc40988150c86106451c85511209190e35288930a35137e39087230e1228e45148a510aa210bc26f85290d7e254a115c6050046007c1a4835b10b2218c5188a2912160e741548a07141a2454486895312e6276c4d6823509be08ac1e9870314a207b451c867318be1b4c20c86430f1a1a94491c75b0fcd036651a8001144a16340628a1f142e007441f8c3f01b221bc3908723009a049c092815702f206aa06cc0c5107e30fc2fd8001144a008c00f834906b628c451484ab0552281c48a8953046a137c38180d89217181425546b1873a0f32255c39d114508be011801f03f21bc4118400380022894012801f06aa12ac11784b30d6216342c98591000628f451c8a49146a20d4526890510d61c8c38d87091452296452884df09b610bc4ae845f1226264a482c841107a20ec5188a5114ca0e74478c42f0c0a32443efcc710a511f5e4f889ac8d630d54011801f10da21c4420883d09621b745188a51147a20d452687230e4228a451c81f9085e1aec611823089670d542a3886d10e212c451e854b096508be2558001144a0314012801f045e1ac442b858d0b2616444308a3d14722924418883514c2293446f88cd11c629645328a3509b6181430688a300a6281c5068a51122a2434339898912d2119422f8703084a28a436b81ed041e0bcc51846b1800228941aa86b1149223845308831147a12c43d1886e8d6312ac1178001144a03143ef87a3147a20c441a8a61149a237c46688e30e421c2452c8a650d6228d23d1c001144a0d540628a1f142e007405d81250fae01343918bbd149a1e8c28e47df86aa21bc420883d107612c45188a5114ca28f43028831106a298452688df11c6296451a8797073a227c0298a07141a28e448a890d12a625a426f82f3145207b45e0422f800228941aa80c5143e285c00e8547045e28f405d812502461f5c51c804d0aa22ef452486650a391f5e1aa84b110de02ec3908479149a148c3d1c82f112e2982117c54912f1000e0008a2506aa1e8c062858d0b26164451e8a391492000c11747a390d621c441e883b0b1a164c2c88a5114ca28f451c8a49085e08bc3028bff0a511afe50489a888d7349c32240039346269c485890f08d6000c51846b398ae28c2028c0510461137e011801f0dd6149a258c817143e007405d8c4904ee0baa255c001144a0d540628a410b0220fc436886f09be12ac53088df119a238447184b114b229945248a35147a20d452687210e121ac651c8a5100a618361cb839d19ae28c2293c2a90469137e520883f000228941aa858110de21b42558a6111c229242588a3d0aba12ce41a8a390e422932258c83f06aa160443680bb09de2eea255c83f000228941aa858110de031450f8a17003a20c44178a3d149a02ec3918721009a0492248c6e708cf10bc35b4435816e050c051438f90fe2312000c00108cd03ee25884b281b33234528400392b2263c66e40018002033c51888410006031406c831101f6) (ReplayFast.packedGroup 6 0x2ab46808bc09a17015c30d8625113217d2680ca2305b20b94412851f07f21072610c0571a02308430d86250be530866858aa5184234845594d8d8b022a5a6c5c74906e536262c080529b0f22644054d8581160224406889310113606045808911be35de387880c9a43022c044882b156a237c41a8aad0e360802610c057184217cc2d58d0109ee2aac55e8d0b154a17ec2e38d77153e21346c08aa319d6213455e8aa50bf615f46be8d21155d360e3408bc69a431e5c44f8a0d121a2734690808b010a120c4378425068e1adc3758a989b0335b44db8915140e20d444f8aad0f222ac433a8bc69aef2af455285fb1aed35fe38487ce9aef33ac6bb8aaf1afa2a8c6b689b7122a281c2558a549afb022c0428d7b88821c542be84829aef1e5c44f8a07141a245448689b7139a35b45518d7710562ad441f8d731af315f44374d778f2e227c5038915136e20e454e8ceb06aa0d3c54b8aa11aeb15846874d738dba1cb46b8ca991adf07e435c4d6d8aba358626d864498432af46808aa50bf619443298d4f156a20fc43688691ac22abc6108cdc9a130e7468484aa9ad728346b4c9f112d130861888ce700a6348c1a98a9f152e2a8454c839d106a2ab4390871b15462acc02187971a5a30844534d67941a35964f889cc9ac320fc6b04d6384be1d5a6b0c8691abf1c2468f4d5d90ea1dd43a74d5784022ab26a7c82b154934fe3cb8791155e2ac433d874e9a7b0c7c6504d0b9a02015c2fc86110bed3406552806b00ce34f402b8d010bf218542fb4d01954a340441d8cea9a03342c680491198a224444f24d1b80b2288c0dc81e69a172a9441c82c315393406033806b1a3618cc2d68aa5154e2aac2a48d3f1a9e34042fd8a6d144620944158839106a2ad454e8aad119a19dc33c801b1aae0c441a7835506a60cfc5508a9715322a7c0678cf31a16356e4d88d59938225b26abc86b0e421a542cb80b105d53556044808718e5354e00a80170d0935461d488c2985329b4511867d1851346e55286511a35353e035806700ae16ac2fb88730c753536043808506220cd46a5c127152d3526406880f0f5e1dec55786e11559351644c880e9a7f2a9468dcd1b19d5349e69389ee9a3701ac03380571a36194c31c88cd0bf1346e5528d1b10da01ac033883b1a7b18e431d85df1a7720c455c4d1b954e2a942fd8d1b0ca633741888ce706aa0d4c1a78a9f152e2a6455080cf0a9e14ac4d489b1122a24444a9896d1a7621a441e883b155e2af40fc839d05f134ee6908aa30086347c696c6dd0e121c6c5578ab303f2349615482329a431c8468fc8351559346e5528aa70bf6171c035806700ae2aac31c85f90a9223346898a9d19ce0d541a78a9f152e2a8468cc0cf032e14ac68ac9a9122a26dc3244d1390722a92687c1970c9134361a28aa09a1701a402c82f705ea07e41cb839d155e2af441e887f18d60dcc3dc82609a0b021c042806714da03bc07a833d0251339e4208ce69a071afc4f54d018b4e015c67fcce10bed33ee19f8a9e99f32a7c679c0cf0a5533c62418aa299db20b455a4ce199c22a92675c82b1569025e02b8a23012e030a670c38119bb20e454e4cdb922a26a42954cd390f620ec46188c111360d8403587550ea216a42018498999f2a74665c2c31049330615487e299770e5c66b8a9e996f022c044805911be227c3c4878d101132d63c686b699670d1c4a74cb18f22227a655c78d113d32961b3882499430e2c5504c9f86a621aa64ec467155d265e044808506220c944cb4c9b8dba1c3c6408aae992f085436b4c9580ae32521e8c19707a1325628a85f2991f126c2e24c8d90e6233c44d4c8590e6226a4bec8371429244e489897c990310bc63ec7a10d6d31de302889e98e70ea41f54bf3906e2fca635c87f118531864178ab898bf0dd454e4c5d832e0cc41ea4c5989b61f82628c4db0fd531363d086b89893021c042806714da02ec175811f058e0b0407a4c458b8e101c2904c01858a0b1c00d468d8d1a2a640e88bf397e62a725ffc83515492fce4178bce97e31c3c46f886a97df259c055ca09126502a65348a1f00f602a40558be697c30dd45504bcf87022ae2483c907126d1a360e48089010a1a345578829156a1c5c1258353178320dc54e4bbf8afa15d4551840f15492ef61ce8bbb85e6297662a896893f721dc2dd48ff93f623fa52cc19514532fbc032426384c60f52346cab114522acc3c7868c94ab0dec550468d8dbe07242a38089010a20a441b88350d1a2ad454e8aa506a616242ba858504862a8c5538aab03da10bc26d8a498d72291616b845c948310bc26d87e1147b276c51cca0917c128a60e48a28946b1e840b54a31831e0e6c1e94a29811202144148837156a2a743948a2586a6092a4c5c089010e0cac18c898b15412876550838b153928561c08a9c938b0ee446149a7939e033c487896b05ed26960458089119e316248cc91900a9268e55e8791156523f62fd860111f9265e124820f153d265619b8a9891fb16ec55448fb91fa23ea4c5c98b153d263e3ad875f101e2aca4c5c3af07d525e61dc8a9e92cb220427b8c728b5f209420084990b5e226a4b1c9f9132925861fa842092bf06d418082ea92bb13c42df4959813603b24a7c20f049125163d982130da5250646088c5076630b222fc44708bd225644a894115c2)))) (q (q (ReplayFast.packedGroup 6 0x20b40cb8a1c9a5f34bc3244dbf8ef6202a694cd6b05e9234e4d288cf11a6214c5598aa113de136c0cb8d289b7b065c3248d279a4e214a192c3251a422a7c359c6b31541265e19b89971531269636e86ed0dfe2abc4d28ab28d67234c3594db987d62a826dbc87300a236dc23588c51076363a6dbc0c50a8e019c536839707520ee45508a9f1a9a2a9c07985fd0b1a14ac55a89b1063e27044b682f49a9b15d46c74d1d905a2a7266dc9c1137d33460338a6d017602dc07648af80ae2ae4457874b0be9306e2778bda915f2ae43a58ab908d622bc43f80570bf213c460d88250586367a60dc87f00ae17e455c8c1b0cea366a60dc4f100a201ac60d8c73802e050c6474c1b94da288c4178c1b1559308623e8aa2921b29b451187490e82209448a8bf88b6316c40a1890d10492456411849717d60dc42e2446b80b2015c44b8ab908d60b0c1ca88d91b3111ae44b8ab908d61d2e46b8d9888d7225c43f805100d6015c2fc85f509e211ac46a883b119620944868017028617141b9874b09352436035806914da288c6148be90f9511ae44b8d99157101462e385fb18420144553890d18e62acc6a68ab508d62a8448a8a9f19a236ec54b8d1d0ca622d45558cd70aaa36e40628cdb136d347648a8a9f19a20b046a68ab5067e243441d8c2100a201ac034806700b2339c2c285150a1218cc175887d0b5a20941dc8c6b03760dcc3a4826099a311ac6688d1c922b11ac6108d4d156a31cc5598cd100a22a9c2fd85c700b2015c6db8653155624542aa8a971b760e5248acaa11a3a36e44db8915135236ec6798a969b77021c04283550b1a368a6dcc087010a191432484db032e2a8c54b858906aa368a6dbc051154e11ac550890d1a9a2ad441d8c2119a22ae42fd85c7105e20cc5568a9d1b6e151c43480530e422a5c2ac8aa29b6f36d4434886d00a61c843918311152e2a8c54c8cf3008626cc0818d2c9b6b16342c28a971a322aaa235c90d1a9a2ad441d8c731566334455c8051154e30842fd85c711b2369c54f8833153a348c2a3858d0b12161454b8aa3155633cc26d846b135936ce1b287569b4f23640448087075e36861a283ea9a9b33446d24d05863e0cd46a68a9f152e036c05d8d0498e7334455c890d18e623546cc4d1d80b2015c1ca4c7399a22ae44868051154e30842fd85c718e62a846d08a9f1b4a2ad46ce884701160224434886b101a151c2c685890b0a0d1c3c687af152e2a8c5558a99155e065c21786f10c92347435b4da18b8e30840288aa7121a33446398aa1157217ec6cc8ab9107636843d78aaf1b4e2a6439488690a8e16342c48585152e2a8c55580cf032e10bc324852f1b531afc4db4da783f2367443485470b1a16242c28a9715462aac0cb842f0de2192468e86ba9b432ae404580891b3a2032639cab90112021c6d08c73069e36626c8c833157133460288c2100d6019c2f185e90c6524360288c2100d6019c31c85dd0c7501466108da900a2369c55a8689907e3342028cda900a21a246c88ab9157a30842fd8d99153e13bc41f857510d21b744868541084a20bc556871b0e121c8c5598aaf15321e5c0fc889f1ace1af2486c575107e21a41888a9f018a366c38d87090e462acc5578a990f2e07e444f8a0d121a25a417b4dab80ce29b4087809101d936a60288a9f0d122af46c88ab9184217ec2e3806b00ce194c55586370b5216ac6d38ab5107e15d44178833155a2a746d4886f062236aa6d4cabd0dba1c6c6d487210e122acc5518aaf09b61e5c44f8db18fc236be5038dad9412276a6d5c83f069e0d4c1aa8aa115322a5c1ce84ab032e281c5068915121a26dc4b4864905e60bd42b581f9018a2a8c6458aae9b532acc03580690eb61d9c3af8aad15621c2433a87cf0e9d369e3448d911b4b209c55c4325810e02141888319064a2a7454b85771b4702ec09440518d12364455c80511b33209c55a4051909a1a2455e8d911572308427785fb0b8e01ac0338a6d144615d46cc886f10da194c31b85ab1b3a2acc47a8da1058220941ec8cd701d22fa4558875f196201444454da19572367e4198a9c9b3b1c6c6cdc82f155936663448d9100b2015c1a2833f07293656043808501c6364e1a481269b23308403580670bc617a431b4d0b8f1e1ada680cbf91049259e26d85690c89243e6cb83d28d13342c55980570c3618942fa887318422aac42284ef0bf6171c6c88ab5119a15d4436886906221b744878aad106e2a741a98053067e348c54c8a97153e2a840cb8689155e35f46804911922226fa344c2a903f2259c48a895312e6276c11683d30d12334e1cb8d950fc5243e36e8311119a21cc42287090e421c8c5578aa31532136c6c98a9d121e2a841a28359153e2a5c0fc856b0086259c48a893312a62624118846305aa109408480c50a81243e26d8311119a21cc1548cd313b6278448a890f137a19142b58a9706922a7c0fc896699a723343f587e90eb61e343c78cd31561259e4b389c905e61ae46cbc3971b2b1e344614d938e462a643908aa30622014c19f8d23152e2a7c55081970ad6010c3248d2d12ae26ea6c8c82d153a015c30d8625070217d2690c087010a0c4418f8335153e2a5c0718577024d342e02b861b0c4a17d44398c21108a022c04488cf1a16203c6908d8f956a20b450a4d2189de15d438d872710da) (q (ReplayFast.packedGroup 6 0x17cc4218105064a2a8c3858484864b26942b484db0fc2277c4f089f113c627bc4de885312ce0c942fe8aa6820b021c04285c7080e106428c8aa3134a15a426d87e113be27844f889e3131a27bc4de846510a6193c082831102522a5a3d3c06900d619d433987ca85d3058c559878d15520ba455787a7157a353c2e385e91556180444f8a07141226dc4b38aa30e1604b23d3ca55011e21cc02b80870116014464a85f315561e9c1748aaf10862aa42e38cab0d4a1c2c3628aa317a63272655c08f10e6015c043808b00a232542f98aab0f4e0ba455788431552288c53685c70832105c2868aa3104a327429d853f0d8a026c35381b9003532764d28087011632545558aa70bfa03ec429882d1a0a2a72174c163011e0144045808700d2015c03586af0f9e0ba42f98c9591a219ba174c06b02c601a435787cf10e61f2c559808f1552014453685c70bd22aac3d382e9154632542b2850d19362a9c2fe842f12ce36a42944c9b908a14ea64ac8510d4a1aac398892983c63472174c8730116021402c8a2308321a94355847d0e4a24a40f38c9507fa0ba428f4c95944629b4035844f0036211427782c7104924a60358019036e12643ab47a7944629b42a98569154e2a8c42284ef0832209435286ab178a1c9468d41638f1a023c55480510116021c02b85c70ef6325439987a90f4e19d455e8aaf095e2ad44948aab0be6058c2b48aa313331c74096492991ca19ba257c77b0116022446f848f8e36203a0b1c60114d20224042807b113e28345058a0713e2280450489cd13de26d44db86450c92326c42983110d721adc2d085a303da12bc1f884a102c6123c4cc8971125201940fb8a990e3e092264dc6dd0dda1a9420c8aa2992b1dec3c6808f1552022c0448087010a015c2e38c950ce61c1c3d786a5101e2af446f88e711ca2ad45508aab0be6180420c8519113e2a8c5068a070ad227c450489ef136e19240cb8a9702520c444298705105a2a641a88a9c992b1dec045808900d201ac3e888cf101e1c6c6c74bd389de14ea4f6cceb1549271e33981e30e1a1aa2498c8451181023e4988ab500ae023c2c28cfe93431e5c21787df113d262e067831d19e60e744bccd5b05e9140600a80190a0125265f289a09263052404749278622262c69e8a9c924b249403248c98f1a1ebc64e48c7885e14b2346c8c710222322229c08b01123512100c847077223120a4c82710562ae42f48aa4811f151c5548051010e021402b85c7155617cc2fa8c950292080408f85770b1616341888aa715462ad42fe808f157a269407d8852869b2a741a68aa081f721cc4f789eb13e228244dd89a912ce14a4559842f119e252455788431181023e2c68ab50aee2a9c2fe858b154603dc2a385c701f6023c55986ff1a4e259a047c5c70a8e17f43468c9102de227c142878d14d201ec6c286dd10a627b44f58a01141226d44d485a10b4614a425a808f085e0194557892708a627644738931154212ac06b468d941a281c4f88a09135a27bc4db852910a6115432244538a8e022c04489790dba1c1c4298aad13da27bc4f58a0113e228244e389bb141a26a4322889f0a52114c3c6880b0eb61dc4346868e92f3022c044880f101a1dec3c68aad113e1be45038bd310a5080655581490a12151c02885c7152e080455a85890aea2a8c55385fd12f228746a488df157a151c0458089155e10bc29489af1362278c4e089cf142232ac6c2880b0ee2326c5584cab99562af26a6c86707d5352646f808b01121c3c6a24a1d957a17f45118a6d1566136c32289bb137e27c44e089ad142233cc2948cb1153e10bc5588841155e21d433d8d831a0125e643988cd107623146ae8575154e151c6da897892931e3404580890f5e2abc2178529135e278c4e786b70dba1b8c6ab48d387522312359c0cf154d0f1e04580890dba3522100c3c7157a2a5c2898aab0a8e01442e3820115661acc50e8573154e17f44a4882d13e22a744dd8d4c8d6721cc2a389ef0d6627c455389bb0ae62114551832509b6234c32788c5032e35761d48aa084030f1c55e8873152e1424555854700a2171c467820113e6278c4e786b3154e15cc4228aa30a8a23044d284250f1a1ebc35b8aae8d6727ac50489a913de27c44dd85fd19e6192454f8197108e1aca100c8cf00a2022c0448a1d10522ab438e8200943b21442a38aa30b322694422832510a50f1e54b85131556151c2e38601078e15cc551882d153a35344df89c11422180450e89f113de20b454e85c7113e1e346a689b9140226d42d084871b0e2acc658882915622ab433a8d5c9b0f361436e885310520cdc556871f1531353632481971941287604580890b8e26ec50689670c92227c55981970f1a2a844738d86878f2aac3008851152e151c5538599129227c44dd83c69293022c04289ad13de14a4212847f0dba214c4148337155a1c9454c43c78c0228720a4c0c51b6e2af46a680fb8c02151c534807b0b8e03dc2bb858b0b1a2a9c5518ab50a5626ac4d489b1140228244e089b5136e27ac50885a312ce19243228c91113e2acc0a4816301f61e341428d8500ca1b74493885313b20f1c4a481989a9b36dc55e8601018a151c0338a6d0b8e2a5c6a68aa701e614ac4d489b1141227044db8a11143a2ad40448087192219241cb81971542238c6d04a1d8c92) (ReplayFast.packedGroup 6 0x2acc5518aad09b61574207845d05ea1d366ac899082c71b741888a9f084a03140338a6d155e1d34076835b153207e417a896b13c6273c35e880b02c51d36035809b01321d326ecc38b19b932266448d49156a2a9c02b85750af617e26eac8d910d937361b385c499132ae46448d9e9b6f23b46714c89811e37242ee8aab1a922ad40288aa7107e13dc29f8c8900ce29b40358dbb19a22a5c07689590a3e02646e68abd10fa20946dc85c50e8e36da6e6c83f09ee14fc04c806b1b9a0e5c3a64dcd907e13dc29f80990a7637346ea8dd791da348a6eac89d00d2019c03583c30e9937461e78d0705e91d364428c7306e620943a685c49b9b2ae441f8ab31b9a22845038a0912e63744188834f06a62a8454c81971ba70aa41e94dd190de0bac41786a11559373e4188aa49b9b2acc27b87970f2229545578ab1088a22046ab4c89811e32246e5c5dd1b9334ec5524c8995722a9c6a48ab5107e023c27b805100ae17e42ba8c3f0a7603a46448dc9157a21f44178833155a2a746df83ff1ae137262ba8ab9107e22744178833155a2a74673833f11ea1c6c4374c89907e15d41a2886d11da2acc6d38abd10de36544178833155a2a7438485af1911371e4f8898c983715cc60d4dc5955617745524dc39ad20bd26c2cc73185125be4bf896e9a0320943a7849717f11b2e047887709ee288c53684451a021b0c3658d849b83303c35b4dbf944629b400d8c69182d36e600b8099191d36de45789309b6b178c6d24d878e9a0dca52ac7970f222abc33d8ab088d729541cb808f10ee11aa52aca55157911ae028846b1189360e0f1824283eb07d422e4c69944629b46344d818ce635c616088249a9335246d24d618f1a1d426aec0431531355e5118a6d180220926a4c08f0bc6353a480cc2912022aba52ac39d14a9351628c81209837212460d4d3f8a521adc69ecc0f135d3276045808514da01ac24184850826113a047cc9d011e25f64be8aac99c720f4671480b811602243c6880b1b021dc455787a11561349e54c872d090534362a88d609a071e3469f4cff9ace227a64ec08f06c3318455640fb82422a5a047c08f00a2022c043805701f617d43378927011e03ec02b85f50bee2ae41b08051193a3662675c78d0e9d331e4418ab099570f641834c9d89de022c043866f00d2019c53688eb11de20fc61f8ab3154214ec0628833153a36ec2d78c890ce61c244378cad06220cfc54f80ed073a0bd400a896f043225fc3698a130f1a2282644caa3084a01a40338a6d00d62abc22587970dd2005c00c86b701da273419f82c113e221bc50687231142086c5e2c397060d287633a89ef910620924b3c7090da50d86028808b011e021c02b80fb0bea19bc1b08927915e2af21b0caa9154e0144045808f010e015c07d85f50cde2ae42fb860b104e20cc55a8a9d11d623bc6dd8ab315422a5c1b08aa30b5f1c844d443618ab2262c54f8841067e21bc38489a1155d058e3cb8ab281f7225c07d41059a06214a07dc163156a04140478aa900a2022c04380570b8e19bc55585f312ce2acc49389a915461bfc26d85af06c203ec54c8aaf157a19cc300882d13de1a9c0f18a9c93df1d6c3ba8ab10f2236c465849a9811602146444967811602246df49278dba0d84557870b0e1a2a8c54c85af8116021c3378aab0ad2022407d8abd0c02259c4dd89bf13e227044f78a1110a6228c1888333072e36e21b0c08b010e19bc55580fb157a1e5c1b040fb8116021c3378aab010a21cc64a8931108e2a9c54f85fd0aa6249c42989eb01f6282455189a9083211f4212852886c3022c0428601113e283450389f1141227344db896715461064663847c82c704140478aa900a2022c04384af1566058c55883610b5e1b7439087090e462a8c5578a990f1e223c55584db143a21b45e28c9590e623025e2cab30e422a8c26d872315321c2455786dd157a180444f8a0d141e27c44f189cd13c232543f48a9f0552343250ec8cd11c62af45508601113e0aa450787e9134b278c4f0488f91c219ba2d7c361020a058c55884af1566023c554805100b2015c5118a6d0b8e21bc43488cd111e224c4708abd155617cc30089a50a1a16bc33986d30d4e209411b81bf178a079a2d7c41914da01ac55785650a7632c42d78aa6934b21a44708aab119a12bc0458085144629b403586a5090a207c33986770cf22a8c28f844b003614ec0598aa7152e154450e4361820a058c55884af1566023c55480510116021c0428057107620f4420883f157a2abc54f8aa70f22182c4d2866f155617cc6588a0d13e226344e68361192a121455186e908cd325636e87231ae10d86203841906c22a8a4d2c83b157a2aa441f8aa70c1620f45578813020a058c55884af1566015c449885511c232c43528aab0be616be5068407083227c4551898d06c31ba4192c55105d310bc26d845c82c70164511806b10ea1dd433a874f093200641fa838117f90416047805100d2015c5118a6d00d6058c3d38105156a0ba4192887506c21f3c41e87090d4a21a447085f3082e1434680436190ea01ac466883b118a0d841af85af0ead0c96034806b0f9a1f2c42188cd19050ba6034806b11261dd43e687cb1086320a082c1630f4e2acc3c6808f155201440458087010a01a402b806b0b8e0ba43ad88930eea19bc3e687cb1556))) (q (q (ReplayFast.packedGroup 6 0x21cc29285f30c4a13dc462893f183117ce46a8873107e20dc2708a850e361dec434889b0aea15ec0b085f289c320fc5fc897d10e62354270883f17f225f460c4c15807a34aa600c7b717f70eec4614bf990e618b460a4be9805200b428f4bbf907e15f468b4b818e361ab2504c4ef0aea14724bec4af12f9281e0c08544924327e449049cf87ea126a4dfcb810b122d0a4d6c02902ba1dfa4c8ca4f00c62c0a4b4c029005a14824a4c8291559249e1dc830e921b17141b68824919334f4294436198220bca16dc2e310d503ee07d808f0bc633820b1c8cd1076325207dc2db1566023c6e485dd15562ae40558163155e01442e380fb0a8e16342c48a97154636742178ab906c22af430288c911da2a840cb8649137626fc4f889c1135a28442978833192212ac0628cbb153923260458089101e24346cd43619572022c044887d1076235461588c510d6203c1cb875b06c227c4501888a86c30c444b489cd11921bc454c8347180e2a7a07dc2db15660d8438d80fb157a141e41d88d510d103ee16d8ab30b8e023c05581631b92177455583610e362abc2928507154610bc2a8808b0112021c042806900d62274302890d101e2024476878d0fa22a8463b8675141a281c35289f1141214644d689b70a5e1924062819701f52436302876f15621e843ef8c768a0f1c9c64e42db811e058c55780510a0e1e5c49382da8a130aa43f545078156058c6e485091572023c2ee8aab155e171c28348af955e1b743748c9d154516be0458085084a10bc6104507905e20cc5568a9d0b5e36ec5518a970aa2136c21786e90a0e1ada32fc2e70d5116c668d88248a13058c5578dc90b122a8c37480ab085e023c2ee8aab09b6163454b854700a2171c28385090d6e1e5c49345098dd210bc16d86b68a0f27244e78a0913c626dc4c489af08c614b407c864e85b71e343c7879715622af4440883b1181058e04781630bc60b6c5ff8aac881f288c5368c0082c70b6c22981630cf6023c440883d00a2015c5118a6d0bf213c44128bf90cf6220402c84970b8a0dc448a8c310f150b6e22982db02c619ec0478881107a015c283840f157217e441984f1199d103e33d808f110201445118a6d0bc61dd435286a70836103c27e890d17d5141e22982db02c619ec0478881107a015c5118a6d08d62a942fc88390eea2a7435286a703be10545fd8d56881f19ec44086d3081e3402235c5890b5d114e04785df1b950b6e3848aad18c21c2455682db011d058e04781630e122ab463082db8bc62ffa0b1c163156220f4055808f00ae171c16d8ab910d2114c47588d511da2aac2fc8abd154213c4302846b140e28244db8833153a36ec54b85551a1d11ae4758aab11aa2af430288ed154220f44858cb7153e19cc4428bc688a720f4558816305b6023c2298aa50bba21bc4578ab911ea0d3c6cf4453907a2ac40b182db1a75103e0da8bfa85b702ac047808b010a171c2ef85e315562a944348549119a237c55e8ab30f22181444f8a0d140e27c450489ad136e14a4686842519e1058e0358051011e058c40f88191b09058e0b18ab905b61c246cd42db82c62ae42a3883d0156023c02b85c705b6197c55585f90a12163454b840f11aa23b455e8aa10c0a065c32489bf138228444198cb709562a7454f88851b010b6e0b182db081f01640b187871572015c20785f90a261a946cd440f881e023a16dc83d10d62ae4047808b011220343d78abd05b62aac207c5dd1b9d0b6e0558089011620343c68ab90a8e015c31e86050bf2227c2c68833141a2a5c54e89f1067e26b467c4163811e178c5528d5f02c6237c22941638156023c2f18aa51abe177c5558547156220f4034806b1566058c4668abd0f9a18143c886d1113e10943ef4163811e178c5528d5f10ee20f45118a6d10d620d45568839153a058c44c86a682c70b6c0ef8bfb104902ae536806700a2023c5538c8910ee352455a883f09ee103c41281630a8a02ac2c082c912b1103e55380511a922ad40478163015632242f18aa508d6103c33b8d1e88d701440478aa709ee32246a48ab5107e058c2a280c50156160454b85470bc62a945118a6d0b8e2fa433a80e9155a2a7c5df846b0b622a74056831705ea252428345b187023222207c4f710ee20fc2a28581154a019c536806b1b7203b46df8d1e82c72a9c6a48ab5015615f40478c890bc62a94536806b02c60ffc22586731a3d058e6a48ab51912023c43b8aa7107e13dc02888251b9a023c55384f7191221dc6a48ab5107e20945118a6d07f62fe2055cd49156a32240478877154e20fc27b8051144629b429d80ab119a23140b1882506da103c5fc416380d232246a48ab5015623340478877154e20fc02884f700d629b4498853b10d21b1441083ff08961c9c2d887cb0e8e1712055c08f154e13dc0288d49156a20fc29d84250a7e031464485e3154a177c5558877144629b455e81631b2a03a454b8561059220945f48ab118522644557886d10d2339c3d08311068a1b7454e86b7154202b44e481970156041a4c8c897191124de506880b93e224da0b1cabd011e32242f18aa500d2019c6ec83c3112e058a365cdc1141d103e1fd85c482c72a7c028808f154e13dc6a48ab5107e32242f18aa50a7e14ec2128dd915420e7406285df155621b443483110dba058c3658d7d0e12) (ReplayFast.packedGroup 6 0x38ec5bb860b16d138ee300860516cd38e65c88b750bfa2e1271bc62d0c5e004a71ac4bf0992120a719ce1f07fe1502718c25f13f138be26c84d3145138b6067852e9c5702ec2bb851f005a105c70f4e2982fe0512713c179035138961498297038d388e490874e9c43132426284049c3f00fc01d85409c3b2b545688c21158d386e0c180f29c332e2c2e68b7c9bff01ac03386388ecb37fc5d38765172d17ce01585f29c2f136c02184629c2b13343e78e1380e618e2708c02b00520baa31ac683058a2092318c63500ea18c2707c07100da18e2706c4f30d022092705c18301dd38266ad82f69c0f060c07a4e058cfa1b42613cc2717150136042804c9c07380456e831d157d3806198831b158537fe3af8767172937f65c385cd16f137ee56580cf163137e600c81c31be712643ac4df18d021a0c00d4de59b7217d428d4db98a3e057c28d4d2d89ea2092678c0e9061131ce515855314dd30ce4ce85cd14552a561fa8de4951300541638a8895231d9c5814a8d807e00f436d4a79836e29e2545cac106922bd2544c0b7150f0bac13b81e8950b13c424b85a9083a146a541c58915031c544374a7f8b1229f6390886e94f71d3c137875894f309ac0f34a779a0e0f3253acbd10cea12643a74a71910a31ca00dca5b003529be5218a7a94db28fc53c4a6b946e29da531ca3314e9291e5318a709457292c5374a2194be29b250dca6714d5285e52b8a16940328ec50049e9945e27a24ecca2713b1270652989c0936b293c4da49b1945626c24ceca47133928664258cf092ff20f46194079944601e24b8ca2312fd252e51089708073009c01c402f943200ba00ec01d12950a1e0158db880fb0a1c6f9404d804e0132024c0270091012e013804a808b01f4018804480f3286c03c4013802601e2008c01100f1003e007807880372a2c00d4a7b94fe006a53cca7d003529de53c801a94eb29dc00d4a719522006a537ca83003529b6546801a94d72a5400d4a179512006a500ca7b003527a653a801a93b329bc00d49c1950e006a4daca85003526c6538801a933b2a0400d497f94da006a4b8ca6b003501be037801a80db01b400d403f807e006a01ec03d003500e601c801a805f00bc00d494b942e006a038c071003500ee01d801a800f25c4003490993b22422481c9e91205245e4f48916836728040d9493d940226d248fc97f127924764e089b08973267425c41b3929606ca02ac91d00a9242648f8054800f242400349039206001a61ac683110630d24fcc88313f1304e18d8d2c806700cc6094c0d806a3032655c03f195531ce27f8c72928300fc4a0491591022452682cd211a0926463bd899092bf0b2c4af44918f1e12426dfc35b1b7d340636f8d0093c7210c4f14ca98e4632a2678c2cb19e133e64258df0998b212c67c4bf986862fe21e3c8cf078d251633f8944986f20f46624c31807e30da0ccc67b186102be03f81988043008405741d38046074a06bc03301ad080e01a8202886f00dc21b4411804a104226ec08309b930ce33f8c32808b007c0224c1d903a3072601c87b180536e61358db8861b20fc1864df3811237ca6cac5811b2908ae43d822a8acb00fc2b2495980762562645c8491915113e01f844e889300fc224444d807e1132225c03f0895107e016841e809b00e40264c0b90fe302a274c08b09d113b604584ec89d7022c27540bf805202fa060c0290181030e01480c28577022415d42b981120ae215fc089057d069e04381a6809300e402441ad810e06b2025c039009506a604381a8985b00fc61640ed807603b2077c03b01dd03ce01d80f281e300ec078421f807a087a10cc03d043103d601d80f4883700b420d42bd81120af20d5c0870355087601e821c844300f4110421b807a086a5f5c88117d510860168420883b00b420e4423805a108a0f5c02b03d507a601581e883cf00ac0f34961805a25826fbc72310dd37d62ad8cf29be709a415e4df1859233e26f7c19706520f3a6f6c1610bf137ae6d788a09bd3133425f880c9bcf201c260880e9bcb1d643a782570f15278e3d78c6a93af278c4eb4de383da109436b4de183c2092a22fc84908bd34ce4248d329bbf212441249d5940227526eec84318d5376e41d8c6a92431dcc030406592420192142c8450c362312141c28505060bca6ecc60b0a512d562e68b549b97101c22e4dc189b636c463b49e193c2278c4de49f1819e0c5c17b8d5b0a5d26364f8898d08c523fe47f80069b7f1cb42c988709b7306dc0f54dad884a1b426cfc5c70c9136760f682f683f707ec35c4d859036204429f4d818f42227a29ec8150a7935f621c85409af320fc6bc4d5f907e21ba6acc4390a75352631288ca9a831c8c4354d2b8fc227266d689c893f30dcc0a98bf4930727e44c14d1f91021d42680c7970d7133e610783068def1bdc6604cf1842a0c3a61fc27b02a601824bcc0cf12f232ea186c181030a30fa182c30d102e0c12667c84b1a81325e33f884b192d32ee06785590a59315636588a0939b1af462a89cc996f0424083819715ce010c5a24cab889212f4265880899130a4c13045ed8bda018261cc3e51955308626d878f0dd21d7c3f04c1985d605740604bf9875a037c184497d987217ce01686a889c313842f9838114e924fe3948c9e86c307e41b086b68be720fc5fc88d512fa)) (q (ReplayFast.packedGroup 6 0x208c006800b001217ec30285fd14ce26744668163118a0a641de836d00f2131c2e24fa39f36171c5258a431046016c006800b0012221c2fc8be90b12163451d89d91f4620bc5274fa5875223644624fa38a8e207440b8821005a0034005800900561aa435587090e461b7438d88610eb627044d8801b085e010c26d84630962371c4de89df1d1a1f842fd86050f1a23045334fa18ece006a7cfc72d10dd3e764188a469f37208c4b48f99947e00340058009058620e44f44ea98dba00340058009149e3aa43848e6713813e5e26285c29f2b0d7c4624f93858628ba7c8c8230aea2fa27c7c17711893e360bc81aa9e5f15c47974f8b8eee01827c4c52d1f0f34f435d4f85885e1bc402186bb1f070b5c23143c983f2033c21786f1008632ec4d789b31992247c4b7823302160f2417c4f818e4e12127bfc3fd097a113a7bec43108662f5a7bdc13b0b853de627384829eef0fcc2274f7589ce19c27b9cf71157a299c5ef4f7190662eda7b7c811102e0dcc13683949edb09b41b94f6b83c61a9a380c2a90e021fa20c8c19107a93da617a8f5907360192542c88109e23cf42ee8ee30b7e2a142e144738bd2226c13d847300c13d9e0bc81a688e705640ae84729ecb2aac008800f14553d8e1e080ee978b22840f68bc49ec30cfc1834171806e246c0b84f5f93921f8a7aec8dd05093d6e0bd80ec896f19f433f8a1682e312dc0b88bd49eb30bd414082f69eaf083c1a38246928f23b44a34f558022004c01d4f53805200b42914f518a8213242b24f4f8b0a394a78cc4071e313d363058b6a9e97024405f4f498bd217745c14f4791de39127a2c10b123e26ca7a1c8ef1ca50aee13982ba88e723842f485230a3a19c43358815097e21a423984ea9e83147c234c4691e7f0fcc20e4f3d89e2177428e4e919d223a62641c83d19053cee6b284669e73187430c8e9c8107133c3374081810602043f44f37810e022c055866c9e6b055c3384f318cea1dd4015802d0d553cb67988f2c9e6700a40168a3f0bd2148a798c087011601443384f2f89de1472796c087011619ba770c6731dc13cae2c18f298bba13c47614bdb8af22f6a793c83d0e1e21ba21bc56b086d3b961658ee489ab136c2b58e8d09aa19342ed8efe9e4b0a943f54f238e121a9a790c331032e0f4a78fc3f508393c7677185209db31c2c76c460d8b121c8420c860d0d51245e217845c80ab245c02a4f079e0e1172758c1c91d613c6e21385289e3302942904f1789de15cc28d4f15903e1aaa789c4f10bc61472788c59314f93c3e35386ab1e1b1c8420d498589de13c471c47a58f4a10b436589849e17106428f4f09854a1db43f14f078d7e2622782c83d10822c7a781c5750e12357a540c5931501364e07185811b253c062be8bda950720f45414eff831a28a277ec4bd09d93bee2c48ec29dd33ba42dd4ef98ede1a9277bc4ff059a209277ac5511de7136c686814d0c99135e26b87610fc13bc61658eef8d062092776c93d0b493bae02184609dd305fc2e14ee7880e3a62772c211060d3b8e0a88093017d10de0218463086e1192770c70b1a65174e2e98bd49dbf089435e44d189a210ac2314edd832e0f3a76dca9d001e004c00889e896ab17545aa4ed98ce604b276bc4ef0a3d3b56071884d06113b4e00889b09da300445104ecf8e123a22766ca051d97336c32444d58bb213524a3c71b128502be4a38bd5015e3b26268864c9ca70d147294ec78aea16345644ec588321ab2743c84d1d0d3b0e20c851a97cf072c5f34e85908213dc2c08e849d83183c3ef89849d7f2c243cb8b049d7b2c1c3c88b089c7b210471e4ebb971a1e445c54eb98cea1a9a75bc6731cb611144be4ea38b263a8a723c83f0b02391a2bfc57f0882150275ac215088e3a72759c84d1d093ac620386aa9d5f2a7c54b8d95154d3ab62be8e429d571e5c59a4ea9949e1dd43bd8a570f22296a753cb970f222e52752cb370f222ce2751c72110d132e641f8cb89d270d6441f8e929d43164c7214e9f8afa1212717c7e30fc20a7c71742558d06095468f4e9d8026003c01e4e9b8cea1ddc3554e99808611923b4c6730e0e1a9a26cc76909b21f8261fc877113630fc2df4e97898a273a74ac27703cd3a4e2c0886c8baf1c2438d8b890f2e2e322e9c5d70ba6246a748c4b112713a3e384892e9d1b136c2b58644886f0fb421b4bcb909a2f2a745c4db0f221f82744c575107e21a2743c4ef0aee3a16071853e83ef07dc0f98bd69d07172c26ac4d50c893a0635486a504f2079a101c2a9079906be11a8233035e080a62ec2a918b939fe0fc8c4c9cfb2e9c26d8b4a9cf7131c24c4e798e121c6c73184db174139de66d86449ceb101c0e4892e9ce70864738c019036a25f2737cda91a192cfe59f8b570a962d1259fc5490aa22cfa736cc71113d39ae6488e699bde244c5094e67885e34fa732c71b0d4d398e3848721169139861ac8870928721044a14e5f9416227a72ec4cb0891396e3398709107a1b4272cc4f3082e101272bc6730d49395625e84e89ca721044364e51853e1fa2727c82106113936387886a9c9721047234e43907a390a724c8410b1a391e1a4886c9c8b163471f4e438e2a21a2554caa90026003c008899c9c8325bc1794e3f86b221b271ec34910d5261e165821a800f001c4c34e3b95fe17f457e4e399c72) (ReplayFast.packedGroup 6 0x297c175835306aa26c44ec83cf079a0aa40cb8a5b14963ccc4758fbd001a00240058ce3138200ac511802d0d76158c51f8831106a291c52789911701158e00680090016338c4e08d9f17d2290c40a842f10d21c9c5004351805a003400580090056209c414882b148e293c5368f5317d2226478a402794660034005800905ea0bcc013897719fa3e3c510898b145e28cc2a4802d00520034005800900560bac4138a471f9e289c1a889b103f2294c37d88531052158c5278a011f5224ba37dc6fb1fa6293a7e7ca33001a002c00480cf105629bc7f08a6c9f1f28cc17a898b145e1524014800d0016002401582eb06aa27640678a6f1fc228fc7ce898b070228ba282c5050c9d009e51982f3131628bc7cd8a370a9200a4006800b001200ac0138a5f1e660bac52583551dba2762013ca3305ea03147cd8a370052009c006800b00120f3c0c4812113b2065c7c78a4a9f930e045234f8f801a002c0048f8e9f5b28847c7c82710563f3a799c98b145e3e6c51b8a330a9200a4006800b001200ac175835313620f340fc82a914a6296c703c8eb19c5262e7cd8a371466381c533839d13163eb47998a1312263e3a799ca331ff6290c7cd8a371c0e299c799890b14953eb67fd8a431e66292c7038a671f3628dc8038a329317003400580091f92262c513858d1f59401e6b48a0d1215401621781f90f2e2732703ce071f59400e154900189b61fa2703d0011316289c2c68e06a0030024006800b1f913e3e519898b144e3e6c51b83130052009c17a80c5024206248004e079ff63ccc4c58a271f36016c0148027001220ec5f48fed103623347c7812101ea381c0c088c4a0033e6c51b8a3306260f3a76bc5771dad3fee4c58a27001a002c00488391ff629b27ffc7130da53ff6466839480ab09741b9404580aa01127fdc5771fc13fe614787509fef0a641e140798a92016c0048397118a230c30f86210c2a01e25f3c25d07760dca307c3130736035417a41cd839a2f9a215c60f085614a2799cf331f593fd63c888a09e67262c513800d001600242818f331fa93fc62fd88c09fcb05d407a4ec98e2e21ba4c5c00d001600244c58fc892d3292c006800b001225a461946038c063b224c5c009001600347ea8009001a002c4c58a6f1c53367c7d640799c5201e414983729b3f15d47f0498b9f3628dc7f88a4b032e28cc189854900ba016c006800b001214942aa80cf107229b47f2899d0bfa262c2958a6713661f5c41d88cd10e625bc4dd82f5072e231446184cd1c5218cc1b9807304c21d046cf889a9fe721b4434872306b93fc6004800b001a3f547f7c8391fbd3fb602d802d0052147c7a984f10be92fbe0848bef05ed3fae0fc842f13e13fa6476872710e13f9e10c86da9fa700b401586dd0dde3f4a1d1c3a301960bd27f2c02d0052178c7f1c4f10a413ef601680270dba3ef449a4f33801200340058a6d0b0e3cca7f0c4ef17d13f7e006800b001229b42c28f3292d3003400580090baa25a42788a6c891b0fbc2464fdd92de0bda7edc83b11850f761ee866a9fb30d646204fd7902a206c4604fd59066291a7e9c92f14a53f464148a209f9f3ccc5234fcd86f61e1a2b1c5470ac615a47998a4a9f37003400580091f361524014802b104e297c4198a2f069e0baa469c87f11a53f2e48983cc8a93002c004800d058627a4006800b001215247e4c82d14413f1e7df8a209f8b18544624fc38bfa34327d4c00d0016002438587251f5227027e0c82b14413efe4138a4692d3003400580090b8e17544b48a6c9f7b139c2424f8f9f1a3e3c0d54f938f6e1ed403c45498a923e4a7ddc57b1f7323bc6914fb78da21b5c3d982189f6b03840d54fb180ba009c0158fa7848e092c14482bc9f370dec5234f9186b621b2754c95900ea112a2a4c5491f223eb22a4c00d001600242a48ea9148e3e6c7d1c831147d3e6e411858517d13aa67548f9a9f3310bc6854ea98a9217a451f800d104200ac41a8a4f11323c3a2a4c817001a002c0048f9b1f46291c2a48ea9112e21b27cac129024a05d40d54ea994863e545338009001600347d18a471f32292c51f85471f4e20847548fb09f67351c6d48d6c9f33151c2c68a43001200340058fa3148e3e5453389d914963e9c164800d00160024519898b0be70dec535454994863e545338a4b0012002c0068fa3148e3e9c7cd8823104215245f4858d0a8e219c4ec85f31f66293c449c83713d11526410802d005628fc2a488930d563e627d5c02d004e3bf62408efd0909152651f88210a92219c7d54fb385820d3c519898b146d3ec64108fab8be63e622a4ca4b147e15247d38817104221a4754cea91f3320d45274ea9801a00ac3438f0f0e423aa451d4f958012002c00682c313d23eb47cc831114860b245198009001600347d18a471f2a23345258fa7103a205c411882117d216242c6854710ce28ec4ec85f3019e33cc52789b312de0bdc17a81ed072e230c3c684cd08921b5c4e0842f0dc634fa7ccca43059228cc004800b001a3e8c52382c313d223345258fa7103a205c435886d0dba151c7d589c11f3216242c68a3b13b210bc6a38317019e26cc4b782f51f5f0e5c461878d1a7d3eb641c8a3e9f570024005800d1f46291c466881710d60b0c4f48709106e293a7d4c1f913613e5640e8817119a3e527d3c81d102e))))) (q (q (q (ReplayFast.packedGroup 6 0x240314a5f8012297a5f1c15b03510d2e1a58d8294cf19ec42186da94bf1e343cb8a8d1381296e42486da94af18143224a5391a232121a0c341074a33e2527c0cf020d292e3938a438b1e21a251fc78d138928ee25f84e8946f1ca4438454991de3d3a151c17b01dd00a621785fd0a51009e313853e801b112c2a2400b8546073c1164009801200340058029149e224c004800d001615240148a4f004e0cfc7e84a3381d60c3a517c21b052e3fe2513c17507d508be062822e9447182c295499192ee37ba4c5c0c5072e0c224b4c58511ae21b249ac60b114522662fe852a8a9300a4527800b001200342a48892911f20bc523485f874a0c1a3fac8d910d517ce471886a8a93152470845058e2e3d5a08ac5bb099a1d3a02ec3c50729016e3df8629119500b614582bc8057232c3fa88c4805300b4015805d14be14140148a5b0ef62e02014c00d0012002c02e8a5f022a27042828f3114ae009c420802d00561f4c3c780290d5a1d6c2f9886b11c628dc7d8805b136117ce015802d00521ab43ad85051e62295c00680090016017452f811513821e3c0138347068a26c451b805b8dd60aa442f87e28053017452f81150a0a3cc452b800d0012002c4e0878f005227a401386dd0e461c844d88a3b00b60d1451b82a910be1fa426d8fef1495016e005805d14be045402d87230df61c8451d800d001226c436e85051e62295c4e0878f004e21042a4830b0302223c52584db0be6238c51b82a910be1fa22f9c009004e21040c0888f018a1e3c014886d0a8e17cc2c08a43085e342c69e852c8be7292c26d8181018a00340058009136227a44ec80ef065a010c6cf8a3f015a042449c89a50fd20aa42f9488f91c221b42bd859101dd217e0058009001a017452f811500b60e5c2828f3114ae27043c7802713b6328c1dc88a114cd1bee14a821a822b00b40158e8e80b7016c51b87d30a0a3cc452b805d14be009c016800d0016002401589c10f1e045435686a90eb6206440f86fb10be0d1c7d8485f83da0034004800b13821e3c01388411362086c15486eb052e1f8c4ef8d65189a2f8c53346fb8fa6002c004800d005227a401388410a920c1c187831106920d1c06289d913620aa437587e313be202c37d886917d2238451f8a4b1f5615840568cb68df7003400580090a8e1bec0218a010b1e16245258a3f032e02b408346fb8212042c05681971fbe292a08ac5051e62295c00680090016270402d87d300ba297c01489e9004e21042a486dd0e461c844d88a3b022a086c183830f10ce0d244ec80430df601d40c180eb02ea13ac4478a431496155421784db1f06342a37dc0090df5045651b800b0012003401489e914761b7401388410a9201cc08a8307061e0d2437dce2901dd04560058009001a00a44f483270552009c42081ed052e1bec08a834913b2010c11989531896313453388731185045601388410a92045418446fb8f1e23844668a4b14ce136c62689c90fd104560628027108221b42a38115148610bc7c441158a8e002c004800d005227a419380271c8e367c2bd89d9147e292c02180ad032e08cc491893b12b5016e282802700ba297c420854900b6002c004834511c60c1c1848d4110da21ac384821b00e60a241f5811501de15ec0d4450580160024006805d14be00a4270cfd513d10f3e14b821a8053009c2a4802900560cfc175405d801a002c004882d00b90d4646d83af118501e65f28c04804f00340058009004e28844c5805d945e0e047df4027804e151c1a8898b145e3e6c51b8a330a9200a4006800b001200ac175835306aa217c43289b113b2017400d82a9079e0e5c1ce807914ce292c1c0887f032e291c46283d512d217ec765897a879f0034005800900ba006c4c58a2f0a9200a401582eb06aa27641a989b1004e151c1a88f9b146e13845378d9f0af615f451f8a4b147624d40cb804309b60f3c4bb897b1016371c66d810d0a0a1192270cf9b146e00340058009131628bc2a4802900560bac1a989b100ba006c154835513b20d4451980cf14ee0bd202ec00d0012002c4c58a2f00ba299c7e4800d0012002c2708a6f1b3e3e8a270c4e1004e181452585851f4513867cd8a3714660e7400680090016262c5178549005200ac175835513b2009c2a383510956283450987d712260f3c0cb8a4b0af633cc521405d804e1524014802b131628bc175886510be017400584e1072e21fc6ed8c01118a3e4c3d4826102fe0dca270c00d0012002c37d84e114dd1bee006800900161bec4e0898b145e1524014802b05d60d544ec83531362009c2a383511f3628dc51988991496163c1e48a3a91330034004800b0df62704519898b145e1524014802b05d60d4c4d881f906a20d544ec80cf05f235a44c846fb931628bc2a4802900560bac0138867005a24bc52786fb1496161441a8a3e8df728cc1a880270a9200a4015898b145e0bac37d8a43001a0024005835513b2033c43288991b8626464bb8f9b1dba28da44cc39713c51bee0068009001613866cf84e11f3a28fa2b1c8d519c5009e4c58a2f001a002c00480270702291c7f68fa2804f00340058009004e3eb403cca331f3628dc1ce8a6710fe20ec46b8078804f009c1a8c98b145e15241888e10804f262c5178f9b146e1524014800d00160024015802712d635a4607897706a2) (q (ReplayFast.packedGroup 6 0x180447e83ff1552126c2df8683013225c2481c8311072285455c48fd903e206447e479f8b762aa23c2c1430b850b9607d881f1032204c43482e50d221a4c44d851b1b910b961728abd102621b443480fb103201a4033805900d62ab43cf8ab314aa366c55c889b0eb61e1433d89028f3f2ab4409886901f6207c393879e85cb204c43480fb103e0b94559871b0e4e2ab43cfc3a117fd0b963cf8ab90fa6204c4368869103201a4033806b05ca230c3c686c10f4e2ab43b389038e0a2ab455787d3069e0d4c19f8aa115321cbc54f86f7139235ca172cab9102621b407d881f00b2015c1eb839505ca14746e7479f870203ec40c8813113621a43488bc115591c1641b8eda8df3162429083a187f210721cfc60b15510d361bd8ab883df2a9c30d8f3682cb027404d882481af021c0428067132d034664e8aaf01a215342ab8aa51546035c4a4414990663b6a06bc70b1351034664e8aaf1e522a8c37c80c50e0a1b744a4870d1532059442989f5123a03440a48f1a81a31c1436e86f9018a327455789490e1a2a640b2885313d6052438286dd0df2031464e8aaf12921c3454c816510a627cc664834d0e0e2acc7948aa300d2019c03580d101ae06be4168eda81af25445578a9f109603145348a1f073e2a5c0648043120607bc0d782a915420e9464c40d19e522a8c64e8aaf0e0a25243838ab30856328c36e86f9018a1c3454c816510a627cc664834d153e29a403d80d101ae20b454e839f152e0334021892503df0a7c0f78232873f021c042833d024d03460628a69010e021403d80c901a22a5c49281270f3e0d0c452839f1541035e37c80c5193a2abc38289490e1a2a640b28a69143e23fc49680d682cb021c0428d4a81af3ca45518c9d155e1c144a48707156610ac651834d0e1a2a6436e86f914d201ec42989f313ee332448980d7019a010c492879f053e2294140823281af2a7c0628087010a2a5c06b812702de05941a18dd315410d3664e8aaf0e0a25243838ab30e1a2a6436e86f9018a3ca45518a69010e021403d8a1f019e03540698323152e214c09389eb19462f9435f834d02923c6c21583a117ad0d3619181f1133620b41a643a187421e7c452442b8d7e10aa5ffc51b17fd1c167948aa3193a2abc37c80c51a0a1c144f58ca32015403e2e183690ead403620b900ca01732745578827105620a44168ab9154a2ab454e867320161a94353841703be40364b884f5016e1474789808ea01720a4556882b154a209c55c87750ef62ac45598db51ff232c2382c82710a620a44168ab90dfe1c145568a9d15662a64339877b1ed5341604380851a091be637c8d4e932f04a4093809101e91be66da900b1ff21be429546d990261b6237ccf291546022c04487d7123a28344fa89970df21bfc5568ab3113e1e34404877b1b49265e64e8aaf010e0214429882d0622265c54e8da3152d402e64e8aaf00d625243838ab3201620ac5528db50a363fe440d84f109e614ac24c87d7141a227c6588d031562209c3ba8ab8a017353c4a486a1193a2abc3868a990dba14946da8ff90a5624744fa8853105a0c4419b8a9d2013312454b4db59b6a023a7fdc84b10493ca679489489a970c4419b8d4a9ff3022c04385fb0c0a3fb63348aaa9e533274557870b1352353a682c311024e265c54b4c9d8a4a3fb40a48d0513d63ca44a48fef154632746a74fef8d7e351a64ec6af0a4a327438e8419156616bc3cb8a389e532274292808b010e019c0358f289a0b2274292808b010e019c0358d051e5315342a98557154a2aac5518829155a3ca431d808f0cd134162928fed10a620ac413882d154a2ae454e8d0519413fb6357808b010a01ac36e86ed1fbe2a8a0a4c6051556021c2fd808b029219a24fdc9fb15513f8605d851c9fbf120c7bb84849fa721043948fd1868e21aa7e7c75d0e6d3f265e8841c9f7f0c2c37d83089ac7220c6b14fb19f620baa7dec37d06fe01827ddc2c50cf20bac3538fb182ba09ec0304fad859e0b445314fab8e2e32b27d4c35306aa01227d1c5591ccd3e5e2778f969f3719e43554f978aea146a643c16100c105b67c983830bd9052e2d285a102da052c6434f9390f2226c1c2877e9f1f0e4c3bc47138e263e2e10686d29eff0ecc4624f5791b230da7aaca9f0022003c0098a628d1f20fc7dd40258cee19e45314023804a008c3474f5389e23e5c4ae4f4f952e0044009800f13b13ce618982f29e6712147bf84809e63057405f4f1595f22c2457e86e9085e34fc765c78f160d3ad64628e0b061d0a9e1538a289d3b01a4033806b09e214a42fe8aa88013002479c4e8f80123d523c0c0090f01391e0048f8a988f00246234473801211ca61fc009187d38ce0048eb49c63002474e4e29801238c2037c00900dd383e0048e0e9c470024711406d801201b201dc009007501c60048070807b002401e4e1f8012387a01fc009007d2a360048a8c9c23002471945ef801217ba61dc009187517b600485ec93f300244fc49218012248260cc00918311dfe004877e8bcf00242f34c3d801230f25fec00917f90186004806097eb00245fa477980121de25fbc00917ed014640e88230b8601442e24dc382ba14726cfc60b113d360e13d8784996f162c0904be98012205c4118be8990b244c1ea438d80120e325efc00917bd2fa62ba8e1e80c7) (ReplayFast.packedGroup 6 0x23f45528a971b76015c02c805c91e729543c48ab911e621fc4418abd15621e4455988eb1b3123ce52a88f315622ffc55a88d711d6268a479c8f314aa23ac55a8bff8f1236925e3c84d178d2f263058d4688030b2420048f397c20f1452a8789157223cc3a5c74b157923ce559878d14aa114c47e8aa50f120534045808700ce01ac44e879711e62abc2c2883d0cd22f2431d84f11e7a146c4128095152a233a5e4c08708a6022c33488fd154a05342778611179220925f0ca550f122ae455088ef1b312f26441845311fa2a943c4814d00d637e4168851b12e22a5620b8a9497831f3c68f4a5591fa2a943c48ab91e5a16146cc40d7907e210406b4a35869221ba153c70d15310a8615082a6942b0e5c1e649878612261c18249a9908e0ebc4624995811602243d78d7692a31c24435494989fa2092496c089010a0c44198832915322a744178aad03c61c8c125492589fe050c44285be9207254455649018e06149e02183310a4d23f63c48d3a91d3050c4b848d1829a332a467c2cf12e11e263c488e11b1d1e9e24b85ba8f4b1c345e4479f99a60f323c4cd8f1e5a161467046cb99ba2a9234cc8391db50b6617182d90d5225f41fb882488032a7c1ebc39d180d0f1e200849909fe25c21cfc2eb012230621a5c5c9155107be1ff844a83170ffc227414d829a2ad44a4818b1572053455a881f0cee19e44b8882b105a2a9454e80b703de1a4c29082e58bc6023a0f7c34b05ca053455a882b154a19e433b8971105a2a7405b8673155e19d4558818b1572207c0448085073e0f5c559878f10a627cc4f584b1181e328c35b86b9084a07b41e38aa309222a9c05581ef0a42147455584070d3615dc26d8245152e3a6454c434b829a2ad44168a9d10562a9433c818b1572207c2a3834b201a146a172c14d156a20ac55286790cee25c44168a9d016e19cc410831105ca0bac54b81e313290f1e0458085083211fa0f7c0ab154e19cc55786790cee25c433a8ab103162ae440f881300d607bc46888e9157a2a846588a350bf6249454f857901d200320f7cf3703de0f1a1ebc08b011201a4035877b1012203c46787d0878f17ec4968abc873f19cc557867503162ae40a68ab501160224034806b0dce2acc1e3877b14290d2e04780ab0aa615346e2431997c22a72172c089010e02140348311023e036c54f822106460c7c18c8a9915420d2c54e418b9b32053640f881900ce01ac07d82e517e62ab433a86770cf2126c4b8814d154615f42c7818b0f0a18ca0c5c18b17e62ab43398aaf0cea2ac40a68aa30e42022c042867700d60b942be844f08fe1a5c4808ab30f1e1e9c34d80fb103e3bec552858f1556164c54b8819011220c455c816311362af443288e3113e092c5508a13153209f64898c5c83170b940a68aa30b1e2aac2be8aa700d62fcc55686750cee126c07d881f103201a403385fb0bfa1e7a0a6c06b17e62ab433a867709360b9407d881f103201a403386990f4e0e7c555814d157a062c2fd81630b762ae455485fd0d95062e0a68abd0d322acc1cf8aab09b62fcc5568673155e19d4558878f0dd21e9c172854701f62064409818b1572233444d88c30eb61a443f0886b13be27941eb8d6519b62a847cc864d154e065c6c6418b89b61ba42a38c2113be27946b28cdb1f32191455385d50aea2a920a6c69915660e7c55584db17e62ab43398aaf0cea2ac43c786e900d619dc24d82e50a8e03ec40c8a6900f6287c47e889f0f4a28345078a111aca269466d8f99189a308426b87e10fd219143268aa715721d6c3b1827d029a160444d88e312362a5c550818b17a90e7e5f98aad0ce62abc33a8ab10d322acc3c786e900d619dc24d82e50a8e03ec40f881900d2019c2bd8aa70f1210bc69f865911ae16ec1cf8abc8d332fcc55682e5095e2ae434c8aab0b0a373a34ccbf3155a12bc55c82e50d321b2e55385751b9d1a6631e8bf3155a19cc33a871b12021a645588aaf05ca022c0448085085e240c406886511aa092c55e8a990f4231dc37886ca92072fcc55686730a4a19d438d89010d2e12bc55c84510cf219dc4b882e501f601a4033806b0fde052440f88130006165c05b85209203022c044806900d6202440788d50fa11e262a380fb0116021c2bd866d154e17ec73342e581f6207c034806700d6240c552851d13522ab4172878918510b9640f80fb12062a9428d83f913522ab428e806900ce01ac172868312e21e2605b870485cb26a45568aaf05ca2ac46a98789157a233463047898f122acc3c789a9155a1d7436f881f01f6240c552851b07f21074172808b010a24944178cb11572283450788e31aca269455089010dee109469349a98f122acc40f80fb12062a9428d83f90a3a2064409808b010e01a4033806b0ce619d433c8efb155e112c558849b12e22a8c374878f012602cc04885c3152e15045548aa71f4617ec2fe8fec8f13207c07d8903154a146c172808b011201a403588d50f122ab433986750d261a5c50a478985ca237c476881f01f6240c552851d0f1226a46144789903e03ec4818aa50a360fe4343841d0e4e0b9446a88df11da1474045808900d2016403589a912e21a0c3c48a158fa220224d4c05900ae02dc1ca495191c23182496ca55113d249640f88191026022c043806900ce01ac2fd8ff90cd22a9c555853b0a7e))) (q (q (ReplayFast.packedGroup 6 0x7fc285841700422a7c10c81bf036a2094353873d0f0e265455e8605120631da010cbf3155a1c2441e814d0da21e3436b81ed00ba2aac2358aa31ba62a5c2b580430a06325c4b8808d17c22af4773860518ee2acc5068a111426251c405895719b6244c5508197066220cc08686490462098c0104be1932a369c5598aa1066233820ffcbf3155a2a642d7898d155e1c2441e814d01b21094368878d0dae15d4553846b1546221c02e8aab00d2016435286a9036a08646a58ab30f0e37043dc8abc81b32a642d7898d155e20f45f98aad0e1215d4553805d155611ac5518dd3152e15ac021814d17c22acc4ca8abd0c0a036423084070d5207246a58a9f064238b44d787d7199228341188c7703da07fa6a5c14d17e62ab438486a5107a374c54b806900ce01ac4a38aa11a961fbc435833f0291352e198805d1556065c0a68bf3155a1c2435481c9107a11ac551856b008603ec0358e5b0da611240f684f3046214844ad80a51276043206cc05d1556181406c898897c32a642d7898d155e20f45f98aad0e1215d4553805d155611ac5518dd3152e15ac021814d00d2019c03584db08c626246e38ca313be14243f08aa10f1a396c3698449002e006420b80ef04323a0466b8da7072e324455e498d8aea2a9c02e8aab17e62ab42358aa31ba62a5c2b58043085e2f8455984db131a3cb25f0cbf3155a11ac5518575154e10bc3578dd3152e022c044871b1a962f8455088ed128e21ac4068a9f06221e340fc80cf0d7a33ee7ee89d297c32fcc556871b08d62a8c2178dd3152e010c07d805d1556022c044819706622f8455e88d510d620343c686b713a224ec4198f1b19f62a725f0c05d15560cc40cb842f0ad6010c30280d9136e24cc4c48649021a11845f08f189a972fcc556871b01160224034806b1076215c79445af80ba2aac5f98aad08d62a8c54c8dd3152e15ac6a58f37155e16bc559871b0a0e357c438886f157a2a9c47688410c0a10bc5508a9f095631c471645af80ba2aac5f98aad08d62a8c6e98a970ad6010c07d84db1e5a371c74c8463080e16bc7cb8aa69e5b017455584db1376277c2848c510fc22a8414f82a51e593cde384883d10dd3cb63c6805d155629a403d8a1f18421e5c3cc8ab1157a135443d883b11b23fc26a5ca991ba62a5c5f98aad08d62a8c02e8aab14d201ec0348067143e01ac1888f2d0e361c24431885d15662abc26d8ce115420d3c1a28edb153e08cc4dd89df18a21f84610829f054a1e343cb87991562135455e887b1fe108ce0fc805d1556136c2b5804312ae35a46e3823304620bdc74c8463053e072c1f6842d1a95338602e8aab09b63382796c31100ba2aac5f98aad08d62a8c54c8dd3152e3c8c55984db1e5a2a84670c197055233842844f2d9e5a20ec46c88689e5b374c7918ab3157a0f947964ee780ba2aac5f98aad08d62a8c26d8dd3152e15ac07d87e11b82277c5538dc71dce3e5a796cbf3155a11ac551805d1556320c7448aaf154e1e5c6e04f2397e62ab4045808900d201ac2838f23154223b46418f29901e20343b787d09e472af402e8aab06222a645f98aad08d62a8c54b804300d2019c035819710662a7419f8a9f1e3624cc65187890956242c5548985154e221441f88d09e3701745558bf3155a11ac551856b01f6043408580a5019e28245534dd380d2019c0358dc99b76052206bc0d710dd37164768e609b3720ec46c8e4483d306dc0f44d8f80ba2aac2e385d517c22a9405d8520840f081c1834d8d802a030a6bbc38b15420ccc4294be180ba2aac034806700d617542e68be1154935ce27d84f912e124ae00c8420921324f42d048e98f1a35421a5c34b15491766474895c80430174555807b143e17642ed8909125600824cac8d51329352e534807b143e032c0638bd69a4f0ee41834d058fc6338664289e699bb38b455344b390861ebc2594cd385ee31bc1184cd19c8a348c05f4c9d802e02fa64cce531d2603b2630c32d1d5d1bf602e814d00ce01ac412853b110218da345c6fd00860cc40cb82a909b619344dd89bd12ae371c4d282351d321a2c6284bff80ba2aac034806700d617ec3008aa917fe16fa614c26507a92ffe24b88e88ac301745558aa71d5e065c2b04be189e22aa252ac2c11ec1158602e8aab00d2019c03584f709de2aa455286010ac2172432449a386361b940fc86b9125b274c4b7899a9207033c50687d70a5523f63c88deb0ded23ce27f84fd12e123a612f88e88f131804255474b87f6112a229c7711135100667484aa80bb23f4552805d15462ffc55a8789157211ac6cd405d94aa1e2455c874b17c2295447e8aa50f122ae4034806700d62ffc55a858500ba0c444968a971b76035c76d886f064e240a02ec08708a6022c47e8aa517fe2ad42c286690bf629544758ab3113a23cc5f0814d00ce01ac02e89a3154e18ec2788885113e28346b48401104a20f455788af1e75268e0438453011623f45528bff156a161433485fb0f122ae44798be108a201a4033806b113e283c4d289a30292114c47e8aa5141220fc2778f9714aa23ac2c28789029a016403582c3016e33444128541110615941f9878712e210740ef8f22934720fc47e8aa509de29544758ab30b0a1e2455c814d178e220c558875f10662a7419f886f0dba1f8c154890395321c8c481405d8f12) (ReplayFast.packedGroup 6 0x5340548ab30e361c7c3838ab5153202b40c98311065e0cdc1918a9d152e2a7c160884d01c60aac35581b51f7d064e0548ab3015a2fcc556871b156a1c1c557805d155615a438f8a990a4a02ac36e814d00d207cc54e86ab0392077c6b9821b03260aac54f81f9040610244088845157a214c4f989f5181e336c6268ab1029a017455586b90d761e3422b87510e9e2ffc3228d8f179d10265f98aad029a02b435581df1ae6102406e8e2b1a9d10265f98aad029a02b43558087010a1024171811e88132fcc556814d19c90aae160884d01c60cf4185419397e62ab40a680ad0d56077c6b981c900ba2aac55a8569152e010c10181f9153e21340c94203855608c20c9ca9700862ad402e8aab0ad214940558451029a0b046b882031542065c6a589eb13ea328c49d810b021a0314052830f0a420e5c2cd81930a7d080e160804300ba2aac2b4833906160c1c0628397075e2af442989f313d627d466484b1194624ec11888a11146042c35a864108c507ce0548ab317e62ab438d8cec832717ec45c898c82d3005405f40ad97e62ab43ad877b1b5502a629280ab0dba2fcc5568cdd156a1c8c3848f97015225dc4dd89df0d9614940558f97154a2abc54c883f17e62ab40348169153e1024160833f1b2a08cc0ef821b060e0e5c0568203154105a602e8aab0a4a02ac7cb8aa50aba2fcc55684db029a29a403d8a1f03f207cc54b83210086102c550838b157200843b5876d0baa1d6c6b6864f0d5605a40c981c9123608c44ad8c7f08c610b45ea879b1ca1102e190805d155629a403d8a1f0552065c28487e91462193c61487990f36174a0f9c83f17e62ab40a68087010a0d542c0812906ea2a8415485090fd21d6c3c787970d562ac455e81df05c221ec64b40a98a4a02ac66e8ab51f2e2a945f98aad0e121c8c54c86dd012e02a4204831b03e510265528a990a4a3abc19881f3954202b61c58d3a81531b7466e8ab517e62ab439187090a4a02ac7cb80971b8e35a44ab880b00ba2aac552855d155e2a6441f84db015a2a7c75782c1067e36540218e990816102411981c903be08d41188fbf054a07cc06280a9021108ce1608c19073e00547df40ad97e62ab43848aaf0e462a6436e814d03f202b454b8043182608c455081c91ba502b65f98aad0e462a643848aaf03f2021c04283550b02049c06282f6812f35a44058aa5155e2a6441f852508a2021c042806900ce015c0358edb18c202b40fc823305ee2a5c06285810242025c0618541002e112a056ca9900d601a40338edb18c20174555855d153e3abc05689230086065c0848aa1018a04ba630c31518c1337636e806900ce01ac66e8e8b99fa06bc2bbc05d155615a46a58aa110a614940558bf3155a05344158aa509de146c2bb8a97066e2a640f18dd38d561d6c1c58dab80422ae26a5c85319c334846a74cdd80ba21443e98525015633743ad8ce11a9636ac47b889b1b4936ae66e8d4b0eb62fcc556814d108a1aac16f84ef1a9d0b7e0a6806900ce01ac41282df035d352e43c8da499c30dec6d24c9390e6324a66ec9df00ba2aac26d86dd00421f843f58ab906f62fcc556878d029a2a841548a990e1a2abc3cb878f157a2ac442288730eea1d4435581b706ca325e6b98824804300846e74be18e3631b25e6c7031d15289620b85208043209c55a802100d601a403386b10291265616889708d632fcc556872301120214358498d91462af239ecbf3155a1c340a6806b09ea13bc4b8844917991bbe16888ce8d63078c512426397e62ab403580fb04c6148420b8971089225fa131cbf3155a015c131858d0a2e271c05f4263907a2fcc556870d00ae3cdc656835b017d08a6421822790fe2092010cd99153200841318aaf0dba2fcc556846b15461c0c5598995157a089c54f8947154207fc79b83491e4507fe02e8aab107a2fcc556846b15320534034806700d6151c2c68575152e2a9c19881970c0a08a410a86b118d211244b886d109ea1e34412889f1422336c0ff86488d632a645f98aad08d62a8c54b8043154e03ec02e8aab029a019c00b841709e603bc740852119ae02941cb810d126e3242114c5750b1a20f45f98aad08d60534033806b0dae112400b8019082e03bc62b8e80844f2a640108263155e2fcc556846b15461c0c5598995157a20f436e814d05da240c37781ed0da61b5c3c68425113e28343eb82270a8e16342ba8cdd152d089e54c802104c62abc5f98aad08d62a8c3818ab3132a2af436e82ed120620f40a686ef03da1b4c3c6889f1426244c1138229190623b43588aa08ddf008436e8a9904c62abc5f98aad08d62a8c3818ab3132a2af41768903107a0534045808900d201ac39e878d1cb61b4c406821911da00645508449095615d45068d690ddd240e07d805d155617ec3028aa7141215d46af8dab0bfd1cf654c802104c62abc5f98aad08d62a8c3818ab3132a2af444f8a0d1ad21f5c37785470b1a15d454b8cf3154d1bbe54c802104c62abc5f98aad08d62a8c3818ab3132a2af436e806900ce01ac6418f371e4623b41aa8aa11db616be1ce8f3884c72fcc55686ef0de22ad42358aa2804300846cc41ff8b9a221455440d9837e0862010ca9917e62ab4443805d15560534034805908d62a8c6e98a970ad616bc2ba8aa7131a2abc384883d01b2109436b86d10f1a)) (q (ReplayFast.packedGroup 6 0x2fcc556814d00d63a243538aa7089202b436b8ab3155e136c0fc8f848717021c228841b05c6236441d814d011602241c588690a162094439887b15722ac44c7802087170b8c6d38a9f010e114420d883b17e62ab446c8ca91532366c54b832100ba2aac2b580fb080e053436e869d0e361c246498ab3155e2ae426d81f900423a643af898915622f9443d82f7065e1aca1a5c8d910762fcc556834f1a46103c43585170d420baa19bc4f114e90cbe42284ef10490b8e6768c5e81ff18042e6864481af017455585690eb602b455984db0fc202a663c8852812f0534034806b157a1f3c3a88bff0e9d021e0548aa7010e2fcc556814d00b21a943ad80ad05562acc3c38097156a1bfc06b8aaf05c6271c2bb8a9913e6269407f42e3812e347455a40d7829a2fcc55680870d4a02b45598097156a1bfc02e8aab09b60aac558875b01522a9c034806700d61e3c3f08e8b13bd025e02e8aab029a2fcc55680870d4a02b455984db00b20aac3c38ab10eb61aa405480ab154e01a40358f9701ae2abc3e586e9065e2a641718abd05c22f346b989df03be025a171c83f029a21cc466816310d221ac29882e30b610cbe553883f01562fcc556814d03b235cc1708873119a20941af88c285c32acc3c7805d155601a4033806b157a1f844ee89db13aa328c39b8cb1090e17ec30089fa81af02a455380ab1f2e2a94034806700d6035c34c426385a2209206bc059029a2fcc55680870d4a02b4155878715661d6c35481c901522a9c02e8aab138e0e2c54c8aa10e060aa462889df12ae07cc54b858106aa035a0f9c043066208d2054c08708a22fcc556805d1556053402c852501522abc352875b015a0aac5598ab10f0e136c0f9883d04c6271c54c8703044a233417088690006165a131c451010e14940548aaf029a2fcc55686a903e620f419180590d4a02b4155878700d2019c0358edb1d020cbc224801707fa098c689432f907a2fcc556814d00d201ac36b8e5b046e1f344668d40864705340358019036a112436b42e180b205345f98aad0d4a02b4155878710e603ec41e86a9015e146c290858d104a02541708f30844b2acc02e8225155507ce02e8aab029a2fcc55680870d4a02b455984db05562ac43ad80a9155e14942288ab50dfe27b40f98225957a1e446d8832283e701640a68bf3155a1a9405682ab0f0e0b9455a86a900d2019c035884310e602bc290882505c206ba057c14d00d613d4279844912e206d436b40a9810e2fcc556805d15560534352875b015a0aac5598ab1011f136c374878f1a563e62043cbf3155a0174555814d0dba02a45538551011e2ad438d87230e122acc54c8aaf085e02bc55e883b010e07cc35581df044a14a45f98aad015e2af441d8225085e017455584db0aa201a4033806b135e1f5c2588c0f1376118c7cc8d0d00862ac454b82c3143a36ec479834a844b0174555806900ce01ac2fe8aa910fa23cc46841f380ba2aac55984db00b21d6c1558ab10f0e3e641c58d651542277c2844087811e2ad436e80a9154e2fcc556871b15661c8c54c8709155e02bc55e842f00ba2aac2a8814d00d2016403580870d560aac55887870f961e3c0b185fb1a7d021e36e8bf3155a1c6c559872315321c2455780af157a10bc0a6869f14f2021c6258f99156221ec65a8750810f0174555855117e62ab43848aaf085e1b7438d8ab30e462a640578abd107601ac03480671a361a7c02c81e7002a29e426d814d010e021402b898908c6010c54b81f313a22474294852d0bfa0314554887d104a13c4061811f10ce04820f9c05d1556154421784db1312118c4ed80af157a05347cc8ab110f61d443c68edf0fd102be217805d1556136c2a88a6900f6287c3028797147226dc4ed89891de619343f487e108c6117414f82a9054a12a4021822512361af40578c0f02ce283c452408f80ba02a455386dd08a22fcc556806900ce01ac428808f0e1a1c1c55981f30d3e0cbc5588337157a03442ca85991b6a06bc5f98aad03be02ec29084f509e625c219bcbf3155a053403588430f7221ec3a8874f14f206dc16183c714390cbe54c806900ce01ac0d7805d15562a9c2a88bf3155a0534034806700d6077c18c87630ec21d7c55c8d7713e627ac4fa89a51946336c1918abd108621cc19785fd155223cc665432f80ba2aac26d855114d201ec50f8ef30c9a24641c58aa1031e1c043ca879300c90c8e3028cb08633008455c80ff13be33f46bb41f38dba02a40478bf3155a1c3454c8707156601745558aa70aa2053402c86ab0eb60aac3c3882d153a03fc4ef8cfd10a620ac188833720122a9207fc05d1556136c2848ca0811f02a455388510dba11445f98aad029a2abc0478ab30e6207cc07f8c4b1f322ac435582ab97e62ab43ad87751b5503fe02e8aab09b62a9c2178551011202144f5898910a620ac2318311154a20b41218a9d03da31247c480ff152d07ce047885108a21cc45f989291559064e42382c91a4d023e0548aa7155e10bc02e8aab0aa21b745f98aad0e3e2a640478a9f0646214c0fc8cdf13e5023e034806700d606bc36e80a9154e2abc5f98aad0e3e02b40c981f3157a053435581df0556023c6468da48557211c0a6887d11e635c2101c5511a8d07ce02e8aab0aa218144298fef13d5064e54c832f06660c62054cbf3155a) (ReplayFast.packedGroup 6 0x3b3c553405180f62af402c805d15562acc26d808708a22a9420d855d00a20174555806900ce01ac0558ab906462ac420488810f1a021455440ab80ba2aac034806700d621d443b8ab115521e440424051810e114420d83f507ee01745558aa50aba01ec55e80591566136c0a6806900ce01ac68180851552035c5588051104a034455780ab01f620fc6ff85ba81572acc1918ab900f6016402e8aab09b6015c0438407156a23dc11280ab113501461b3805081af019c034806b00ba2aac0438ab309b601ec55e8aa50aba0164228841b07ea340c0428aa907ee053420487570f9e0344412837100a1034602e883d10922ad4553859501a1021630085c91a62191203dc059010a2ad406b8ab91b9e01645f98aad00f62ac4043814d00d6105c0c784f109ea12646b18970831f2fcc5568087082e01640428ab501ae2ae441d807b156201ac43d814d00d2019c6ab8148810b016403d8ab1010a2abc02e8aab1566136c043840717e62ab42b486ff1a9e105c0fa8aa7085e11744c486bf1d3a20b40c7840f153907d66a7807b156221ec0a6832f09de0b3c0fa418f80b201ec5588085155e2acc37f805d155615a443d805709b6021c203814d031d07d602c807b156202145578ab30dfe0174555856910f6015c26d8087080e2fcc556814d082e26540c7c32f104a2a9c423842f03ea2c52042c87b010e11440a6806b0f7210243a78751083612642788337180501ee559805906462ae406b8ab50dfe02143b0876300ba2aac2b48bf3155a015c55084db029a01a4033806b054e2abc03d8a990e1a3dac0d7407b80ba2aac534807b143e0aa4199885313e627dc4d289130e020f543ca8793031e2962153c05d155615a41918ab910e62fcc55684db010e101c0a68225154e353c20b86ef065d089637f82e081af21cc07d88cd1135021602e8aab00ae2a8455984db0ad20214557878f0fc2277c6b28cfd1f32352c55340859a9e2acc1918ab910e60164421805d155615a426d805705b22fcc5568aa1029a352c27789f305be26943538509054d016602e8aab00ae2a8455984db010e101c5f98aad029a01643ad82ab0d3a1e1c5588085156a15a437f822510e627b416c88451a9634844f980d709621e343c7845d1b5a2aba16cc0870dfe0174555856909b6101c553882d153a0b6455782e1892210bc52242d997e62ab404384170dfe0174555856908a2053442183191aae1cf454c42259566021455a86ff05562ac43ad805d1556136c02b8aa1157a08943c88aa719c2035a042c2ab156201643c3875b00ba2aac55984db010e11445f98aad00d201ac07d82d9119a1f341a582ab00d201ac02c878705b223343e68ab10eb601745558ab309b6021c2288bf3155a105c04284ef0a162a9c22482251cb622ba042c05905561e1c16c88cd157a223407d8ab10eb601745558ab309b6021441e883f10ae2abc45782e0810b2fcc5568087082e0aac558869d0d461d6c02e8aab00ae2a840a68089010a01a4033806b104a355c6348edb153e240c18984ab1a12283c0f689a5048a2f3454c42d980b20aac3c38bf3155a021c34e814d05c620ec439886910d60b6420b850b0dde209216cc08700d62fcc556869d08a205340348067154a0b6434c42e381f60aac55880590f0e1d6c02e8aab1566136c043845117e62ab4034806b0f9a0b8c1a5c41b07ee0fcc20542e3855601a403587cd15622fcc55680870d3a1d6c02e8aab1566136c22884170699015e043845117e62ab402e8aab00d2016403582e306960f1c20d80570eb602b4155869d15661e1c55887cd09b6238c1a6ce89154e11241128e5b0dd22aba02bc2e317e62ab4045808900ae1c6c476880e80af2acc02b8ab106460d32247ccaf1d310c8e3af802080af0f1c1a5814d00d201ac02b87cf064620743a8833783862652191c08705c60d2c1e38451083601ac03480570f9e0c8c55e8aaf15661e5c374856500ba2aac26d8067066e206c440887515522ae4300889f141a28446b28cdb08ce03fc55385470df90cde5f98aad029a01ac19b8824864703ec5f98aad00ba05340358811107e1d4453a8dff0bb1015e0438451078e106c5f98aad05c60534384883d0d4e015c27a84571439015e41e8bf3155a1c2407d805712e2077c19185751412357c1ac80be88af06e44ca43c7878e021c1f983f706960b8c07d8bf3155a0174555806900b201ac3ad80ad05562acc3c38ab10f9a136c205ce5b155e1ba417043c797e62ab40438417154a0b8c1e388e31a750f1e00c834b17e62ab41718087029a01a402c806b07160f1c20487cf0e1220f443586a7069e30dc0f3440991062f421e3c05d15560b8c1c58ab309b62fcc5568087082e2a942ae83f30696101c034806b0f9a396c55783c70dd21174232842f154e20fc7498ca91aba2a5a1e3cab100ba2aac5598dc713be0dec6108ab887172fcc556808b0112123a1a5cbf3155a0b8c043814d0116022441d88d906960fdc1fa83c7104a21cc43d8ab9156200843ad838a878f016440e8365078e02b41558fcc878f23645f98aad01f60534045808919261d5c55c8ab100420e2e3af848f15650d2e171883b17e62ab446c8ca91532369c54f80fb010e114403480570836366c54b834b0716208c06c8d1b078e3554433851d012a33421e3c05d155615ac04384510836)))) (q (q (q (ReplayFast.packedGroup 6 0x1a22f8c6530be1018601085e500c12ace19a855b10a5231e2ab88c6956300840098ed0955f22043a74aad918612441874aab804217bc3c34aa78042078c7d88f6a954b2ecc1ce8b3895472c6c0fc8b8895430e7417a4a9f8f2e1ba462a4a9d902620544b44a9989d619ba54bcd0b18220bd254ac0210c3621fc1428931077a30b464d8543150313ec0764a6980423ef2533c67d0cfe26c252cc0210ef21d42522c02100c128de0108bde946300840098ed2895f0084425830b0dae12bc3694a1f83c60baa060c9fb0a7e13bc27d80c093f7024407649f5852e08624f6cf070a5926562bd8c62931f00842f58060931b0e7445240638042018a4adc0211f1e226a1c6c35712062c144ad8813102a20fc57e838d15f21cb443888e3161a20bc581896912e320c457d49698042106435286a91b7209e4030495b86ae21b46fb88e30e25240e41e8ec8871b0d5c4798b0f119e2c2421787970dd21adc010835711e62c3c4678b090f2e303c507890310e21c8c581882f071a2c32494c9d1123a15443028d46920723bc63b8b0091e720ec6ea48d183f21bc435d48cf86ae23b451b48b9885e156417188af9a7a14ba448c02100c2178409a85be911b20f438b86d28f930b4416789e88f8f005c077479b8f8a232a3ccc157034d1db63af8b068ed71c1c369474b8e161b4a39ec1570cd11cc621e853a8e571e8458344a98e5612a2389cb030e0320bc58646ff8f6a230237ec6190c3a3b6a377c0210719039e073806c8db305ec0c083728dab13ac33346cb877a2312359c57b0a751ac610b86d28d3f008446284af1181190e26183fb09311906010800f1d1d180e5848ecb160917465aa8b570ba22dda2ecc4bb09d9174e070853e8b6305640d5459b84160c1a2ccc15d072916561a38373037a086a2bfc183092115de1df85608adb18b42b4c7bf118115863e088c28a630a643e544d180420044009800f148d12de2108480895f060461644a9808e0922248c29700cd11ae075853e80cf00840334457804218bc71b8011001e3d5401e803b061d07de2ac81f687af0c741eb43c78e120f1a1a6c81d06990d2e2b6834a881f0c5c603431990260c62151c2cd0545102e010815100c1102636c86d487931f1c03b87c883ef0c6c1e44037806e3df201ac03503ed0f1e7708eb687170fe454a434d904237e21a5c3351b790cde2a88602864715442684319903e3842172c8451a6d0b8e3748f9885c31e8445042df8f661c4a02dc88100b50b664418be6855721242bf42a7907a2a02151c84d19e1089643f8c0083ff1a0c6b141f5907625a20c7c7b914cd053641d8f7281f719dc72c40d189861d2a057c697074102b604c8f5a815719ec25b408b890212f424240898042004400780131381021e0108011001e004c535406b8c8601aa03dc099054501ae010800f00260044546406980423052033c0111c61017600c81e680af21041a48f10804301ac034806700ae3b6c5f98aad00422a8c02e8ab508d6344a02ec06b00d2019c02b81ae80b3109435d4057979e36645f98aad00422a8c2358aa5070234ea010cbf3155a0174555814d01160224034806700d6015c5508021015a016455c80af156a1c6c1c586a7101223540e4878d157a02ac03d8a9f1082021c54e86b1067e0b0454c886f0a8e03440cb83310086035c4dd8a0d18ee2a9c2b08bc70aea22145548b550c02192206bc80b12ae042c117823081a302bc55a8087153a016455c8a971b76373a043c0591b2101ee02c8ab900d2019c035814900b22ae46e78057154202bc55a86b115320c6c03d8a0d101601745558dbb152e065c0218f1a80f702bc55a8021015a0e2c46a8abd0112022c5f98aad0e3620243c6805d1556015c550808708a20534034806700d631dc44f88a1154e18041ce807b15522a7c4428bc6815702bc55a8059157220cc54e86b115321bc45578dcf015e2ad441e8bf3155a0084056814d0e361a9c0ef86b100b22ae41c588d5157a03ec02b8aa1010e1144034806b082e02ac4b880b71412147422481ff04321b5a057cda500b30e04034806700d6016476d4097873a07e479c407b87ee13bc20d405997e62ab401084af19d90086010805910f22ae202ccab300420c8c6634051912223d2010cbf3155a021c028841700f6016402b845100ba053401082e5113623dc04b883d0e121a9c0558457104902ae27780ae812f014403d8abd00ba2aac55984db010e101c55786e90f2e025c2778aa70aa2034204bcab300f62af455787970dd201ac22880870aca017402b8bf3155a0164010805105ca226c47b84171556136c203809701a22a9c2ba80ab14110346217845d14722622055c14d107e15044128091119d025e5f98aad010e105c02e8aab029a151c2b585510a3a2a5c55380b3107e25c4042c2cf10490086028805d155601a4033806b157200842b4856b156a372454b402195662ae41918ab100ae017403d88f517e62ab40438051082e2af402c806900d6021424c8a751a061f3c4138021156a142c641408595662ae402b805d00f623d45f98aad010e014420b8abd08a213c4010878d0f2e2abc6cc8bf3155a01ac3848e5b1d121122010c07b157a01445598ab906462ac4010805700ba23d402c8aab09b6209c55a8085113e28444448e76810b03ec5f98aad157a01745558605012e) (ReplayFast.packedGroup 6 0x170280ed01d083d405e2ba8e1e9e0f273c1fa8070983f0b04175472b8e562c125cccf0717312c2e03a901691ef0fcc22448e797561e845d14829968e2c745ca8b9316d62c2c567441f8e3a25842e08885204a2d6460f902d116a20a447088e3083d20a64b08b59204a1c74473837b183e40b445a85c111ee184c41448e792c22d6460f902d116a221481285c10e3a239c472841f8786107c27e900a883f258420f8475205e13dc27f8e0ea05f22142e181431c1e213470f502d910a226a7f3c717107a3f9a815c00f003540a62ae8b689053004c0078ab1105226d2813c1f917d9409644289610e3a3c34805502390aa2092810c6290b76407e27e84ff00e13c3627e84ff00dd24ae4178bb68e3b3c3438e901700222214495901ea02719e43509012a03f1c7480ec88506c63a3a80dcc311f2540665a78bab17462dcc5d88ad716162c927f5cba115de2d345918ad51fd62dc2585c0cf117120b64168827904e20cc58545338a661122416cbb5105a2c3280bc18502fa25742de8881139d40561548b32a01b23d44364fff90323ffa3b2c765201a2e6a495c68305211c767868019110a24ac33c86a12022404c0088141030a16f44e7825f08361d44385871d0f9d404e167829504b309640e3501187760ef4008500d97561d745d8500b86c6170a148c29905221d425accb591736402641a8b628b8306140be85bd8b7a206c2e04fff903a071a7fcc3c1077e00427f8cb0515fa2c045878b0915f224a47ee4fef976e2eac6468ba29fdb27246104fdd960a2bf458382e315f13f36092812702ae030a551caa315cd3f2627b8c9a9f7b3ea45db4f07904e3c1a5cccb99105e2ed27ddcb950f422e4a7d8c7231e533ca44124f0d910a3bcc7864f67969e3d9c5d84fa9905e2e727ccc82f172d3e4e5cd8f8f906e2c327c2cbb716e618145c74f7d971218145b64f1b8cfe30ba786cf1b00323c344954f73885e2dba7b3cbb716e62eac5c78ba312520b8a7b0c7a11a7d3d6e5d98ba1191a2e9a796cba1085e2d32794c841043e071a78dc8851de63c6a791c83916c53c6e51b8b6196c22ed478cc82b16c52d86413883116c13c1e4148b9a96b320bc4188b58983f221460f4ef386c63d4a69ac8431a693b9e278842094bf297c3cb87910156270276fc8490a813b4e60682f29da304ec41f888509ee16fc31381af801e2ac453481ae9d9f1344765c82f13691d560bd809901e9137e40888190e1e137a3a9c75510321d4a764c1291bee013275bc1d1064e08c23d3c88109fa1e9a604c4ff18113abe40f86730a8214fc26481ee9d3b187430c8d9980223662747c4f11ea6273c2e14e8b902224847e44e518f72394273bc825058a0b1c01f4e5d90420baa72cc6730e1a07644be4195993614fc22380e10c8101160ca81970089394643d88ca9c8f02ec76b4e378ce61c343694e339836322c317862d0c8138c633f867d14c538ae06e80a29c531b446058d629c4719cc38589689c2305fc164826186e609b41304dff95e22b5c5d88e17171d37e601e830e9bab0b2c0364dd38fde1a9a398c5730e61373e0d483ea9b93147c6dc80be9b7b1484088851a8cb319646de4bdd8e3210ec5ee4dbd8ca6146a55ec7c3157936ee1e080df060936d63d78ffe9b63111401f4dab876a00426d2cd951b491e9633987a49b4f13ac3384da5830a133414c8d99801e004c50d4d95899a061414c80109b231ef43dd86409b1f20344028275057135de3d788db0d1935ce160833b1989358e2228447001e00fa6aec013001e00445374d59842e2fdc2a24d4990fa35226abc641077e03a42488211119600ec40d8d58857b092412382710579355643d87bf1195353e0ab84eb0cd1352e33f867d007534f625e84489a77161c4c7851c9a6f077c1754d31842e0efc1834d2782c21482690c1e518321aaa68ec43d0a79346e1dc887f1195224630b88908c9734c43254d13837e06e41224d0d844a230c3da86408a87083c425830a8a7b14f42a14d0387120e1c5224cff941233f60ae8a4499e302e45224ced99c216fa672c95d19c304ec5224cdd8006014c2c9872e998f0d241a38048996b20fc2ba8bd2995f1cb42c4834710dd32863388f670ccd325e2c487270a0d324e0ec86a8991b1e8467f8c4c990f1c2472d86d30c8606f43ac4c7985523c82634c6d31cba1b5a12dc25b0021318e40d88151fae230c0c2861f07620042630c7c511850de61bc83771489317e44d8c55870a1e02624c3830bdd05b6472816c988f29a457e46db9036205440f87c31196132436d4c3f885e182c5a14c3d863607c44cd4c3b87062912618c82f10662c0a616c8c3118a0a4c266800e804300846434c2980423ea260cc0211f6105b6010816c982b00847c94c1380423eea004c02100111e060108780982300847234c018042311a239c02108e52ffe0108c3e97ef00847194bf5804238a25f9c0211c4500460108010801f008400740138042004a5f3c0211c6d17be01085ee97bf008461d45ed804217b24fcc02113f124860108920935b00844d6477f80421dfa4a0c0211281179e01085e6979f00846184bcd804230f2024c0210091012e010804a978f00846164b5580422fd23bcc0210ef12c560108bf6957b10fc2044ab9970624d45db4ab58042019c0078013002200fc20444b38f5e210c25986d1087e)) (q (ReplayFast.packedGroup 6 0x16e484a4d87904222142dc8d8697830b441b2806f1781403e442900ea12b0b3c84a503d8c560b440a182d9207942ae7e3889ea1532f9417b50a7910a33b2852cee7110a0e0c67650a39db6428641984d0a13f0b3c12cc67f04b2427610980109dcf42747734a4983f2292284ec81f212e13c43508f0e85d30ba416b88ba86ef0ddc578509b97621e445db4aa5954a2c8a84ccb35073a2c7a84bca37207d425612f8372905320a45cb50938022084412c5091941a359445d425984b20042847caaf211b41a43e74e1380ee384a814cc311ecd268e3cb89a29ee709dc8464c4da0da3efa48bcdc71aca40bc7b98c7d189a245c7968b70922f35946e38917205207e42178ae2947b20cc57c8b09160a2c045838a3d1841423640b885d05d53fae5a68b7116122b542ac8fea83770b0419f8c1f104a06ec54350299696409c5704b3f967e2d048148b52a0d741ac5d14fc5907621f446b8fc49f9321147e48d490996112a174cba316e62ec45c782e9169d200640083eaa117161c7f0508980ce190418250878992112a842c75f0fc5420e04c803a8edb1db45845081902a2044774426d84da071a83fc4b11d3104564408114a0fb02e469d4115892a0452453c25b114d3aae7558b38a0f7220424a86130b75229e68f8491114e1f3a83cc49106093dce5cf8b4b1cfa3dcc22e50779712119c5a2507596da33cc5685073969a2b545918f2d197509963f482650fc1245e5898b1b162e136c48b50719626351c58f49179626245c58f506f819e2b3280ad01515d141b6048803aa0d717545c450698e9e0a4c3ab4ecb801e13440088eca840b08140e3506783aa071a830c0730f9d04fe09f806c9bab0b346ea4e5190863942825c82f1639407e2a080911c3d3f965b98ba31a8e2d3a2efc217061d14e60948a891fca04921bbc1d116190db61b683770a72105c2ef4fc79f8e1e5c3c88b9e9f8f2e843d08ba69f3b29a41c190328a730db482f8538921b13f444290551076243229cc36d00420e0c5ac43779f3a22141b6905b06ee418434986a10e123c3c2788061203e3f1a1bbc36d1f3a221483086930d423c3c27880610b6e407c832853906ee0f0a823c4f1196a20fc82585408a7322147ce836d20c21a4c3508f0f09e2407c28c85dd0a72411a832c2c920c72104412501f9076407a830c36d0842417e2f1905d94d2406a82dc71b0e4e107282cc41716c1415e424853aa0ab0eec3148012a0a70b247fd505184ae1d5a809c3630b8914e6349888500ee404c037835f0286028c53885391049413e5b78605171541361bb8060a097188c32045b7830a16da823c07700e6404c31c8a7100dd4116424882505a20b3c70f501f86be20927cec36d1f3a40762f1903ea02f2dcc5868b25081e2b5a7e4c6251f913f1e442829104ae347c3ab84950f9d3f060c086409f3b0db42efc5f90bbe29a481945f98bf240cc2f3c3830bcd2a7e5878b09160a2be454f8afc9e6b1d5c1368a448bf3058403185f89da32d9441c8b0e9d9f17845224a9f885e2a7a6d2cb5d16ca0b845ad4d7f8676307a45ecfdd161122ee5d58b4f16e62e8c1718bb0914f071c037482b830205f403682cd01451c7647a8ce68b830b2c16680708aa72e3c2a98b728b6f01d40be89cf0b890dbe4718e9286db1c742e0888106de1a4c1488a370b6e105c2788b0b08320db4822903d00e23f1c38d870909d61f3c68f825706d6291450e90231da2216c31c8f350a390db6278888106da22fc45e8d1f06d620921b6c4f1110233944ae825706da347c45d8a1c8b6f1704440836f0d260a4438e882b030a40f42db8721082a3f022dbc82b030a1704440836f0d260a442db871d2062407c26680131afe3f1a415c5c111020dbc34982910d421c743d38c091e1a29b40388f0f10562ac22dbc36f0d26170445388bf117a407c68f85b706d62872453c5c111021c743d38c091f3a29b220fca691db50dbe51b8ecf083e2c2c823901d207a170438e86dd06de104c447c88f13690dbe585903d0bf613c444083971e3e407c2e1878d099a36941b780130eae28047e388130cf602244538a0d1aca119c80b8d5c9d9f107c5859047203a40f42e088810e3a22d445f862917a2226c7675049905e134280ec41f09e21704440871d0532407480f8f1f08ea29a428e80b5148a0e0c80d5047883e1704822c88106c62572820c7270e2a1f3a80fc881155e1d4c40f836f0b85407614c8bd100dd3f1e0078fc69aff1c6c6bf4f0d82fa01b427f85be8b8328dc38e901d110a1a4c1cb86dd0b82105c2788e8f2016050c1b68825117a3f1c38d87090e46210482245c18e3a407478685c10d261b7481f871b0e121c8c39090310f0a410480f83c306ea40ca822ca631436285c00d89b11382409c821cd6705c1407e37d88850592210441284fd203e291c01d8c57029141063c2888507720ea481080871eaa004c26880891462285c00d90271ebf0aa43c7875f1ebd402e4428c091e0e16ea786c88500ee3c344e7900aa07f29a4416503d801e13143c2c88509fe1e1281dcbab164a2e8c73f8af0a0732edc4188b64a06740cc81bcb63206b20e45865033906625c275ecebd161d0f761ef83dca0630fd420d502f971a2e245c58b1b204e2b9a6ffcdff169d40b65d6875f176540965968b29166a0b8c59c4fc19f8229b22e0c075139e) (ReplayFast.packedGroup 6 0x38aa82fc681092e29ea672c88119c9416634182cf17e930261688c0899cb01846724a31801e28c2139c2730571413e6818b0ca08f29a457b4107818a041a820c257148907a613581e8978b0e045d149fd8f42204440e8a0313fa35946518bc50d7140f60748439007d31365d38b8b1cfa1f824ebc9d7141d036e06d803a97730b0435582eb102619dc33c8c4c8a8b13c45dc446d8a8a11b429f5039a01e018478e5031814e00d2127c69d049d2a96451889f154a1e5c84c5029941a40966b288bb106622f2811c27b0f0d40760308f52a01f01844ae4fe789361e12249c49320411bfe31486fe9fab2d3c2178b729efb29e468f45e78bce226a6d5c3b71b5524b60fc892d1cfd33666518cd91efa0b848274fb189fa125c2028aaf0996423a6f6cbab1a162ec2604c14318123db40308ecf1bd92ac60078ab09f5b0044009800f1aba155c5004f9d85923eb27ccc0d10a890036009864100193d9e24a87ab155d3d6e5348b0e9e1f3db40304dcd84ee0182249c49300e12f0613b8a4497332b9c5c58e7f16352d860f28a4496b31aac2d9c27707290bf633b867900750876442824f173220f417e84f10e121c541d088251e3e08746e6436d89fa004c0a085c4849f093c2f3836d0b662d62524c1751531215642d885515311f265718b6d1ade2c5a2d9c8850d421a4c1b6821d049e16cc3908f0f206213f42e281551f3a2912359c83f0d6516ce12785e706da2d822d3c833160d0db6127836d20bd10562f08eda86db08742d3887d06da105441d88cb0f1a00ac12785dd0a2613c420386dd0e461c8420b87471f920b3c16482d11f5a006c5378a01138228ac4d8855109b610bc52445a7849e417c20a824f0bba1f242f180610a2613c410e836d0d261c8420b8a690b6622142d38143178238567b38e1390663fc25e0c83f0bf20b3c3a347c9882a093c38d905e8b67221482885b3092a09645e08f6c8bf300fc01d853c8b4f171412c8f6d05a23c1a20ad01d049d0bf63848414843b0bf410e86110bf2093a211caef17422c8c0fc8f5a85fb08743128611173220fc12785ad0b56169c1b6851300c20bf42098f6d04b20b444b042fd849e178c2898b99043a189c3128611107e108c2d585a70f9211a420e83a10a82005c41282fd1c1f0de447a4d6d9f322ec217ec83f10da0bf407683552035245e47a88af9a06406a3e4c24f00c2188c5cc883f0b5a16ac2d3836d0e121d1c20b85651ada0964168806e843b093c2f3821c8793119c21788ae843b08741b68b991f8a093c6f6821d07923f9c12745e1906e26d21e4c24f00c20db45cc883b0b5a16ac2d38747082e29a412c82d11faa1f2210ec24f0bce093c10e8ded043a384c1278423173216ac2d380610792178465289168bc3087412780611f620f2612785ad0b560db42f0421d843a093c2ee8b58843b108c5cc824f0b5216ac2d385fb0d261c24390821d1c2a384c3a78e0f0792106a707c24f0b5a16ac1b6841700c2178612c8f6d05a2383a10ecb990e421c243498423049e16a42d585a706da17742f086130c2e106c84780130e460872211c24f17321c6c39384230bc63f9e03085ad0b560db47b682c320353ec612b8bea9edf18a43158c1d0025398e12b80209733093c53485e710590966167825306e5093e12c801909fa0fd41fc8b9919da398c127900a9dcf16347f04e6390ee226c2e18367204529564208a549adb189c668c575208d329626687cc849f09641fa84fd110a170c5cc824f10760fe46524b3fa04a2cda127c24f04b20fd427e88851dd233441fc8ced17322cfc03b8ee70c7220fc5ac8747058640ca59fc4fd0bf622141fa8ee900261334311891716b20f261fc872320ca0f2248bc3f907e6006420b841320ca3f9c5349028882b1c5421143c987f20fcc00c8fe7207242ac5068a1119b62d6436e8d65205e101c20a8b3f122e2e847318b5b20d635b2127c25907ea0fe4676836d17323344773824f0e462d62127c4fd07ea2214774861300263f142e1813b16b208761fc80190e1241941e4821d148a093c139829a9dcf105c82e4cd19732221466888df113533b6440847499a32e6438d905c98c305746684c1d908631825ccc259110a0fd427e85c3027630ec12c9059173124a659b84ab164111d627e8ee9022a41a400943699076231212cd0971dce2214534825908ea16ec2df900b214e30744e783691e360e0c13b807720361a4c7d8447584b23b9c4428e970b8604ec61d8474914f24a42334475910a3b9c12c8e970b860d9c84b8a6908ea20ec80d87478d262092270c83b11aa089223ac8851dce425c12c8e970b860d9c534847506d2406c2fd86dd0d261a8438481c703da13844198fee89c32c3c5828c8d160d11d674b878509c1096684b8ee7110a0db423a8c090b7616fc67690a5183a05041b4827704b220ec46288cb0e8e408a12cd05b092a3dbc3418259114d3dbe82d849500de410468f8693111d11d651b847492c3387c707447586da42b48578a6908ea40f4270447586da42b480784750f0a223a23ad00f06da42b484b8ee7110a29a426285b91b0e258478f837908ea1c5428e8bc102ba3dbc412500f86da42b484b8ee7110a29a434987090e4204548079031178216e41b98a1d06f2095c42d8f6f02ba3002820c7cf20821c2478f50afa0b6425a856c88503fe))) (q (q (ReplayFast.packedGroup 6 0xa843f4443188621ada70bc42f1c2d457641d888515aa138446a86ff0d963d3a819c83b110a40ca8adc71b1df140ce58484e111aa1bfc76d86cb8c561b2a3eec605131909fe51b903282cf09fc3ee8bd502ce1932717c39d062638ba8accd531ded179e44285e6a1d343a48ab8f0f229b4534168814305b1455e0a0909522a943a61dd9011077a004c874515580e618ac8a790bea2a70eec1de8086a2a3164c87ac72d21e9453e24b836ca29b22143e0825d20aa1a048a5c4970eb1165642082c90612165418751499146227c1cb878d20b125263408948a28f1c9c2c9886ea28b163c3908870935b26b45b55143a0962c928a0c591132d44fe3918f6aa27b23ac2c784e710e230a47ef513b8b1e29f289cc82f166544de0f18c130496091c14482209df319d477c51359aca1f22813c83b077e409a37bc6df0dee27246b7513386ae1cb4438512f8b1e1c848975131973a1dd45d6510f8e52443a897c14d10d144b6434887110820d727bac58f1ee944ae0248fdea253356c207511d89d220327d0c8411f4115861d885609fd30d642c98fe8a17320ec1d8902791aa1edc4614fed801e004c0088a009fa30d6c6a04fb38f1e2d727d0c72d1fa13ca639385930a0d3b061678ec09aaf03ac6ab4c87907a321a47ec75d11f906ee42081ba8d1715ac345447391c211ca348c0151f4101fe3498690808b01fc0224e11830a384222bc84508ad3b4e3718466981322146044cff8dd6409a34ac7d30d2933b624b8cec92b7449467f457790f615da2b6c8450ad921d643a895a9c5f0bd406a80d31da502060408e2e9d833c6c7944d57908e355a643c67f190d3ad64238eb486730ce488e48bd8d5e22f253bc31314ed23c62a888f0977300e45dc490d877a2432556c847155911ce2c284728abb15747d9443388663b027d0c2cd1fd91a46339869090032004730492d864e24b2765c0131d95011600f80449ab321346ac419590920652708c0731c21353e0af8d4e9d933c4476444578c5a115a54ac845152934360098fa08b5b21fc686426b8cea09aa2d5c5ab0b590db6442836c9edf21f47b74f0d830a3c32849c2cb2125396600c8e5889671c4425950af8b0e42ba82ac7c121713dfe3108f7e8d2b1abc34a4ced8d0233b2828c88320a11bfe43e86fe892721f4249502190fa4082757c18520a9318e46e8c6299ff09ec67f4db5908636d2229c87508a52f6e4248bda9a63204c7574bf7908e34c23a5c6730e9500a62a880288adb21ec2b6479b90861e6a52cc87514b1265641f8994842f085c5fb510d878a4432835c5e320d5425644190948a67132429947a590961e9274ec61b1d3934de1628d36995f2104657448d89461232893c3f50931449613d80209d731dd475c51238c0a360285ec76f217941d683a8b1ea07b21042be853f207a14ea890c83f0b0221ba88fc80f1bce13a288ec1e307cf0f9c125511ba2361bc43748aeea2372d343758ae09827077c60947f590761fd288cc591221d445e0f183531826092c12382af044144562c8835510e1444e4208591146944464198ac0a21f0d6c438510da1fa0c74560510b979a2f7c138880ea2131d6c3f0510783be25f2882c3551e21440e1ad8f109cc323bc2c88e60a203210419f886aa1ff203c40687730fa143f61898317158943ee5c790f9905e2e1a87bc833161d43d61ad886ea1e71bc457450f196d620dc57e50ef96061d7458350ed96062b6c37b8af69fdb03a47df4a399472276c3f44e4b8b26392a45ecb0916022be445e8fed160d43ae18a832d158529de53b8f38a1d3003c4da4295852a0882873cbb10f2e2eda872cb970f2e2e72830c07520c139760f28e5d21c709ec35550e1869e23ca5dcc03f00e242b234acfc70f1e2eb2348c6950d222ee286fc4f10bba161428d502b802240aa7c1cf830d6d43768368a869e1f003c78749a991b226a229cc0bb06aa163429c50db9ad60be286cc8410c69435e2c88e4a900323ac3938729009a0d640d28591024e19bc4cb8181100143560da803c8c6b0cfc31a82c1037620947df868120d9434e00b80eca1a32dd43d08b6ea19f1cac58750cd96961e845a84fbb9f762e725ffc4f10bc62ffa865c0cf06420bda864cb6f180e2b4a863cb8b032e2b4a6bfc1e31afd43165b6878f16e1430e03a80730f953dfe46e8f7e84d717940308c111d3609ac68f4fa1801e00447d089b4a1830ec41d984d08e63211439850bf90fa0ef4604806ca17b19d47b34a7b892a29ea6a4c8451a9134361648d0c86a3211c1a84f9996c615345b94d0d8772211c6868aac9e1f004400989b4805718940158f988b5b16b47874d1b9fc62a1c17581db00c1293e4238d1a88db2cec5c78b2516e6293c56b402b90fa13dc42290b708da1bfc01587b71f813e6643e84f70c4a211485b86ff00561edc7cc800ca1770efc4614f998c4a21f40c0817d1f321712527c197149d3e66422846d1f3142e61dd905900dd15de423857688eb1a0424b8474a16f21f43128930a16b037401d50b384f62912170cce905c142c60a18070a15f02e479e50ad89da11f253dca7b19c938ae278814305a238aa853c27b00c1429612f81c6a11f0df452249ad905e2dca43bc37d00c109b6167826c8eff21dc2f1845311361dfc4d681531d1e3f8a7b2c0131ec9081e1658206a0d713c428d4e2b8166) (ReplayFast.packedGroup 6 0x236441d88690b120ea46358fed1c831e342334e27a49a236441d887d13520ebc1a286251186382c83c43eba17249346cd88d9107621f4720835711e607d42ba8589055a004c7a780890f963d546ae8fed0036285c46080cf0bf622e2156c35711b220ec1d882ad118a0fac0ac8e269c8321f441d84f1217249346cd88d91c820ec40378fc5118a230c2fd8625051a494c2268dcf19860dec4149255882e3a02414d0191052495441b88bca4ab20dc5824dcf89e21cbc07d824f0b52148428d815d10ce373a929cd9b08261624928d0e11b91390651880131e9e02243e58f550036285c67f88c303f20c844e983971c8142e69268d9b11b220ec43e86ff192e42e48dc801114621904009800f1fda3d3c01f8cd114de48fc044924f134e298a927c83b075e0d144c349a7885e269a91fc70f247d269e46881f90642269a926c8d910fa18ac1d983689f171ef47c5524b88924812780c83d1e01492620d8e80a48f083c1a384af198949164708868a4871d6c3528764a48300fc01e806f242e102433d87cca47f1ebc55a523d96762bc45a78b8f0d162b5a91dc355054d48e61dd8c1ca46f1f14037843b1c091e6e1dd879aa46b485c919921b0f36004a919c7c308861b42918c8ed128548be6b49196a45b01cc03682d104c125164a28010a4574494352522996760e745925227899213343684289851a0a2436946578cae196c4345225851e0a4c36946518ca2194c4344b5d96ba2d7a911c4470d651dce12b87730ea148865a687911695487e7538b9ca43b2cc458d8f391601486e9028069178e1b4a4ebc73713ae228290cc2cf1e3506b607881ad030d485e01e803f0dad485644285bb0b7e050490283fb007d2f662218bd8985f0b0c6174c3791c630da53bc2a914ed484e36b86d1052e1f32908c83109a12d763c88b5c9d773aec5c8520f960220dc5c3447f910a24942dd900b007e00e42ec847e8fbb18143ee4cf9868e33e23efc83513691f763ef87dca40b1b5c24886d092ff1c5c41e844912fe4812906ca6906b9482e26384c30da1482636984cb0dad481e62a86a4a40b112401e86d6a027131c8095203877a0eec8089153124e004c787800f01121344518801b0ece1bda620c355188147be1de83bb072e3b6c8089153124e004c0078089146247bc00d5201897a19ba8ffc59b07c143368668b4887c319041f051fd91d61ca488c459b868e166a8fdc4c308f544ce023835b1f9944ae477858f2266398489551f9a3922b5a2b3c8850acd47de0bb866ea3eb1bac66051bf97462edc5d88b3b15e22c945d591bf1ace33fa8f9cbb717362ec459d8af111fa2eaa8f8cba517662cf45938b0f15e647be15481f914ed47b65d18bb717622c9404b8af121ce25ac37581f9181e1ae28f5c2cf00dd47a633b867900dd479e35291c10f0d47964198b04a3c719dc33c8070a3c345f48c651a1908246822b3c2d10acd43ce0fc879717751e8e3d18b4721e62e4a8efc30f23bb01ec1b951d99db628c40438013011247647aa51db8e0a3c3a8ecc92d142d475e0678ac4a38f471c5b251d595fa474e4198b72a3a301cc03b8885052612441b98245027616ca0a6c14d161d473e00c8e80a39b16cc5e64fe7908222148328df90cee3f9a8a0c359034a45028e5c5911f221cbc43443e1859221041a383e100d20c228e4c82f159d471e41a8b9ca38b3f1c45051c38dd2410a6fcc0850592419433b82fd1bf1470635482790d4946fe7e3816aa2af2dcc5d18b4f15ae2bc40fb8b2487570d6c6fb42b180ea302c1de9157218506a615883ab035146f602f878aa3772e8c5788b2503f23fba8dcc35711da1ca44354f9f907e15f47cf518b907e038c1a4918b1da946de0fc8adea36b1ca48d540858cf2021204bcba3161a2cec5788097164946ce29f853b01ba10e417e80851c3d0ae64078805051a0ae25cccb8915ce1bc45cc50f7a1ee2eda6bece1f01da35f28cfcba3171e2b5c59d8b251756065c18e839d05c13bbe1678eee925324a484c88a2a32313dc29d853f232210f48cf518f89ee14ec29f80d1231d46c6560883315ad24a66c08928a35f2c948d6c83315e946ae1ad9120a35313b424151a786aa448289bc72306a644da8d2cc5700d2335a8d1c067057946861a38f9ea237446c5d08aeb0e062d226a0c3471a81467e0568c8ea33b12041fc84b6a3372cd46468b368b370b241da859aa087410c63e519986260c6c56d50efa1de2c228cbc31305e946564e48cfea3270784353519189ee14ec29f83fb231f02b42e2518d84f60e522f3cb150bcd462e034830aa31300ec01e830a83530fac0ac81a8a30f2e748728c76a30b0d6478851839076138446a86ff1aba1b2e44286ca927f20ec46a893ea3032cec5d58b2515e21e3c37b517f8772081a8bbc62b217d009633c8677004a006c50b8a47136229ac8bb89c0811f2ec45a7808f175545f602f8786a2ef1e3c3af9176a2f7175468c5179885e23428bbc6eb19fe45d64e48cc084ff29a413f4d079a0e0be28b9c72306a62a9a8b8c6ab043a1a9a8b7c83915f945b68a6805b22ae3572800c6e9200145ae8a6805b22ae0222493c067002619047aa8f9d124d45a641d888509c2235437f9153010e18ac4625167a29a016c8ab8086a2cb20cc5c75163877a0da28b0c83317611ade26d86b6a2bf2c9402b8b4e8d6f)) (q (ReplayFast.packedGroup 6 0x478c0a185c50bb247ea0cdc4f1107621f445c8085001a233470e8a1d058620cc0cd4e1d9172003446a88d7004a22f641988bc886b16341d5402589e220ec43e8085001a2354466826305861514412804b0cee44dc8bb802501e610d253dc4f110fa29ea4e4c9c923e929ee31487bf092a29ec2e286812161066e686914d09e221f40cd8edb0d0218a43df8a7a9be320dc5844dcf8356055c0ad851c9a1b01d48aa49e98a8a406a0cdd14d10fa45dc4f48edb0286066a683d155124d337e4178b9298eb20bc5a349c1934e28c245cc00d119a417230ac67512d115162c684f11fc2429c2c683550a8a087443745e789e2162420c8969031613b423d4577809644da1f5c58919ed00ae3b288b91745003641d8577185a270401583eb04c613c443e86cb0bce4534777800d1f8a2314461805b22ce45ac7b285fb0c4a1e340078f4f1fda004c0cb856b1aba006c37484db1e7626ec326400d907621f41f584f11dde45343658577185a27040158263072e18544608ce50f1a1efc1be89270112003c7a78fed0026003476d8a6f00361ba4207896b181e119a30ac5fb0c4a18a430a8eaf22a6249c044800f1e9e35747f68f65003615540cb842f09b638b451ccda90c9915de1f5883b14720bb42bb86cb0772016c4934a3980560fac131883b09e221f436585e7229a3bbc66f8c750dba341c7e288c51186016c8b3916b0c4a1e340078f651462004c76d916d00360aa441b90e9055a3fb421784db1471341e66f83eb107600ac131887d1a0e23043df91ee9a0f18a48f74cdf907621f41f584f11dde45342f386cb0056098c1618e0d143a337466f88c300b6459c8b5878d124e13440078a3121d2343437b801a99bf4534365887d1a0e230430a8cde9a0f1e343df920299bf0e5c312862922a6249c7a78d5d0112003c7b28a311c06065c067801b055207e468383d298eb21a443582af8b1a0d72057cf1f015e1d4a015c3eb04c620ec43e86ff192e00ac3d4822b118618ac30a839718ea1ca47e9850710d644742c68311055e3d3c6ae80871eca3d540cb80cf1ba131d641d887d07d61ea44618397045618ac0158c970dfe098c278804d09c216b48c19169124e3fb40448a31085e07e43788c751db63ce466f896a98eb28c41618a1d0a7231864d38f4e815f3c7c057875887d720ec278887d07d618a41b49013118130b62c68f9091732ec48c08b9a8acf272480143eb84c620ec43e83eb0ace1f2c46088c3216e17ec3158013001e00446ae8a17117216347c8805323dd22e641d89270112004c007801100361e3c1318f4f146e033c45c8a010b120ab4434872d2405159e1f5883b0fa600ac2b3858d00a6141c38d86cb206620dc787402b80563a222b3cc970efe1f4c1f5883b0d96249c8c1915d011213447f689a7146224fc419903287d7159c41d822507d5290659a8ac5165a2ca4414cadf134e2c422d4c0af0439159e278887d0bba437c30a89cf0b750fae41d887d17f620ec43e8299118a18942b38a370b1a0fac059886d0236014c4348f9109e220a441285a91d46406a2d4c4f1089a1cbc127851b0b5203ec8f54829831647a43c18c2d0e5d0fae43484f11e26147c1f58d4c8acf0a4c14c883b09e221f42b38a37148220944148589055a21a44368783043a372416e851e905321f441d84f11482209414c82930ace2314312844d059220a25f1c4171d02219c6e4482990fa20ec2788825146e231431285fb09e20b0c167882900de03ec20b85a917c5290643e8073053212441498567146e20ec462862504c6208475a8a41138221f4039829909220a4c2b38a3723d21e0c131883b118a18944108eb51482012c2d58a69051a0a648e88f31043a3f8a520c18b009200943c18a410b1246a4616c21d21592f8e7988520948317ec0128a69105127062c4872d10d123a670e8acc917b22f458243eb89e221a4127851e84c7236413183eb112721f43148d3487d721f446c826307ba0dec926883b1aa2003c008801309a20fac90b87090e7720bc78743eb8022003c00986730d823c3c661889287bb0ec460e4263907621f44748263249a236441d887d001e0ec46168566855b1c8463a4263907621f447483eb04c60dec1ee90b9249a366c46c883b10fa389c39d83b1055a231446180490bf61894146818b148201bc33c89c10b1246a46308be293831cbc4e04a4184c6236441d887d1b36493485c83eb1c4e1cec1d888c50c4a062c461828d0bf60f74156837b09e219dc9298dcf1383330c414473b91b220ec3e58d5087d7098c46c883b10fa1a0c34089c11aa242e46f886810d0619d44da86df11b21bbc523876700e221f441d856107ba1e3439d83ea87bb17742c286151f8a0f740fa43eba49a00fc6688d5d007242e42788f65148228042c491a9043a366c9284263907613c443e8825059e13c441d83eb10fa098a5f1c4f117c6093c6a6c78304392f8e290851f17c635320cdc62903350fae41d887d07d623a63148fa487d721f441d84f1104a42e49268d9b11b2389c1f586ef0ac2004c04484d117d2006c537907913620d5c65488f30fea07d468685890dba3d947f684db11d234ac23350799eaa366c7a7801317d229bc067801b0dd60c840fc82f712d6303c83c9259134e3fb292cc7210b12495e78790e10e09385e2aa86eb1c2d41e60098be914de) (ReplayFast.packedGroup 6 0x3c7c006883b10fa098c01e879b083a19f4919836c807b0094131809f10fa13c400692191e3e20ec314862b11ee06fc3c2803c84c7360c10e403d907621a490288b10cfa00f420441bf8bc60e843c1821d2409027e43e800d011e20ec432886711261b2c51b809f0f8a3b2a068c20d08110096006883b10fa009446a86ff0e1e1ebc365809e804b20ec06881bf20d627a427880d1037e147c131906b011e0094006887d057a0c161a9901a857b48641ae8c2f016e19f444741bf801a21f43cd808f1076219444986cb17fe3b2a068c08f004a20ec068906b13d213c428d8061001a098c41d81bf0e2e0d4c4348dc9116a0b442d541bf86fa0d72068c62b0c5221f4278800d2432437c131883b0b1a2194433809f0f8a22fc5e7800f240a208406885ab04c20d4c78e409f97f62ad2047c00d107613c443e808f057a19cc3848f37082e20942898e8f013e485c0df920911ee1b5a15ec4f1011e3c7c43e800d05d20f3c2898ee90b1a012c0fa82632432402c81082bd11ee0c121e7c83b10da21bc4668d4c860b21f4278800d24323c7c131883b0a261e1406887c5077601bc7b788611c090ba641d88d51c99071691e8b9a811f0034131883b09e221f490c808f0ce61c2479b8825185e4704435858d05a23a04030860f11aa22c40258e37092618ac10691a2811f003404786290c560714270923e838b07140478263001a012c314862b057a21f4278921903ea0ba46178a890cfa01bc06842e9804a386c3158629001a098c41d84f110fa0ba41688143001e028c3e283bb016a230c7b68ffc85d321f4278800d2432098c06883bb05d23072068c62b0c5217ec1588f0f1e9e021c7b28a3101a23fb215ec83b0e2e240c43588d51162468c106888d081219f4299408f801a21f404781ad8f5e30aa047c025038a012c04781ad0a8e21f4278800d243207d41318895057a30bc54482c30cfa02ac5338e311a3628ac00d8a0114de276453589b505520c6c05284db0086033c3ae87eb120e042215ec2bd05d3233480d42bd801a21f43cd883b11261b2c8ed41ad801a21f43cd81f504c620ec278871710d6233446a82bd04120ba401e81ad0cfa48cc2f2921485d313c400b82d1028642fc07989250a2a028a0d6c87d007a19f491a83bd028206b2047ca69011d071641d858d0a8a023e835901a80b7373c4cb4025801a13c443e80250cf64192012c87d09e20034045883b004a0d241a3833f00b619cc3848ef717c6485a02dc02500b621f427883a120c9016e19f834905da003441d887d07720b2402d886511261b2c047892680b713c4835851b1b9216ac604402590fa13c4006802500b50346345801a811f0efc60e4025801a163479b802481170b2c78d405b90760ee483282c90cfe0c245fb804580f60982012c00d107613c42c68e491e4e21bc4668783043a146c006883b09e221f41dc9065059216ac36088ca801b20ec278887d001a233401280450c4a15d42ff805b0e6240f47fc8d570bb2295480d405b808a189465a8575004a13c443e83b920ca0ffc7e44045804a003446a88cd11ae20ec27880450116016c047408b8b1229f43908419198e022c2f3408f804a0114278887d011e0d24068841310760ee483282c90d0a07140e091de811f003446a88cd0f0600940228caf0b1220ec278886f043a146c04788b50415034643e883b004a4564022858909e203446e4420b859216aa047c87d149e41940c981c1079d011600688cd060a011400688cd11ae0c145c788d517622d3c26d8ba30dd22dcc2a8842f04c62cec012883b10fa2eac45d808f05d21e3c6b28765080e3e0c4ef84030082400c8008af1053a1c8c1a3820b0496078c35b4305804a0034466883b09e2016c1824337877e232a02dc2ed10fa0ee48a68eef00b6341a182c33706091bee1938abe8d6f183c0f0824b04ea1ab2307c4f1207117661658c16866f009400688cd09e221f41dc82c9066e302431485ab1fcd100e012883b09e221f42c6834910de093c28f80b3066f20ec1dc8df8860b003446b88d510760c142a288bc860b003446680d12035082e314862b116a42241058305060e0b34705419b98422bb2068c025107613c443e82c1067e20946a980d1038200f4201819b04160ac443b85ba856318a431580128337086c14b86fb1f7e382c46540d1867e0b0441d8c571ec60c1a012c00d11aa233446b8263107613c443e80d116762e3c02280250c4a15d465a84250336464487a91b30055066e5d88ba317561e3c5a7918f0dd2136c6858d6513be1f84801876507562bc2012c00d119a034402288d511ae098c41d84f110fa00942c485d90056053e1f5901a808b20ec278887d229a3bbc6868a7b09a1009600688cd11ae03445c788d517622d3c26d8ba30dd22dcc2a8842f164a098c59d8a8f156e298441d88bb011e2eac4e889d31aca1d943b087630f1e24ec66d896f13be00947c19003161a011457883130c1e193c19b843508da053c35b40d1801a2354466883b09e221f40cd86250aea17fc15888b901a246448d989e881a3066c31285ff001a233446a82b1117232d4212857511ae20ec278887d231e03442a28e2b203602141d582fd1c3e446c4868d490f1a28f245cc83b09e221f48a68eef14f619020cdc00d11aa235c278887d1172066c2c485d98e4210644b485e70c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32fc2838b8f176e0e745f78885170639a43c44bef8aea13bc41e8825208a02546e484171a912f6e25483530ce63522401c50719c62d944758b8e89530c4456b80a5107a2c9457884a9002e02dc1ae88ed1d1221a45b985470b12033c5a7804317de07b46348673203512a61888ad7107a2c9440184a9001a325c28387af1706151c2ba85850da21b4c5b98e31171e10940f6834f0bfa27c458648038cfa19fc52344a9814a29a45928af106222b5c41e835d11da3a244348b730a8e16242c280cf169e3e14021810917de24cc0f686bf0dae109471640478b1a011c87a8dbf06b6205402d807500e63f7c40184a9111b22341254b658c7a0a1e75a8b72848717ec30d8fe480fb0a1c03e824287ef212422084b7233a00641fb8e050dae2f6c14b80088bab2d942ea8bb6954f0b04553507989d2363a835c0e101ba251401d4fb5909214dc0c192049e4b1d8c7924d89907e36227b7c57506aa11c405d8f6f024a04a44718fb48b630d541608d931daa05dc2d849f5905e2e0a42ac83d0ce6396c4fa86d6900320fc4208e61034a20048a0807510a940e67ef80751c6a40ce333866f2057056c0d35021907e20f42c7872109ce23ac89e914500ee0d3c6148d8f0996120a809c8410add400642083471bed3cd689281610d020fd479a4ffd89e6105c29091250d553f9e30285fd164e003458c4fc98bea282270bc4ef19952ffe5ff8e168d6b0aa437484db0086065c32789bb137a255c6e389a51a4a118c35a90009f8b1e5c7dbc6e9114d3e960df90de9f23060c0934f6f89de20fc2c684710a8a17d47f043c79cb6111477086730e120f1c0da823724913d8e2c28f3c9ea3017c2fa4f1d976e18045c14f13a18e2cda75aceb515ad3bde417852b159e033c58e4eb596763ad45924edd96d22dcc2e68b669d9b060452a4c3d987a242a75acbb71f0a30f42554eaf863a3b72718cad715e22e3c59d8b2517062d3c5b98197182e010c0678f44987b28346b483d692c313c44b0900a87db19f471840078086065c4058d691b8e042c61e84631d3210dc06383ed000d38c61f98fb69a5f34bc3c44e1d889234f403b8e1c9c5737ec5b34e2796320e745974e1d8f62363a70dd1250a41343e5648b691a1e2cb26fcc83d0e0e1ec43c24de78c3a15ec29f4cad8e5232b26f0cd0d0aca01d44fd4ddf976e439c44f45999eda16626c1c61309c6199a6a9c4ab073a48bc5064d4d910a25726a4ca372035324e27785410a76060c6494d1d9a0e27ea68dcb0116622c6c1ce91969a2f11a465a4d0d8aea13bc41f8f510bfd341e03a81830aca32d2649c0ed002e1072647c4ef107e147c6e48091002e30962ff90870a81305e067855511310f8e6c983e31da930265ef836d14892ffe4c486bf00512fee0da8c6897af109472d442d885210b45eb4bf791da345a2e8c5d117062e3c2e48b6297e3186468e4be390f2226c55ac3830bd92a7641e871710d52a3638b924695130e043438d6c8c73060c31944059042208c202423d96c62dcc5c185c9047918ce319800d0c7112be40e8819198a083c2574a7b898213343374a1b89e613d450d4a718e42162454e45638b9a158a402c435009a11c605e83550b1a0564094428d901e1a9403b828d08e22012407c6a51bce203c238c47109d129be18d81f9184a35ba535c83d17e1299e31e8525170a38e42e68d18869b326c2a0862d0c5e026c01d86410f820d32515c7bf0f72112a50bc15d0f0128063398dde93d30dd458749d9802640aa19bc7c1066d273e3868f6a932f004c0078011142d249e14282991261243642187c51181241e40991708e331edc38c45678ace35ba45fc141191d22f63be88088e0f19cc38386d091732cd45a4900315d5224e0de8218911b06d4110487d94d22bd20fec1fd0d7121de1078e368ed719cc3b547eb979a078452247858e1219cc90247618cf61c5c7c54719908e42ea006c00d04fd1bfe51b8bb08d9728dc5d140d18e320342360c07300ee210c728867b24351ade6e781208d0b083c55e44c389861712315c8431c09084642383bf04220b2c1874629960620cc5cd46258ece2c32307c7251925179e38586732381130e26183fb191d05f6861817d1195158e766888a8a2b359467f42298ce608a219bc847066d124e33a91c088ff249c4238f548807340c41643cf856637821b6c67903ba1a9a006c00d212d0af605c8c3a8563358c36842638ce6482c4e791e6847f2ec45788cc1167506fe34e821c817f2ec45d58fcf1735027e5808b0918a22be201ec673082e021401e8824811f210c33e9232807b0b4490b4025841a38da006c00d004a00f43128c1a807b20ec0128589001a1c5443488d7192e2a0c278887d243200f4047879b013e01d43e1843f157a01ac5278e050432208423f807121ea08fc0a180f309021464051409f94e2027c2098039007e46a204fcbb909da10ec23d408f807a21f4278800d243220ec01285890e2a21a4314862b116a22c455a923705a2050c2d58e8f0a350096012800d0c4a32d422284470aea20ec278887d243200f45388e1e804b009401ec00d09e2300c3dc867b107621f4777914d05a229ec54682b1229d0096047802510fa20ec278800d0ce620943849219146e30bc1689217082e470435486a51d02018411b84350a4236d48be80be804b003404f8563004a) (q (ReplayFast.packedGroup 6 0x141c2c2858d1eca30cc7a784538bfa346216dc0130022003c53687df0022004c0078a6d08a2114c76d92110e36237c3bd841b0d4a1ab440982da8abf237c60a4473883e1bbc85041af936a1bbc824412f8b122fda03ec641108204bc320806718ae3b6c03e816d214101f60d7807d1e9e021c7b28197001e0044009884104fe12a46ae864100ce315c76d832908e63662254c5750cad11ce1768f9d061e0e5c6748c9088a70044009800f082b20e453641f58b1e157a0d7c8d50b5901f61a48710808f004c008800f035e07d47a7804710820d24254404783ea3d3c03e89d9001e00440098547035e114c0238d991076235428380530e361052229c1f51e9e01f44ec800f0022004c2a381af04fe21646ae80391fd245047f685511ec9011e00780110026151c0d7827f10b235740fa8f4f00fa276401f803908e60d5476d80471eca15447f68727090210642f04047835e11cc0fa8f4f06aa3b6c1ad800f0022004c2a3827f00fa276402388eb19c647644198a470bd2114a239c1f51e9e01f44ec81af04fe011c2a380130022003c01c86411e4e049c09280bb0ff6055c52381ab11ca17a48fe845323b107d603e89d9001e00440098547035e09fc42c8d5d007e00e42ac85551fda157c7b2407d801e00440098547035e09fc42c8d5d03ea3fb4239807d0aa215647b28f4f11c21fec2684859907e195a3fdc27f0a8e004c008800f0072190409280bb02911c460098011001e2104254c2c9231101f623981f51fda1f4c0d7827f008e151c0098011001e00e4320806710e221b44098817108220f441d883f1eaa02246cc87cf1aba10bc3cb85510ab23d947a78125228202ec04383c3073a273482181f9132e26c4391807d13f111ce0fa8fed0fa606bc13f854708e612a440a883f1aba15442ac8f651e9e0d543fd90a28953004c008800f0e2212a23fdc5e9096e04646d3471184fe06bc0fa8fed001e004400985470cae35742ac8f4f06aa0522239c1f51fda09fc0d785470026004400788590cae35742a885591eca11cc7a7465789de387a239c1af11ae366442c88630022004c3e9800f24820224477808722260d541ad8f551db628c40fc839d14ed07d63e9827f035e151c0088013001e00fc01c81f508e6195c43184812352491420c8eca8caf1f4c0fa8473035e09fc0098011001e0ab451b888e88e709fc0d785470022004c007803f00722044538885d235211cc76541f5835e09fc37081f5010e1bbc76541f58026004400781af04fe1b844da8a8301121f4c3208067078a195c518871103ea298c62b87048e23210441d87111ea9195e0098011001e00e439691a283eb004c008800f035e09fc37089b5150602242a3886f0e5a28c418d82a903f2195c7a781f50e23268c6cc46e194e229fa0fac27f035e0044009800f007e190441d81f518b63d942aa8d5c8caf0f1413f81af0a8e004c008800f0072190409381250312055c0d581f51b32266c1ce8d6912ee0f4a2fcc60b1a11157e3938f788a9f02e40d181208a9b018c76d44b78bd2147218cc6551a89011e2a380110026003c01f80390dba0c64044804715621b8437686e70abd011e18c80890dba151c0088013001e00fc01c8641008e006c36f86e90dd63c3c7f689b12352120424191a1083244dc53691331e9e153c6ae883f0cae17e2023c6dd0a8e0044009800f007e00e4320854d1fda1c4425b8047107e316a023c54d1fda151c0088013001e00fc01c86dd0e2212dc18c8089136a1b944d891a1119e120c2738f651aba011c2aa8f4e8e2315347f685470022004c007803f0dba00e4240841904fd153618c80890dba151c0098011001e00e437886e313623c3c80091170a9a20fc6ae85510ab23d948fe8f4e8a9b151c80088cf07563fcc7a788eb0ad63d9218cc6dd0a8e0044009800f007e00e4320806708120c646ae854d144220f443486f311d61fec7b284830aa23fb2379c83d0dba004c0078011007e21a43c289b50072006c92086f511ae46a47f6454d801e019c0088641002600fc2a386dd0632357401c8fad0e221534240801b14da1bcc20c8f0e86330c6442486d68abf27647878fed0902120c20c84e714da157c7b247118022004c007803f00723eb463984e70e22120a4c8ce6111de3b8c1a7887090073cac4ce460794d228dc85144a9946e291a0e2c9e310d9025e13f8b8f16ca2c942548097038a1c3c40141c58d5e2bc42928b3b15ae0c745db839d171e2a3c5308bb111ea31e47448ead190625dc36e8b4f038a15ac26d8607000d12a65c78b65107e12a41a98cad201912a680d8b8f16ca20fc59d8b25176e0e745868ff311ea1c6c6af835d095226446b49197018a467c38d84ef22b618546864991961a2b5c592839d1321278e437872911e9025e5d18b8f16ca15d441f8ad7164a2cec5db8af103f229a4586835d012e47b4437896b0dba1c9c38d8cc9169e2e6c0218eb690072e3c5b2883f0aea21bc90684a98e1e20f456b8b2523720d4c59d8b0d100613bc2ba8cbf0952141c5c7851d0a3e2edc0cb85c717b62d3c6a4856b007a22144f14bdb9916306c06285fb1aa5278e5db8b831e3a34ba401cb25107a46e41888ad716e6200c2c28865171e2d940068b83182e26cc4b789e3072e301a401c70f100512a6592870f09520d4c586883d23722cec5ed8ad70aea) (ReplayFast.packedGroup 6 0x11c4a5801d063607e404180cf01a603547a780531db605b479c8397073221fc63588c50f1a17ec0d78037039629ba0d7c8c90d7905b60318d5d03f20044007801300b6006c37588d7113a25ac6648c0f045a0744787912f22f23fb2041c167011207e4055808706360044007801300b6006c37580631aba0aa40178f6511ae20ec023816d123a14ac2fd82f712d635a44d28c0f12ee2fb44cb887b06d223041cb878d07a61fa40c4808282db07e418d896d05ed059e05580870022003c009805b00360aa40318d5d005e3d9446b883b008e00fc033818f0f0a1bcc4cb89b50eba11fc18d816d1db631047218f4f1fda033c021887f029227944bd879e829324ec48e810b0a5606242fd8a98815700bc7b280ab0292438476d816d107632f40318d5d0112495c39087231e863f647f68a3118c23d520a4c0ab005e3d9447780631aba0044007801300b6006c0238d99029239844388f4f06220d5c1a2834f14623d5476d80cf10d220f404489a703f23fb417b896b12da303c48e88391a02288c53688031e1d05260318d5d1b3202ac0178f6511de0044007801300b6006c01f81671f72297c0a4831106ae0d141ac8a311eaa3d3c06781af1fda269c044878523b50b6e511860b1cd906be36e8e43011207e467d86b882cf00440078013107a059c7f68721035d059e0448d99005e3d940318d5d0022003c009805b0036011c13f8033133a28dc7d2888e829323bc43640ab805e3d9403ec58504fd00ce30589a0805f016c0088013001e00fc01c863d005e3fb4019883b0156022438a91a900fa021c46c8cc305b502ae019883b005e3fb431e805b0022004c007803f007202ac8d4858900fa29b404388d919861a62055c063006620ec31e86330156218403e88d3010d01f6019800d15520044009800f005e3fb42c48a6d0b92164c7a780631aba17f4023864100ce346403e40ab80260044007802f1fda1c844da86af0066018c31e863300b61cec52388cd02c61f2c5dc80ab18921082055c8750e0901f641c807c806700bc7f68011001e004c02d801b1b320524044879700c618f46cc800f0022004c02d802f1fda05240448d5d0c0a006c023803f007200cc44f86dd0dbe28348d48f0f0fae164c0558f4f19e63d520a4c83d0e2a4902019c0631aba3664302889f141a35940318d5d086218140178fed0022003c0098047129600743208067113e10cc50687d70a561ae40198a6318ae3b6c2f080ab8c82019c62b8edb0c7a016c0088013001e00fc01c87212352162420a407d94c6315c76d402f80c63574008800f0026016c00d802f01121ba403e8d990f2e229a03ec011001e004c02d801b005e022437484db00c618f43198d5d008e003455485fd005226bc3eb89a5181e26ec1718645132e171c619887b148e23340b1889b0f1a4422017c011001e004c02d801b09b611440318d5d007e00e4033883d0f0a26d437a802f13621c5c4bf9241081202ac006878d1eae1d7455487e12346277c1a3835b0fae3d5460b8f4e805f0044007801300b6006c01f883d0f0a26d4031863d0c66357403e802f1b32003455485fd0d16021c46c88d2805f01f40218011001e004c02d801b007e20f43c289b50dea136c0318d5d008e252c00e802f0c0a297c0a481671d32103463b8a0f1422269466d82650fd23bd4326829f1dfd059e30286f509b626242588dc7194626f44ef88a51dea099426c87e90fc2246c0b3414988562624191407d8022004c007807d14da3d3c0088013001e00fc41e87850446052416dcedb02db004c008800f007e20f43c285e08293018c0098011001e00e432091a50a7101f6008800f002600fc41e87850fbd018e0088013001e018a02dc0130022003c02d8063895209fa02dc0110026003c01f803900b63fb40fa8f650e4e11cc043807d1eaa3574319827f0b12325c2408d9900c626742788dcf02da05244b08f07102216ea0b6c0130022003c01c86410a3232dc61e8f4e82932204278895d0a3a054461d8a692145018e0098011001e09fc02d8fed0e4e00e401f858903ea3d942398087192e366424184cf1aba01f47aa80470f12284466d80ff14ae291c2e3855e80b711cc03e80130022003c01c82db0952018c78781491e9e16340b689b1086a47f41ad805a82db0b6c0078011002612a46ae803f00c63c3c6fc8089085e01f47aa8473010e195c6cc839d03f223444e9896f1e72107a0a4c0110026003c01f80631e1e37e404482db0952357403e8f5502da2702031c07d1eaa11cc007801100260b6c2548d5d09a23d3c0b68a31134e02240a48a4714d6018c1ae414994d20522254c83f095105b632b8d9905b611cc043807d1eaa011c0098011001e033c3888a4711be1dfc5548a230fae28340b687891ec91c4639486571b320b6c239808700fa3d5461e8f6511d6161443883530291134634382db08e601f40098011001e00e42c688590e22237c47584d10ef61ca41ad886f00b7205402d477b801e004400982db0b1a216403e80390a720522388c00f0022004c16d858d10b21a1c03e8039221e14e4382465785b61144239807d002600440078657148e018c76d85e111aa21cc031883b0e361dec283886b113616142c685ef06ba0ad488f4657801a2aa4007801100260b6c41d84a91aba11cc043807d1eaa011c4178f0f0e36))) (q (q (ReplayFast.packedGroup 6 0x44022cfc037032e167c32649979b5e32c24bfc83b11ae21a24b6cd5b182d258633a876f1cc9252e38b91aa81af072406b49278c42181a492c4671ace367a168c2d100d9246e2248d3d1a71241600c867f18d11cce2c4861487a70b4c0a68733173a0f4c47284f11436131c4199131176d131e12f86750d4a131c89381fe87a7220c169814d173a19d43998503086a0d1c1ab8ad9164e2cf448d8eef143a0b44036841707a61a942c28905226230445c88bb7115a179424b8f7a9237286c0ec8eb91ee1239644186751dde287474082d111bf105c03648c9807a3a02463c86f10da1c9c47a48ad8aaa299a452d2090dae31a447b91ce8d8f006400a90d50d8e1a9a447c7ab0f5a181a044c07501111dc641e8e4c88ef20fc2be888d0a7d11be3b789210ee2223a202c35b048a012c23784770809223e1bf901a898f206c40f8751098e1d5a446c4fb09f201b2112c8c1118608940c2860690eb14a429685fd1bf5015644183b500a9216605c81610a39200e2c68355017604923fdc83f088e489c65a403985521c0c284875b00711f7e73780288f9b31d45a747bd9f3e012a3d8cc7117911e9e3cb8d9e8f3f28343c4477f908235023aec75d22dd1dee2808f1a8ebb20e468c8af685cb0b941b48c1d0c5e181a322c9e10c891cee5848ac116022bdc57c803789b600da388c5e504fd1c162c28a450a3a329c2ebc0b500d902460488dc88a4f17746a6439f8f4e249403642fd9bbe2e8a119c84105820cfc7df80730302086c52a411198260b0460f82331f7e0444048906d073e0bf41f4c4170d5108ce3398c190d4d014641f87030446255c384805110ce16042ba8acd00860dd459883310a4e34940e4823315450146681805083e70fa476440518e0a2e442eb870917121c0c6b289570fa62cc415480511ade2c6a028cb310e1220fc2288223009a16c41608ce7067e01fc56681f3039208cc277805110491c16384883f08a2088c026870312ae1f4c8708b3105521c1458d85b10582339c19f807f159a010c19881f31a4a07240f68233060e22b4197470596622e241118d6512ae0bb40fc831b205e08b41618675143a072427c84fb20aa01b410f90a48c1f347c321875283ab13d4279806d103e1064307401183aa0044833429b882611ea12dc6070426096c3de829a8de719f422286eda0ae186435ecedf1f6a415a34cd1250a391a2e5b086a68d0b02f42f5851c8cbf389465287cd0996415a32bcad90f222b4a2e9c67b0c86174a320c2790f1517864f087e68047008c52640699b62296c2f0806889ff13fc27e806c8bc30614503407191c6330a037c791175d01b6036807100de181a2e9c73f0da104d644081350b85160e1288a448ad31ca42c68fd300962234124455f8f661ec4303454d8c162e0a29cc8d9128513664198afc89a3458458444a99022206c2e9433d867a3b52241c5831d8511fe40c845f1022206c5e9853f01ba03844a28db088e7206c22585650867005c6e44431a056199a215c1b50431107e49a8c71144510566218fe0881b2cf40068b2e87fb0efc1e086850c0d0f86317862d0c0d0f4e41184171b910f0e39187f4864f181c30f856883a3238462a8be28397182c7b041af8e0633242588d251bc611820b6c815222a422c05d8f73131d059e39086e1083229c41568c29090a198477d8523103e197a082caed068e2c8206ac57b248902ae7d98b5e811301dc1e1408795a62c84033c5551a31018e205851c80b715d422087151836011e71a91a8807f31a41fe86d6807307cc7588e98806f065c2b5864e805f186c493401d8f1e47d2009c8430025006e3768105118d004e38686730dad00461348244801f0044009800f0036291c017854c803700746cc80ab010e19040178edb234a3d541ce8011001e004c02d801b007e221c01b8a3106361cec01c885501a900e639d8641005e3b6c8d28f550156021c4438037146200746cc839d00c63574008800f0026016c00d86dd0e121c8404490051fd900de0178edb0156016c0098011001e00e41a991a30e46223a017c02f1eca00dc47090a0806f00746cc80ab010e0044007801300b6006c3208067008e28c401b8a631082297c0b38f9d061e0e5c450416794c62104193801b0552284c4898f9d142a0c3a01bc0ab010e011c51883270022003c009805b00360aa40318d5d003a36641ce8037155224d47e58a12806f003c008801300b600bc7b280470156021c518832702ce00746cc801b14be00dc7a7859110d209fc7d285e082cf00746cc80ab010e0e745188011001e004c02d801b107a03568798088810707e45dd4047803a36640178f650022003c009805b00360f847aa8047107a02243cb80371e9e44643918a371d95011e1f08f5505a600746cc802f1eca0044007801300b6006c01c864114be00dc7a7835b185a16447e64037803a36640558087073a018c6ae8a5d081d00760178f6500260044007801d0b0a29b441c841e803b00bc7b288d7107602ac0098011001e00744d880371db60d4c43640379076004c008800f0072190416980371e9e0d6c6168fcc806f021c43f80631aba20ec023886d10d20d1c36e872d0e2e3d547f68089019e10bc29689af1366303c4b784671b2e465a00ec47f0022003c009805b0036059c04486eb00c635740558087055200bc7b288d71076) (ReplayFast.packedGroup 6 0x2e42c681209b93151c2a88559159a02e4090436b87520daa696d07520e214ac6a380cf158d0dae43d883b14d21dbc33a91ef0f7e230426284c9186a1d6407d806d06d634b26d8d1250a45368e2f587049b2b380c5628adf06422c42193c87b1076235c67d83bd07760c9a6c4c1df038d33ee46b887b10760da446187c1124d2fc63058b17073a2cb2336c66910ca19b25e0c57509de3a2434e8db89767240c67d8c828e8b1e5c5c78b731f6e2d3a09cc13900d908160ec82048a6b21042ec40b5982229a43a2827f0a6a42bc7b180b51e612e5e84a8d95186914d65cb8c11027622043bb85348e8b29a43ba882c8a6b13c403085c31ea6125c3a282d106e6057450e8185180214d43194b97982204ec4408777201e09fa168c2cf05a115e62bc8bf08617204c410830b03823efa348c78d14ad16c60718349009a1a442d88fcc93df0b0c4f74385919a0e12544c66b0ce2187c275490784ee241a400c0b90bca14720d2c83f06b206948a08f911001200e2388a44858f02ec1aa858d009a11c46d1880302ea2a2407a82c717820baa544c4ef1b62362252dc88320c91f761c5841c8dff003446b8b7f0b9a2e322f7c6ff106629a4584449190fe064c1dc88d706d2376c310861f09210cf616483491082164c071833d1f7e0ee46d58bf1118d110e6b58c04879721e41c18b150bde226a001c0030a8e221c52d4003800609fc58483550b1a3cdc5448b968007000c1e588e322c10f2e41b8b9704fe1c2459c844317660f2c41e858d1e6e0d2459187dd171a49148b047dd9e6e0c445b887dd03da401c4cd47dd8ce61c2441e89670dae1e3421287dc800737241e58dfb00062e5c6f183551be1378e41e8de304fd37ee41e8e4504fd110e22186fe9bbf1c2471e80028887110c59c8d4b9b3609fa221c8871a960f2c1e28ddf1ada000e41e8c831fa21c243398ea30b1a000c2218e711149378e2c6886c9bbf352c6e4ce4904fd254641e89509a9723341558a5b976220cc6b68b0906aa3cda155c58d04fd037638a82ab14b603746a543cb946e0f2a6d8c3550b023f847b786651b450f2e1e591a70e1235b25e5c27f110a1fec8228bc7888a1af21e5cb0910661bfa151c019088a2152034c83d0692038c034882307962232034c3490b023acc5e5844705460614034882123150a8e1518db080d316045e584471d6606148c58bc705960b340344d59a436482491383031ab136c66d88537143136fe0c2921a9b4f3e5c6cccdb90be9365e43f90d89afb28dc68c4d5d84fe21bc51b800d10da3e9438d88f504fe13c40df851b209a09fa1c3c38711e9354627880610a3614742058e8e9a8b02ec7ca4d418b12231a69ec8330e5532463948357119e23b415b85890ad201dc88e498b9316324269cc35309e215142c680bb1fc2205c6e682ea9a6b20fc2ba8cac99d336046748c7c9a5f20cc3894d198aea20fc744886f19f70d5c47a4ce98bf632de2128cb4996329a46a44ca596c22b0c57a83291621326657b839d161d325658d8fe7162d22fe44288be99273b8c2cc4c818b1a31ce1ad8902804f13dc2c080e1004d296e52d8d3298c71b4c11d880c98c30d1c4814c5f8a7e3e340904c5b907a3eaa62ac2890489075e1a981d6988311147024ab1819e354a54ec35b153925b65b78ad312da4322486c3691a6a24341de86068f9719346d48cf2870b3124558409985920ee410088c3099a430c3e58aad05260dcc1c28099028930ee38d850698671abc57b8adb161e3afc1ce8082833f01d40cf861d153130b689c8b3a982b20cc75e443194f613042184bdb97b62fbe0bb8a98951b208c40f8a8c8df72fbc56286fb15812fbe5f7832d06522b7a5f7caf706622b6a5f1c83717352f6e54c86d5034d2ee65d88b3b15ae2e3c01b8b4e93431efc3e0860689f7236427d888d103620fc7bf8f5d0af6186c6318c9913412ebe277827e88472dfc300842296cb13e400c8017107e3e7c2be8439068e14ec2a081831af92d8688690fd15ed1ef639191ab226e0d4c3de4b5f8c023602558c87918bd27fe44190449087210c4ff4aa995822bf48678fa2954710bc7c38d469503269c57e4a6b86120c1c5358e0a94db03bc14b8a6b802a086a1d6c60701be0eb44c34a678a82324c0c189fb0a3d298e03a80730fa1297e5768ae119022b8a051c0a300d9297646181851929039630386330f6e30aa01dc0e50075203e7a68b7884e709cc4074a5b8afa1c542208f01099a1af204fc2a90fa62be4381809e94af21fc41d88d91aa114f64ca88d70c363f5c362853c8dab2a640ad86d4835301cc0d44a538cf63fea488c911006d293657e8e3b0c0a00345874a319ace35ba50dc425143515762fe855c939f19cc1a981e3139e092c13a8a30948f15ec4bf4a3183c63e9a517c047235214ec29e8075150128862be87211af6110477084c12351286e3c68e5a942b06143194a078e46327a4fcc0cf1c12305a1c9c8f116e50e4616282c700d90a361c883930f020a322f6ca2f061d0a362f68a5284e70a3413949278c3e249a221c6731d0220f4435835d1d422154924844311ed278e339888d09f2441c2be8ee108821f0c8d449e18e06400a3d2c4250f4927661aa85911e6d0636196810b0212063481849c193be35940c981ed17d926d61b488c3218626c6266863293432f1c29e499d8e36)) (q (ReplayFast.packedGroup 6 0x13d40364093812601b2061c2cd00d9027604e806c811b02340364017802e030a08fc0170289005600a814481db005407640ef802a03ba07ac01501e9037e19886b481532edc8738be71141006e3ba8b7307a62ed400d8ad70ab602d45c1876f17622e8c3738ab7151e298460881470eb62e3c1f380a911f22cec099833515660d2c4f989eb13ee172c4d28ca30d7e244c17e8609113237d443d80cd164a0a84423890f0fc502a63ba83d30805006e3ba83d31822006c1c4882c803702a43ba83d3176a006c2a980b507ce1dbc5d88ba30dce304459d831f10a627ac35f8fe504fe02e42c584191b6102a63ba8b2504fe006c1e9876f0eea037c47c875b182202d45c78bb50aa6047c423887b017228fc5d88bb517461b9c0548d7f105902a659d8af1047e0ccc054411f97622ed45d186e721ce0bf4507827f105a269405c8d7f047d037e3ba83d3176a006c2a9876f16e602d45c18ba3176230440d0834304fe02e406f8bb721ce0b6c3a280c50b16048a06fc0b90342211c1d78033023e355430380df17f2061c4118dd502aa289208fc033075e211c43d83430cea047c3df84c9098a03ec3ac85c1104a0c1c27a81bd00d9047e42383430c6618e41d68dbb17f2047c11c824107d23752019c87b00ee01cc319833680371dd45d183d3176a1dbc3bb8c11003600cc5b985471f32155c0d18b4e80671dd45da80330b0e3c62019cc110eea1dbc5da80b5170600cc78c81a3817217ac20c85228067068c5da8b4f16e62ec40198f19176e17ac46e8a8880372dcc5d88ba30dce2cec13f80b90bd6161c69d852309ea13cc34e841900da2d3c2ab842f0e66031400d83110656304c58647338172161c2f58523080e068c2a7812300820c4463d43e797062e3c2fe8b7285fb3c7417e43d3829a09fa1a6c2d11439053604f872314d202d4608876f0cea03c41e9814d107e46ac2ba8c8f2002105c686834d1afa17ac7978de113f6187465a434d90f60cbc754834c829b0f4c04f87230eee30443ba876f029a10d42c680b906b620ec69d8e0f10e105361e98c11029a17ac2c28dc2829b05341e98828829b027c0788a69016a1dd43b7814d0a8e0f9c268848323aa1ccc4f6caff10662e0a399c5fd1a5a1f5c4dd86a31c062d3a351c5fd09b63f0c32685cd02650f9e0a68547013e03c405a876f06ae0f0c1f38b8d16ee2e245a28b6900662e421f3c76f0eea02d404f80f106ae0f0c0b2814d0a8e29a41f38b7f170a2dec5a18fc516cd0f9e4198b09161e2c1457c803315f9053604f80f100960f4c3918c111b721a8c0a6835707ce21c2241d165160105363b78775016a29a41e98c111b72105c04f80f105a2287441d8287090605321e9c09f01e21c8c53480b50eea1dbc33a881509de13d4279843500da076435484070a1640046fb835707a625fc268873317462c945a78b8f15ae2dcc26d842f0dd215ac06789ec8e6720cc229caff15ea2be45808afd15ee2b042e6856b08a512ee2e6803687a7027c39188150cea13d4279806d03b21aa42858df706ae400421a84ef01e229a405a87750ede1a1c0b2848307a62c3a241c4d90906182c0e14483954a28343eb8d2d222215644198af882cb2ec45db8ba317062d3c56b8b730253156401940f18e460754399409f9822372413f809f0bd603c409484ef090503c604f876f1822372413f86750b0a17ac42088830592419470684f500da0564078866909d612ec2608c3481e3054c84a8b97098a36aa04fc3790ede1dd460880f11b92210413f8e0b016a29a43ad867511ea39241568bc102ca446c2688e3923aa220c16490651c1a13d40369149141e269404f8eab165237045984e1f924a2dca705c77501e2382653490f682cb05945b94dc986f22fd63ba80f10ede29a45f4cbe917ce20cc5154be9a3da47c45f48eab166a2bdc56f8b11062a020a5f4d1ad233220cc6198b0497cf48a45db4a2b99322bd24e2cb6d0dd62b8a46fcbe70a7515b643d883b11b215843aa856d0c5e003a3aac87b11b220ec2b088c1118a1efc1d9800e81e303c413f41c390662bfa099cb8f1676065c56b40f181e221ec41d8c110eaa237c27a84f30a1601b409981c310c227120e1c06d016a19d435481b70385237e07888298cea296a3aac0f110f620ec60886750eaa20947788db9059a237a3aac0f1182219d441184f509e601b409983b917e9190e46c8e5282671f043df8ff9001e04cc84a436b98b2330459441f790662c020e1c87b0eb212642628a4e82cb2ec45d18b8315e22e3c5a78bff15ad04a602b87210b1210640248f330e6503c65348c1106d6236407886e10b1210641ae80b91b6103c643d883b016a304433a80f1065e13bc2ba8db91a1a105c04d8be9069a070c3218a2b0eb103c633a876f0eea304405a8a6910760c9c1b588d901e2163405c804d02ca378c09488630eaa239427a84f300da03d40c0909482cb056460840f190f61d6c8ea80f102b207da078c16501e107de7028dc903ee20a459441f7992a381470181f70bfa2e2457389a7159907de5728b7b03ee2b2a702d157167537267f5804d1c06372469689af134a027c414cb3510522b1204fc833013e2b6a701cb4516862b1c5898b291bf717346f8c55508a50dae193887b107630441568bc106d60da446187bf0e821cfc4d8844d02fe03ec16883729bc7) (ReplayFast.packedGroup 6 0x2e7c5d08ad1166a2bac15480430ab212447f98b1f051a033c70288c10f1a05248424299805e01f44bf87230e421b7446b8c831076237414c8b3916522cb459f8b37158a2b7c3c7842f13a2010c2ac8d3f123a3e0c2fd8cbb099e2c44819807321860f0446d4299805e01f44bf87230e4220ec46e829915de2b8c5708aed157e0b8c21789d1123a32ec2488adc853300bc03e897f0e461b7446b8c831076237414c8b6f16e24314154843110662bf48428ce7226a277a218c02f071f07445b94299805e01f44bf87210dba235c41d88dd05320e3c5a6843103a22d3a218c78f055220cc57c908519ce277c28a8b12871f0a64017807d12fe1c8c39086dd11ae320c41d88dd092223040e8878d1c0a119c1b489d1123a357a1b4cf5f05c50a66017807d12fe1c845a58ad3134e1244590414993be279440581490216062453d402f921a00bc46b883b00fa21b41a9897f071e2ab439787b70f6a1fdc49386070cde05dc36a402f90fe0e3c556807d11ae00bc3d787c50f863074493860700ea2fba017caad00fa235c4bf802f06d20a6421887b50fee47dc303443191ae20ec03e886d12fe0e3c55686f30e5e0d5c5ed8075086100be1c7802f155a17ec49387c10f6e1bcc21e8af9160a2bf456085591e290e3e5348aad071e249c3e28491087a2f041bc87c10f6e1e343bd8af515ee2c145848adb21de1bda21ec8370ef50e3e46b883b11a60e3c556843d00fa235c721883b14960c9c29884e3156a199a21ec07d1782235c721883b14960e3c556878d0ef6480c1de84e32066243c4178f92871f235c142c83b071d069e14c8fc0805f2ab403e88d71076186c43681a7005e01d421e84e30af229ec64d811309f640ca017c1a70c3601f446b802f1b0a11dc8088368805f069c523871511ae01f455682850a7a181c43f802e8a7b430c0c08cfa834f235c03e8aad148e0a1430d81a70f8a1f0c29e8a490c0d069e46b807d155a291c142883b0c362ebc4ca86b309961a7c0d3887b21850a1630d87b70f6a1fdc303866f02ee05d46c28284955b235c41d88c095032bd457c8ac115022b6a460c87f18d623041dd89268c430c44436449191ae20ec43f83b909220804635828506921884493861f05262ab23bdc77b146e2e6a3bdcc3107022f645cd42c5858a1dea6bec6730e121ebc6da8e5b046e23dc4974d7b8ebe00726afd07316e12ab643f82c923ba2ab26aad0eb15820c8457a4785914a333c03b80730426492c3c283f31d01333e73988a4983b235c60e46d591ae21fc27086d4983b307436ac92706d1069e46b883b10da25fc39791cb0daa2a641ab81a6921b235c43f890d2472249a5e0c58f0e5a25fa513c57b1e8526a638b8cce8ff333046d78d9e86a320bc5c98fbb168e2e745e08b8683531c3c4768345035221041d7924f06a220741838a6b04361a3407787f9144d0d464d48351099a18e2426c8eb0b0a21c214dc439053511ae426861d08d534b62ba8349067e323a68ac575107e21bc2b78349191d344610e90de99ef34d46a44ce3905e2e5265ec83f0aea375a653c4cf0c9531ee0a180a298a716346714bf986ba1dc2519c8d5107a21fc48684bf044915c642485708c4f204440e8a328c47189c311860697bb31c463b4bd9910e41725e3c445088e21248354bc1914e2daa46dc9270d1905ee46d87af0752377208fc11f02f6005208fd08302f6047a5c8c8131c9d15c62b884470a750a9e1a482a6970b16147034ab3806e265c4de44ed8e12162420c8481090a10fc2764aa98b0a32f2553cda9182d2a26353868b03ca077c1954007800e25da512c33f058220f410a8a24947f0cc4692408b858220f404588250cfa01b2512c30718ae060407749f7842e0c3a084ce9102111426381850893e7162472149eb9b5a14a24cbc331008619cc66481af1cea240248ac50304fd243e2c8805289eb160427a455d8b92157246fc7210259237638d8c52915b105c429c0e91a19211e2fd864a855b29c415648298b1a3712297c5751abd08be6c08a0d0fae3594297822f1a2120065538d7f18261f2e33b806c8e8b1734386474391aa3f4a399c10b021a031405287319a1a147a386c5fd1a2a00a2382c585119e3fa4722804d03491bce41d88d72395196e2c6886e87ef15f441f8cf700923ab46bd87150882404c2408a2f07ee196c27786b28dcf19f433f906c85631c3440888191f161b9c40888190de6364415846f39036206403a8bc701cd1b9e40e881903b208243538743038d1ad601d81318262028a34ec75f0f2218044cb8c588c1313ac25e861917a517065c985b1905e2e8a2c3c8cd10e63f6a2adc0c31049155e5c784db1761154e3848e79171113f65548b0489eb01a42d844038e8a2eda04cc00d01310fb62928d2c87d315543e543ad801a3ec21a5c0c30e090d0e61e88ac866f00641f6417d82fe05f219ac39121b90cce27c88de8657030c6d1413d827a48b218fc88d203d0b3627f900a85430b146c4424189e220020ebc2c503ad08fe27c86f2847313f45ec41a3911a40f20d0c4ef0e61061e48a82d080ab0b2402a414589e6329a091cbdd016d030e2798122816f0b2c061406d816e01b209bc13700d904c6098806c827b04f403640e981d201b2059c0b300d902c6058806c8287050c0364095812a01b2050c0a100d9026e04d806c8247)))) (q (q (ReplayFast.packedGroup 6 0x1c54699881f01b912a674086a90d4a06d43f7896688ef2cc40068b2f1672136c41e87090ad62b7c02180f71cb6109423184b1137a1a8c5968c4108ed124638484ef13c511de5d7846985a208a222cc161211d10f64108ffd072110c633c87ca878321fc1b943bb910a0dca1c7c87f20890c9e06e82f10b02320c79b8673109214fc31783e1116222ac4b38a01078e084c04a86b685e316047038004857f18dc0bc812112e21c246f18c090165020e422893111860eec1f04017a12e001e57b835d01062bd456d9199002e2bf415f8007161d0afe5608af7057e2be4021800d005e0ba457f8b011612065c2b582a90e060c9c2ba8afb0b921cec4dd89c31016255c489810b1a4a0bc463c432785d22c240178b01001a2bfc41e8f3710da2c0c4668b0d0ece1734488401795ea2bdc56082bf15f2245457d8017001a00bc1748aff16022c242fe82f9832e0bbe26d83e8802f2b0457a8af7057e2be42ac80cf161e28ac61e8b01083e16145c28aff1e6e2c24542801716050afe41e8715150621bc4358afb0a8e15f42c78afd160230f45268b0f22f62334586408384fe2b6c57a8b0503f201241ae8ac115ee46640418b030dca0afc2c482ef107620fc5878a2b15fa033c61e82f9160225ac60786bb0d7210940fa8ebe85df2c0c437886d0e4e2c244d18b0f119a1c0215fcaf515b62bdc8cc835d01062c140fc8ac115f2269c57e883f0aea323c686886f10da031439787ff11d6235410e8b01161e28ac57f90db0f11020e58281f915821b8457c86f10086269c57e8575191e14bc686871b018a2c2469290a912a5001e1ae827f000e2c1408c8a3720361b8438d852f1501001e13f835d15822bd457b9199113a28ac56d8a2d14e61abc5418af9051a2c0461e856b15fa020c2ba8f371e4e2254584879d18f2136c003428d907a09fc2c28f3710da238480d4083907e0d74560889d14562bdc56d8083051a2c244508a0f142626944898c79160215ec79b886d160643b4470862481072bd457b9199113a28ac56d8b0501062bd208cc89d02310a361ae8f2704b715d413f401183ba19e402580ed00ea15943848f370d4e0d7413a8d1304120042054c04b01ce03a404d8ca504a243dc062883f01522874212883315f22c245158b0723862c12128c83f0e1219cc79b8d6305120d7410681d183c20912054cbb117ce2c9417a8d69141a02a44508ff517461e345d58d63182209443a941a789de03542bd8a69034e074432985eb0bfe32d47a58f3f0a3d07467cb8f3f01aa29a4797857b107e057412141a781aa07440d384ef03a21acc30e8a69144e038c2f4901a848732740b4831e81c703542bd883f1e5e1e6407141d1907e15ec4368e8909de035412181d1144e0d1c235872f0f32111c22286c91532181c05b8537076a0c3a121c4ef0af63d020e8ce8908d220fc2bd886d1d1229a406a8c8f0e2e0de41ae41a789de15ec41f86b30a8218744fd90d3083a147a089c37d131d03562bd883f01aa014c1aa91a704fe13bc7f08e47017619943298ec91a2d035651b80d481c7182433840d5800a406a00bc8fd160d00165d7857b107e0eac00b88692226038c33986ed047e111c27580050226194c4c7853f01c2035485a4113907e15ec4378673047e2ebc37684471412044c05c80b30c3a291406ac1dd213d001600b883f0af621bc1d5911301c619cc11f8baf0dda111c275800510d2035466a804d249225f40ee81b5057e259c0d381130cba14dc090815d1b19044e2bd883f0a7e044c33641a78ce625f40dc882503ba17c420d853f09521a940d3825b0f0d00162bd883f0c220014089810f0cda3cf4767841b2381038e41f80d519aa090a03ec5dd04fd005e41f857b075601345d7801711c223bc431807d01c60742121c02f17d10746017870917d1052641991ec82332bdc5828af5233230ca03ec2ef0a7d005e384883f0af60eac0268baf10da3a4c03e853f0a8234c430c8565089613ac00b81191dae09fa00bd0d70e120484338815f002e17a45ac8bf523c101f641f857b10da2ebc089807d0bf62a6433784bd0d6501f641f857b10da0c4486b8e930e120eac017807d160a30cc57a407d805e3a4c41f857b07561c2486b80c510da0744188807d1ee22a945068d6905ee0bd41ce91b7213101f64198b24805f20ec46b807d005e23744bf886d0e4205241218baf132a044c1464243805e235c0a4883b121e01f4436835903a2090c18ccb3b053320cc57b42439076235c01781d100fa05244878c8304860a4e8f28ba2848700bc0e8838f053201f441d88dd029217bc46b890f12fe1c8c39086dd04862be456d83691619090e01781d100fa25fc391824310662bc2121c07d107600bc46e88d719060c9c46090c30f1a074443f82990292435c2f7897f0e421c8c026886d06221b7400682a910662d3c45d8b25085e27444e98d6503f229bc1b0891d020625bc4ef827f03920e5c69282f7118a0314493861f0486153c149844d08b21f943ad83c10caa0c6424e81211f3603ec05943c1828a0b441b980150126028428e438f805e235c0a483271076243c58381d105c720cc5d54299805e235c0a4883b121e2bf4419838e851b186c64d9201153105261bc8327029201f446b84911529052646b883b00fa00bc436831112fe1c8c39086dd1906237414c8b6d1692) (q (ReplayFast.packedGroup 6 0x1afc4de89df1e4a135422388330a5a293406280fc862b0d6432d4071813220f417185cb062a0f1c3488b0f00e224aa223cb7521962c9a1e3cb9d0cae2c0a18ac2e30f1a20dc52b8b9c804b172c01283c7062a10761f28e88862b009418a82e30f1a295c8e343c78b96026441e80250be60c5417187f51f790c563c685cb0132009418a883d05c609fc7448ccd11b20d3c87b4315907a19cc36988e30be601c474483c681bb2cdc5a58b8b006e2b4a012c5cb013220f43bd827f146e009406e8099107a172c3c68c411d120c5440c88210ce619fc20e84090882111c049906d00da17fc45a8598888f13bc2ba83a10a3d107633f867309de15d4017883d0d9a326c18f83e10a3e0834024805b08390c562ba802509de026441e85cb0f1a31041c74025946e037404c883d0b961e3462082e3176e0c542bd827f1d1213bc22381a70ce6396c36987fb09d615742ff85191e7a3cbc4c785f1004a1a6454445f18d320db228cc30120da27ec0da8175125e1464336455d8ca6187474e8f2f042e0834109806d06b9111e6998c8b18361b9c3298f2e862b23d4744827e85e3118c6338d2481bb28dc06e4105842642d206ec58106aa1e3404c80dd05c604147de82f111ea320a082c78d013203741ad804d06aa20f42e58c41203619cc72d86d3088e0f1c277832701c2427485a40ab919a21a204cc5ef05c61e3434a87670be221cc46680830aba17bc04c878f05c61a543c687670be2161c1cb883b0b962334435802f184e00345b780ab00e2313c1ab8314815717bc04c878f0aba0b8c34a800d16fa1e343b385f102c617ec41d85cb119a21a4435802f184e1bdc0828589015617240438839067e180a082c5ef05c61a5401780990f1e1574789800d16fa2b4c3c687670be2058c2fd883b0b9623344358c270cba39f45ff83e90209157604c82e30bde1a543b3883b0b9617c44668869005e309c00685810b1a164c2ae865c81330b8c2f786950ece17c441d85cb119a21a415587670be20e0456882e30bde1a540068b7b0f1a1d9c2f88587072e2334439802f184e20ec301809901062c7c3798b6c8f230d5432d827e8ef7333413f476794d220cc3014491858621fc01784911401195e1a787f485c717bc7e3883d113a172c3c88a3717560b8c32b8b5d0cb61634434835911ea20bc75382e30f2228dc5d58fc7113a276460a46578f2228dc4188baa85c709fc2e58fc7107a1e441718b8b0b0a21bc1888aa91d4a227432b8a3717561e3441788331d4e3af43398167067e0d4c4b3922116422bb40f687030086266c6378d2485c722743c88a371756305444e865705c60dd475242e38c7a1e4451b8fc7107a22742e583c511ea0b8c75e886922022c8461e825b16dd0b8e3c88a3705c51cee7a28a228e03269428446f796722cdc3c78b34815702ac5ad465d8cba2d32379d129182d19c62c68dcf0166048218acb0715da2df4590831512d9199e57f8ac115ea305c6ad8c068c7f0ee42c3455d8f1e02ac5be855d16dd172e51b86670e12172c006921f0c7e20bc84d463f8b96003433387090ce1172e33387090b9618fa36ac0cf0d93156420f45cb8b961e343648a5721351b263c685cb14ae199c38486c88d6f16147dc45cb8cce1c242e5802f0d6e426c33387090b9600bc364c82f243d1ade0178671a43e20bc5d545cb8cce1c242e5863f99c62eaa2e5c6670e1217bc2e5901a8c232cbc2e68b3a8b97199c38486110e2e1b743ca90fb02e305c40e7caf1105e2ba20b8c765009a19c45308ab717062e6c5a78b3b106a136c2848b6313be27944f3847112ae371c66d8913247a2b5c4808bb918f218fc0e785cf0b9605c46ff46718ce21ace2e6869f905e2de2338d139055219c48e4891118e919c6026827f08e30d542c684711a89199e30886dd1f8e17c42f7865d0cce1c8c0268695001a00bc41d8671184e1a7c5cf8aeb16f62cd43af85cd055224448f2827f0d662b4234fc04d0f1e2bb459b8e190d3e2b4c4198b0704fe1ace2c68355100a351234fc56b01bd1a5634a8ba48ce317bc7e3878d0ce2295c5d246718f1a295c34a46678bde17c43338cdf0be1199e3c78ce28cbb2d243c78b4a8cab21fc665462f88621896349851e8c3f09fc419857521c22c22308c7210c2235b230dc83b005e190c1a283af11b215f4461868d103a29ac18480770c71184639087150be2338c39087150be21e3c66f45f197462ec43c78baa8117022c0dd439f910221041648949073d177e8738ba2873f13c4440884114b63bc41cf814300aa170c7a986071e1a361a2bccb231642342c58f454f8af613e441f86b30a82187486942a38e120a8a128c7091cad02a62ac8bc8804b15d42778887004a02a40a2906d0a3900962ba883f09de14fc2a084c90a9e106420b8d0d009634c43848c831b7e009428e85d7012a291450088ab11ea379c30385df04a10096384883f0ca217d447a805f22fa0f8445886a7004a079a2a7c4ef0aea20fc29f851b1b7214f432885f48a7b15d43848721191d02a627780a90a3e36e464e906c8153105c07480a90e4614de4198016893f21fc47a40a9882e127c4438c43082e106441f84ef005e263c2f58651015232d2298c43d03ca300221ec43d05d510362fe8605081914563d38d671a0113ee20c87210b123bf2271c88504fe20f4278882481bb) (ReplayFast.packedGroup 6 0xef409e42c585da221c10c82c508a626b2162c00d10fe0b12284c02509b2011602280b10a0b221c01680990b961e34282835304fe114c80d4505813200b41feca8304fd048e1fe83470246331223bc33f186101160588045005a026417185cb0f1a09fc4f984531f52236489c406b90662b6a022c04504fe02c401680990b961e34229923b18610116022806b001a02c401680990b961e3413f845308ee1acc4178b79159e37c458e447781621e342e58099005a09fc87c8453907a03f43a5440f90fe01dc03986330f3501ae05883c5110e00b404c88f513e609fa022c0b1078a221c016809905c6172c02288f513e644047684045877221fc04c802d0f1a172c1538049004a20f446188cb00d6208433f840f0c7201dc0128044881f208441e830f17221b34432804680d720f43c686d30d6201ac10a8e10816300b401280990bde0b8c2e5878d05f202c4178853905fe2cec1538133047a2a0c19f8cc7078f2c3427d8be2847b2e3c1538ad70aaa2d8c11e883913862c344898c5d15e20ff46b942f185c60bc217cc00d05e328dc5db40b1946e02c20b8c83d02c636fc2c340b18f1a172c04c802d107a02c43a5827f01fb16247118419018606d449740b18bde2e0c1718bb70b96026401680b113e623645cd8b25106e2cec5418311171e20f4586923b07d62b5c0998af1182e0aa464289b281632e0c5928b8f0ba22f8c586923b0cae2b5c6f88b3a805b01c43c685cb0bde026401280fd005a05c400680b116de2d045b48b731dba2cb43af84db23a62bf417c804b159200dc4de89a5105e14245b589cf15c502c6038878d0b9617bc04c802501fa00b40b8800d05e20f1c0588b8f169e0f9c2ab855105f23e4c3398e5b084a14a44d7840d09621f546e59242881b2e0c5c789af0fae26944dd85091f862bc464085d085f320f43c840b18132172c178883d016220cc3c88b0081630bc404c802d016209fc4198c81058e2be2058c78d0bde026407e800d005a172c17880b105f209fa058c551107a17f42e68fc3137626e43eb893d0a5614a4419882f0b460314212812b0812396c368862b03822c0c40f88210162028a1e3cb2f16622ca459d8611081a15447e189bb0fae14a441784251cb62cca178c0710f1a172c2f78099004a03f40168171001a0bbc70182f1165e2cc45888ac5154e0efa178c5ef00e203f4006802d004a1e342e5809902e20bbc178827e85df2e3c5a78b2507ce2b5c09982ee85e3012c03885cb0132009407e802d001a380c4198453078e2ddc56582f115ca273c34f43c78f1a172c2f78099004a01c407e802d02e2003470183c70aa217f41df89bb0fae21d45eb8ef6878f00b401285ef01fa0034038878d0b960264701883308a6012c58d8acd0ab20f1c4d790f9107a273c4cb8ae687a3033c18e8f6912310f1e65d84251cb643e21dfc5510d450be664082c7038505c6006883d02c602ac2c388cd0bf60e5c0c2886b0c660c4403b84c9244e102472d867f0702086454e920f0a8e43c4333883716f22b3c17c8171138626cc60b8b1107a22c4a17ccaf715f20be457a4171922625bc2078def162100b613f80fd001a01c40128099107a17bc2e5878d0aba0bfc0168b4516962ca45638b4116862d3c2aa81970bfa1d7c2b1402d8f1a172c04c80fd05fe20f40168b8f21f219cc36982151066030c32a8b00805b01c43c685cb013203f417f883d0aba012c016800d004a17bc26d8171078e2b4c55f8ac915962b5c2a886a30ebe1c044de417180e22b142f7807115be1c0c59b879501fa003404c878d08ee05c480d42ff907a058c2c388cd077e0614435860705fe132420443c78ad617bc26d878d0b96026441e855d009600b40068025032e0bc45718ae50bfa19344dd87d7078e206440f8673011618fc80d43c7801a2b942fe883d13d50bc62f7856b09b6026441e85cb0f1a0aa40218331078e0bc440f850513ca25ec2848f210eca0e5c2c345058662010c38181970ad6136c49d8c7f19b6043474c8037014a3112178c70305e21b421e3c703107a19cc72d82f185e21b4a07ec071013220f417185cb167a2d4475d83c701fa2bcc282855d15b2010c198857b0a3244022bdc5ef05c62d445798703004a2dd42a884db013220f42e5878d1d7a20dc5ce86731cb62294178c42503da0bc22aec3490cb514161718b5101fa2bcc1e38071167a026441e85cb164e141456c858d10d2146651b88f48a0b0c6c2f7870305523aec01282e316ea15440cb8043019e042c51b8939176e26948168c5081fb0f1c17180710132172c640804b146e32c407e89cf161d00b641e85051352083c1a3894f10420c1c138802c878f28dc1e38071004a02641718fbd176623d46ef8596878f3aec1718b5100e2009404c85ef0b962bcc51b8fbd16ea154459e883d0baa23d45598ddf15b101c613f8099107a0b8c2e580711eae0d5c2f989e901fb0b8c7b840718b96026441e8315004a17bc171878d00e219cc72d86d3084a07b407e8311068a1a441e344d58d5206d474044478992058a1e3cb511d762b645798b75164e136c2b587030086033c17b874d08c503f62e58099107a1e3418a80710ce61b4c0f68e5b084a00942f782e30be6254479b87f5176e151c5d68a9314ca2aec5a88ebb15b22bcc5ba87950f26136c381804308c626242588dc717ca))) (q (q (ReplayFast.packedGroup 6 0x1d5a2d8ca37005e17c4314883f23aa213c3c685b0909f2be44198b4e8b6316c47698c0f141e1a623fbc84f0b2201340d2819d1022205c0c2818302fe16640904127833a23ac2c881270fee21c24a5c19d11d616441aa9115024e1fde3fb81830cdd24ee0db86e69263220c373492b931e3cba493cddb06e605fc4d84915946e2c9243acff9060d20d6435886d0afa1cba411c759098a37ca2c5c3911046162c05d8834909309dc4c747f58fba3e5a379ca790ea51536379854c8ec3308c69246f3946e20cc54744e7898225a20abc8eb04fe17747b1858509ce3dd46c18157225632822a6ca6914e5130633c86770de511ee38586731092110469986d708f624bc0da84c1111a1af2223c4ff0272028a159ca4d160106562a68b728063249c01841718bde2dcc59d83e7169e155c206852880631c5c33d87b902e220f43b08f5713521b4c104819503da1b44212887b005e0034223803116e62e3c5c18b3b164a0dec6f88b0d0ba2030c6174031888e00bc38b87b91eae19ec4d4883d0da2109436981ed0ec208240ca800d00622cbc5bb8b671c562c6415985f394d22bfa159c197056624542fd83971ca100c6223802f0e2e1ee47ab867b135220f436884250da61d841048195001a00c464a8b1116362c5c2e681970aaa19244dd87d710e900c622387170cf61ee441e87611eae1b4c104819503da1b44212802f00622cc4596837b208d00c62f98717107a1ee433d86d3041200bc43d80310ab624c22f9c4470e2e1ee433d883d0da61d8410481950b9a37c44198c46888f1c5c3dc867b02e22b5c534911086f717f41594171907a1b442238170856715544f84279971e2e0c59d8b2515ae37c45b941958cf620f43dc8e28830f0f840ca40318cf61c5c16182d1160200c42f887b9011e05c48b2403185862c04168867b0e2e20f40188b69129631042228acd0f1a1b5c18b81ed22ca0dec5de8b30806320f40c383570061061e33d8187166209e45bb82ed073a12ac5068d690fae0acc8378717107a31cc2a38dd9084a1b5c0f68a6924390ace20f8d1b0a8e316a13cc27f09c6320416182c9159a2c045588b1a830f19ec292889d0bf638e413f84e319ca0b0c1c1848280631c5c33d8525113a00c42fd8e3904fe138c5418ce5030e0acc13c824b1902012a018c34116360f1401885f3141a1f5c1ab89030a8e09fc6408cf3159917ce41e83570e2e1fd42f889030be62e3c3e9889f0f1a3aec44191490cf61b44369842503da24ac498c83116ad24ae2a38c810aea030c5668b69185e27c45804031966246e45c6401f90e6007c0188a28924f320413f491586263742488c573083207546dc403f903e00fa487c1d51c45243621886a8920320546788d3a90bf0b2442f48fd89de16347438d9302f2373a471c8cd0795016602c854091b7210419f81112025235e27d827e8ee323b43b848c58826146a460c4450a9d22d638589f308a61fbc76c465d88a61ee432e487394d221ca44ac83d198521ce51b8ab710662a6a41ac4130a3d185e5c18dd916e504fe09f86170b7d203e33a81e50d4d2016340849719da414476747ff80c21c02195c6a703b2078419547e583b207841a547d59fc234e43e8c8590be91f3e39188008f9710bc35f8cba8f3b2f7c3be907c8f3719d48b847958bae14823c9d2271b7d1e4620b850b0d651e3e461924f0f7e18e2312c81f0c491dd61ab8df68ecf10bc11745f780be17da056c88500c216ac7b680ad0bfd1d762098c9d0a3d1d3627f8885059a3a5c2e1474b87222092351c67511021a8c8b847019dd218cc2dd413589fe05840ae8135092e028a37bc8850bba050430b895c8de702cc28f46e780321a0c20746cd84ee33f2359c0b720c51a8e0ec81e1148a04e480745838f5a160c68f4699913e1a64450469f935a203c30589f48d332fc47134695a11a1d3a333c721197104c607381308cbb19d439082c50eea04b231fc8830c570b4441242bd89e60af428e4531817614c2308c1970662042a2f8ca371c11175679b8a691b6e0d722e4c5751b6e32f464745a389de15d441f8a671969161e3c689668af702cc28e45639082220c52d82c91c1a030c12f840e86570cac5224509882e0d32282c25f16a9108616484e2881f1d4473d875687fb38943e742699066046208ec27f07fa163c39388eb10e2139c5258815023a147c08d8f80823b23ac5258811102a204c3938e89170a0ff42c7887109ce00bc209840f03ea046c08e8f631a7619bc134807700e618ea134cd8f14f6126487f87d10fe609a43ab440f9eee01dc2658d8e87fb139c47587270b1e01240fa848507e60ff42108b851d1240e21fec8eb0e4e163c46e902122590ef644e82ed160a2bf457f8a2b15b6110c49a42ff858a09fa178c9c50f910b8e4778ca8858b29c415680ab230a23d20b1c3531bed02ae15686e111ea0d5c02484fa8133154469f40458e421064297811b1dad00b61718025005e00b44198f5a805b009401782f0804b009404c883d05c6172c3c6802d008a2dd45b4800d16ce0b145b9816310e602ac46682ff1d4217ec52e85470b122c5c564863316a601dc9138abd0b9219fc10c8f57193e1d72162c045004a00b404c8887058a2c5c8ea833f07f90b16012804505c62dd40168099107a172c3c685050a1221fc20782c50da62af433f867d0c0e) (ReplayFast.packedGroup 6 0x20fc71c81e50be22da4596839d0956284c48984431d5e2b22221c83f146e2dcc031805d10662bf440a80f704fe3b1c3e88ee6885b0adc5a0440f95fa2be44d38ac080bb017413f415782ae049a149c31b180905b63cb81f90636273461f84431319052647381a4823b006474a405d80c6210441e8815102616140a488eb023a29c438d816d0526103c8fe879d12021a94353836d082e09c4059880700ba1472207c29302da052408e871b11d6161440a8813225a103c1954293907e079408e8a71052621040a488eb0e0a16144678a37085a12de1fe8af081532bf457f8ac101522be2216c5850292233c42088eb0e0a0a4c0b6811d14e220fc4198a80852705b451b883d052505b608e81490b0a205440986850af104760a488eb00c6079441d85f1107e210441e8d4902da11d42168b6d16f62b4406784b7023a42643648b48896f340c6a4442d8292352423a8d03085911d63948353109910b60a488eb1a9205b403181e5107617c441f811d085a2b7c5718ae515c22afc1ce86d4885b052408e88eb1a9205b40f2883f085a2dac5678447934e2d1a216c83d0292047442088eb1a9205b451b883f105e38120a4c149146e406c1bc883b146e20f42f88841107e018c0a4869f154a28346b481e5185a26b440a81131dce0f5c8fc41498b0a204440a8149096e23842f48a1711350526538837900c620ec2f8883f108220f440b881302921c8c8b9832b07a600b48148698829320f41bc883b0be221045348119829204621fecb73169e269c56b412995c62b945758aef157e04a457043d196922db45bd8ad1019e156416d4389832a4062148c8730a9a0f420c6c87303190736439854d039909562a68873085907d64398e2e82971534439814a8103153404041db8a9a23fa0abc54d11f504fe2a6887317a90196439854d00c9049e4398918806b21cc01a411590e63032031c27f1022205408a807d21be16140938e8f027e09ec031413f84fe204408a90df00fa049c74785851ec634446588151028a29141b68092824f0454093883d00fa205483d827f0b0a3d8c41d8811102e204c09f8685216611d40368a4503b60ff412a413f822a09fc7b1815d216620f403e881520f609fc37b860704ba049c7b18a371076204440b881308ea0a441bc87510b321b341fe8092824f09fc2c2807d1026049c05a8fa5028a25841958a8914f204fa093c83f107a09fc2c2812723fa1ca4426815706a62a12093c27f0b0a437c0fa82410836049c74541f5907e20f413f90df00fa205483d8f770b0a2044409804903ea2a1478f86852102223c5f9413b987a2b0209cca712035045608a827b022a241c6584115822a09fc0308811027233847474139996209fc030881510263f8c28d885b0d9a1aa208accb1107e09fc4088817102a204c05a879b0712018423a8115148a04ec05e81df088e04e431c900e827720fc13f8cb1102a02d4409838900c20454408870108ea1e6c2dc8a4503ce339409d8a1521290e2665880b504ee1e6a15cc37d20350ade5948c3d158d0796420891510820794825425391da32444678357056e1eb42c4856883cb210441f85b1192a2c6c0f28b2304fe20ec2f88b171e0a20f4408881314e22c4c2a885bf16420f4c1298f670f562c643a78bc90b9a121c48489aa84a720f442085bf16420f4c0f28b2322b609fc5388b130e3616c458d883f162e3c1441d85f11022205c40a881309d217dc12991730af2203c05e85e507120ae442b851c8bef154458c8a7517921e345ee4253908209fc0f28b230b7e2c844b08dcd108209fc0f28b230b7e2c848ad8417107a0f4c4b085b1107e204440a88130e0216e453c8751111e0de458582528b73205c40a86a303c2076431c85b9148a175c05145bf908216c458d883f162e09fc5388b131e0a20ec2f8881710261e8445386f115ba45cc8d645b1908216c2207c5bf17bd04fe40888151026103c3a8807d111e04fc1b688908b6316c48d645bf8bd6370a093c841107a049c44745b190820794591827f0b0a20544098685209615e638d840b97be1a2a0f2c27f110e210441f8b171e0a20ec2f88817102a204c8a18a7116263f1458d858508162bd48b98685058e291456181e502522c6413d9170881709fc420883b0be220fc58b8f05110e450c5388b131f8a2c6c2c287971022205416985b1163201f47b18fa5028a15e444f85fb0b7e2644049840b02a246341b645799082221c782883b0be21f4c8a1827f107e2c5c5388b131f8a2c6c2d88b191ec620f4374842f141a35942bc80b50d9a1e6a2d8c27f108220ec2f8883f162e3c1444387d3228629c45898fc516361614374842f107a2044409859d0c161e9c0948a0d14162b0c6b2893d120215e43bb905104ae121c20785a10b8e051220dd1fd1fd204721b0c6f108cd094e4208add107e2c5c78288870f1a20ec2f88a7116261bc412988a71635094e4088817102a204c2c2851d028a1664049840b04a607747128ec0834b2bc45928ba3034a2d3a02ec8eb0e3644b4093883f005e0d8453d863b00b90d86409866302b6442c522405d91d61c6c51b88130cde1fc435286a7109217dc02e841a834b3f543788360833b0ef454541278b2201340d288eb107e28dc0178811102601d4531819d1296049c42e87f70cde19ac3f8807d0b6225843528a79224e)) (q (ReplayFast.packedGroup 6 0x17ec0248133194e12120fac27f169e106477c8bab05722ed402e8bf7167621a44758b8f192e2edc2218b0d174629845c1848b09122d7c5068d690b6e13bc7998b73009207d48af45b784fe10646cc8ec281e31b7402e8ba3095e09fc0b1843520021dd404b8bb10dd22d3c20c80f103aa16d66dc8a4503c2478476240ab815600342fa409780ba21a44758096822b0ae45da8273174612bc02e8a6104fe151c2c485850aea16345a7804b171e2dcc7ea8ad70de21ba45788bb123722cec2928b0d065216c459282870f9625e400688d512660e5c1cd8b8308da0dec0538ddb0f522eac2458489022916c602e8b73171e09fc1a38743176e3e144788397040e0b240618a1d045e2eaa292c33b226d12be02e827f20362e6c36f86e30dca35b45a78af10b1232b2139d05d05722ed402e86dd04fe29a45868273086a12bc630877504ea237404bc507012d09d613f848705722ed458684af121e2d3c02e87751e6e0c446308b25190610d456b8673176214945db88f517ce0cac13a8b730946033c2ac8979083e10945c18f4901f602d409a90de84eb09fc33982b9176a017458684af0eea320c21a8f370622243c5d8852511ea0cac6308be7176e012c59284ef047e27fc037917d177629140f681d184ea0742292c2b9176a318413f800d005e14945b9838f89de1fec35e8445071d149629282ee895f09fc02e843515ae151c2c485850aea2dcc2d78bb1095e2c942c3800d1eae0bba2c3cb73019e0c5c339805d176e3e1467989b30fae25bc50682f7113e07b42c344af80ba09fc2c485750946030c3398347095e414a2d7c04b0ce601748dc85ab050e32cc4d487fd1fa516ae339805d05d223543d78d7d0e0e12f463144a384122412139ca69161a19cc02e86dd04fe2bc425185890b0a15d42c68b4f114a1c0c26a8bb1082e145c28585ab1cb61ebc01d821506f20a1a01dcdf90ce6017442a882b016e00ec4a386b506122f7c43282728b572bc413f8589169e163456b80430aea2dcc2c28b8f0a8e0174212844900ee16ac10c80b7128e2cec70e886511aa2edc7c2852913661f5c48f8a0d131618422d5c1ed16e62e3c10a8b2513e2181417c83e6894729a4586867300ba1b7413f8c831e6e128c46e8db70a0e22d45c78b3b176e0134254841709d2079c38386d303da395427f85ab148a0854592835d0b5e09046b4879f170516ae5db8b3b00ba23745c78b0d04fe030c28e8a4500c205540ad8f1d0ad22c941ae8d53018a378a2b4c0b70602028a27fc05f117a09c45e641e784fe320c2548417116a017446e8f370ce61fbc3d9855f0ed213fc63481b50856030c0f386b3016e0c0428e805f014616d42fa44ff84fe13bc50484ff03ce039c02f8c650bfd13fe13f836d180113a613f8c830952105c45a8b4f0a0e36dc02e88dd1e6e2bc458686730a2212d43b484c30abe13a4452830d09fe06e41b68f1b148a189c05c835c89ff017413f906d0166025418785d489d31e340528bb7171e09fc0da86cf20da02cc76f8ad702663e142b58923126e227a261c7690ce61c1c36981b503ce41b404a8271104a22f46558a3b1b0912d6641867300ba09fc5ef87ef0172175c36982150ba912a6339805d0951128e57886730dba09fc5d88703169e10642f3843d0937148c8f38673025a0574608443d8ce604b44c7865d15550a0e2c4844283c7078c62d8353138e145c21e41fd850607f2249c4b5095a118a19dc71f067620021b0cb4f16e63f541b082d71dd5055e05e908e828f105c522808d028e055a221c27f0832105428f843112d1105613f881f0186077c354441188be157c3588606876f19d43a743a78d061d5a15cca3710a240fa0a0c4a3082104d60a1874c80df00b40374117909621da031c88500e6050409a8019022e018c1618261030a0df48074063946e018a0f2c4f10c46130c65a4117826a13c444284970d023ba4030827b20a1018e031901a821f045c087851e826b018c0a08885026a353480785e3057104d60f282d1030a060c09a41e589e222141688075117e06142d5849b1dd101be0378ba8826b22140a08f6d212a04d45224063a12e0504278806303ca01841358cfd0a410d0e042834d027909ae2788885082e0d3474741e580c60504278888503ca105c168834d0b6e3db20f2c4f1110a018c042814103ca3db441082c323821c8c74a90e283cb003403186f7028201d42788885030a0edc1d3830d1a9a07942f187090e421c6c391906104d622fc8df86771996384a0f2c0752382124c33b88be8387221427f81430b8504c640e881b026104e640e881b0d6a085a02ec27f146e070c41e8ba300ba2e3c221883b0be20de44208be711e22d3c1a18138838701740e1827f068607da0e1c27f06f2070c1a182988387110c41d8a3703ca17c441e890b141a1f5c13f8343038620cc582802902722be20e1c34300c6070a1a1c3430b1a28dc02e8063102a10521a1c27f1082017441d8379107e28dc143844300c607942b484e903ee0d0c14c45699082017441d8379107e28dc143844303ca17c441e8ac515a22b341ce88f1056e29c48e444e985a6110c02e883b06f2018c0f285f109d215a42d88343208d16c60678b31168a0e743644569888620ec0f2805d06f217c4538882f0a9b2ccc61e8b8689d32ddc1a18b2e8887017441d837900c6) (ReplayFast.packedGroup 6 0x20a44768db71d12151c11445f780d62bc22afc455146e406c84b867312ce1e34506859d0c7a121c13f86050abe17dc45a91b91b6a00ec2f890530d3117de80d8a0d0ce6259c2fb8a0304ea20cc2e6876d111517de3c687b90bed157e339827f0abe1814257c8a50832162425786e08c0b19cc13f84ef0aea013c822455f8ce6259c13f88b50abe2294277804f061a0d0a2fbc5f10bc318042ddc89f0be115362a68ace8aef136c3228c588a7f09fc27784f1158a2cbc4fc8b2c827704ec57b44ab84fe1a9c35281df082e030c3a54455946e017481f443d84fe207c33b86790d2e1e52200c27f0d4a209420b82d082772bd409d8afc856317843264117887a2b7a022c04509f5004651b801120b903c642580c309de085401f404f888a03ea01dc8150946030a008c01101e229a4413401184fe017401d84350022078c1a983eb0f9e15da008c48701e200ec027827f00ba10d441986dd15ee2b04008806f1602065c05585470b1215d457c8afd149a0bd457a87430be20ac4324864d0b8e173422a8aff0a521f5c5068c770f1a0e7c08b872a85eb30f40338b0f0b9a003457f42b1937626dc3eb8ca3040631dc582878d022d02ae13f805d086a20cc5608af700de2c040cb886f2002141c1888af5145617c461e8afd19de35a455080c50bfe17ec200406f80ba161446e401184fe017401d843501e220cc5608487009e2bdc36e82b9161202ac01785850be221bc800831115ea28ac1a08afd09de12ac2f5898f0ca2078429f8bd3018a3d2c17a860d0a3e35a457c8011082e2834374809b11422c1450082b100dd12ae27785851612017421a86dd1d861f94504804b15f21ba458286730ff611a437e820d18a911a629f8d4f1e950d0615c848704fe0f5c6b48a0d095624d445085fb15fe01bc27885dd110216ea055c27f00ba10d44198ac115ee1b745808341161e003457f85cd01562bf42aa85e8815720cc13f86dd06822c3c584805d086a11a457c84191e2e2444055446984fe15d427788330dba1ba458286730ff61af422284688bd309fc02e84351582065c57e8a4d1be2192457a89bb195e1f5c57c80290a521e9458243419602017421a8ac115ee227468c88f515fa1dfc61e8af4809f09fc02e843510661b741ab91b905c61dd453f8ccd0786151c2f8804f15f22c2456086e9160a19cc1a0833995ea09ce5808afd1612293426d8cf30fae26ec50680ff18ee2bfc3c68025016a2aba027c05d086a0d5c53f804b1952078c19c9136807703c441986dd04fe09cc2a385890b0a15d42c6803b045213fc88d85b90bd2013c2218ae2809f195c2f8834f1826225402e860518ee28343eb85290a561094062804f10a917a613f834f1826030c339805d13de0092221cb410e062dc2114c05d18da48c456d8b0115fa2b0457a8d55150229340678cf3160a26cc33988a512de367201dc27f04e616342ba85850b12151c0788833007617c422184ff223616e42f48229087917a688d8673106616e427f800d009a017436e827f15c22bbc5718ae50bd20efc2fe9101058228944dd855b0fae22a44f54229801a09fc2c685750b0a162424882c1144a030c114449188f61c0c7018b4088f72b545b88b7f1bf62c8a221c27f0aea162402e88330dba23545348adb15f21bc45828673114a1ebc26a8707082e3872205cad116f637ec58f403b84e603c4419840b208e09fc41985470b1216142ba858d0886017436e8a6916022be457e8ac1002e29343788197160a19cc45282c909c6135410a8aff082e145c285803b0b9a10943248da91bb1110e5348ada887b2ca43818b38881709fc4198589081509ce02e80f110661b7413f886f04e600bc55488dd0be2124420c84431e562b6c5848af715fe1bac1548b051db211ec22985e70eb62bf43c6843d1b3e148c50789a50fce133c24285bf82360122248c27300ba23740788833081729a42dc42738dba0174437886901e220cc139804d0816446c2dc901306aa0d3c47a800d09fe16fc2f48e0309222d022f4c00d0e062b7c55f8ae515ba17346f8849115c516fe0068ad516fe2ce459186ff1be212445b844ff968a2b9c3818b8c881703c4419827314d209fc36e85070be2017443488ed0816105c437831115b62c0457c8af70de22c14339810d03ce1c1c3698e5503da13fc52285bf018613c410a8aff03722bd22dfc1ed062209fc28e85e502aa2bfc0dc8af5042a15a20dcc7891ad6266a086c67300ba21a44768af715f22c0456d827f0a0e17c420b886f062212d4288876909861e342af810d036a07740dc88a5148a3c6c18680b90c4e1752086c0a504fe02cc8368ac1032e15ac021810d1266328c44f85fb0a7e2932205c6dd00ba21bc43485bf08162b6c57c84a90b8b1bc4582440b84fe105428f8db90862102a2dfc6dd04fe446c49785b9082a0b9c28f45b995b62be43818b0884e71b7402e886f106609fc20c844304e62c1445a84af89da179c024843d0236148a139c8330dba110c56d827f0832017443783110d5e1bac5848bf70a0e2c3c08a85b709de3ccc1de8cc715e9045613f841909e23b0c6dc806117be09dc76240f18dba0ae4243827f176a01741398ba3095e045443480f115e21bc43758b4f1762106464b88eb17ee3be45db8b8f11ce07d42788ec312d2147c2e388190cee19e404985c50166))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc4198b0515162be457e8a4d033906fe13f84ef09e22d3c1f38ba316e62c940cec55103f22a8a08cc27f09de13c440f909701760d64188801101fa28dc01580530b1a01741d580f71ea2046422882ad0e42237c1e9878711aa07d42f888330339046613f8a37212e004407e802b00a6120c27780c301760d641a483110b1a01741d585f7090e0464434871b0bde2fa40eb85cb04ee04941cb81a5035720cc3b6412580ba26d208cc27f0a1a207c0158863245502ee13f90970b1a017400880fd146e00ac1d58a7f10da01340df81f30176143c764812502b605d433281aa817709fc02e865b0e36163402983ab017600bc2f881190a6a032c83241f3837e004407e9097146e00ac13f805d0cb61c6c029858d075605140f980b30cf2096401785f106721acc08c4339802203f484b8a37005609fc2c6814503e602cc24381d7146e09fc84b801101fa00ac029805d0cb609647d289ed005e17c453f871b000a06fc2f7858d075617dc01683390eb60d544198b4f08f3387c5d1435595ee1fe457e4339a12e004407e8a37005609fc0f9851100a616340a280b30cf202e40df8b5884b309fc00880fd212e28dc015858d028a07cc05980b9037e017432d871b0bde0eac53f80530bee120c12c84ef0a220e5433c81dd0d561d6c74d8277805a0dac81289de84b3017404241f3802203f484b8a37005609fc2c681bf00ba196c1d58a7f009a014c7648625024a282428e852302ea030c27886a101ea05d40ac8395002a09b41818258837f09fc84b858d00ba21b400880fd146e00ac0f9827f017206fc52241d787a607fa0dfc01101fa425c51b802b04fe16340df81450166366c029805d10da23bc32d871b14fe0774042827f09de144474d8e14837f09fc2c6805d10da23bc05d850f1d92056c0df40bb84fe163405d815f037f01746ae85f4817709fc02e865b0b1a3b2428f815b037e17d2029c58d06aa0ce2015d01b04fe02ec01581d700ba163487a80c30a3e0e84161855a8057406c1aa805d04fe1634029802b1ada23ac6eb9147009a11c2015c27f00ba406c1aa865b0b1a014c05d85450fa61cbc2c582eb150e072413b81b508f2148c3c5898f127612bc01688d9032600ac4178b9316662c7480a8a6f15d112be3e9891688f301741aa865b08f2200a22ac4190dc23bec3908f330a4607542df4453a0ee2da220ac81f0259100620084171a5910062778d2d0a6a214a12ac4db0b3d07f63cb87f8834318b40d041b383f206e2065c67701b60c2a063c04303f20c840088cd30462032c063895512a6312c5f288d11ade07f439a81b304a903f684b80fd0e1232c21c8c75b074e1d9219cc0bb0a6234dc06142dd84fe142c20a40fd94d203f214bc27f104a0e4416e8bc285070a0c13f40fd946e425c22a801104fe406c33980fd090600bc55485f10b3a1614703828d06220a5c4198b7304ea2cec2fb8339114a07b42af855b1e3608542788b25032a342219cc27f0b0a381c268802f0be2406c33988df1e56114c3ad89ed0f1a1fe214bca37212e09fc07e84830b0a381c268802f08aa2aa42ce85f1203619cc0088afd15ee0a5c46f8f2b08a6243c3ad89ed0f1a1fe42fb4297a12e09fc51b80fd090616142ce901b0ce6115414b900101e21acc452841709a90a5e13f909708aa28dc07e848315522bdc2ce8afd051a0c442c28e07005e17c480d867315ea28ac1a08ac1086a22940f6855f0bf2156c78d84f113d903f651b901b212e121c3028a37203619cc22a827f052e27b42788825001a18f484b8487080203f42f8855f086a083c2578bb304ea151c4198ac106722be22afc27f01fa19cc26a84170c1a197406c44afa03609fc07e863d086a46e410785ab0b5e17c4419813a880328dc80d8673212e115413f8401116a157c4524401946e406c33984550dae482414b863d212e121c13f840104ea20cc57f800d09e21c04162806111ee4702200c673095e09fa14bc63d146e406c339909708aa121c13f84010fae188c14b859d095e16742438455212e28dc20087d70c460a5c80d867304fe03f426a84170c1a197421582190c8a1a9c0de90230cc71eec3ac465d84fe03c43594645a03609fc07e867309aa105c2248e5b0c1a18f442a80d90d8e3c6c285886910de408c3dc83e511e9183603b80732495167651b901b212e121c3024297a036181480d827f116a167431e8673114a13542958b4f16e60f9c2a88529084a396c14b81e70f22142c06c882483cf406c27481e68a5709fc45a804d0c7a20cc2e6860d15f22bdc5268afd0aa214a42958425018a396c3c687af0be2227c5088cdb0c9206240cb8ac10b1a043409046298156025a311c27f146e406c22a9097086a10043eb8673090e18142af827510662bf45608c1715ea2a34829455f84fe406c21a863d0ce622d48dc85ab0b5e00ec2f8883320a604ea200c59d0c7a28dc80d8673212e1154243827f1376277c5018a0d0abe03f43028623086a00ec200875b0c5216bc2e6888a8c53406c13a84d11066173457c8fc315f9188e2439097146e406c302827f01fa18f43398455002213542fb803d018603c4288850b036a06f443486a70eb6188c268862911b20dac31dc78d186a0092314c5f11c72452401685ba8c47406c13f841705a219cc6db81e70a0e2f3472d88f702a602241b9460d84fe) (q (ReplayFast.packedGroup 6 0x1e00082ed008a28dc84b805d01fa004413f8007004601bc38d808116c2120c0558ad71746025c5b982870a8e162400688d51faa2d3c1f38faf12f102ae4198af715822bf452682f48103008c38d827f00de0a0c0258525157e2bc45758adf15c62b9c5708c3d032e15542f88745001a2b92011c2ed04fe406c4d681cf08ea24fc2f88287105e1532003c001146e425c02e827f0aea001c80d8cad039d001e84b827f0aea00041768045146e017407e806f0e3630ec04b8ccd0be2001c05585f6800f0c4413f857509de0bb402e87bd052e2afc5758adf15ce19d41ce819705c22bb2000c2ed008a28dc84b805d01fa09fc11180070002008c417883301022ccc6ca8af7166a01bc38d81f916620a0c29f8a410aea333414b843108b22822040c05d04fe04bc00f806517c217045678447135901962078b04803f23b402e827f025e007a011c05d04fe2b5c59d8ba3025e23b45a789a716e6007e65e85c91d12406c20b905a8003001c0228223009228dc84b80fd0022121c13f8001003e2b5c59d8ba3064207e40118b73019e269c17b8b4f12d616246078d6f0bbe00bc87088d72035008e176806504fd007e0008007212e03f4243827f105e20cc0118b33003e2bda011c00105da011451b909701fa121c13f802300cb13bc2ba856d115e017433a83d30e9e209434a906112b2132c2a040239066000451b909701fa121c13f80230b82007c582402390660004022822300920bb451b909701fa0044243827f004623bc46c80650cea0f4c46b875701762a02032c82f21f626b48728a31230d008e02e827f004616241568d232035008e02e827f1502330c397801f8cea0f4c05d87568003425c0168007008a088c02482ed146e017407e801104fe007c6b789d1123a00046b684d117622ce435b834f11ae2e346af85750c3e357421185f08003004484b802d003e35bc6b289df181e283c4e9896f13961f6467a81f9000e011451b805d04fe000480d876500461f843f182a500ca20bc5678b3306421adc60282f7170e05bc04085db1115019602e827f15ae2cec19086b705ee155c06280cf169e2dcc2c485ff21c217ec2dd40018022425c016801f1ade274c4b781f9000e01141118049146e03f413f800115ae2cec19082f7018a033c5b985750bfe17ec7f7802f21c2235c6868c8e8003004484b802d003e35bc6b289df000e0114111804900ba03f413f883300022b145698ac10d6e235c4744001802200b46b78d6513be3c244e9896f03f20ae41908c0505ee00040b780f9166e1d7c84287e1053e12842568065129a267c063812681f307e4008802d1ade274c4b7832105ee033c062883313a2336c02e827f01f222243af876d16de1adc2ff88d7171617ec7468b4a81f300440168d6f13a625bc1908c0503f20bdc0b782b9000235944ef8f091066017413f87e10fc61284256829f00ca25344cf8127018e2c1c35b88d71899031e25684a103f200446b789d312de0c8417b80cf0572000406288330d0e040c4e88cdb1396275413f87390282031c118810101f2137431e816b11ae17ec2ff8b4082d7176c32441418362074a00fd097005a001c0228223009228dc02e80fd002209fc2818ba3166a2e7c5d08ad10b8220bc419875f160a1adc46b8b891692136c021856b18b2277c6e387d708c6119424983f1028226044c18963086e305c2464007808a088c0248a37212e03f40088007033a00b40fa801f17462e7c5d08ad10ebe33044ed89e51946336c0c8816b0be106465d0800d005e2dec46b8b8909762d2200fc01101fa28dc003819d212e00b40fa804505da3804111804904fe07e46b789d113a624744b78c0505ee266c1cd8399018a17c401788d7003e13446af82c30aea34c4197401f9ade35944ef89d3020607e41768e01055234946608a6f0fd2129413384ad003e06442ab8b4e832335944ef89d3122642140c88ad283eb35b42e0876522ea35ba0dfc8d5185641e425f8d8e833b425c07e8a37008a0bb411183c514d2005e02e827f20360d7400b871b14fe33344198e04800f088c84b805d01fa121c0038cb10cea0f4c38d89610eae12ac53c411998861472003ca3720ba425c51b804505da380407e8011090e09fc33a83d30e9e237c3ab878d000e2b5c5d18bb1169e07e46b780430ec1001e1e2822305da09fc419800701770174161825f0ab5011651b909700ba03f4008848704fe03dc2c6802b0756014c2fb80bb06920d640ce8119037e30ec2f7804510662bdc54582a9010a07cc33a83d30c7e414420b8bfc83e72c145838603232a4212022d09704fe163400880fd146e00ac0df8c3b0bde0034029805d075602ec1a48359033a120c2fb8b3b17462c940f9802d03ea0aa45a78a6f08321c84022845503921ab47a8878683eb17bc016856683e7425c05d8349146e2c9407e8ba306b22cec0df827f002200ac029858d00ba0eac0ce84830bee121c33a83d30e9e237c3c687a9169e159c2f741bf81fa425c51b8011005609fc2c6805d0756014c05d834906b2067408c84830bee03dc24385f117d21c6c0df883316762e8c592892d11ca2eaa0dfc5f106222bdc5828a8b145607e40d98bbb13da1e3486780b5076d067613f802f00de2fa208cc27f09de425c05d8349146e163402e801101fa00ac1d580530bee03dc241811908aa) (ReplayFast.packedGroup 6 0x425c38d827f00de017401085d909de02040228a3701fa00440488127067e404c0ef81108123425c38d827f00de251c00880fd146e0114040805d0042176427884ef006a20cc61d88d50e32151c16e80cd037e27b42418af915fa2c1456080c90f1a17f41e4403595ae2e8c5a78bab16e63f545c18559039617c401781410f1a00944a387430e36235404840218102011451b909701fa0044243827f0186031c010833f068a0d1c2fb80fb01f219dc01a8157005e01bc268816b02ca437c2ee813482d720cc57c8b0715fa2c141b48af682af120c093800d187600b426882770356050656b8ba3169e2dcc1f38fa2824f120c2f8815710662b5c5d18b4f16e6239c7c28fa2806b425c022802101f219dc046848701fa020413f80c3018e03ec51b8347067e17dc1a280110a8e16144338865090603342f8803502d6101c0ab883315ae2e8c4738360806b03f451b909704fe16140408e150be219dc04688210186011400882b917be10f42eb85e502aa028c71c8035018a20cc27e8140819b28dc84b827f0b0a120c2a385f70102011407e8011001a00d44198af915fa2c145608a4d1f463c543c680918e3206fa01aca3713da425c13f85850906151c040804501fa00445308ad717462eac5b981270122122424580cd006905ae74a86ac81f30d1c19f827f01860174359841701f2219c74040fb84fe19d41e986b30e9e03ec265844c804309fc07e9097008a02040638a370022008439190010f9e045433a83d30f221a9208ac27f2002161424181151c2a051c419815795f2293427e414784fe40042c2854717462d3c7ea85b0822b09fc80085850906151c3bf800d0e8623644f6802d016e2e8c5a78b7307ce399a05bc8330b9a17a457b409197462d3c5b983e71545008613f90970186008433b90648043425c13f80fd008a024404080c70186017405b86b31f7e19d4062906d00421a6c60f81148043011413f80fd212e0204063805d016e3efc83680c501861acc33a80910a42045472e80208283151c13f8b41219a0b6c4df4115a12e09fc2c285470102011451b805d01fa00442fb8483022a21ac093883315f22c145268f1511aa13f2093c081008a28dc07e801114c22b5c5d18b4f16e63f5458680430a5a3e244d789b30962247c230832307de063208ac27f0b0a1c6c4308e1507720492048c27f0186017443780f9016e1acc3a38fbf0c5e024431240f984fe19dc20b8d710865031e061805d0aea100480080bb0cee105c6b88c8e817702dc0748fbe810300040228a37212e017407e827f0b1202045928caf009202ec1568a7d08321c841a284850902001c267843909de3e5c07c85350b8e19840d18b8f026616dc2fd82f911ce192a05dd09704fe000451b8081164a32bc2c4804500ba03f480d833f0582339c06380c30ab63efc543833521b204541fc81a30cb202ea063d097000228dc0408b2504fe162480d90130e4e339c160833f195e011402e80fd018e295462b8397030203bc27790d9187247cc0d08874818f28dc84b800101022c9413f85892036404c3938d6d19ce0b045cd8caf15e203f45d1804515ae0174008848703da07040de8825072213c42778b83135a14542f8802f11b204cc59d8331055218ec682408184fe425c2c48001008a28dc02e80fd0022121c41780812036170458e8acf07d6339c80981cf0e4e35b406389ad022a030c2788b79024e315c66b81bd072e0e441ec8b33202a0cc40fe83cd0be225d401787d91bfa222a093c27f01fa425c0228487146e0004040901b105e2c7402e83eb018e045427980c30b12404c3938d6d00920b0419f85c1002203bc03a8181089e0c1c0f681b5037a257c1c8851108fa133c0938c19074d049e2e58d2b0d710456160833f00ba09fc41281bb0616045403682330f8d045607781c11d99031e80d827f00ba0fac2778157037502ee13f8f97017a17d413f858920261c9c673800d070e3542040c83304fe162402e82ad14fa020420c872115ea331c242800709de3e5c6dc866111ae04542fa40078832120424284bd03163ccc4b44001946e425c02e827f0002001c534901b0bee1c8c05d858903aa185420c87750b6902ee51b800714d2134480d8045212e03f40088487018e20cc5828ac115f2049c57e842f197626bc60780bb1fb9049e53480c710662be40228ac1212e28dc80d80010bee1c8c00384d105da017407e801104fe13bc2ba8c8f199a1dd420b8d0d02020c4407c80c513f600b43b68a090b8e049c2128bd30bf61944241856b0aed049e4198b07005a2c1451e8a97005e3262063d097146e29a480d80010bee001c26882ed008a017407e801104fe2b5c5d18b0d062e031c2778575191e1dd420b8d0d018a03e45d58127196a10942b28a9709960e5c4658be6824f09fc84b80c705da03f453480450aea323c686810113f628242e380ed146e406c00085f70e4613bc20b80f91756001c01680c500ba1dd459d8b4f161a2e8c56b8a6109a200442fd86511aa62e3c5dc82f90ad615dc4dd8b831ea212943b18d650916041e0fd81468203341c68640f980ba0d32063ca37169e03f45d1804515ae29a480d8007212e00442438b731faa32ec4d78c0f117602ee233867507a633aa040c7210505008e5048f97014a041c6864007800228dc84b805d000e46e42fb8be1039d))) (q (q (ReplayFast.packedGroup 6 0x7c384884f002e00044088819090e20cc57e85590102120c13980ab237208a2040c89d0002204413f806f155228ac1a08af68043406c00f8709113a005c0008811103209fc2c683ab062a196c452831103da00844198afd14560bcc6b48a0d126a019644289ec8043406c13f801f0e12000440c858d10220eac00b88a503da0c5432d8311113a2f9c5b982f31ad228344428ab8803f213c80d889d002e0004408827f00ca01bc38d8483004216341d583150cb617dc188801f10662f9c1c98ba2803f2274515801f15ed008613f901b00de120c4278017000200448d88021024e15ac2fb888104a627b405b828680cb005c000806504fe406c4088435113a221444183891c2a20cc1718a2b153d019644e80170002204413f85f717d200847a388831c290086032883307fa2e8a00bc27f0aea008400b8081012229a406485f72362406c4278d55020a323c6868101082e0314076808d235e17dc000801110fe221444185f113da03f4244848b021225ac607903b1cfe4792084c3a31eb20bdc09f81f903e229440ed41058bee46c4021901b09a209fc2ba80011036206400887091e06320c3fd835d0d7a335446c8425090617c42b584db08c626246518885110627b401685e081ff21fc2f840fb9a3a3432048c00110fe09fc2ba80010122206440e917310220d4c51b8017034e340c0e2409184fe28dc000881920361c8c048895b065500263fd8209041a002430380a581ce17fa048c01704fe28dc000901b0e4621fc68c4081802e09fc2ba80011022206c06a8081146e10d43ea901a81030084000827f058e020443c901a810309fc01082c7002e17bc06a8001002202041b78d9b06b2213c24185f11e06221444189ed01fa180434e91ba810309fc01082c7009a005c06a800110f20004040887f17d1020613f85750002204440d8819090e013c64188f51152061c193810512cd014643f91ec802f008413f8575000220440088a37002e46d402682c7203617dc037871b1876120c89083150be20c440288b2516762c340408ba3036624b44f688811755020613f8811146e406c38d831500de46d42ba881b103211fc22f84e91f6a2824090815b18bd014600b8a3704fe00848da82c720361c6c89083110aea30ec2f88e890002204418a806f090617dc026881b1032121c4198af515ee28ac00f804f095211fc22f810d1f6a0afc1208c5e803f2c140fc81b3177627b444090ce802f28dc010827f0aea007c00b8d350e5218a480d4017946e41740108a37003e09fc2ba80011032175400b8579017a0584504402184fe15d40008811103a0244800804d019203ec0288021128e1c6c8098ccd0bee1bec241884f2362010c2b58081080e029468680c501fe184418c40ff808609fc2ba8c3b0be21c6c00088111032004449c8933199212c46518eeb08ca10942678bd30bf6227c3c680ff07a634f447340ff90121a9c14e81c90469029613f88110e36333404084170aea404c800881d10362064208845f01d60c3431386bd1b0a2864367817f014612d4261408184fe1c6c7448575202640042548d2c80a309fc47e8e9306920f8a010c0fb019209fc2ba80912002000440880110042190c1a285f11e0633340288d030bee213c8d88c8f080e093c4f6808109b61342040c56b1d3226242588ca3137a03fc17e40519a06120a010c0fb0192024413f8575000200842e380a501022e3c5a2848316622e3419f901319ce3c0c02888f5171226ec4ef887b1af60372040c0810bde000404880c901f600842e380a504fe15d48008811002200b4084884f236203f42b581410e122acc18c41418ad6136c2ba8c8f080e3a642588dc7137a277c5dc8c211171042600080c901f609fc2ba849f19cd029613f8575200217dc5788abf15c22b9c5778adf067e339c01b8f0311ea26f4575887b134a066a010ca6904fe3e5c2038a09014a03ec06485750122400400885f709a21bec24180210bfe031442784db2362010c2b58108804300042fd887f019203ec24184d104fe15d404890010bee05147cb8001103a206400885f111ea320c744868910a634343508301038e0934441802d01fa42ac5058a0f13aa269439c88b90ebe008207dc27f0aea02440008811103601bc06a8f4308d603ec50481450f32182433486190c0e15d440883b5022a0cfc772806c822b181c1da815d0223204440e82431e9627dc22540fb8002024406480fb04fe01bc2ba8f43005e17c406a90011036206400885c7131e17ac32985ff110629a42fb84d10df63d2c28f841701d2077413681ed042a0c0407e8111169e2b5c5d1804317da274c0818d2516750446000801110661db444589fd160903f62d38baa81f7206c13f857508d63d0c03780d51032320c6738e890d12038c647898f082e1a84686885301f30c0413640c990f20002048c00110f24172040c8830001008613f85750002206c56b8b4f171e2cec09980430ad60cc43998001002209fc49c8933181e328c67488831755000651b905d000228dc0108045964a20cc43e403593be276c6b28ca319d1008684b80fd090e00840eb827f212e017401085d909de13c41658081008a28dc07e8011006a032404880cd067e077c69b851118323e6a066c02d106609fc2fb8af915fa2c14268842f02d6152451e40c984fe0d1c3e781148123) (ReplayFast.packedGroup 6 0x105c30681ed005e2e3c5a78b730aa2003408483e715e22ec43818557161a29846cd865b0aba2cec1888b2508560aa4353875b18a205c420689df13ca109c44c895719b6034c1168ef51d06073204dc7090ce615d41c7401384fe0204391802f00ba004c5b9809b014a19cc4e385ab0062098c1289243176202c48be81c8814b0034084801316e600bc1f38b8f169e1c8c0af8ad70ad60204099805d1fca2e8c4d589b30fae3f5449e891f12de26ec0e9877f140e3294592846d202e2c34067837b014e0e5c140810b1bb61e341e4845b000212e40a5409b801a004c5b9802f07ce2e3c5a7872302be2b5c2b5808100ba105c04d8fe513661f5c4b789bb03a61dfc5038869202e142c0eb409b80261c8c0af86730149004e0178b8f169e1c8c0af8ad70ad60204099805d199a3a242ba84ef068e0d4c46a8557013619345dc85fb0b8e17fc7cb851d01f63d2c339803122fa004a04dcb4f005e1c8c74488d50aae2ec402e8ccd06a60d1c59285750102057c0998ad7137626f44058dc71aca269443f814d1756072c01684d70fc209943ad809b04a2323a04dc05d09de21fc0428b4f005e3a2446a8557199a0c445c7856b001a2984203803d08ba008c5d184291ea2041a009c72302be105c02e8f6b0d4e076406181db0aea004c686809b044d076e0178b8f169e2b5c2b58081001a01741f38b73014a3f944d987d712de26ec0e9877f202e075e1cb81ab1bb626c445b834283a700bc5c7800d021223541df8bb0814b00345b980810e4600bc02e85ab18d202945d841cb8e46057c040802f00ba2d3c5d8800d0dd22e8c33981d3082e072c8be86a7002615d45b98c69014b083c177401383b219cc391805d10de21a411b8c6912ce004c45880a5179d072e5a78bb10dd22e8c3398723039629143ad919283a72d3c5d886e9174619cc8f341cf9db210642f38786839700b45d886dd00ba2d3c38186e915e22e8c040826304fe07260e4802f171e2d3c26d800d02be012c56b81330ad6072c1f38b7305620a7465982ee8397030c339802f001a01740278e891f923d2c04a85ff115620920e4c02f001a017472c84a302be05a47e441c780ba21fc04241c58192232c346805d11f1070633b84f9108a19520ddd21900ba19cc38488c8836319d443d805d0e121ee43608967190e293c10c41af82a6047a0d5c397050906a64198a690565067643f82008157221c0558482833700044eb419197122e3457389c9205d023e6bb808f0359063602e8e4b068a14e47d081a9060e0c248618a6c811f20641d883b30c0e1c3c26f84b30ee2023c1ed891a83170dac62c8ae0830f10644cc881f098106061238271049105de341850482df07b41a2885e82d7096c38e40fb9f2e03ec504415f80ba0d6c32d415b89de15d46d341578cea13bc02e89ef069a051420b85f502be3b5c29e414d8cea01743918031029a1a9c35281d9082e0b442ad41478cea017447280c309e6131c12f814d0ba6198c3dc8df28283017402b85812002013447e84f4827f19d40a68562824309fc39085890832001c24286611f2d0436339871b116a03c4359805d021a02dc10a87fb082236ac313410d94d23a543b4409f8cea027c2b14109946e2e0c41985f280f30c7463c807912e504161dc8ddb099a409c2d6818302fe165207fc56d00ba21ec2b0802f075e1e3a06cc05d11a61c2432b8c830ce60174654879301b222dc72d89670a660fcc26a40d98e1214e432b8c830ce6017465483dd05ca03fc667821901b213542858f1a81ff01743398709114a1b5c1f08940819b28e410140c980ee01cc31940b78ce62fec3534011885e072a000c011000221e481f4011800221e400840919aae2952008c01104fe000482e808d8b12206c40c872112d102061ab83c28023000400880fe80cb23544ce4021905e37f45998b79032e1c3200fc75f0aed005e408881d0f3205dc0ba8308802329a400088790042007c00b80011022207440c80112362213c80d80810e12491c2fb88a503da1354203808d0f1a396c212809110662bf42ac8eeb13121afc6ec8064812300040088b730ab23bac4c486bf110a185a046c4070002207440c901b0e12491c2fb91b11022004413f808d16e62c342ac80910b0a3d0c0378b3b1762265c507889f110a0652048cb730ab222747c28091128e155c24785ba81230cb40218133113e2834405895712460b54118408d880e000440e881920361c2492385f7236200444198afd0ab202342418c77141a371c3eb8e9909b613442958064811b46c42ac881d1032406c38492470bee010c408827f0b0a3d0c0378af70df62c240d78a0f1b3e0192040c081109e00848d8889d002e0044243827f011a2dcc5d184791f4627b42fd8f851ec6177477185bc811b02044278017000200444198afd160a24940324081909e00848d8801f113a005c0008487011a20cc8678881010227b2046c78d203622742ef88e70ede25840a386f281031e3480d889d04fe20cc57e8ebf219e1564037876f12c2251c3a98483016e29e2010c001110609fc00f800110221574064901b0e121c6c2c69001109e0d2400b8011005a3574066847913d9007e00f80c90089007e0648a69004246c480d801f0e12213c44e80170002204413f8081161a2dcc2ac858700de0a34554827506b9020601091b12036)) (q (ReplayFast.packedGroup 6 0x27cc75685d116c62dcc02c8ad700662c94880903480b33a840094033801600bc5c7800d021237c441c8b3b0cae2c3200ec00b0026017401188688017004c390872700161d9438a8ba317361cb45d8801d106e2c341ba91808017004c3968af10e2a2e8c00e8b2503f21c9c5d8872117361b740178b8f001a0424530803316760c6c02c83e716e6002c009887b0e2a1c8436e802a80b3004c43d87150e421b7401580130afa01e43968af1003a2c940198b3b06361c9c5d882a90e2a2e8c0fc872117361b740178b8f026602643c68f8f10f601741618c0b06fe0f540bb8977111a2a1c6b289fb00b1026656b8af116762c945d18d6f010709f44e9407980261cb4578801d164a00cc59d8727176221ec38a8ba30e422e6c36e802f171e017443180990136337456b80830f8201e41f081aa81372bc45d88b3b05522c945d1837714de1e34041409980261cb400e80330e4e21ec38a8ba30e422e6c5d886dd001a0424017802b01232dcc1f38af1164a2cec18d81f9171e2984005cad7026609e460b83e90b9e129c4d789b309a633244b7800b052100ce009872d15e21c545d1801d164a07e40178b8f001a042402e88d90ada2dcc01888f30c420d644fc8ad68063004c011c58904fd007600987150e4e1cb4390805d003a23641a28e4b106a186c01180ff0ea9008e1d788d9005e063440e8124803b004c38a8ba30e421c9c5d8872d15e21b7459d802310c600c45d5876513820072018c0130e2a00c401188630e5a1c84393802f00660244017803310f6003402e83b90326086c3418ef10a0242542b181532319024600682c101220bac0ae83b90326335c10d811f212902466cb881f10f607a40488a55116619043a84091836a086a018c03100261c9c59d871517461c845d8872d15e200bc5c78bab0eca3e4c00e89e71226317419e8ad68063008c431886100261c54396872100ba00c46cb888d011e1f0445888b30f7e02444c3408f87724162018c0130e42406a011c0130e42008c2be8ce71f25008e00987150e4e1cb4017805d10fe0ee4164819d1186049449384cd0e821d2412f86390bd9004e43f8023006224fc009901a80630264018802311aa026c052808f10860ba486083db1bd10296018802311aa01745d1886b24620d6425b8b2481372bc404c802f171e2d3c0188b730aa200341f3802301362e8c7f286f1135e303c0528e05204e39040df40a58046235402e82ab10d1026e01787af035a03240df4099805e2e3c5a7803116e6154400683e70046235436e87290e1e2bc45d18fd5154634fc0fc878d164a0414615404180861842018c02311aa00c43da87b70c0e0f8443f9162806321fc01188d50105008e0208023173600c4357809911b2026c80486891d120d5c397409b813201040118b9b00622ec45a786f5005e2b5c00683e716e61a447d14099806200bc5c78b4f00822b5c2b58557001a04cc04c800d005e0104011827f02662cec01886af17622d3c5cd86f5171e2b5c2b585570212017427780a501361f844ee89e513aa336c01b864d04aa171c2fd80bf01f63e5c65a887b1de20fcc429409b89de15d402e876501361efc3e0860707c2040465a8c8f03de27ba04dc76510f600bc04d40a5805e009443d878d0137003462187f481332e3c1f380cd16e500c65d88b4f0082008c5cd86f5005e2e3c56b856b0aae0034084809b167600c45d5802d0eca1f844ee89e513aa336c12a8fce806302642e38ba304fe01040118b9b176200bc00680310f7221ec91e87dd1f2e0f9a04dcb9b106e413a04ccba317622d3c020802317361bd40178b8f013200b43b2809b134a316204dcba304fe00bc5c78b4f00822b5c2b58557001a04244d789bd177223647ab8a570f861f14860809b07ce2dcc3238c1703122c9415d8da081371f1474483e10d8a32d204cc04100462b5c5a7802f0f7202644de8a57177102660188af100862ec45cd86f5005e2e3c2b58557199212c42318425031e07b404c8375147e2cea04ccaf1161a0ddc1968230808301046a58b3a808309fc5a78bb101362e8c374802f171e0034020802d014a0f9c5b98fd50131029604d8ba3008200b45a78bb10dd20f140178557171e0294009814115e2159c59240a5805a2ec43b287e113ba275400080be8083026c02080a510f6029c3ee81011341029e017800d02b50296020887b0b1a026c017800d00a619d41e9832f05a20b3c20b81451ea22ff2020c87b0b1a2d3c5d8809b17461ba40178b8f078a155c006810916e63f542a88029135e1f5c4d284b113760c942318fc3080e01042e384710a36207c015801300361aac5788a791ac2278204dc02f078a09fc640809b009a11c480d40239762004c5788b4f005e2e3c006805d15ae15ac0528b3b0266008c384809b0ba22aca011c331005e2e3c5a7856b17621c0c2ab800d02122e8c06f8bff0b8e17445b980231f2e24e4203907e814b413c46c802f171e2d3c56b856b00262bc45d887030aae003408482d3014a2e8c5ff8b730ada2eac13f8e890d1214f41a28407164a3a6416b8cfe814b236406c409b80262bc45a78bb10e0600bc2ab8a69161a1c243398b8f001a042402e809b16e622942a881ed09aa101c0528ad700860cb474c898913261afc0818c171a4a2c9429c8b3a814b1c24339805d0136004c53488a509aa) (ReplayFast.packedGroup 6 0x1c240058b8f1762004c5a78575002e1dd4578870320ca332c1688417191e0d6401191bb1aba3c72011c05d09de209416884170e1215d40ab80b50759005e27785751762004c5a7800b176e017459d8017171e23d44348c830dba1c8c5d185df15e227844ed803519462eac17e867511060d3405a821d0759005e27785750016017401187090e46005c8f691bf0c5e220c70b401780461c8c384801301aa005c0638819103a00ac456853c805713bc2ba805d0d0a0cfc52280bb082e348200bca69005613bc29a86790aea11ac011801301aa017429e86a10c1200c450480170cd2186484940318046004c06a853d0d4215d402e802b10da2cec56b872315e20cc45a780431f4a1c2436e8653131e32d4212867915e22e8c59d8bb1013e09b46f681ed0ec100ae27786790aea11ac01187090026218c69680e30d42343407c898e8047004c06a84ef0aea2ec4005805d199a3a24011802b003200c4235833f0a6a00cc3298619022a2822019c2cb09de14d402e8ccd067e15d423580d50bfe32d4180803308e612f4028898f148a1cf4495405183ba0db41378ffe806713bc2b886d308d2364432f81dd125500c60158bb100260354011805d199a00c42ff80ed00ea05d4275866d131e44941b640319d120174666804b0ca6186430e80fb0c0e4894144821305420d74689820480572ec400980d500463a2402e8ccd009615d401586530c32187450481450696181c04a806d063e175c22582890ab61e4c088835d03c20024122402b9762004c06a802300ba33342ff802b068e0cfc92a80e8805732d42ff80c51762004c06a802300ba33341888b3b0aea002c5db8b2517ce00ac11f80e720da358c79792250bd600c45068d69232e2c348928a8880633fd44508bab0f1a3044307402b80162edc2ef8d291141008e02e8ccd00262d3c0058bb7103219d4339840117562e8c07d8be70dd2194465b90428027002c39080130cce15f400e802311ea09fc277841912d2147c32c86770cf241b42ff402384fe002c009857d003a01743908cbf0046015c0998d79198e2e3c5db88b509de10640468ec30c2a14d474f85c711ce068c26788468047004c390800b0afa007404b827f09de10642734013802619cc390800b04fe162445a8419058a179c4c7849a802701740098023068a29fc13f402380261c8402e80232276163c663812110d1008e011800b00261c8402e88c70ade331c58680071e45004e5d1800b176e017459280130b26454488291851e222bc48f68b3b062207e420d8b8f03722e0c13f824117be061a009c00b0026008c00ec721003a01745fb82fe803b01744778a4280272c945b98ad7019e002c5db8b3b050e163c13f81671e562c340ca8d5280170174006802f171e004c02c802b00622c9401983e716e6016c005910301022b5c0338b3a80170034017801300b200ac019805b0062002c02e801d11aa236413c910500a209fc023c05d1e2244142c9802f001a10640038047028e046c7a8851f1556105202dc5c70ba2011e2c48454806700ac009802f001a09fc20c815a806300ac0058013005e00c40198d79198e0cfc58684fb1e4500ce009802b00ae0164005827f0b1232bc02480068063004c0158c9700ca40da015c00b002600bc006805d00b621ec01588d51e52325c5df822b0f52230c56b85d116c62dcc06481850066039459284e50a721d0c6c7402b80b6002c009802f001a00c43c6802b05da14e403c8d790afa331c19f83b90592023c52784571c6a011c12e82d9087204dc8c684990ea501e6009800b00b200ac03c80310f1a016c43d802f00ba09fc2c48caf00920b245278e0d1c6a113c023402b802600bc0068b2500562b5c041857d0b1202945b9408380562ec4018878d00b6002c009800d021200bc02e886910de2364188808304fe02440998b3b15ae2c945c783e716e6305c1f489b30fb63212048c87b005e003402e8b6509de068460582d11dde181c05382d88107016402e800b10d2236459d802b15ae2e8c5928b9b17621b7c009802f171e00340848af1009202440fc8a2f084a020c35d402b973601645d18bb10dbe016c43d802a80632e6c02c8ba317621b7c02d887b006200ac56b403180622e6c02c8ba317621b7c02d800b002600bc5c780f7013635e42b683050131029e04981371f91026e5928b9b00b22e8c36f802f171e00340848b73182e26bc6078d6f013602962e8803316c5026e578801300ba053a03cc05d0b2628d2018c031001601742b78f9280b7004c011800b00ba21bc182805900ba002c43488d90a0e1d945d88b9b17463e4c2b7918080b3004c02d800b00ba0a9c8a8807900b209fa03cc00d0cf61ee443d86d30da210fc21d8df3051e224a02cc01300b648ec02c88d5039e3e4a02dc05911b22cec46a8bb10016004c0178b8f001a042402e8ad700b601e45b9809b07d61624578856f164a305c13e89b2813700bc009800b00b2235402d807916e623640998b3b176200342e8823d04f101e61fb8d791852288202dc059002601e413f844111aa00bc65a8e3300b622c4068804880f3004c017800d00f21744541858900b2236404d835d121e406a04dc0131506016446a802f198e13b47c94079805e2dcc006805911b204cc59d88d51762002c0098279024608f402483c680b3002c009802f001a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c2e680368073014c582838510662e8a01bc02f171200345d1883116b600dc2a385550ad62db45a484ef1df610646cc4037805e2e240cb8ba110622d6c01c86490c9e00dc2fd81a9099e154c5a4857509de17fc14d8f0b12d219e48364039974220c45ad89bb137226f44ab8dc713aa26944198b0500722e7c016875f00021cda01cc02f171219d41e988df227e2d2457584db007101a6649811880cf078476240118592018c44284f100ba3bbc447839f1c1a1c44008806080cb017453f82ad198e048202cc88300b1016e2c2805d0bba437c44284f104d60514042814280b3097c37340578c32488a021c5911c7d005e339870919aa005c4778942806701246148a1e80632354421402b91aa21fc082819c804f0b2402e88a3113e0e5c3c6872b20b21dbc8ad8675143a220c3a88bd10142097404e859480472e245c68ae70dd62e2c016875f0321006e52b88d900ba0d140ce885f1a8613342bf401780ba0b8c3848aa90f09004e51b800a8023248412b81430ea6015424a8606801732c4005805d0026005c1bc8b3b0022006c384867304fe01bc5d8802313b2444c21a8b0d114a2c945f38af103da29da011c01b002209fc2c28f3706f201bc5d886730e122cec00b8b7300262d3c0058bb700ba2b5c2ac802715e2265c507802301e215bc45282fb08422874084802d1b3d008e00d805d002209fc0378bb1002e2dcc0098b4f15ae15641bc8b3b0e12009c5788997141e161479b867300162edc5f3835d15723fd40118a88804f005c5b98013169e2b5c2ac801b002209fc2c28f3706f201bc5d886730e12002c5db832b068e078c5928be7202e033c6b4841f141a2e0c7fa8023816a2eaa00dc01106f2002c5d1801b17ce009c5d5802300de09fa013c27f07a619d4008805d004e01f444084f119da18aa013c013169e2e8c008806f17621ba41bc800b00362f9c5928b3b002e2dcc5db805d02ca05b421a8af08047004c00b8fd5169e002c5db91c31761006e5d18011002e2dcc0098b4f00162edc02e80230212006c2a3854b200223745b18bb10f4e027c848401b802e002c0088023176e065400d402380ba09fc86f807d110a13c420b839f0bb204d200dc2c90026005c5d18fd50022002c5db8b73169e017400d8a0d1b022eac50e8529135e303c01191130dba1c6c2ef8466804709fc00880170026002c03784f102c9006e5d1801716e6004c5a787d71a8d00461bc801716e6004c5a7800b176e01745c78f850aa2009c1438031002213c400d8ba31faa0b2450e8bab11ce08bc8918347141a2bc43788f3a803700441bc80270016005c1438673084100461bc80270266005c5b98013169e2e3c2a8800b1f0a2edc08480110e1a19240158ba28023171c534800b021200c41bc80270266005c1438ad716e6004c5a78b8f0aa2008c59d8bb700ba2c3419482c90022006c33980f10056491c45283bf15e2085426a8bb10086145c20b873b021a03145ef81370145006e0058bb7002e2dcc1bc8b8f004e00c41438013169e15447c28ba31fca1f5c5069123175619d400d85628023002c0848bb7002e2dcc1bc8b8f004e00c41438013169e1544011805d10d2400447a8af100662e8c04f86f100222eaa019c1452002017433980f1114a043428e82150bae2f7a018c00b06f2005c01382870046004c02e8b630b2e15bc81a4027804601740138b250aba09fa013c02314d2009c578815f04fd009e1bc8b3b0636088c1768023171e005c009800b176e01740138ba30ce6377c45288f5095207b419b81b90c1a2e0c667842b0b1a09045e6402786f22cec18d822300162edc1ce82ed171e005c00986af004e06cc0d2814917061e3433a801b1efa2582015c9bb136e1f5c6518dd91436367a013c4031761008e00b801300161c6c3848bb108062e8a00bc017004629a458680271b6e15d4791402794d22c3479180170046009c5d7871b0ce6117c015805d0aea025c35e8411088a03ac1868dd50d66043450c830f17be175c09c4027802e008c53480130056017438d8cbf171e002c5db858100d244846db8b2506222cec0138109037207b40f3876a804f01a415185811b6e1c6c339845f14d2013402e8cbf09ee009c35e8945178e19c4924402380562bc402e80170e3632fc5c78013169e002c5db8ba30de2008c2c091a722423714586831106922cec592892d03662eac5c186750ede42f413f8241004e160c303402380ba005c38d802311da31b4744903680472b5c02e80170e3632fc0098b3b0266008c018827f199a2214200403180ba005c38d8cbf171e004c5a7856b00562bc45d186f100162edc018857509de34542b78d0d018a010449c893311ca303c6518ce9175500c602e80170e3632fc5c7800b1e3a00ac578833100262d3c021856b16c617446ba883913762c3416088db067e035a015c05d002e1c6c8da91b900460d1c3bd402384b6025a00bc27f1762004c5a7800b176e01742ba80170eea2bc438180230d1e2aa42a480d511de14f43848b251aaa067c3498d0d174607e4062895901da0bdc2ad896b181e220c81d40239762004c5a7857500ba005c3ba8af10e062e3c011802b0016017444188851e3a46ec0b78fee805715d400b8f0307ca320a011c05d002e008c20e8ccc804715d400980230cee19e4698906d0c49008e02e84ef104a) (ReplayFast.packedGroup 6 0x2c618801b001a28dc005827f00b60b24442805d09e220943398025006a00ac19f83490802013a01ac02b198e0d241a2833f003628dc164888504fe017427888250b12354402f875d006a19e43398f0b0e42050c6498007076a079201aca37001611dc015c01b146e09fc02e800d00561b842c4886f0e4e1e0c68883791a8100ae01282c90036221413f805d09e220940158575199a16a47cb851f1b72018401a83ff0d8607bc26480bb1d0a0df40b4403584fe006c0318cd1196a0ed4105402b84fe006c164888500ba13c44128035004a00ac33c86730cee0c2c6ae906d00ca21ac0348513026901a600d827f09e228dc00685210bca0de453488f517be16cc5c040658cf219cc00680cb146e00d436e807f024d00d602e858521be16a4437402b803628dc0058025110a09fc278802b011630c2015c01b146e002c00680250f460d42012c01b146e002c00685f104fe018c44282c900ba32bc1a391ff004a0e5c1d2802b0aba21bc666886b0096151c2c281a911ea00d42a18cd9136e01a42e380611a1e0ad4125882f03c201945a34069804a09fc02e801b110a018c77991fe80cb2e4c3b38b94806b0c0c03d8181203900ae3918cb0804b01742cd834700360b24442827f09e220941038261028619dc658401b85920174012887f077200ac1a3859b22fe0c2400d81af04c1006e51b800b004a21fc00d805d07720b240158347061209fc8bf80c319f232bc0178e0d029a00d406d906d188614742a38021a1f647e44d685c100421f32015c27f0056312413f8065018600ac01283b9003600bc43f82c91ea205840348a5519ae047c1e0828f0436294c13040658056009400d802f146e3d44032806982c20e52032c02507720b2452a806b19ad00ae01283b9003621fc1648a3700560194047909504be26840a986d919ae01668c6805880cb09fc012887f00ba0b240158e0d146e0ee400d802f0186156c0288c03143a18d464986f900d100ae0128a3710fe00ac1dc801b005e09fc164805d00ca156c038807d01d20fe47cb407d818601f4841807b07f236f203ec87f07823db41308c89038901c6012887f04fe0174164855b018628dc1dc801b005e335c1848349192601a4504852110ca0fe410088c3027a26c2032c025146e21fc01583b900ba019403882110b2a054c0be801480e3009451b887f00560ee400d827f059201ac0c98a550692324c0388a0901dd01c68618183149d01ae0de81af07810196012887f005600bc005801b077209fc1648a190cfe085490c832f0326295436d8639012e06740db886323c21a9c6184051818616342bd402580260de4012404182a20554504403589de0b244418e0d1dde03a2013c93d0b9a01f2012cbd9004a09fc09f888700a217c4012810904fe009c16288f50efe446c01a804117422e7c34e8b48808317c4084911b006a18042e6888711ea39248558a1119b6010406e8ba68083221c2f88109223600d430090ab141a359447a8e4900ba31f4212806509de15d40b58541018a0102032c5f10212446c01a8601215628346b28c7d141e26940948631167e35ec04e4035971a2cc45c58b8915ce1d7c6bd81fd006a2da2013c88700a217c4012810904fe1c6c032802717162d145c4806b0a8e15d40d48b690f623602035c88700ba15bc24140658e3610643708589198e056c00340278be20424300871b004a09fc013833b068e14bc032402780ba09fc38d855d004a01ac2ba80810ade3434062802700832834405883315ee2b6c5608af90ad60102013c71b00ba15bc2f881090c020094419802680d729a401285f102121804032c83300ba09fc38d855d160a009c63880a8809f221c41981270bee1714427402580a204242f8827f059201745ec80910e1219cc2ae80f1248e2874032802514d2013c0d488a5042a135420b810d0eb62f7c2eb813703ee15a405185cd1e4e03142a3888b140628143eb8cdb1446343a027c05d059209fc048870901e228743398095248e013c4ad810c804b221c2f8810911ea00948808e8900d5019602e82c904fe024438480f1143a19cc92385f1068a1dc46a180711e063cdc062854705b62da45b88ae316de2d04221869c80a304240328bd904fe15244438b850b0a31842f8805d01221c2480980f111ca00b4028806b89a2015e02b88330b71015e035888700ae1d7c07e405790660d52028c27f0b0a1c248098c61012203c40dd805d0aba19cc164846b00ae08fc3768d59022a085c495830f00a203a2032c27f0a9216142f8810900ba20cc5ec900111ba019488d8a6915ee2c1475f8b0915b6027c154876d160e1f8c01a83548063367c50789a5106643b2015c3b9006200aa04ec4251e5a32d45b8409b8ae63c2a04cd09502fe054c00a40838186231404140678e4a019a04bc2c9035e0dca04ad20b09390246385867301221064497812d0d9a386a048c4190e1619cc09680951b62106438580910ce6481c2c4882c812b106438586cd125d024620c80c303be24ba041c0c30a3a175c522408180ba33342778575191e147c173890c803b012402e872114fe02342c48419003a001c240835d09de10e473b84311e1501f600085a080f300f411c82d0808b28dc022406d80a62d6c4188bc4807320cc0094037806e2d6c41886ca806f2cd401c8ad1070a00bc5c4800d16f6)) (q (ReplayFast.packedGroup 6 0x29a4004827f110a13c40dd4021804228dc004827f1962024402687090ce6005c534801106f200ac254841705a200d4277857514021fec2ea86bd178e11fc31b81791bc6473201ac27f19621c240048a6900220de401584a9082e28dc0058091009a19cc00b805d114a183410c842b016e2f343f78e5b089201d407a803502b2378a01ac01101560112015cc5317f100860bd8020802f00d40848011005e17c4001827f170a00b4009858514d200240158091002e3cdc1ae800500ae17ba01ac27f170a017451b802f0006221427885dd21be016c90c82cd026a1e0c309867d07e6087490940318c02009c72f402597162e345988ae709fe1d7c1ce8deb1981007e2e68003005a004402281a9003e11ec012875f010e2dba012c47b004e26ac4ee800f0922062a00fc11716522cdc59c8ac50ad6007a007cabf182e2b8a004ca690e2e09fc640800300ba00245548c3706ae46e47ab8ccd1506240c2f8804b0076003c3398263079e009444284e300f21ffa012c003001600b408484d90a8e004402f8044801f002461b804e801309fc51b8031004a00240488cb0801309fc38b8c8100060044025800f170a069c4608673001200d4195400f84fe1c5c744857509de017447a8cf70ce6117c5e582df1bca003c20b803d0fd6010c10481d91ba638da021c5d70261009613f871700623a242778a37001600bc0108025186100d60e88786806328dc13f8c810022329438b8003008a00c40178b850be200b401a8699141a35a4021867301220cac025917d148a07440f6806a808728dc027403584fe016c65840318022011413f8c81146e02ac00540258ce628dc38b827f0006017447a887f007a479a010c87f00ba1c3c3d781ad11aa13841128a331b1e0ba440684c90476102200dc8ef00ba010a001c27f0022006c010878d004a000c2788109018642540a9812b006a00c437788e30ef217c44c281ff0d32121c7768a0a806300d400d80030186425427881530256026408480250042002c53480310eaa015402881fe80ab304461840518be206a43c684870b4a24f472f40358036000c061909509e2054c00a817300ca02642c28a370cd623bc5348031a12a054c02c400380ba000c1a6802b946e0152001c003110601741b38e0c8007220c02e8eef0042006c00880611c1a0b0c00187410e7e09ec8928b150056105c52283790f1607ac0ae81990f5a1fbc3f987ed0a3a08844358405055d00ae01a85208007220c02e801b004201847068eef00d2000c018851f0a4201442c2802a80a3225c1e5403180a22912015c05d005617d2001c05d11063bbc00d802100c200ac0348e0d058632742c680030062410434088830eae310c1fa851a805700ac5f540318796225c15e40039106017470682c3004a00843c68a37100a475402e8a370b1a0b0c008804500e2000c8cc83130061000e084802f0be201747a38a37002616341618011008a20cc00183bd00630eac3894003805e17c402e8f4700262e14640800303762a44018407180ba3d1c00982c3053101a60ae806880d7266c17b91d7165901a602e801b0042018403483f51a4d01a6441805d003600840308e0d0d0236ca02fc06b05b50096010801b1106004402e84ef1dde256c012805f026e018202fc4ef0aea36e402f805d0d02104c20b83f507e6168c83485410a76090405c8d3b06660384266863680c3220c0304025804a2912030c2d11b1618fa012c95b110601742778eef0aea006c12b80250a362824034805190420b441fa9050804b017400d84ef0aea256c1c18257110600440128f6d10420b448288beb1e6a0fec2fa85410a76153c087865310d9009602e84ef07060df41b38a1d009d0086012836500ba006c82c802504ae030c441855b143a0184010851b01060e82010ca370b1216142ba854700364164441805d1c1a0184028855b0cf6030c50e80250056002c6188375004101ae067911080c3398c012402b84ba095c441806319ca018430384c51ea6070c1b88948804b006c82c888300ba0094015882122960b42015c8831c1a050c1dd402580364164441805d004a00ac034ce0d01260dca015c02b004a006c82c80c31106208416182d10eb20fd401ac51b0b1a057464e402b804a006c0b08a4504f64164441875114d228dc1bc88210d02024c2cc402580560584012402b80364164061888300ba147429085890a1202ba012c01b20b2030c441805d148a009431f8a590ee60e2c290851f0b0a17d2012ca4514d219d41c1804e80370d8c441801b006a097c3738379006a2c54441805d1dde13bc12f8683003229a400d8109231a009401590110f7e208c11591bd07a605340d8402b801606a42f891491416009c2414025806a2c54534918d02b2006c032825f0d0600644418011005e022424c8df3172e0094237802b20c246f404884ea80cb097c8928930806b220c02e803506be383202aca69009f34bc005403580ba030c1a68cb080571614334402593423fda00dc37914d2220c02e84f1146e002c031800d00223fdc00d85c3092e0d34697401b910601742788a370016018482f834d1861004602e82c904fe006c006888509e2018c2f880251c1a0e7c7788a1d0bc6177403080110286002c1bc88f5227243ec7b680551c920e5c3038a6923f225943898e6b13590096015833f146e) (ReplayFast.packedGroup 5 0x14084800f08162db2007cd65001201bc00880031732014c3eb889d000a0114007802921a200c201ac42d1689003e6b287d70de2003c5cc403380b616146b28d69002201141ce80050012000c02e805302c6059c1e8829314bd00061e28011008a0e740008024806322741e280090022001402282c300a600840199137003a1f242298c3d056e119c568402b910a13c40318825010a03cc33b8c7a804b20c444e80090022001400191c5114236944948fbb00de06a2000c011008a0e7444e8009000a000c5068d6910660004015802501ee0c741eb90c916da43440cd402b913a433c4eb8b06804b09fc0088045073a22740048003004a066c7dd87a100da2b42012cb9500a62b4a010c0bd086215e200cc7d707d9005e51b882f00150016658800504fd0056008920c800b01742778575002a006433b8417028a36e400b8053086a3a04390871b000a00843c0811d0d55008602e843500a6002c2fa800d0be235741ac8020802f15d400a814509de105c28f8db90cee004402e8c9d199607044428017018238840898636802f005420b80090cee13bc02e85751b72147c64e8ccb011a02044428381028a005c6f385f4802f01d402e8ccb110a02346dc857905860e040ba81830bea263c54c88631a41005627780090022017400a8085011a005c3de82c7004a03b403a8183089632d2012c57509de0174612401780ba13bc00a8085011a15d40048011002e323c686810101d9005e00a8679002e0774136805d09de0214442808d038e15d40048011086a087c03b8073089609ec5e986a70c6e1c6c0024017802e2912010c009002209a200bc05d09de00540428009002202342ba8db91a1a040442c80ec802b15d4277801720da14740b08a6909de005c83680150aea147c85a82d10022017401080250e8e21e400583790a6d009602e8ccd146e0d745548fc8804315d400480030022011402e8a370e461dd40058fc9106600bc65f8b07219e32642f8876d0335005600b90b509de41b404d804b0aea147428f801505a20024001801100ba22141278d5d015a07942ad8a691d120a541ef828b0d3609141ae4017802a0b442ba84ef0012000c008805d0bfe150405184c90bae02cc22582ad083228dc0468659002e00346a882c5003a1df403340178bea3b0a00ac57509de002400a80932106026c3984015808213bc02e8085110a047c00a817f0bfd0026004827f000600440228017196202440158109004200b401a887910fe002c2f8803106f2009201ac37919621c2413f805d14d200240dd8673012213bc01f84d50a1621a427980c3016e00ac01080170006146446691e08057))) (q (q (ReplayFast.packedGroup 4 0x9fc00085f1005e00340848005000e28dc64b800b0352003c5b58b87168e009c4d58028801f001c51b800b000a0f1400085f1005e09fc64b80090022011461d858d0096003c29280aa801f30ec2c688d500ba1c6c00a886a800f09fc00085f1005e003408480050012000c008802d146e002c0d48bd9000e2dbc5b48b71004e272c4ee82f11842003c5a04007800217c4006802f04fe28dc0058bd9000600b4004801100ba001c21a800f009644dc26883c51c061ba42178a3c801f162420c81d51bc9001e00085f1001a04241e2802f04fe28dc0058bd9000a06a400480030022011401185cd1be217bc3ef800f0032007c02485890e42001a00cc2a90dd60044022827f146e002c5ec80090006014c41981f2801f21fc002800915c22afc39080468003004c0088045073a0f140128a0d1ad2000413f800f1066000c5ec8011008a0e741e2800500120174582876d00de2c0409d843515b64664602400f802209fc5ec8887113a002402e8053001e0fac00e400f878a0044022839d004a283413f800317b2014c6b28009000a012c89b800f005a446c01984530f9206a401a85510031003e0088bd900120f14022827f00a6012c89b82c3000a01740378021006a00ac1e28011008a0e740128a0d1aca002413f800317b201bc5cc8053110e) (ReplayFast.packedGroup 3 0x2cd40028b2d005e17c40088003008a2b7c0fc800d0212182c4d3919b16521b940b38b32801b001c00988310002002c595888700b630b2005c007002620c401785f1000a00240018011008a017400d8a6915fa2c1c5828afb0b0a2aa41c686dd15b607e464685fb0c16042479e8ee30a4d001e0038a37001620c40048011000a011402e800d237223b41ba8b0515f62b6c0978e45081d00360009046800f00048238a37000e0dd40058831000a0024001871315f60b147f84007800a0024001887f11b20ea40924001802e0f140028009002200042f8800d005e09fc0038b9316da2e2401b8c3b146e1634205800a800f)) (q (ReplayFast.packedGroup 1 0x20c40058af7165600140018053185900160038013106200040058b2b0b0a2bdc443805d02c630b2001c00100162b14003801310622cac2c28af70012) (ReplayFast.packedGroup 0 0x5348a37105a00e40008013110e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h93 h94 h102
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2904,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z3875,Z921,Z921⟩,(R u65 Z1684 65),Z2385⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3148 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z3962,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,(R u121 Z2531 121)⟩,⟨⟨Z536,Z3320,Z536,Z536⟩,⟨Z1356,Z4055,Z1356,Z1356⟩,Z2112,Z2665⟩,⟨⟨(R u71 Z729 71),Z3632,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u94 (R u93 Z1514 93) 94),Z4137,(R u94 (R u93 Z1514 93) 94),(R u94 (R u93 Z1514 93) 94)⟩,Z2259,Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z3901,Z950,Z950⟩,(R Z1744 u102 102),Z2418⟩,⟨⟨(R u65 Z412 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1172,Z3990,Z1172,Z1172⟩,(R u6 Z1909 6),Z2583⟩,⟨⟨Z575,Z3382,Z575,Z575⟩,⟨Z1383,Z4072,Z1383,Z1383⟩,(R Z2168 u122 122),Z2687⟩,⟨⟨Z777,Z3707,Z777,Z777⟩,⟨Z1552,Z4154,Z1552,Z1552⟩,(R (R Z2297 u41 41) u61 61),Z2817⟩⟩,⟨⟨⟨Z141,(R u121 Z3029 121),Z141,Z141⟩,⟨Z987,Z3919,Z987,Z987⟩,Z1780,Z2444⟩,⟨⟨Z469,Z3258,Z469,Z469⟩,⟨(R u121 Z1246 121),Z4016,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z1994 71),Z2621⟩,⟨⟨(R u93 Z622 93),Z3443,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1406,Z4103,Z1406,Z1406⟩,Z2220,Z2730⟩,⟨⟨(R u65 Z834 65),Z3763,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1579,Z2326,Z2847⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3095,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨(R Z1053 u69 69),Z3935,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1823,Z2475⟩,⟨⟨Z507,Z3302,Z507,Z507⟩,⟨Z1303,Z4036,Z1303,Z1303⟩,Z2035,Z2649⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3563,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨(R u94 (R u93 Z1456 93) 94),Z4120,(R u94 (R u93 Z1456 93) 94),(R u94 (R u93 Z1456 93) 94)⟩,Z2236,Z2756⟩,⟨⟨Z884,Z3829,Z884,Z884⟩,Z1622,Z2359,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2908,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z3881,Z928,Z928⟩,Z1695,Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 Z3175 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),Z3970,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,(R u58 Z2559 58)⟩,⟨⟨Z551,Z3327,Z551,Z551⟩,⟨Z1371,Z4059,Z1371,Z1371⟩,Z2144,Z2675⟩,⟨⟨Z739,Z3652,Z739,Z739⟩,⟨(R u94 Z1519 94),Z4141,(R u94 Z1519 94),(R u94 Z1519 94)⟩,Z2263,(R Z2804 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u58 (R u57 Z2948 57) 58),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z960,Z3905,Z960,Z960⟩,Z1749,Z2422⟩,⟨⟨Z425,Z3239,Z425,Z425⟩,⟨Z1181,Z3998,Z1181,Z1181⟩,(R u6 Z1924 6),(R Z2591 u122 122)⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,⟨Z1387,Z4090,Z1387,Z1387⟩,(R (R Z2191 u41 41) u59 59),Z2691⟩,⟨⟨Z787,Z3716,Z787,Z787⟩,⟨(R u93 Z1564 93),Z4159,(R u93 Z1564 93),(R u93 Z1564 93)⟩,Z2304,Z2834⟩⟩,⟨⟨⟨Z188,(R u121 Z3039 121),Z188,Z188⟩,⟨Z1002,Z3923,Z1002,Z1002⟩,Z1794,(R Z2458 u64 64)⟩,⟨⟨Z478,Z3262,Z478,Z478⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4022,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,(R u71 Z2002 71),Z2630⟩,⟨⟨(R u6 Z635 6),Z3472,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1411,Z4107,Z1411,Z1411⟩,Z2224,Z2739⟩,⟨⟨Z845,Z3784,Z845,Z845⟩,Z1595,Z2330,Z2854⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3099 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),Z3940,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1828,Z2483⟩,⟨⟨Z516,Z3306,Z516,Z516⟩,⟨(R u94 Z1312 94),Z4041,(R u94 Z1312 94),(R u94 Z1312 94)⟩,(R Z2059 u102 102),Z2653⟩,⟨⟨(R u7 Z695 7),Z3575,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u94 (R u93 Z1462 93) 94),Z4124,(R u94 (R u93 Z1462 93) 94),(R u94 (R u93 Z1462 93) 94)⟩,Z2240,Z2765⟩,⟨⟨Z894,Z3854,Z894,Z894⟩,(R u94 Z1629 94),Z2367,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2935 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z3885,Z935,Z935⟩,Z1718,Z2409⟩,⟨⟨(R u65 Z396 65),(R u94 Z3188 94),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z3976,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1877 u5 5),Z2568⟩,⟨⟨Z557,Z3337,Z557,Z557⟩,⟨Z1375,Z4064,Z1375,Z1375⟩,Z2152,Z2679⟩,⟨⟨Z751,Z3658,Z751,Z751⟩,⟨(R u94 Z1525 94),Z4146,(R u94 Z1525 94),(R u94 Z1525 94)⟩,Z2268,Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u58 (R u57 Z2952 57) 58),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z975,Z3909,Z975,Z975⟩,Z1760,Z2429⟩,⟨⟨Z450,Z3245,Z450,Z450⟩,⟨Z1198,Z4006,Z1198,Z1198⟩,(R u7 Z1967 7),Z2601⟩,⟨⟨Z607,Z3427,Z607,Z607⟩,⟨Z1392,Z4094,Z1392,Z1392⟩,Z2197,Z2698⟩,⟨⟨(R u1 Z798 1),Z3722,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1569,Z4163,Z1569,Z1569⟩,Z2309,Z2838⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3052,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1034,Z3927,Z1034,Z1034⟩,Z1799,Z2462⟩,⟨⟨Z487,Z3293,Z487,Z487⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4026,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,Z2016,Z2641⟩,⟨⟨(R u70 Z664 70),Z3501,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1415,Z4112,Z1415,Z1415⟩,Z2228,Z2748⟩,⟨⟨Z860,Z3791,Z860,Z860⟩,(R (R Z1611 u30 30) u64 64),Z2335,Z2858⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3104 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z3946,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1836,Z2487⟩,⟨⟨Z524,Z3310,Z524,Z524⟩,⟨Z1339,Z4046,Z1339,Z1339⟩,(R u121 Z2096 121),Z2657⟩,⟨⟨(R u7 Z706 7),Z3613,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u93 Z1471 93),Z4128,(R u93 Z1471 93),(R u93 Z1471 93)⟩,Z2250,Z2781⟩,⟨⟨Z900,Z3861,Z900,Z900⟩,(R u1 Z1653 1),(R Z2376 u102 102),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2939 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z3897,Z945,Z945⟩,Z1733,Z2413⟩,⟨⟨(R u65 Z405 65),(R u94 Z3204 94),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z3982,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1900 u69 69) u102 102),Z2574⟩,⟨⟨Z565,Z3372,Z565,Z565⟩,⟨Z1379,Z4068,Z1379,Z1379⟩,Z2161,Z2683⟩,⟨⟨Z760,Z3670,Z760,Z760⟩,⟨Z1539,Z4150,Z1539,Z1539⟩,Z2274,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u58 (R u57 Z2956 57) 58),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z3915,Z980,Z980⟩,Z1774,Z2433⟩,⟨⟨Z460,Z3253,Z460,Z460⟩,⟨Z1210,Z4012,Z1210,Z1210⟩,Z1979,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z613,Z3436,Z613,Z613⟩,⟨Z1402,Z4098,Z1402,Z1402⟩,Z2215,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z826 65),Z3759,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u93 Z1573 93),Z2317,Z2843⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3085,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u93 Z1041 93),Z3931,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1817,Z2467⟩,⟨⟨Z500,Z3297,Z500,Z500⟩,⟨(R u94 Z1296 94),Z4031,(R u94 Z1296 94),(R u94 Z1296 94)⟩,Z2025,Z2645⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3512,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨Z1420,Z4116,Z1420,Z1420⟩,Z2232,Z2752⟩,⟨⟨Z875,Z3823,Z875,Z875⟩,(R u94 Z1617 94),Z2343,Z2866⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 (R u93 Z3138 93) 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z3954,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1841,(R u121 Z2523 121)⟩,⟨⟨Z532,Z3316,Z532,Z532⟩,⟨(R Z1347 u59 59),Z4051,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u121 Z2104 121),Z2661⟩,⟨⟨(R u71 Z721 71),Z3617,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u94 (R u93 Z1510 93) 94),Z4133,(R u94 (R u93 Z1510 93) 94),(R u94 (R u93 Z1510 93) 94)⟩,Z2254,Z2788⟩,⟨⟨Z907,Z3866,Z907,Z907⟩,(R u65 Z1676 65),(R Z2381 u102 102),Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2905,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z3876,Z924,Z924⟩,(R u65 Z1685 65),Z2387⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 (R u93 Z3149 93) 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z3964,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,(R u121 Z2532 121)⟩,⟨⟨Z537,Z3321,Z537,Z537⟩,⟨Z1365,Z4056,Z1365,Z1365⟩,Z2117,Z2666⟩,⟨⟨(R u71 Z730 71),Z3642,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u94 (R u93 Z1516 93) 94),Z4138,(R u94 (R u93 Z1516 93) 94),(R u94 (R u93 Z1516 93) 94)⟩,Z2260,(R Z2800 u102 102)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3902,Z951,Z951⟩,(R Z1745 u102 102),Z2419⟩,⟨⟨Z417,(R (R (R Z3234 u59 59) u61 61) u64 64),Z417,Z417⟩,⟨Z1174,Z3992,Z1174,Z1174⟩,(R u6 Z1912 6),Z2586⟩,⟨⟨Z576,Z3384,Z576,Z576⟩,⟨Z1384,Z4073,Z1384,Z1384⟩,(R Z2169 u122 122),Z2688⟩,⟨⟨Z778,Z3708,Z778,Z778⟩,⟨Z1553,Z4156,Z1553,Z1553⟩,(R (R Z2299 u41 41) u61 61),Z2818⟩⟩,⟨⟨⟨Z161,(R u121 Z3036 121),Z161,Z161⟩,⟨Z998,Z3920,Z998,Z998⟩,Z1784,Z2453⟩,⟨⟨Z472,Z3259,Z472,Z472⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4017,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,(R u71 Z1997 71),Z2623⟩,⟨⟨(R u93 Z625 93),Z3446,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨Z1407,Z4104,Z1407,Z1407⟩,Z2221,Z2735⟩,⟨⟨(R u65 Z835 65),Z3764,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1585,Z2327,Z2849⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3096,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z3936,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1824,Z2476⟩,⟨⟨Z510,Z3303,Z510,Z510⟩,⟨(R u94 Z1306 94),Z4038,(R u94 Z1306 94),(R u94 Z1306 94)⟩,Z2042,Z2650⟩,⟨⟨(R u7 Z688 7),Z3564,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u94 (R u93 Z1457 93) 94),Z4121,(R u94 (R u93 Z1457 93) 94),(R u94 (R u93 Z1457 93) 94)⟩,Z2237,Z2757⟩,⟨⟨Z886,Z3830,Z886,Z886⟩,Z1623,Z2361,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2909,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z3882,Z929,Z929⟩,Z1704,Z2394⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3182 u30 30) u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z3972,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2560⟩,⟨⟨Z552,Z3331,Z552,Z552⟩,⟨Z1372,Z4060,Z1372,Z1372⟩,Z2145,Z2676⟩,⟨⟨Z745,Z3653,Z745,Z745⟩,⟨(R u94 Z1520 94),Z4142,(R u94 Z1520 94),(R u94 Z1520 94)⟩,Z2264,(R Z2805 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u58 (R u57 Z2949 57) 58),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z3906,Z972,Z972⟩,Z1751,Z2424⟩,⟨⟨Z434,Z3240,Z434,Z434⟩,⟨Z1187,Z4000,Z1187,Z1187⟩,Z1958,(R Z2592 u122 122)⟩,⟨⟨Z580,Z3417,Z580,Z580⟩,⟨Z1388,Z4091,Z1388,Z1388⟩,(R (R Z2193 u41 41) u59 59),Z2692⟩,⟨⟨Z789,Z3718,Z789,Z789⟩,⟨Z1565,Z4160,Z1565,Z1565⟩,Z2305,Z2835⟩⟩,⟨⟨⟨Z189,(R u121 Z3040 121),Z189,Z189⟩,⟨Z1003,Z3924,Z1003,Z1003⟩,Z1795,(R Z2459 u64 64)⟩,⟨⟨Z480,Z3263,Z480,Z480⟩,⟨(R u121 Z1257 121),Z4023,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z2003 71),Z2632⟩,⟨⟨(R u6 Z642 6),Z3479,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1412,Z4108,Z1412,Z1412⟩,Z2225,Z2742⟩,⟨⟨Z847,Z3786,Z847,Z847⟩,Z1604,Z2331,Z2855⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3100 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z3941,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1831,Z2484⟩,⟨⟨Z519,Z3307,Z519,Z519⟩,⟨(R Z1319 u122 122),Z4042,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z2060 u102 102),Z2654⟩,⟨⟨(R u7 Z697 7),Z3577,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u93 Z1465 93),Z4125,(R u93 Z1465 93),(R u93 Z1465 93)⟩,Z2241,Z2767⟩,⟨⟨Z896,Z3858,Z896,Z896⟩,Z1638,Z2368,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2936 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3886,Z937,Z937⟩,Z1721,Z2410⟩,⟨⟨(R u65 Z399 65),Z3198,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z3977,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,Z2570⟩,⟨⟨Z559,Z3339,Z559,Z559⟩,⟨Z1376,Z4065,Z1376,Z1376⟩,Z2154,Z2680⟩,⟨⟨Z752,Z3660,Z752,Z752⟩,⟨(R u94 Z1526 94),Z4147,(R u94 Z1526 94),(R u94 Z1526 94)⟩,Z2269,Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u58 (R u57 Z2953 57) 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z3910,Z976,Z976⟩,Z1763,Z2430⟩,⟨⟨Z451,Z3246,Z451,Z451⟩,⟨Z1200,Z4008,Z1200,Z1200⟩,(R u7 Z1968 7),Z2604⟩,⟨⟨(R u93 Z609 93),Z3432,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1393,Z4095,Z1393,Z1393⟩,Z2201,Z2700⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3724,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1570,Z4164,Z1570,Z1570⟩,Z2311,Z2839⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3077 u59 59) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u93 Z1035 93),Z3928,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1800,Z2464⟩,⟨⟨Z490,Z3294,Z490,Z490⟩,⟨Z1269,Z4027,Z1269,Z1269⟩,Z2019,Z2642⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3508,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1416,Z4113,Z1416,Z1416⟩,Z2229,Z2749⟩,⟨⟨Z870,Z3792,Z870,Z870⟩,(R Z1612 u64 64),Z2340,Z2859⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z3132 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z3947,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1837,(R u121 Z2516 121)⟩,⟨⟨Z525,Z3312,Z525,Z525⟩,⟨(R (R Z1344 u25 25) u59 59),Z4047,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u121 Z2098 121),Z2658⟩,⟨⟨(R u71 Z714 71),Z3614,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u93 Z1480 93),Z4130,(R u93 Z1480 93),(R u93 Z1480 93)⟩,Z2251,Z2783⟩,⟨⟨Z902,Z3862,Z902,Z902⟩,(R u65 Z1670 65),(R Z2377 u102 102),Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2940 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z3898,Z947,Z947⟩,(R Z1741 u102 102),Z2414⟩,⟨⟨(R u65 Z408 65),(R Z3205 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,Z3983,Z1158,Z1158⟩,(R (R Z1901 u69 69) u102 102),Z2577⟩,⟨⟨Z567,Z3373,Z567,Z567⟩,⟨Z1380,Z4069,Z1380,Z1380⟩,(R Z2164 u122 122),Z2684⟩,⟨⟨Z763,Z3680,Z763,Z763⟩,⟨Z1540,Z4151,Z1540,Z1540⟩,Z2275,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3026 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z3916,Z982,Z982⟩,Z1775,Z2434⟩,⟨⟨Z463,Z3255,Z463,Z463⟩,⟨Z1212,Z4013,Z1212,Z1212⟩,(R u71 Z1988 71),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u93 Z616 93),Z3437,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1403,Z4100,Z1403,Z1403⟩,Z2217,Z2727⟩,⟨⟨(R u65 Z828 65),Z3760,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u93 Z1575 93),Z2323,Z2844⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3086,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1043,Z3932,Z1043,Z1043⟩,Z1818,Z2469⟩,⟨⟨Z503,Z3299,Z503,Z503⟩,⟨Z1297,Z4032,Z1297,Z1297⟩,Z2028,Z2646⟩,⟨⟨(R u70 Z674 70),Z3514,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1421,Z4117,Z1421,Z1421⟩,Z2233,Z2753⟩,⟨⟨Z876,Z3826,Z876,Z876⟩,Z1618,Z2345,Z2869⟩⟩,⟨⟨⟨Z315,(R u121 Z3142 121),Z315,Z315⟩,⟨(R u94 (R u70 Z1103 70) 94),Z3956,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1846,(R u121 Z2525 121)⟩,⟨⟨Z533,Z3317,Z533,Z533⟩,⟨Z1350,Z4052,Z1350,Z1350⟩,(R u121 Z2106 121),Z2662⟩,⟨⟨(R u71 Z723 71),Z3618,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u94 (R u93 Z1511 93) 94),Z4134,(R u94 (R u93 Z1511 93) 94),(R u94 (R u93 Z1511 93) 94)⟩,Z2255,Z2790⟩,⟨⟨Z913,Z3868,Z913,Z913⟩,(R u65 Z1679 65),Z2382,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2906,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z925,Z3878,Z925,Z925⟩,Z1687,Z2388⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 (R u93 Z3150 93) 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z3966,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,Z2537⟩,⟨⟨Z544,Z3322,Z544,Z544⟩,⟨Z1369,Z4057,Z1369,Z1369⟩,Z2135,Z2667⟩,⟨⟨(R u71 Z732 71),Z3645,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u94 (R u93 Z1517 93) 94),Z4139,(R u94 (R u93 Z1517 93) 94),(R u94 (R u93 Z1517 93) 94)⟩,Z2261,(R Z2802 u102 102)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u121 Z2945 121) u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z957,Z3903,Z957,Z957⟩,Z1746,Z2420⟩,⟨⟨Z421,(R (R Z3236 u59 59) u64 64),Z421,Z421⟩,⟨Z1176,Z3994,Z1176,Z1176⟩,(R u6 Z1915 6),(R Z2588 u122 122)⟩,⟨⟨Z577,Z3385,Z577,Z577⟩,⟨Z1385,Z4075,Z1385,Z1385⟩,Z2170,Z2689⟩,⟨⟨Z784,Z3710,Z784,Z784⟩,⟨(R u93 Z1561 93),Z4157,(R u93 Z1561 93),(R u93 Z1561 93)⟩,(R (R Z2302 u41 41) u61 61),Z2823⟩⟩,⟨⟨⟨Z162,(R u121 Z3037 121),Z162,Z162⟩,⟨Z1000,Z3921,Z1000,Z1000⟩,Z1786,(R Z2456 u64 64)⟩,⟨⟨Z474,Z3260,Z474,Z474⟩,⟨(R u121 Z1251 121),Z4019,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1999 71),Z2626⟩,⟨⟨(R Z628 u69 69),Z3469,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1408,Z4105,Z1408,Z1408⟩,Z2222,Z2736⟩,⟨⟨(R u65 Z837 65),Z3775,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1587,Z2328,Z2850⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3097,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z3937,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1825,Z2477⟩,⟨⟨Z512,Z3304,Z512,Z512⟩,⟨(R u94 Z1307 94),Z4039,(R u94 Z1307 94),(R u94 Z1307 94)⟩,Z2043,Z2651⟩,⟨⟨(R u7 Z691 7),Z3568,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u94 (R u93 Z1459 93) 94),Z4122,(R u94 (R u93 Z1459 93) 94),(R u94 (R u93 Z1459 93) 94)⟩,Z2238,Z2758⟩,⟨⟨Z889,Z3831,Z889,Z889⟩,(R u94 Z1626 94),Z2362,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z3883,Z931,Z931⟩,Z1705,Z2396⟩,⟨⟨Z368,Z3186,Z368,Z368⟩,⟨(R u71 Z1146 71),Z3974,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),(R u58 Z2561 58)⟩,⟨⟨Z553,Z3333,Z553,Z553⟩,⟨Z1373,Z4061,Z1373,Z1373⟩,Z2148,Z2677⟩,⟨⟨Z746,Z3654,Z746,Z746⟩,⟨(R u94 Z1522 94),Z4143,(R u94 Z1522 94),(R u94 Z1522 94)⟩,Z2265,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u58 (R u57 Z2950 57) 58),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z3907,Z973,Z973⟩,Z1752,Z2425⟩,⟨⟨Z437,Z3241,Z437,Z437⟩,⟨Z1194,Z4002,Z1194,Z1194⟩,(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3424,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1389,Z4092,Z1389,Z1389⟩,(R (R Z2194 u41 41) u59 59),Z2693⟩,⟨⟨Z791,Z3719,Z791,Z791⟩,⟨Z1566,Z4161,Z1566,Z1566⟩,Z2306,Z2836⟩⟩,⟨⟨⟨Z190,(R u121 Z3041 121),Z190,Z190⟩,⟨Z1004,Z3925,Z1004,Z1004⟩,Z1797,(R Z2460 u64 64)⟩,⟨⟨Z481,Z3291,Z481,Z481⟩,⟨(R u121 Z1258 121),Z4024,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z2004 71),Z2636⟩,⟨⟨(R u6 Z648 6),Z3488,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1413,Z4109,Z1413,Z1413⟩,Z2226,Z2745⟩,⟨⟨Z856,Z3787,Z856,Z856⟩,(R (R Z1609 u30 30) u64 64),Z2332,Z2856⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3101 u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z3942,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1833,Z2485⟩,⟨⟨Z521,Z3308,Z521,Z521⟩,⟨Z1322,Z4043,Z1322,Z1322⟩,(R Z2061 u102 102),Z2655⟩,⟨⟨(R u7 Z700 7),Z3578,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u93 Z1466 93),Z4126,(R u93 Z1466 93),(R u93 Z1466 93)⟩,Z2242,Z2768⟩,⟨⟨Z898,Z3859,Z898,Z898⟩,(R u1 Z1644 1),Z2371,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2937 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3895,Z939,Z939⟩,Z1722,Z2411⟩,⟨⟨(R u65 Z402 65),(R u94 Z3199 94),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z3978,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,Z2571⟩,⟨⟨Z560,Z3341,Z560,Z560⟩,⟨Z1377,Z4066,Z1377,Z1377⟩,Z2156,Z2681⟩,⟨⟨Z755,Z3661,Z755,Z755⟩,⟨(R u94 Z1533 94),Z4148,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2270,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u58 (R u57 Z2954 57) 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z3913,Z977,Z977⟩,Z1768,Z2431⟩,⟨⟨Z454,Z3247,Z454,Z454⟩,⟨Z1202,Z4010,Z1202,Z1202⟩,(R u7 Z1971 7),Z2613⟩,⟨⟨Z610,Z3433,Z610,Z610⟩,⟨Z1394,Z4096,Z1394,Z1394⟩,Z2202,Z2716⟩,⟨⟨(R u65 Z821 65),Z3735,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u93 Z1571 93),Z4165,(R u93 Z1571 93),(R u93 Z1571 93)⟩,Z2312,Z2840⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3083,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z3929,Z1037,Z1037⟩,Z1805,Z2465⟩,⟨⟨Z493,Z3295,Z493,Z493⟩,⟨(R u58 Z1289 58),Z4028,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z2022,Z2643⟩,⟨⟨(R u70 Z668 70),Z3509,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1417,Z4114,Z1417,Z1417⟩,Z2230,Z2750⟩,⟨⟨Z872,Z3803,Z872,Z872⟩,(R (R Z1613 u30 30) u64 64),Z2341,Z2860⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z3136 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z3948,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,(R u121 Z2519 121)⟩,⟨⟨Z526,Z3314,Z526,Z526⟩,⟨(R (R Z1345 u25 25) u59 59),Z4048,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u121 Z2100 121),Z2659⟩,⟨⟨(R u71 Z717 71),Z3615,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u94 (R u93 Z1508 93) 94),Z4131,(R u94 (R u93 Z1508 93) 94),(R u94 (R u93 Z1508 93) 94)⟩,Z2252,Z2784⟩,⟨⟨Z903,Z3863,Z903,Z903⟩,(R u65 Z1673 65),(R Z2379 u102 102),Z2890⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2941 121),Z35,Z35⟩,⟨Z948,Z3899,Z948,Z948⟩,(R Z1742 u102 102),Z2415⟩,⟨⟨(R u65 Z409 65),Z3211,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1163,Z3984,Z1163,Z1163⟩,(R (R Z1902 u69 69) u102 102),Z2579⟩,⟨⟨Z570,Z3375,Z570,Z570⟩,⟨Z1381,Z4070,Z1381,Z1381⟩,(R Z2166 u122 122),Z2685⟩,⟨⟨Z772,Z3683,Z772,Z772⟩,⟨Z1541,Z4152,Z1541,Z1541⟩,Z2276,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3027 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,Z3917,Z984,Z984⟩,Z1777,Z2435⟩,⟨⟨Z466,Z3256,Z466,Z466⟩,⟨Z1213,Z4014,Z1213,Z1213⟩,(R u71 Z1991 71),(R Z2619 u59 59)⟩,⟨⟨(R u93 Z618 93),Z3439,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1404,Z4101,Z1404,Z1404⟩,Z2218,Z2728⟩,⟨⟨(R u65 Z830 65),Z3761,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1576 93),Z2324,Z2845⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3087,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u93 Z1045 93),Z3933,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1820,Z2471⟩,⟨⟨Z504,Z3300,Z504,Z504⟩,⟨Z1298,Z4033,Z1298,Z1298⟩,Z2033,Z2647⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3515,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨Z1422,Z4118,Z1422,Z1422⟩,Z2234,Z2754⟩,⟨⟨Z878,Z3827,Z878,Z878⟩,Z1619,Z2356,Z2875⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3143 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),Z3958,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,(R u121 Z2528 121)⟩,⟨⟨Z534,Z3318,Z534,Z534⟩,⟨Z1351,Z4053,Z1351,Z1351⟩,(R u121 Z2107 121),Z2663⟩,⟨⟨(R u71 Z726 71),Z3619,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u94 (R u93 Z1512 93) 94),Z4135,(R u94 (R u93 Z1512 93) 94),(R u94 (R u93 Z1512 93) 94)⟩,Z2257,Z2792⟩,⟨⟨Z916,Z3873,Z916,Z916⟩,(R u65 Z1681 65),Z2383,Z2894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z3880,Z926,Z926⟩,Z1693,Z2390⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3158,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z3968,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2541⟩,⟨⟨Z550,Z3324,Z550,Z550⟩,⟨Z1370,Z4058,Z1370,Z1370⟩,(R Z2139 u41 41),Z2674⟩,⟨⟨Z735,Z3651,Z735,Z735⟩,⟨(R u94 Z1518 94),Z4140,(R u94 Z1518 94),(R u94 Z1518 94)⟩,Z2262,(R Z2803 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u58 (R u57 Z2947 57) 58),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z958,Z3904,Z958,Z958⟩,Z1748,Z2421⟩,⟨⟨Z424,(R (R Z3237 u59 59) u61 61),Z424,Z424⟩,⟨Z1178,Z3996,Z1178,Z1178⟩,(R u6 Z1920 6),(R Z2589 u122 122)⟩,⟨⟨Z578,Z3386,Z578,Z578⟩,⟨Z1386,Z4076,Z1386,Z1386⟩,Z2177,Z2690⟩,⟨⟨Z786,Z3712,Z786,Z786⟩,⟨(R u93 Z1563 93),Z4158,(R u93 Z1563 93),(R u93 Z1563 93)⟩,Z2303,Z2833⟩⟩,⟨⟨⟨Z187,(R u121 Z3038 121),Z187,Z187⟩,⟨Z1001,Z3922,Z1001,Z1001⟩,Z1789,Z2457⟩,⟨⟨Z477,Z3261,Z477,Z477⟩,⟨(R u121 Z1252 121),Z4020,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2000 71),Z2627⟩,⟨⟨Z633,Z3470,Z633,Z633⟩,⟨Z1410,Z4106,Z1410,Z1410⟩,Z2223,Z2738⟩,⟨⟨Z840,Z3776,Z840,Z840⟩,Z1593,Z2329,Z2853⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3098,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z3938,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1826,Z2482⟩,⟨⟨Z513,Z3305,Z513,Z513⟩,⟨Z1309,Z4040,Z1309,Z1309⟩,Z2054,Z2652⟩,⟨⟨(R u7 Z694 7),Z3572,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u94 (R u93 Z1460 93) 94),Z4123,(R u94 (R u93 Z1460 93) 94),(R u94 (R u93 Z1460 93) 94)⟩,Z2239,Z2764⟩,⟨⟨Z892,Z3832,Z892,Z892⟩,(R u94 Z1628 94),Z2365,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2911,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z3884,Z933,Z933⟩,Z1707,Z2399⟩,⟨⟨(R u1 Z379 1),Z3187,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z3975,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),(R Z2564 u49 49)⟩,⟨⟨Z556,Z3335,Z556,Z556⟩,⟨Z1374,Z4062,Z1374,Z1374⟩,Z2150,Z2678⟩,⟨⟨Z749,Z3656,Z749,Z749⟩,⟨(R u94 Z1523 94),Z4145,(R u94 Z1523 94),(R u94 Z1523 94)⟩,Z2266,Z2807⟩⟩,⟨⟨⟨Z88,(R u58 (R u57 Z2951 57) 58),Z88,Z88⟩,⟨Z974,Z3908,Z974,Z974⟩,Z1754,Z2427⟩,⟨⟨Z446,Z3244,Z446,Z446⟩,⟨Z1196,Z4004,Z1196,Z1196⟩,(R u7 Z1965 7),Z2594⟩,⟨⟨(R Z602 u5 5),Z3425,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1390,Z4093,Z1390,Z1390⟩,(R Z2195 u59 59),Z2696⟩,⟨⟨(R u1 Z795 1),Z3721,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1567,Z4162,Z1567,Z1567⟩,Z2307,Z2837⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3050,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u93 Z1032 93),Z3926,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1798,(R Z2461 u64 64)⟩,⟨⟨Z484,Z3292,Z484,Z484⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4025,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,Z2011,Z2639⟩,⟨⟨(R u6 Z651 6),Z3500,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1414,Z4111,Z1414,Z1414⟩,Z2227,Z2747⟩,⟨⟨Z858,Z3789,Z858,Z858⟩,(R (R Z1610 u30 30) u64 64),Z2333,Z2857⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3102 u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),Z3944,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1834,Z2486⟩,⟨⟨Z522,Z3309,Z522,Z522⟩,⟨Z1330,Z4044,Z1330,Z1330⟩,(R u121 Z2093 121),Z2656⟩,⟨⟨(R u7 Z703 7),Z3579,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u93 Z1468 93),Z4127,(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2243,Z2780⟩,⟨⟨Z899,Z3860,Z899,Z899⟩,(R u1 Z1647 1),Z2374,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2938 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3896,Z942,Z942⟩,Z1727,Z2412⟩,⟨⟨(R u65 Z403 65),(R u94 Z3200 94),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1155 71),Z3980,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1895,Z2573⟩,⟨⟨Z563,Z3353,Z563,Z563⟩,⟨Z1378,Z4067,Z1378,Z1378⟩,Z2158,Z2682⟩,⟨⟨Z758,Z3666,Z758,Z758⟩,⟨Z1534,Z4149,Z1534,Z1534⟩,Z2271,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u58 (R u57 Z2955 57) 58),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z3914,Z979,Z979⟩,Z1772,Z2432⟩,⟨⟨Z457,Z3251,Z457,Z457⟩,⟨Z1207,Z4011,Z1207,Z1207⟩,(R u7 Z1976 7),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u93 Z612 93),Z3434,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1395,Z4097,Z1395,Z1395⟩,Z2214,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3758,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u93 Z1572 93),Z4167,(R u93 Z1572 93),(R u93 Z1572 93)⟩,Z2313,Z2841⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3084,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u93 Z1039 93),Z3930,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1806,Z2466⟩,⟨⟨Z495,Z3296,Z495,Z495⟩,⟨(R (R Z1290 u25 25) u30 30),Z4030,(R (R Z1290 u25 25) u30 30),(R (R Z1290 u25 25) u30 30)⟩,Z2023,Z2644⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1419,Z4115,Z1419,Z1419⟩,Z2231,Z2751⟩,⟨⟨Z873,Z3806,Z873,Z873⟩,(R u94 Z1614 94),Z2342,Z2862⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z3137 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z3950,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1840,(R u121 Z2522 121)⟩,⟨⟨Z527,Z3315,Z527,Z527⟩,⟨(R (R Z1346 u25 25) u59 59),Z4050,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u121 Z2102 121),Z2660⟩,⟨⟨(R u71 Z720 71),Z3616,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u94 (R u93 Z1509 93) 94),Z4132,(R u94 (R u93 Z1509 93) 94),(R u94 (R u93 Z1509 93) 94)⟩,Z2253,Z2786⟩,⟨⟨Z905,Z3864,Z905,Z905⟩,(R u65 Z1675 65),(R Z2380 u102 102),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z3900,Z949,Z949⟩,Z1743,Z2416⟩,⟨⟨(R u65 Z411 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1170,Z3986,Z1170,Z1170⟩,(R (R Z1903 u69 69) u102 102),Z2580⟩,⟨⟨Z574,Z3376,Z574,Z574⟩,⟨Z1382,Z4071,Z1382,Z1382⟩,(R Z2167 u122 122),Z2686⟩,⟨⟨Z775,Z3689,Z775,Z775⟩,⟨Z1543,Z4153,Z1543,Z1543⟩,Z2278,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3028 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z985,Z3918,Z985,Z985⟩,Z1778,Z2436⟩,⟨⟨Z468,Z3257,Z468,Z468⟩,⟨Z1215,Z4015,Z1215,Z1215⟩,(R u71 Z1993 71),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z619,Z3441,Z619,Z619⟩,⟨Z1405,Z4102,Z1405,Z1405⟩,Z2219,Z2729⟩,⟨⟨(R u65 Z832 65),Z3762,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1578,Z2325,Z2846⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3088,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u93 Z1048 93),Z3934,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1821,Z2473⟩,⟨⟨Z506,Z3301,Z506,Z506⟩,⟨(R u94 Z1300 94),Z4035,(R u94 Z1300 94),(R u94 Z1300 94)⟩,Z2034,Z2648⟩,⟨⟨(R u70 Z677 70),Z3545,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u94 (R u93 Z1455 93) 94),Z4119,(R u94 (R u93 Z1455 93) 94),(R u94 (R u93 Z1455 93) 94)⟩,Z2235,Z2755⟩,⟨⟨Z880,Z3828,Z880,Z880⟩,Z1620,Z2358,Z2878⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 (R u93 Z3144 93) 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),Z3960,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1848,(R u121 Z2529 121)⟩,⟨⟨Z535,Z3319,Z535,Z535⟩,⟨Z1353,Z4054,Z1353,Z1353⟩,(R u121 Z2109 121),Z2664⟩,⟨⟨(R u71 Z727 71),Z3620,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u94 (R u93 Z1513 93) 94),Z4136,(R u94 (R u93 Z1513 93) 94),(R u94 (R u93 Z1513 93) 94)⟩,Z2258,Z2794⟩,⟨⟨Z919,Z3874,Z919,Z919⟩,(R u65 Z1682 65),Z2384,Z2896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
