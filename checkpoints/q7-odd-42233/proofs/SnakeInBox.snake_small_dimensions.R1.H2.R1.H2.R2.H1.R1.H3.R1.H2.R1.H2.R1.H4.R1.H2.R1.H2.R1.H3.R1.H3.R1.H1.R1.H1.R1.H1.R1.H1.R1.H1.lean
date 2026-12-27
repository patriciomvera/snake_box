import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2361620 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 14362329174) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 864796144030826654) (lf 123710025162911)) (node (node (lf 927837191354318982) (lf 3342687) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 12175328513094859710530) (lf 16980484301)) (node (node (lf 31338296188951) (lf 14630821978) (lf 31338296188951) (lf 31338296188951)) (lf 93696104730989123407757334) (lf 12470404365078690807826) (lf 17181909176)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 52233044189259) (lf 3514795))) (node (node (node (lf 303109) (lf 3309887) (lf 303109) (lf 303109)) (node (lf 828759099600830600) (lf 16643981424) (lf 828759099600830600) (lf 828759099600830600)) (lf 141300197695649) (lf 12986944728738600517712)) (node (node (lf 82814444134824463330082835) (lf 3408241) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953460911) (lf 14027432139) (lf 62129856946225)) (node (node (lf 7969714099905612644488) (lf 12885426183) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 14832672917) (lf 16846119099)) (node (node (lf 53328528793625) (lf 12080513076) (lf 53328528793625) (lf 53328528793625)) (lf 95509714816837451367415836) (lf 9224371956382669815962) (lf 3293455))) (node (node (node (lf 237585) (lf 3342663) (lf 237585) (lf 237585)) (lf 1417261) (lf 13624713411) (lf 7181459523)) (node (node (lf 10537345173) (lf 3187075) (lf 10537345173) (lf 10537345173)) (lf 12282388643) (lf 7449731143) (lf 974947)) (node (node (lf 120409073868947) (lf 10201735192) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703129) (lf 119311441649815) (lf 1153060609606910140)) (node (node (lf 7084274890716363292816) (lf 12482838586) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971869) (lf 16980353243) (lf 3490073))) (node (node (node (lf 385041) (lf 3277139) (lf 385041) (lf 385041)) (lf 12685025453) (lf 13893165251) (lf 59930565173291)) (node (node (lf 100615582834835) (lf 57349) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 62128917192783) (lf 8389566517)) (node (node (lf 12684861595) (lf 15033573472) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550665770) (lf 66526963769369) (lf 141304157634784)) (node (node (lf 1351717) (lf 138551351017536) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 53332690001999) (lf 3227943)))) (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 136354072559706) (lf 12282355879) (lf 12282355879)) (lf 35738221944865) (lf 1008928926708973726)) (node (node (lf 401425) (lf 3473761) (lf 401425) (lf 401425)) (lf 12819226795) (lf 113263389532354) (lf 69826572574827)) (node (node (lf 84628054252200188107210772) (lf 16643981317) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7010591510958326464662) (lf 1728659) (lf 8523849851)) (node (node (lf 10805829783) (lf 10201464856) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 104576584825608357357961290) (lf 3211529))) (node (node (node (lf 1351813) (lf 3440961) (lf 1351813) (lf 1351813)) (node (lf 101166882275464) (lf 16644030584) (lf 101166882275464) (lf 101166882275464)) (lf 9445602264933595480224) (lf 12986944727638820388896)) (node (node (lf 12013723795) (lf 3506545) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 14027432133) (lf 62129454063665)) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 120960373522580) (lf 68726792364093)) (node (node (lf 53330676293661) (lf 102266795671606) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 53332555816989) (lf 3490067))) (node (node (node (lf 368645) (lf 3457353) (lf 368645) (lf 368645)) (lf 3288703013) (lf 1613893) (lf 1933476)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 14027448519) (lf 1007699)) (node (node (lf 981886983952621714) (lf 12215001142) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614280857) (lf 972895731106496662) (lf 69827243532351)) (node (node (lf 2885984291) (lf 12483117114) (lf 2885984291) (lf 2885984291)) (lf 9298023808193998979228) (lf 15101305037) (lf 3277083))) (node (node (node (lf 647199) (lf 3473751) (lf 647199) (lf 647199)) (lf 15906349229) (lf 57729796874311) (lf 109411845445267746617638954)) (node (node (lf 118209782161559) (lf 1187973) (lf 118209782161559) (lf 118209782161559)) (lf 846776247694688404) (lf 62128917192777) (lf 8523800663)) (node (node (lf 14832378013) (lf 1187952) (lf 14832378013) (lf 14832378013)) (lf 94905178124557991190806554) (lf 16711885015) (lf 141303889002688)) (node (node (lf 1351843) (lf 15033172040) (lf 1351843) (lf 1351843)) (lf 69823216672815) (lf 69825498701855) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 15033303136) (lf 11745419427) (lf 11745419427)) (lf 11806208975238511067168) (lf 1843297)) (node (node (lf 1450129) (lf 3359083) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 6241755211) (lf 69826572574767)) (node (node (lf 88520954929301) (lf 1089662) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552431766) (lf 14698569923) (lf 8523833451)) (node (node (lf 14966579355) (lf 100067638165556) (lf 14966579355) (lf 14966579355)) (lf 68723839311917) (lf 104576584825607806998102042) (lf 3244301))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 4765294659) (lf 123709890896033)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 10404224882845128286226) (lf 868359) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 47834326425623) (lf 14020088513050138345532)) (node (node (lf 87046201075363972919820304) (lf 119858981978166) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100906021037) (lf 68725987057693) (lf 3293461))) (node (node (node (lf 1286289) (lf 3342667) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 1679557) (lf 1949894)) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (lf 93091568025198314593337364) (lf 14966972619) (lf 679987)) (node (node (lf 2214830101) (lf 12886089792) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 53332287348809) (lf 14093884496544902398014)) (node (node (lf 6644097059) (lf 12483280954) (lf 6644097059) (lf 6644097059)) (lf 35738356244511) (lf 139103322218653) (lf 3277089))) (node (node (node (lf 1433745) (lf 3359067) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 99135754527523827993837576) (lf 1941613)) (node (node (lf 6715326495144419672198) (lf 12214255621) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772698647) (lf 114912791199888) (lf 13872496543863466164312)) (node (node (lf 8117414157133615939732) (lf 16912621692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029098) (lf 136903762043033) (lf 3219847)) (node (node (lf 1417381) (lf 16912449608) (lf 1417381) (lf 1417381)) (lf 106115691405495) (lf 69825364451407) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3309885) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416508069) (lf 917610) (lf 12416508069) (lf 12416508069)) (lf 141300197744817) (lf 53332690018337)) (node (node (lf 1812111379) (lf 3539307) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 7315529805) (lf 13503584176538449985582)) (node (node (lf 119307280507017) (lf 12080021511) (lf 119307280507017) (lf 119307280507017)) (lf 31339772813337) (lf 14161584277) (lf 8255266875)) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95507501207548606221221916) (lf 8191345281055680184474) (lf 3162383))) (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 5570617411) (lf 9445746397716005191840)) (node (node (lf 10268876947) (lf 3449251) (lf 10268876947) (lf 10268876947)) (lf 12550840499) (lf 7449747535) (lf 958563)) (node (node (lf 120407060603027) (lf 16912449543) (lf 120407060603027) (lf 120407060603027)) (lf 12416639129) (lf 103367511432038939215052822) (lf 141304224653533)) (node (node (lf 106113677893785) (lf 136351656640566) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 123709890977997) (lf 3375385))) (node (node (node (lf 1679517) (lf 3490127) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 47834057990211) (lf 15973531814)) (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (lf 101716973740197) (lf 16040845519) (lf 1728691)) (node (node (lf 6241361941) (lf 14362484822) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 48934106505241) (lf 141304224751841)) (node (node (lf 12013838499) (lf 123158187999296) (lf 12013838499) (lf 12013838499)) (lf 69823350956087) (lf 1826911) (lf 3227941))) (node (node (node (lf 1695879) (lf 3195229) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 18143619768341) (lf 589829) (lf 18143619768341) (lf 18143619768341)) (lf 65424633159703) (lf 5839151171) (lf 13872496543862660726840)) (node (node (lf 4228128799) (lf 100065759117336) (lf 4228128799) (lf 4228128799)) (lf 9224227823600260169882) (lf 136904298930329) (lf 3350935)) (node (node (lf 30239724199971) (lf 14362165334) (lf 30239724199971) (lf 30239724199971)) (lf 106115691372703) (lf 105784551419033653416149022) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 11745419427) (lf 123159932829786) (lf 11745419427) (lf 11745419427)) (lf 860289795624386718) (lf 122610245099727)) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 113813212455107) (lf 16980484269)) (node (node (lf 48930482233367) (lf 15033171973) (lf 48930482233367) (lf 48930482233367)) (lf 93696104730988573316399126) (lf 1761491) (lf 140754200232120)) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 51133398278171) (lf 3547567))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 101166882275492) (lf 16912449648) (lf 101166882275492) (lf 101166882275492)) (lf 7121298999747529801888) (lf 12986944728738600517664)) (node (node (lf 10134659219) (lf 3441009) (lf 10134659219) (lf 10134659219)) (lf 12953460909) (lf 13758980293) (lf 62129856913457)) (node (node (lf 7969822190145161576596) (lf 12886007872) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 120960776290500) (lf 138555311210682)) (node (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 1810525) (lf 3326223))) (node (node (node (lf 368657) (lf 3375433) (lf 368657) (lf 368657)) (lf 3288703019) (lf 13624729795) (lf 7181459491)) (node (node (lf 12147957909) (lf 3219847) (lf 12147957909) (lf 12147957909)) (lf 12282388627) (lf 7449862223) (lf 974931)) (node (node (lf 837756402579759250) (lf 12080021521) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184565) (lf 122609976533143) (lf 1153060609606779068)) (node (node (lf 8264866511433774596240) (lf 117660227125306) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7084401006900703232156) (lf 14832853149) (lf 3162395))) (node (node (node (lf 647185) (lf 3359063) (lf 647185) (lf 647185)) (lf 15906250925) (lf 14430036163) (lf 59930564976683)) (node (node (lf 118207768879251) (lf 1105925) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571364) (lf 53331750395977) (lf 8523817079)) (node (node (lf 14832345243) (lf 868369) (lf 14832345243) (lf 14832345243)) (lf 94905178124558541550665754) (lf 66526426767385) (lf 141304157634752)) (node (node (lf 1315075282931302404) (lf 12885934144) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 69823216705591) (lf 69825498701911) (lf 3260711)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433767) (lf 138553095848026) (lf 1433767) (lf 1433767)) (lf 35737953509409) (lf 1008928926708908190)) (node (node (lf 663569) (lf 3490145) (lf 663569) (lf 663569)) (lf 16040452267) (lf 119860593524939) (lf 62129856929871)) (node (node (lf 84628054252196339615170568) (lf 16644087928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 855785096552530086) (lf 14698602707) (lf 8389615723)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 35738221977645) (lf 104576584825608357357961242) (lf 3227913))) (node (node (node (lf 1613957) (lf 3473729) (lf 1613957) (lf 1613957)) (node (lf 101166882259080) (lf 16912466044) (lf 101166882259080) (lf 101166882259080)) (lf 9445602264933327044768) (lf 141302345490653)) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 15906513101) (lf 13577312605488510992464)) (node (node (lf 50031738724379) (lf 14630469639) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719541) (lf 120960776175764) (lf 14020088513050675347548)) (node (node (lf 53330676293657) (lf 105565330604086) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665325) (lf 68725718605901) (lf 3178773))) (node (node (node (lf 630789) (lf 3490121) (lf 630789) (lf 630789)) (lf 4094042157) (lf 1459208065340948484) (lf 15839297700)) (node (node (lf 17044108140563) (lf 3441021) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 14966989007) (lf 1007667)) (node (node (lf 1286173) (lf 12482723857) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 999917878962077846) (lf 69826438225983)) (node (node (lf 6644080675) (lf 12483166266) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 16980386013) (lf 3178785))) (node (node (node (lf 647215) (lf 3490135) (lf 647215) (lf 647215)) (lf 1433647) (lf 57730333810761) (lf 109412288176133265261412394)) (node (node (lf 118208171532435) (lf 10200743941) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 101553310987325458780586000) (lf 8523800631)) (node (node (lf 12684861589) (lf 16643981329) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 14564384921) (lf 3162371)) (node (node (lf 11611185315) (lf 868424) (lf 11611185315) (lf 11611185315)) (lf 69823216672799) (lf 52232909938767) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 136354475212896) (lf 12282290339) (lf 12282290339)) (lf 11806208974138999439392) (lf 53332690051161)) (node (node (lf 1712273) (lf 3391851) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 7315497035) (lf 69826438324303)) (node (node (lf 84122774184073) (lf 1187847) (lf 84122774184073) (lf 84122774184073)) (lf 855784546461073558) (lf 14698569875) (lf 8523833435)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (lf 68723839311901) (lf 138003676373211) (lf 3260685))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 5570601027) (lf 141302345441489)) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 8707854109071898132676) (lf 13577312604388730732592)) (node (node (lf 10404368998033204142098) (lf 917511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526455) (lf 103367511432038939215151174) (lf 141304224768237)) (node (node (lf 106113677910173) (lf 123157516910646) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021021) (lf 12839366271999406604316) (lf 3211543))) (node (node (node (lf 1417361) (lf 3440973) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 1630279) (lf 1949862)) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (lf 93091568007182266614972436) (lf 16040714443) (lf 111830139851395718072385586)) (node (node (lf 4093911069) (lf 589841) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433594008) (lf 66526963769431) (lf 14093884496544365527102)) (node (node (lf 6644129827) (lf 12885491776) (lf 6644129827) (lf 6644129827)) (lf 69823350956091) (lf 16980353229) (lf 3293473))) (node (node (node (lf 1695889) (lf 3391835) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 99135754527527676485877768) (lf 68727060930667)) (node (node (lf 7895918115861830975622) (lf 12482723845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307680279) (lf 123159329734800) (lf 13872496543863466164280)) (node (node (lf 1302559) (lf 1032209) (lf 1302559) (lf 1302559)) (lf 9224227824150620029082) (lf 16711950553) (lf 3227907)) (node (node (lf 1482917) (lf 1032264) (lf 1482917) (lf 1482917)) (lf 106115691405487) (lf 69825364451359) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3162431) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 16643981418) (lf 12416589991) (lf 12416589991)) (lf 141300197744801) (lf 53332689952801)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (lf 11215908654132681342992) (lf 6241755205) (lf 16040706222)) (node (node (lf 101715631349897) (lf 12080701492) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136309) (lf 14832836805) (lf 8255135803)) (node (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (lf 95509714830349899919687724) (lf 9224371956933029675162) (lf 3211535))) (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 6644359235) (lf 9445746397716005126304)) (node (node (lf 99516339626131) (lf 3473785) (lf 99516339626131) (lf 99516339626131)) (lf 12148170915) (lf 5302214727) (lf 958547)) (node (node (lf 120409073885339) (lf 1032199) (lf 120409073885339) (lf 120409073885339)) (lf 16711622839) (lf 103367511432038389123694614) (lf 141304224653501)) (node (node (lf 123705863938201) (lf 138550679928886) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 139103322218715) (lf 3408153))) (node (node (node (lf 1679533) (lf 3178833) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 12027628456416746422278) (lf 66528037642313)) (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (lf 101716973740181) (lf 1712209) (lf 16778936498)) (node (node (lf 6241624093) (lf 14630469649) (lf 6241624093) (lf 6241624093)) (lf 67624059232283) (lf 66526426882073) (lf 141304224751809)) (node (node (lf 11476983971) (lf 12885770304) (lf 11476983971) (lf 11476983971)) (lf 69823350956079) (lf 53332690034775) (lf 3309861))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 58829979639883) (lf 68726792478765)) (node (node (lf 13745439023113) (lf 14362001413) (lf 13745439023113) (lf 13745439023113)) (lf 93696104730989123407855654) (lf 5839151123) (lf 13872496542763149099064)) (node (node (lf 6375612447) (lf 102264782405656) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 1117015867454570648) (lf 3416479)) (node (node (lf 10846928735012479320070) (lf 14362214486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 105015911309487) (lf 123710025195735) (lf 3424565))))) (node (node (node (node (node (lf 548869) (lf 3506487) (lf 548869) (lf 548869)) (node (lf 12282290339) (lf 14630600794) (lf 12282290339) (lf 12282290339)) (lf 1581121) (lf 122610245099679)) (node (node (lf 139273) (lf 3408225) (lf 139273) (lf 139273)) (lf 16040468655) (lf 120410282221763) (lf 138554371571884)) (node (node (lf 48932092846103) (lf 868357) (lf 48932092846103) (lf 48932092846103)) (lf 105015777091735) (lf 1794259) (lf 16711876792)) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 51133398212635) (lf 3383707))) (node (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 96768164659336) (lf 1032304) (lf 96768164659336) (lf 96768164659336)) (lf 9445602264933595545776) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (lf 864788446912544912) (lf 14832738507) (lf 62129722695761)) (node (node (lf 7969822190145161576584) (lf 589831) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023605) (lf 120960776290452) (lf 2072701)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 53332555817037) (lf 3391763))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (lf 3020251173) (lf 14161600707) (lf 15906414757)) (node (node (lf 12147990677) (lf 3375485) (lf 12147990677) (lf 12147990677)) (lf 12550824099) (lf 100949364644900102929465414) (lf 974899)) (node (node (lf 981871590655615122) (lf 12080783412) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 999917878962176198) (lf 1139548160517701820)) (node (node (lf 1335331) (lf 119859250413626) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 139103053766861) (lf 3195163))) (node (node (node (lf 253959) (lf 3408215) (lf 253959) (lf 253959)) (lf 12684992677) (lf 14430101703) (lf 109412288176133265261609034)) (node (node (lf 100615985504407) (lf 139269) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571348) (lf 62127843418185) (lf 8121147479)) (node (node (lf 10805813397) (lf 1187946) (lf 10805813397) (lf 10805813397)) (lf 94905178124558541550600218) (lf 12691900407449987498056) (lf 1157563659344150720)) (node (node (lf 11611185315) (lf 14362001480) (lf 11611185315) (lf 11611185315)) (lf 69823216705583) (lf 53332690001951) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 1499303) (lf 14630764634) (lf 1499303) (lf 1499303)) (lf 11806208975238779568176) (lf 1008928926440472734)) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 5436448843) (lf 62129856929839)) (node (node (lf 84628054252200188107210760) (lf 16912449541) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 855785096552530070) (lf 14430134467) (lf 8389615707)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 35738221977629) (lf 104576584825608357357895706) (lf 3178765))) (node (node (node (lf 73735) (lf 3506497) (lf 73735) (lf 73735)) (lf 1400875) (lf 9445602263833815416992) (lf 123710025212065)) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187619) (lf 14832738501) (lf 13577312605488510992432)) (node (node (lf 50031738740763) (lf 14630838362) (lf 50031738740763) (lf 50031738740763)) (lf 12416639157) (lf 1761367) (lf 14020088513050675347516)) (node (node (lf 87045020344130017658339344) (lf 12214403126) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399665309) (lf 68725718605853) (lf 3227925))) (node (node (node (lf 368669) (lf 3162443) (lf 368669) (lf 368669)) (lf 7315267629) (lf 13758931139) (lf 1605796)) (node (node (lf 30238247673875) (lf 3473789) (lf 30238247673875) (lf 30238247673875)) (lf 93089501971846011145191444) (lf 16040730831) (lf 811091)) (node (node (lf 2214830107) (lf 12483436602) (lf 2214830107) (lf 2214830107)) (lf 16711688377) (lf 999917328870719638) (lf 14093884496544902529118)) (node (node (lf 2886000675) (lf 136351925076026) (lf 2886000675) (lf 2886000675)) (lf 35738356244535) (lf 15101304989) (lf 3211553))) (node (node (node (lf 9961593105864873607174) (lf 3539287) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 99135754527527676485877828) (lf 109412288167125515646877738)) (node (node (lf 118209782145171) (lf 12080021509) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 101553901350691461298487312) (lf 7986667575)) (node (node (lf 14832345237) (lf 16644186232) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 136904298930391) (lf 3187075)) (node (node (lf 12148056227) (lf 917576) (lf 12148056227) (lf 12148056227)) (lf 96111964126363120197550110) (lf 69825364451415) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3178813) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 138553498501216) (lf 12282355879) (lf 12282355879)) (lf 141300197744829) (lf 53332690051153)) (node (node (lf 1204243) (lf 3441003) (lf 1204243) (lf 1204243)) (lf 62125695688749) (lf 5436448837) (lf 69826438324271)) (node (node (lf 101715094462613) (lf 1187975) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 14564352197) (lf 8523833403)) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 122610379350171) (lf 3293453))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 6644342851) (lf 9445746397716005191888)) (node (node (lf 10182728842672787832836) (lf 3408249) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691405331) (lf 1695823) (lf 974965)) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719513) (lf 103367511432038939215151126) (lf 141304224768189)) (node (node (lf 106113677910169) (lf 12214681654) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 12839492372788972978204) (lf 3227927))) (node (node (node (lf 1679505) (lf 3359055) (lf 1679505) (lf 1679505)) (lf 97318390292645) (lf 47833655337027) (lf 15973531814)) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025196665124454420) (lf 14966972615) (lf 2056403)) (node (node (lf 6241394717) (lf 1187912) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 53332287348761) (lf 14093884494345342271550)) (node (node (lf 11208532131) (lf 117660629778496) (lf 11208532131) (lf 11208532131)) (lf 35738356211759) (lf 16980353181) (lf 3178789))) (node (node (node (lf 1302663) (lf 3490139) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 99135754527527676485861384) (lf 62129722712141)) (node (node (lf 7896026205551422750854) (lf 12885426181) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 1728595) (lf 13872496543863466033208)) (node (node (lf 2214846491) (lf 1187966) (lf 2214846491) (lf 2214846491)) (lf 9224227824150619963546) (lf 15101272217) (lf 3285391)) (node (node (lf 12148121765) (lf 119861129461846) (lf 12148121765) (lf 12148121765)) (lf 106115691405471) (lf 69825364418639) (lf 3309873)))) (node (node (node (node (lf 73733) (lf 3211583) (lf 73733) (lf 73733)) (node (lf 11879637129) (lf 16912449642) (lf 11879637129) (lf 11879637129)) (lf 106115557171377) (lf 53332555800609)) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (lf 11216124835161333661712) (lf 7315628109) (lf 62129856946281)) (node (node (lf 119309428007049) (lf 12214255623) (lf 119309428007049) (lf 119309428007049)) (lf 35737953558553) (lf 14832836757) (lf 16980599003)) (node (node (lf 53328528793629) (lf 123157382692916) (lf 53328528793629) (lf 53328528793629)) (lf 95509714830349899919687708) (lf 9224371956933029609626) (lf 3244303))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 102816082649251) (lf 6644392003) (lf 9445746397715736690848)) (node (node (lf 10537312403) (lf 3506553) (lf 10537312403) (lf 10537312403)) (lf 12148170899) (lf 6375989323) (lf 958515)) (node (node (lf 102815008776339) (lf 1106046) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 122610110881991) (lf 141304224522429)) (node (node (lf 123708011454621) (lf 12214845494) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 123709890977949) (lf 3424537))) (node (node (node (lf 918828892453732484) (lf 3211601) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 12027664488512300269574) (lf 61030211084363)) (node (node (lf 84023517438318590189256710) (lf 3506559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 99517816152213) (lf 53331750412361) (lf 8389599349)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 34638576115739) (lf 66526963769417) (lf 141304224555201)) (node (node (lf 12013854883) (lf 12885819456) (lf 12013854883) (lf 12013854883)) (lf 69823350956063) (lf 53332690034767) (lf 3162407))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 58829979607107) (lf 68727060930637)) (node (node (lf 48929945346069) (lf 14362386518) (lf 48929945346069) (lf 48929945346069)) (lf 93696104730989123407855638) (lf 6107586627) (lf 141303956054201)) (node (node (lf 2080595991) (lf 105563317338136) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 1794139) (lf 3449251)) (node (node (lf 1324083581831888902) (lf 136353804124246) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 105015911309471) (lf 123710025195679) (lf 3506485))))) (node (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 14630649946) (lf 1368227) (lf 1368227)) (lf 35738356260897) (lf 1008928926708973774)) (node (node (lf 270353) (lf 3440993) (lf 270353) (lf 270353)) (lf 11745452199) (lf 120410416439491) (lf 1957999)) (node (node (lf 18143619751945) (lf 917509) (lf 18143619751945) (lf 18143619751945)) (lf 101717107859607) (lf 1728707) (lf 2056315)) (node (node (lf 10805829787) (lf 10201415704) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 52232909840411) (lf 3178761))) (node (node (node (lf 1220741) (lf 3408193) (lf 1220741) (lf 1220741)) (node (lf 101166211170440) (lf 138555109113976) (lf 101166211170440) (lf 101166211170440)) (lf 9445602264933595545760) (lf 12986944728738332016672)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 15906480331) (lf 62129722499121)) (node (node (lf 7969822190145161560200) (lf 14362001415) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 118761350267028) (lf 68727731888189)) (node (node (lf 53328528777241) (lf 12080627764) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 68725987057755) (lf 3424531))) (node (node (node (lf 237573) (lf 3424585) (lf 237573) (lf 237573)) (lf 7315234859) (lf 945866985711370435) (lf 1933508)) (node (node (lf 6641530511650192507012) (lf 3391869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824083) (lf 14027448523) (lf 1007715)) (node (node (lf 981886983952629915) (lf 12214255633) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622837) (lf 999917878962176150) (lf 1153060608667254972)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 139103053766813) (lf 3244315))) (node (node (node (lf 385055) (lf 3424599) (lf 385055) (lf 385055)) (lf 15906218149) (lf 963883583311200390) (lf 109412288176133265261609002)) (node (node (lf 118208171548823) (lf 1187845) (lf 118208171548823) (lf 118208171548823)) (lf 828761849185206420) (lf 62128917192781) (lf 8121147447)) (node (node (lf 12684894365) (lf 917521) (lf 12684894365) (lf 12684894365)) (lf 94905178115550791936065562) (lf 15101272279) (lf 141304157438144)) (node (node (lf 12148056227) (lf 14630469704) (lf 12148056227) (lf 12148056227)) (lf 69823216705567) (lf 69825498701903) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 15033253984) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779568160) (lf 1004422578034032798)) (node (node (lf 1319057) (lf 3539297) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 5167996997) (lf 69826572574799)) (node (node (lf 84628054252200188107194376) (lf 1032197) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 828762948696850582) (lf 14430134419) (lf 8389615675)) (node (node (lf 12819095707) (lf 10201579544) (lf 12819095707) (lf 12819095707)) (lf 68723839311925) (lf 104576584816600607743361050) (lf 3195149))) (node (node (node (lf 188423) (lf 3522881) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 1597507) (lf 141302345490649)) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 15906480325) (lf 13577312605488510795824)) (node (node (lf 50031738707987) (lf 15033171975) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 52232775720983) (lf 14020088513050675216444)) (node (node (lf 87046200935750735069642768) (lf 117659958689846) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021045) (lf 68725987057741) (lf 3277077))) (node (node (node (lf 9887797121271134814212) (lf 3195211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009381) (lf 1614019) (lf 15839297700)) (node (node (lf 47830433718291) (lf 3506557) (lf 47830433718291) (lf 47830433718291)) (lf 93091568025198314593337380) (lf 13893198023) (lf 811059)) (node (node (lf 6241361947) (lf 12885426193) (lf 6241361947) (lf 6241361947)) (lf 136902151184537) (lf 1777753) (lf 14093884496544902529086)) (node (node (lf 3422871587) (lf 138550948364346) (lf 3422871587) (lf 3422871587)) (lf 35738356244527) (lf 139103322218701) (lf 3244321))) (node (node (node (lf 1302673) (lf 3178841) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 99135164195684672269221896) (lf 109412288176132714901618730)) (node (node (lf 118209782210711) (lf 12080685108) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930775) (lf 123709085573325) (lf 2039929)) (node (node (lf 14832607389) (lf 16912449553) (lf 14832607389) (lf 14832607389)) (lf 7010609527555859234970) (lf 123709622509721) (lf 3195139)) (node (node (lf 12148121765) (lf 16643981384) (lf 12148121765) (lf 12148121765)) (lf 96114251522628260181950494) (lf 52232909938719) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 15033417824) (lf 11879637157) (lf 11879637157)) (lf 141300197744825) (lf 53332690051105)) (node (node (lf 1543675923) (lf 3457387) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 6241787981) (lf 13503521126143666798638)) (node (node (lf 119307280507029) (lf 10200743943) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558581) (lf 14832787605) (lf 8255266907)) (node (node (lf 14966841503) (lf 12080185396) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 9224371956933029675210) (lf 3326221))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 5033746499) (lf 8302034753247350751392)) (node (node (lf 86321931657363) (lf 3424633) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 6376005711) (lf 1007733)) (node (node (lf 102814874558611) (lf 16644104312) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 103367511405016791359471638) (lf 139105067180221)) (node (node (lf 123708011454623) (lf 12214730806) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138589) (lf 15101305051) (lf 3277079))) (node (node (node (lf 1417373) (lf 3457359) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 47834058006599) (lf 1622182)) (node (node (lf 47830836371475) (lf 3408255) (lf 47830836371475) (lf 47830836371475)) (lf 93091568025198314593222676) (lf 16040714439) (lf 2056371)) (node (node (lf 4093878293) (lf 14362001425) (lf 4093878293) (lf 4093878293)) (lf 34638710399027) (lf 66526426882121) (lf 115457101795695841518534718)) (node (node (lf 11476967587) (lf 119859653066816) (lf 11476967587) (lf 11476967587)) (lf 35738356211743) (lf 9298167940976811278492) (lf 3195173))) (node (node (node (lf 1433735) (lf 3178845) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 1663051) (lf 62129722712109)) (node (node (lf 1253401) (lf 12885991488) (lf 1253401) (lf 1253401)) (lf 65425170161687) (lf 6107619411) (lf 113643491687329514818043960)) (node (node (lf 2214846487) (lf 98966247473176) (lf 2214846487) (lf 2214846487)) (lf 9224218816401005428890) (lf 16711884953) (lf 3293443)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 106115691372719) (lf 69825364418591) (lf 3375413)))) (node (node (node (node (lf 172037) (lf 3277119) (lf 172037) (lf 172037)) (node (lf 12416508041) (lf 1032298) (lf 12416508041) (lf 12416508041)) (lf 141300197728441) (lf 53332555735073)) (node (node (lf 5570256915) (lf 3375473) (lf 5570256915) (lf 5570256915)) (lf 106114751783085) (lf 100344827939109294114947140) (lf 62129856946257)) (node (node (lf 6789122479188201341064) (lf 12482723847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023607) (lf 14564237461) (lf 16980598971)) (node (node (lf 35736342749209) (lf 12080463924) (lf 35736342749209) (lf 35736342749209)) (lf 95509714830349899919622172) (lf 9224362949183415074970) (lf 3260687))) (node (node (node (lf 684626317392527492) (lf 3227975) (lf 684626317392527492) (lf 684626317392527492)) (lf 95669055742114) (lf 13356277955) (lf 9445746396616225063072)) (node (node (lf 12147925139) (lf 3539321) (lf 12147925139) (lf 12147925139)) (lf 12550856883) (lf 6375989319) (lf 1007735)) (node (node (lf 120409073901723) (lf 10200743953) (lf 120409073901723) (lf 120409073901723)) (lf 12953526453) (lf 122610110881943) (lf 1153060609606910172)) (node (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971885) (lf 14832853197) (lf 3473689))) (node (node (node (lf 253969) (lf 3260753) (lf 253969) (lf 253969)) (lf 11879686309) (lf 118211393151171) (lf 61030211084331)) (node (node (lf 84023517546408279781031942) (lf 3539327) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973625493) (lf 62127843434569) (lf 8121131061)) (node (node (lf 10537361557) (lf 15033171985) (lf 10537361557) (lf 10537361557)) (lf 67624193450011) (lf 53332287234073) (lf 141303956119745)) (node (node (lf 801734203301724323) (lf 136352327729216) (lf 801734203301724323) (lf 801734203301724323)) (lf 34638576148527) (lf 69825498701915) (lf 3211559))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 12175256455500821782594) (lf 68727060930605)) (node (node (lf 18143619768329) (lf 14630469637) (lf 18143619768329) (lf 18143619768329)) (lf 93696104703966975552176150) (lf 6107586579) (lf 17181909208)) (node (node (lf 4228112411) (lf 10201137176) (lf 4228112411) (lf 4228112411)) (lf 68723839311931) (lf 52233044189267) (lf 3482023)) (node (node (lf 1324087979878400006) (lf 138552827412566) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 864796144299262110) (lf 123710025162959) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p2361620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2c09480c90dbe1b74476890d159e23d44878aff11e60f8c56888f095ff1c7c5284a8f8e861d042e985d514a90bce0cc88fb151e2b3c47a82f311e22bf619b8ae285e723d41e58101033605f4094804711ca008400f800111c20bdc179890f07c60fa4479813104aa1f0c3e288ed0eda1dc416987cb0f361fdc0d8806d0f0a179c4698afb8e9a1a3c483427f869a1c0212ac34305720e8c211836f05c6095413f81d7047d2b3e487817d008e000447083d307b204c406f87c511861eca547c1990796040c08080c912122b3c47a8a8f11e22bc61068aef86660c42547c17d05e624243738021003e2a3c47a83cb033604a419f8af10c222bea567c103020203245678aee95f7243c1f188f307462944213871f0ec12be6267848895ef1cbc57ac8b515e723244634af1808e239400081b10f961db43e1813107c6243a577c3cb0042007c20386f5116a1dec3fc82cd11da2a744788ae7856e0cb41864a9d87b2243a0ccc8fb153a2424573819895db15b4575c75f0dfd2b9e5738903035623d4574c34d15c52b9e2b68ab90dfe23b43ac86e112192b5e55587f6833323ec54e8909033204040648ad715cb2a6c4784ae38ad21c1254dc33b041a0c3c54d8463147d2b8615582d295af2b5c56fc6eb121d2b761a1870095b7140c2a44ad795ae23b456cc56915712b5e010801f05520b4c17d8a570fed2afe38e859a953b23ec0cc8103020205f406480470002238455f88f101be1ecc3b887c502622b2c54e4ad58bbe1d420fdc503035607ec4814ad38bb2151a568c2b706560c3254ec20d158223b41558a9d159f1b8c4874a9d8042007c1068a9c9597239c00d86df0dba23b448682b7065a07cc17183bf0782017422886810c9d2afe3738abf054e1af415482b111da23cc56588f5067e0e8c566c1f305c52b2e0d589030dea2b1e459878511a6140c5634abf8dce0bec3ff878511662afa563c90f03f71d442ec81fa957f2b1c37d41ff8d0e194a0fdc5670a8d0666081810102fa03240fb819901aa23c40fd81ff157e242419d830f057e2ad655a88f2957f1b2c35f86b711e207dc010801f153b2b04547c8ed06bb2a2c16941fb91e207dc0238003000223841e5827903f61f7c3b887c502620d741ac8311067624243728021158223b436f8a4f15171fe4100c77b116a1bd20ffc0c90202066406a88f103ee008400f81ff12120cec543830f11da0afc4798abf059a1fdc3c2865311a61a1c54e890e83ff03240be81010206066406a88f103fe1af437281f7008e239400088e1158223b415588f302622a3c3e284b5121e1dc43cd86f500da22cc13d878511a62a720ffc1010206066406a86e511e207dc0be80c9008e2394010801f000600044708ac111da1b7c16987f70f0a202443181ff0fba1f7c3b687710f961f14098813309ee2a2c2f585db040206c413a837d06c12afe1c2837d121a23d43f1c75b0e011ede37281ab12061d442ec85ed11fe16dc2cd419982fa000c00088e10f6e1f8c47d81010252032417c82f5158e242455f81f703312b265588902958f23e432d8906955f0eec02e47e382fa000c00088e1155e1ede06f87b70eea1f8c0ff4ac5916a23243fc82d295830adc196830e955f23ec0fb8103020204a406482f905ea2abc5608908958724342b4875b0e052b060cc8abf9562240c0d588f5069a2af63808abb8eb62a7a0ccc19b01ee239c471801b156e23d41a6803f04520a8447388e30e0a1c0432b841908ca14f40cc808095730d1c3824ab78356240c2b687050dfe194c1a387590d0e23b4486890f0e9e1b841c78a76956b1c544874ab3921e1c444824ab18a06159c2a385fb121e1c4c47f4aaf83ee23e4011801d0cae114c23888490efe22ec37d4aad91662aae46a88d295531b7c47681f3067e089a553c6b1154b22dc45c88a29547212445388ba95431d6454fc90f0e12243254ec6e90e9d2a6e471801b15330b0c16080188403239400188e100da08043ce87e191621f8254bc75b152b0cdc38042d78ad21bfa166c2cd0d7a0b5a549c1310e3604ca547c2bf151e0c4a548c8e711c60cdc18883f907ee0202547c8e711c60ff41fd808090971e044254a8d90ce22e446c483f916220fa544c32b15112a2e29984530cad29ae53587f895130ee42164a87856e0cc41874a858dbe1bda541c049008e000c0008131046a1f2444d87ec95030aac1c282ce94ff05bc256805c94fb114428f82e9076e29ee1da805c94df12945374a798a0615a42a34a778552234c46c87850efa1fdc412880305a2103c07c82fc94eb09b411a4a7189ae29c2539c6e30e9d224646a889094e30a440404a4b8dc2292a537c4a70e7d29b6282859a94d7232445a4a6983c2193a533c0d505f929962e2805c94c70b14163801894c31e6c52fc04f14bb1dc43c7476b8ed6002a52dc00b009e1dac460878c94b322cc52bc8d50ffd2956341805c94a71c445074a5185720e8c1b94a4f8dbe0b3a526c6eb07c61d3a525c38f0e5929262438446948f1e6c0364a458efa232a37dc6fb0d6a1be2521c2070cad29060748548947f083432b4a3d83ce0b9a51dc7390c8d28e619289aa946f0314061805d1282252418e8950946b28d44fb855d13c928d62a9855713d128ce4d68557135d28c651789ab064a2642517c31b063e2652516c027014a057c0a1806f00b9) (ReplayFast.packedGroup 6 0x6640be80c904aa0bd456780031685159659d8908800723c447d8adf063a011c0008b3b12122cc4486856502621f243ba87ed121e0c7459d8909166224342b28049000629e42ec875111a6235c46c87850ef61df441288931006104417d8a750d9e241448386730d12199a2b2c2b106fe0bec20782f98ffe235441242f591f609542a788f1033205f406482f905ea2a0c2b28b4090df1df445b456591f6243c5a68909167a2d340948b47121a23c418e8405008e239400088e1081e1044597837b071e0dfc13788db11da23cc098877f05721f0c3e288570eda1dc4437879b00da12d447d8909121e153c53c85030bb2065c2a4840108a60a241bb872111fe182c482861108f61a4c2b2890709be13125a6cb47080a2d2e3778762969323043e14b4796762cc44844a8395062d0a5a2c8b7117220a25a1c54f16832cec37f8908967f153c37f4a838a9e0c744878b3b12122cc44868a83167b20943c288d316792a0e094804711ca0004470840f08220dec1c7837f04de23b4479813115060ae43e283730ee21b54390879b0a8e23fc482806d0bb21a4c23d875111ae1dec43988930cde19ac36687290b112cc63ac8b309677158c47c4b3192061a8e2af88f884ab23c418e819902fa032400f801d021e1ee43de87c10f0a1df43c087ff11a620a445e8b310d46095459d890c967b1d442ec8a7896770f2c02388e500022384207841106fe04c43e287710f36243c37587510e9e09cc261806c96731b9c59a4255879610144788129121e1bac12a82fb12120a9c15482b111da23cc38f83af06ee29e4144819708011a8e1e587bd0efa20a43dc878511a605f417c86a3121a2cbe1e58b2e96671d44261874e96631f043c088bd0f721e1446987ff01922cc4599890d121e1bac1ec8751166a176459bca7912112cd636e86f4966704a448786eb07b20bec15382a9056223b447983af16052cc60be82f905ea1a8c48687bd0efa20a43dc878511a62cbe02388e500022384207841106fe09bc09887c50ee21e6c487890500da1a4c3a746a38f821e0445e87bd0efa20a43dc878511a6011c472800111c21a8c487825512121bfc2b6890308221d443a7826f0986177c595c06d02661e6c593c8c30f89095620882550e9d1a8e208826f0d46243a586c6df0de91a8e02388e5000223843a8874f098601b43cd87710f8a04cc2ef89030eb2242412ac9070d461bea10bc65b11f106660be812901920404081819901aa23c412a88f5042e2a7e54f83f115692a7e54f8707156a2c2e15f83a906e52a4e02380011525085e47a88f10336239c4718b0b1206085c1e583f707f2243c04086e90bc60d5c4848337152e24343a888d30f0a1fdc3808415866e0fc44798415161a1b8447682b715992c360108a81103b23b43dbc20d150d0d5e2f186e911ce238c00d875111a623643c2877d1166219c58b86bb0dbe1b7429988ed121a114c1dc82b706560b9417180bf018a07d40f6801900ba141c2278483088d085e47a88f10042007c10b8909066e21dc18688ed054e0afc47987e3121a1b841c282d306131fec3be88cb1619085e47888f51206085c48686dd0dca1bd4459878511a6011c000830902621f143b8881d121e178c3a8874d04fa0fb2184c90d0dba1eda10bc3570dbe23b41dc82b70656108c171821706110d5e372804711ca008400f800111c21bd44878907116622d42f187850ef6234c3fc87510e9a09f4347806d0f362b443b888ed0f8a0b4c166835702612c2e47a88f10336011c47280010c2206c43e5876d0f8604c409984f71616243c2f68b2b121e1ba41e58b27121a1b7437a8aad0ea12c9e0cd8b270dbe2cbc4764b278336243c37483cb0042007c5938b2f8eba0ee415b832b085a0b8c10b830e961723d44788b0b16572424561c75f15852c2e5858b2b12192cb629984c10e992cae36e88f511e21ede0108ad111da1edc5404b298d1e1d32585c8f511e2008400f875d165223b436f82ab16152ca61dc832b084d2c9e47682ab05a61fdc3c2886311a614cc3ab8453164b1a1c328425595660952591c709121d2c2e16987b78ff21dec45a8b1684ab06ac481819901aa23c4081810101921edc1e5840716160952590c3af06e509561e58255162e24244878b1f87a623cc58ec33b16370afc1864b178dca1bd212ac3cb0042007c45a877b0ff20b3412a47b78356240c0cc80d511e21edc5658909162e2b0a58cc3310e052c5e3ac890d0dc22c4a58ac3310e092c06170864e8f6f06ac481819901aa23c408087b712122c044868903120e243c3748b1116272c4c4764b118042007c1c782cd0fee1fe458887fa96270cc42b9870496231e143bd877d11a6209c465874f081a1a843964b0f86621c023dbc7b7121d2c3639689070ce62412585cacb121221dc47686e1121a2c263ac8b078ae61bfa582c5230daa1cfa581c71f06e52c063ac8ac3867615cc3814877856e0cc418647b783321ba40d58103020205f4094804b008e000437a88b3116a1e143bd88d3118e1d442f688ff026614143e187b70eda1c8438e887711e624342d98a8f86fe1cba179c33b0619095657388ec83332acc47d819b025203240cc83cb05e62c044848acf11ea243c12a88f307c623c419b8ad111da1b84561425591ce006c12a88ed0dc224343ad871f07522a3a580c2f30332)) (q (ReplayFast.packedGroup 6 0x15cc48142f3803e007408787b90f0a21c458788ed15fe0bcc1bd837d121a23cc38f87430b4615cc2e0890311fe13dc2ed858a84ab23c412a89030ebe1d6447a890d120e243c3748b130dc22c441e58b1e85e70e3c57f425591e20bcc37e8255035623d43ad8b1b121a243c48388f30dd2178c1ad88ed15a20f2c5a188d30f0a1fdc20a4255803e007408787b90f0a234c18488f50eb62c6c486890f120e23cc37485e316860d6c12a4309803a007c08787b90f0a234c1848877061a23b415f8aff06fa23ca184c3cb169d0bce47882f303560c221adc0210dc22a043fb878511a60662179c8f105e60c2647a83370e090bce00e801f021e1ee43c288d311e22c544768aff06fa23cc15f890f0dd2178c3a883cb05e5037e00180c911f6037c184835a86bf142c597435b8ad21bfc38386cb0d6e2aec47a835b1542240a1adc8e30042007c00e801b0356043c3dd87bd0ef61df43fc888705a623b4281856914f215242ec86230b46148c292843f017e00641acc2bb0db5037e47d80df061315a410a425591da0f2c43b4215862a1c1206fc8fb0ad21bfc47d856911f6000c06480df11ea241c487875b121a1d7c48188e711c6008c00e850314f215242ec845309aa23e4274846f1086211c3c2877d11a6221c31085a711fe1814040825511e20854548425595be06660cc874c81bf243c06f83cb01920f4c1ec88f3163a23c206fc8fb0006032406f88f50ebe240c48789070ad223e42748023003a140c53c85490bb2114c23788430f0a234c3a981998d12241206fc8fb0ad2037c487410589d211d206fc8fb0006032447388e3003e00742818a790a92176426a80df021e06ac481860101022b94375820b156d037e010801f0f721eec3c2877b11a61fe43a886b50d8a1bac169825511e1000e54d80c911f60c242b288fb15b2000c478854f00930cec3824003967e041454e890f15be000c47686a312061d6448689070dc22c42001c54f15710006064801f003a04a40be819900061adc00080d511e22a7c47a80df00922424194810f0f821e0445e8b16809304a454f88f515261f0c3b68815103a04a454f88f50d961adc02480470042007c00e810f0f761ef43bd877d0ff220a416988ed10ee0f2c207835b16460e8206fca9b000305f40018a930f8a1dc43d986bf0d6e066400f801d0002238406f835906be2424190810f0e4f1f043c088bd0de90d7e1ac817d00062a4c3e287710f66238400080df11f61f0c3b688150e0e1b2c35b819902520324010801f003a1fb408787270f760f2c1af877b11e61fe416988ed14a22b3c47a47ed862a0c7455e88f48e4f1b2c35b801f003a043c3dd877b0ff215a453c8ab10bb2240c39388f515761fb2393c6cb00421adc00f87bb0ef61fe416987bd0efa221c4148049008e103c311835b0e4e0e82564c5e70ea90d66064800311f60c2647c855f1591000e0cc80c9000603544788a9b0612242459e835911ea007400f810f0f761dec3fc8333158223b45708b1b11e50d6600f801d0652043c3e08781117a1b945a043098332000c54d80d511e2032459583cb10ee23b41ac88f5066e2c6c18688f3054e1c04010801f0eb62434370838506120b52522ca450ff50d661e5812906462bfc1bd8359071e23cc48682bf16052cae48780c902fa066400180d511e22a6c5958b3b16a70c543804b3b8dd22cec47a875f1206241c2f1875111a61e14441862709d223e259dcb2b103b0c8c40e4b2b921e007400f810f0f721e1446987bd0efa20a459d8b2b152b2a5447a4b1b87e22c6a5a8c20d0ca52cae00e801f021e1ee43c288d30f7a1df44148b2b08212cee59d88f50ebe240c5a7c90f1687178c3748750967710444878b2b808e239400088e10dd21d443a785f50bda09cc5954a9b8ab223e2001c1990192000c54d8b3b167a007c00e810f0f821e0445e8b43121d2b86010801f0dbe2b825a6c54d08a62d1e23788f896871b8c5a0cacb0de92cf619388ed158308345604b3b96762a6a59bc74d16632aac4414aff8042007c00e810f059a2a0c3dd4a9b9212000c47d80c915350a36146808085ef1df444342f18d1e1a440364255962a23b2001c8fb033205f4094801f003a23c400188f505e20bbc17b825505ae242459d810f0f821e0445e890f07960f8c47986f50dbe1b744768aff12192bee2f38627097312e43a64ad991ea23e42af8ad895530d0c38147ed8042007c1698703068623b212ac3cb0252007c00e87ed1212095408787c10f0222f437a8b350dbe24344768aff121e0f8c4794a8391921fe23f6c04711ca007c00e800111c21d7c481890f07d20f8c09887c50ee21e6c03685e715f6234c3c287b904aa043a178c19901ee007c00e87ed15be2a0c1788b43021e1f043c088bd05ae24240fb88e711c6006c01f8aa90de92cbe2fd854695b32bb44814a838fda06640648a8315b20c54190870112112b6617a890e95072d0c3f6c19902fa007c00e8adf0fda0bc412a810f0f721f043c2878111a622f45418903121e011c472800111c21d443a785e70bbe09ec5954a838eba1d7c4868b3912111fb60cc80c904aa1fb44874a75917a1ffe44687c08fdb0bd418c832111da2b6448442f5803e007408787b90f821e143c087ff11a622f417d87510d7a176437a8b3684ab23e42af856312061d7c484400391f6) (ReplayFast.packedGroup 6 0x19cc4b24b2b965e25c45a7896d0dba2cf42ec85a3165625825a7c56900912d365608964967b2cbc4ba86e30dd625b44a48569167a2d1e31586fe9683188c3978b3f95e6221259ec6ff0e0a0cdc3b34b3b811e0234074833d02492cbe039806f0b82172c3054b2b92aa2c8e2ae865b163e0bdc3784b1f89d215743104b1d85520b3a589c0bf05d12c46047808d062a0c7c1948949128203a42b581248eff03a43bf4b0383e608aa560c71115812bfe274862095cf0f641788ae585f62b8646c88039172200a56fc0e9066a049256dc08f011a0c54193894101d20492544c091011e2a2256cc86b111a201217bc2f7116d2b3e37680d50a692b2e048808d158f0cec3f64ac18d121d3255ec5c10b2d2aee1a387008edb0244046831506421db255bc1ab05e52ad624485a0905f1c7c38e894d12ba0f4c56a47838f0620ba559c5e30e992ac627486aa955f13a43594aa1812202341068220953f084c0ef4a9d89f21daa54dc3cd05f92a5615d82bd00312a4e38f83709523002c3ef876f91861dba530ca6100d929f615482fc94cb19bc333849308fd29461a3822a91cb02cc16848e386fa103a440c32505560df4527478d8f1a013a43bc31b129121c64ba88678d1225a23b6c229041a25223b5c76d0ed5217e1c7872e909b08bc119858b0b1204ac097847d08f2296a424c3d30ea5207e460884c903b1c2439788c50f0a234c5264809815203c23fcc3330fdb083411447c5877a2aba3e1c4ab0952191a3e0c33306151eee2e786810e7d1ede0de85d10c711ece1de87428f4715a450047818e3a28a42ef8a088b8f171c532477f8ad62b6a3bec1bf018615d409147798e260bc23bac8d910de1bc23b8c8a710910d7636f8021003e1b9c154835c8e4f084c18746f988a61962351c1f50c91186e1f18b4289db1cec32444b98e56120e55588c4882b0d4438044078aee0e861a8870486cb191c39c852286af19c435742f592120bd4000801b11d50c262f182f085eb00041a888ea85e31bac1ec875084032a3429941fb9172219a06fc8d510c5006e2bb8704800b15c438240018192037c484800501aa23c459e8ab30001000e03683ed0f3e226c40f4001800a035447880df1212000c0648001121e23d447388e3003607ec36f86dd11da243415b8ad106560ee41e583f707f20c3c17282e30102031405f81d503ea0d5c00c805d1206113434085d3090613bc25941fb91ea1b9437a88b50ef61fe40fd82f111d907ee47a82b706560666106830e8003001406a88f101be2424565890f01be242400286e50006008400f801d0dea22cc45a88bd0f0a1dec3c088d30ff21f04087800105a60b3457082a7080e0e3c4798751121a17b438f88ff008f141436d40018006037c48480050dca1bd445a877b118e22cc3c288d3101203544788001019223b415b8ae707961d443a785ed11fe141436d871d0e422434479890506fe1cb432f8364800b037c48480c9000a011c18a8321065223c447a8b1b1569011e00280c90006037c48486bf0d6e1bd447d88bb0efe2ac40238902800b243c064800301be242447d8005033223c40fd88f5064e1b7c37182010ff20bc657088f3042f0ccc58d41fb921e0c9c36f8021003e007437186f5116a22f43bd87810ff21f04166810f080e06ac56389028333037c48483270dbe008400f82a905a61fe43bd88b50006037c48486e70de9001600288f111da04160648ac0809712dc25c400591da23ec06f890900060324473801b033207ec47a80050dba243428183b900961a0c340805d0baa03143a185250a521b5c3228a7c8097239c00d87470e82174c2ea86d700ba07d4327852105d10016002890e808f2124082400591da066400e801f01be2424190800311f61b9c06480d103f623d4393810f0336012c02388e50046001447086f5116622ec3c2877f11a6212410b874f0ea2130c1d081b10f961f443b687750f3220ec42f82f108ba13b45a3421787960f8c47983a3067e109a0fdc8fb042e243448785030dce008c00e83d905ea066c0d581fb1206234c2b385cb0f0a23e42a4863f10860c2217ac3210dce0bd210bc217121d0c2622984db08dd085e00e801f06422ce445e87810f82043c0d589030dce23ec1ec8ac68333037c48488fb0006032418488f5082a24343ae890f1206241c19086e70332085c37c4199803e007445988bb117a1e143bf878111a621243e0810f0742066220ac415121d0416483810511f115961508422820b008c00e865b020912fe15c83a305c5105600e801f01be24241908003167222f43c087c1021e22ec3bf884911661e1446986e701a2011c472802311c210540d887cb120e1db43cc82f114e61d341f4806d097e12dc5a342f191ca2384178441581be1c9430887608743008c00e85d90c36177c47f850b16990c2606f890906421b9c47d800301920c24487890711f20f6432d86fb11661e1446981fa8613037c48483210dce000c064890f05eb007400f810f0f721e1446983d905ea1d3c0ffc1f703fd0956440810180da1de43d140df9566032406f80d511e20954001810106122d4a1adc38506c50c2618a8021003e1edc476832311ea1d7c3ad8b1b12062434487890711e61b842f182ab070a0b543fc877b11f22214179c4e90c4d095606f80d511e20324000800304aa1bfc54a82f30356))) (q (q (ReplayFast.packedGroup 6 0x156429b4bc387fa29c25e0ca6b149d174e2ea85d300b92efe2e785d100b92ef602c805b07852eee39089d0805700ac3264bb985622ede1e682fa915b22b43694bb583d21922146c03905192ece15582a913512ec628185690a491e664608798975f11042444bab804e00ac2944b9785560b3a58cc2a914cd2ace3848ab2952b1c24395486791d2245454a47bd8f7a219c37f4a63857e1b6a433c9650f7a2e041ff85950b4616dc382896112e225a4339870b12ea1d9c37485e306862b044a288d70dc22e5a3dec05500a62e04342851b0c8d0ffe2ca85c107fd1dee45c87bc87ff0ffc3bd896d0ad225621ffc3ff129225c44ac85950a161004037805100e601542d18547163225144338bab0152298c0a182c90b42005c2444a638b2a10044ac850b0a8a23a448a846314c52eb61ec8afc9757168c2ca897107fe25244ac850b1632251436d88678e4225944a68975070a1b84433881c96331dec55c896c95fb0aa45c8831717290ffe2ca85b712b21dec4b685950a1610042d1856914f215140768afd12ea15a44b883ff0dc225143b38b1887ff25c42b48b3b128225844a881ab12a2142c038806f11d224542318a9900321b6c1098721129a0ffc42f837f07a60c2c463831511922dba423c8b9108d2ea62db8594972b232c40182fc8ef71dec4ac48079062201a3bdc9690b2a168c3bd854f0b8225c44aa86dd12ca2e5457a4ba18e221d3a56dc06f00a202ac0a14a9991d2245454c4aa1802a118c078854c8ef72e8420085950a16151c074894101da15145c089710dba164c47489150b46118c4aa80190ac62a843bd86fa95430c5456d894503ce2a825d0cb8112e21b742c985a312921b9c5d08b5b0de52e8636e877a973323a448a8a950db52e5e4648b96970317042ca4b738e261bc45b1caad0e9920ae5c9882a95ff154457f48d390de1bea445c2070ca516564ba888b1702014402a85d712ba25c45cc8ba10802168c469896d0126023c31e89710b2a2d8c4a245958dba2dcc46588b9116e16545ad8adb12912dce5b9896896c702440468763067e2c0a469c093011e18f43af8a7912a22d8c4694ba787960c2a469c96916e625a438688d3129201c40398705060e2e9634d865291a7231446a88d307b21d3c5d1c68912c92e864ba86e3173f1bac4b68acb12912e762b186fa973325645cc8b9b8dd225d25ccc97512ba25642f6896917322d5c4624b998802024c445808f00a201545c085d70c7a25a44b8895d12b213dc2f68b990b462dca5ccc6bd0dba1b844b689450ebe0d244a8894112aa15645c28b1512912e5e463872a97230e3c370872e970325545c88b970e7a25742d18b810b9625825c0c9750e2625b4308855d0bbe2e043b44b97972225b4445895d0802024c04785a30c7a25845ca896912aa196c27489750bbe2c8c36f8b970c9207cc4a24b978ce225943448b6115812e5637189749727229c4524b919722222c38286ff0e72086632982190c912e4603880730d352e3e0f0864896f3140c2a2488b91162de45c6c56712b12e2e0f9864c97130f4c3a74b7991162de42b9896c970f08043a64b8581aa0c7456783d917072b6417e479d8f3a01b25bcc88b16f2153c2d185cb12e22554372896912ca2bd632d8b7115ea1bc2544c32906420c9c4a88949151225125bcc6dd0b9625c2445c88b12b92d9e2348620911725842a785a316ce25b42b4895512b225d437485db12d213a4310888b111a23745a64b6792ea25842d185df12aa2de4445888d11ba1b8c2ef8b6697031b8c048808f12d2196c58f8887111622e444688b711ba1bec3a883150796108a5bfc1f305d12c361938b0c96fb0bdc37d4b7b8cb625a25bccb1f12d12dde446888a96eb01bc48a80c3017e03c23bdc8b50ef6231c5b9c96516e31c2c339872a96df209c2074ab5802a050455a4b6d889e191a5a3c573168d0d26047808d069215dc5ac4b6b89ee2b3a5b4c6c90a692d960d58acf0f0a188a59ec6710c912cbe38783850e5d2a3e2ab895490bf1c3c547478581be220a200c40100e601bc30685b70c1d10062008b650f0a1c044b6478590be252459e8b2f12e225d42ec8b5b0f092d962008b3d165e25c44ba85d9062a0b5c4b6878596ca1e144698b67969a25a25b2c6dd1166165637989690b27196c4aa441f80de245408a80a301e1100642f8b2f12e217642d1807300de18ac30585950b26107c4b6856908022d8e3708ab912892d863558b5f91a6235444f440192e210045aec34d0e0910064a489750e1201c4037895108020bc44698785118a1cbc1bd838f06fe25144a6876585720dca20fc07300de18ac30585930b2a258442f8949167a2cbc4b889750bb21bbc3b28b5b16ba105c20f8b5f0e1201c402988b30f0a234c3a883e3129a0dcc1ba82c5047d2d7642f894916b62cbc4b886dd167a25d42ec85a316ba2d7e59a855d12a92d763848091011e22cc45a87850ef6234c46387510e5e0f2c1bd842296b7023c046831506360c844a289410ad62d66061812690bf217c4b44b5589061cba595c4830e99217e5978971169e25b44ba8b3d0bb2168c595862b16aa217c199895090bf217c5abc78511a62d3242fc6dd0e12231442f832d12892d5636e87090122023c5aa88c5118e1e143bd88d3116a1d441e5842b12a22554588865b0de52d5636e872b16a7) (ReplayFast.packedGroup 6 0x10c6218845a98a7140c2b58c5181d2151a627c64109fa2152626c56b0a452d8e5b186f298971694271c4e30c4131264e983371359311e50c84e913d53116546874c98872d0c6118c418f06237a61fc3e305f930f618b82d09877235c3a64c3989ae119a61bc507089e111a61ac3e707ca298252dc12f14b530c62bb8c30986713a4239495d8116021c313485992ba0044006800f10b130c61a78702964f2c9c09847b58f6a1e72617c85511ad30b60d68be98eee1f42593cb27148d2f5e27b853497a31c5438989c496431c540154aa195422c2c50185ed13ed2c2e2ef85e313e92a8650b8a010bb628323c0c781142523be15882fa805723bc0154a379426169c504493d879a0dfc206493789ce1384530492d818a0edc172492981aa14e2491ca170b4e283248dc07300de182a48ac4510c9d2446145828f03bd242e5e886f0920300ec01b854891fb283c2d38a0491ef0f4c1f189aa91df1d444648bd691d323244db8ac113692356039806f0c1900ae4df82f1135100a6014802a91931bac1f187508c1301ec30646078c1201f430348c38e1e1c244e848ab9156230c2ae85631309230e4f4856112fd22ae509898b0abe27ba453c8ab114d0526060852502e214240a448c1930603544d848ab915627dc2ad89849173149c0b6852291630af428486da915f03b418648ad8e1a1c3c4e248ab8aa615844c048a7942627f42aa898a914b00ec01c86588a6314c417f489b8c4a2294359488d8a1a2a8243fc721146d21e636e8c28803323f400c487591ee21d2439c90b10e521ae488886a90c323bc430485992022162411c71f164102061f88b0a806b23a44114025804a00d201ec085005a00f2008c0110101003e0078080801b003404040199252006243ac923003121ce49b801890d724f400c48619236006242cc92d0031208e48a801880ef01dc00c407580ea006201dc03b003100e601c801880f301e400c4037806e0062027c823009d01b643f806c801721fc00547d390fe1f4a3d8c87f0f611e4e44d87928eef226c3bb477391621dca3ecc8b10fb11ed645887b48f5b22c43d6478b91621e2a42bc8c310f1213e461884e8fd3230c3f447d791861f5a40dc8c110351f9e46087e68fbb23043ee46d391721b4a3cfc8b90f3d215646488ac814323240504831919221ca405c8c910151e9e46a87a68f4323543d048139062204a3d2c88d0f491e5e446879690a7223443a47a9911a21aa262c8a709891b4e45786d28f4f22ac369450190c21402262c85709891e9642c84c48f432154262449f90a6127a050c7a501411e7e3d380a08f2f1ea4050406d8f4201b23c9c79f00d9013e3cb804e8f231e4402747778f26013a005c77700151dce3b9800a97c31ba45f4484d8e3221325c2c6e917c129de18c8a7696e71bb45c24af58dba2bd2573c6eb15cd20be383882e95f71b8c57d48638dd2218a55ac6e316e52a860088aa0946f144c55a4027804e28da604c6e1181130363758c0c97931bac5e44c2b8dc2304a5e2c6ed17892ace3748ab290931c54424461b8e2a186a614c6e30de52f3e38f8742978700ec5e14b3985822f3a597c6e1165d2c8615c8b208f6f1d743db435d86360d72585c71f16152a0618f8b38949b1b8454040dd805e037214ec089053906b604381ac8363021c0d841af810e06ba05ac01f0169117638a8a4c8537022414d41e38042078a0fec03103f9116e019845c889700cc22d40238046112a275c08b09d500f600e803c96771c2452548098e1229ca25fc33f097d15c62b88b3a89e700dc40444678076119a278c09309e5070604984f0818f009c063403f811e070201ac035007d29c601d8a7081e300dc07840f3806e03ca07ac03701e90a9604882a48387023c0e14baf89462eba5ddcbbb1419309e2ad8ace984b0afc5ed4c2383560c8c2074c2196be1d3a60fc1b9085930765568b1698372cc43134897914e225a463c8c70de9303e0f8822a91270b3c3fdc8b90ff5080627b82008f372324449478f8e12304c349806d0f36230c3c78c0f0cf619e402748c7918e22d260cc19106e51e663cc806c982f097411f4c1588e611d4218844a982716c4608c3970e5d303e396872b072e0e542d7804e84f709f413d82fa981b0fac605c5e90ea13026059839705a1301e0ac82d08f2b013c43f8794980b17b4601c4f70a6530063858bff8ce61cb25fec2930455229645288a711112fee15486ed01aa0c6417f8ad90a712fe6579886497bb2f743554bf79582120c5b84bf58b5e1caa5f9c7090e591dbe3b7800a94bb0a6c0278a5d0fe520de458883697e309c413782fa97df02bc1684bed8da22b3a41ac8c310692fa6343874b17d12fae229853897d31be429c4be788a619425f2cb5f0d592f8e38685a70e55231e46488c70e592f8643186f097bf1b542a34b738bbe2dca25fc1f3097d2da628586da8387061c0ae81c294eb29d408648b786f61cb2431c8b311aa218c45b88b911b22da43a64bdd8e5a2bcc450483b918220ea5edc20d06152f6615883e306c52f5e1e989aa97ab2f5437586ed14012f564d786e913792f4e4d486ed13852f4637286e7135d2f3e1098312979b14142e0874314da165c134816114de01725c1c6bd0d761ad406a8b8317892f2e46588870b621cbc0a9862297930fac2fb8750978f2d845264bc581aa)) (q (ReplayFast.packedGroup 6 0x15a42914d73896205bc02e44ff89fa13fa6b8c3b10e812c9e2c8858902fe053c5934d6f8e861d1c36a86d70a5219141744b45870a0e541f6881b0f19186627186210c4613740a98a608c271b7430c872f0c2e184c2078b451669186646588d110de1e0c37a8619081d35b63a78b3302f609cc5234bb793c2273c5db89ba828b02fc06281449a1714146858a6c9ad70aa418b82fa99f31ae467c4d0585322982014c0291a0929ee0148a7a9a0f00a46834cd180523342675c02919d529560148a5494ff00a453f4c71805231c243ec02910f901d60148074806f00a401b4079805201e201cc029007124060148900807700a401d48a5805222922e9c0290ba52efe0148bbe8f8b00a43e245c78052171a02ec02900b9333e66788ba9ad31c4c2f6874c9acf05840a146f790aa22d437b4d658e3e100a5e0c31b0dce0aa45e086f299eb12dc67a4077805201dc03c869b1149358e2f186209ac30ccc6afc3f11849042606a81089abb06340794d5b8bda2b02637cc6f0a89356627b85ed0a69355e38985ed0ea1355627b85db0a6905ee0bc817b0ea10a0e14182a49aa70cd40748b1a9aa303a42b7835e9a9f2bcc4134d4d8e1e1cb268ec6df1a39352e0db863684f309e46a541cf839e071c1674d4b84de10326a4c3af05d1351e06a83009a8b13a43584a91952207f2124c38b059e09242064c7f8ad631fa6a1c7911a831f640f14d3f8fc207f269ec38f08190f5e37682a9062e0f5c06d82fc9a7717d422b85329a731c7c3a248e3862e0f344714d378d122e8269ac75116660952522c6e1148a1cb2349c6930f3134ce37583eb05fa060c3a84cb7872a32da698c6eb07d6034417e4d2f8b8234b628285289a531d746944d2b873e1ddc40b4d298b961d0a693c57315d5349606d853487331ddc40b83989a470ee41744bcd87a22f32690c71507ce302a564c68f1591347e2ed8afe970f17d45c34d1d870a231a68dc20907ee0c4268cc3e904f629ca68bc3d905f52e2638a8b889a2b1c245c84d13832e06441ba4d11844e08ac14082a495531d7c2b98aa89a1f1bb45334d0d8eb609fa685c4d10b3d32c6658840e998b159c6624d0981860b92683c3bf07820172682c3b10766174c02e84af0e7d340e27b86d29a0303544c7425b86e6096c1bc4cff8d562a943794cfd84ea073411a4cfb83e619225cac3d905522e5459d41a5872606942094cf98d9e0b3a0c5c18b007d33de0c680f099eb06145234cf385fa09e417f4cf189f2115429b4cef841a0cec1134ced81620abc1684a7f8a4a29fc2934a7b925a29ea675c00f002200da674c5630ab227f2673c08b010a11d44a94ce58146031a671c5cb0b6e282a670ca6b05a1337e0e48245046d2e1e3478457170d33760e581e2967b078459e4c318ebe30c262bc1bf18ad336e2d585ad1869315e19a8c5699b306fc31c4cd78eb21bfa2fcc5050b6e149212ac2550bf1335622184cf08cd334e31c863f09960702668c6010bfe21f2667cb930d55333604580890d61332e38a83e519931a443a74a558d02295231ec1650c7d100631e808f0126100431f4cc78b963316281852495bf06fc2b78ade8c7b023c049863c998731043a84cc18fa206c265fccb919761e3465ec5af0cfa1caa65dc5b107121cba0d0c4e90abe316427186270b62068241bc023106e1e4265cc387196f19fc3964cb5991a14a2641c3d3190532ce59f862499631e0c4474caf8c821dca654c455195132462b5852483a714142e08524835f32440d7401d83a60072656c7fb05a1291652282d09957140c2828aa0995313e42994c9b94f22ec40518c9a994f157c236443d887a120249bc08b126d10ee21d844a90eb0b0c1608874994b0f4c3a841a183422982651c5d914d9326e2b485051762148c64680c7087e166402c8af8992b32542cb4be98b52326a273c6230c4205dc0d684e717d132861e98c2386fa308a64fc55109d22bfc0aa8626993b139433a86aa993704ac2c54c9983ee1be264bcc8d0b3d32560c8859e992706b4648c7930fa1323e31384970c4532360af80a5018d10c6239843108e930ce019802d18662492644cc89191a125c52f4c8d8e96322435588e5893a297a1c1c2ab07062392645c3870e5a091c1b04c8987ce0f945234c3f856230fa643c0bd02e132161bf8c838356103a430c945001a004400788609903190c3b54c7f8a06149a597c5a70bbe2cbc241875090f716cc3bb887a90e7003c4394c7d8ac22c321aec35d11e131ee4678b770c45138e2d784e298f3025c27d85348097297c0258a4698ef13743134c75815e2ec2330c5690aee2602025c5e718ce012c2d78c2d0c4d007633082368003007c00e80010215140622785228013001c0048500965b17d45964c678bce319a639c99f0d122682638c71d0e861d0434185c698df114c2364c6d94221a245074c6b9002235c17e875115a703245694c6993c60f344de47b585820b0c43540dd85fa09ec3da80dc98cf012c3104571929225042b8895898cb276c34489dc98c725746168622979b0df40d1840e90fb004400680388927199c249866e8b6b013c43e85b497571c742e087430e7e09a42828bab179a1a0402e816102d6167c2948c6189a22eba62fcc5b06c53176344845c98b7204c46f4c5989d2157c3104c5781d2048a62ac5d9019229e227fc4ff0ee5) (q (ReplayFast.packedGroup 6 0x25842ec85e312b2107e5d885690e0a107c53c4b4b87b235aa56fc951071e2182544c5531aa9244e1d7874491cf0814185487185520bfa34ccd7d0d31138637184e10d1e33fa42bc015018d1de65aa874e8b27093412984128933127424c86288ae3179c63b44018e3e298a1a4c50b14c508563908d848207177c3bc40938d221ac2013c955004e10044b6408382aa103a013c59312e2020c10a894d06fe1c3c5d48093011e15cc31b897512d217641e9834912b235d42818bb108922b2c4a486eb11920ac446c88df0ff6200c4238783004e24f42b882fd081e032408180ff0a92114c23886a908dd009e4a4840500e201bc029807300aa009c18b886086932b2c10a894d010625d41e9808f1752024c2b986370bb2164c4b8870f17361d4446c88030ff601cc037852d0c1e17e4057837f00e22524158834910c21b8461e43499292101402980550692009c53389408b67113c294421592ea10044b68573042a023c5d48093080225b42b986370bb2164c4b8870910ae020c037807311ce21c44ac860f17361414390874d11b2200c2d986da90e3023c5d48093080225b42b986370bb2164c4b8870910ae020c038806f00e62ec405789130e9a236446b87fb15e62a244a48adf10c21b844384adf97522ec42818d750ae6164c0298055017e2dd42a4843f0d0a00d40f68648951325a42b9859312e225943398b3b162a2512489c401173d239e0478ba9012615cc31b85d90b2625c438488e70e9a0bc46cf48e78b2625c4039807100de25041a4886112d2235c5798b53167515c62c9897100e601c40378941069221843708ba912b215c45d882a917dd21c61c782a905a1215e43889648803164c0418405169610023b6c14114d916ce15382bf1511020e2008ba90b2625c4049808f011a25443af897512da25a4371865b0106153c2b185570c6e25044ac85d915be25245ad8b5710f1020e2c98971080225443af896d0dba25d437189691752024c0478d9711662aac04189590ace18dc2ec8b4c87cb16b42d58a5e810710044a8896912ea164c4b8875f12da1b746cb88b31556020c5d18808810710044a889750eda17b42fb85f50ebe25b44b4859312e21b746cb88b3155622ec5c988b515e6196c37187090c22244c041874b07ca239c6cd8a4710ae259457a8673193a1cb40ad85b291cf22cc55588bb172610044a8875f12da25d4371859312e21c244b488e704e22d4c35648e79226020c00143e591762e4c45a8af30b2625c44ba870912d2244c04188e707ca32e43cc8d7b1912056c5a9872c8edb10044a889750ebe25b44b4859312e21b746cb840112ea25a43af896d0dc62d5a200c9690b2625c4049808f175218ec4ba84010ace25642b9896d0dca1b742ba89410bb2153c5ab876c9b4b1d446d1c1810a693686048808d00e201bc0398b35062a1fe4115894903e60c6c4304d9f973615c26cec31f0601341614b8d049b371a441f488089b330e4433f88c6971b0ccc5ed4b2d81be2aac5964b178a260504390859a8edb1db458b4adb81562b6c516c2c5006916ee387837f0e59165625b84c30d55164e049808f0b2a28b43ac896d0b26176431b85bb171936563448b888b7728b43ac896d0b2625d4038806f00e617b42dd885895132524533c3d914cd28b62008a2d12da365454485751281365e371865b0de13656516896d12ea1b8c049808f0b2a18ec2ec84010a9e25a44b28ac111b221bc6ca4d8d88a628fa516c573080116ee04785950126164c2ec86370a9e1d744a889750dc625a42ba89411b2e22cc555871d0a0a165c536807100a60144039805512ca2ebc24487110d1214a400a80170e9e031c6c68a2d047e0f2c15c873b06e1164e3ae895112ea164c1ec8d99129116562dd85949b3301c4039869b16a12c0e19682e28b2725d43ae895112d2024404685931282366c46c886f1b320c541928b031289366e3718b4c9b3336644ac81270a9e36526ccc9550ade196c61486df128a030c66345938eba25443718093011e01c40378073065236644ac83ff0ace18dc2fd88590e261d4446c886f0b262e744aa4d998eba2544371855b1b2e2d5e5ab88b29b2f0ca46cac5930df5364e126840c9a9f2c444a84c2f9a9e103a547c4f7185e355a093ca8f024d3646048808d041a0ce41144b7b87d21a443aa4b5981be2aac69d868f0d921d32431c5070a01049e4aa88630192049c5ac88b315562dea6c4c1f70cad2dee372896512d2365c6ca8ac096b32dec37d4127811e02346c84125824e049405180f490c725544318d9712d1218e3728d9516b214d429c86bb08a6362459288629b131b942968091011e023403786f5062a1db46c982291282005410680f502492d664aa87a9117a2dec372808f011a362437d86df062a1db44a28b591281365e37285a30b2a16dc2e0896112e2178c36e8b229b2b024c04785d90bc618dc4b04d938122023c046806f062a1db44a08125024e028c07a8035042608a26c8c315024a1db44a04d8f94da21626c6c71d00a601543a28a6d145a0ebc6464d8b818614926c4ca8f0de1361e1d78d8585720dc2298c6ed0da214c26c1c2b905c60eb61d583ad00b9360615d8d7f85ce0b8c324864d02d612bc134805c9afb040444e427184e233226bdc72b0e5e19f41c4878c9af30e9c09d81709aef214c46e4d758a06) (ReplayFast.packedGroup 6 0x2b2a58cc6dd1b312c463878cbe94cf0c745334a518dd629424aac31912a922be16188ae95bf009c0af805c80971c2402544e792ba139a565c3971689231e36e88c6958b1c3c64548e98e2a23a254cc6e91659299e3748a6694a30c5c5ca4975810e324a4b8c355164125b63748a5092d31b8c3a649658dd62dea4b0c715194925663758d1692ab1bb458c49518dd234ea4a4c6e1196d251636f8bc092531c3c65d490b8e1e32e246ac71b17d1232638b8c4e914b1bb4494441f8e1e107a43ec6e91aad21de3748d5890b3022c67a482f8e2a23223dec71517b1111638f8d8688170ccc68d43ff8ace331a00ec24700390a360538cf68123029c6ae408f804e0034008800f114901ce013828c80e3003c43e4027804e2552037c3a9179d014e1f188ee80a31c745b44035862e2c72013c027006a25b2013c05112ea009c4b0896909d211144a8855d0cb6014c4b8808f0dba235402ac86f1b2d014e371802712c201c403780730e3a20bc4b2885911b2236c46e86890bbe21bc5c98b770df61ac42058626806b01441ff844f00aa1114013807100de01cc3de8649128a1d9c38e869b0c161944329846703aa242c01a405187fe113c02a844500a6014443b8b810e8a192404886db173207641e182c7006902462818ac4811b0b1436d405592d201544b6865b12ca19c4013896109d211144a8897515961a244ac8b1115bd015603880730d360ffc22780550a06246a02ac05300aa1a144a289750e660ffc22789650e221914222895101220234038806f00e61b6c5cc82a7153221844a48b4d062e2b9c566c1f70449251603880730d360ffc22782d71237119c3284445888a25a44b2891b1a1a25c248dc673011d21de48d897090cf140c36d4445965e25144b683ff00a601544ba84450c8a25a44b286850cb61a241dc8adf089e0c5443382e2888b25b44ba86e3004e258459789450aba0ffc22286dd12e20ee4227886712d2196c43b88d910de1bec18a8acc888b25d4222896896a7177c2d38620888b25b4371802712c215746cb88b3155621dc2228970965f009c4b0896d0aba1b7c48d897512d2365c4598aab12e225d459786e310ef009c4b0896510ee29444ac4b2f804e25842ae867112d22594274865b1b2e1a246674adf804e25842ae867112d213a43558adb954a1bea48dc969088b2d4c047409384e2024a1ffcb8b0c8e25a41ff896d0cb6009c4b084e912ca19c4038806f00e6218436f844511762e4c355868912e9111601389610aba365c4ba43ff888a0ffc6ba8958888b14b456d807315be119c00a844512352b7e03880730d361942565c969004e25844ba86e915952b6e01389610c8e25a427489650ce225b4372865b12ea2b2e3448b6114a12b1603985090a0e119c01a81d50cad29462f18ac0945b14e45468b42929b0adc074832f061d250600980c691ab25d446c802712c21b8c4178b5312e121fe37185e7165121de29683ff12ea009c4b0807100de0144039805512ca2b042ef85d910b21c742858abf0b2e1d1424483a9002a050a1b6c70906110dae38783851489047e061834505cd023e039808f0a0e14242818b56811f25d4384802712c201c40378073023e21dc430887f002a005c047894d0592107c5658d91119625b44a0886f0dc631f2047c975023e01cc038806f10ee218443f844f002a009c4b08955057e252437588d506d60db404788cb14a221bc5a6896d0aba0c6c59a408f80e601c403788610dc20244047805116762a544a885a3084614a41a580c691ab25d408f807300e201bc43b886110fe113c00a86e10dae009c4b08051145a294454a85a30b4e148c2948859018e166c2b588d494a31bac00a8709004e25844aa88cb118a21bc555874d05e21a1c4a8865108c6256448d85511b4225b2516c02712c201c403780730bb2178c2ef83ff1b1d21fe36b8a9915b6252443f894d058e28b243fc6eb0e12009c4b0807100de01cc20f83e3118a2cbc555885916861d441ff8ca290ef219c093c44f1715047e4ba87090122023408f894d024e25b45658949169a232446b8af3083e25140f98a50883f1b841c2872c824f2554013896101220234038806f00e615740938315045608a40f9820d10ee2182093c6e30dba1c244638d1d06f60dfc4a2895103e60cfc171411f804e25844ba89550122023c046807100de01cc43f841f12b21544374891b12da1b74093857b1b22252407a8adf0456047c0f081f3015e218418d82a9158a2cd256fc6dd0e1201c40378073062a0d2c1a28adf118d246e03987bd123614a42278b57806a119c521491b80a2246c2bb851f1716031a48dc0510e0a2ae41a880c6883f25d44aa802712c201c403780730a5a0ffc36d872110b2246c2d38b5712da2b2c20f4b578e12009c5ab896090ff25d4384802712c22554038806f00e621fc29683ff0db61c8442c891b0b4e242c4b68b578dba1574371872b119621bc59a8da11a9d242e5d880a314f121fe00a89750e12009c4b0895500e201bc03989590c1a119c2a886e90bc62d5c43f885909ee242c4b68acb0ca22524343874d11b207ec56784071281242e013896112b2178c37489550aa21c2437786dd024e1cac2bd88cb119e36440fd886f16ee242c5b3853290ff01cc02a887e96af009c4b0807100de01cc2d185a7162e21625a6c7bd004e))))) (q (q (q (ReplayFast.packedGroup 6 0x378615b8de0865f0cbc6ff4e1b870a0dfc4ca4e1980fa063c5d785a09c2f0eb41744e15863e1bca3b6c7210eda11042cb43498e420d22709c1cf19b538464e68ded9436289c5108ded1345383e7048a291bf61bca589c3b5057a2c4a706c9d11456269c705ce03083d38260478deb145131ce63989a69c0f0ed41744e05939a268c1558362800300044754e03943e19cc5124e0185560df41b14441975e110403c4dff856e0b9a6fcc5051bf216626fec95515c21d5a6fdc9bd0636269a6fcc1430a4928e621f8466945f28bc4dc831713bd28be5178a389beb37d46fbc7150e2227226fac9d10e32287a6f9c08f1be628a20a1c0a5028537ce37489fc9bdf37bc6f8c6dd0dc2268a6f7ca270dbe26926f6c673083d37ae04786eb1371377611e81de8b3b37546ee8a2a8b33166436a859c8287057c0a14de9946a27bc4fe85511425326e64d890a86b70aac1ad4de783ba1b6a6f2c71d1bc71f143a24de1876a377e19582e29bbb1c243888a1c9bb70d046844dd9945627fc2f18a149baf28944fd85e314213756384870b143d374e556896c9ba327f42f18a128eeb1dd43a84dcf8e8a1cfc1d487689b9b25544fe4dcb857232325d1c6eb1745372602c805b078d0f861ef83e1148d371e0f9833f05d5371630085ff1b53003c6d444ad895212b431f4d4985420fdc2154a8b85723522373c5051a162ebc2cf46938d260ba2371c6df011e14a429180af0a9e2a2c168408f811e1b9c3714dc389ee176c2a985328dc71b8c4de4dc188922e2a6dfc0190ad6362a6dec56b1b5e030c29284ad0ba633dc6ddc1ef05d536ce105865287df20841f74daf818631fa56dc55d15b62aba52dc12b14b536ae16182c100ed369e160807490d703a419a8310818f149c45c80c68f6b082418841178a52045c29146e58c5e18ac29140e581ca0c422a0c4630075023e37186e51402140c106808f0dc61b9450080ed01de195c2328463169a1ed44358c850ca5023e04786e30dca28042a4854708c61ed410683131b4e194a1fec38f081d023e37186e5140228fc23187b50a8236044d38daf13c608340cc831306720f2c4c7808f13a20ff46118567142d0ff61be83250dc61b1435a86bf1052209c3fd880b11020b441b1836103c202bc094822d015a077c435408f88ca2f0c1fd83fd011d369e6d38daa9b3311941fc83f71b3136be37186e5140236bc07682c31b6536be10686e50dc628046dd8daf0f6936ee51f86e30dca2804232846310d6084c3e083f907ee29c40474db9917a2ddc3134db78c7e36d62ff81c09b670ccc0cc4db187e20dca6d7c4630cad36b609780a09b57065c26c82911b530034008886a9b4f13640cb8291001d368615b8d830656367e1068b2c9b33003c6c84d938fb21e426c8c46308ca003401d42278452089c12f82a49b1f01746c3c4510a45361602c8165038218da6c1c32d056e2f6a6c0c2b7065a32ea6bdc575194a14923eac20d129909d65c589a6848b071c13a82450fa935b61a581bf02452cde59b86249a7b07740ec82248d270af415d886a876f1a5434943b5876e0ed402e4cdb871e09e437082cf04921f560fe87d503c523961c787091052232c46c8d3d081e2cec5c8824d1ada0554472490b8ad22de20c5c63f031618d21f3c7190e2e27121f2c6e30dba1c6c45a88b315e62aac66583e507ce1a3c2f8896887cf0f9c485871b19b61e646bd43e591662aac66588b515e6242c38d8751166617cc3cc8a4707ca35ea6bfc361045a07a40ef4d7d840e077a48ac9110ca5145e28b83bf0782245228bc6d90daa0ba46b9851714aa1d126b9c6d9018a0ba26aec3a7074a01721d9c3b3076201726acc5cb1aaf1d0c39f83b314a9353e35584e913c934ee23c8a60922b017452a89148033140c2838c390a0614242838207003134762838c398ca630e432b4d1b84a6364a013c0271ae5345e0138d829a0f009c6c04029804e00a267bc0271a0d33460138cd094ab009c52a4a7f804e29fa638c02718e12eae0138baa801f009c007400d804e0032008c0270021174e01385d29787009c5e14bbf804e2efa3e2c0270f89171e01385c6804b009c0124a71804e29c202ec02700b933d601385c30b7e01721e2c32f01860f12675c71d1419333e13382e890e7009c0088872998f1b8405882d0997f009c2e986849977009c0f98d7e983b28941ec89dc94f721f42ad8c1c875b009c1d643c5804e34241738a7b04ca05bc1e24b2d804e0c3c32b8b2d0ca532e60b18b5a996f028c0784c19832e3062652c0270b92173402e4b738d961b242f18b729947324c515870d1419324e38487131415322e5118709144932260768312990b07a44884c7780f601fc2338c4f802a03ca5adc18d16b530f60b2803e97d319cc4cf4abf832e063c55f4bd9864226423eecb3116851f563ee87d4979f0e4414c840c9783065c31d48618bfe180443040eb81d601d25d4c8d708b92e8e1f182b106052cae3848a950dd62caa5cfc3d313292e6e10487c097332e2424185ba972b081c1134b818ada15125bdc3cb08552dd642a88d70ead2da612586ae96cf120c4b04b6193260ac44c84a9b862e2a6a5adc0a702852d5e4ca899112ee264c18e83cd19092d36013800d19d52d160738546965f08241854b2d832629c2590c28f00e12c76077854680e3009c0384acb871e) (ReplayFast.packedGroup 6 0x2b943a742b5856a1dca768c05900ae1a1230fc34719750d5e2d1840d08220dec30f83570e893b1612d823e9d2713a468286b08d530364438438b864606ac31386a9082610441c5838d07ba3b12638cc711dc20eca0d3c1a70c453a36387871514553a165678ad91da91ed619c87b49ce32b644aa42c9931e2b3c4de4015802a005c1644e398e3a1eea261c8d7171112de26184b70d5d0f461e88e008f1f1a543c74a9b8dd62a6a309c08f0c252d663748b58951f1c4c54745c78b8e38e25ffc50d17fd36161638e709a5317046c24cc78e423a4a56ac08f15a932261a28cc692bb0b0c64447bb8eba34a43dd87c48c33257430c4c6b8dd631aa54dc3d9153539be2db8e849b9f1c7c6e74b598bea2d62547c6e9151d2e1e3748b8699ff023c67f4bc78e2a2f1a62dc71518b538e638e8ede97ff118c746470b8e162ffa3b2c2b90ec9361671c88e699c3023c6704adb8cb62b6a0b6c16d1b092c660478b18918f023c46345c78b8e3b4270ac5211cdd37760478e149b7b0b146ee4ad58e262b52663c5031b790abe1578cc686d70aac1b54b738aaa2dca591c08f16452bd60478af49d7f023c75f4e3f855638fa1adc70f06b5370e0478dc29a930ccc6a44dbf8a5a36fa62bc56f18ad32fe2588cbe987f1bac61f40298e3e00a263ec08f18f92c360478b0c950b023c5424b35811e2cd237ac08f0de91bce04786f28de3023c37848f786aa23da773c4051dcd239e2e088e69dc31c747704e8387ee3a0a517c2cb145d38d63778e34947b0aec51e49138e3e244a013c269004d3bae0438089082508de04c82369dd327a44e98997194225fa62dc3d31712316c7004a9d89f62a72683c1ed1a0d3b9e772831d12ed2a6e158831715353b56158831d1da93b9618b831912f92a6e4728803153532b665688e49c5f31046504b6796ce38ba250c5050b6e15cc2914261898e12840e0425f84be09841744ee3802a03c2770c6810b8a1cfa65cc59719721682448c891113d171e2e3873903ea193a76fcd2d1d2a295458087449dbb29543a2864f04ca0f0a76dca0f0356261a70fc1f31c3d3b6619489769daf058402e4ed5879a343a03cc4d709a6111c03c4ed38546108a750c70f1d410f1615b83c49d6f1c6475b4d4d9c36353274ac0571d29038e07180369da31704282871d0e861cfc1d78cf7095e129c767ce3d1a593b3629288e71d9732343734ec9933a15844bb4ec793260c9c4bd4ec587b624da761c26504c20882760ca150ac2263275fc31b14f93af633e8ebb8b5e2a5275cc32512ed39ce1628e729d6f0aac3d34eb59aba0fcc21448e78a0a148a01cc33311ce22bc01c4eb386fa0c942064eb193860aac4cc4eaf938e0aac4ce48e78582239a756c251149d0eae4c9896113290b8e1d581ef05720b8a755c34b037e10b2439c3f307ea21ca1c9c087011210420c3ccf70e89057638485e70bd2291c52f85b107261cba041c8bf0f0622d4579839301061cba01fc18702ba00fa754ca19141e311c3554e699cd2264a753c89711b5038607080369d4b3a5c67a8cb49d47265c18d89ac9d2b14140628e949d430e1415583609d3f14142db8e669d3b0e1440e4e9b9aba36c274cc79b0cc936c615f8db09cfb39f45144e9799ea29b225cc4b90e9d3a5667a85289d2714442cd85970276121402e4873801a21ca711c5b91c453a462db85229d1f0e5439747658eca0ddc144823e9a8b27cc50b8d4514493a362a2856f111923de47b8c689d17287c4cf8d1513b53a264f5855d141d3a1e6ae83749d0b15cc5b386369acf136434d4bb39ace2eca741c6d717353a0606a88709cff1d4473c8ac1183939f64dc83d913bd39ee2ab89d49cf3276c17889b49cef26d41ec89da97cb2b043448be49ceb0b146ee8211001d39ce11d81de9ce30b1403b4caf995e1e726edca230d1228aa60ecc1d136d2ffe1c78bfe87470ae41d18dda9bbb3774007460980fe1822737c5051c7a1b9c5d7814380fa050a5b3c1c100fa132c6fc47dd942637a44fe87dd1ac5217e5b3885e9cdb230c3978e1b13a2264c68a89be9cab386c72a89929cd736ac36d4e699712265208ac30b022a0c4a71ace3519d2156c4f24e678aea362a732c6730d59397e4748e5f1391234e46988d897d330f431c40a7814e00da454cbe91341212e42588a898d331a44e84e61832a3982731c3d9137d37466e88a289cc306342cc4e5f9582272a72eca290dba28aa01cc03700722bba72dc9c70bc6270a72cc9a7064a278a581c2b7160505fe1b0817f0265395e4fc8acf130d0936358824d0d5508de1b3836304ee08da71fc70f1c7d39561c789be9ca725744af4e5193ba0f344db4e4f856226e2670c6df19c21bca051c0a3006d393618d832712f1392e10181de9c9326dc4d0831b05a1391e0f281de9b4f0b0c6d34e4583de0b8a721c4d3175d2d8e0478b629c8326fc1ec89a89c7f0e141b34e3d8b2e38dc2cf4bb382860ba25b0cbb316c138ee4fc8a0f1c562d0a71cc71d0dce074c71bc191028538d64c0855712fd38ce4e0855d138d38c64e783e3137538be2cc8637030e37e2716c9cf07a62782715c9c907a6276a70cc1971c3138a636d82c7058a2402713c9ff134a26ec4aa898c9c2f0ae470b4e25936a19cc4db4e238b7a0172710c9a116e2267a0b7c16d02de0ba270fc32d1bfd38764e180d512f5)) (q (ReplayFast.packedGroup 6 0x268c15484330a9e28a451085d914362b0446e8b7711b62e4c46b879b11b2200c5098a270e3a1a244b589090afa27bc27486210c4e05542da86af0a7a18244fe857b1ace03dc2e38531035a0a5413687cd14be124433445c782e60fac06d860d060613547b5453d8c0614f4147453193de24d42ec89fd0af603dc4ba84b508ae18343d28477192910ce2e0871d11ce074c69486e71b9e057c52a405180a23d845118e391422289450c8711136e17642e0843913420c6c36f843311b221bc7b386f4886738e438e8e091cbe1d441d48dcf0796295409d837506e60b141438c1680a33d842ec80510bf6382471c89f1145628744ff865b1582155c46c81fb10de3da4378417782f205dc17e40518bb238240288a2b143a285456088db11ba2e4c5bb8f6314561a24486896f0afa14c44f840519ec2382402884330dbe10e42e386938cb6265a2e3c5d90afa10e44cf88ed128626746398ac111b623745c98b77132e14c62ae84e9163e1aac31381550b69138619086f48867176470484390866196c2708ea30dea22cc5558ac113d5138638e85050a9e239c7948d288867382421989b3136a2b0446c886f0de215744d644398b821c7428283b90b8e1d14228844f18c21b9c3228a55162601dc64a813b05762eca219c4390b821c742828e090a6224144988963133e0c6c37988bb116622f45c987711556295c5bb8e5f12ca27ac7448c471e4a0ea46e786270ce22954340819b02aa3aa427086b3027635e464386870dce342c2cf80c1018e12242bd842f086514c6388868915822d8c46c831b10de1bc42ae8996887331b45298b6306360c844ce89850772030c6e3405180a2060632d89f280a326f47b08693134e0aa436f8dfb142e287c4b9893b121e170428284050bb238242be8e0f116a22ec45988bd17261dc452b8b7713e6157459184e90c4e055429886050c0636a4028826b0b6a1aac35986870d160604219842f0c8236146fa8854886714b42ae8627055220dc236845308b6196442081f7020205e417d41818a5a1b7c591855d09d2189c0aa82a90d561acc345843308da114c21c865908b607dc42082fb10e206040804433886620da298c9a70dbe287c2ec86091402359c29846938b821c7428283b90b8e1d142278c610dce29543228693027638f2298c6f1117a2ddc45980df14ae22ec5c98a17137a24ec2e08dfb134e0aa44f984e9193e14c43138a6b0a662b3c22b89750d1a2fc46a245318de222f45bb88b314ae22ec3b88b9312e6243c282857d164613a464f85310d6616d633a86770b6914c627c82a912e6243c41b846d08a614c241bc449106e092c371453188da14c47b5c1f70ca920de24a88369ecf15744f64f359e6a23627b2c3eb01b63afa7b0cf651ec2288a7b2c5d91c123d845158a270b3a26ec4f08e7f063e23640fd886f1ece17ec7b28f699bde3a7c3354f67863e28544f8855d0cb61bea7b2c6f31ec7196c4f84f618e3a14145d585c10ed218bc3728d291ebf1144373813b1e793d763888b62835f05d40a681ae9eb719e433d87909eb3155c3784f5783c60b3201bc00d006d3d564d7831b13313d4e4db831b13413d4614c86770d593d3e09d8a549e9b09141b04f4b840e3bf277bc9c713660f344ec4d25975e3bda535c5e51a490f1e64e8e92859f0b3c53586f482cf10942158d5d076a09a40b383c69e6f0c9479b8b909e7713a422b8aaf1e76189a643c139190d3d26086893e999f009c6674e8193fe26344d289bb064e3a02518ca2f1462268a5ecce4d17b225da7a3c1f10445309e29a89fe8cd71aec36e89ff131a309c4dd46698cd219aa7a2c6df05a5125624d84950c413d0e4cf89a1180226927a0c799162133662ba8cd8807f18ec2ba803e981f0a8c6074d4d9a9a2cf45264f3f83d6192279eca5500ba1d1413286489e77068c6824f3981860baa79bc8cb1e6b21bc37a4f33868a32ea363c0290e8519a636386689e63133c5d786471da23bda797c8b50de93cb652480109e570e9414f84229e53113c793c08d0db60b1c03b4f259436283c59189ea835306a42074f2388861942790c20d044d3a962828ea49dbf02bc590c5a30a4901c60388b211dbd3c7e2828e3d0a490b8e1a382e285f30bf417c83fc965b083419d8b2d17b53c7626784431e013c6e4018a7c80eb01ec03a82c71d892d563848b550e993c664f083d913753c5e26a84d90ca13c5630685411e013b16762837885030a141408652850f0a1c14586529e2728044d389bd12aa263a788c46517013c3e4f6868913d53c36780807314e2194a785c2910d353a9e38886651d4e2e82524c46114913c2615c86da9e0f27944f489ed12da27aa782c75b00dd00de008800f006d0a3e32b8651051e1a6a636cc6d142d3c0e19d8c249e03195c59086509dff144400b876c899f134c26786509dfb194c26b8656965f0cec5974efb8e121d442418bf28ef31c243bc4ef981aa25f275ac29f1d693bde7798647094e017225cc70909713bd60bd840e9de719341338646969b07d41744a61920a24c44b18a60807712c43424037807600dc2a640ef81de2d32778caf318d500161a880049cc70bf461f8e629db73b6c4ed407180e2089a777c33b0e013b6e5078edb188e189a597c2bf07f62cba53ec31714f93bb652a8ee183e2192276fc28504511c9e074872695cb) (ReplayFast.packedGroup 6 0x363c280c5250a0202f605e807695270ea45494f418bd23d0212bc22700f601c20f2c1e504ae391a71ac6d71a97081c5d2cf4b04222e9248ac6011a9508461088914832b118c2a285ff0a9206542a248b19c6a27f44c5855913dd13ce458898b09e6140c67489ee89e7153c4558f811b1e07d432688b11316153c4f78ce909e61b5c4558f811b1e07d42278f871f12097405f8d7d00ed363e6528d8e9f1718045ef81890c6d3e16268848a9163153c7c288ab1c6a13cc36b8f811f0e3e2405f88b09f1314946678cbe9f0f192432381f508a201727c0c0c50b9a1492458c54f09e61b5c458807703da222c488c9111ace1a6c26b85449163005c2278f8089e71b6c45884f29f0b140c71a4f7b931e1a244c34f019e2e3c02279c4f31ef53e0e4f485df13e50fd61fa800c9f03150403cc65100f20a3a7bfca2913fa31145044f7d8ca63bf434d4f7b8db20aec2a085488a27144c28880769ef32f443a64127824e35e478ac4af17152b763ad8adc97831d740db8bc1084d3b3e3448a209af30cfc49683b51af1049e15e82bb024e01da6e5c52b0a52140c2bd405580aa2362640c75d0f8a109a5aaca2716aa28a263dca0713f626844c48a11144615542ed81ab0b4e1c3463d8b9096d7156c5b547cb9e6a20ba337ce3d1b96167a273c6e91ab623745bb85ed0c22394c27b88d7106223543cd880b0d120ac41f180db01b20da427385a50b0a19bc33486410c8619dc52d44e78b12188c273847d035a19dc3e58c810ccd2d1636a8b4495a722cc5558d3713b518662ef8c0d1a56186231ecad3187d062e31e818a9c4703546878ad910ed369e0618575001d353643e8a8d10ed29c638a89e290eb2d444ae820d147e29c40c9830f08c6369a161c55d0de10806024854f1dde0cec10687cd147e2d445968efd08a61a1c36c82c3058221d46a68541087e110c4ea8ef30dd2388c4eb8d690bda0802711cecf0e72388c3b34ecf8b2e32543178f149cc733d47674d4d96da21d2063c705068e265418a804913560e8415386d919ae278c4f086e10e12398c4ea80c7137e31a46a68c6a9cc71c141a389e319ae278402483a112fa0c544d580d5018e265437086eb054e26fc73188011a9b2bcc5418d4c818f0b1c16280770db2113c0634d59805e00c4438891c9a571d3413e875099db154c3114c678e3e3562545c9bd135e2f546b447658ab62cd23aac33b13691d4e350841285c712bc291416f85c6244c0b783af14aa1a0406287a515161bf4322852a8e83148c29284af15bd0b8e17185d28d7f1d5435f875282df0ae41d7871f0e821d0c52a868302c605bc0f68764964f06ac2af86288903177c4b042538cf60e545f941579e8a293c0ab82531a550a9613182a4886f13dc2f68b270a6610dc24047fd811e0c94472425784ae08923cbcc6712ea188a067c2ab09ee04bc06780b119da1e5c3fe4c458dd221dc2f68c448a7b0aa429e436d8bc60db27bbc6e107b20c5c1548c168023200c4148410801f172c292400d8022003c0068076995b153c2ab8cac9eeb13e432088549ee7114c4524f238c2227fc4c685551e450dd62ba850086df0dd436b836e9c2b0adc65d4bb7976e273c15889ba832b150c0ca8f009c1f3c5c78081950a9113ce15b82bb09e61504707495d947e118c1068efd16a2257403b82c1167232140774ceb941a33ac0e98e1511cd2bde57b86f29ee3141c2278529004e193a7b7c5e313793db62ef87130e993dae2b985f886db15541b64f6984620d82791cf23131928b63748a2c9ec327644d989851daa271a791c9e11ec226ea48dcf23099e246a491c92314553d8e4fb89ff0b4e27d21b6cbed06d93d865158dd916e60bc45f6c8d9100607ec5f64e4191b2200c61f4bed97da299a634cc6911ee3902460c8c113e93c964d883d913ad3c6e1bf87309d5318042b685469cf30bc41ec8f1b11b129b63908a6c9cdb26cc2ef89b09c1f06542a2402b904a2aac41488030dd600ac62a8e629b8f2d8451d88d911be200c3c18dc70dd6256417d83e3137d325e70786eb1b8d28ee73f8e790dd626dc4d589a90d122122480c00505ae15a4382833b0eb2009455c875b0a0628ec228844f1d522ec47368a790a92135464b81f103d2017405e8900992f113c281864918c229543418733192e02f436d860b120234f403d82a49d53174c39c8ee09cdb028c65b8f4b040e01ec5d24a3b85ae28ec6ba4e458e3e0ecc6c283729b8f371c4d94e0f96c236a47318dc7932225e44d58ca1135136a64ce89d91b5226ca6ddcc1d13ba268453e89b69b530f6453e4d9f8e221c4c5024d799c8a01726a2cc411845325e0e985c10e3a325a694c0d50dda15546aa4d03941a328c6814d1783c20b32680c5771a021e8a0d3c5a9034d32b600c852287631c7c3a0873f07622efa643c64310a9305e1c78cac88cf119c28f8cc49767133c2444b1396a228fc1fc8a7092cb3b4c02e483784160a8411447df876a36ec02e47cd8dae367c5ed40378a8e039c01b47a585720b9468b80c504ce01722f0c9e30c2214b438f8721177628ac55084f70b4e2d9222cc1fd0fbe1f943b7806d09f2178422c85328b8f00ac2418e6c8b6b101437082cb1cd914f6374832307b2299c298c80311c910e62f685df1386159c4e344338e3a3852028ce091ec201444dc8a271c72101428285c10872))) (q (q (ReplayFast.packedGroup 6 0x16c0fa8e171c6a01da052c7211e36159c36a823d0a8a11944398e75014908f63908f1b0dae17fc3008873001a08f40524f1b8ace3c6a75ac9cd145226e43908a0914361c7c51083cb1cfa08e450985671d6a029478dc46310c630dc5bc85c91f093ad651089cd0e3e28a450d8721141208e450983cb0dae39d42ff8601001a08f611e87ce8473289c3398689115e12fc6f740a58daa159c05385ff0c02003474085230a4a114405e80a51aba017411c836e9d031724652862b0c5a3ad2053c5670daa15142a38465014e028c0758525001a172465282391aba0dba73ac6d50ace151423285471d02148c292845102da01740e081eb1f1639d2740c5c9194a35740f5823b06de063473a4d4b8dae07a46a54c518ade31426e3ca1509d2288a21bc6e9086d305e6b38dc691271b84449402b85da00aa461c6e1182d171e46185c68a630c5c298478f8dc21e3a2f0c5e113a1325e6b38c9685f30aa417c4149949205223c2c5550f0928b62f18a2c9cc71bac7bb4e4b811e3a02572c6eb15c936ee05f8f8c9b6f141473142f78aba0bda57bc6dd15ed367677f8dba9ad31b7479b4d5b817e392a5c8c2b11f6919be36c866e94d71ba46ad42538dc2094a3b6c70f1e351c9e2ae82f285831bb4535413d85821c9a03ac13d00e90aee289876c83bf0aec0ef4a498a0a2e420cac50d03291c2e3748d688a23144479645098a222922078c6e10e1502fe28380f080ef02fc03b4137826e01da09ac13500ed04f609e807681db03b403b40b7816e01da05cc0b900ed05060a08076815702ac03b40a9815201da078c50900ed02960528076812b025403b4013802603c2079c01301e503d600980f48b9b023c6ce41658b9a33140b28db69ecb282c50a85db13fd3d7e20389889e4728942b98f9f0f453c660de8cd29d5b3c645154e8d92362642742ca1513c206ac4c64c7b98f62772456c8ad1caa1cc25b2c55516c9392e2e68f8c9c93271c4d989d9130a3a144fb41df83da077a71ec5ed135e0f644ea4d178c6e1bf431d4d078e0a38f437f4ced83ee194a63ccefd04ad20667188e26902b3eec4e040bb9a0e02ec17247d39d1a230c4e747cf83d2392a3d5c521169a33d21cfc37b1a2d05a62588427084a05a4131805c849f18446eb41ad869606b44db820d16262bbc08c8b511dfa20dc34d41ad944a101c5108553035a186c46c886f1ebe1b7c79141ad9d5a0bb429686111bae28942038a210aa610144e583a313421b7c18d82a91ebe22d445988bd15062aac52b80df16ee3d940d68711143106b62038a2113421b7c2a9808f01ee259c4998d2b0f5639247a2824f0f9e0e7c40a88190f321f4c0d647cf82a6056c67647ab811e34ac2a98c790f5605640a88cec8f5702d43d587ad0f321f3c0d6c1ad15f53ab629686111bae28944f684071442154c202808f01ee259c49989070e121b747af88b5116622f44378a8315562ddc5e58bc91a5620bc271804b13960e8c4d0831b05520e5475688c69ebf288437a831b1e47268463ac12719f52e4606085c30a490cbe061832e915f169c7c745318a6235aa449c8e5071e224a2a1cb911eee168c63a4541915e15042a18b389dff289437489fb011e28842b486eb009226da772c1971e193b3651286111bae27ec06a8b73162d3a964808e789937115c0d040058b6e15cc2fd80051572326a73cc56905ae1c1471ec34d0ecd10663f684191b0538ee7918a149acf3b944bc8991064626aa685cae110e1246e4ca83d9134d192e4d98f6f135d10ce69b8e3a87870a0411242e188c6194203cc71d0a0a170403c8bab0eb210cc4738d751a5e15dc71e82e10e8a295434180c51d4a18246b3891a85c310cc03c8d2f17561d6c39d864b02d6099417083c2886701e42e0871d08661b9c5d885c10a0a1c74227845118723cf436d81dd027304e403b4b178dd639e203cc71d0b82141458b871d17561d642e085050ad215dc0468078858f342c2bb82c69a17367c2ce8df50b821c1c2828b179ebe148a55fc9db0e22278a220c99f0e22269a163cd9f1bea14142ce85c102de1c1c7668d9f1bea14142ce8707011a2eac3ac85c10ad201e616380770db601e421f84411dfe3254780407980ee14146978079088619ba163c50502820b1c58b8d0b0c12183455f8ec48f0b189c3c28ace9ae3355c2e986831ae1367e6cf8a1f0e2e2832773c6d9165936de6db86389dcb3b9c77289949aaf1c7c6ab4d3b88f634ea7ddc97b0abe271a7dcc77b02193ede50084f71419351663489c313ee26044cc89d5135e35141784fb587c6343a7d9c9d707a62712056c0ad00ed3ec64e882ab134d0f9e1f389c90e3628127d7c9a712ee26544cd8993133226442f68e8485ef365c17b82f2978f1a245e3485383560c744294b658bb62d927d6c75d0e8d3eae4cc85e3134d34461a381f319f608ac13181f31a2135de6bb858a857b0aec15e80769f53168c2c54fa78d721adc33b822f0ccd3e962ef8ac0817702ec03b46a38d061a8a658c0c918892d7e5af8ac090a732c4593481190a620427d1c6b50d723a9a072c33901c93e8600b8c389f3f28ac50b8a0d12462f8c59f8d1e9f3b143c36d4f9b91963e6643786f28a1f143c28680769f2f119478b890a9c8b0f2c7224f9587963c0a7c9c3cb18493e4650b89e3144a2c9e2748b269f1f177c5954f8d8ae6) (ReplayFast.packedGroup 6 0x13dc2f780d30a69302e1ee8c0a963b180458e4c8787ba3bd2617cc2f0e5d30462d68c108def023c27b85570ded30163748c04980f154c5598bd3955a2cd25b9cae10c352d961598c86960f0ce44bd4a87948615242a280e71e01290e521850e92f703a451f819908c636aa2fbc5f71b490fe61fb83f9001923ce46588c510de2aac37a87511412177c50948158ace11942a241b182f606c23e9c31b055234ca2e3c2a906360e5c6038af68b6b023c68c451d87b21ff2198c5f307ba1d42079c51d137e101c4bd80f312022c244e189c7066226a40fcc20d16a20cec0128c7881e7272c4e781f90a3a26fc07989930b8e271c2da88cf16ee101c5b9897a8b8f03cc4c989cf0dc21f4c28e89bf080e25ec0fc88f31296247c2b9804913a226a4375853d0b8e2eb462a89c28a3b343420380f303f2273c3e989cb1a4e271c1a6870515c6153c4e889c11386326c2748d6316a2220c3438aab156503ce20380f285bf15cc16f81f50c8a329429544198c923e1c0fa81ed1ab50cc618489d081e727044e58bed138e13a440a80f303f22ae42b489c317a627446b185e311062aac72f428389ee2d92079c0f30506147c55c42838662101c01282b705ca37fc1328abb1b061fb420c828281e703cc2bb8b1481e72ae42b4851d01e602fc2948077041a0cc415b830b150e064c62740f386620adc10980f28a3b0cc44e089cb0ae6271c27485691386153c15b81f90a3a0b946ff837b04ca33d42e989c5139e1f4c2ed8621110a2bcc3988673139103ce1858a87032603ca0fcc1f90ae601240fc85a311e6252c48f89a9160e1d643af89cf13a231a44df86eb1bf2264c7318317015e2394662880314fa101c70e4df983f22fb62b98ab8960f2c1c0fcc9cb138e27446fc81f90b5e16945f64df98b6216a45f6c9cf00f227120fccbed137e0d342038025106e07e45b4c20d1ef907e61a684070fc6273c4e08ea5138620544bd89c711e6252c48f89a91c3a37e427486e90bc62acc46c88d711b6237440181fb15e62e4c5bb8ca90a7214d422b86bb0da213ec5b4879103421dcc1f481f906052da633f8b6917e5326e4d48e1d13861ba44e385e312f623cc4a5891f13262d8418c8df91566236446b88dd100607ec5798b7719e614e44a48c9a9bf31a244e44bed9382101c4e384e912f620540d58ea51386178c3138883155625b44e44b298bea2ca25b9cb2713810c265b983090aaa178c5f64be9838201f42658be89b4f06fc19a842a9afb037c55582c10d9230324a6c2bd05d10826287894d18a208246684cbb9b4e145e28b8caf83da02fa642c6ad0d5e196c2754c778d220f6c3a74bc58bd205ec31148e996262e323fcc7e503f90d7e2b3835f0bf616dc7308df889cf030452a864708a2113c273805c8e471b543248f8703ea031429285d519ea1c8a052c0a5145119b636b81e91af90a2e6528522832319a4336868d0d1632ba0a3c2b10ee61dbc3ce83e11ed1029636b8191014a2d441068a3f0f9a135c19c8f7d1e1631dc18940a59be627f44f780a506aa288436b89b907c6051c229828b14361a245d088d911ae200c0fd8af30ff21c747088cbb1e660c545c8898a8ff337cc4fe89ef0daa282439184f70bda2f14299898b1bd21cde00785cb0182218c52a8d8f09cf3cfc05c428b8a9e02941f18df313fa0d545108a1b0e6e1a245d089a311b2235c40181fb15e62554708898b0e3a15d45048dd11805051e05283e3056237cc4fe8355121224d451086d70e0e195c3288a4303ee1a1c572845d062a236446b88dd1976200c5798b7713462e8c4aa8d6b0192036c4c58a1b051e38440a384b50e3a153c2ba8a09142637442748c9f09ce189c1188974828f02941aa86d70daa0a3c708807d099e1c7461b80b90a4a02b42ea814683231b546a589b91bd60a2c0c88e0f16f106465108a1b0d12029422e88d715e6236440183e30dae1b5423284630ff2194c6d981f7040e003447780eb062a2f7c65d8191134602b418c80b913151fe636b86d50d3632143fc8cfb00ee3e223fcc6d70d36321403d80a505620d5436a89a31c221c743fc8bdf0c160ffc05e8a551dc2363a3fcc0c901c60bf418c898a851702944dc83e31bd6288450d868913de1b5c36a87070a9e159c2b58a1313160094274873713460aac3fc878111d20c6446c88dd15ca200c4238b7703ee30fc62c86270cae194c7be85a301fe114c231828b0f9e11bc22486470a5202f452a4d4b96a228fc4ae84d71e151fe64d18a2114361a241aa8a271c2219cc46688c511a22e4c55587830d5e1174650829313721fe44ef47378dae07cc5c58cfb0a3e1144174873704d21a121fdc3330f9902961fd89b9139a286c5108721141228a405289fd14d623640fd85ed09ee1c7c51386730d12352c71a898b11622b3a71aca270dae1b547998def115e2cac50985a3146f15d429284c990c602e21fdc9cd144202941fd88b108130ce43e643fb93fa286c3908a09145229ac46c81fb0bda13dc6f9823d9b1a14ca052c9cd014a08344ae83fb1ef908e60e084c90bfe2de2052c9ef139a28a46f589b914421c7c5138a1b0ce61a243908a090e0e3ad43a788d711b623745798b9316ee02945098a370bbe13a411c87310d5e189420489de814b288438f8a27143619cc51487210daa159c78d80a513be2cec4d18f811b1e)) (q (ReplayFast.packedGroup 6 0x27cc63682191402154408284e9060e278c3438407004a263c0d58b51137a0d2403c83011a22269a1a4ca011f6e2a843c2430781660b7c1a6870513e6263c3f1854f060231d44d34301816628ac7018105143e1a2c3468219140231b44b9890f12761a1c16386e11f3e15f4282865116a2194c7988453137a2f540fb80d517f60aa418c82ff0bb21794400879915e61cac58885a31776165a16fc34f00350866574821915c50b6e1e68852843324041a8868705c202cc51581a50ada140c3298f970f86086453c82db0bf2331465281eb0bae02a47c4841885b70c1c0518cb703aa062432685211a2d08661058dc4834b1d9c16b4105944a02ce0d28f5f0166288c08289b7043227ec5848c6d061234346324219834a02cc4808a22820b06947af8eff0166288c03c8c8b152e31945848c6d020a31cc10889cb0bbe0b1c10c8f950ea1086602488d903f606940598a2300f2322c343854f0ad227ec5f38c04842338bc2404105834a02cc511807919162a5c632816f162a03cc2a7856907a627ec0828d4c816702cc6328c75034a0b1c499890712ce3d7c50c8eff016631946938c6d042227ec6eb8c730432238c4db42198aaa1a1c6d2831901aa200c0fd8871193214e2108c0b318ca349c3928e7881671c940d28687080a02cc63982190e0a1bfc3b382db13f60b8428182bd1f02194436d84191b1e119416f8f891de61f0c29080771f16084400642db834a10140598c7304322c5460e89b70e0a0c5477f8f5f0d0e035416d8c8b09ee17b443e88d9100607ec1808c990a750b6e392840504321bfc3b38705016631cc7b582db008e1c9420282190dfe1d9c25081a5016631cc58a8c1d136e1c1418a8eff01e60dfc61f88031052236420789711e6211440cd85d91cdd08660598c73080a1c940d28f5f0ad215cc4fd8c6d0ece0db458789b68167101439281a5080e0b2c05985690ae631ec3b388570d461c02059c1a51ebe0c8c1c786e1080a286434a8eff12ce241c4998705067626dc60e853d1cc6239429889fb01661fec0e781fd0a0637fc3f08f5a834b101c3448349141e3dec6ce8a1d12c6241449882c71a4e15cc6328705062a069410c8c731d1623443c187550dd60f647318afd01f20ff210cc68906922fb450741a58d120d2450785730e0a0d1c2d186890692283c2b98705062a349c6328f7b1b3a2874347869118e60e3c10c88d10f0606941b58c8b0b56067c2d68a61179e0f643aa419f87ba067c1fe436b89423dac0578c8d06d634620d2c6a10cfa19fc3a981a5033e298210cc6891b3a28743438b3b0ce208621a4cf7b0d12367450e868f0d220b1c3088dbd18ca38d463986e11cc2221c4428883108e2bcc5558c2b12921a7c395841f17e623f42d780f306f61c845308c0d136a0cdc1a48b1b012236c234fc6870ce21a7c34e86470ca211242298ca71e1d398671a8c731ef636f463286110d12367450e8963120a24c434786910d0e0b1c1a68ea50e0a27e42a78f0f004a178c0d089490f82232c32889b503f63dca71acf7b1b7a31d46324dbd9b3a184420287670d120b5c38089f906121d526cec6890d0e34346328b0918da101c7bd8b51136a0c2475289f89917281c3448a0497033d7c5038a1113f626dc7388d2895b32b64687450d8ada14345c085490c023b8a524c9b3142e31b422e48c39f2227ca3e0c33b0e0208343b388371ef9080e03f82031b79150619a87c113f61dfc62984d507f215023e0c407066a230c5038a251b3a28440d6820d16260c443e080c91b56322c524844f14aa191a6cec8c3140e28942828407066a38e42db8c8b01920dd46d581989917322c4f68a210aae023c51f84530a7207ec46c890b91c61d32461c407144213dc46188d9144a1c2c471c68716a1230e4f68557011e08f60fd823c881703a458e8c53081617fc00648578596101c3908857094216dc7658f6a90af215c4018a251dfe141439089dd071e1b84165872519163d7c5088a63136e367460e8ecd14ee31541784857944a3bfc282872113ba3d7c1918967120e24cc4728a6318391a8e07982ab05961c9464589dd12ce241c4998f5f062a3bfc51283d311ca230c19d8803136e36745c880f913f600ac47145d78ad2140c39285d70d46218c05185248baf15a428185470a92175c2278451004a1bfc42b8525017a01743b38ea91c69215e5a387668baf140c2b485470a4622e45a385d70962191a351c5030d46149c45c885701451a8e37f87250ece113c6528b471cc2242a175c2e703ea29fc29382e5089e0af2173c2e70d460baa796c6dd0dbe27841df8994846f178c4f14007816a001c11b443588aa10d467880fb08e13c6e2f585ef0f39011e39080469deb1c4c34785f116c5362606a84531b122e8a351cf7105790efe35182e98ba60efc17446a38a2e1a8c1e0ca55018a0f042948645089e2532351c6471dea031422886a300b93bd628b852908a2113c67b82bd16fd0ba62ea85d314aa07d477a82e9057a3c06227864e9deb174c0fa85d514aa14843274eb58e3e1da46b84e8f8b4e3a3a1bcc72106f139d652a874683d707ac012864903cb098c69e820703c9398601280eb1c6b3644140820b1c1f07c41124209827a08226ffc2a90e120f647788a4a9bf309741b747c38f8607026d2c8cb11b230343c74d1981e6326e39086e681a7) (q (ReplayFast.packedGroup 6 0xc6c4a18a9f1b163e042e487de962b155c4a94b0f856e0ee46ef4afd871e3baa286c4630a192bb606282e91ce92a7e2b18a9e95d715744a94adb8892339a562c54f12be25cc72985e30ad2255a55bc55b153f030c49f4a91810a022c2398aa3150929362ab8018924724ac385892691fb09c414d47eb940e30144fd47c9857a35e23d7ccf50d291276151805c883f1d6438041db8c8e192422881e903e2356c02e417f83d207c46dd409f95e6107c59e809e829f02fc6bd409f800e0e143708a83172e1fb4510832713120c6c4db888113ba0aac16a8af30e1e1cbc2d180af062a202c04f85250ad615d46eb8540813f1b6405f81e903b62a7a003c7ed0ea6202c5418af30e1e0e14370872505560b2c1aa841f0e5e30044a4849d013e16b40a78b9705aa007c3bb87950f5e1fbc00383271c21053e57987ed0e4a0b2c1aa814f013e202c57986e1070a300438789490e5e107c24e87530b5a00843ca87ef149a160c3ed82ab1245027e47e8a9106aa0b2c3928af30fda1b8438783850e5e053c4a48c011016027a0a7c08f1c21027e04f814f1c7e29340e48d410fd5027e0108af3083e1b8438783850e5e12744a48c010ea6202c15587770f2a214c3e487db0fde21540f18a4d013e07240bf4a9195e61b8438783850e5e107c24e894918021d4c4058a8305562e5c16a8327003e05643bb87950f5e1fbc0034a4d8e1e0e1415583631c7e09dc66f492399ba215247ecaf30e4a1fb41658dec91ef300450248c3817a14a2429c2511b2633723f6c35b15e6382a28ac44f0a2a39aa0edc22d03b62e9c1b0435b8fda349c1ad8af3070a1b8442948578632390441747ed95e61b841c2835b0fda214e4ee8c0113b51fb63f683850dc21c94579841f0ce22a0c32482df03c200945cb88531ebe1f0418c89b690a70e143708a8315e61c9420f86710c9207845cb82ab05aa007c387872f0b6212743a9880b1802252458887770fce1ebc00383190f8238923f6caf3070a1b845088c01141d1e8e3828525062a2fba1adcaf31676345424e880b07a60d6c0a786e105562b143a9838515063a843d1801f0f221eb43ca87db013202d41918a4d0392078a3d1c6e105aa00840e48d428ea7259c57983850dc21d4a3aac407127d1d4e60089628e573e6c39546a98ece2aea351c00514511a86290851b05d50aee2898721057631842cf469f857a1b6a161ca2b1c060b0a34acc950c1a165a2ddc6f10b2b2a9435943fd8c8e3bcc34242c39cba09d45148a25142e0b0c4f9865b0aba1bc445d8b9307fa196c515855d0de222ec5c98aaf04e622d457985af0b6210144b9890f0b3a1cb41258a5c858728ac72e8a29144a0b0c46582f39baa1caa161ca1710de27cc14cc65b058509d64f982751456380c5148a170aba09d472e8a250cb61bc445a8af31456278c14c89a701e2287a14cca29142e157413a8e5d144a196c37888b515e628ac4f185bb13a20ae47998a29142e157413a8e5d144a196c37888bb172607cc5158aaf052622f45bb88b314ae278c4b9890f127600944c78225045606ac46181f7065a0bcc2d885af137a16546828183030a173213ac76905321a5416582748d2b0ba42288cf70cdf1d1c6b7849f818a295214cceb513a2278c5148a17134e396424f88b5150622040f08298893f1b7c37a855d13e50a6675a8a170ed2269c5148e5913a2278c5128a1f0dbe25cc487893b175628343268649089219c452a89f30296196c2748adb0de633fc14b8299117e21bc3458783179a34ec68285a5093d183e3ed81e28bf31c7c6b845e59bde15d42e588628bc315bc2878b1c8baf1c742e08744890709940b5805c87431c7409c80bd0dce34ba1a7c74d069e1d3a1b5c98913ba26dc76a89fa869f38f479242f3942e0bcc512433d81721492157c2bf008d08a603f807b0c1d00d637583d901e2120c5d04005800a0cf4584800593e608a42b98aeb000a0d3c46582290ae60dac51581fb10061fec4f18049134e0e3c37089bd006a0aa45ea8a01121e24ec38283150742263c7898559055e035417f83d519e2071c5484005845228ac1b58407004a2bb400285d7040e07a41e18f7c845302cc1a788cd1726287c5128a2b0ce627cc50b8d070a9e13a435782931e620dac4d386e11196200c75284071e461e8c4c78025158e26f45ea8f130552340418c82ff03ee195c77e8c39044a08a47be8a3916da07c41a686090076331c6db88f70bc10ff65128ab1142d0dae55c83fd00f215cc1b543fd957215cc19e8a25141a2ae41a788cf16ee285c49185691402347c4f9434f869e15cc66b834f0ae6287c5128a2b07fa269c0788aeb13c50ff65f6834f867a0d3c1b5c3470e0231d43b3434f867a101c50f8a25145619cc50b82c7134e3834370841f0e562f8c5dd85a3124614147988f290db619bc294433d80f2343419e8ea51f6d0cf64f18a17144a3a9420389f3004a2804550898f09d206ac3c289bd04330cec082cb510fda0a1479040b381660c041638687020a086450f868d0d160cf41a7836b13c60ff45f689a687fb280437686730e4a25cc487893b0dc203c41c782a9062e232c5228803015e0f5c5238f6b1a06190432186530ede07dc354436b9a4e0c021a7c301016626f41a4c57300910cf60598301161228aa183c54f13ce260c55b89d680370cf400d43018166) (ReplayFast.packedGroup 6 0x21a43b882b312322fb40a7892e856700cc043892700622fec48e82b3069224ba159c033010e249c49d86e9005e14e40fd88d9126625b44984227805e012455c891d14a22462043cb4f15c60d1c48e893b0dd6021c48c414f805a00cc49984e91b8211ba087c02d005e15840d58a750de904162ae8299154630ca045c5ff18a1022615b802d005e07cc70f811f124a02bc48b85630215021e48089390dc21c24017856915c6140c0248b5d062a24746ac892105522eb4400838f0b462a0c3d1408585660ad2030cfab13390106079804111b2235c40187ed1031010622e864b0e9900464b9801112d602244ab86e90082250c55c896700c2257c562814f11062aac560896280c300444b5804117da250a020c01112d602144a3833b0092083438080410af21d7c0128ac700c2089a020c01112d602144a380490a9e02244ab8973008225bc384895f158a022c44283cb06b63c0c4a540858112255c008896b010a021c082894f069a101c6938705127e153c56280d506323ee4443410592e602244ab86e9008225bc008896b010e0f6408280d50ea902264b9804112de00444b5808912be15b40248ab9128e250c2038d270a06359c4b3894f163637fa082c31705f10226008896b01122ba44a7408992e601044b78709002225ac043808900922ae44a3894305520f6418b86e115fa0e3c4148ab7185e1fec4ad85a30a161e8a044c0110ad225aa020c01112d6010420f87e30111022e043808b029e306c5a14089929e257c4b9801112d6101c752893f12ae00941848105128d01861428b50808325cc008896b0112021c18a834706a20d3419d8943127e253c4a383d905521044414880314ce24044ab40118022259c08781f700c2251c020808f0416081c67d89430dbe0aa44a9865b0de622cc52b82ff01920cfc2a78a4d0aba155c4af895719a2151a19fc96712a6196c020801119f6250c36f86f311761dc41c98ce68023259c2e4801112861b7c33889670082022404585950de500463388011129e0cfc24f854912a607cc54f82e6893f00444a7833f03e61b74173849f12dd15264b38089011617242dd4011821e07dc03089470082023c04480870a92252c1e680111771152678a82b903e6047c49f867112ce02240458e17018a29544b786dd12a6158c32d85ba865f04ec536410f8bc200644ab855312be043c49f856f0f0a023c0ca832f116a22cc55586530e6e1a1c63a896f12861d4c4a58d851c5225cc6ea874f0e9a0f2c2ec80a703d22442197c5e10aa6257c087893f00321e144a980410dde1cdc63a8def065e1bca087c9530ac61e142f089570aa6257c03089470082023c0428087011600642b38815117622cc45e877115561ffc087810d015e03242a487b50a8e25cc22984650c020f8c237800d12961124740852a902b158c5868c7512851e164a98041129e205449f8785065e2e723c2c8bf0f061e144b948158bc2154c4af895700c2251c00c881507b225ca40ac56f00c2251c020808f0112021c2088829104a200c55587b501923afc17e8943054e017a3dac54712e617642fd87510e26256a3c2c061128e0104044808707b210422f0c5e10a5a34722f0c9530aae0104042808b0f0a178239bc5750e6d1e1636e86df12de250c0f987df018a295467d455380c2251c043808b0f6a053c2a986bb0dba1b7c3c2896f128624fc3dfc51703e6030c3ef47b592a615740208085010e255c3da86dd0dbe00644b7894303e60ba46df893f0fbe02bc062810f14aa1efc4b3864f0ee2196c56d47df85d214a4228844f19ee25323dac9530aba0104042808b0bc31bd445d87710cae114c2f045538aa6053c44f45e1865e11ca1c9c4490c8d0c2e0608d8e80c3010404480871b02250c36f8889129e018437a88bd117e1ffc3c18eeb08220df41e5894b057e0834042808706160c4c19c87de80c320540308a611112253c020808f067203a46a8813d12b6143c2f08c510bb217fc4b9800d0e261ed41e58cc3072529864af8aeb1112253c6c089430dbe010437a889f117e053c3c189571dd62bf41be896f12960afc38f8866913f0104043808b1b721bd2444c8891b02250c0208953147e114c54885c912cd22263ea8815962a255a3efc0c91e911f561998874865f196c4b341e783e60cba0a7c5e312e5018e2ff881480c324fc2b1895280bf08240f34041829e257c575804112cd010e3888750808301044a7832512860c7c4a38329127e010c3ea8956808725cc0a7895f010e022c2f18627111217243ef404192ce01044b789730086017c4a3831b0642250c44f893e80bf17243ef88bb0de21b7c4a1804583e62c3a021c14f15d6257a020c6dd029e257c4b3808900c6018402f80450082022c0218aeb12a6196c2dd867314c11f7e5c987df19992ade38480870116177c2d38cb30e5d053e0a7894706360c8418f8943127e253c55b8972963719cc4b14ab792ce227e3ef89530cb6022404586b1113e2aac22e83a31295053e0a7893f064e0ca44a18da1129d053e0a781ef12861b7c4b385c90de222ec5c98ccd12e61f7e34489628b93196c4a941ef856e07bc104ccaf023d07be15b81e78186047c0f78d7a829f0c542e4894f06520c7c192893f128e250c15b820912ae2adc08f81e703de053a2e4c54f062a2c544ab8953149a158c49f840b128e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c43281fb15e6221c46c872f1d1e1862169c2a90dc2169c2a8838d09ee32a44a88d5505820b4c46b88dd15e62ddc6158e8f1896318a169c0d90dc20aa45a18d2b00660bbc11b87fb0f5a0be40e58cf905a60e5c05a4033910e00ca1c6c4f7151e215436983eb10ca221446b8d29006506a61c681a88f0b0ad40a74777844e053a042c8fb13fe17844cc4007800e0212008c01110a51dce0088c2c8a3b001c008851c8edf001c0088f1a8ed7001c0088d34828f001c00881468323004400381908eab00440038d3a8007001c00880028a63001c00885308ea7004400388928a87001c00885428c33001c30c4707800e00447a046998022001c34c46a18022001c3fe44378022001c21b4459800e004422c45e1800e004473141578022055a29ec011000e14f20d7c007002206ba2e6c011000e3cea1e3c00700220f1a2e4c0071539165600380111d2515e60088a5c8717001c1c5456d800e004454d4553800e0044682439980220e6212ac011000e09520aec011000e05721f0c011000e0f822a4c0070022296a27fc011000e23921dbc00700220eda1f2c011000e0f9224fc00709fd11be0088aca883f001c42c43bb80222c420d0c007002206821c9c011000e30d21a8c01110f5012e003801100950d260038974867f001c49b40dd800e004406e400b800e002a182c0070edd0be60038772856b001c3b542b3800e00445234237800e00443ce42278022001c3cc4101800e00440804209800e00443c9406d800e004403641f580221e52027c011009d074e00887908367004452f414f80221e3209ac011000e1e3a086c00700222132082c30912ed03b64ec823713a9039e6528cc48113393c4e6408797a2023c3a680871cda11744e34087811e1d3455a8e6d08ba2712032c197168900ce0038d2b17961e5a018c709137900be2ff8601001900b643b82ef10f9001e4998925005a24640438935011224e436e8105125e196c0188921005e0c6c09a891d124e35847ac891f000e22d2017c087126a022449c86dd00622484047814f0de500b60168031024e2482016c925010e24d404489390dba023c016802f006624cc082865b125e039c49385571eb222d445d88b3117a2bcc541877101be1ffc23884730a6e112427286c909ea1b4427b892b01da15d448b806517162462032c011011224e40438935006200b4032802f11c225241938c09044e0432076c087126a022449c86dd020a3a4449740e7810e24d404489390dba24944998105125e140c2b3893b01ce24640d98e6701da245c3b885631176365a0d9c925126624ec0d98315010e24d404489390dba0414497850301ce246465281f50d42193a0d9c087126a022449c86dd020a24bc281856701ce246432d8c29116a22ec579877101da168c5b8893081db021c49a808912721b74082892f0cb600b401985231cce112448b856308e1039e04489390e12021c49a86dd020a24bc2b385030cb6023c0738687026a30a45b188b30bb2295c2a38b791ab2118c5da80ec81cf021c49a808912721b74082892f01ce18040d940e7810e24d404489390dba041449785670a06196c047854703662c740738e4d1ab2296461441b3810e24d404489390dba041449780631b6600320a7c8b51166027c52b891f1ac2356209ac5670a0600c44908087126a0c6c193891d0816245a031c50300c5043e0d980bd026a05c2044c933011224bc0438935021e24942ae80311242023c082865b0dbe30cc48c884307722aac2eb893112563e9449d410f811224bc3388933126224ec3448087126a24942ae865b1562212c619410b8cb62ac2044c031124200bc3dd875d1c72172c383892b126224ec08587470d0229544998f190d12153c2b38088821700c449087bb0daa249449d89311c7224ac38385cb010e24d401787c507760ef42288d8f126632b42b38689011331144934031829e201c45f8087126a022448e831f021e245c0e982091272043c48b8087126a022448e831f011e00c4016802f0d7a1b7c17f8919100a13cc28b81f30ffe042c05787de8413021c49a8089123a0c7c08789170dba053c40388bf03a71bd42b18924829f021c49a8089123a00c401785cd07b224ea087c93b041224640618089123a021c49a808f006200bc1ec85cd100a200c3d488d9021e24bc081892b056624e464481d3124e153c0a742b3821e24bc043893501122474018802f07b2173440388bf15021574492410f841224640618345021e15d417542099266021c49a808f0112247418f8d59100e22fc36f8ddd0cb62492087c087126a022448e831f011e00bc01984f50db2006410489191ab220143d482b30a6d022649d8087126a022448b8b07124e043c159c5571249043e5a886870112245c58383391c2a24640438935064a1b7c04786f5056622ca044c087126a0ca4087855b056a021c49a88b30f722c340448918856b021c49a810f0a5a2d44343808f05672aac5c48923055e247a087c087126a0ca41068efd124e006443a895d065a0c1477289190a8e1b7c2b3810f125d089e3bb8cc0820b021c49a865b0209021e0438924829f00bc01985390bc624ea043c087124e053c2ac8226829f053c113c407122d053e49d8087124e053c2f1892f0ae624ec6938b09124224e40ed8671044d053e043892712761ba401780330a72) (ReplayFast.packedGroup 6 0x1b743778def0f9227844c68329004a07cc10a80af018a01dc02e81c501420d9e581832d040a3b0a050c52d00461b744f8898d0ac6243402886bd0d761ad44dd866b01aa161c6798cf101420be43b7421583e6387c70b89bb1daa273a0ddc6ef00462e2c6f7415388a2113c02e809502961e12090c32b06cd008e1df821502a61b7c35a8997133a172c09089770376269c01187450e8e1c7c3ae89a118e6264c4ca865b17120ca4469402380a21b7c0a9899d0b96267c23c847b08fa269c0908977132e23b410a86b90d6e19c452a868102962684639865b07563cb43dd875d1e321c7c2b380231326266446b85ed188a111640588310f36111433343ab80a21ad435b83290df622ec4598b9315563d4463b83310ea906ee36f812112ee054c4ce8997042a01440dd8a55077a05ac4cf89a1132a0ffc32d832913321bec4598aab14d6269a0ddc6df02a626742e58051134e06ec38f83ab08e2087c3e24471977a11c21d5c5d90bda2664662856717be05ac67241bb8dbe054c4ce89a712ee172c02884770d6a1eec39f899513420ca432d86fb116a22cc4058aab09660ecc4c981bb075512ce22884b30c6613ae228805b00b2363c2958941017d06ee2c384ea82431b7c0a9899d0b96085402886ef0aea179427986d50a0600643dd81210376014436f89a70bda11c410fc4510c8d06ee52a86810e7606ec66941218aea172c35b874518e629544d38c45018206ec06481210246087c61c44f38dbe054c39b899c89d71af435b837b0f8a2e7c1b1421582a61b7c10a8997133a155c2b180190e6e25da10ac54f0dde0ba428b8d8b09e5054e36f8051077e13ac36f83bf133e1b7c02883bf132e14fc47686110dde1af435a86b708f611e44d389a1042a2b0433b866311ae23744058b77163e1c9c2d185851b9e054c4c945658e3e3ca229fc6df00a20efc35a8671042a13ae2ef89a6842b26844cf89a718e6085456044398872131e174866e88e30dec36f8995134e23b402886bd0d761ad435b83b313260f241e988d7101620c41b183610b0a04344cf445b901620c40868360888b11e435d8fa7021a035e2c280d6887333dc228868106cd0f261d589a6872703040b8432f963e15745be421591b62e4c08540d78d7a1adc0a7839306d208c4119822701ae0ad2028c6df08ee0854028832f0a0a170438e859f0252165c2ec8c950e7e0f041e48451096634bc47386e5099632342b5860c8793269c2e085d706f61af435a86b71bca0ecc4ca83ab13260f4c62f43c1830e11441b3432f80a2085436f899b065e0d9e28b82e90a5203147c3432f8dbe266c0288f87042a1b7c4cd845119ee07cc2b24051842a1b7c028899b06570ba428b83c0856f191429440518dba1bbc23b85050e3a17042cb859f14aa057c0288d2d089e39aa10ac6dd14161b743778def06563a7c4c68477042a0adc4f880250ce2397435b832f14e6236446d886f1726288c32d8b9d0d5a07cc18a8bfc865f376c50e432b88ee085415b86dd143a376c3778e5d0ce21adc53988db17261b7450a8a23021627c215bc6ef19f637ba10ac6ef1cba1b746f782b7042a0f247168e310656099e4968f86842b1b743778def1cba0adc10a8266856f0ae415b8e3084cf1bbc6f783c90dde397435b86dd143a37bc1978ddb12d223640fd83cb0a0a1aec35a8e2d1c6210e4133805b0b7e36dc29183670a9e2b44064853f184d099e34282671bc110e625786451bc10cbe02c80c51d2a113c32282bd1c2e10e210ac6ef1cba1b746f785d9042a01642e180c51d2a0cbc32284399c0e38b210ac5d907961bbc72e85050dba37bc1b385970b4216dc01387ab19ea1d846ec8daf04c609740e18215085238b21b3c3cb0e4238b4718832b15a22d6c2cc85b7004e1d840b440238dbe1b7435a8ac1097a34dc1e58185004609dc08082b310a211fc535848f098e1a0452a814b088a06ca011c6710dba1ad456084bd0d121ae435b86670f3622840118ccb04e231dc35686af1e5a196c275885b103e11fc53584390b22123a011c6890d6e19c435c86670f36228444c88130dba1ad456084bd0a9e34dc0c286bd044e0404159883310b62104428802308fe29ac2c3848f098e116c52a814b036611c432d84eb0d5e154c1258f2d06ce10e42c8c71f0f7627a2238c06d1042089c42d87870d6e1ae4333879b11422264409889510de211c35e86fb0d5a1aac7a8824b09d60d9c23883ed064200f2222c22d045e10e41d9844506de26644ce815f07fd131e481856711f5123e4ff85671429008e2478022884316dc2c88489098e01f431a8637084230f22c8c5b716cd0aee0a082ba83af02cc0eb45659ae603143ef44ed80fe0ccc1fc8564879314143908f0886f3056c1a8425b9436267c18d89b483af3b3c50d4075827e01f4282872109da0f246c2825b06f233d464a848900ea129c0eb86488793113c00b84ed027e01ec3908ec505723bcc74b801700f614143908cf5047e32542948d13090a0ecc0b58d5d079113b6390813f032e3a5c77987210a0a3862167ce4d059d11361aa84ed18e21cec39e83b30c8e0aec226814089db27340f484ed18e115de33d8679029d0f1e1e3877282a70d9c1b481530725127e2c8858d093e16a40e9438d9442286c4d18d3715ae0b32071c0e30a8d0b4e2bb897f130a23ac2d386e10aa2)) (q (ReplayFast.packedGroup 6 0x1af435d815305f236dc2948a09015e03043aa85490f3e032c4c54219824206ec52a85d5004602ec50d86830d0219c408189090d721ad435b8bab1aae28244e6847d08f20864322830302a628a40eb8667112e236c5c489df0f8a0992183c361101a203c4018897177207fc33343039aae27345d58a091346071410383030e861f144ef8a211436242435a8a2903ae2e2462d88d70a921e6c7d343038dae2e9210cc023017606ec0908a550baa08640b58265814a1d0a10cc121037629542ea864d0a5208060f480be824306ec090816f9dc2174a090c1bb02421c7c3a2821f076504860dd80230176286c090874506f6273408189a312121af435d86b50d6e192432384511e7a1f142418265029605844ef86e7141205bc50983ff145227f451081d707a617b45358c5b11ae161422d416f88f211ec23e80230176277c22789cd0206268c48486bd0d6e28840f480bf1cd626e451783cd02a60d844058827081a2f342a94153845e08cc0a94121804602ec0524103877e06ea05dc1bb02060ba4195812102de0f04228844f0dae33dc7c38723098e1bf405d410383763434203890116121ad435b8103000a0c0c07980b300f22e2455088d911be200c3c18ee90402153c0248d450aa20d1a100c1bb1612001418180f31a1a101c35a810301662e2446f878311ba2ddc46b880b11b2200c4808079004a0864100430383763434203802506062cbc19d8f20860706ec480807906060c1c180871f011a0d1452a87390a010d1638f8f290c8d0c1e0dd8b091a1a001420389010d6a2a841a288d9060e200c1a34307837600145848d0d12022a841a288df0f0623745bb88d9080e359c081830702090d1668686b50d6e39fa183c1bb0e3e0c1a082c991020a2662183c1bb161224045508d0d000a0c1c1a24347930a27dc4d980d51b510d1660e8b80860f1adc35a81bb1a1a39fc46d8b931612153c2038edb01661dec00081fb0d760c1c1c5847b08f225fc3308979193e2bfc16083d90aa60d5a181c1bb161234340028103080e240435a86b70dfe2eac777854f154239fc46c88d711ba237c401880b16ee1e0c2fc82019542001435d86b701e631a46a28faf1c92325c1008ee91c0223042c28d1e840326847288b80820734342038901161225f44ec89d501da274c2af8005132a101c4be86bb0d6a1adc1008d671356035408142bb942617642ef8781157a2822109c0bf0a06084c68e425f88c630da056c0c3068a02b2122c0c9060506ee0dd82451be2008c5c5844f04be0c0412281bb0046029415d430180be02fa15dc69f1be1097e6f88b8b089e0af428180a50db50916028840703761b844bb8477048a265401186bd0d6a1adc12f8573000a1c14024831513223a3417389990a060c045a3854701920aec17e43018a0615cc203817f176200947cb816d10c2082c1e1416d8a8e05b467242e780461af435a86b714ce0aee40188d903ae1d3a12fc6e104be269a141c40712ee06ac35d86b513323eac1418623132208f4443425f933a101c4bb89951cf21d9c4cc8eef06da2642122c4070dc21aec1a68d2716ba2b8c2a7800500a225dc0ef82159322079e4ce89991f562b3c0fd88d906022aca0efc34d15c601444cc8005080e00945ae854f0d6e2b1c3e6820d16a2358458982a30a2a36dc57786871962266a0ddc023144e0144050c4770046289c4d280a113e22d744f08705062a01244dd86ff080e263435b8a2b0ece3ab40dd89ff00be03542ac8b831a9a2c5c2298a0b19c6176461b8f6b09420aec27584208377008c5138477134a02845ae86ff080e1c1418a876703b601247568a2b004a26ec35e86b70a06075c7688ae51b1e07dc0d1c2631c1d049e12282cc8143101c4c6854f0ae615a405089bb13fe035418c86bb0d6a1adc5158dd902072b3c43681fb100e236443881ff0e990286203856900be02fc4ff80250a9e1adc19d8b510f9a083451f8cef0d0e135c531851504ae07c41fc8db715de28ac6588a0a80bf081c7d0405183e62ae41a38b8b0a3e0b9a011c6dd004627c4028865b1445014601186dd13e21bbc6f7805100be028467d812703be288a050c0230dde37bc06180a1062a02b60f982e68143017c028857d00461b740d18f6513fe1bbc6f780c313e228542ae84770d761ad435b86fb116a22cc41880df1aaa370c08180c908a63cb461b8341057a24b451e80a1017e02b429481291f51068e3778def0186140c2b5834505d5040e37780230dba017c50a805113e2157437d88bb0ee237bc061857d1446371c08185d90bb63d9400c8c7f0ad61124637410380461b7402f8a1500a206ec4dd89f10aba1bec4598aab020622f45bb80df14ae22ec5c9890d0dde37bc35e86b5065e1c9c62585a30b52068c6df89ff1b86173425d859504f6197434c41bb80461b744f8805f0dde37bc02881bb1446079c0efc9e1142a15744c68e8506521bec45e8b77164e160439341bb8dde36846f740a188a2113c1da805d057a2d3202fc61100461b744f886ef1bde1ad40f981bb08a2113c3e482bd13c2017c4c680250ac60ca437d88b51166202c52b80df014200642478f811b1e077c70f8e1704be2b345db41df8482008c36e86ef1bde1f244f081f3121a014435e86b700ee07141b389bb040e077c739822d139e28741e6847d08f215241b440a18046) (ReplayFast.packedGroup 6 0x1b844cb4105903e053a081c0bf0a51031e2818c908037006c02881028037006c06386e10141031e081801b020a04842b980490206006c08281211a4e26540638999000a264474682e7080e25da063c1030036041409080051a4e11dc35e86b70a0615a457186db04be046c18a81dd01e60d7c634811d03b6031c050867106fe1b844c88c6b15e6202c45685850f79048650a86e11339041600d8103020a15a43088d06820b006c30881030d7604140028407041a341c050854f0dc208544bb411d94161b844cd41058036195c77e81050c2211dc05086e11336141434a8cf514723bca082c11d03f6006c081812101e6101c23b80a1020a1b842d38977029215a45a78b5d1322265c70d82db132905264cc85551a520a0c4c881df1329048600d8103080e04740fd847702360284370899912ee34a44c88ee714c5047600d810308ee221c08e811b0142041437085a7132e347c4cc411d8036040c08e8829041a028420386110d761b845ab8977132e26445ae855f0ad2079c002411d8036040c08e80f30ca61a1c46588a3112a02ec35c86b70142041437085a711da267c454876d0e6211e47d386671cca0e241188578823b006c081847706aa046c20386530d0e232c451888701761adc05081050dc2169c47689771f56267c45489990e6215540d384791cca092c14183988237140c2b4825f1c51041651186e11341032e0828994803707b40818407023a006c22881031e7a032c3ad87b28197040c480801b089e07740818f29161230e40fb807901961adc0028aa1182d006e23b810300f2032c58480bb0d761ad435b86471de619343388a550ba602cc6ba801b04021b6c29488b9037603042a78c37002a114c782800515421d3446c88db100607ec5c983470a66353c3f5401b84262a5c00d8e6b004a30dc5a884610676083412b410380461ad40a48def134604844ef811b0c8e3bcc3268a550ba6078408181530a52298c05780c1139a262c1be832314520f4c1c641538426040e08d864d040205246f7802302363bcc2e9864714aa048423b86db0a5206ec060825f1316040c4fe411b829237bc228844f03ba054c29085191e7a1b6c794816b017a076408d41dd842639aa0a9c1ed004626e410c814913de113c09089df134602ec36d8f290a4a27341e6815303ba07643298efd0cae30e4324868708ce15ac51086711426262c558882b1845054e01189b90242277c0a48f29139a0f344d1837d0db628bc2288def1e7a015c227890908ee1af435c86b50d6e02ac2cf8a09045a192450d82650ce211e40a98306845b008c4dc812113be27341e6814913460df451784511bde3cf402b844f12121af435a86b703c2286c132847902a60d84406880b0ff6200c41382cd14fa2ee420780f903ee262c2b58c388433052408e8dee8243008c0a48def08ee1eec5108a130242140c36d89ef09d2097c7358d85137227340dd84510f8a04740118a2101761d1450d8671178e28a20ddc6471de6193452a85d303b2230a090c023029204840dd844f060239aa0ddc1bb004605240908def1de6174c10985288377008c0a481211bde1eec6e889fd1442242423b86b90d6e06ec3238ef30ce229543408adf0296030450d8e9b114e27346db8a09145211f423d81d714d63dfc22288d68377113c28c8e6a824337bc4dc81bb0242114422785190a4230e479e8de7017904863dd8dd10c8e2954060812083770c044dc89a31bde1b6c10c81bb03ba30e210cc44f002a191c29487391ae106ee36d8d850156273410c852908a21f1410c81bb0e8a29540dc817084331eec5098a210d6e168c4f78a2909d20f8c3ee41bb8f7637444fe86bb0d6a262c453831901aa2b3c436880710e207dc61c41498196008c51381490ce231d40dd86db03db140c18041bb8046277c23b86bb0d6a1b6415c82bd139a30dc227846308a63bcc32689fd05b20b7417585290a9e168c6528dd10a662fe43b641498c92191c0f6844f017e1a7a09bc6470e8a11443e24121942628844fe8a290d76262c4538acf03f623644b68a1a823b175477685d28207008c4dc8a2908ee1af435b89df1cfa299c40188d905e221f42ec85971411032e174832b078102ee0dd812114aa086439d87330176032c32281030237081c2ea805f1e96194c28186db0d3601ec1408d3d0446009408d811d0291040e0dd81210176086439982c510ce017a065c0bb03d2193205dc023037602ec0908a5504ca02fc10c87331442286c2ea81031346242423b86bd0d6a1adc51481d70196277c09b89cd06fa0f4c62d8b890252235c2cf880b0f3628241b08fa708f208cc2a44137804602ec0dd812104321da408189a313be1cdc4c58323004a28a40eb87330d7a1adc53189b91cfa0d4c57281f718f2194a065c023037604840eb80bf04321ccc39d80bb1442286c52a85d50ce2040c4d184770d721ad435b875d14260aec56088d911ae2374401879b16ee199c11680cb139a04dc6d8836f06ee26e41e5841b10e636141c98c371316117c6e64137817e057c2d981368197008c05d81bb0242286c35b86710d72199c52a826504321ccc51085d508ee0d547d380cb092211e42468a090c42153c78f426594361754217847d07422822065c1bb024229540a58023017624240e98a1b046608c41aa80bf04321ccc2ea868308ee))) (q (q (ReplayFast.packedGroup 6 0x196c4f341ef83de260a0cfc72d118a2aac3a681d717b2231a0b2c287047d054e36f8f34823707a45ca40a980b2159c0b2403390de0c2401940758a2e1f7c28f864e808301b41f74031936e26b420380311376343408d80a90c9625e44d989af0aaa13a44d581ab0c4e220c5558079136202cc5454031935a01444c88031080e25e405489b3023626bc3258025060226f45ea8153069a20dc020819f18b1010639285a7024202cc03a8040849f3ca42848d84833f220c55580b31565054e274872502a6264401889790aaa23c44d58d6703560e3c3138b411886220c44785af0b620f745ac8783049d046e75280a98ae62ae4203802503b6046c2868503054a03ac0d18ca501ce36ec054816c82370b646938573157226444de840712f226ac38283150062076c3388a4b11a21e0c0cf88c51556232c3fd89ad071e26dc392835f135e017c5ea83010ab231dc5ac82b30fae0ab42db811a855b15cc3d18dbb0a4a0ab412080af1ead0d7e55c815286b3139c2924357944e26ec270898c868b074c0e38d408677260c4e2832117220f8c1588d310ed50cde46c88df10de1e0c37a861d081d0cae1548cf2863b01b43fa430f8696307a184c8bd16ee22cc5558bc4860f16bc33c8a9486072a3460242eb8ae616dc25087210a0a326c431808d02810b9e1ec81ba85bb025c17e42a58bfe3c42115c2a504550b6e4b089d88317062c2548be885b32c2400942c586620abe69582b285030d6403b421196e630fa051c3490c4d004e203801313fe08442b987050146288c51586e9067601447568e271006236416242118422028c2038e85002638ec4ff89f1142a15446ec89e114561ba415780f312c223745bb8dc70c4d08460518407002638ec6c081210146101c0098e3b131a27fc50a89e114561ba44d28211139e07ae15f8b2c814707ac4dd80a319460484515801313fe1ba45ae8d270a9e285416f8051131a2694694831901aa21b462288070d0e33b443841eb8146328c090801313fe28ac19b87050a9e2c4c5a8820d0d0e32c418840a385be009405181899a4e1f02051cd2705be263401280131bb214144ff8a2b13760354028834d106e269442b89cf00eb011c39080751b0a3ca428840138ad22d742b480130ece1bfa009cae30676028c2038ae3015229e4009807d03121f0c68b81eb194902a601285ff0c02003414382811a7a1f3a051c40705ae00942b480a30c5617fc30088631b76003414081f101d60892051cae3067629e40648a2313c215a451589bb1d5a1bac0ca80a30152331407382c511b2200c53e89a5199e1062162cd37143909963388ee081770144550806104ca00146eb82c50e4203cc04f88d718ba02ec32542c5806a0d3438285050e4a176479885970b7e146c1fe42bb8fd20aca127c553082500d601a87250ecd00d613280b301da00d4079824f000a0f4c380828317320cec5ea428380363e8a005c00b0ff100d60768265000a1c046eb8283006a0cec32540358d1200d455d8faa85072a840028dd70d121c0428287210676192c01a8f09133909961328a0e849f093c5088673141d093e127867304cb27e4131c5e3000908b61a08f388433114437140e18672038418742158722164c46342018d1e0aca0f3c03d0f1608da0ecc3e9199104860288120834f114c51641218242069c4eb875f140607642b4800513ea1ba455086fd05be00944c18a07133620dc0f380f31ac226c44608a051efa0c644b681f71a15079e09081a713ae0014374875f14061d6c5058ca30fda235c3a6861b0d0e077e5a889b083b3069c5ae89d6834f069c00241bb8dd614c20d3c1a71416328c2028407130606ec19d80491b022b8c2b9899b13ea280c1c78c43079630947d941bb880e069c5058ca3037601444cd41bb930626c418e86eb080a3c9447f82a90a7a27d428185691de2150a0d3c90113ea101c0908759140610144c1830903f226c2090c41513060484002827f13ae1bfc16b89f5061215cc50141219dde26c2050c5d514a9008e1e58d828037028400d8023014904763e28fac81af08c4117875481430014050801b01771b5c59640a1880e02ec09080d713ee26bc00d86d71612028208dc0b3069d035e06b80bb0242006c36b811b0143187c050411b82362c244c2411b80361c7c07980b3023a006c38f80f307c602cc38e811b16121ad435b899d154237f208dcadd0235047635e86b514ce2b845c4411b97da276206bc0bb13662c2408d801a8177006c0d380bb12f226b42aa80d70237046c0a940d791e2178c00d86bb0d6e1c7438f89b7136a02cc4d880f3170e11e423e896d188a235c46e880b10621e6c5bb88d51f4e035c57f40bb834e178c30881210d7602ec4bf8555159e07ec46c8f068177069c090811d0aa2178c00d80bb0d761ad435b871d0e3e02cc07983e30eae236446b88db11ba07ec3cd8b9316ee2b3c4a882c11cae23ac7af898308f213a47d38c9f078e189a0d3c6110242006c35b89af034e028438e871f154234346a241a78236006a08ec01b0142046e36b861e81430284203811d0236048435d86e1133215640f38d271d1a0b9c4ca415393761b844c84149905e315461f41219202101c012856900361b5475281db1da2363c0f88ef304c6089422780eb9f2e081c1058cd1001a03ac53c411d931a1b844bb411b93e2) (ReplayFast.packedGroup 6 0xf2c1db80c908a6266c2bb8b390cb22fcc46081d506f608b20deca05037a07bc506421b824228240478aab01be010c29a83cb1e4a032459c41ef804600645018a071ba6008c50181211412281c14c89e683770c840118a03024228244fa8a3517a62d0a0bac309004706ec50681ef1362008c6c0899a804707bc4d8802313ae05d44e2821b14161c7c114c21314c5086e0908a09140e279c32d86df185222d4579802313ae0e3c47b41ef93ce04845048a070cb6008c4eb83d9063e023c0f7899b0dbe0eaa0f7c9e702422824503865b0046275c1ec831f03de0e8443c41ef93ce04845048a070cb6008c4eb83d9063e023c5058cbb13060e645ce41df993222920dec12114121b7c28b899a8377008c4eb812114120c940f7899a80d705d41df899a80ab0e3c0dd82a91c25008e0908a090046266c36f80550d0e281c03585d9141a077c0de875d1416324c190823f16c506f602a806b09b206f4114869a84330484504831b064e26c41b68982837b08640908a09141a01ac2ec80550d0e008c4cd86df005e0a140de842b08520c545b183e70752328a10cc1211412283402a806b0bb21a1c011899b0dbe06fc3168983064e06f45b183e700de328a0dec2a5140d01ae5068a07037a282c1c5806a837b086c0908a090046266c3ae81bd037e260c19385cb0e8e04741bd83a9138a0aac39f86d5043106f62e583670eba086c503812114120154343802313361b7c30887470c7218ec1d4854f09b62f4437a89e7117622cc32d8b93155606f43588a7305262dea1b3c75d0436008c4cd812114120c6c19389b1130635242e5811d0c7613bc00683f906d9086e0908a090046266c338806b14161d7410d8367064e260c2e58cd886cf19c40358a0b02422824011899b0dbe1bd42a787b714a9086e338806b141622cc555821a86770f2c69b421b80aa1a1c3dd86d70e3e271422e88e9136101ae503812114120154343802313361014308823f0e120c840908a090dbe1cac37988b5117622cc5798b9315562524396839700d5077e148819709b200320dbc2a90b69015650383c11416015438f87ba80ab37d40ef83c114161d740db80231336048450483271306172c02a8a0c83bf28340ef8333136227141f1838c83bf008c4cd83c114161d741b383f5141a077c4e282ab1bea28140908a0919160f8c62e8ae507ba236446b837b0ff6202c7a68a4e837b0484504831506660d2c61489b1067622ca035c72519260484504808f11fe25a440481bd0366086c42e806b04e232120dec121037a28221e0c12114121c94011899b0dbe101404788ff140a328c3398a0d0782322c45a88bb11662bcc3cd8b93155625246008b711a6e2b041cb810504ee086c0dec4970379086e0c2808f029e06cc11387f311fa12da082c6670cd2190424884bd020a11fa0dbc1b71416283410d83c186420fba10dc1b7141a04845048a0b09b622ec5c98a05191619cc0dec23f0d5506de011899b078226c40908a0906360d9c3088a0d081606dc0de83a90f8a0f9c2e784a90676279c65688b30cb62a120dec75d078e10a40de863100ba1a0c3a341b78eba0d9c0db83c707ea086c32941b78542102c4c187c5083a06da205c3c102422824011899b13620c6c3ae83670dbe06fc1a584270752279c4e2865b140a30a45568c5c87830f044c1836706660fd420581b71419102e74187ba87eb1d743e28c81084a06f424e41b782422824011899b064e1d7426d836709de00344f381b70cb610ac5ce8c8b05262a9a1e0c75d06ce0cd40df8da7190213bc150800d06db0834072436782422824011899b0dbe0f0418a836706360c9c50589b113061d741f883f9037e28341f38a070b96015426d84cb09de18e44f387c5023a153c32d842d0ce20a4c2dd4055824228240df802313361b7c31d863f06da279c2a78054874322cc55583a087df281c0908a09047e21e21c6c1211412008c4cd86df071a22cc11f8c28871b0484504808f07190f7602c85cf1ce90f0650683cb07810f1e2e784ab0e8d0f0e1f983f487830484504802313361b7c0478a0713ce196c1d5c6f3073322cc1c6caab1a6e28121a0c65b0de5056e33e87768047281c1c682cb080a2834152815b004626c40908a09071a283419082a510f222cc52b8725194618441aa8c3f067603241a0877c82b70484504832110f222ec5c988b515e61b7447f8a05191619cc6008b711cca33fc0ad824b092e0e62011c12114120e345068321054a21e44598aab00460e866458808871b282c3ae87bb0dae07cc1dc8aed1a450cee4e28a5715560484504808f06760ac42da438b8ce628120f7c12114120c7c19481ef13610c86090836714120e2c4d88321015a260a1c5cd8106cf0484504899b064a0c6c1b3899b0242280c4d889d714121b744f38d61138a027c45a8299140d0d9e0908a09064e260c18d89b1064a275c18a8367013e357c4e24367916a048450486dd06ce27d40908a0913ce281c1bbc65b1eb10db60908a09011e17645068c8b0e990d9e2ba850308150d7e69f823682eb10141aa81751f662832184ca0302422824156c55d13cd05d61aa8df506fa04845048325055a22fc3c1840f0dbe0aac45a8a8305a20544124888110160d8470081c902ea02640998d410f8d0ab6503812114120c9436f823f0de50a960908a09047f)) (q (ReplayFast.packedGroup 6 0x32a0edc02b1d4907566208848834b1c541e98c4282ff101c0fc40d78a92035a07cc55101f100d6024802b006a2c2c03c801281f315544bf40d7893e16942c640858cce035c3324049810a00ac02380f30dde2404009870f0a0615a4571804915720c540188ef71d5e267404f8c6b0d4503ae04f88d6810b00ac4fb804701e600143748085002602ec16d88d7013e1aa44ce4085805627dc00286e9008e03cc4ec83d30e2a021407b8a1100f210cc01188d910063d84024854f016736340ab40858056101c4c2402b8ae6011c07982d90e1e00140598bed0092101c0188c6916c2359c0428019005631ac1ad8995127a0a4c012850d03b603ac0d18225194a05fa042c2d9008e3954392800501e6275447d8999130202141ad856d01f22dba059c573157215cc00282d9008e03cc0248407006231a45b08d670166008c43e88d911ae200c1ad8d0f12ed02ce2b980490062101c02380f305b21c3c39280050942114401280b315ca07dc10c81da831b0aec11a41758bbe05d461d404780a2101c0f581a5080a349c686834d15c61c140028bd5004a0c047988c0f031a1c84023824f0f5d06361638013017602cc3a688d715e6008c0c689f9133227ec7b186e116e106362a782c703d6063401841a5842a07542b48503080e07ac01281a50a1a03ac0ed81bb0433068c34241d5842a004c10c86ff0ae600d42a78407058e07ac018800517aa39fc0ea88d713f226644ea89fb15e603c20eac6ed004a359c73f88d9100607ec1a380cb055207540fb86571efa30e45b684530c12068c602803b198e008a10cc215080e07ac6b382c7006208642b9800517aa02cc175834f11b2200c0ed802506023b446c781a303ee0754154899912ee246c6a342198ece085620381eb1ace0b1c01880791612240405985f9000a2f541a788d910060d1c06582a903aa07dc32986571dfa00941808a3904ae1bf41b241d592b20bfc77c89d4837b13642668636831b063462241bb89620b8a042c08513a90636386857301aa0b4c4bb417595e620c42d38be30d76006c2c4415d875a1e920abc30310f9051600f8021059904f630886a30bbe008c03c871f0bb23744226850b0e8a3d3c2cd41218dbe1bd208fc0f31399021e23e84790f09008e6cf802280d70ebc6fa4023940a047c4cd8023027a282a011c087141a008c792806b138a1c7c090402380d6271438f8023136204860ab8a6280470484504808f141a008c501808713ae047c4cd814511662aac3a885d9168627d452b806b138a29f4064871f02ae15342318f26828b0484504808713ae0c9436f802314060ab437a411f824228240118a03023e260c2b08145116606f41df8a0a828b021c4eb80231406047c4c181ab024228241948561141a023c47f8aab181605d41ed814514161b7459a88b5117a22fc4378af316ee1e0c57d8215044e05745e58c8f029d05165558175079601ac4e28823075e021c5068f2505720cb4172830d031a05120bac1211412023c506811f130601ac3a88a73037605d450541bb810e275c0118a030356048450483290ac2283404788ff0dba2cd430988f3117a22fc1c88b770f061044139815d82ba065e24c8eba82eb021c01181211d6a271204dc09b05b9047e0f9806b138a0ae408f406b82ea282c043806b13ad05d604389d7141a0f4c0908a090046280c04786dd06420dfc3098751066e217a0abc1bb017d04f604389d7071e04845048325140e04845048023140619cc15688c6810f281c0438ca3141604840118a09064205d459a88b515e631d44cd86df140632f4011813d140628342f48087141631d44cd812114120c840ba8b35116a2bcc651894911662aac43f8c2b013e271447f81b30566366c0ab413d810e282c63a899b0242008c504832102ea2cd445a8ca31406283404f89c511662aac09e8c0d02af35844d8413d8242008c0438a0b1412023c651832102ea2cd44598aab141a34ac63a899b116a2bcc4a48a03185622f45bb88ff027a0cfc0d985af0c4104f60438a0b0242008c504832102ea2cd44598aab1406023c5068ca310fe0aba043c13d02ae27d450680870242282463a899b0dbe07540cb821912ba26c40ba87cb138a01f438f83a918323614231828e83ab04f40118f170c15055e09e80230a5a181a09ec0870046280c0ba8a0d027a27d40ab8d6117a207540d3cb13041a2bbc51f80c9034d07560908a09045a23640fd820d011e07540648beb147d08b66b081211412023c4718f7882af26c463a899b0242282418d86df02ea1bd44598aab010e2834047815684371dcc313413d941a05d40438121141231d44cd86df011e04f437a88b31556055e5028ac1140d021e01185d91542021c09ecc7513360484504831506360c9c4d88983041a03a409e886b0a1e36642a640878046279c6558121141231d44cd86df02ea1bd44598aab11762e4c45a8a83141a1c942028a0311fe281c32d821b13620aa404383550e3e1b6c5028c8b1b0a042c64e844f0ce229a40ab4087941a05d40908a0918ea266c36f80231916021a10dc0230faa2a820f7c5af069218a20eac3cb15dd06f60908a0906422cd20ddc1211412008c2818a35037a282c1908b351166037c55588b515e621bc36e8ca3003213d45028a03011e23fc5068cab180e06ec2fb821b179614d42998687026a) (q (ReplayFast.packedGroup 6 0x30c1d4844c81870a9c08f808905560cd407c8d0901860ed451e84510205020602282a70ce20204208841904760e8c1d780f902c60aa40ed423b823e02241e282ab01f1020602282a70ce2020408f808905560cd413380f8810301141d180f90552076c11d8081089908ee02283a301f20aa40ed8d5305ae04ac2d186d10d9607e4094858b1062235c3518a6b0311011602281db01120aa425f80f8808b011422641c388ee10820b1c3f1083210546ae8e9b00ba0dc412c823b1e020502022c67102c6047c155804501f1058e112871f07520fc404087450252058c0e185a30d46075c1fc8333080e25921fcc6c50da21b2c2ef8d770e990f361fc83cd00190a062b5854d191a118c1404459884238dc011414398c22ebc0a1841c821b0aac1e98711021a235c24086bf0d86197c32e836110221622086c2ab101620c41b08e01021a08cc27e8548889b0524225c1f90ce60622222c1b3009e1e2441c803d182910ce2d28432886f023c54444358aba13a4393857f0c5110ce2d48552861b1a4c4d042cb85960c9c186809f131909ce0478774833f09cc0cf429d91fa0a721ccc559073110be2be860a885315f424540238b3e008a210c597004510762cd80228283050401141398272008a20dc487004510662df8022882b170c011413b8276008a09fc13f004510462e080228817121401144078b8a008a1fcc60500450fde2fe802287df17ec01143e78b7a008a1eec5b900450f6e2db8022879b180c01143c98a26008a1e3c50b00450f06282802287771c7401143af8e42008a1d6c6e10e4a167460943ab8dc20e3c392859d0e5d067e157819e87431c4c21b41478e32051a042c71701090e663608434836f0c6c0db42c58e260b120c5c52103150e4637485f6871b1b742e3438b855e39fa0bac70d02e90dfe36e872a86eb016478c4239847213c21b6ce4b02910d9e3398be486cb0abc72f435d84e638821adc6e9165103866d580e0865f196c19743318e260cc21abc71318890d4e1578970869f0fdc5cd434d8dd62d2a029c6eb00a500460108010840701ec1014169804e05a21a3c50706e90d0e1f98f2a866f1c7c363432d9d820522190c35d04310c7e1288cdc862f3d54095430d9d8e047a184cec901f10c0e751813286033a240fc42f59bf61a8a175ce33023d0b9672c86a285c728cc0ed406b80d61672023c9d3062a0b644ca832712fa39644bd89d5041a0b8c07289dd0796011c0478ad306ed0b8e18a82d9132a0c9c4be8e5912f627541068047011e276c55f8c6513ba0ddc4598aab14d62e843a68023079617645ed8c2506221b6436b8dab1e3a32e20ccc2d9062a066419283270dbe27644be89dd13a60a644598aab13c625ec4ea896d13b508f636f808f05322c8c17b88b5116622f42d885af15e62aac5bb89491a5605ec0254199932e0b8c4cc8061146a066435b86bb134e0b64471808f0e9a08f446c42e3932a0ca44bb82d9062a25ea0ccc99d0aba14b4030819911660a644d04199811e0b6418a8aab01be0b8c29a80c903320afc1e442e3811e0b6418a86c91cb20f247c9875085bf168401142dd8e2a1d4216dcdab057a076c07c80eb105d0016002835684b7001412d42d9800a28c216bc0051ba10b4e0028dca84eb001413a42c3800a0b0a044c0050111029600280a4858f00145aa42bb800a22c215cc0051cf90abe0028dea855b001470442a5800a37ca142c0051c0909fe0028e1084e700146f84263800a37ba12bc0051bd1093e0028dce847f00144554235800a1e02116c0050ec508960028a12843300144844215800a277a108c0050ed107e60028a1a83d700141a941db800a26e20c4c005144105fe0028760829300145134133800a27ba097c0050af504ae00289fc81f300144d140f3800a262a065c3290ac21bd205dc09f116901e6080889c80a3001448489cd143604bc0958086808f001479689de806b00d476c8994806b0c94586897c806300144c78a2b0e3e140c0188275075200d47948c7e806b030452a87450a42191a018c5030e6d00ae00289fd19d22b3a002c0510009004e4488664800b00ac6938ea50056349c16f80cb0eb6004c002803500f200c201ac0bb006a011c079882f11b2235c40181fb013e26644ce89770aa2362445240cb84fe00aa01ac03513ca00ac00280cb06862b8a076c5e70e0d032e01a89e515c6011c07989970056032c3ad8013013e235c400803513ca101418a81491891032e01a82d713c900d6015804701e600d44f482d915861d7c6188aa90ae60014018870312fe2d844cb83e3062a027c4008d0e806b00ac01a8a97006a01e60158407004a0622024c09f11ae2aca01ac40700621bb402380f30562098c16380f912fe27b447c80d5006a008c03c800500260f8c3a88a2d11b2235c40181fb15e6202c5d185350d7613ec27c83bb12522d2441d85c9039a112c1b48069026500d6376804701e635540fd88d90c360012015c03503b62754203897d02fe00c406a8051005603b44ca804701e61bbc42b86a2806b1bbc351804903b600d2024c17f00a2011c02481db00560b1c2038d44809305fc01886eb0092032c18b804701e60df41e6805116c20b1c37782630c36084446c88d711be0bd406d80d915ce202c3c1827906c2073420380f903f61162065c17f00a2076c0248005080e) (ReplayFast.packedGroup 6 0x3bf478b8a4303ee09142a640a38c2204ac12b82c101450cee1a3814b0e220864202833b08ee199c36984f5048609b42bc847904690dce52a83bd0d0219c41e583e3054e109c08f82930e721abc09e8b5e868f225c3cd88db114234dc3578293054d0cee3888ea70cca0a9c3cd829311421aba00dc7110ce21ae400d82630506199434183e3112e174c08f88db027a2b02169c0590ce2091c18d8f530606196c274825b18e6110407a86ab00271ae400d8012821713a432d855d0c22167413189a502fe0a642dd88b505262bcc45b842c81eb0a64552810a80b30ab417a807d048e0b6418a805917b20c6c7a9899d037e0b4c131857500ae096c181806303da26646c78377054609a4459842315560cea02bc57500ae03040738d7b024603d405f42d38d020b4a02cc22500b20bd40eb8a550292098c16c824701f20c6407981bf055a19c418a837300b60a8c7a382a7040e12e42d1833d8aea07b41a3833c86e7295412380f9063203cc01dc05d007612bc2ba81ed0a45016611282d9062a016402b82d30d090dc62328a8685a701fc03e87bb1aca0fd2153c3cb07c6108c6ae811e84cb184416b87511df6235c1bd838515e6047c54a813b0b460e4a123c9b70606076c4c886df011e091c13289b3053222cc55582a705e907be0ed86df053222cc555808f159222f45bb88b515e613a42ae88f10e120d141d68949101217a434881ef009509964de824703b6023c13282a79a6e096a132c2651376076c5ec82d9037e0c0c32d89910dbe0c5446c88d710de027c7ac86f113520c5c2a78019066a0d0c153426583b62f6416c81bf048e0c0c32d89910dbe023c3ae825b1a6e23644378f590de20c5c2a785cb00ca336431f84511b69091e18181db0cb6264436f8bd905b20c541e582d306e206fc3dd875d07ea0bd41dd825b0856173c34482a1048e09943788aad15150dc618181db0cb6264436f808f05b226cc14c84e9117622cc5c98aab06e20bd4560825a86e326cc0ed808f080a0dc2169c30303b6196c4c883270dbe023c16c84050b3a26ec16989b3053213a445d88b317262aac1a2837184ee26f21b3c67d03650d160ed855d11e208f44de42d383b626ec1e583030cb6264436f8bd9011e0b6418a81bf05a60d1437888b515e60dc4211829305ea0d9c12d437183b626ec2ce89910dbe0dec712872c86a735742ba82e908a202fc0f4864e868b076c5ec82d9037e0c0c18a854f05c6155c1a242d383b62f6416c81bf07960c0c32d89910dbe0c541698f590de20c5c2a7834580320cd476982691dc10cd66c780c101cd0ba61d283a71b1d0b4e4de859d137626440ed88b515e625244598aab013e061404782d9080a0b4c138829d07da206c3f842d38e9626ec45d8b9303b60c0c32d8e250d590b362b78194854f153c171850304f300bc031803684ef17a42f387490e961ac41268271063a0a72019c8b31556177c2d3803284cf023c43f8d2119960d22132c2d90eba076c5ec81bf0ade12b403242598d121ab2123c54f05c600bc31c423b8eba2efc31f42358276008a022c12b064e2602007c671008a003c11a807f16d108d60ea806303e72d44785895c83ab28fc51c8646838b0eec21041af875e10820c6c3af0282107200bc01708c6143c223418787ba0f9c02e41578786109a0a6c3af027e0fdc09bc3730db21072093c3e9044d043618c80f280a3110c57c400f821a08540ed804503f219c422581890292172c35182ad057234dc46c87fb100604dc0ab8451001e061c4898722801f19c4086844b029201142e581f90d46062415682b91a6e23643fd81db042a200c09b815708a2237c3c188d71016236c0eb87110cea19dc09980f905b20aa41a68a7d00a2003c057814d1a72047c1be812706c1053607c821906f60ecc2078285059a05341a2405183f219c402286a30e22172c33b86110daa0f0405f85030e8a0714095837b076603542f6840f081a09e414286a7035e014422b84c482af14ac29180af0daa145c327874501f20b641cf41378b96159c2ba812b01e63b544aa811f122603e2086c0450ce2112c0a485cb043e0472022c0450d4503a616f841d094a2eca022c0450899022613b818c808b19c4022808901af029409b408984ca174a032c5031899011604480f30896052402281f9020602b407c8215044a086408f837d00ca168c2e984110482177c086867503110196338806504221cfa032c215023e02b407c837d07a604cc3888225043208d41dd81d500ca04ac12b887d02ae235c46e8455101620c45bb83611896198c123823301ad01962b580c70efe314c07488630172119459c8065085d07561dd82350daa085408f80ad01f20df41e98711055a0b641a988d911ae237446f81fb10162ddc3c18361050a346c11981630ad60d620b1c133044a086409582571952312c2a440898896052433880f702c603e4174808882c7112c0a481630312085411282110bf2047c650882d16ee2c9c09941638896052410a82250ce2168c0b180f90422075c127873f023e08d40ea8ca082c7168c07b81490ce2022610884c719ee114458082d280eb0f0453140458896011433881490206047c04482ab01f207cc28b82e9160601d46c38cf6820708442fc40c3878e1b6a040c6770cea053a022c0450ce2020406181031a721132081c0450102))))) (q (q (q (ReplayFast.packedGroup 6 0x66c7a9829909d200cc1e384cf02490076016803b003a0dec16c8315021a05fc2124125917a00cc5bb83af0c52189c2d181238bb21082086c303048e0c6c016899d0aba00ec4d28263003a0dec16c831505263d4c0bf865b053213a421388bd0b76066c5bb87290c5100b61818247063601644c9803b134a098c00e837b00ce0b6418a81bf1ea615d40868423054200b418b801904f100b618a82d900ce00741bd81bf048e0c6c01d8263134a01644c983031ea604347698ca508460a844d3855706ee22cc55580df005a0ebc0a6800d0a5a15d403e81bd024a08740f6865508a6335426a8c05084104364d383cb0786018c4cc837711662aac0764059848e0c6c4d383e30076269402c80ed98e6202202cc067048e0c6c02c899d0aea0b640df801d06f60c5446c80ed0a06018c01b82a108460a446d940ed90de091c18d8f530076098c4cc8377060501667a9803b04c6016446c886f05320c0a02ccf53003a091c18d803b134a0e241c389a704c61674476806701ee0b642028d9b181a186c4178267067e0c5c18185d901da15ac5bc865b0aba2bcc2298058807700741bd82470636269c009806705b2101401d810d11662aac7a9812318e61172091c9a7133a1c9404789930246093c40b84110e260764606887f0411048e1cd804d07390436123831b1342091c18d8c73021a055a02dc01302dd00ee3ae8eab0e8e0a8c5df4037805e00da00ec01d0076091a02bc3c116da2ed40c6401d8246091c18d89a7011e004c03382d9003a22cc55580570d6e098c3a6814b02ce018202bc05705b200744598aab116a2bcc123831b134e004c22e89931e861d741d84057803a22cc55582470636269c047801305b2267422e899300ae269438f83a90e8a3db42084057848e0c6c00e88b31556269c4ce88bb172622d4579808f05b21014384872f10121d3430a827713410076123831b02ae098c378801d133a1574181401d86060c5416c8247011e0c6c0ab8263134a019c0df805b1ea61bc42a7859d1eb20c5c0b8802f0c02015c00e405b934e3294151805a82e3019c16c81bf0c6e136c4548bdc80b7168c652881d0ef2264c1e583a50845007603382d9037e091c18d89a702ae26941318315003a168c652881d0686264a00ec2470636269c0ab89a504c63d6400c831700ce0b640df86f10a9e16740478315003a016c19a401d84d601fc476805d038209041a1863716c2264c2ec83ef07c620bc40e8efb0b5a16ac46b814f10161f9c3de8361003a160c5ba41578026019c0ab81678a0615ac77085d306b1055e18182470636269c7a988ed011e004c03380f705b210144cc83770aae1adc35d814b133a0184274874d11b2236c46e81fb17262ddc12d82c1049a189c64f8c9d0ee5052e3ae85cb0aea2c14228811c82473d4c086c65b060501ce22b853880cf091c5ec810d01f10166422888511ae11cc2b88c0d03cd009e27286b28027004c123802700770c6c63940138606091c013831b0882096c5ec80590ce20b6418a8f530cb600ec4ce8ab1002603d201dc1bf0aea00ec3418681038208ea01dc575037e3b440f68d8f054609a47a38ef30846081c2278073032602e40914027855a0bd412380f9063203cc02c867105b20c540c4806704c60524013822502fe052c0da800d0542096c0eb88af02ae23145558c5d158200ec08f85d905ae059c0b483af078e129c21041578292098c2ce872d04fe0dec1e184248297019c013817f0292098c2ce80f900b219c416c83150296235c579809f0e5a047c1bd81568297019c013817f044a05241318189055a0bd4123867105b20c5401d8427016e0f8c08f8d5d094e096c0eb8ac1115e176416b83c7035d00ee1e580b6804f019c13182f50ce2052401d837b17e623145558269004e091c07c831901e60b640df8189055a096c3428ac1095617642ba863680770b64123805901f20c6407982f5055a06240338149029606fc18a8ed30076019c768414b87960f0c08f809f11ae02de69b81f880cf091c07c831901e6016416c831514aa1a041de80670eba174475582a1001a07045e0406780b2019c78583cb05ea096c38882d9048e03e418c80f314aa06e40eb83bd03120ab433882250e9e236446d81fb172604cc27486af014a0a4c187873902960b847868653031e081c05b81708297091c07c831901e604ac16b8257029601cc30686551a3a114c66a8c030841052e16c81b9031e0e4a033c2f504b60b6412380f9063203cc52a81b903ae0ef43408189055a0c541fa8423044a0a4c033814a827b1c4462e874d027a047a0a5c7110ce21abc1b98c2080cf13a4099405985a604cc02c82d3031213a412380f906320aa410c82ad05ea19c416c8405062a096c0eb87110036052c0a4824517ee16c4033821a848b091c02c82d301f20c64079861105ae15ac1b841af87960f8c0b481af023d086e3888ac117ee235c46d85af15e62e4c4a485790d5d019e27482a90432184403383e90e9e12e446c88d711ba16bc4018af316ee09144a482d704ae086a0a5c711031213a407982190c220ab425a807f00fa19c42028a550d020ef40a581b9068e0dcc3a788d911b6237440181fb17262ddc35780a5052610b42118739080604f419d86cd0c86091409582570146358c16086270a6a0a543b9826d01b212440c8424588ca) (ReplayFast.packedGroup 6 0x10720a5c14d029627520b8c04304e9050e1dd83c108b2050c2914017802e10a403e84d1111905be2ed85df1401057e4e38c6d171105764b08c650e99056e254823882af055c4ed89d514d627720abc15713f227ec6ca89c282af17b443e89611c5629ac4e5415186d6272a0a6c7130bda0e2a0a5c9f9135e27ec1ec8d36821b2b5443e89f680cb37d408f837b03ae0f4c6418827104a202c55588490bbe0192039c6e90bea01ca020ca250d461b7c4f983771166037c2ab8a1f06aa023c27b810d02220104345847b0bd6115c26f87a0822306146d1410d84d60f545b489bc80831c5c27b86a30dbe0ddc4598a57116a0c94047890f046e0acc02087e105522d94464830501b207f417f40e38782038c6468023083a128c37240e387821494294862f0946108206bc7130bbe2d8a062c6471dc211442e98de2814b0aa47a240778d02087a032c41107760f041bd86110bb2178c210841d00ce04a410883b90f8a128c2948c8d00ca01ae75883631385010e0478ad507820eec208806b00861f141d483bd1bee1d445a185d9084210742518b5b0a4614a414080c48087023c06b87511bee029456a841107761d1403583c100ee023c3a886cb0d6e010c35f8671080a3c3c50c89050602311c564865b05320bdc59185bb117622cc45e819b02aa0a4c3b88a5716ee108c18a80e314c626d2071c65b0d22023c0bb82fd024a0d2407f883508ea125460a40d795aa10441dd874507821764210841d094e014452a815f0a52390c32840c59bae34dc4fc40a595aa10441e083bb0e8a1074047875100ae37da03bc3cb15aa01ac20883bb0782023c2ec87511bee093c1e184d1046a2952035c41107760f0404782110e860dec03385d90ea21b2c0358df703320cdc371844080cf0eec39f874304d2108420e8a6f1dad016e20883bb0782093c1e183f300de105c02d812f0a4a06ec0ae8c8d083a1344011405b88220eec1e083cd083a015e09d8a54805b031467d8b8b08a2113c02e81e500ed007604f83e311ae0b72009c09f1751002600e8009002600b406b82d8805b016c004c01d05ea075c004801300ce00b42d1804d8aea07b42928ee1061500ee0ec874d083e1d3a016c009003a04cc026801d048e098c0a482f5055a0624009806700ae00ec3528b2b176a00b201dc01d03120bd4156814904c600ec00e818905ea0ab402b801d0292098c0c48067062a096c0078b71119a2e4c356802d052600ca02bc4e509be007412380f904c6052474e811f00ce0b640df86110b3a101418a83af04b6003c5b88bf70972232c46685d905de0fa41f581fb1726225c080806d04aa21443fa80571cca0a4c14d82a70066090c1ee83c9038619a202bc46b08d233c429b847f0d9a1992026c01d048e03e4131814905ea3a7408f806705b200240df82ad0312004c18a825b001e2dc425c88cd07962e4c357829306a6108a019c1e9040e088a016c5d90bda04ac2b7850f059a038a004c2ad05ea00740a482630b3a062412380f90026019c16c8405044a00b40958009006617642ef85e90bce075c02682b307d2076446b809f023e015c00784b880af168c02b404d85b2004c00e80f902920bd4112824700ce098c15684050b3a00b409580090066177c0eb85d90312086402685a30b6216bc0d98949118a2aac22e8057023d013616c8013003a03e40a482f5044a091c0338263055a10142ce802d02560c5400480330bbe0f1c0eb85e70bd217640c4813309d205fc12d800f16e212e446688c5119e0f2c1f48b9315562ddc11386af0c521fc4149854f053a10ac21285470482044453f4033831204cc11284e90292167410c804d014a16bc01981b3129223145558ac103f100ce0c4822502921674019810c824b1a44100410d83b23034100874c814b01343128b37110a220c348868f15e62aac4a48a95181a056a026c3ad0b6232ca004c12b044a05242ce82a9080a02940268397075a06740aa81511196233446287fb17260b5400481d7058d00260c48aab03b204cc27485e700da1fd414e800903ae1aba004caab03b2179c11b87d90412177c18f81e300121e9a052c2250292062410c80f7080a029430b85e90bce0d2434883e9097219f433f8772814b08940a4859d031203dc2028059006723745bb803280b30764606874d0d1e0d2201dcbf703f100ce0c48133044a13a405280330a9e140c5b68e29176a3e7416d811e80672d4c31083c70b4615ac5b68525176a02e2016c189026613a4154821901ee14b42a885e3007600cc02c8aff16a6189c271819b005a23143fb8b6d12923b845da86490c8e02540e9877303c211443d683eb00ba02d4132872905a901662f1803b0aa222144418af315562d646be894903b22acc159869d17ea06ca019c5e30076154427480330c4e22144418af315562d646be894903b201b415987f503660a7433e85af113500ee64f8b3f075900ce2f1855109d200b44628883108625242718444805b15445558b591afa07641a4401d80ce03dc12382d9080a0c6c4d3803b0b3a098c4d28303005a26742ae801d133201847a9865b05322c8c17b8273116616c41f483eb16b20d2200ec01d048e0c6c16c8303005a267401d89a5062a3d4c454810a803b091c18d805913260b6400e83c3060600b44ce855d134e00ec4d282630b3a023c03380f7080a)) (q (ReplayFast.packedGroup 6 0x15ac05b412989d209da058c04106ca027432580b11cb504761b285df013904564db8a11139602c61f18042813b29244e340418082153c043c0290f761b543ae85cb0a460dd422880b081030ad4040830505f20ac40a3823707c20e04195823106d2021c04e40a981b221da020c0290f761b5c47485cb00521d7402085030ace148c22880a90163295408e406f80c6159c281816c8083040c014875d0b9601bc21c800916c2048409481150082287c4da89f9133e261c1f186df14f5010602084f7140226644d7898118ba2ab458640418012023c0b088b511662aac52b80df00821b7c75b88c90c8602c44de8689151502c606b8c5d14023c4c4c782c907be03543b782f9016236b2094ca25136e272c4fd898907c6388a090c0290f761b5439b411b95b22b3a08ac9d1139226a44e18e1d0d120d5a081c02907761eea071c1f50c1d035e19088ec8197267c7d2899c81871c4c5558a57166631dc198835f069901e603c8696817f0eec061409d813a05f40c840998e3e295439d813b026d019e1e4818c80cb191c0f68f288053019c065811f0d460efc10a80290132019405f80cf862a21d400440bf844a177c1e980f906fa02fc0fc800f03ae0a0c35f88d90ff62e3c5cb40bf844a177c1e9837d055607e400786830ba606240eb82830d7e236446b88dd11be1fec4058b770f060b4405f80af018e033a032c0670d4600a411283bf01f208541dd8411028615ac10880f30e860c8c032409980ce1a8c10a80cb023e0f4c1df80f906fa0aac0fc871100520894152812b05ae2d0c0d288d911ae237407981fb10162ddc1428361025208bc1198163077610441e0814d0a52030476e40678132274c04c8029011e0efc4ca89e3019626fc53889d90332157409088b31556019c2ef890b1475019e0478099019626fc01489d913c60efc4ca81990aba04844598aab14e21044014821100ce17640ae40cb8052040a05ac08f146a054c0c24099877e00a40cc8275042217e46fa80d707a6038c36f82ab06fa04540b888d911ae237c3fd886f10161e0c44082d10492032c7008361035207240f180990fb61ec405a4115811e057c50889e911b2196c7cc40e3877e00a40cc8997133a1574035817081af37d44e389931392272c4e086df0d12196c06b8b630822176403340cf844a03cc0d58219026608fc0ce81ab164e10cc20940bf8e3604b41e840b78a8a02ce2318e288117081c32a4035827605342948523018204ba014c0290b9600d428183ff0ace2c7429180b31482022c21f800d1b5602e410781150512391c19a40b3806a0ffc2e585670a06148c0148b1d187a056c31b85ff03e501c64cb856312ed011e02383291d7100d61528029077e00d410a86a301f204ac03886d9078202fc38985ed0166047c155837d07a6258446b880b040a35fa059c6d5045200a2038c3bf006a1a8c10a82a50052172c2008071023e0f4c09582bb0166047c1e980f906fa1c541dd80b711ae202c14281290046335451f40b783ae2e2201ac035042600a201ac5cb00e202dc15283bf057600d445a88bb116622fc541877101be1e0c071811b134e243c4f182e5144a28044f9898f1f62274436f865b09ee034c1be871b1102064c42a80cf19c2072c1cc830505660a5c1e78eb282370efc15d803511662aac1528156806b00d40b040e3816e00a41dd85cb077e39ac2278edd0a52038c64681bb0e8502de200802880ff0c9402340419332269c4cf8a6b134100a60148575077e00242e5804103b60ae435180f9055201fc0fc871103ae2b940fb8d1d06b101fe28183588083172c01480410a0601c62ba835880d72ab40b04041805215d415683bf0012172c03889a7121e278c4f98a25143e26f450086df0cb60ddc1548557116a22cc4058a5707ae01046fa8c690286274437b8f7514fa064c1be864301b2051a020ca0113e61b7c51283771166295c1ac83c1008201ac6b54071877e0d6400483c10032052c46c880310de05842ab82e313a6265c1a6806b83ee3472033c3c100cd00a615683bf00520ae4351806b07fe06d4389807101f203cc0ed821503f2003c0a881d7050629da038c3bf01f208541be807f023d01ae1df80f903b60624079812b12aa200c46c80b6805300a42e5806b0a060ffc2b3852308a2062c038816b0e6a3cf2038c5cb005201ac28185670a460efc1ff802503d6046c3a2815b1f1630f431b802f0bfe01c46d9411b877e172c014806b0ace218c1ff802503d6295408d80bc82a3159c281838b00c617640b6407f8b96140c2b388630e3e3c9a035c2ad077e002415d816111662aac52b814b134e278c500818f00823c4a014c3bf001206d415d8161116a202c45983bb0b9601fc1bd80291bea31a40718a550e7e06ec094815100d50586090830d0df5054663482ad1556295c0c781511a6e06ba071c3c102d605840a6852880ff0efc1e083bb004a07ac2e587430e8a038c34181bb191a1d04294862f089e1914210848900fe08aa0ddc3c1083a0534372402987820eec2e583b301c629bc0148cb5004506d61e083bb0b960ffc1f78c8d083906be4cf8987136a287c06a8e771d7d067626e85dd0c4d064e37d88b301be023c77a89f31402115c2f58c02831f278c4c7818f1379050e1e081430a49063e4e88ed514010616385874d0bbe27da0a6c02318c2) (q (ReplayFast.packedGroup 6 0x3d6007875081bb002c0bf40d1801626ea066c00b0291032e00589e0818b002c4d240c18016263205fc00b144502f60058a148157002c51540a3801627c2050c00b13fd02660078664812f003c39640958016273a049c00f10f22d8c1bf88b50b023a6203cc567057e0d3c03c4087801e024a042c9c31ac226ba040c9c91ac226d203dc00f0cfa16ac1bf4079805e2de203bca5715560f8c31e82dc80d7003c2f688b511662bcc5558c1112921cb41ad83670589016e2f68b6a802b1bd406b88b510de027c00a4057801e0b8c15d82a901ee010c1c78a4b14a2291446588c5012e200c028caab001e0f6404782f114e62ccc0c1852f01b9010e73d89d280830f6402a4035801627fc4dd898d03be0db2019c00f01be2aac27b85ed0e162a641c88d2b00f100a606f8aab011e155c27b8029022221f2018c4c100f100a65558029076e1c2a014c00f01be2aac2ab84f710fa1c2c1c8895104fa01e2011c00f190d006e00781b0803335b462b80c905fa076a00bc00f072e2bdc0ac8ce0802b1a844df400f8b3a002e00582a500321a8c0058019025600a4202800f03f2075c00a83bf03b603e400482a9002e13dc2f6801b0eba319c090811f01e60aec1f1811a803704ac2f684f70e2204cc0c4822504ae25b42748357170e236446d88dd01aa200c0fd8b9316ee1abc64f8bf10145005e005801903f204cc00a83bf0012076c0f681d7001e062401483bb020610440628225027a295427488d911b600d44018b93023e050c02986af025e07dc149834b01820adc1114015801600a4199820d00862c4c51f831107f634740ee8025023210fc089852680170efc0058567010d002e00c86a30016352c157400b9a96140c00c81db0d46089400a800b0ad6059c0508358802b00640eb81f9001e062400d82830c8e0f8c2b2811e8017009400c8225031204cc274850303b6002435181d703f2003c07c802900ee002c1dd8411017e031479e813d0d06236c5c986af052634f40b28017002a02ac5d98022802f0eec014805b02763a1a005c01901e6062409984e903b60aa40eb81f9001e08642ef80171582047c46c88d711b60f8c42b87fb10061e6c4648b9311de033406883830d5e09bc04281d1001500661df80310032269c36f8041142e2894014833316a228fc43a868709ae27cc07a867103a900c60148057069600c41dd8019134e1b7c0208a17144a10441e089f30aba196c27480c50ce229542dd83bd0372030414983930a5200cc2278138806300644d386df0082285c51289f3053222cc06f8a57137a0aa450f808f116a23243cd88311016196c2ae871700ae03dc004890f006227440288a0102de064c27b843701b223545b282c10101014602b805102cd00c64f98299117a2ddc45980df0cb6157401484050e4a1c7c01880c5140205bc0c9867109ee1c9c64f80f505821a341a4405780ae0f0420883bb0032010401480c514aa0144097803519d5015e00c898f0082006450b8a25134e31f445a89f309d2196c4de88b301be34a450082a90dbe287c04788c90e2e22f45bb8a5711761dc454185610012243c028864716da19245da8449012a078423a80a5020e03ec21a832b05fe2d940054051803227cc4d386df0082285c51280290ce21a0c52a8cbf01ea0ef434386511b660b84445810f1b21005e28180290e3e159406286db0d02005c6c2401980321efc0288411003201040148057028601ac589804302322bc2035c0510822010400c80570286153c004806b028d015e20883c10776093c1ac8a550ad600d2028c029003201440208a1100ae268436f85df0e26023c4f685410aba00244db81610f9622cc4e58aab0e3e1d34343809903da0b8471440578ad604da028c01900a200a42048213147e2c4c0628af11cd610fc3418cbf022d0146020800900a2047446c880310de05842a78a3505d602c42ae8997135a1b7c61f805300ae03240fb8bdf1dfa3df403d842e816326744f486df068101460048041011e1c7c02880570dbe032c4cb88d90aba21bc0b040578bbe1c4c00c80f7008200a4202805712d2236443781ed018a05843418cbf0a9e0d6202bc6890d221a3c78783010cb60bdc197827302f205541a4405180121c4c00c804118da26744f480b50dbe196c2818b630bb204b200cc01900520094021c333106e2da200cc3bf00860104508898914321c440478029134231f44598aab022a1c7c1d48019078210443a2805714aa1a042ec82350e9a014459240198e3e26244d08c7d1166037c55589b714321c440478d290bbe27ec00c874d0db61a1c1708d84813b08fc0b04043877e01040218a35001204bc0b088b3155602c404cc71f008200a406281ed0d0629543408cbf0e8200d44318e450219015e01483a90776107402b8d38808702640048041011e140c11f816111662aac02183cb013a07a40f88165017a032c2ef86df1582052c32d89ea817b07c42e981e90a0600a41dd80bf018a295432283bd0a52323405e836f0029052e0148ab50bbe1a1c1b282e11b0a2a4a04ec6490c9a1a0c3408cbf089e2ecc2b283650bb2177c0e240998082267436f8c6d14a6283c004808f0052140c11f816113d222cc32d8aab16c6027469b85d90e3e17e479483cb018a1b6c34087391b0a005c04c4147816210442b58142826f06b44fd412d8e3e) (ReplayFast.packedGroup 6 0x2405f80bd011e10140a9852d003606940608005117622cc5c987711556295c0a6810b023208dc113883f0fe2028c0b5865b08620294343865303ee21c417d80ff02520bda00dc52d031e002c00080d1017e02f4047815301ee028c2ae829902d6196c45d88b30ee22aac0a6810b023200f2005c001017a031400580c118fa22cc55580bf031e1f54050896d01f5002e0a98001017a02fc0518299117a2ddc4598aab11762e4c32d816b01ee023c202818f029a021c58380a102aa327c08a872702f20d22000c153031e012c51a80010012006c4ce89a100c226640058997025e069c59183cb0b462e344318daa8017012c00d8061134226744768001062a28d40c7840502a603dc4cb865b16460bdc0d485af0b62066c0bc87730cfe002a00dc0010012012c0a98d610062006c50889c713ee27a404f802680630c9c0a981ab008a26244bf8027916a0dda00dc0010012083418a804b01ba063c0478fa107f634745a88b13147e038477e868701ca335421f86470c1a19c40b48175084100060258a35031e023c0a986f5116a22ec45988bd10de2bcc5c98aab16ee0004476899d1342018408d8165132e196c3938143016219fc04b824b155d00060258a3502a61bd445e87ff1166037c52b8aab116a2a0c579818f011e10140138001013a00c450889b3130a27dc09e82a91b36060c0cc805b1812082415987d10366006c33e810907822a54057812f164100c651a81530dea22f43ff80011166295c55588b515e6063c0478031027a05340598081117a2ddc4598aab0c9626b40b281a0806328d40a986f5117a1ffc00088b301be295c555808f136e26246eb89fb055206140c1803b114a00c4087409d809628d40a986f5116a027c04e818e80eb0ebc03a40b392fe26042f181ac804f012c51a81530dea22d404f88b314ae2aac45d8b9315062bcc0c7808f080a027401080b3142226cc4f489f7027a0aa46cd81830cb6066400b806d05661fd40d9818d0cfa009a059c04b146a054c37a88b51506063c04f809d004203dc4598a5715562bcc20280b3010222cc55588bb1726023c4d6865b036102ce0258a3502a61bd4047818f116a2a0c04f809d0042070a04ec2ed1ac22d4404289c70d0e301a040cd9b03060722025c0cf031e023c20281530faa012c4ce89a11322020418486f5117622cc5c98aab023205346cd82270fe2265c274865b18e60292040c9a10a5a054c07b89970aba0a64274865b117622cc3b88aab023205346cd803d844e08dc3c3883f007a10c2025c18f009602743ea8153116a22cc5798a83013e2aac52b8021038a04f404082a91b36060c0e489e9130a196c604808d0165072609e83ad016102ce1e38d9b027a054c0b780b1138e01961d786db1e5201946c28ef304be102c08840b1829a0acc75e81b2810322d4579813d117a2ddc4598aab11762e4c04f87d5011e26cc4bc814d135a196c2748405010e06840948d370101012e3ea818f011e054c02586f50de6153c28181c90162196c4d6811d01663e0c2d38bf706010476154809f07c604720e4cf671421012e3ea808f080a054c45a88bb116622f45798a83013e2e4c5558a5716ee00840e2804b0cb627a44d6803b13d5012e09e802101ee023c0d88183033e05bc025808d9dea01ec3bb404b82de04f407b80b30096271c1d7808c832f0494007404b811e05340258349032d02ce1e3854f05d62a1c1d780b2836326cc4d684e9036209dc0f741c58faa22d45418021011e054c50881c3936e00ec50c41498ade140c17481c081b7052423740a5849a0634358406989ee023c03485ef01b62f5c29d8557087500464a28011012d008600f8021014a23c20e0c5670a0606fc1a58ed3066906f64fd855713d906d64c4856313d9031e1ca809704a20b3a046c56b0a06023406385a316e2283a063c4c9018d003e0d98579001e1ac2077c1b501dd06ee5a88a3f06722f0c61241b98bda0072014c02904a603ba09dc3af083a108409d8d2482ff027c46b880105560f8c009814704f605fa0dbc09f1e5d06d60cf8183076e089c2f8810e81df15dc0a785ab05e500ee45a88b315e62aac1d6803a80f3267c73b86a113b500ee129830701de053a01cc07907e200ec22f8038826b0dbc6468cc4824f1a3c18e818c81df046409a810f021a179c093403b857e085c1a780ee801f003c01d410b801e076202cc00f00b1002e005810a834f003c0d341b1801e0d1205ac00f016906be0078c10835b003c11e41ab80160b2a0d4c00f04e50696005832c833f003c0db400580160012082c00f02090676007819e8333003c1ad4191801e0dfa0c7c00b05850636007829c8317002c1fe4185801e16d20c1c00f0fa505fe007876a82fb003c1c8417b801e1bda0b8c00b1bb505be007838c82db003c63b416b8016371a0b3c00f15ed05960078d2a82c7003c6b441618016389a0afc00b06d905760078ae482b7002c7684083801e020a0abc00f14c905560058dd882a7002c1314151801637220a6c00f10fd052e0078b188293003c1384147801e34ca0a1c00f02f504f600789488273003c4634137801e292a096c00f092504860078b32823b003c635411b801e2f2a08cc00f1819045e0078bc8822b003c5a1411180161a12087c00f0e990436007874e820f002c1164103801e163a07dc00b1439)))) (q (q (ReplayFast.packedGroup 6 0x2acc46c88d711ba200c0fd8af316ee0eb409e862709c605dc3b980d500e60cac0d040118002075c351400f819a35845a8811f0d0e0122001c225031204cc27486a3019a1f540ed8003047e075c009811f000a177c5a98b31021d00160f68064800707b435180cd0ad62a1c08e8463023e38a422581d702ea0eba000c00102a6000c05f80ab001e0014004400f801e000c0508153017e02ac051837711662aac008803194d603ea008c153000602fc05080a306ee22cc055855716b2031452b8001000a03445558183011e042c03687e50566213c06f88b50f36012c060815f02c203540fb81fd17c233c407d81d1039a055a007c153000602fc00080a30cb61bcc45980ab000a0344047856700c6140c0ca87c300ee02541e18e2905d200ec07d804502e23d7465285d91dc2097433680a6800b1f541068b51162628fc1fd80a11dfa34743438af119aa28e40518ef30192196c2ab8357170a061c091400382a600140018009001e269c5128a0113e635841bb80bb13a1003e0018009000a003c1068d61133200045a88b13147e0fec0f68efd0d0e2bc466a8a39132e3bcc0648557194a0d5c22c8528801f000c0048005000235840188007837e00f2001c005011e10140a98011001e23b44d089a7133225dc2ad876511662aac06f8199000e29ec2f683e501a6016c0b28002800f26844cc89770eca22cc555819901be295c45a879b0ab623b4000808f009e2644085811701aa01b411b81010fca21444cb8cf1000e343c17f81f703fa2f840e881cd02ae267a007c011000a00040478153001e28944c7890f1402156c3b288b5117622cc5798a83013e2e4c3b88a5701be04f44e88d61137a27cc15480d50cb63024438832b03ee00d4069807b03261dda01aca250cb6243c3088e03143e06441a88497193a126c34386f908d9003e008800502a6003c01a82bb01ae1bd445980df009a01c432d89ad12fe016c4f2404d93f6262402d89b6806b0bb41068b5116262bbc15d8687019206dc1ab8084801f00042028035009e01640a982bb0dea22cc52b8aab03060aa445a8af3027a1e6c54181b701ae023c007865b12fe27944f58f0f01aa255460481990ce62b045b8810510e20734044400f82a61bd44598aab011e042c52b8183116a2bcc09e88bb17262a0c06b816f001e013433e84e50d56049c2dd404d83660132007c08f0216054c4f58f0f0ce62dc4007849719fd016601a8001009e054c15d86f5116a2bcc09e88bb1726035c4d6865b0c2238944da819102721a2464e8378809f08345898a3f07f630e45778d1d19aa024462783f705bd00d60478153120e06f44fd89890dea06dc45a88b313962bcc541879b1556295c06f8d61136e0aa406a818312aa067c60480c710e207dc5f0810f0bea08dc03682b30fc21fbc0d981fd19fa07440968a1880230014000808f02a606fc01e801111da26844d389991322265c1bb85570cb622d44598b5910622aac06f810b022e0404428803500f60f94535887d01520e8201ac00500b100460028001037e00f40478153006a289448789f3137a280432d82a906ee155c00b88b5117622cc5798831013e2e4c52b80df027a012c27b807b032605ec00881b3009e053c41e8851169201a4159827b19e62fc406c86ad1cca04c4394843d020500d60028001037e00f40a9803500b20184000834b037e023c0a9857503da0ba401385a3194a3b8476986710796064425c865b1e1d009e0f68575004d01c6379803700f622d445989af05c62bcc55580df09ee04f40d78a8b02fa06cc0924061811e01c432d803711e20182038c9ad13ca06e44e040618de600dc1f289a880b3012c000404d811e1fcc0c6804d0306042c0cb404d9c4a09644da404b83da0f6c02f8a36807b35841068b13147e039461c8efd087e00340c5815109d900d60478153120e06f44fd86f5036e22d445989cb15e62aac52b8d61136e00f40198253006900f60a981bd036e272c000857503da0f6c013ca370a46013410381e91ce611440884005800a006e3ea8008800b006c0138005007a269c476815300e21bd445a83e515e6264c000856700c6140c17487c306ba168c022403d80021f5400d8027000a00f44c785670a06054c4f9865b0de622d404f89d105d2018c2b187c3143e01142d18af4807b00040a9803d004a00dc32d856700c6140c0ca811d0f86270417483c31c5227ac7878673008a168c6528b2b1dc217640d18207014d0116000856700c60f0c48a8135050e003201bc2a9011e1bcc00b88b511662bcc5418aab14ae04f40108036807b023c0a988f1135a196c379807b116a22ec4598af317262aac71289b5012e1a245608d371cca17cc06d4005804e0014000403b80c60f0c0a440378216060c0464027800215bc0318503066a00dc14f834b04163d1a00dc7d502a6268448389b7144a0aa400d8027131227b42b186f5116a22cc5798aab14ae031c50c8035835e023c07740278faa2894000856f136e26841a583710ade06fc2818335023a00dc1a189ca8037268429680010c22023c0bf89cb001700141d783ef078e15bc05b400587de0f6c0378cc48003002c004800101a202fc05e808f080a054c0c78005146a02840aa86f5116622f45558a5701be2ddc087868701461c9c64f805901ee00d2002c18f0002031400580d10552) (ReplayFast.packedGroup 5 0x1fc005800700060e3c04781530022003c32d805f13ca23e45a88a3f00d61a1c26b8a390dea02d4779800d0575004600580070006000403f808f02a6241c4fd89ed0aae1bd40b188b5116616b457980290065002e001800100fe054c008800b002622d40c086f280272bcc70181368023001c005800f0cb62d4451f895d0d0e0f2c5e1880901d62702007c003071e000403f808f02a61bcc0b388b5116622fc2d68af315062aac3c1813d028a008c0b6808c8017000403f815316a228fc583895d036a2f0c0db89ca800f352c001838f000201fc1e08b51147e135c51c81d51de619c409c854f0516095a001c00113ba0044000807f02a627740018007135600dc4f140078002277403f81530de622d4579813d001e005c47a800300f606cc04f89bf1166037c55580070d9a278c6a589d500861c2c0be81248007000403f81530de622d404f89bf13ba2bcc4598a57155623d40478075020e278c4d5810b030607244ec800b13aa3194001400f8002277400780118cb6274a007c001055226ac15589bf0d9e01fc003c00100ea278c00089dd02a631944ed86730125000e000810f0e1617641e083db075e108420e8261007e18d2000c00f0006002400086a3002204ac0038b511626013c3438af1057603241ab40078022003c00180070011003e00180090002089407c86a30022003c09540118036000e0088002801b329419e40038026003400180010d46062406681531ac2076c00c812b09ee17b409981d70e16236446b81fb15e600ac07980270b462dc40fc401980021a8c001801301f207e400e85d903ae35840ed82a90ace140c031801900de0ba42a383c301ce0a346fc8ee0803b00040c480cd02a62fdc2d180270ace140c0318cc505d20f0c0378135050e00ba009c00d00021a8c07c80cd023e027c46b8013025617b4385801d0d0e2d440ed4013819a027c40087d503b6004c0ff8052801b000400680030d46075c01a8d61075e184400083c100960f6c09982bb00721764210813b19aa134c20d808b00cd00e607981db03ae07e4066844b031203e410c815315822fdc0ce88d911ae0e540fd879b06f200ac24886cd0131003600180010d46075c01a83ef078e0ebc6b0800d00fa3d2c2678bff02820b7a006c3c7075e0a3c23180e9027e050400681e9040500d600086a301f2033408f801303b61f54003804e803300e40ed85030ace0ba40df834b066a070415181f106860f2c1e1802f021a057446c81f71006088400c81130a9639cc22f80b88007000c008c2a50faa0ab2001c001044a062409984e90d4603e410c80cd080a000c09582d704ae003c0ed82a90022)) (q (ReplayFast.packedGroup 4 0x48407a86871b6619444458d9102e602c404682548007000c0558003000a0344000807f02a602fc051865b0de622cc55580cb011e0f6469b80fa800b000403f8153000602fc051865b0de622cc555808f1a96028405580bf000a00c403a40058002032c04a88e31711000e006800b000a000403f800700060e3c0a9890f031e27cc50089bd0c22196c2ab82a902ce005c4a2814b027219f41a8817b0396038a006ca2500170014000807f000e000c0478153001e002c32d89ad11f20aa41ec851d0ea621bc0f086f50c9219c402b400b801e001c001800100fe054c37988b510de2bcc54180f1004201e2002c00b000a140c000807f000e000c1c7818f13e626f42b3865b0552059c76f8ce080172894002c503000201fc0038003011e054c0058005001a003c32d89ad11f20aa41ec82e709fe1d4c0e387fb01862094020400f800e000c1c7800100fe023c0a98907183a26dc27f82a90bc20b9c3fd880310de073c66d8a7d01361bd441280fd00a100360038003000201fc04781530de6003c4378907183a13fa005c007000201fc0a98c69002a153c005800d0cb626b408e89c0801b001c5b0800118d2000c1c7807f011e054c3798ce110de007c27f400b936e04744e540078016000c1c7800100fe001c4f98a010aae380c09c40078002) (q (ReplayFast.packedGroup 3 0x6640b680048017000c1528b510d0e002c08f82bf041a28fc5e18313019206ec095807505760d5a005c0010006085407c80cd013e130a003c0030312000410a80f9043203340a98d4b055e076c15c82a90bc213fc3fd88030082209c4128af3155604dc1d5813d02da04840a380058cfa05643bb40038002054c00189a1000a00240238b07132e26641bb88b31556001a002c00313421a4c00189a70002054c37988b3155603140028999000e3a3407640078002000c4d3808f16a21a1c38580751cd100160018001011e26844d3899502a61bcc4598aab02da22fc3c188b515e60314476852d1a963a344048083179e) (ReplayFast.packedGroup 2 0x467d8b8b015a056c257844f004a017415e802d04d22dfa000c00301f200040028009042a0c8c0798b0700161a8a002c0030d46001c0058003000e04ac15281890002085407c8219019a054c0ed82b90bc213fc3fd880300aa0f5c413882515e62aac09b83ab027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2361620 : (runProg 6 (evenMask 217) (s2361620,get4 s2361620 0) p2361620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h64 h84 h100 h106 h114 h115 h117 h120 h123 h127
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2361620 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z924 u51 51),(R Z4131 u127 127),(R Z924 u51 51),(R Z924 u51 51)⟩,(R Z1585 u127 127),Z2415⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3757,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),(R Z1875 u5 5),(R u114 Z2796 114)⟩,⟨⟨Z533,Z3922,Z533,Z533⟩,Z1347,(R Z2086 u42 42),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),Z4022,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,Z2278,Z3337⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3611,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z998 84),(R Z4162 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1632,(R Z2456 u64 64)⟩,⟨⟨Z391,Z3827,Z391,Z391⟩,(R u84 Z1194 84),(R u70 Z1935 70),Z2863⟩,⟨⟨Z575,Z3953,Z575,Z575⟩,Z1385,(R u106 Z2161 106),(R u121 Z3150 121)⟩,⟨⟨Z746,(R Z4059 u120 120),Z746,Z746⟩,Z1506,Z2328,Z3388⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3651,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨(R u106 Z460 106),Z3866,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u121 Z1257 121),(R u7 Z1977 7),(R u57 Z2920 57)⟩,⟨⟨Z625,Z3980,Z625,Z625⟩,Z1413,Z2205,(R Z3206 u122 122)⟩,⟨⟨Z786,(R Z4078 u100 100),Z786,Z786⟩,Z1526,(R u106 Z2361 106),Z3437⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3703,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1097 70),(R u115 Z1784 115),Z2707⟩,⟨⟨Z503,Z3895,Z503,Z503⟩,Z1312,Z2019,(R u57 Z2953 57)⟩,⟨⟨(R u70 Z667 70),Z4000,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1450,Z2242,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z845,Z4100,Z845,Z845⟩,Z1546,Z2387,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z929 84),Z4137,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1601,(R Z2431 u127 127)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3761,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),(R (R Z1901 u69 69) u117 117),Z2808⟩,⟨⟨Z550,Z3933,Z550,Z550⟩,Z1369,(R u121 (R u106 Z2100 106) 121),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z717 71),(R Z4028 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,Z2297,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3616,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R u84 Z1002 84) u116 116),(R Z4166 u127 127),(R (R u84 Z1002 84) u116 116),(R (R u84 Z1002 84) u116 116)⟩,Z1637,(R Z2461 u64 64)⟩,⟨⟨(R u65 Z408 65),Z3831,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1220 57),(R u70 Z1944 70),Z2878⟩,⟨⟨Z580,Z3960,Z580,Z580⟩,Z1394,(R (R u106 Z2168 106) u122 122),Z3178⟩,⟨⟨Z755,Z4063,Z755,Z755⟩,Z1511,Z2333,Z3408⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3656,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1069 6),Z1693,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,Z1263,(R u71 Z1991 71),(R u57 Z2924 57)⟩,⟨⟨(R Z632 u69 69),Z3986,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1417,(R Z2220 u123 123),Z3227⟩,⟨⟨(R u1 Z798 1),(R Z4085 u117 117),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1533,(R u106 Z2366 106),Z3446⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3721,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),Z1805,Z2723⟩,⟨⟨Z510,Z3902,Z510,Z510⟩,(R Z1320 u122 122),Z2028,(R u57 Z3011 57)⟩,⟨⟨(R u70 Z674 70),(R Z4008 u120 120),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1454,(R u106 Z2252 106),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u114 (R u84 Z875 84) 114),(R Z4105 u100 100),(R u114 (R u84 Z875 84) 114),(R u114 (R u84 Z875 84) 114)⟩,Z1552,Z2392,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u115 Z937 115),(R Z4143 u120 120),(R u115 Z937 115),(R u115 Z937 115)⟩,(R Z1612 u64 64),Z2435⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3801,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),(R u6 Z1914 6),Z2815⟩,⟨⟨Z554,(R Z3938 u127 127),Z554,Z554⟩,(R Z1373 u123 123),(R u121 Z2107 121),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z727 71),Z4048,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1496,Z2302,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R u1 Z1644 1),Z2476⟩,⟨⟨Z424,Z3854,Z424,Z424⟩,(R u57 Z1229 57),(R u70 Z1951 70),(R Z2884 u64 64)⟩,⟨⟨(R Z601 u5 5),(R Z3969 u117 117),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,Z2185,(R Z3182 u64 64)⟩,⟨⟨Z763,Z4068,Z763,Z763⟩,Z1516,Z2345,Z3418⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3670,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),(R u114 (R u106 Z1736 106) 114),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z480,Z3879,Z480,Z480⟩,Z1292,(R u71 Z1999 71),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z644 6),Z3990,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u84 Z1421 84),Z2228,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z808 1),(R Z4089 u127 127),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1537,Z2371,Z3472⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3733,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),Z1823,Z2753⟩,⟨⟨Z521,Z3909,Z521,Z521⟩,Z1330,(R (R Z2060 u100 100) u120 120),(R Z3073 u64 64)⟩,⟨⟨Z682,Z4012,Z682,Z682⟩,Z1476,Z2259,Z3320⟩,⟨⟨(R u114 (R u84 Z884 84) 114),(R Z4111 u100 100),(R u114 (R u84 Z884 84) 114),(R u114 (R u84 Z884 84) 114)⟩,Z1561,Z2396,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3603,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z979 84),(R (R Z4158 u117 117) u120 120),(R u84 Z979 84),(R u84 Z979 84)⟩,Z1622,Z2442⟩,⟨⟨(R u1 Z373 1),Z3809,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1178,(R u6 Z1921 6),(R Z2832 u51 51)⟩,⟨⟨Z562,Z3947,Z562,Z562⟩,Z1378,(R u106 Z2152 106),(R u57 Z3123 57)⟩,⟨⟨Z735,Z4053,Z735,Z735⟩,Z1502,Z2324,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R u1 Z1655 1),Z2484⟩,⟨⟨(R u106 Z451 106),Z3861,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u121 Z1249 121),(R u7 Z1968 7),(R u57 Z2916 57)⟩,⟨⟨Z613,Z3975,Z613,Z613⟩,(R u84 Z1409 84),Z2195,Z3198⟩,⟨⟨Z777,Z4074,Z777,Z777⟩,Z1520,Z2357,Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3686,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1757,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z490,Z3883,Z490,Z490⟩,Z1297,(R u71 Z2004 71),(R u121 Z2944 121)⟩,⟨⟨(R u6 Z651 6),Z3996,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,Z2232,Z3302⟩,⟨⟨(R u65 Z826 65),Z4094,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1541,Z2382,Z3491⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3743,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),Z1860,Z2761⟩,⟨⟨Z528,(R Z3915 u100 100),Z528,Z528⟩,Z1342,(R u57 Z2078 57),(R Z3077 u64 64)⟩,⟨⟨(R u7 Z694 7),Z4017,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1480,Z2268,Z3328⟩,⟨⟨Z909,(R Z4127 u117 117),Z909,Z909⟩,Z1566,Z2404,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z925 84),Z4132,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1586 u127 127),Z2419⟩,⟨⟨Z315,Z3758,Z315,Z315⟩,(R u71 Z1144 71),Z1879,(R u114 Z2797 114)⟩,⟨⟨Z534,Z3923,Z534,Z534⟩,Z1348,(R u121 (R u106 Z2093 106) 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z4023,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2283,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R u84 Z999 84) u116 116),(R Z4163 u120 120),(R (R u84 Z999 84) u116 116),(R (R u84 Z999 84) u116 116)⟩,Z1634,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z396 65),Z3828,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u84 Z1200 84),(R u70 Z1938 70),Z2866⟩,⟨⟨Z576,Z3954,Z576,Z576⟩,Z1387,(R (R u106 Z2164 106) u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z749,Z4060,Z749,Z749⟩,Z1508,Z2329,Z3390⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3652,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨(R u106 Z463 106),Z3868,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u121 Z1258 121),(R u7 Z1978 7),(R u57 Z2921 57)⟩,⟨⟨(R Z627 u69 69),Z3983,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1414,Z2214,(R Z3207 u122 122)⟩,⟨⟨Z787,Z4080,Z787,Z787⟩,Z1528,(R u106 Z2362 106),Z3441⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3716,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1099 70),(R u115 Z1786 115),Z2710⟩,⟨⟨Z504,Z3896,Z504,Z504⟩,(R Z1317 u122 122),Z2022,(R u57 Z3000 57)⟩,⟨⟨(R u70 Z668 70),(R Z4005 u117 117),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1451,Z2243,(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R (R Z868 u20 20) u50 50),(R Z4101 u127 127),(R (R Z868 u20 20) u50 50),(R (R Z868 u20 20) u50 50)⟩,Z1547,Z2388,Z3503⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u115 (R u84 Z931 84) 115),Z4138,(R u115 (R u84 Z931 84) 115),(R u115 (R u84 Z931 84) 115)⟩,Z1604,(R Z2432 u127 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3762,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),(R (R Z1902 u69 69) u117 117),Z2809⟩,⟨⟨Z551,Z3934,Z551,Z551⟩,(R Z1370 u123 123),(R u121 Z2102 121),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1492,Z2299,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3617,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R u84 Z1003 84) u116 116),(R Z4167 u127 127),(R (R u84 Z1003 84) u116 116),(R (R u84 Z1003 84) u116 116)⟩,Z1638,Z2464⟩,⟨⟨(R u65 Z411 65),Z3833,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1223 57),(R u70 Z1947 70),(R Z2880 u64 64)⟩,⟨⟨Z590,Z3961,Z590,Z590⟩,Z1402,(R (R u106 Z2169 106) u122 122),(R Z3179 u64 64)⟩,⟨⟨Z758,Z4064,Z758,Z758⟩,Z1512,Z2337,Z3412⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3658,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1071 6),(R (R Z1718 u42 42) u50 50),(R (R u114 (R Z2590 u113 113) 114) u116 116)⟩,⟨⟨Z475,Z3876,Z475,Z475⟩,Z1269,(R u71 Z1993 71),(R u57 Z2925 57)⟩,⟨⟨Z633,Z3987,Z633,Z633⟩,(R u84 Z1418 84),(R Z2221 u123 123),Z3231⟩,⟨⟨(R u1 Z802 1),(R Z4086 u120 120),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,(R u106 Z2367 106),Z3469⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3722,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1110,Z1816,Z2724⟩,⟨⟨Z513,Z3903,Z513,Z513⟩,(R Z1321 u122 122),Z2033,(R u57 Z3012 57)⟩,⟨⟨(R u70 Z676 70),Z4009,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,(R u106 Z2253 106),Z3317⟩,⟨⟨(R u114 Z878 114),(R (R Z4108 u100 100) u117 117),(R u114 Z878 114),(R u114 Z878 114)⟩,Z1553,Z2393,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u115 Z939 115),Z4144,(R u115 Z939 115),(R u115 Z939 115)⟩,(R Z1613 u64 64),Z2436⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3803,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,(R u6 Z1915 6),Z2820⟩,⟨⟨Z555,Z3940,Z555,Z555⟩,(R Z1374 u123 123),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z729 71),Z4049,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1497,Z2305,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,(R u1 Z1649 1),Z2478⟩,⟨⟨Z433,Z3858,Z433,Z433⟩,(R u57 Z1231 57),Z1952,(R Z2885 u64 64)⟩,⟨⟨(R Z602 u5 5),(R Z3971 u120 120),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1406 84),Z2191,Z3186⟩,⟨⟨Z768,Z4069,Z768,Z768⟩,Z1517,(R Z2351 u42 42),Z3424⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3674,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),Z1746,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z481,Z3880,Z481,Z481⟩,Z1293,(R u71 Z2000 71),(R u57 Z2929 57)⟩,⟨⟨(R u6 Z647 6),(R Z3991 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1424,Z2229,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z811 1),(R Z4090 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1538,(R u106 Z2372 106),Z3473⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3735,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),Z1824,Z2755⟩,⟨⟨Z522,Z3911,Z522,Z522⟩,Z1334,(R (R Z2063 u100 100) u120 120),(R Z3074 u64 64)⟩,⟨⟨Z686,(R Z4013 u127 127),Z686,Z686⟩,Z1477,(R u106 Z2261 106),Z3321⟩,⟨⟨(R u114 (R u84 Z886 84) 114),(R (R Z4112 u100 100) u127 127),(R u114 (R u84 Z886 84) 114),(R u114 (R u84 Z886 84) 114)⟩,Z1562,Z2398,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3606,Z35,Z35⟩,⟨(R u84 Z982 84),(R Z4159 u117 117),(R u84 Z982 84),(R u84 Z982 84)⟩,Z1623,Z2444⟩,⟨⟨(R u1 Z376 1),Z3823,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1184 u20 20),(R u6 Z1923 6),(R (R (R Z2856 u117 117) u120 120) u127 127)⟩,⟨⟨Z570,Z3948,Z570,Z570⟩,Z1379,(R u106 Z2154 106),(R u57 Z3124 57)⟩,⟨⟨Z739,Z4054,Z739,Z739⟩,Z1503,Z2325,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,(R u1 Z1656 1),Z2485⟩,⟨⟨Z453,Z3862,Z453,Z453⟩,(R u121 Z1251 121),(R u7 Z1971 7),(R u57 Z2917 57)⟩,⟨⟨Z616,(R Z3977 u127 127),Z616,Z616⟩,(R u84 Z1410 84),Z2196,Z3199⟩,⟨⟨Z778,Z4075,Z778,Z778⟩,Z1522,Z2358,Z3433⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3689,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R Z1769 u51 51),Z2664⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,Z1298,Z2011,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3997,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1438,Z2233,Z3303⟩,⟨⟨(R u65 Z830 65),(R Z4097 u117 117),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1543,Z2383,Z3495⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),Z1866,Z2762⟩,⟨⟨Z529,Z3919,Z529,Z529⟩,Z1344,(R u57 Z2080 57),(R Z3078 u64 64)⟩,⟨⟨(R u7 Z695 7),Z4018,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,(R Z2274 u100 100),Z3331⟩,⟨⟨(R Z919 u20 20),(R Z4128 u120 120),(R Z919 u20 20),(R Z919 u20 20)⟩,Z1571,Z2409,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z926 84),(R Z4135 u117 117),(R u84 Z926 84),(R u84 Z926 84)⟩,Z1587,Z2421⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3759,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1146 71),Z1883,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z537,(R Z3929 u117 117),Z537,Z537⟩,Z1354,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4024,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2285,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3614,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R u84 Z1000 84) u116 116),(R (R Z4164 u120 120) u127 127),(R (R u84 Z1000 84) u116 116),(R (R u84 Z1000 84) u116 116)⟩,Z1635,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3829,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u120 120),(R u70 Z1940 70),Z2871⟩,⟨⟨Z578,(R Z3955 u100 100),Z578,Z578⟩,Z1388,(R (R u106 Z2166 106) u122 122),Z3158⟩,⟨⟨Z751,Z4061,Z751,Z751⟩,Z1509,Z2331,Z3403⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),(R u65 Z1681 65),(R u114 Z2586 114)⟩,⟨⟨(R u106 Z466 106),Z3873,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u121 Z1260 121),Z1979,(R u57 Z2922 57)⟩,⟨⟨(R Z628 u69 69),Z3984,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u84 Z1415 84),(R Z2217 u123 123),(R Z3209 u122 122)⟩,⟨⟨Z792,Z4081,Z792,Z792⟩,Z1531,Z2363,Z3443⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3718,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1100 70),(R u115 Z1789 115),Z2721⟩,⟨⟨Z506,Z3899,Z506,Z506⟩,(R Z1318 u122 122),Z2023,(R u57 Z3002 57)⟩,⟨⟨(R u70 Z670 70),(R Z4006 u117 117),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1452,(R Z2244 u42 42),(R Z3313 u127 127)⟩,⟨⟨(R u84 Z872 84),(R Z4103 u100 100),(R u84 Z872 84),(R u84 Z872 84)⟩,Z1549,Z2389,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u115 (R u84 Z933 84) 115),(R Z4139 u127 127),(R u115 (R u84 Z933 84) 115),(R u115 (R u84 Z933 84) 115)⟩,(R Z1609 u64 64),(R Z2433 u127 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3763,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R u6 Z1909 6),Z2810⟩,⟨⟨Z552,Z3935,Z552,Z552⟩,(R Z1371 u123 123),(R u121 Z2104 121),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z723 71),Z4030,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1493,Z2300,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3618,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,Z1639,Z2465⟩,⟨⟨Z417,Z3835,Z417,Z417⟩,(R u57 Z1225 57),(R u70 Z1949 70),(R Z2881 u64 64)⟩,⟨⟨Z596,Z3962,Z596,Z596⟩,(R u84 Z1403 84),Z2170,(R Z3180 u64 64)⟩,⟨⟨Z760,(R Z4065 u100 100),Z760,Z760⟩,Z1513,Z2339,Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3661,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R u114 Z1725 114),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z477,Z3877,Z477,Z477⟩,Z1290,(R u71 Z1994 71),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z635 6),Z3988,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u84 Z1419 84),(R Z2222 u123 123),(R Z3232 u64 64)⟩,⟨⟨(R u1 Z804 1),Z4087,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1535,(R u106 Z2368 106),Z3470⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3724,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1113 7),Z1820,Z2725⟩,⟨⟨Z516,Z3907,Z516,Z516⟩,Z1322,Z2035,(R u57 Z3015 57)⟩,⟨⟨(R u70 Z677 70),Z4010,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2255,Z3318⟩,⟨⟨(R u114 Z880 114),(R (R Z4109 u100 100) u120 120),(R u114 Z880 114),(R u114 Z880 114)⟩,Z1555,Z2394,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3598,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z942 115),Z4145,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1617,Z2437⟩,⟨⟨Z368,Z3805,Z368,Z368⟩,Z1167,(R u6 Z1918 6),Z2821⟩,⟨⟨Z556,Z3942,Z556,Z556⟩,Z1375,(R u106 Z2145 106),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z730 71),Z4050,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,Z2306,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1025 u5 5),(R u1 Z1650 1),Z2482⟩,⟨⟨(R Z443 u42 42),Z3859,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u57 Z1232 57),Z1958,(R u57 Z2914 57)⟩,⟨⟨Z607,Z3973,Z607,Z607⟩,Z1407,Z2193,Z3188⟩,⟨⟨Z771,(R Z4072 u117 117),Z771,Z771⟩,Z1518,(R Z2354 u42 42),Z3425⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3680,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1084,Z1748,(R (R u115 (R Z2643 u113 113) 115) u116 116)⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,Z1294,(R u71 Z2002 71),(R u121 Z2940 121)⟩,⟨⟨(R u6 Z648 6),(R Z3992 u100 100),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2230,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4092,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1539,(R u106 Z2374 106),Z3488⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3739,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),Z1825,Z2756⟩,⟨⟨Z526,Z3913,Z526,Z526⟩,Z1339,Z2064,(R Z3075 u64 64)⟩,⟨⟨(R u7 Z688 7),(R Z4014 u127 127),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1478,(R u106 Z2262 106),Z3324⟩,⟨⟨(R u114 Z889 114),Z4123,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1563,Z2399,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3608,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z983 84),(R Z4160 u117 117),(R u84 Z983 84),(R u84 Z983 84)⟩,Z1624,Z2448⟩,⟨⟨(R u1 Z379 1),Z3825,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1189 u20 20),(R u6 Z1925 6),Z2860⟩,⟨⟨Z573,Z3949,Z573,Z573⟩,Z1381,(R u106 Z2156 106),(R u121 Z3137 121)⟩,⟨⟨Z743,Z4055,Z743,Z743⟩,Z1504,Z2326,Z3385⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3644,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1041,(R u1 Z1659 1),Z2486⟩,⟨⟨(R u106 Z454 106),Z3863,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u121 Z1252 121),(R u7 Z1973 7),(R u57 Z2918 57)⟩,⟨⟨Z618,(R Z3978 u127 127),Z618,Z618⟩,Z1411,Z2201,Z3200⟩,⟨⟨Z781,(R Z4076 u127 127),Z781,Z781⟩,Z1523,Z2359,Z3434⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3690,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),(R Z1772 u51 51),Z2703⟩,⟨⟨Z496,Z3885,Z496,Z496⟩,Z1303,Z2016,(R u57 Z2947 57)⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1440,Z2240,Z3306⟩,⟨⟨(R u65 Z832 65),(R Z4098 u120 120),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1544,Z2384,Z3498⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),Z1869,Z2767⟩,⟨⟨Z531,Z3920,Z531,Z531⟩,Z1345,(R u57 Z2081 57),Z3097⟩,⟨⟨(R u7 Z697 7),Z4019,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,Z2276,Z3333⟩,⟨⟨(R (R Z921 u20 20) u51 51),Z4129,(R (R Z921 u20 20) u51 51),(R (R Z921 u20 20) u51 51)⟩,Z1572,Z2412,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u115 (R u84 Z928 84) 115),(R Z4136 u120 120),(R u115 (R u84 Z928 84) 115),(R u115 (R u84 Z928 84) 115)⟩,Z1590,(R Z2429 u127 127)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3760,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),Z1889,Z2806⟩,⟨⟨Z538,(R Z3931 u120 120),Z538,Z538⟩,Z1356,(R u121 (R u106 Z2098 106) 121),Z3105⟩,⟨⟨(R u71 Z714 71),(R Z4027 u117 117),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2291,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3615,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R u84 Z1001 84) u116 116),Z4165,(R (R u84 Z1001 84) u116 116),(R (R u84 Z1001 84) u116 116)⟩,Z1636,(R Z2460 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3830,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,(R u70 Z1941 70),Z2875⟩,⟨⟨Z579,Z3959,Z579,Z579⟩,Z1391,(R (R u106 Z2167 106) u122 122),Z3168⟩,⟨⟨Z752,(R Z4062 u127 127),Z752,Z752⟩,Z1510,Z2332,Z3405⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3654,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1067 6),(R Z1687 u113 113),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z468,Z3874,Z468,Z468⟩,(R u121 Z1261 121),(R u71 Z1988 71),(R u57 Z2923 57)⟩,⟨⟨(R Z630 u69 69),Z3985,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u84 Z1416 84),(R Z2219 u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u1 Z795 1),Z4082,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2365,Z3445⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3719,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),(R Z1794 u100 100),Z2722⟩,⟨⟨Z507,Z3900,Z507,Z507⟩,(R Z1319 u122 122),Z2025,(R u57 Z3003 57)⟩,⟨⟨(R u70 Z673 70),(R Z4007 u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1453,(R u106 Z2250 106),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u84 Z873 84),(R Z4104 u100 100),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1550,Z2390,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z4142 u117 117),Z935,Z935⟩,(R Z1610 u64 64),(R Z2434 u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3764,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),(R u6 Z1912 6),Z2814⟩,⟨⟨Z553,(R Z3937 u127 127),Z553,Z553⟩,(R Z1372 u123 123),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z726 71),(R Z4031 u127 127),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1494,Z2301,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,Z1640,Z2467⟩,⟨⟨Z421,Z3837,Z421,Z421⟩,(R u57 Z1226 57),(R u70 Z1950 70),(R Z2883 u64 64)⟩,⟨⟨Z599,Z3963,Z599,Z599⟩,Z1404,Z2177,(R Z3181 u64 64)⟩,⟨⟨Z761,Z4067,Z761,Z761⟩,Z1514,Z2343,Z3417⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3663,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1074 6),(R u114 (R u106 Z1727 106) 114),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,Z1291,(R u71 Z1997 71),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z642 6),Z3989,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1420,Z2223,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z806 1),Z4088,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1536,Z2369,Z3471⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3725,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),Z1821,Z2726⟩,⟨⟨Z519,Z3908,Z519,Z519⟩,Z1328,Z2039,Z3052⟩,⟨⟨(R u70 Z679 70),Z4011,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1475,Z2256,Z3319⟩,⟨⟨(R u84 Z882 84),(R Z4110 u100 100),(R u84 Z882 84),(R u84 Z882 84)⟩,Z1560,Z2395,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z978 84),(R Z4146 u127 127),(R u84 Z978 84),(R u84 Z978 84)⟩,Z1620,Z2439⟩,⟨⟨(R u1 Z370 1),Z3806,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1172,(R u6 Z1920 6),(R Z2829 u51 51)⟩,⟨⟨Z557,Z3943,Z557,Z557⟩,Z1376,(R u106 Z2150 106),(R u57 Z3122 57)⟩,⟨⟨(R u71 Z732 71),(R Z4051 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,Z2323,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1027 u5 5),(R u1 Z1653 1),Z2483⟩,⟨⟨Z448,Z3860,Z448,Z448⟩,(R u121 Z1246 121),(R u7 Z1967 7),(R u57 Z2915 57)⟩,⟨⟨Z612,Z3974,Z612,Z612⟩,Z1408,Z2194,Z3193⟩,⟨⟨Z775,(R Z4073 u120 120),Z775,Z775⟩,Z1519,(R u106 Z2356 106),Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3684,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1751,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z487,Z3882,Z487,Z487⟩,Z1295,(R u71 Z2003 71),(R u121 Z2941 121)⟩,⟨⟨(R u6 Z650 6),Z3995,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1429,Z2231,Z3237⟩,⟨⟨(R u65 Z824 65),Z4093,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1540,Z2379,Z3489⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3742,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),Z1852,Z2757⟩,⟨⟨Z527,Z3914,Z527,Z527⟩,Z1341,(R u57 Z2076 57),Z3076⟩,⟨⟨(R u7 Z691 7),Z4016,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1479,(R u106 Z2265 106),Z3325⟩,⟨⟨Z898,Z4124,Z898,Z898⟩,Z1565,Z2401,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3610,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z985 84),(R (R Z4161 u117 117) u127 127),(R u84 Z985 84),(R u84 Z985 84)⟩,Z1626,Z2450⟩,⟨⟨(R u1 Z386 1),Z3826,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1191,Z1926,Z2862⟩,⟨⟨Z574,Z3951,Z574,Z574⟩,Z1382,(R u106 Z2158 106),(R u121 Z3138 121)⟩,⟨⟨Z745,(R Z4058 u117 117),Z745,Z745⟩,Z1505,Z2327,Z3386⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3645,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1053 u69 69) u117 117),(R u65 Z1670 65),Z2487⟩,⟨⟨(R u106 Z457 106),Z3864,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u121 Z1255 121),(R u7 Z1976 7),(R u57 Z2919 57)⟩,⟨⟨Z622,Z3979,Z622,Z622⟩,(R u84 Z1412 84),Z2203,(R Z3205 u122 122)⟩,⟨⟨Z784,Z4077,Z784,Z784⟩,Z1525,(R u106 Z2360 106),Z3436⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3692,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1095 70),Z1783,Z2704⟩,⟨⟨Z500,Z3886,Z500,Z500⟩,Z1309,Z2017,(R u57 Z2950 57)⟩,⟨⟨(R u70 Z664 70),Z3999,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1444,Z2241,Z3309⟩,⟨⟨(R Z840 u113 113),Z4099,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1545,Z2385,Z3500⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R Z1874 u5 5),Z2768⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,Z1346,(R u57 Z2083 57),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u7 Z700 7),(R Z4020 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1485,Z2277,Z3335⟩,⟨⟨(R (R Z922 u20 20) u51 51),Z4130,(R (R Z922 u20 20) u51 51),(R (R Z922 u20 20) u51 51)⟩,(R Z1584 u127 127),Z2413,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2361620 ok2361620)
