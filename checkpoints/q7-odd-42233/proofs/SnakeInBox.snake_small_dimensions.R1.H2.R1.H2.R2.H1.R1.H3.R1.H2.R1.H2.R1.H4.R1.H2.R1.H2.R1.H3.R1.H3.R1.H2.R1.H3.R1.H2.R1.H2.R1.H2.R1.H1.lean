import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2476223 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 1044928033423917192) (lf 139653278580836) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14832738501) (lf 59930565189709)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (lf 132504104607913) (lf 122060287819926) (lf 13577312605488510795824)) (node (node (lf 720660063086346376) (lf 16912449543) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810909) (lf 121510733455517) (lf 17249050813)) (node (node (lf 123708011454617) (lf 116560312827956) (lf 123708011454617) (lf 123708011454617)) (lf 97926681079912863791333380) (lf 7181459491) (lf 3260685))) (node (node (node (lf 565253) (lf 3473749) (lf 565253) (lf 565253)) (lf 7315234859) (lf 14966972619) (lf 139104127639781)) (node (node (lf 1812127763) (lf 11274616837) (lf 1812127763) (lf 1812127763)) (lf 3557072917) (lf 16711885001) (lf 9445818464107209818288)) (node (node (lf 119857371906203) (lf 14227767313) (lf 119857371906203) (lf 119857371906203)) (lf 8523341879) (lf 69825364451407) (lf 141304358756543)) (node (node (lf 29139809902627) (lf 131953610063926) (lf 29139809902627) (lf 29139809902627)) (lf 1630403) (lf 15973810374) (lf 3424537))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 132505178595529) (lf 9298226494919463764140)) (node (node (lf 83417800140907063963435012) (lf 15704563818) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362526761) (lf 104576584825608357357961242) (lf 2039989)) (node (node (lf 12684861589) (lf 17046683665) (lf 12684861589) (lf 12684861589)) (lf 1144019320927797406) (lf 17114587343) (lf 141304224751841)) (node (node (lf 8412490009117514285188) (lf 123158724870216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 58829979623499) (lf 132506789388457) (lf 3227943))) (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 51132995624981) (lf 17114734831)) (node (node (lf 87421443301523) (lf 13422362631) (lf 87421443301523) (lf 87421443301523)) (lf 11585104751533025017882) (lf 68725718605901) (lf 8389615707)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 5033746499) (lf 123709890961617) (lf 3219847)) (node (node (lf 2751782949) (lf 125358956118106) (lf 2751782949) (lf 2751782949)) (lf 1053962173263995074) (lf 109412288176133265261609034) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 25841543503907) (lf 139653681234026) (lf 25841543503907) (lf 25841543503907)) (lf 1695823) (lf 68727060930661)) (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 53332287332377) (lf 132507192107217)) (node (node (lf 972865490711117960) (lf 10200743953) (lf 972865490711117960) (lf 972865490711117960)) (lf 139101174472861) (lf 139103322218709) (lf 69827243532351)) (node (node (lf 1335331) (lf 128654940913716) (lf 1335331) (lf 1335331)) (lf 7822338331541218279556) (lf 59930162520101) (lf 3211535))) (node (node (node (lf 1613957) (lf 3359067) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 16040845519) (lf 139104127639725)) (node (node (lf 10403094675) (lf 12214902838) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 123709622493337) (lf 974947)) (node (node (lf 6241361947) (lf 15033171985) (lf 6241361947) (lf 6241361947)) (lf 69823216672799) (lf 123710025195727) (lf 1153061708313116862)) (node (node (lf 55528357437477) (lf 109964048269376) (lf 55528357437477) (lf 55528357437477)) (lf 44535120437257) (lf 15973531814) (lf 3277083))) (node (node (node (lf 237585) (lf 3424613) (lf 237585) (lf 237585)) (lf 4228243499) (lf 132506252353737) (lf 62129856929871)) (node (node (lf 117108257235091) (lf 2031749) (lf 117108257235091) (lf 117108257235091)) (lf 4362510361) (lf 122060556427466) (lf 1876181)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (lf 106115691323553) (lf 53332690051105) (lf 141304224555201)) (node (node (lf 10846928735012479320070) (lf 16644636744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12175328513094859710530) (lf 132506789159081) (lf 3309867))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (lf 62125695688745) (lf 12544200349672429731860) (lf 140203907735727)) (node (node (lf 10671562903) (lf 14630469639) (lf 10671562903) (lf 10671562903)) (lf 1548349) (lf 53332555767837) (lf 1040507)) (node (node (lf 53328528793625) (lf 116559507521576) (lf 53328528793625) (lf 53328528793625)) (lf 13624729795) (lf 123709622460577) (lf 3350935)) (node (node (lf 2751766537) (lf 138553095848026) (lf 2751766537) (lf 2751766537)) (lf 7315497035) (lf 131407546245323) (lf 3440955)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (node (lf 7181000739) (lf 16913465468) (lf 7181000739) (lf 7181000739)) (lf 7449731147) (lf 68727060930605)) (node (node (lf 663569) (lf 3441023) (lf 663569) (lf 663569)) (lf 3691405347) (lf 1549287205720621080) (lf 132507057856721)) (node (node (lf 6107144219) (lf 12080021521) (lf 6107144219) (lf 6107144219)) (lf 1135011022027194524) (lf 9298154428528259072156) (lf 69826438225983)) (node (node (lf 2886000675) (lf 139650057355316) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 1603336999258325028) (lf 3326223))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (lf 12684992683) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 29138736029715) (lf 14227767301) (lf 29138736029715) (lf 29138736029715)) (lf 12752183462) (lf 136903761928345) (lf 1007699)) (node (node (lf 85837127663781805736280084) (lf 15704342545) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117039) (lf 15101321375) (lf 141304359002337)) (node (node (lf 88255274378863047984037892) (lf 125357211287616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12101460473106039078920) (lf 15638241449) (lf 3211553))) (node (node (node (lf 630813) (lf 3391851) (lf 630813) (lf 630813)) (lf 11879702695) (lf 8855446076609906933904) (lf 69826438324303)) (node (node (lf 117108525703317) (lf 17046741118) (lf 117108525703317) (lf 117108525703317)) (lf 1405158271601672216) (lf 122060489179290) (lf 8523800631)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 1153027620231151792) (lf 12986944728738600517712) (lf 141303419248833)) (node (node (lf 100617059377319) (lf 123159530176596) (lf 100617059377319) (lf 100617059377319)) (lf 120410282221763) (lf 61030211084387) (lf 3309873))) (node (node (node (lf 647199) (lf 3473779) (lf 647199) (lf 647199)) (lf 91882494649641645356941328) (lf 14832836821) (lf 140203773485263)) (node (node (lf 12282159251) (lf 15301640199) (lf 12282159251) (lf 12282159251)) (lf 8389140541) (lf 68725718556701) (lf 2072701)) (node (node (lf 87046200935750735069642768) (lf 128654135607336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55530236715075) (lf 9445746397716005191840) (lf 3547567)) (node (node (lf 97318121824393) (lf 131956428636256) (lf 97318121824393) (lf 97318121824393)) (lf 7315628109) (lf 130857723322538) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 14027448519) (lf 132507057873125)) (node (node (lf 1712273) (lf 1106053) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 14564368537) (lf 132506789224625)) (node (node (lf 120407194837147) (lf 12885426193) (lf 120407194837147) (lf 120407194837147)) (lf 8523358271) (lf 69825498701915) (lf 14093884496544365527102)) (node (node (lf 11476967587) (lf 119858981978166) (lf 11476967587) (lf 11476967587)) (lf 13893181639) (lf 16040927431) (lf 3227925))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 62128917192777) (lf 9298240007368016167116)) (node (node (lf 46732801122323) (lf 15033475168) (lf 46732801122323) (lf 46732801122323)) (lf 104465886920854) (lf 51133398278171) (lf 13651140118577370775602)) (node (node (lf 14832345243) (lf 2031633) (lf 14832345243) (lf 14832345243)) (lf 864796144030826654) (lf 17114587355) (lf 141304358969537)) (node (node (lf 99517413531813) (lf 138551351017536) (lf 99517413531813) (lf 99517413531813)) (lf 8560262142083443769480) (lf 16712016073) (lf 3178789))) (node (node (node (lf 1679505) (lf 3309933) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 6107586627) (lf 16175194347)) (node (node (lf 1237015) (lf 12080021511) (lf 1237015) (lf 1237015)) (lf 4093992987) (lf 53332555816989) (lf 141303956185305)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 1153027620096835744) (lf 12986944727638820388896) (lf 9482761497348356702400)) (node (node (lf 12282290339) (lf 16644735060) (lf 12282290339) (lf 12282290339)) (lf 129207314800843) (lf 59930565173291) (lf 3424565))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 14966907031) (lf 9372026984762365821102)) (node (node (lf 2214797333) (lf 16107044871) (lf 2214797333) (lf 2214797333)) (lf 8389107757) (lf 139103322218715) (lf 14020088513050138345532)) (node (node (lf 123705863954585) (lf 139649252048936) (lf 123705863954585) (lf 123705863954585)) (lf 55530505183301) (lf 7181475939) (lf 3227913)) (node (node (lf 128104984289445) (lf 128658162139236) (lf 128104984289445) (lf 128104984289445)) (lf 15906480331) (lf 1941613) (lf 3195205))))) (node (node (node (node (node (lf 548883) (lf 3375433) (lf 548883) (lf 548883)) (node (lf 1044931881915957384) (lf 131957099724906) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15906480325) (lf 59930565189677)) (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 14899789974) (lf 1657386792661942320)) (node (node (lf 972865490711134356) (lf 16912539772) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557138605) (lf 139103053766861) (lf 141304224653533)) (node (node (lf 7084274890716363292816) (lf 119858847760436) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 97926681115943859833552900) (lf 13060772240729089523746) (lf 3293453))) (node (node (node (lf 1122437) (lf 3490133) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 16040714443) (lf 130307900350669)) (node (node (lf 5570256915) (lf 11275378728) (lf 5570256915) (lf 5570256915)) (lf 11363464594523139899412) (lf 14564270233) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 14228267092) (lf 1286173) (lf 1286173)) (lf 8523341871) (lf 69825364451359) (lf 140754603065566)) (node (node (lf 55528088969251) (lf 16644489270) (lf 55528088969251) (lf 55528088969251)) (lf 1695943) (lf 15973810342) (lf 3162395))) (node (node (node (lf 6198790635083801870468) (lf 3162467) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 132506252353743) (lf 9298240007367613317292)) (node (node (lf 83418980732527781374738436) (lf 16107044869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362526745) (lf 104576584825608357357895706) (lf 2072805)) (node (node (lf 14832345237) (lf 17046839422) (lf 14832345237) (lf 14832345237)) (lf 1581121) (lf 17114587295) (lf 141304224751809)) (node (node (lf 8412526040113556504708) (lf 125357748158536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 58829979639883) (lf 128108474212521) (lf 3424553))) (node (node (node (lf 1679533) (lf 3375473) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 46734814781461) (lf 16175194319)) (node (node (lf 100615582834835) (lf 13422878792) (lf 100615582834835) (lf 100615582834835)) (lf 11585104751533024952346) (lf 68725718605853) (lf 1024123)) (node (node (lf 14966841503) (lf 100066832859176) (lf 14966841503) (lf 14966841503)) (lf 5570650179) (lf 141302345474265) (lf 3227907)) (node (node (lf 3288670247) (lf 128657491050586) (lf 3288670247) (lf 3288670247)) (lf 5436448843) (lf 109412288176133265261609002) (lf 3178809)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 3020251171) (lf 16644964464) (lf 3020251171) (lf 3020251171)) (lf 5436465227) (lf 62129722662989)) (node (node (lf 139273) (lf 3359103) (lf 139273) (lf 139273)) (lf 434227) (lf 48933972287513) (lf 132507192074417)) (node (node (lf 1269787) (lf 10201735192) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 123709890928797) (lf 69826975227999)) (node (node (lf 2885984291) (lf 131953475846196) (lf 2885984291) (lf 2885984291)) (lf 8412634141899923931268) (lf 59930162274341) (lf 3244303))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (lf 90673421238059478307651620) (lf 8781650092566125297862) (lf 139104396091621)) (node (node (lf 10403111059) (lf 12885991488) (lf 10403111059) (lf 10403111059)) (lf 7986470967) (lf 136904298930377) (lf 974931)) (node (node (lf 2214830101) (lf 15033573472) (lf 2214830101) (lf 2214830101)) (lf 106115691372719) (lf 140202833862875) (lf 140203706269886)) (node (node (lf 55528894308389) (lf 116561118134336) (lf 55528894308389) (lf 55528894308389)) (lf 12101460473106039095364) (lf 16175145189) (lf 3490077))) (node (node (node (lf 368657) (lf 3457381) (lf 368657) (lf 368657)) (lf 7449468971) (lf 8265082710607389065360) (lf 62129856929839)) (node (node (lf 99516339626131) (lf 16912449541) (lf 99516339626131) (lf 99516339626131)) (lf 3557105689) (lf 999920078253801626) (lf 1876149)) (node (node (lf 4228112411) (lf 105563317338136) (lf 4228112411) (lf 4228112411)) (lf 141300197744801) (lf 53332690018385) (lf 141303956250849)) (node (node (lf 96218610196643) (lf 138551887888456) (lf 96218610196643) (lf 96218610196643)) (lf 113813212455107) (lf 136904835670185) (lf 3457325))) (node (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (lf 62125695672361) (lf 12544182333624451366932) (lf 17114718443)) (node (node (lf 12282175639) (lf 14630838362) (lf 12282175639) (lf 12282175639)) (lf 4362575925) (lf 68725987057741) (lf 8255266907)) (node (node (lf 53328528777241) (lf 119858042454056) (lf 53328528777241) (lf 53328528777241)) (lf 111063963566275) (lf 141302345441441) (lf 3449251)) (node (node (lf 10920688686960707141640) (lf 139652607492186) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5436448837) (lf 131407546245291) (lf 3473723)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 17047683198) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7449731143) (lf 68726792429645)) (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (lf 3691405331) (lf 15101272277) (lf 132507057856689)) (node (node (lf 6107160603) (lf 12080783412) (lf 6107160603) (lf 6107160603)) (lf 1564735) (lf 9298167940976408625308) (lf 14093884496544902529118)) (node (node (lf 6644129827) (lf 105565330604086) (lf 6644129827) (lf 6644129827)) (lf 1468216364241534982) (lf 13134568224772871192612) (lf 3522835))) (node (node (node (lf 1122439) (lf 3277151) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 46730922074131) (lf 14228168788) (lf 46730922074131) (lf 46730922074131)) (lf 12752183446) (lf 9150593986187708924056) (lf 811091)) (node (node (lf 10805813403) (lf 15704662122) (lf 10805813403) (lf 10805813403)) (lf 140200686117023) (lf 140202833862863) (lf 141304359002305)) (node (node (lf 99517145063587) (lf 128655746220096) (lf 99517145063587) (lf 99517145063587)) (lf 128107132035271) (lf 16712081641) (lf 3277089))) (node (node (node (lf 630829) (lf 3441003) (lf 630829) (lf 630829)) (lf 12819243183) (lf 6107603027) (lf 69826438324271)) (node (node (lf 7822122132367603810436) (lf 10200743943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228358171) (lf 1810525) (lf 17249018089)) (node (node (lf 10805829783) (lf 123155503644696) (lf 10805829783) (lf 10805829783)) (lf 1153027620231151776) (lf 12986944728738600517664) (lf 9482770506747171700960)) (node (node (lf 11745435815) (lf 125358553464916) (lf 11745435815) (lf 11745435815)) (lf 129207314784459) (lf 61030211084363) (lf 3326257))) (node (node (node (lf 647215) (lf 3539315) (lf 647215) (lf 647215)) (lf 132503030849709) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 12282224791) (lf 15301927012) (lf 12282224791) (lf 12282224791)) (lf 4094074925) (lf 105180088500219139439820828) (lf 1711436586065690716)) (node (node (lf 106113677910173) (lf 131952670539816) (lf 106113677910173) (lf 106113677910173)) (lf 46734412128323) (lf 9445746397716005126304) (lf 3383707)) (node (node (lf 128104984289447) (lf 16644833376) (lf 128104984289447) (lf 128104984289447)) (lf 14027432139) (lf 1071986469458493610) (lf 3375425)))) (node (node (node (node (lf 73733) (lf 3375445) (lf 73733) (lf 73733)) (lf 95669055742114) (lf 14966989007) (lf 139104396091627)) (node (node (lf 1204243) (lf 1187973) (lf 1204243) (lf 1204243)) (lf 29140480991253) (lf 15101272265) (lf 9445818464107210014928)) (node (node (lf 120407060603027) (lf 12886089792) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956087) (lf 53332690034719) (lf 14093884494345342271550)) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (lf 13893181639) (lf 16040927399) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 101553310987325458780586000) (lf 9298240007368016167084)) (node (node (lf 46731190542357) (lf 15301640197) (lf 46731190542357) (lf 46731190542357)) (lf 4362526773) (lf 52232909905995) (lf 2072825)) (node (node (lf 10805813397) (lf 2031761) (lf 10805813397) (lf 10805813397)) (lf 1144019871287656622) (lf 14967070879) (lf 141304358904033)) (node (node (lf 125905692598437) (lf 139650862661696) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443753096) (lf 16712016041) (lf 3227941))) (node (node (node (lf 1286277) (lf 3342701) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 6107586579) (lf 140203907735787)) (node (node (lf 30238650343447) (lf 12080701492) (lf 30238650343447) (lf 30238650343447)) (lf 4228276251) (lf 51133398294605) (lf 140754200363224)) (node (node (lf 12819095707) (lf 16644243480) (lf 12819095707) (lf 12819095707)) (lf 1597507) (lf 123710025212113) (lf 3162371)) (node (node (lf 12282355879) (lf 138552693194836) (lf 12282355879) (lf 12282355879)) (lf 129207314768067) (lf 61030076801099) (lf 3522869))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 14899937478) (lf 1974385)) (node (node (lf 84628054144109948558278664) (lf 16107233392) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8389107741) (lf 123709890977949) (lf 1711436585126035516)) (node (node (lf 123708011454623) (lf 100067638165556) (lf 123708011454623) (lf 123708011454623)) (lf 55531042054213) (lf 6778806339) (lf 3178765)) (node (node (lf 128104984289417) (lf 131956697071716) (lf 128104984289417) (lf 128104984289417)) (lf 14027432133) (lf 62129722712165) (lf 3227973))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1044931881915941000) (lf 16644915306) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15906611405) (lf 68726792478797)) (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 1777753) (lf 1657386792527724592)) (node (node (lf 972861642219094152) (lf 17046683655) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557138589) (lf 139103053766813) (lf 1153060608667254972)) (node (node (lf 8264866511433774596240) (lf 123157382692916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377215173) (lf 1876069) (lf 3326221))) (node (node (node (lf 1220741) (lf 3277145) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 14966972615) (lf 130307900350637)) (node (node (lf 82814444134824463330082835) (lf 12080021509) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148056213) (lf 16711884953) (lf 9445818463007429755056)) (node (node (lf 2214830107) (lf 14630469649) (lf 2214830107) (lf 2214830107)) (lf 8523341855) (lf 12913153249393756454942) (lf 140754603065534)) (node (node (lf 55528894275619) (lf 138550679928886) (lf 55528894275619) (lf 55528894275619)) (lf 1646665) (lf 15570878630) (lf 3195163))) (node (node (node (lf 7379382255801213173892) (lf 3375461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719403) (lf 132505178579145) (lf 1957999)) (node (node (lf 86321931657363) (lf 16107217008) (lf 86321931657363) (lf 86321931657363)) (lf 3691323417) (lf 104576584816600607743361050) (lf 2072789)) (node (node (lf 14832607389) (lf 92369177608216) (lf 14832607389) (lf 14832607389)) (lf 11806208975238779502624) (lf 1843297) (lf 141304224686305)) (node (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (lf 58829979607107) (lf 136905372803273) (lf 3162411))) (node (node (node (lf 918828892453732484) (lf 3408241) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450033) (lf 48933972254741) (lf 16175194287)) (node (node (lf 10268893331) (lf 14227767303) (lf 10268893331) (lf 10268893331)) (lf 11585104750432842235930) (lf 53332555767885) (lf 8523833451)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6644392003) (lf 123709890896033) (lf 3293443)) (node (node (lf 2751782921) (lf 131956025983066) (lf 2751782921) (lf 2751782921)) (lf 5167996997) (lf 109412288167125515646877738) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 138554572243056) (lf 7181017131) (lf 7181017131)) (lf 6376005711) (lf 62129722662957)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (lf 3557187619) (lf 53332287234073) (lf 141303419363505)) (node (node (lf 2080612379) (lf 11274616849) (lf 2080612379) (lf 2080612379)) (lf 139100905971869) (lf 139103322218701) (lf 69826975227967)) (node (node (lf 3422855203) (lf 16644472884) (lf 3422855203) (lf 3422855203)) (lf 8412670170696942895236) (lf 1603340847750594628) (lf 3260687))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (lf 11879686315) (lf 1712209) (lf 132507057823949)) (node (node (lf 84672462880915) (lf 13422362629) (lf 84672462880915) (lf 84672462880915)) (lf 93696104730988573316399126) (lf 123709622395033) (lf 974899)) (node (node (lf 4093911069) (lf 15301640209) (lf 4093911069) (lf 4093911069)) (lf 106115691372703) (lf 15101321423) (lf 141304359002361)) (node (node (lf 55528894341157) (lf 119859653066816) (lf 55528894341157) (lf 55528894341157)) (lf 12101460469257547055112) (lf 16712016101) (lf 3522845))) (node (node (node (lf 630801) (lf 3506533) (lf 630801) (lf 630801)) (lf 7449600047) (lf 8855378520966094717072) (lf 69826572574799)) (node (node (lf 117108525670547) (lf 16912523388) (lf 117108525670547) (lf 117108525670547)) (lf 4362412057) (lf 122060556427418) (lf 1745077)) (node (node (lf 6375596059) (lf 109961363914776) (lf 6375596059) (lf 6375596059)) (lf 106115557105825) (lf 53332689952801) (lf 141303956250817)) (node (node (lf 100616656707747) (lf 139651399532616) (lf 100616656707747) (lf 100616656707747)) (lf 120410416455883) (lf 9150666052578913616040) (lf 3178801))) (node (node (node (lf 647175) (lf 3391859) (lf 647175) (lf 647175)) (lf 62126769446953) (lf 12544200348022960848916) (lf 16040943823)) (node (node (lf 100615985488019) (lf 15033171975) (lf 100615985488019) (lf 100615985488019)) (lf 4362575917) (lf 68725987057693) (lf 1007723)) (node (node (lf 53330676293657) (lf 123156577386536) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 9445746397716005191888) (lf 3482023)) (node (node (lf 97318121824421) (lf 125359358771296) (lf 97318121824421) (lf 97318121824421)) (lf 7315529805) (lf 130307900137643) (lf 3506491)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 139654889193596) (lf 129204361732267) (lf 129204361732267)) (lf 7449862223) (lf 68726792429613)) (node (node (lf 1319057) (lf 3506559) (lf 1319057) (lf 1319057)) (lf 417827) (lf 14564368585) (lf 141303419347153)) (node (node (lf 6107127827) (lf 12214255633) (lf 6107127827) (lf 6107127827)) (lf 4362592311) (lf 1826911) (lf 14093884496544902529086)) (node (node (lf 87650737709102135901454371) (lf 109963377180726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13490512067) (lf 1603340847750348836) (lf 3178773))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 29139004465171) (lf 14630821978) (lf 29139004465171) (lf 29139004465171)) (lf 12282282134) (lf 1794139) (lf 811059)) (node (node (lf 10537361557) (lf 16107044881) (lf 10537361557) (lf 10537361557)) (lf 140200551833775) (lf 140202833862815) (lf 141304358969585)) (node (node (lf 125905424130211) (lf 131954281152576) (lf 125905424130211) (lf 125905424130211)) (lf 128107132035209) (lf 16175145161) (lf 3359011))) (node (node (node (lf 9887797121271134814212) (lf 3457387) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 5704933443) (lf 13503521126143666798638)) (node (node (lf 7822230220957683957892) (lf 10201653272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094058539) (lf 53332555817045) (lf 17249018073)) (node (node (lf 12819112095) (lf 125354526933016) (lf 12819112095) (lf 12819112095)) (lf 9445602264933595480224) (lf 12986944728738600452128) (lf 9482770506747171569856)) (node (node (lf 12282306727) (lf 128657088397396) (lf 12282306727) (lf 12282306727)) (lf 120410416439491) (lf 61030211084331) (lf 3375413))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 14967054535) (lf 17114718415)) (node (node (lf 6715326495144419672198) (lf 15704342535) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074909) (lf 123709890978005) (lf 1711436586065690684)) (node (node (lf 123705863954589) (lf 16644374568) (lf 123705863954589) (lf 123705863954589)) (lf 55531042021443) (lf 9445746397715736690848) (lf 3178761)) (node (node (lf 128104447402121) (lf 138553498501216) (lf 128104447402121) (lf 128104447402121)) (lf 13758980293) (lf 129758144315562) (lf 3522881)))) (node (node (node (node (lf 172037) (lf 3391829) (lf 172037) (lf 172037)) (lf 1417261) (lf 16040730831) (lf 132507057873101)) (node (node (lf 1812111379) (lf 10200743941) (lf 1812111379) (lf 1812111379)) (lf 4094074917) (lf 16711950553) (lf 9445818464107210014896)) (node (node (lf 120407194820755) (lf 13422362641) (lf 120407194820755) (lf 120407194820755)) (lf 4228309039) (lf 69825498701903) (lf 115457101795695841518534718)) (node (node (lf 93469629776035) (lf 125356540198966) (lf 93469629776035) (lf 93469629776035)) (lf 1646791) (lf 15637995687) (lf 3211543))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218149) (lf 101553901283135817486237712) (lf 8855504637150434525356)) (node (node (lf 46732801155093) (lf 15301910628) (lf 46732801155093) (lf 46732801155093)) (lf 3691421737) (lf 52232909905947) (lf 2040037)) (node (node (lf 12684894365) (lf 16912449553) (lf 12684894365) (lf 12684894365)) (lf 1144019871287656606) (lf 140202699612367) (lf 141304358904001)) (node (node (lf 125906229469349) (lf 116561655005256) (lf 125906229469349) (lf 125906229469349)) (lf 1663051) (lf 15638012073) (lf 3309861))) (node (node (node (lf 1679493) (lf 3162479) (lf 1679493) (lf 1679493)) (lf 12819226791) (lf 1744981) (lf 132507192090831)) (node (node (lf 10256524826167014998022) (lf 12214255623) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4228210715) (lf 68725718605909) (lf 8523849851)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 4765294659) (lf 141302345490653) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 139652204838996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 981897982156300482) (lf 61030076801067) (lf 3359031))) (node (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 14899937430) (lf 1657386792662171728)) (node (node (lf 119307817394327) (lf 2031623) (lf 119307817394327) (lf 119307817394327)) (lf 68723839311925) (lf 121510733455565) (lf 17249050861)) (node (node (lf 106113677893785) (lf 105565196386356) (lf 106113677893785) (lf 106113677893785)) (lf 55531042086981) (lf 6778806307) (lf 3195149)) (node (node (lf 792726454291169416) (lf 16644866148) (lf 792726454291169416) (lf 792726454291169416)) (lf 14832771277) (lf 68727060930667) (lf 3162439))))) (node (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 53332287332425) (lf 141303419363565)) (node (node (lf 972865490711134344) (lf 17046757502) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472877) (lf 123709890928845) (lf 2089087)) (node (node (lf 8265006124671624773776) (lf 125356405981236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125908377247941) (lf 59930162520133) (lf 3162383))) (node (node (node (lf 1351813) (lf 3342681) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 16040714439) (lf 139104127639757)) (node (node (lf 10134659219) (lf 12080685108) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 123709622493385) (lf 1007735)) (node (node (lf 4093878299) (lf 14630920282) (lf 4093878299) (lf 4093878299)) (lf 69823216672815) (lf 15101321435) (lf 140754602934462)) (node (node (lf 29140078370853) (lf 139650191573046) (lf 29140078370853) (lf 29140078370853)) (lf 48933703852101) (lf 130857454583974) (lf 3244315))) (node (node (node (lf 7379454313395251101828) (lf 3391845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 132506252353741) (lf 69826572574827)) (node (node (lf 99516071190675) (lf 2031621) (lf 99516071190675) (lf 99516071190675)) (lf 4362510377) (lf 104576584825607806998102042) (lf 2072757)) (node (node (lf 8117414157133615939732) (lf 98966247473176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691421857) (lf 53332690051161) (lf 141304224686273)) (node (node (lf 10846892702916925472774) (lf 131954818023496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12175256455500821782594) (lf 136905372803241) (lf 3195179))) (node (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (lf 62125695688749) (lf 12544200349672429731908) (lf 140203907735759)) (node (node (lf 100615985504407) (lf 14228185172) (lf 100615985504407) (lf 100615985504407)) (lf 11585104751532353863706) (lf 68725987057749) (lf 8523833435)) (node (node (lf 1318945) (lf 109962437656616) (lf 1318945) (lf 1318945)) (lf 13624713411) (lf 141302345474209) (lf 3326211)) (node (node (lf 3288670245) (lf 16644784218) (lf 3288670245) (lf 3288670245)) (lf 6241755211) (lf 109412288176132714901618730) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 139654083887216) (lf 7181033515) (lf 7181033515)) (lf 7449747535) (lf 68727060930637)) (node (node (lf 401425) (lf 3408255) (lf 401425) (lf 401425)) (lf 450611) (lf 1549291054346960920) (lf 141303419347177)) (node (node (lf 1946378259) (lf 11275477032) (lf 1946378259) (lf 1946378259)) (lf 1135012671898615964) (lf 139103322218653) (lf 69826975096895)) (node (node (lf 6644080675) (lf 138550545711156) (lf 6644080675) (lf 6644080675)) (lf 8412670172896167501956) (lf 1603340847750594596) (lf 3293455))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (lf 11611234469) (lf 53331750412361) (lf 132507057823917)) (node (node (lf 1220629) (lf 13422862408) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 136904298930329) (lf 1007715)) (node (node (lf 6241361941) (lf 15302008932) (lf 6241361941) (lf 6241361941)) (lf 140200686117047) (lf 17114603743) (lf 141304359002353)) (node (node (lf 88253503491431971867082756) (lf 123158187999296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12101460473106039095304) (lf 15638241481) (lf 3178785))) (node (node (node (lf 368669) (lf 3359083) (lf 368669) (lf 368669)) (lf 11879702699) (lf 8855446076609906966672) (lf 69826572574767)) (node (node (lf 99516339658901) (lf 17046683653) (lf 99516339658901) (lf 99516339658901)) (lf 1405158271735889944) (lf 120960977551514) (lf 1135043460841767092)) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (lf 869299194305052832) (lf 53332555800609) (lf 141303956119745)) (node (node (lf 11342766243) (lf 119860995244116) (lf 11342766243) (lf 11342766243)) (lf 129206509478091) (lf 1925227) (lf 3211569))) (node (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 91880723694654925561987088) (lf 12544200349672429617172) (lf 16040943791)) (node (node (lf 10671546515) (lf 15033491552) (lf 10671546515) (lf 10671546515)) (lf 4362575901) (lf 68725718556749) (lf 1007707)) (node (node (lf 87045020344130017658339344) (lf 125355600674856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 46734143692867) (lf 8302034753247350751392) (lf 3514795)) (node (node (lf 128104447402149) (lf 128657893703776) (lf 128104447402149) (lf 128104447402149)) (lf 6241755205) (lf 130857723322570) (lf 3522875)))) (node (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 14027448523) (lf 110016382146554406048989228)) (node (node (lf 1450129) (lf 3539327) (lf 1450129) (lf 1450129)) (lf 417811) (lf 16711885013) (lf 132507057660081)) (node (node (lf 10404368998033204142098) (lf 12215001142) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592287) (lf 53332690034767) (lf 14093884496544902398014)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (lf 13490512067) (lf 1062977070777794724) (lf 3195157))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 46731190509587) (lf 15033171973) (lf 46731190509587) (lf 46731190509587)) (lf 104465886920854) (lf 52233044189211) (lf 679987)) (node (node (lf 12684861595) (lf 16107315312) (lf 12684861595) (lf 12684861595)) (lf 140200551833759) (lf 14967070927) (lf 141304358969569)) (node (node (lf 99517413499043) (lf 16644571200) (lf 99517413499043) (lf 99517413499043)) (lf 8560262138234951729288) (lf 16175145129) (lf 3424547))) (node (node (node (lf 1286289) (lf 3539307) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 5704933395) (lf 13503584177088541343790)) (node (node (lf 7822230220957885309060) (lf 11274616839) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4094058523) (lf 68725987057755) (lf 16712016089)) (node (node (lf 14966595743) (lf 128653061865496) (lf 14966595743) (lf 14966595743)) (lf 1153027620231053472) (lf 12986944728738332016672) (lf 9482770506746634698944)) (node (node (lf 11745419427) (lf 131955623329876) (lf 11745419427) (lf 11745419427)) (lf 129206509461699) (lf 59930565173323) (lf 3391797))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 14564253847) (lf 17114718383)) (node (node (lf 1253401) (lf 15704580202) (lf 1253401) (lf 1253401)) (lf 8389107765) (lf 123709890977997) (lf 1711436586065559612)) (node (node (lf 106113677910169) (lf 138549740404776) (lf 106113677910169) (lf 106113677910169)) (lf 46734412161093) (lf 9445746396616225063072) (lf 3211529)) (node (node (lf 97318121808009) (lf 139653010145376) (lf 97318121808009) (lf 97318121808009)) (lf 14832738507) (lf 130857655943338) (lf 3547567)))) (node (node (node (node (lf 303109) (lf 3424597) (lf 303109) (lf 303109)) (lf 3020251173) (lf 13893198023) (lf 132507057873069)) (node (node (lf 5570207763) (lf 10201636888) (lf 5570207763) (lf 5570207763)) (lf 4094074901) (lf 15101272217) (lf 8892402629997261095088)) (node (node (lf 86871888846994) (lf 13422960712) (lf 86871888846994) (lf 86871888846994)) (lf 4228309023) (lf 69825498701855) (lf 141304358887615)) (node (node (lf 1351717) (lf 128655075131446) (lf 1351717) (lf 1351717)) (lf 13893165251) (lf 16040648871) (lf 3227927))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906349229) (lf 123709085573325) (lf 9298240007368015970476)) (node (node (lf 46732801187861) (lf 15704342533) (lf 46732801187861) (lf 46732801187861)) (lf 3691421721) (lf 104576584825608357357961290) (lf 2040021)) (node (node (lf 14832378013) (lf 16912621692) (lf 14832378013) (lf 14832378013)) (lf 1144019871287591070) (lf 140202699612319) (lf 141304358772929)) (node (node (lf 6641602578041397330052) (lf 119860189937736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 58829040083011) (lf 132506789388489) (lf 3211559))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 48933972369429) (lf 132507192090799)) (node (node (lf 10256632915856606773254) (lf 12885426183) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11585104751533025017898) (lf 51133398294557) (lf 8389615723)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 6644342851) (lf 123710025212065) (lf 3195139)) (node (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (lf 1053955576194228418) (lf 61030076604459) (lf 3408183))) (node (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 14497136790) (lf 1657386792662171696)) (node (node (lf 88520954912905) (lf 2031751) (lf 88520954912905) (lf 88520954912905)) (lf 68723570810925) (lf 139103053766869) (lf 17249050845)) (node (node (lf 123708011454621) (lf 109963242962996) (lf 123708011454621) (lf 123708011454621)) (lf 97926090784102505085681668) (lf 7181459523) (lf 3244301)) (node (node (lf 1044931881915957412) (lf 138553766936676) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 15906513101) (lf 68726792478821) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2476223 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd23afc75f000928c6137805514621f3a3fdc8750ff51fe643d87f89717172c25886da971302a409a80d4970f06640e14b85911619fa5c1c6e109ae1bca5c0c66b0e552dfe29c872a96fb172c36d4b7b87ae0daa5bcc75108921a8a5bbc67f16eb1bd4552c87f10c918ee2fc85f08c5f18bc55246398c72018c31d4b738dbe293a3fec8790ff92dc6147832105c12dbe18c8992867b076415c433b867a020c19d412d910620f427686f7025a154a59bcb3714512db6286850f00c92dae0b1833e96d30cb407382b296cf0bc44d94b6587fe112a575c453090e2baa436c86d0d712a4601b8a9096c7121c2298b1c94a70dec529858d0eda21c25b0c33716bf150c3934b5d91fe02225adc15f09051e1e43c878690bb21e442e484b88ce212c2c84b598e5a1c8a5abc6df0bfe1bca5aac6dd0de52d4e136868496a318241bd8b2b8de62a84233481f90ee207a568c6f30ed6163a424c8771091016649d86bb00b11e8643b87a080b32b4449d805700b2125c24e851295a324ec35f8afb12762b4448b8099012a015c02c85130aea1d3c48d82bb16552b4649d8afb16a2151424e8ad1164e1d3c485891b0d820b244894b519276015c02c86bf0a25201e43b8806892b125451147f5802a02ac3fa4b4f8dca1c525a6c015074203d42414b4b86f611ba5a4c66b0e4524ce04c80970bf217fc34f865912652d1e0e785a2968b224c341886790d2219a5a1c43907552d0618c8714967f17ec589478b8f1601d259ec72f0cc21c8a549ca930aa520fe420883e96771b7c2fe86f29673291c2f14aef8e72025c04a8aee95ff1b8c37b4af98dc62be2540c6e315012bee57d8afe966f19f4445c88b111a218a3b9ca8d11161dcc43e8a80966b2abc37b4b33955e1c4a598c87f10752b160758ac496331b9458c47ff8ffe01d2597c09901260e742dc84a107712cb6244816d0aa52c8624384390aa12bfe57f8b208fc321dc3f04b2b8d82244a594c8950ede119a593c09501262c96075810696470c6438b4b2180b2015c28985270a212c7e136867e963b0dec2334b1b812e024c56f4b198c8e1c4a58bc1d90b512c560ec85a4962715e42c747f587be13423b8c7710fe91dae3b58848962310e433e4b0f88721a12586c3790b192c2e36f85ff0de92c261d0836a960f115422b8a2c947b15e4300837d0b191d7e43d875e8ec31d841ba8a3c946b28d403a4b058bce178c1f483c6960717ec5784b018b7a168257fc6bb12751dee3bd805495fb0c4c1ab4afb8d7e24ea57cc2f70ded2bde35e893a95eb07541584af3817a11a2578c37b0b19299617b86f48ebb29942c6475b8eba1d6a577c32f06ad2bb617e86f69437163450d884895d71634425846695d301d432a878f106a2182573c20d0422130425f8111022a0f141e08a2c95cb0c6438c480d90f22032571c6dd0dee21f43b9888b14512b8615182e906b12b7e0ea820290470c244114add8cca075c2d14adb8e461c9c1998a4495730e8c55c4ad9880a0194287864095af10041c44ad587422b542d084830cca198c079808895ab005c1d085a10b4a19940ee4ad38cca1a8a568c095013224ac24e8574959f125c4ee4acd89a2132424180ab0a0a047a565c15302be0d5251dc50514752b262568574958f0e6c2d04ac5893211fa561c5b50b452b062db86a4957f0a041a84abd8dce2a32543c4a3150d2026434880895770e642404ab98cc6168255bc1d905692ad60e285a29567071415a4ab18de62abe530887c95571aec46586bd1176008400f8aaa955b196c5214aab8b66165430488c2951b1b4418d8716881b10345464a7b8042007453d479186421c5a3b4c0750ed21e42554c2f705c1207640e888110752a9e35e88ba954b18b403247c390ee1f0a551c6310d492a263188a8895431dac40f4a9f8c12165254ec1d50b452a6e2a08a998cea1c8a54bc39d0b412a563898a9394c220e2548c25d01112a3e19682b2951b103c38947d791021f5a545c52708f9211e4408846951318cc0324a5b94b62252543c39d08fd2a161ce84808f4721e43d144158e2e105438a47a590f61e92541c28106ad2a0617886f694ff14dc1ec84d094fb149c26646378c6e019253dc4e708dd29e6330872494ef0e84241487f910221fa53ac5ad0b4129ce0ea82b491631afc4584a718a76120a537c28106b129b632285a294d70f6c2684a6989ea13323edc7710fb5299e140820290470c1c032476f8ede208a532c46b1097212c434882094c7220440e480390062986446888a94bf14e42414a5d89ae1bda3e0c8750f811f963b987e494b70eb4405c76f101529661ce85a48fff1e2c43a87fe94af16e42d24a5586f61642529c6eb08a61ae2522c4271489294633b84270111293e2bc85fb0bc529360e785bb0b49292e32c85f6949315e42ff85e0948f21f4427c88d109d2916130808894871cd43914a418cce28fe3978722943f287c002476d8eda212a51ec75f000928ee2818064947317c42fb823f07f2019251bc4a308fd28d63c48a3380aa28c63b0877c8eb71d6c0024a2f817202fc516c00500aa1d6c43c877a8fbb22343ee46278c52189c0324a2b87b214f42644a298da20c8438a4a278c12289617e86f494470e7423d4a2186f6270250fc0750ebe21ec3c44a1d8f1201d250dc6f30ed71dac4414a1981d611fa50bc1d50b49) (q (ReplayFast.packedGroup 6 0x1aec5fac6bf13b5232e4658bef931e1aec4c648cb91962fbc4f94bf3873a16d45f8c6590b412fbe46586bb13e92f76323843a97af1ed444b48cb919628545cdc6bb1425232e5eb88cb17b9239e27484e51465118e35984630b21232e5cd88e713b627a4508851911962fa638b879106260b2c4d28bc912b9232e28c84d508a6232c480828b1122223c44a881f0f561f9c41f8af3097e1304088811502262f9c35e89fe91cf2e6c5f488e70a322fb21c0c35f07012fb635d89e691cf2e6c38b83130d76239c1658beb9792256a5f4c28b1122223c44a881f0fce20fc36186bb13fa276446388fd13ce114c26a85190f562bcc26084bf022204540898be786ca0b1c2bc857d0ebe00143d8881302de15541f1840b07912f9622a84570eb52f8e272843297c32c844ac4bdf887212342a84bdd92ee1aec4ba4af389122bca5edc45b0ec50b662f282d909852f661ae839297af1b1435f8a1097ab12645e9c0eb08f92f462bf84590fdd2f3e0b78558979b10b42a84433886615425e5c2c712e92f2607582b28f4f1e643d34bc7911e1c4a5e2c41908952f0e134868297830c941918a34977f04545164bbd88720eba5ddc091011a155a493c9270022003400787f097730a2c3f74bb78f6e213c57385e297371ba437789ea970f1e443f7888e96df05bc3b387b2901f05bc1e4880f0f652c6e2bd8b1a96cb1ebc0b74b4d88a613542a88553081a1e043d9816f024a04ac2608469103e20b258dc57d143d241e3fb83c8920727cc26b89e691ff106c21283b891f710dc2188a3491ef267c2ff899c91e727dc26b89ea91df096c12f819c91d7075c2d448e793461e4450948e3974e17ba46dc5b50b41235601c803508fd23364f784d713c5231618c83211325230638b879116dd22ce45988bd941217fc50048b58f22268458c899e9167282450088af8af2163244cc899140617fc4fd47918da21e42019c0930065226e44d89630586251244dc2cd0582252244cc5fd0c1227e2440c877110218244f684d713c121ee371887b0de5223607882b2910321dc43dc6f505ee261426b8982812f025c11c8879845a17c243bc6e315f21bcc304898690eb018408f4873807200dc2d448718bde21bc321486d833221b2437c5ef046617da436c22f037d0066462801890d722cc4354869919a21a242fc8b910bd210e4648842908323444204835918220d2417c8af105d20ae453882a9053227c4144811917a20423f8c8b50fe1022644d80888117009c58d4033804600ca021c0230085011601180448037022c00d403d811600f200dc02b003500f6015803c81132264044401180220222007c00f011100360068088803323ec00c486b91ce0062434c9030031217e4778018908723fc00c4841920e006241ac8f7003120be47180189057236c00c482991aa0062408c8f300311fc6475801880ff01fc00c407d80fa006201cc039003100de01b80188103020400c4035806a006202ac7f100a900163f880048fa71fc43e94075906a01d23b2c8350ec91e0642f87808ecf217c3b3480f90be20423b1c8750ec51eee43a87ba8f3f21d43cf479990ea1e623bcc8750ef11fde43d880e8f8f21ec3e3479790f61e5a2c1c8790b051f1643c87c48f5721dc3d5419590ee06523f7c88110d91f9e440882a8f9722043f34793911a1e4a3c6c88d0f191ede446882882631fdc09840a58fee02923dac7f70fdd1e1642087848f5b2104417422b90d208aa35cc8730d711eae43786b88f2721ac35c478f90e21ae22c1c8430b0508ae3e5822a832b1edc0ca478d8f6a0652098c7ad02611e163d58130814b1e4c05240758f1e01d23c0c78d00e901563c280548eff1dfc02a47678f020152002c76700091d963b280048ec71d8c0024ae78dda2b9a529c57914a52b463048ad095ab004456a4b2780222d3256dc03915b52b963688b9a94a31ba45724a298072294206ec02d01b909c6047827082df02340b74171811a05c2061c01d018510ee3748a2884df023c13741af803e06ba0d8c01f0361037e01680de838f00bc0e341c9805e07221c9c03107250e06010838086ff00841bf438380420e0a01fc0910875006e00d803e807b006c01e443d812210f2060c01d0181289636e8a2494931b7c5244b1b845e2e1a56bc09916c911462528b26805300a456b444f8b762c6a1c6c09908a1011e014838c806700cc023444b8132112a226c099089d0a1604c844c81a7009406940d5804a035204bc09705090a0e04b8282830702540c140438066010a022c0330089061604a8184948b00e452240f5806a03d20eec03703b90e26014838881af009406b4287812e0a1a0c3c095030d0e2e014838a871f00a41c741c3804e070a0e0c027038106fe01381be971300945c44bb58082041a5d9c3a30b512ec60be8358975f10a420d86a2975b1a7420e86a497570f6433685ee90ab21a442a4b9d808204223ecc8770fb1214644088508f1304cc1a9477d8dba2e7c32880750f1221ec3be8b9d0c0e181402a4ba9888e15ca5d3c61d0c3e01925d2c3a308551e1e3c38074974714bc3934ba1875e0ec41ae8382973f13b418086f6973b1bd4379830105fe13ac02a4b9b8652147c38b478380aa20d43c14b998d6616325cbc6df172b17f437a4b9389ae273a2b4c5690d492e465ba867c971f05fc1aa4b8d8dba) (ReplayFast.packedGroup 6 0x27cc4a986bf1936274438b84dd189d324e3718c951332279c4a886bf19362e4c6494c4f955e2be2555c2cb057a01b414588cb0dc60c941918aab11da22dc49489df133627cc4a986bf1936274426e845315f2220c43e87ab0f6e298425f84c10e26104408a8a1d18723182555c2cb058e0af403688cb15561afc15e8c4e95570c4c3718c9917262be4441887d110e1edc530883f193a14643898aab193f265c5e4894e9557146440f8849064a0c4c14584530f5612fc26084110bb60d940888115101e121424386bd0db62aac64f8be70b72238264fcc5917922672407c4670aa615441f5880e993b26645e48950993714546334b9389ce2e4a64cc323064a0a2c4ec89e7120623f449c84530a322be4441887d110e1eac3db8a61107e12fc26087130822176c1b281110ed21e0440987b3079205bc1f18554992f1afc4b44b65977630542a9878702562d9264ac4d70a32324e57c8aaf0e2d324635e88f0991f277435f8a12991b1afc4ee4c7189e61d9c418406d80da31c4642cc8512d131c663882bd058e0b2c35f89a3136e322e4ad893b17aa32265e4853b0a6e0cac5ae4c87801e210a602c6bf134630144ad4c7193b20af41658c70990b1afc4ba443389d610ca641ca3318ee2872632c78118ca1e6c00080c2990309fc3524c7f834e0a8a63ec42f0aad301628a8bd48aff1afc49043bf86460c9414582f70a3a1c443c58a1d0ec628cc60283bf0c0a15fc2f04c7b8d7e31e635e89d298ef147460a840d09d62dbc2ab4c758bb2084a639c3d3089531c64cb8bf7129d31be4cb8c67129d31b635f88e4870b0e142cb4c6b81d60412632c781143a1e6c60280c3013e02743d585dd05c9317e36489fc80db01b44bc82bd0596269c5098bf712bd119635e8a0080db232c371846500da317a630c6bd13d9317e4f9896d057a317a53dc28b110621f43ec87ab0fca0b8416f81930bba084c02781a7022e1d8605c82a280db0a2c17b84e715f221f43f28a6105c20b7c38a87170496145428f851d18ca29ec2428487091201b4511896680db092c44187d9109221f414582f7057a01b448488d3113a316450e81ab054602e422f876094f7139c57c887d14c21c5c28e851f0e2a0bdc14587e505be092c17088830fb2207c25a8a7b18a6318448688d70f0228743d48117017e0a8c234818b01bd318640f8c530e2e147428f85150e2a092c3ec84b505160af41658c6b1212234c6304c6b98a612d463388dd122a1e0425287a918ae045c0d58c69817e0a8a630c781143a1ea46304c67894a2f4a632c51d0a3e14544ba8c63896a318c2428489182f256c15e8c1698c7139c57c88830fb2207c14582f714f623f449c8a1d0f4a314c630c117017e0a8c23481a101bd314e22b80b908d1119646586e30642314c232896d18bf266c1658bf712a52a7e2e286da88cb0c641918321064a0bdc2738af9110621f4443881f0fb2298441f846512c631742448a9e98bb235c450890d051630543c38a1d0fc60b3c05e8af30546037c0d28c498d7a25ba54fcbf71289119616584e715f2220c3ec884906460c84192828b05ee3174242848700da31644a681ab0db60a8c2e28465153e2562036c48511061f64424887d05160bdc62b81ab0db60a8c55580bf0172117c2328c490f261654035806d0afa15ec30a86131459317616584e715f2221c41f887d14c2220c3ec881f10920c8c192828b05ee29ec60a8c5d1212234c50e86bd12aa06ac15180b918bd317643e8a61110e20fc60a88830fb20c8c1908325051631740d582a30172312262fcc3908c61eaa624c883109221f45fb88dd122a312450e4c5d894a315a62dc6bd1361316635e895498af315435e8b9b1339315625286da98a725d4628c321189f0b2c6124c4d9842256a60ac51d1829232e4658bee98972624323898a9893118c3b04c4786f60eb2622cbc916d2120c15a832b184d0dce05d80b30ef60dcc3af4c43931631062da8a96987f0e742414c3d873a16a23b0cc390f26164414a8760987315f42bd875e9197232c61c89f4906f1da441b852498770b1c4d74c398d7627ca614c9f10c8e27ba465c8cb12ee30a461bc2cb12b9037e22a84570ebd028605080de986b1e1c50e878b0ec61dec47383729867168c618c19b043530a64bb8a11057a26945fbc4a50db62e6e075847f0b3a0ad2465cbf711962e6c6144c2f8596257a5cdc6e9173530a66148b9a985b26ec18a89a698531aec6148974985703ac5434c298d760af416382cb134624ec4db895b184a30a42428487179203ac4e4832b065a11f423f8537072a003c6164c299346256c60d81ab18521c5c6158890985b00344214c2b903e212460d80eb17922a1c01989c906f6295460e85950d66134c2fc846b0e0a02bc1a38100985324ec464851517920cac19680eb09060ad4613c1d90746301a612c95b1847268c610c3131791307e08584cc983b0dec23386b314a9306e36189fc98331e1c50e877b11ce0df4237437388aa0dcc2334c1797a6268a60ac40d0aa1114648b84511215304e1bd8594982327ec32389f8981f26cc32389b4981b06ac2c74c0b88aa15fc3d54bfd842e17c25fbcbf717fa2842604c15706a9301e008800d006d30163d287c704260b94601c09d022d300601d83b097ff0e842d44bfd8d8a27625fdc16f0aa92fe60d5859497ef))) (q (q (ReplayFast.packedGroup 6 0x27cc16b83ed12ea284415e82c70596268c4db895b153e2a3c16e4a9f93b223f44638975112a20fc44787e70dd20a2c55589e708a613543f7887b153d2aae4ad89b7151f24ec6448a8e953f12fc260811502262f9c60d4a8f81d624ec4648c4491970e84421487b89b221ea440ca050af227f243dc111098120561d78bd91801131e1e484c6901f00ec1d647a182ba133a3cfc8fb17f51c0e0b787810f6517160ed85a885af0b5c1f6c6c5142100c601d83af17b20ec2015c03100562ef447042d785ae27ca1a5c5af152d0b5e03682d705ba25d416589d9069613544f3434b8dd21c5c18c8323064a1c4c3c8828b1422279c47e89391346256c4db874714162c6432680a10fee0d2c2438c2b13910d2e2298b4d107a20ec40f87ab0fce119c25f835f07ca0f2216ec51913cd0b5e03682d705ba25d416586e90e2e1e4461242dd92ea0b2c16e851509a6256c07584cd08fa2e24251803306960fa616389b6869703ac080834b17910b5e16b897505bb0af44d142d785ae0b2c4ba42d792ea0b5c3748c4d0e2d0b5e4ec85150dd201b416e8c4d0e2a24e428a828b07d21f644038a1112b603ac23e848309460e444e482d705ea02fc15182c703d226dc1d787470872282a16bc2c707d2256c28a80eb08fa128c4e48483072223f44638a11103e314c403851d0a3e12d4374828b05ae26dc41d87470f96282c3278439143a0eac3d28377022e28cc17982e087d3191428a86e905161fa41f482f505be0b84508895b040e042c07584cd09a2120c381850306d2107c2f883de87d3256c41e82c705af147428f851501d611f42518a1111fa26dc4e487471416193c21c878705ad0dce47d8bce85bb121423e80eb12b50b5e3d78bce85a72f244a341e585f21bd411082de83c31afc4c041318c9e2f0a050c32506462872036c06d11961b8c4c880a113021afc0984195881a104c1d7413180da263207cc71706460c9437b86f30aa2305417c83ed1469028648888a5130a139c05089830a32114c4c680f91122223c44a887f0fce20fc43d86f71502130425f822907d20bec08982d700aa1d9c3d588130f660d942eb83c9081615442aa848902dd03e64c18453130a1464273891111b2229438b871306260c94191831912fa1af44c380fb10f61bdc07c822919260bec1698947146613042448a1d0f6e20e460a40fb910621f43db84c1097e045416d841116361eaa07cc91111b2229443d86f7110208a464982e905f6262c1a98351146609e40bb8a1d0812329a050c98509ce25844c681e109120b144bd80a11122223c44a8849103e21fc41f86f70de630cc65282e905f20bec40740a1931a25840f082c512f60b344be89850912139c48888d9114a17144418885110e2224424881f107e305405087150e2e1af428a851f151e261c6518a1d0f0e0dcc40a8051017605ac234846f0ab21acc06f837b034610f4304858e8143139c2448c15103e2124166897d122223644528313064a0c8c50e80a118321af42a982f9130e059c07c81a90c2a0d5c234826501be082c11540a191b20c9448883230f161e7c50e87a1103e2124162848909ce229428a8c8f18e60bec05d816b08d204c435986b701be0b7405080fb03d207940ca45c592c207844c28489131a30cc652871683c326344c284e712c2251c0f08891111e212440f887f0dee1bcc17c82fb09ce129436d86bd10ee2a7c4c584870b8a25fa0f0c961130a313c4bd8321051e251c4c684e70e2a1c5c28a84a508fa1b6c35e80d9130e2aac4418849103e1f8415681e10b7225fc2438c1c95571bdc37982f905f62aaa627cc4f131932b664d871699571a6c2f78ca987e6112a1b9c9850a3e139c4b08aab122223644528373151f1914121864f131616cc36d85a1157211dc5478ca6901f229448884e70aa20fb451988170aa6059c540897d11b20d4c195832d194e102435e898710ee203c21e4ca792260034008800f10552aae4c2851d0a3e17e448888d9114a2aac50e8c93146532964c2851d0a3e139c37985f90dee0bec17c891111b222946498a33143a2aac38a88911092207c35e8a9f92222364452898710ee203c4c5897f09422a7a555c6450ca6193c4c4898b0b662aaa60cc4e70912154c0b588d91222305460c8a1c991f139c6478ca383523074650c97f193b12845114c7391b2244450e84e7183322945198c9306e7323c50e8a330f0e122460c837d01660dcc61c81a30b2530ce18c897d06460c9418984e71222236445286f70de60ba417c82fb0bf20d4c1a8816718e612246498a33143a14742a9883914c21c4c32286510c9a26244c585b30be209fc13c8c329927184c647c6bd130d31ce190897b189f2fdc4a34aab8bde1a6c55c8a9718e5203e60e837b0c26068c5838466859f19642f8406d91961b8c17b828b00da0b3c4bc89eb11e62be443e87e515560b8408881150226323c4798af9110e20fc43e87b71106207c4f58905119e27dc14586e308a60af416382cb0f56269c509895f193612fc407848718562732555c97906260af416589a71792257a407c3650aa615440b7840b0f5e203c2c0875a859f01b446586e3155625b448688d712d6135c64a8af9064a0c841918319110621f440f87b714c2321428c871308a62bcc25f84110f0e1f8c1674aab80da232c37182bd05962aac64989df1336) (ReplayFast.packedGroup 6 0xdce248855085a7069c4c88961130a0efc207898b087a10e43748911114a0c4c190897b06e61c4c448888f11262254403887f10ce20fc2a5867d0c1e18241698439091a00ec6008bdf075e0d7427684e707061fec3bf4373834e2644190897b06460c941898961130a0efc207898b087a10e448888d90c9a1da44008bc9128e123401d837906e6220a1bcc6e90a960c8c46c8911064a19343c388a5091a0de4403855686f31ba42a5864d0c8a10e448888d9114a00ec60083af072229d44c3887706f213b45e04557907a04b4219877a8a970be422fc6110de910f6374897f087a117c38b443d8dd20c4c190897b087a1c4c22fc88f10fe117c248c4e703c1117e35e8876887b244c45386450b72168c2d081d903b60e5c1cd8b1b006d103e0d3898c877f069c5f74381968a1c521b9c80710290d9614b82e085e70d9c1fa838a834f01b4145804f119e24144a08979034e1b8c17b8a13058e0b2c4dd874d141e082c50081ab0c121bd4441888510921f0c3ec886717f2163c151857b0afa1afc4ee837b06fa07a405f80b9139a1ddc3b185b900361dfc5fd826b0c8a2ad40f542d796621552105c6bd1425079e5988558834f013c50a86bb009e284a028c45308cd013e03682d7009e25b4028874d18750146027806d05ae01444fa82f712da24a445b88ed0dd20a2c4f882f30d7e27440d38717082a1c5432781e7110621f43ec87e505c2053450e820b08a61eac0f48c60834f0bdc447887f034d0d7e0c98c7485e7013c190899b062625b41658bc912a507a60d587611871079e17b86e9034f1bd43048c6080a325b43a18c3a809f0b5c374828b00da155c37882f7009e243446b87a112d2139c57c888310fa221c40f87d90fca298441f8051192a0b8416f8717082a1c540a6824b0a2a28743d2896b0c8a042c4b48b89099a13444b383f70a26121c0918c53022d0146374832506420c8c18c896312ca1d344b980510a2a319c4a2848918b901463898b210c8a2e244b3404f8aae0bdc16b86e9051601b43d0804f192a01443a682cb034e139c57c888310fa1f843f28a6105c21c5c20a8715029a14540f4820b12320b040f341a7858e26aa028c6e9192a0bdc14582cb00a2145428f851d034e139c57c888310fa1f84530871503d2082c15e81e683d300b401788d3055a07a2105c28b10fa1f9416f824b05c2220c3ec8bcf00ea1e0450e87c90f5229ec22b80df022e068463441a78596014428a82bd18dd014617b86e90e2e223c43f8c14809f0c4c18c804f118a0b2c555404f86421d3402785150596014463781e7034e234c0f4cc6711b9079e4848c671229069e19085150a32079c14582f715f2220c3ec8bcf10fa1f944428867103e1c4428e8323064a1ba4050878b0f4a069c05c80bf022e0b940f4861104d6082c34080df0ec6152c3d5835f08cd07a61458af910fa1f9437482f7064a02fc28e80a10f4a146405c811705ca0c8c3c087b311061f645e78887107e221442a8319077e0dcc0c9845f0f55079e4d08c6712b1069e5e782a303ce06840d580df08d2152c3418c1c80a3139c637404f85ee1ba41658c1910fa221c530883f0e2619145f4804f09ae014447288f9164206565c488e080a31ba443e8a610e260a2c44187d9179e221c41f87b70fca0c64191832500a2114c43d80fb0f5612fc3cf8c2106ca176c02989070141014637487130fb20c64191832513ae2c643268490809f0c841898bd91832221c41f8be90dd221f453087130fca220c3ec87c306320c8c190832505ee0a2c028804f00a6069c179819516ca309405c848703d202843b4878b0e061e9440c87790f82155408b801b087a0b94135820b039207aa0f4c64d1342256461589c6832b0c8418984e7193d014660c8887107e2fa4374887d14c21c4c14582f711061f645e78807103e306c612840f00a202fc15181e9034206ac0ca8381184202821c0c81f0ff2037c3d5838108d906563748487032a11a406f80a0881f1ba4389828b05ee1f645e7831906460c94619879f03560a8c05c845f0f5630e43d880a102de103c2aa4c3398ee1c0c2a9479f98421e7c60e4c2586420c4c64f4c1b89da306a5f4c92109ce2fa2610c64d183b1af44fd4c1b89d6139c5e0864d13ad306617b86e9182b2be437a84e713ae182463c4bfb84d6184433f4bcf803a007c1514825811e1a0a248c781014220943e38491179e1c0a5f4c091011a15525f3caf91662154247dc09111f52f664698bc911b92f3e027828b0256049415182e50342084a248c5550aa610e4248455785ae155c5e1c6bb12ed155e16b806d0f421aec4ed8557169b0b1c4dc45578e9a28345a68bc3112a20fc165895d179e00cc4e584870872155c0b384a5020e03ac5de4bcf98562ef25a6cb4d17870b2c4ae8c9b177b0af44d24b898b722a5a5a6c6e917d12c6e60380ed05651e7e50e878111ce1ecc3cf4aab9792252a54fc4390d052a3e3db88388f431afc16b42f385160bcc63f43ed883e0f7a16ec7a109910b5e374806d05ae1bc43aa834312ea27cc16582bd13460b744ec83ed13ce326464a43ed93e6139c57c887d14c21f9417b86e90516313438b871505c20b7c20a85150a3e092c63142dd92ea0b5c15e89a30596256c4f986e907da0b744f343ed80da0b5c378875512ea0af44d182cb19150b766108c9485af)) (q (ReplayFast.packedGroup 6 0x1334268814507ee0192146c57d051a1eaa2bfc2ff0c2a1bd2270c57d051a1fba263c541081b19d439543ef82b203d21f5c1d504010ece2e18041076d0ea6007801100690e060c0810886ff19642d143738b6a1a6a135c49d0e9607ae2d986da83d3111c2bb41c984fe0d520d0c4530981025e13f86a0803700c400d800312e6025c46b88a1121a0bdc374828b190a25d40e4871709221c5420a86470342220c43e87d90fca0b7c170814d0f0201d450e87a90f92064c15183830172045c22987ab187231220d0c2f70dd206820e4c2f7111e21fc0d0c6f50c1231220c9c18b043e084a04bc2f70dd20c4c190831912c625944ba849d0e9e25cc451890f0de21b6c35f86bd056225a44b786090dea220c42485b903b6166c4b3837b0b1a15e404b897081f730ac05040b5831e06c2050c03303c5000e00d8031102a000c07d80a1093a0bdc374828b032602d4048808f116e18245ba868483272f3c55387db0c12222437a40b5816a0bdc374828b032606ac30486f5110621f442487d90fca29842ca858f05c2124438a841506f60534322819503d228720c9c2c7057a0b2c28a8c5903420dca05ac8b10afe31b417b86e90516151405a888f0922105463d81ab0c121bd4441887d10921f643f2858f05460b7c17081930af6053404e8a1e816b0bdc374828b10fe1f2c57c86f50a961384170860f025231c2050c49d00061c4407d82f70dd20a2c2a280a1016a220c442887d10921f644338a61179e07240d586090706182c1c08bfb0cfa2fe4519840d06f6205c01f41c9859614541908c5903422f4c46241a191ca316205ac2f70dd21bd430483210626145457c84d309ba02d418c8c5a816b1d3c2b8817b02fe1af44ce89e1099a223408f40a181f6000c2bf8c6d0e220bdc374828b18f606ac30486f516ee220c442887d04d621243ec886714c2163c5fc8bcf054619f420683eb014228cc05a8c3881f7000c07d84af0596256207dc515058e0b2c4da8959076611ea029c6bf13ad000e24e82f70dd20a2c44b80530e2e224444787d910fe1f2c5e78af90dea152c16f82e10c1e18242fe8129116e1d9c3c1877b0f521f246488c7b09ba03ec1098be500de1eac08b80030b0503ee3ec81a103260a8c23087aa80a7225c53d888510ce014c048808f116e18243424053912e0b2c19082c700a6237c46e882511a5014e53d80530dd221f453087130c9a0a2c17b88830fb22f3c4248323064a287407d81ab0c1207a42c740fb85960c841638a7480a71ba443e8a610e26193458c888510ce0b2c1918321064a0bdc63d860918da014c048808f0d09014e44188490356163c2bd86b317f21f6414582a3179e21f43db87e5110a219c50e80530f2e1fdc07d876107de131a029c8490356163c2bd857d17f21f6414582a3179e1f0c50e878b0ff230e43e080b503923194029826b06fe1a141d481ea94f70b1c19086e905ee1bd430482cb14eb1af44d8895511cb1d3c62b48b78d7a24b244bc2c705960af44da8959134220963a78bf6902b00c440a88250a2a0b2c60b44e18a46148417b86e905162be42a584b709c2138c1708a330f6a287444b849090ef1b244ec48258596127c4ad481580360bdc374828b0062282c6288717111e21fc3e58af90dea0b842698609021627f436489d909ba29f44f3480190fa1edc25f47a18f6a22223b0c1150222030a00dc01b0ec22f0a3cfc1810ae11e3e2458c4687671d3c0c085710aea1b6c1fe83b308320a123b0c01b0ec21aec5a6441b8ae215dc20d82848ec3006c01886bb093a1d3c16582bd0db625745cd89a4812f025c1ab835102fe0c441188a388e8706ac59f463b893a01b200dc01b12e90efe298852d180d006e1f4801b077d18de3b6878e8c17024441244918dd20c8c21ec64f0e29103e31a8636877f00c401982cb057a256c0f189a280db01b404a809915f615da00dc3e90062078400d437990ca19f2036c095013215d200dc06d141628441d286e9051600c4165895b030212b41bc8891112621243e187d910ce1b144ec83bf13ce114c3d586c300350efe27c85270ae10de649d88c90e2e1c4c58c83130c8a28141a98357061228e412780968037256c0c0893911fa24ec46488c70dd20a2c2a289fd035615ec2be8381057a0e0c1df8a330ef61ddc3df88170eb6006c05c8ae10546099417481eb06a607241898073007e0de21dfc21d04d618345b68685085a15da1c1c28b05ea31a21c0c37d0c162fe21b9cbd313250b4e24f8bd283c7060424f8b2480db01b401841e18a2a069e24d8a2280db28443a48bcb136d00c603681a7132225841df840f00621d344be81e10a2a0b344a38c67058225ea0f0c74d12fa0c6437489850e2e223c43f8491150100c620783bf034e2644374891111b222944c2896100da262c0f085150a3e147464e897f08720dcc1bc87870ed20b4c4008883110a21f43f0880710ce298438a86450c8e26240188947195a12944bd847b08fa0a3c1d083a301b203a407282ad194e20ac0f182190c761a12018c48d00610de6327826907010dce21c851d0a3e1454374891111b22294190832312f61e1c6338947091a00ec1698883100e0ebc1c886d508f50b4e2a582d30ef613ac30786f285a713b417d86f683c30efc0d3840f13220b4c374898b0e2e225441f8985087a10e41b9848703c1) (ReplayFast.packedGroup 6 0x13744ef4c7f81d211f263ec1d1056131e619a8c7498ef1504338872298eb19cc392486980ae003c008800d10d1313639b8ba300ae1274297847d0e4611ec618c15f1489309612f892e97ef03cc23e492f80ae24ba5f1cb930de5000e0ef800280371c1c00d404f8532013a312c6030c492f4636e8c8280071c1c0014b2b8dbe2caa516c01f1459006e14c801a83cb1b8c0f24b998dc63252027c707009d22d637488b48e0702343814b718af23132591c6e91645152e371854a90f71bbc43d4b2f890e2f8a581c6eb17a129963718a6495ef15e45814aef8cca30923c8c6e90f212b1e3748b7086bf08841af4ac384ae30c21f7c0ab07dd2af65a8899495231afc163896892872b1c439c057001a00440078872927f058415c493b934a1aec4d1493783aa25d2499c057152124be0078bf69257202c1d5490b8a32135c2a844518dc62e7a0e0c4a30775015e02b8af7125d0166368803080af24ec35f81c108a2016402b890a8383016448584a5127506660cc81c0923f03ac15a491b90fe319a48bca63108e249a489c1cd0561035600980d4921f0dec2738a1a889f1454391405980b2244c48b40599276113c487805912862bbc166891a92270afc48984518d8224ea036c6611585016649d806d00b224ac35d893f08a2139c5aa88831092207c48f80591256121c1bd89279732119a491cb350e291d062738b548c77147463e44518c1224dc2d98932814f065c0e04099840a080c0cb81c2812b146455e409389ce2a0203dc5bd152d016649d805900db1afc49140598c76127c02c891b00da1d3c49d407989e21bda03bc4ef06ee119a02cc93b165e250c18c8b2f128618ec07b80590da2114202cc0950c7612bc3a0893f165e250c02c80990ade145436e8717111e21fc03b4057812a024c02b8109020e029c06a4077812a016404c863b095e15bc3a0893f00f201dc03d8527124e31ce26e8a80965f18ec24f8099012a0164297856e8c77242c3a0893f0132025403c807700f6016449d849d0ade149c49384dd08a618ec35e892e923f2cbc48f4c6f95422bea31dc741127e18ec39b89430dba1d2c49b8b2f123e122c5a84c678dc60bc437a474198ce1d0449d4c6987b61322633c63b1275285e2d88a1698cb298453c4c6382d2154a62ec5ff0b1d286e3048a1a965717f45954c5989ce2cea62bc43906f619f43cb858c98a30a0434e4c4f8612189a626c5fb0bc1311e00a80d2848f091c21e4c458de61bdc30782fb0ef530ee1308341010a19e2619c405028a01925edc45917b5309e099811e984b16dc610c1d30b452c363098b0c82e71d34610835302e60192610c74d04fe0d4260ec87d0f6e220c26084bf05b6176c3d54c1b8a8630661998726982f1ccc60ac677180f0cc43924bb78dd62eda42dc4490ea215da3edc05510b6185a2c1c7db0999001e0038582861b001c18643bf800e0efa1d4c0070751103e003840e8c47001c3114bfb800e309a5fbc007180d01fe003807e91c7001c471407d800e01f201ac007006902060038080806f001c01b48d5800e235201cc007007118be003862e96db001c5b64ba7800e2e9a56cc00715b12a260038a889047001c4114a3b800e28ea032c00700c928e60038a388c4f001c3134bef87ea0f72439c00710e52fa609f818497b319ac2d446fb85fa1bea516c1a9034628b25e7c5c70db52f2e335872497871cbc39246898d1215ca464c5b71539228e29d847c9053158c266482581e60ae2013c3710af61642012c6450b41008e221869a801714bc39d8b4880131cbc39340079192009400480070016232436080231055009601284a51049008e41482cb11460094011802707d716ec1f54b9b81d629ca5bac4c9085217ba5b2c54301e61cac5afc59f09052d361d18541169716a45a2c2af09052d06075849f1515223639e888c967f1b8c37a4b2582f615ba58dc32f0e490e0614984570fdd009601283809627137437086f695f7114c26e8468953f09b454f4ae189ce2be255fc5b70b452ad624f847c9157047c26648a98c8e2d3a012c8a9004a0aec45548d18e2e105441b48b989162d2a453c1ab15a1227e20f8482909707742d448438ca21e1a3f8c41f0b51117e17f845e80b71d1c55f4025801600240038843000e002400580250d7621a2012c8a900b600941c0c84b114d022627786f2804b009401182bf113e232402ec4af0701016e04488d11152002c0048007109620ac003800b00120c8445c86d10dd232543f882f70de2016c57c84e7156a21aa02dc6e906420a3c02d800b00120174003887d14c21f943c882e10a2a042c2668513156b1afc421484b8016002400386c110850226570884b000e00240058089156a1c92570c0890012001c0058723156b1ce4421408980160024003808910862aae199873916bd022633b867501112a9e1ce84b294fb1cc43914a7b894611f253cc6e90e2d29d60e8832b056d239637186f291631ba45a0458794c61fbc2c3846691431b7457648978cce1504391488d865e29e242fc57b0afa1d6a425c5430a820cc40444825804a008c635481786f606ac425481586fa0dd451647f98f2621f23edc421099d1f0e0ad83388f83055c0c34625835a2c4a311c6250c460192186c30b061a01923cbc84710c91d861bd84530c6f18dc2c6460b9256003c006885e8b07)))) (q (q (q (ReplayFast.packedGroup 6 0x263a452c321051e0ab23b9c4cd050a1274545856f02b202ac613454d81161b0416d89890d76263c35f898109a613746588983099a0f6c0ac811d067a01f2045c6c105b6262435d898f0d7a261c28a88a501161914214866f194e15344c586090ee625ec48b8c1d8dba2d543688b32922f19ac4c8477382c2058c159454d81161b0416d86591311022e36082db131231f42fc85ef195a10840458ca702c21534159897a8a9b1dcc0458cb50d821aec4c786bd130e31f4304898b0bf2245c4c8854d114a145401887910b8e223c628887f150225f23b9c6c105b6262463e85f90bde10840458ca702c21aec4c786bd130e18244c58cad122e264436e88a50a2a1d34159897d0ee625ea045c6c10d7a0b6c4c48c7d0bf217c404586bb131e261c304898b122e153412b824f183a00c42e381fe983b1b0435d898f0d7a261c63e8609131617e465689171322153428a82db13121d2c60e8527111e260c43f8ca498fb1b0435d898f122e264436e854d114a145416d89890de621f45308717062631f44c28cb5183a1d3c18c897c98fb1b0435d898f122e264436e85150a9a2294379887d14c21c5c18986bf130215146518453130614dc29d8ca70f2200c463e897a99471b0448b89910d76263c36e88a50de6220c40f86bf130232f42438ca2997b1b0445286bf13021af44c3846706f6328a48bc9170e6a32f2656c1630d820b6c4c485ef0be2108412c8ca6922f1b046268985114a145435d898f0d7e260435e8987131618245c4897f06f6121c59089171075153636086bb131e1afc4c086bd130e1a9c354854d198226446268725130a1cd4656898a9983153445286c10d76263c35f89810d7a261c368897b171225fc1bd8cb7131616cc2d08cbf88f20aca65bc6a90d4e286a2a6c6a90d4e229436086bb131e1afc4c086bd130e32cc5c485b312fe262c1bd8a1a85b71b042a6898b05b61cd465b8661197b16cc6598724996f1b042a6898b05b61b4e3308a4285b70b6c64e86c112fe32dc3698984997722c45578c668da71b042a6898b0e9616cc35e89870d7e26041bd86d305b6173c35d898f15721274653847d08f605640a980e9074215d42b88947088e134c24583df16ae13444418983103e014265bc6c10d7a261c35f898112fe0dec4c886bb131e17fc2bc84e716aa310e44188490b192bc60e7820095a703bc08e80ac8da71b044c886bb131e1af44c385ff0af21afc4c086d3130a139c5aa888310922b4c578897e95a72b4c360854d18852b4e360854d0cca262a369c6c10a9a262c33286d29257127423d46d38d8215344c5874b05b6127423d847d07221b042a6898b0d76263c35e89870bfe15e435f89810b6631041d085a315ba25fc415825106f60394569858d128e10b4426848b12550b6e36089910a9a262c35f89810a2a1b4c65b8caf15de32e43a585271306114c16d4cb98d8200c265bc6c10da615344c585b30b42109445286bb131e1af44c385ff0d7e260465a8ca7130a2d54441881f188214ec4bf8b63130532d636085310a5a329a657c6c10da225ec2d98ca183b6168a369c6c10a9a262c32284290da619946534b73864223ee3f7888f0e39229636086bb131e1afc4c084e719691b4e28a86c10d76263c35e89870bfe15e436f8911114a1afc4c088d90a6226142738b5710fa298438986ab0a762edc4c1454d8b9e1b0433d86d30a9a10a447d86791972097c65b8caf0b4923ee369854d08521b0433b8543194d1e1613086c10d76263c35f898109a613746588983084613340ad8ca68a9b1b4c32286bd0d82261c2bc86bb131e1b7c35f89810a9a25fc1bd8af7108a286c4278cb1077a29222a6c54d0956288a2a6c6c10d76263c4c286bd130e1afc4c085790dbe243c650421f89ce2d5c442885516e6292443e87b710ce220c42488870bfe15e436f8a1b147a163c33e867f06ea062c10f8431048a23ec50e87f701be1d7c1e38115016e21ec17d854d0f091b4e36986c1194632de35e86c1130e15e435d898f0dbe1afc65b898099731af436089870af21aec4c786df0d7e26042dc897f196f0dec4878a1b196b261426e8527130532ce0b185a30b4210944994cad921e328a369c6c10d76263c35e89870af21b7c35f8981195a264439187370da626142d0890f195f0e744bf4cad8d821aec4c786bf13021af44c38647195e29241de8cb116ae22143b68cac99631b0435d898f0d7e260426984dd0992260a657c6c10d7a261c35f898110a62124656caf719472e244bf4c1d80ae1b043c88b2312f625f4158825704a20d441ab813d14710b6e12186c10d76263c36e89110d7e260446c84dd1946329443e8a610f6e1c5c38984bf098210441de814b143a0b6c60e898885b71afc36089810d76263c26e88a50d7a261c46c85ef0bf20b6c08a8c390ff1329635f86c113021aec4c784dd0d7a261c5aa8b57162617e44c482e90be2093c540835112f9328e36086bb131e1b7435e89870626096438b888f10fe2d545ab85f90be2262264fcc6719372abc5914ae994c21edc38b8713097e09342088ae89933075c0ce4c9587ee0f7a3fcc7f90de5324e15d82c712c532460af833895231afc5484c8f89a2132409c811e9917017c2894c898156047a642c0570e4e30c43914b4386f6121c5a14c8380ae00341d44a91952226aa5c9cb9313a2) (ReplayFast.packedGroup 6 0x29f62998a7c9a4b09d40fe4d23866e03b415c4ce18cea3382690c1d514b1347e23c82b8957f198455f4d1d874200e2678c0f319e1346e68b82b9196233c468ccbff0069345e19b88249a2b16c42d24d1381e60cb415c4d1187460cb41958a4510e5343e0758c2b03c629cc0194d0d98622bd2685c2530d4134260ed82b09083003400888409a0f03c42414d05865a24cc1958c830569340e337866d19052d96331866519050ea65b283a89a031eec3bf4b65866e03cc5b282b896bf150c0798b5e99ff198439e87288ad70e841d1800d0071103609e818287530ea4206856b056910361d482b9081a076c67ec541125d10361d482b903b610344974cfb83b62fec24143cb879610ac1fd836a983f2a0417084d3183d0a1e1018201046a0a1a1d4ccf1075216a41d1847919de320a67cc30f00c204f40a282850add0ea607882af03b6131c1d44cf78b46076c4a14cf58b7a169a679c1db066a0ac2678c6750cee320a2b5c933066a33c20c3c105020204cc0c3856b0e4533c65fd854109052a5654a85549087194c4214303860a0c0c0324b2b88a62caa677c33519590b56448888f10a21eac16a85e299db08640074ceb8cee1c92674c5af1285313e1e08a34967315e458585ff167129763718a5c80af015c6274c3380ae30ca186c05706190efe02b83be8753015c1d4440f80ae103a311c0570c452fee02b8bfa91c7015c471400f80ae003a006c0570019004602b80108c5f015c3174b6d80ae2db25d3c057174d2b5602b8ad495b3015c56c4a8980ae2a2256dc05715b5208e02b88229477015c51d4a2980ae28a2021c0570085011602b8044948b015c522406580ae019251cc0571471189e02b862699cf33944ff86bb13f9339636186bd1421338e003898d0d9627f2670c39b0b4d337e02b850109fa019262ec57918b9337611d81c299b71cec5d14c8780ae00446434b5d80ae14f429f8b5c99b315c42ba83fd0509335e11f823d054d33562738b5699a7015c31385f08d1311ec24184a301e91a1e34386889863015c15a85a51862168a668caa50cf9333e2118ccd89a2297c2648ccb82723222664c25f03b9142e02b85070a160192663ccc7142a1b844f54cc78dba1b9c4f44cc58bea17bc12d821a9987096410d4cc18e9a2f3a65ec41f06d20f7265ac5bb0b450296519875f016e043c0524a598b7a2962658c0f1057132be0da88ee995b19dc3954c8982b2322234ac5710d2a15ba655c007131932960b18ca4995316ac2d14ca789ba2d52652c15b099923fe2de88fe994714b464cc3a308f531f606480e50205309e3a88c50955b06042ba4a5b8f8a1dea493c3a31695245e333872290571724352455f8e4e15362af835485b7058c2b9408b80ae1a7434d827f088e2db44118704800f1b042a6898b0b660b6c4c486590b462fc404580070daa2ae41d0847d105617e42f882570336329c077c0ef00f920ae35e86c1130e1afc4c0854d13160b6c4c4865901162ab44c880070e962614620897f06f6245c35d898f09ce2d540bac8831092207c49340078d8215344c585b305b6262432c85a310561a8c12880071572329a003c0570d8215344c582db131219642d9882b0d362e9c2fc80070b462fc40458aad13221aec4c786bf13021af44c381751306046426884cd06d2134c27d814316aa220c620881f12fe245c569837b00fa119c0e786ab006105d628c8985093a05d42ba482b8d8215344c585b305b6262432c85a314b6187c4158a4b9586292a415c0570d820b6c4c4854d131618745d385b317e21064045836907ba309c26681190236329c56e882a984f015c360854d13160b6c4c48ba70b662fc420c865909f6310456b4a5b8d8215344c585b305b6262446ac65902e7168c2f8869d045a2b0a003c6c10a9a262c2d982db1312196455c8c4111aa127436a8cab00ae1b0435d898f0a9a262c16d898901162ab44c886590b66245c46a86d5093a261435f898109ce296c2528947184e1af44c38c4112fe0dec36e85f90c3e2e9c30e8b551106221c40f883f08ce154c355845302da1c5c4c1897d06260464003817294b7223c44a887f107e2d542a885f9085a1a6a46acc270d82245c35e89870d7e26042a6898b05b6262432c8c4112fe0dec2d98bf107420e442d1808b155a264423e80e901e603bc4a3897b11aa073c4b087910076296a613c6c10a9a262c2d98ab905b6262432c808b155a26446538caf15de00c43a5891b893a1b6a48bc6c10a9a262c16d89890cb231044bf85b317e20e8455c85a301161afc4c08485091611f44a380e501d223540eb8ca68f0b105c6544773911e10ea2a6c7730d821aec4c786bd130e18240458917144615343c2897e922f1b0435d898f0d7e260424e84a1130a25fc27387848ee71b0433d8b8912fe1dcc3c2c0570d7a1b044c386bf13020dec48b86bb131e182404582db13121bcc50d88830d6621245a88c13090a122c0cf847d08f6251c07280e907460e841d488d5043232623b9c08b0d820b6c4c486bb131e1afc4c084d309ce1374658898513060f641e987728a9b1b046138991011632c435f89810d76263c26e898305b6262426984cd07b2139c4c286450cde1e14653854d02a225ec2b8843b0e9e223c48d897c984f1b0435f89810d76263c273898501161cdc39187850e4d245e36086bb0dc6)) (q (ReplayFast.packedGroup 6 0x112a72ec7a3022d396e4dd89911cb30b244af4e579ca20b0c4a34d6d9ada1caa642c49d08fa24ac39b8c849cab1d3c729c4af0db515a61408203040a065c66e81c306b208f42b44e5185760afc4a548ab801a00446478e2900c20fdc4554e4f921e1acc5a84e4d8f422b1a725c0bd117139267248e4b0a2539262028e489c97051409f83589c930ff43524e47936239164c38e4385922552720c2bd1c7f0b2c4a44e3d92ba26e4164898e9c7710143214e39882e0fcc1424e3786f62732668ccd10de5204600688109c6b0dec719ccd51c631dac4574e2f802a03d270fc2bd1319365e6cb8e1f1997132466584d09c5b1ccc3934863909e218a715c3310666321a694c28f0dc60bc463383151a5138a621183de9adb02146b64e278dda2dc2712c13700c9388e4cd899712f62bcc4a44e218e7e306270fc5631515333e2138cce8feb02ac3fa84d107ee13326d2cd911b4a01fa70ec3d910dd21c61ec8870861f28e4118830e9c3705540af81069c3306cc1534d4787a6351a434c331066621a270bc27b069d361e05484729a571b8c6954151880a1322099c1510266361a6f1c6e31bc537961ec8ddd1bca28aa6eecba71bb938263768e089023003c00888109c2b36fc5034667810a021c33383390e51384e19a87249c23319c4d84d7b9ac235ec6a48dbf0bfe319c4d58cd5135d383e0bf85729afb35f459f4b7587b62dd2706c5390e453496072803497731ba45dc41cb83963492705c49b08f530260b18c089c130a2c3c9460b8022182a069c01301a5381e0dc81fc80b70c4c18c805b136d3816048808d0ab1016e411805a9c072c3435980769c030a043a8830306a11896312876b0afd37fe275861316a92c1e2378467017e2c1a6fec61505f22e326fdc08107bd37e62bf877a9bef3774007865f1b2137d601e83b0848306041ac422f842e090203cc30100f10666117819886fb0df4309858c9be71d143824df18892126c2b64b958356317216ac88f05aa2e526f7c395007137b668282b29bd72d044b64de990aa224a6f3c4f109de1dea071c0e30069379609c84d09bc70bdc14582de922f14f448b4de18cce1a826efc6670e512ac65588714972b21fc5ca4c87801a321a6a0c49f1a8137761ec865d0bdd322e1ea8010985b018c64548c5918a30b20e4c1c900c9376e4e88439137937662b283549aeb00e46ba4c37986e263a6e4cd551b9228326ebc5370a7600426eac4290cf130de61b89769ba716e40194dd19336139c4cb4dc9940e272c4ed89ff1b9227d26dfcdbf13dd373e6e788af1311373e4578bf912e137364e189d3091625526e5c5fb1b9315e43238c569b8f26244d982c912ad2a364d88a8d13392dd616e8b7504b600426e2ca0d0c8e28526ddcdbb13ad370e17e8b949b8326c42ff89b29b7f139c4ea4d458cb635126dec963058e264a6ddca0d09ce27c264dcc9b150122c65408aaf116136e66be86f69b6f17f433f4db58036262a6d9c01b131136c60ac848296eb0f645ba4daf846e0c426d6c2df0296045a111c683044619f26d5c2e505c209241094d938dc6364a6d2c00d023636940324789826e1e220d7cd01035d17d614789a284b717bc12d85f49b5310ec4ce4da795f2262a6d2c6731b4708542f84da1823a01f26cfc60914c936763b58a649b3719dc0e985a89b33149c23d4d978a4e13226cac17b10b52f5e5eb82de9b270bdc1724d9199da17c26c7c119023a363c0324d8d899236342674d8f97fa01f26c6c15d0151362e33282791aa536264f9895b0912276243aca011412285443a876b16ad10062498a8a87170bcc1c584010991361e006811e9af735ec37b8b5716cd36160af8c829aef00541ed8d769b07277400d89809b0324cc2d44d79810a35e2556c73f155935fe0af815b015a01f26bec2f705e225f244dc89b136d35ee54089b09a1709846854d79810e0d026bbcd7709a1358e13f8d629aef04e40ad811e9aeb00d42404d5d940a28445058d5d131935ce241847b094a0fba6abcd5b1425312e5098d5712e90fd6625899087130fd41b383889ae3263414582e09adf0a2c17582e09adb021c19c4d6b8ad6320c23f4d698b76212a6b3c9a3057626da6b2ca0113ba28244e68a15141e27dc2bc890e9ac71d1c35041358dd21bb450440a9815204d26b0c6e30dda281a695c28b1a55357e05583ef026a0422459c8990de921d64598a14808f011c1c7801510e909060db82409abb17f45324d55913235544ff4d5b8da2268a6aaca070bf628326a6cd4d1aa9356613082590be1355e001898c9aab353c50a4d538ea21a8209ac135023d2aa61458aa89aa326d44c582c912b135266a489d29a9f1b743728a069a9b1b7436f8a089a9709ec1204d4989ce27b26a3c4050bdd351603283d311c5229636888a49a87018403183109a831d44556431d863a0c7c50e41bd837a0a9a69fc5310a5a2106007884083d31d440f44d3d86560d5a69dc6a10d36093c11685c105052bc60d98af0959311245644d15839e345269cc5a10b5216c40ee4d3783720a9a69ac47b08fa0e8c0748c82825704ac3814d338dfa17c2698c5b10b452efe0888bbe99eb0e7467a4d2f84ba077267ec54319f92c763558b1c981b1aa46064d2d866e14d43954d1b83b60ae468d847911d534ae17b8a651a531e841704d2789aa2bca5e1c6691785) (ReplayFast.packedGroup 6 0x11f40c384b29b5f282c4fe8a05071627640418087195a19dc6cc825d139235dc57b8ec5109a297c4058da587222d0a6ccc083010e32b433b839d04ba297c6bb8ec49b1f291c3478d58983f0bc460f4d8793ea266c4f789af13da17fc6944d338e46096469942ed85da28ca6bbc0150b520da46474d6d8b5a3092670c5bb1841337e1a88357060608fc09e831099170dd45168c5c98fb139c6dc47978f2e2c3a634c5bd1d852ff66ed89d694d339cc4e84a478106021c7518b809157075467043d187a2134244dc08507b2323a24acd6713190f4620f836919290e2e24a838a823f01841e8807d023d1b7e36f85e1148e22ca431ca0d05ee262a425ca070af227fa3cfc6091a5513f663484c9099a0f4c08c8ba71b1d11c6254879e837309f40dc820488030d4c6d78356871711c45dd838b0e7a379439d8539170235dc33586bf0802140466f84fd174e112c2f88bfd1ab208b474388730d3e0cdc0aa85b718fa226a200cde5170235dc33584c9099a3b541e9815b0d1e3694439438b8d9211c429c8b811aee0e2c70e84f5080229a4249815f1b0d11c6364847089ff218c33e44718a7213fc3308b7f08e2020c76b85b7109511c627f8661115613f4706873d08e2245e29c8087074635b46838c8a88e32dfc499853908e216a2455c4ff0cc22dfc29c86bf1daa16dc36689168fe3047464a447187423b14238847c89ff13fc32287f10d7e1b143668ece89ff1fc427f88ab07461682455c5391dae3a8c5bf47f18a7210046cc83a30b330e8476244ff8d7e166426984ff1aaa35843f886451da51fc627f86bf0a723b445bf8e0d0eb20ccc43983a308e211ea2ccc6bf0b9a14e426484cd05e63b343f886750b3236c445547f18a7213345bf87f102b60cbc054887308e60e8c24c8ed987de120a70eced90cd61c8c5c086bf19be13fc70e8ed10eb23b6e19988729db32e043358a2b099a3b340ad88729daf02147534ed589923a4c266815b1d453b4e4e489f314163ad4508484b810a056c19b8c9509a2005c1b4884a9da319dc708ccad0e460cc43ac4b679aaa358443f88511da222cc5b38a491c213b465068a0716e227fa3f8c4cd09921cac0ad833903aa1fc44394ecf9aaa35844e489f3141628444c6843905ee2e42766c6bf0cee32b439183310d8a1d6248bc91712ea0fa44c64ecb82ee0d3a764ca0513fa17fc5084ec783a634c224ac53909293b1666583df192a01846444ec383a6169a753c72b02b6325426883690b4135a6041872b02b63254268801706d235a26b6c6751ad9322e6478c8b1d4e37ea760c2c712893066304899c8a7b14f454c4379908e10e41bc453f8e7214fc60c4ea59d663a9275fceb31d261342610c66f184121c633688709d7b07546864ebb8cde17da730c5791cc13ae65528b529d6f243c4ce4add95ba003a59ac6dd166a1c4a75ac43919a13ace21284290b413ac64ac8eaf859625ca74bce9713ad3ab61d1892a853721242c9829b0f553aae4e38647138930466088a009d5318245c64ea78846107c58b4ea597560f6472b84c89d4730944998a450b453a8613086789bd3191c37285fb0af217846f48b4e9d3f00dc01c85a49d3b074c13a81fe9d3700440078e86985f264461789789d3316ec0e985a49d2f191c4ea4c29985227da731c9b1136615e47314e95932e266c4ca899f133a15e462b4c258b4a30942d04e938846107c2d044278b46109c2d24e91883215d2747c74b0b8e394a2b4c74b0b8e15a472980449d1b1b7438b8aaf1719248e36e89229d1708f40e149318dba2ac2496c0bd054523d6030805f0c8522fe45f88f5126228d245dc8bb11e224b451a4e89880a18fa743c039006a120a742c98f1d07269415f895c9cdb03ac7368bc883a309dc0e882029d031a9434d8255050539fe2ff89889cfb03cc6414e158dee2e3470a85ff1a9139ee6b984d09cf31dac2c94e779cee26f4244894c9cef121c246894e9ceb26bc4a982c9130939ce4f689f113822bdc4f74c9589a232542664e63936a398c4d84e71933a267c2fd89a09cdf100c1c74e6d92660ad237dc0c701c202b20f3c1e70df505ae0b585529caf30b471d4b878dc61ba450a4b5d8dd20a3c5c349178e7a39b448b8b5d1c56395a736c73d0e4e245c7154191832222922b4c5691981396672c89ba9c87390c4d84ad78d462b5c34e4c75866231d2735caaf0f2139a61988e6890d70034008886a9cd31cd472bc6690e4920be0068011001e20ba435c00f10d511361ff844c954712b40bc8570888b11145514d65817e13a4234477d8ca61df216ac5fd05a931162a58c449a370cd468d4bbb8cd638345e58a9b0e46150c49985a910e609642fb8d5907f232f207ccbbb01f12ba63738ae8814b037c05242d58dda0b520c3c0a9030d31163718c448ad31d442b44d4d9a9a359259bc6e9166d370e36f8dc29abf05646af4d1b8cee346a2afc73f0abd2a46548800680070a6400146258dbe18926f2c53d1bc92ce636f8b38999b14e4666408b8ea2022a710c5351c41381e13d8e069ac718cc6b14d938516364a6ccc4931b3135de6bb8c6895531b8c5544d2788a6349a63ec49918f92fee0ed8bfa9a7f0d0c72b4c858a4e32125f7c52f1a7d0d9e1b38bee986708fc6194e67813a36aa732c9a912fe0b244a64e63935e26cc4d48e618bf6315a72fc6a5175a))) (q (q (ReplayFast.packedGroup 6 0x384641839b0772107454b40e18b7a010457884a301c2057c0bb807d173a0e5c06783b9076e0fec1818e1700c914fe0e98275040514f65c98afe8a73021c0418275040624cc1a7452b860634dc03244ff88a627aa1e8c0e51a310e2e4f586bb142a137443a8ce117de3ab416ec47d01d23112161c6db000e3af44d382c30e9e063a161c6bb000e1af45008ebd134e063c6608a0f142a27744fb84e715f2220c15f895f100e0b0c16e80e919063094670839d1a990b76543847f1b4a2732161c6bb1d4a14dc5118d4c831f0aec4dd41598d7628520a8c9dd1c6e280208ec81113b1006600c8c85003214ac08e81510ce20f640ac872282a3047400c852b1692006408e852b02a2063c00c873f023a14ac5c087c3192220a4545418f93460064398873f136e284408e838b051e0c5433982c112ea14ac39580831266090c17886e313b223f446385cf148e34c46ac85bd13fa20442fc8d290dea042c441887d099a212440f87e509a616542c682df031e1acc2bd819308da1f2404e8764830f187c43c869c82b300642958d9682a32e0419a8dae823b047429e811d00321cfc515411f8bfa28f464588ae823b054400c852b190e04746f38ba2823b05446438a05003214ac39d873f0e62282c4db8a110bfa047c6f3810b02b2047452f8d1d1a520cf44d141698c0a181c3bf40898c1e02220a8c0190a56054433b872282a30064295873b0e7e1cc45028a11141626dc2fe811f021634a467789a2823f006429584cd07a2158c23d40c182ee0d5a055c6691c25006605586bd015614e41c580c10cd61c8c39c8b810da600640c3811f0f863244266847d02a21b642d14151985a395c56185f0823f36bc1ec8bab02a221c2060c0ab0d7a02ac29c811f1bce05a46788019071602ac29c811f02d219846aa8645193a14fc16184d3099a0b7408583bd09fe0302161c38b015614e408f81690cc200646aa8c9d0c8a17946f387270a7e358421b8e6309fe0c54147810b07a2134452f847b077a036407484850db22d9c2d287df038a0ab435582c312ba25344aa8b5112b113fe73184ff1b0d179674a89a089ff35546998d55105e34a46cc8a06886f276c4eb8bfd19a105a63958337010a35a4753411f8156061c0b4811f0e721c7c5158872823f061c29c8a990022003c0068c95191e003408f83de82d302ac1c581870a721c9c39587350c8a19d4435800d0022003c2dc8e9e803302ac29c872d16b21c9c3358de7003103064ea89d713a62ff437684ff16e10066060838b015614e45ac866b0c8a1cb454c8b3d030e00344978d6d14ae0062060c0ab0a722d64335872d0e4e379c51440ab8a72232c055818702d2321c0608a5f02be2e020b4c38b0ce2226a060c0ab13e60e2c4ec88cb1422139c37181870a7212d45c0866b17760e8c1ce83131c5621cc6d789c9136e1d640a4815f1346121c54082f109fa11f4147888310fa30b4259881f0fca351407b82e105be048c10385f10c322044237809d0576045c3d380c08157290c53d8ccd079a14e46678b7f010a061c48b832f134602ac2c28d391a2a338c15e897481570e2c4ec88cb13e628445028539148629ec66683cd010a245c6bb8a0b18b2221c41f888510aa220c40f88490bfa333c5bf832f07aa0ef423d848514be0c4c20484e70dc624e447e88c713fa37ec2bc8b710d12128c2f2864b013602ac4ad8211041a13342898123186a05a42ac8553086e053462e8e331a56322c0d74a7b8746290e29c8187190e379c5bf8645071627644658a110dc629ec52f8ccd01d2256c1de8a0513e628442738a431aee282c62c85fd1106221440f8855149217843598af319c529ee29c8187190e379c5bf8645140a27cc1c589d91196284427386e3148635dc1ce8a0b139217f475a48cb9196383446581870a72329464348cb8a72232c66787230e662b32465c1870a72321c6f38b7f14f603cc5af8a5f067a348c4654a7b8a72061c6438de70e4e1ccc4db8b7f0012282c3228a050de227cc67389a30716276473089c914f6351e161895a9a2f2d7c68b4a2b810a0e8c48b83cd1999226e53f8a2b1136046c6a34dfb88f6297c1c584b301ca16a46fd85a1039e1732708c5ab0b412b3604283a3122e0f345664e0d87b20e8c6664a7b81d229ea652cb8117761bfc6524de782be056c1e88a5e99e333c45af8a5f067a32c468e4c45801a3a6a2a5c54b1bce31126f2cb810cd63b6a6d8c19b03b936be5c0866b066e21ca6a3cd470a2536664e58e6113fd363e08b82e49aef198439e872294871cac39386610eb11396272877a94430754698486b801a006241ac1cf084d20be7388e94902327241bd89fc8c17274451089ec803321ac3058011001e20bc40888351cc200620c3c5390716061c656867704b2290c5ac87231aee291c6ac85f70b5a1b6472b83f90c8611f4266805f191135de0c38539010619dc656825d1aee1c8c0438ec50daa11f2699ca0d1a5226820c3c539030e0cc46564187830e14e46998335136e0e2c0c389d913e6284427385391a662a0443e87e505e21b8c1308e110e460c4c4d1828f05c2042c6c7825d04c2020c0438d77192934ce393872b0cd21d620c3c539030e0cc47164187830e14e43398d3316fd1bf637e8d58830f14e459e89f31b5e020c043838b195a19dc6cc825d1aee34c47628c950066) (ReplayFast.packedGroup 6 0x94612f82510d39325625085b9073a3274647c4290431322e0c0875106b132164b885ff12dd320e13c8d3c98f30a84235471b8e36253a63bc5091be531163238b36919f233c2d044c585ce1eb42624c3b8e921c125b0cc7718f22d8436b40cb819601f23f6c5330a6a1b5a3d6c7ad0fd930d615c85a301e62d9a32fc1d50b6e343232ec65d0cbe1b5a5d9c65909f9054e0aa81530571200640086f2973b1c54491888f09ba21fc4f28ea913c12dee3368bb296b317c42fb83f907b92c960428087067d2ac626a89ea95371ac4359845313be27944f489bf121e2782533c9c716c627ea522ca9b0e4e33ac48bc5430dad23de21c8a6691df20fc5ef40cd819a01f2458cc6f194d1bee26b8801170517b63a88e0e8bd70d1c20645e99422284c45889b683af1b5c0eb8ced0cde098a1b5c53116490c160eb88ef0b4508ce1d0847b0a5a086623f8a2f08f507ee4af864712ad07ce1908ab081eb36240f781f3090a11fc23d81610a5a14bc0fd86d701ea07dc2e285b50cde3a8468441fb83de07ec2de848503e611fc078895b13460b144ba41fb890a07cc48b41f79d6630920fac66b148a2f620f9c39d03df256c4ec848b139106f61fc8cbd173903fe28c8e6a8103114c550846c806f1b1c0de862301c21b3404080c7006e07cc03e86c1039e06cc0ce82330bda17ac10c85a31c7636341d18ced01fe121423a849f1bca331c4ec81ef08a627844f288f7137d03fe074817708fa041c0b181fb01fd07ce1d0803683df30ec50840378102031c36680e10d8e06f43118e6f03de19b42d481cf16f600da0f7c6c703de16842d485bb03a607cc0fa8c350dae386c0bb833306b2127c3a941ef81021b3407086c7037a188c73785e90bd6031c152836b00fa073c0ce4081854e02040bb81f703de07e6336866f0dad07de040817703021b1c0de852b07f2335c1d18e190dae1bec337827503a633841a887530032048468e83d10159020636381bd0a560fe4153862319ae1b340708e6f010207e40f681f70b4a040423b8108810338641a78081060a1bec3368b5883df16840f785a89877282c4fe8b7d16a2272237dccc31d761b5a182c15b0df5020670c8080837b018402f8305019e06f432140ff869e03fc0fe4c3583a607cc76586d6982b305461a835104ea07b4213c5a3084e19e261ac155183735e47514c1586b20d4c0f68c3b0b452a9e2418aa708f92d6e0b18b5a85b71d240bd82db06a52fbe3238a0a974716dc14081fe81032e8c03e407f9a0a2bd203ec07d010201fc36b4ba39a3a0daa5cec5e90b41187632c80630c3a1a7c1f985f315860dfa5c5c181095a2ed25bfc1d50b6e0dfa5bec9d909ba279a5b3c6650cc61b5a1dfc3bf0905189e53f83d90a6e132409c866d175621bc6ee86271c75236e1cd88da96cb284459a8a1296bf1cfc60a48ab8e7614bc39447f988a61fe219bc335066e22ac36b4a45958617da50bca21067a075450b8a4502be0ad25acccc30bed2cf6389824d0e2d2ca62d985bb00352c8e21c84d719a12bc63a786da959b242448689391716247255dc3370dad1c6e1bd894c8e33207423446a78e361a9c38c4a9d903a2d8a549c99f15ee2672543c73918ea31dc542cc1b001929ee3048b8294cf05b4246855894bf146459146d7801a321a007c2810b922de2006c00f0dae0032497c5150f2100e62298b29012900462e38a66801f003c6b5400d801e00440068039125e1692244c9f50bca122252bc49b1509291e4ee84e71429290e3d3805113d1039607480e515ba00d2517c47902c23092515c4a1124b0e742dc891788f63acc612816108fd02ee05d846891ff0ba458948f7939e277c4f485e5198e393a467ccc90b49232e5438c4101d22d9219eca17074207542d88427144232c474f833d195e39f20c1c56d0aea04fc0c148bd8e9e12ac5be48b9924a00644a0489b96aa1dac5fc4879841e0b7a176c2ef05d921d650a851913d121ce6e889a4891325744dc89a513b628544f4816d09121464549809490e32744305856308cd21ae47b89a4905f22f450a482993c227a42ff89e28f872bec23587a793960dec4ff475d86f61d723b2c999063626b2396c9b909ba26aa38fc7e111491b66298849d08f91b4e4cd851913311a264a484e58592264a1c5ca13074a05444ee8a01103e0e2c369868913ee1c7c0d581a5035a25e42e386d913ba250448288cf08a62f944f582c3094a257c05e88b909d2139238fc81f140227741d2815107161a244fb871f1092295238fc6b30db3119c27381588d131b4c1d282990d1226ec2b485b31caa30ba369c38b074a05444ee8a01103e21244a08905119e283c35d8a151c0618242c685950d6615f42bd81ad145e11aa1c5c8490da61aec1c58a148da72774245895f090e27dc34489bb0b6639521c5c9dd0916257c24389f7090a0e940a88a01141e18245fc89790b760b0c1c54689868639647478673858e25e226cc0bd091611aa0b5c4d902d517965c989e913ea13544ed45639cee270424589528a7f2f4c15a82b30a6214b449943fb8b763af21cace9307bd072e54e8a17065a2912070c4a301c201040828bb5018e05dc1fd853f039612041ca8d748a7f0fec0708aba87f7010447f80e1176a05dc0208105018e072c6f780e108fd072e0d981cb001d0ede703806481c3128c02085bd0a7e)) (q (ReplayFast.packedGroup 6 0x26c26a7cc850bfe26cc6a2c2c71d921b0469f4d3d9a7a34cc64282cb000e3b2269fce7f130d34f64bb895d059634e64c78d378d823b22699c9570bfe255268ec75106060d4c1a8817f04fe019264cc52d09263262618cc310561061e32c837f030e2b0a683c5b70502314434f87510f0933d60c087511505323e17e8b1294472a5c1ce8c8f144531be05e8c6e99bb121c72741bf832e06fa66bc6c11b71183630681a91825003e14084490b92003c352861b0c5618cc5448ad90bda05fc2148c0906aa098436b4ccb8a3e318a4a1c5b1128521e60cd85f0829f05340a78d708f4329943afc7a11bc50c7614787630ebe1e2c18e8878993b05846814c9593ea10e450640f98dba03e260fc6e3183d2e7636e8b9c8dbf173c36f4c759a9e38525aec6d116b9016e35d805a83eb19ac0fa4b998da22e62161c0190585305614c800681e319ac2f7407d81e201f2062c0c500f90326064807c818f031c03e409b813601f25f0c94f12a22c4c4ae4b2792d613744b4472d8e5a26b2445c88b16212bae3468958948f25344a98a4717c1106e0bf841a95af0b244da45639cee158c4e8400d8e7231d439187270ce20ccc0064ad3954a2c3a545cb11163e26a2523c9530a32254251aca4713ed250e0e5833c916b29943a0898091471b444d24863930a254c16582bf12da285c4cd47f58cf2266a202cc21080909a624882691709046e08d807c8fe333b475d44058dae19b44a1413f880a0d4c1a8813f047201920fac86f03e914fe075853e8e6f044c51a465580de01c432a468d8d7628ac34689c7141a1cdc35e8bbb0d7e27ec5018d55189a275c71a89f08e6f1b044c58a0d14561a3400c89e50dc21ce439b89b513e2135c5768883103e1af435f8a6713ad1a36360898b0fe21a342dd86bf04aa39544f847f18cf226844c582bb13691a3650786899b6a172e5058a0f0da226842e58679894a2f4c50c8cbf094a28641d18bd302c639b2313cd11065a16940fb82af19f5172e50586c11416283c4c586d113420fec758459982c63a8a2b3c4d506f62baa12ac5670b7609522b3c5670b9600522b3c9d709ca279426a8a0f0d7a299c40d881f1106298422984d50a321b9c35e89fb126a23e41fd86bb1342348c5068ae519aa2ba2272c6bd040607b43138ce10dad095614c89d70a8a256435d8a0d1b76005402288631b4e0a2c44187d9057e24b44d0819f07d5070e74581c300c6397a0f9ccd7129213944bd41ed8d7e02a60f980a901af074c65a40a98b76004c06b82550dae02a455c81ec815316ec2578e530a523a4c75f84c9199602a42b3810284ab080c00941f3802607cc5b38203894a03a445141f381ae004c2dd81ed095e149c1198a8b1d5a3b120f6c0190d761d5c62a40d7802616ec00c86bb1caa1294161800719820fec6aa80151b9234cc06b851508f611f40f9859881af1b4445a888f10fe299200acc95152d004e35d8013002a2bbc1fd82810e9a33042dd849d09422ae472480450dae2b5c008853b0b3e35cc26640158026005406b8c9d19ea14ec5b340d783da011406b41ed808a00542dd8202802b1b041fd80130b76073c0e9801481af1b041fd80130b7609dc06b8201039e005635d80151572347403e86d714e208642d08dd71996127432283bd1c8e38f46bd888510aa29246e340d78026006436083fb118a16ec35d813503da32d4322868d0db6001c24e8e5b1c7a35ec43e8a610d121b4438a40138026095436080d7093a149c5458ead0fe9035e35d8d550032354472d8e3d145635ec44188851092219c5348e65087219f41fa81fb0592303a009c25500261b042dd80190fe219e459380d7040a3a7402286d70a76327206bc0130d8216ec66e81c300be035c5698ea3030a0d3a33cc5bb0e9e22f402283fb0cf20812593c2550b7614dc1d18c9d1d5a341c0f947f184ea1fc238fc71f11051fc612a85bb07f600520f9c0190d76353469986d11b92355409a83a31d2616846b986450996134c0f940158026005436b856b1d661fc200ac53b00291fc67498e7a802b005404287f0906b16ec48d467999ba305212ac01904aa005c2dd8d1d194a3a642d281d5164d095603e8a4d073a00642dd8835039e168c33c8255008a080a5f4c35906a205545f44d33933e26744cb89a11336372c4ca4cc38da2330a652c3a10b4104d6652801902691e5e13685fb0f2e1d0a691c6a90da226544d08eb7134934665078a15139a280468ac48716a13436368801a91370dec304889a98df2e4c6378aec99fb0b2c4b64b9986422e62579ce7715e6119c38d895499e302140bd853119b125964b0894b1d82251a4b0c96105960b244b2496192fa0b344b04cef96622c4a47bca0d137225744fa88f71395333e66789ee96471b845914ceb89aa349c533895515ee2532667cccf13a92ac655889dc99af34fc728897c999f255c4f18d27131129660e78a58964f333c33c8085164d333e67e8dd498fb26e437189ab18fa26ba627c3c3189d13664a2837b09b133362868822856f11741bd871b137e349c4bf40fd81fa0ada664c9e108a6274a663c6c1130500e62438038998725ec71f8962996332c44cc403989aa00e2658c96b057a260a056c0ad00f92f0e5e187ed001132be39281630e4503b64f789df1382294c4e8403581da00d2652c6ed0dde278a27fc4ff13b9) (ReplayFast.packedGroup 6 0x168c60886d709ba073c0778cdd0db227ba217c74f123507ee32387070d820fd40fd842f07f60afc4cf442f8c8e1c1c0fd86c107ea0b2c4b844138d7e3a5a1d6c9e50c8e278a16cc4d514cd014e709891680771aec2d68053003200ec3398b70807716b4029801918220b646e285bb0c8e25cc01d8b95000d00ee16c86470b5a014c00c8dc51aaa21343b6880b110a00ec5aa86bf1b7500ee02982d90c8e16ec4b985b9138e2bac01d85ad0032304435f852712563a5c1c8878e85b316b40298019182235542dc85bb14120b644f786bf1d2e0eb44ab801914122d044cf86c11a190eb64e2837b12e200ec245852712560e441d68805108e1b046e742d980a600642d68c11140e16ec2dc89c51aaa151416c86bf1b7d0b6609a8a0319ba275437988831092006450489710d9a26246068db280a716b42dd85b9026a014c5018a0713f2271416c8c4d0d7e23344f789d51536345216cc9e31412280c4fc8971138a1afc3608e971312137444d412b89ae2d5428c88ef110d014e2d68d550b72014c4f489ff1096272c6e28c4d13ea159c5fa40538b5a16ec2dc813500a63134095897312ce25bc453896c82571e5c0298739189a16b46aa8645026a04ac35985790bb627844f6844f0df504ae0298c4d0b5a16e409589c7137e27044e18a7b110621243a181518d8225fa095c79700a631342d68d550b7204d40a88aeb0c92192c09586bf0bca29a43b688850df20bdc003412b85b20d0c21c84d7082623c435f8be313a633244418887090e207c41f85510ab21f0c28d812a8827135c2b38ad103561afc1aec6c113010b6662689df13c2243c126c6bf139d05462d681510c92192c12682cb198d09361268c4d091a1e7a126cc4d0f3e00ec21c84d71676220c4438807107e0ebc600802b17be38141ae87ff0725054601d8c4d13f627944f8848d05b20544107824d0d82262c5ca8de30fca211216cc4d7085e145c1e18413075e201443f87e710a20b6437c4151989a27c426b8935118623e4383865710c201d40a8884510fa317458686f903520bec3c14151822631344f8851b09ae1f943db84c30bbe364c65f40538b5a35542dd8c1102a2191c4b989e511e61db44428b5509ba014a479cb95197d05462d68c110af21e5c2dc85bb006604d4507897902a223cc5d98d4c82a327ac4e68c1112fa21343b786bf13ba13fc0a884dd08ce11b424580af00ba257a4beca0f0e8630a23cbc797189a25f460789ba92fb16ec569897d12e52b4e3cb8c4d0b762b4c32386731ad52b4e4b889b312fb0b1c00347978b5a35542dd85b90f2e280c50389f9138a25c44f189b31a9227ba3cbc5ad1aaa16ec2dc81351ada30543cb896d135e0b1c4c247978f2e25dc4b3896f114f15e44878c968f2f229c4be8d731972135c4f08797130525f64d684d71371229e56989b1137225f42bc88a695a709b45698d7393fe272c3cb898e95a732e45698b3a9adb2bac4b982cd13691ffe28d87fe9a9329ec21c8eb8997f1b044c546738b7616e40198cbf0d82001c33981e3185d32fe2d685b90d7e3532614c6c107e92ece56881ab0d9a0fd25b8c01903da25e43608d6c8ed71dac5aa48b581a211ca431c99b13ee30a421d482f86f622ba3cfc6c1105d125e24e84970d821294009879f16e2254c4b6882f859626123cfc6c100261bc451a80591ba1004e5c984d30f3e16ec35e8aef1572004c4178bb30dad1e7e37884d317261b0451a83fb1ba20c843688dbb10c6338441784cd0d7a001c085879f1a91218e5c981ed1b7e17f44548863155e22d25b8c497094a0fec36084e712d2253c1658980958b1b943238b708f832b145ea84251a0a32fa09dc0c30002399a082c10502761f02339c673137530663448d0d183135b64d382bd132135ae4dd89a7058225e2686cd0d195535a623d8e9119b1353e1308d849a7f18246334d338cea1b5a4a3ce41128e0b144bd46898e0e1a223afc75f15f11df6441889115ca1df265cc96713520b1c4bf4bf78a622fda45ec8bd0ad12a160b38554922f150448b482b8ea20a04224882a88e3142c23848998886353a435ce69112e2a12414c6d11971106644c86f11d9216cc20c886b105232143608d3f1ad234cc72a82bb1b8135a63788ec90d8234fc20c82bf10d520a6378882899ff1fb439145358a6a33fa20fc425083e13226a8c0f30565169e58b8ca500fa169a414cec90d8220a469f44199aa2226437888c908313586079859f05693546378889916ce03cc53984188b4f169c0ed83be9a9f1cf46f045138286144a417c53b0a6e1b5a414c6f108321bc44178dc11aa207b4414482f8de2358441788990b8e17e4140874d1982315435286bf090a10b46a7801309ce20a428c8be69ac3226439a85c70bf235846e0866118a135863788019105235466a882c91a65354644c86f1094a19e45e7886b0e6a2e644174d3980321b04054803080471d445b380231a7133fe1998cfe9a7b1d4429685311a732d9c36b82790d3934de23f847b01d207da072c3a107460392642cc8513d9106620c8ec8990b17fc4f7485b895a216a20cc6c11a6e321469c8d3d1aaa17e469f82bd10d63b243a685b316d22d9c34d8ca10b42106436b4d4f93aa17fc4e94d379a7a25dc69b898f057a21ac33c8ec89a8b34145e44d399a8a25dc4dc82c71a7135166428d4f1a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc1f8845f172e01743e5828b0ece1e0c05a87a90f7a1f243f781b10492028c0c58dac86bf21fc371807905ee1bdc53287cb0516118405c87ef022e052c1f5432386460c941af8d8e87d7378c55483eb06bd1e5e43f86e305ee082c37b84b516f911d643f86e305ee1bdc2718a6507e201743e5828b08ea1e5a3ccc1931bc5092637182f705160b846c9824903251e5e05a87ee84d721fc37182f704d6082c37b801916fa2994505860918bd107e39f866b0e6d05a602e887f0dc60bdc53286f709c605a41f8805d0f961b8c17b828b083e11d43f7426b90fe299437182f70dee00641058b7d04d61b2420c426b801609aa20fc6e30b02181c20f478f86a2350c66f475d91fa231c50f47378e6e1c9229ac53500451cde1988cfe8e5b196c2f844fd8416231c47e805d0f96378c554820f02221cda20fc7cb1606176420f447589722f6c0c58d92883f2efc172426b8032082c43f86e305ee240c37b40b5844e340405a420b8d7e082c135887f05ee107c4f58b1313b9107e105887f0de231343cb420b8d7a09ac43f801902b216ec35f82c304161cb4500420b803205640f68ce10b76082c32c8bf1083e210423a84fc8e5b367c50745cb88ba2b3a255c299128e258c15f894484d71afc13543eb80de045a135c87f07d6172c1358ae118c109ae1f5826b10fe367c396874d10fe0fac6cf84ab0e5b1bc46dd8af8895721fc6cf84ab0b0a0fac17b86f114ca31d42fc88d48b970fac135887f05ee1bc453285f918f616146cf8c7513ae19643a685b302e50fae1f58c7b07d609ac43f82990b0a367c4eb85b31caa22f44a784b1859625a21f5c26b0e9e21fc1f58d9f123612ae2d985bb1d5e2baa1f5c26b0b961f5c35e887f05320fac2d985bb12de0b2c5328955168230621f5c74f0d7a0bdc1458e550db6255425582bf125a0b2c022899d033e0fac4b7426b896221fc378829918fa316c6cf826b1369172e258887f0de2172c3968af88b9721fc3cc887f0f3e1d3c17b86bd0f86367c2e585b31235172e383887f0dc60bdc4eb875d118623e42e584dd0f1e1be23e1c87f1626274a3cfc87f0f3e395435e85b313c2367c4f2479f92a20afc165899907f625aa3ccc6f10f2f179457c478f8bfe184c30a805d0f961f5c37182f705162ee4270857b0b122efc6d5838314b51d7643f845313ae2be43a684530f961b8c17b86f105160a642f284b9092e0b846608313164e0514165894e89631f2c43f8a25063217e46f1820709621d742c282cf083113ce43f88a10f960c645548129144a0fc4371828b009e1fbc2a284b909e51d76258887f114231ec15d834310fe1bc422e8ae10eba1e3c35e8e428f1f3a3c4f68a1710e51d761638c48896321fc45087cb06322aa40948a2507e2378c14581e5068601743eb86e305ee0a64258801d013a1dfc3cc86bf0eba289c16382c9018631cc570878f164e324c6f589648f1f1af44aa84e513c11dae16381b08ebb0b2457544b185460b1c164801f03162bac3c18a270961017602e89210ce71afc49c46478b6e314202ec87f15f21f5c27389291272191c05780bd121222dc257887f053219cc48682c7123201746e98af08ce716ec7478e550d1a18246be464780d601a4033804d0092012c17b828b0546191c48486bd117606ac48685bb07f6395448a865785762462323c2cb057e24341fd8914816b162405a45df84f21d440c08c8b06ae30cc685420b8d7e00642ef8a0f02b2082c50084d313ba16ec16186bb142a2e1c24e89f719ba12844e645df8032177c4d381590b8e1afc36082c3094a00644c882bf12bd177e00c83fb02b1082e00c820a886310c428b85508acf128c2d78a228a8715f414a879289631ef40d8446583aa07fa15cc0eb0572076c36b849f17ed0df6309876b06f90f963048b5510fa2984441881f0e261c5c59e864d029628743fb846507ca0dd41e44465943611b404e8c3882b328ac0ac4413910621246064159991a1af422e81590d7628d450a89cd0d82264457c838b11050ed6360899082b3056450785b30d82001c61786791caa063c4d3415988ca056430486bf1456273436080070826220c53241459caa06041ab83531a8608dc0328145028215dc02e83b500650c6e368831b1b862abc5a7441393221af41c543f58962288a1d6c48b07e90cde19b8af4820b1c9465987228077041401d8645152e10bc01d86bf020a1aec35e864503f635340f3c7390db6168423a8ada820b1af435f83ad03f619145c486bb000e041450489bb139a28541c588831b85041601d8567000e1aec36086450b420e8c5c485a30d7e0eb409a8019189a176c2a18917145e2fec0e9803303ce041408341e78bca355420984c3196229a46678ceb03cd176e2d083a308fa1cac0af8ea28acf19145c4803b0b421afc0fd849d08ea1aec36a87231a99130e531881f1076220c37988f683cf158c4ed894f1356376c0b681e688271794426876d0ede221437989e913ea263c4ae8d2713b50fd605e875c875b07ec3228aeb141e1b044c583f5075a2b5a1fac6c10826262a1d6c739163507ee0fd87070d820fd41d6841393420afc57543ad83f61c1c36085cb07f636d20fdc4130c8e0eb44b881fb0e0e1b0433c83f5057a267a1d6c1fb0c8e1aec50387070076191409a8ca5094a2e2469b84e50d7a035c75583a3075a) (q (ReplayFast.packedGroup 6 0x12402587390d7a1aec0f386db032e1afc45d893d0bca19843358485123a24841bd8935165622fa0cbc939025224342dd86c1122225041d28337159a0afc48a418f8a0e07a2007c82b001e18c44114129927204a4003418b8d7624f20b9cd0506a505c62428929092e38120acc619059d052e35d89388277196430d817282530af416589150cf2242205ac0f31a05027e1d085a908f6327423f409b848e09ba039ca2b0d7a01cc35d809f141e127404d409f8d82264435f89cd142a2e1c500807302b216ec1c58883144e10bc4dd409b80e6056403cc74b179d01ce35f815900e6026c27f89f71562277403c85bb0d7a1aec5c380151a31026e2dd82c280f301cc0ac8cc100f239641da4079876a1afc03981590b8e1aec51a8b87198226ec50a8aed11061af41c583f5139901ce2e584a1094a1aec022807313ba2e1c51a86bd142a27344fb81591402004466e8a0e80231d3414085c700221b041028197038501ce1da8159031e0fec4d3400384d6082c0018a1280bb124c2b8400390fe082c04d8a650dc60bdc37b83f1013e089c00f800300ba1f2c14588fd136e0c646f18aa9031604a43c187670ef6216441880b500e61fbc25c8be50276077c279407380e6082c0018a0b10fe09ac532809f0de2355c5b3807913e62b844ec81e512ea28845bf8ec880f301cc1058003141609ac5b38d5707d6169c5fd85a280e7082c04d89b700e60b244ad4073813e21fc105809b136e01cc4f98ae113b20aec0f289a3173625d2039c0f702920214001809f10fe082c135809b14ca1b8c17b86f707e21f2c4db83191bc6089c02e801f155204a43c18859016a1d9c3d988330f921ef40c588fd0a8a05c40a5807303262c2c0d881df00f20ae46ab4073863201cc122824b068a1fcc53086a7096e14920a5c87f0dc60bdc105826b01361bdc3e589b706322aa4094809f14ca000c6f1818b14161bc419d814b0b0a06ac1918ec88297027c43f8a65044e1b8c17b86f707e2017400f87830f7a1daa05ac2270b12176430b409b8416000c50588fd0136027c00f826b00ba1f2c43f86e305ee299437b822707e2052c1728de3031602d40ef81ab13fa1f6c2ec8079064a355a0b4c627179101e604f801f10fe299437182f70dee0fc4113805d0ef609ac145829902d21fbc0188be500f102d643f8a650dc60bdc37b83f1013e089c00f805d0efe082c0018a0b11fa067c135828b12ea02d4124847502761fba172c09b04160c84611414b8416000c50587cb0dc60bdc378828b0532048c276812913e60b843a881810626100209dc09f10fe299411386e305ee1bdc1f8805d003e1e0c3e4877f0f761d9c3d487cb051606c45858dab0146045c037814b0f31026e001820b141621fc10586f10276299437182f70dee0fc4269809f044e17e400f819f04d601743e5828b12b6240c4f9835f15c22e7c4ec87830f9207944ba80b5050209243f782bf134608140ff8045039a0e144fe8ec9034a2c2c5ba8dab01360b92124cd5703aa2e8a0f2c1ab18bd04ee105895b0596082c4ad83eb03ca1bc414c897504921d4409d43eb8416027c1afc35f0b6e25d21afc1ab0b5627f20f2c7510886079410588fd0812021404f801f0006017443f86e305ee299437b85f907e2089c1af89e709c62f0427e8a050fb619740d586a1050225d21afc5f90b562eac20c41e5813e067c105895b05960afc4ba81e51345092615f89a284432d9c35141e5850211920e8c101020612b4019412f830204bc645413b850234141ab878f02f620ac36b804503a104be2218bad0d462ebc6198686813f0174001887f0dc60bdc37b8a6507e21f5c14582a3003a027c2c2812f03ca1f6c09d826b04161f2c50982491ab6268c3f7832104410926145820b05ee1f5c151809f06be09244ad80bd10ed0d7e105809f058e285c4ba42498416027c12489b7064b16ac55c8d44844317646f141e585161f2c43f81e5062609ac1058a130642268c5f5824910fe29941058607140a0a2c3e581e504d6284c19083248277027c3eb828b05ee0a8c43f86e30dee082c2308876816301f4056409f8fae0a2c17b82a310fe1b8c37b812f14ca092400e820b083204ec0588461013e088406182bf064b0b2c4d1832396fe25d2172c7670f52134c08584b9022e279c0a48b750b0637dc36b807d14e9088643f86e305ee1bdc53283f104d601743e5828b0f2a1e6c3d187670afe08840f28a0105ca0c9425c8116827721fc53284190b9e1f5c14582f705461b8c37b812f07e2092400e826b041601743e588470d52355c4fe8b7f17e615fc4ba89c90ece1e0c165879b0f92295409d40b18fae0a2c17b82a310fe1b8c37b812f14ca0fc400e820b00ba1fbc19180b111fa27f442f8df886470a2c43f8a650832173c3eb82f70546082c4fe887f0dc60bdc37b812f14ca0fc400e805d0f960a2c2bf84e10ece1e0c3d4879b0f9204ec6d584dd06bd0926001820b141501e62a28c70800721fc1058a650c12317c43f86e305ee082c13586f709a62e5c02e87cb0fae0a2c3cb88c71426279c4ec8ae10a9627cc3e280031ab6149c5a084cd12b6042c124892c800721fc02e820b118e09ac33d89d90a961f143d186e300f2284c3cb82f70dee29943e587d70516000c1f582a308c202e41af87ef06460b821f5c01f10fe299430486e305ee) (ReplayFast.packedGroup 6 0x126024875c897301245b7402b8056012446844b7805601243be431d8056012418e44ab809200ac62742ed80920bb2250c02b009220520d7c049035d11d6024854a823f00ac024811e88cb01245184461809200ac41b4437809200ac583442f805601245df440580560124421421f809200ac10f40a58056012405244018056012457443f1805601245db43eb8056012451643e58092155a06fc02b01bd0f3e0158be4876b0124473438b805630e21c2c04900562f021afc02b00922f4219bc02b0e0503e601580f8800b00ac002432580561d8a191c02b0eb50b96015804914390b3e01580490f150b0e024802b0f0d0ae601580490ed109ae01580490f0101d6015804900e9098e024876680ab012402a425580921dfa118c0491465089e024877a843700ac0248ae684331064379420b8d26098a101c5bd080908060bb80e9020507ce0638d25020507c6251847a83cb012401584dd08a61b7430488010de621f453087b716320f9426041c38a5a14c436b41978302216a0cacc090ae9062e5b4817196ce33da015c02b11f9055e29781a6829716f41ce84a31a6d00ae0ab802b1456052c02288e10d7a05c436085bb02561aec00986db11f2240420c81ed007612744748b2311d905c646b814b11a61b0416588d8829700ac33c84a50d82237446c802f057a235a017c5bb0db500ae35d86d5005623e43a686c111be236401788d707f60aec46e402f8e9a052c46f402b8d7a00ac46b85bb005a23a40178a2311c100be480817111da135c37086bd11e23374636402d802607b2015c18b11be1ce448289250056234c33c88dd0e722414017802d0e3e240435e88f10c1205c40ca88ec8057238448086bd11e218240b888ed091a00ac402887f032b1d04636418b8d7a23c448086090cf605c4476834304da1d5c00c88e9170622144338b1f161e19140ca41718e9e055e46f81570296235a0abc3fb0d82237415d88d882970b1c36088d882771c943918d59122d04a62a08dde820b14b41694091893e2ab2046c4ab131501ae08d80ac80cf1b8c37789e8802b1d1c30d80150cb217bc033870507ee01ac5d58a3b09f2112c04b406b8c3619642f7874700ce1c141fb86bb002a341c4ba85f10d8e263465e85a90596066c12b895b03ba2da46438417012e2b0a033c0150cb2186c2f78d0700661aec4ba85f10e8e1b1c4c686c510460c1c18483cf07e61a8413c834d0596086c36b895b01aa03a408040158e8e16d409d401380d61aec02686bf170e0fec36080070d7a01cc67085bb002a004c62a8e55094a1d340948d3709ca0e441d083a30bca1b5c074817708fa041c08185150b3202bc033814b153602340ab82f71a46339c4e5818b0e250236082846d0c161e9c6918b3480cf19142d181cf03e203147658a3904620c42009c5bb002a01ac1fd86bf0d821aec35e804d00e63384022808d07220e841d186d70256019c29d809102e2004c32285a3039e368426884cd015a0f4c289401382521aec35f8013134a276c67389f5139610ec0c5c8031685004e09486bb0d7e2e1c00386bd0026082c17b814b02ae223c5718da919ba26520b8c04d0d7a1b0403585bb002a0114095808d0746338436b807307f6019c29d809102521aec003828b07422e1c1f780ef099a073c2698cb5040219140cf814b1d0a0bdc0b88ae3129105c657c82f711061f644964157933627d44f686d106421824498409182f60242095c5690021019e033817b0a62024624e874f19b1019e35d86bf170e001c35e812900ce253c4ed89d1139e26f463d86090255019e2f2856315360244531883b148e0afc03389a482971afc35d89db18f6182421b40918bca2a6c5798870811b16ec00a86bb009a1afc5c383fb0d82001c0398ce1149a2fc42d285a1038a191433686d70432127404680910251041640d881f14c2220c38986f71145024604882f71d0502462f2810501220364441887d0906207c530851508761c4c3558e2282531afc003825513e104162f280911106221c3f0883f114a25244ca899b0da62f7a048cbe10a7a0afc4d2408d94e214ec1f78a6b01dd01ae2dd806b0b4219b410c84a5011901ae035808d87f61b040f9406b809a33842dd808d0b46073c0358ca50ad6129410180e908fa05740ab80ad020e03140f888e30c3a32f2035c06b0ad5023632c866d0dae01ae35d84a501d21b6c36c8756809b33842dd804c80d329ec4e14067957a2672026c66b122e2eec36a85da8097245c69a4049927204a448685bb009224a4360891107f6245402582bf1211012e49c8e550cad0126046814b127a1c1c49c85450d7e2484273809102e21294250883d1212247440f893900d601a4033804d0092012c35e80071c9622ea048c14b127a24e4094890d0b76024448c86bf1242139c04686dd00d601a4033804d0092012c35e8cc1117624d45118cdd12390246094890d12720fec360891505762442046c9390316250449c8129121a16ec0468735011f1984082408d926a22e449c89410dc204a448685bb011e023454b891c811b22e449c8941189a24a426b86e10ce624840cb808d0122121c2ac883b10fe335a047c939189a24a400c808f00d601a4033804d0092024402586450cd622fc2fe868110ca21fc35f8be2832f250449c8c4d003222e4094890d0b7601ac0348067009a))) (q (q (ReplayFast.packedGroup 6 0x19dc514859f15560a1a046c02d007228ac02686bd0832035c00c824d0dc2114c02c808d0cc219d433b86d716b61b040768739148903b622e8e7709ce1bc426180ed08ce0adc722408d807216ec2d040398d7a00b406b82d907562a1c51586c10832016422e8251005a0064126803b011a00e4591894d057e25fa16cc02d01ae28ac1d58019049a1b8402c84e70d821af40038e6501da3ac466e8e4481af035c2dc83f481af001c36082d9005a00641268059094a291402583ab0e7219dc06b8cad0d1a145417b815119710b660168019049a1b8402c84e7145612940258087010619dc198825d04b23a8c1d58bff16b21a342dd85ad0076086455285ad0832176a128c02d0a7a00b416c82510e550b6633a86771a2e1b5a128c927066908a61f5858e82a3139c6778b2081db139c4da89b119ba26a2016c02d0d8203b435583fb006103b602c802d01da220c40f80070d7a139c22e867914562bca076cae1000d025653086a680d325fc05e894c805b1af402c8073005a093428c809514561bc45c384e700d203b4441887d103e29843c8899516c62672076c74d0b662d5410c85f9002619641bf869b04a21e140ee819b0be501a636080730a32114c3788b8709ce348c03480ed0e262cf42e7815104520b644d0881b15ca1002114c4e70dee2d54114864d14f602244ce898715ca2e7c45d415180e614643788b871a46139c4418887103e20fc16c8b21115a07944e1406989ce22444478895103e21fc41f82d9164201a2076c03b16660862016c6c1012a28ac02c86f1005a2e1c03980311a46182c6614095945603b404a899d13620aec360898681db26544d482bb02a1025602c84e7091a220c40f8487163a016422e8a2b012a0bf43608d39002600c204ac4bb00e61bc45c384e70a322a3404a8b63103e220c0764095932a02544d440ed80e61bc45c384e714f62d5c076851908a61b445728095080226a440d8b628977139c447887f091903b636080ec891b1bc45c38cd681db25ec576899280b328ac24680590e9a179425d40598b8e12344f88059049a03b454389f680b312ec00c807309ca19e436080591335171e25d848d0b8e182e3a685e58b6631522e3c6bd190a1b8c22e8a690eda22142e389f700321b045c9898505ee1be22e3c45d0d7a29a44228a6109761c1c33c8862897712ec00344d9864224c225dc953057e266c1fd8cfc891b1b0473a87f50d82261415d89ae81db1b0426e84b513821b8c22e89850d7a27b430586091136286c65b896d0d6a004c07644898d7600320f6c4d912cd00e64cf897b133a25244ca89970af200be22983ac8023213c3c984bb15890036515800d07f61b0433c8c36801b269433989cb0d7e1af44ff800d0072011401781ed0b8e1224008848d141907b635f86bd015100be24e802e80731294017c00d142a269436886bd0d7e276c3d389cb170e27fc2f28977005e1b044c780130512281c0f6884b0b8e114c3c9884515ee2834660874b137200e44fa448d891a276a2f2cbbd000d12364fa85e5153a1232054c013015119ce3608977057a263a32ec405044d109621282b502c624ca246c9f513b6179443a8b208843095c6d8400d945600341d5c7350b66023a006c6bf141a272c00686bd13fe31344fa895d091a325400c85e513b6290c3d388210eda202457b8c01140e01344bb400d941a272c62689f500320eac4dc87390d7e17944ed84870d7a27fc52188210eda202457b8b43140e0e440068bcb084221a21d5c6bf189a27d450689cb13b60eac4bb86bd009a27fc503803b1cc10eae4e58c4d13ea276c24380190bca283464a81df0cba154428a86790d7a27fc52187a710421db4433880915ee2d4c54f83ab140e17e4322839117b22e0443c8d2e8cbb20f440f86bd1485195e3e382e48c2f02e405f84e281830ccc06045db95162c444b345cb873611041dc424d8bb6171c30b8a870499108621081f4849b09342e5896a8c2f331c30b89e313ca1af44f08609049a25ac6ce87428c2f09344b586c11306185c16389ac8c2f171c39a886a8b8f09344b585c70b9726b436082c71305171e66385cb13ca0bf42e389de8b971b044c185cb0bb72fb44f442698c9e09a22e5c073049a25ac35e89e10cf618246cf84130035171e126896b0b66395416589508b4f19341724497890e205a17ec54505fa2664039824d10510bf6126896b0cf225441658006849b1aec35f824d13d2179462685bb05fa1d3c24b86da85fb331c4d686bf049a179462685a700e627a44e786bd05fa0fec00989990eca00ec3688b9c8b4f1afc12685e5189a27a424b86c113060fec6608999057626b22ccc03d0ef20b3a126c24d0b4e25442cc84a5005d16662e389e50e9a26b436085991305171e35d89e90b8e277c2d389510d7a27840a58013137e04d466e45c78d76169c4a88e8f13ca313403984af0d7a27844f48609005e0fec3a7801313321d9401d86d11261169e2d380068b330aec2cc45a7857e16661fd8998887b0c9c21e43798bf60de43a1416b90f62a3c0b54589904630ea2c1c8231a95158e107820d0955155e24c804a866b0cd455d454b95722d9c65086d6870f0e1c203453d9a36245a292c03b17de2812289c6070c0a089a283c9751c3e268a27fcd2508f913f672e822689e7085c03244e38646089a270c2c3044d) (ReplayFast.packedGroup 6 0x1ac1e98c2d03120194091818705ca090c12586d705be17d40798ab6830f1e9406f8117013a11a2065c00705c20b8c35b8297052a092c23386cb00920dd44fe406b8686134453584cd07a630b403280cb00d6349403e81288277001c005834300622dfc24a4093800e27cc508809313b104b6003800b076e1464055851509ce1ab43878bf3139204b440d881f0fca220c60f412d800e2c744fe81590b56061a07cc00713b2139c1a180f90cb22fcc4e482f10dee220c443881f107e2c742a889fd085a186469d815881f3001c4ec84e70016326c1db40a98c260fac37d883b07c6154200cc39903e1002e09d80f10cb617c400c800b1586095c0cd8063197a2fc42db81dd122e2d14395400b800e02a4005812d01f20064055806d157e27cc50889fd120627244ba8a811106207c5b182c713b21b344c6413b8032187c5dd868f037a292c1bf40cd800e033406586ce825b001c18d89b6825700645a481630fda24cc12c8bd91d760da45ac4129800e268c6a389b681f3002c003865b0c3203e418d813b136e001c3978a110076256c2c2801901561b246c489d918de338a07cc65b0c3217bc09480f90b7e006418d84a302560fcc20b8cbd06ce0ecc2cb86cb10d904ae251869f049e08b4141804107720eec1cc836681f3001c4f989c901f2121c43b40f9800e196c30c89f30252006407c813b0e5e2844481812b122e095c654412b800e196c395831b147e28444db82f113460a3c189803b003202ac4e486f7110621f440f87e505be081c09489fd16c6276424c847d19220b0457789748253186439640f9800e0c6c4db865b003202ac0758b610e5e00ec508890301f21cac5ea833513b20bc437b84531106207c233811d0c32227c2f740f996c21c845e44067800e28445028b3913f900ee01d806680e703140564053800e2f2c0f38b80807700645c34013915604a4008c6690dad003600388c7140a045408883aa800f1b04006800709121afc0088c4d02560d743a788351b05003609586bf000e122400889d71302313403986d118f603e412f83fb12d1001e09586bf025a0e941ae86bb000e0034001801110ca275c5fe8c7b0c12299433e8883007621240098969181a0af46c1847f01f20cbc029412b86ba1d342d98c550d7e1aec006801106ba260435e812d074a01144a7812b09610ac61bd82fc84bf367c3048412825b1afc515812d1379014e39380530562097c48b447f86ba1d3c39c803080e301c408b405380a61c8a23cc019015511d62f185630bc110a6001888e86bb122400886bf06ba10a424480110d7e26ac1fd82bb01f110a624480111521100628c83eb178d0fd6214841d0add0fae43f8b828187030c15143b780e6284a1d5c3c50782138a1bdcc17122d0bf63998c1705f90d360ea8b7b00fd0cce202843a86371cf46bb89170cd2301a17ec72706662a6436b4035806a37b20c1c4490936060a16cc26515f90ade3a88ba90b11022e3a8808b1046143422386310ae60d34350408b8ea20a740458a890d2e2e3a045c4470ea2022c2c486991bb10a763a8802d0e0a17b4544429b8c1e1382143c6130461094639f8b5f1c4234cc39b4079892201e2126c58f03f70a7437a41ed83860b4a0f5c2811915079e3f68758815709344f340098e5e02ac48b800914820cd20a2c6590d3d02a639780a8825b004424440f98d7e265c008893a81db02bc23940d78dba20f44418891025a03e2054c61b0cb604ea046c443088e1d44700830314de05540bf8933076d01a624d806880f30b0c23a4069873a16d458a823300fa11fa02cc0750fa101361e084db097d00b66b18b6c80231b04008402782f2039c083401b8dae110c2968d40802300b4008801b0e9612bc0f5401b805a313403986f11456001c0088027009a016400d86d11b79016601984af0e9e06046788d69020e14b423c80591a9e360202cc74f095e0512026c011005a12bc29f4027805a3134039845d0d7a02a412680111d1e1a340138609194e220c42480071456004c1fd85bb03f6395402689c5132a0c6c4d4404d95ee2a4c15d89b2804f00440168e8f0d1a1af40038c4d00e6004c1fd85bb03f627e44ce8e55063626c2008c0070d7a28ac22e802d189a01cc01380a9049a00444aa8dcd017a0134458401188ba1af401380a9049a13740038a2b0de200b46268b8700e60164034808d194e22c443e848b00f2271c00983fb03f627144ca8c1d0af21b44144801080f3117435e80a9049a00b462680731162121403c408d8d7a0132034c05908ba1af401380a9049a13742298007145600b462680730e3611b440f8883191e329c4a586090ad2256202cc45d0d7a009c054824d08a6001c51586f1005a31345c3807300d202f41bd8059194e220c046829b0da20fec4a4408d8af2004c4ab40598d7a009c026c0130831009e02680071456117414582f7011a220c42487d900b222744a689450e3606ac5fc8a55004e0a8c30a86130afa185a02cc04d011a0164441408d800e1af40168c4d00e6367c53286890bf210643a585b311a90166003804d145600b46268073103e0b2c4b081ed0d5612745948af0809b1af44b780070596255201cc7b7034100b606b802d00320934370845300b200e42dd804d0d7a1064515808d03ce0eac36080ec811b023406b802d007228ac02285bb0cc2)) (q (ReplayFast.packedGroup 6 0x143d580bd06b900162bc845708aa001402a826310261ea4582811708b2215a002c45508ae15e417a838305be06943f5800510aa204c58240bf8fb20ed411880bf0706069406f40dd8fb21b942bc86530e161eac605845701b9043665581f10dca092c3f48853021e0b7c08682f50cb9043e65581f10496083c10882e50462048c17a82fd0216043c2668489009213d41ad806507be38a420b8d63065d016e190805b03cd043617385e702160ef424440dd84960b940248231034a0e0a000c1f10b0a0e6428380090672149c0008510812b2bd453985b703aa2c940798d4f15ba2ffc03e407189ca12ec36b401d88a6135438c8b2c800300041db801d00e2191437286030c0215e412785f900b60254156874709fa095c0d580dd108a2954620818681bb15e43f282df05960ba407c870509a6052204ac6ab012a31943ea409588ba161412582ad09fa095c0d58c410706047411382cb079e164407c884501d62acc3c64071803a00041db86e50c0618042bc824b00b60aec04a86ab08ae115406e871d034a224444787d90f9621441c182e700aa098c40987a900e22c1204ac3b70dca15e447d8095108a206c05ec2ad017a04346158a55030d02f62c2845d01f20eac05e846b05960e946908256857715e4127845309aa052407c8d27012a206a0e3c2cb179203e200ec001076e007402dc31317920c6411680f900b602e61658256803b08442ea8001076e1b9430186010af2093c2fc80dd0d56007417482eb045a1d1c38284d3029203e4165825705022fa2010cc2b030d007614c83b70dca15e400e810b05fa1fa442487d9055a04341c182a3017200842c8401d876e071c156810d125a0a8c07c80af003a03ac1ad82b503b202b2156c22d05920b1c124c0f91736095a0e3c0950fa905265cd8c2b04ae125c0c3410d833e06ac1248256817f02fc40f87d908da162c1c140dd88ba093c12588fb0e3a0f3c4488227103e1f6427483830b1606ac21b825717360eaa000c3b70dca180c3008579049617e41ae81e706421b1c65580010292083c2ea88fb0e3a115c06f83cf1122223c3ce87bf044e1f843e582f5158e0afc15e810d038e03741564149800232ac0f383210dca15e4125814905761c7432284fd07f50aee448888f18161f2c1c0832305be0bd4113414983ce0c84116841306cd000665581e706421b942bc824b000208440d28b5d08a605241fd84fd057608b227ec7470c8d05263228b670e3a0524448888f0fb21f2c1c184fd05cd14a60a58186830b0b2c07c405b85021d1c189805b06ae01845e482b301e6061205dc4e90175149e14585118d8e32aa22cc7b505cd0ce622c812c865f32ac19782591192095a176c2df05ce0bb419c44598b0a113e36283988673044c172429585160c643728295111e297c35386ab0baa174c16f87ad097d0a5614587cb0fce0b7c6b7821b0422116421740098b0a0e64004806d8d8a04b2004c5850732141c397824f0012121c44b81870cc21c94657893300d900262c281f10732141c330872f089e1cbc12785f900121c943918caf08f213543978897122e24cc685806d085a061c2a8881d16390026127847909aa114c39786030c0215e412585f900120c6c3928caf06720a54685883b17990a5637587e7052a0f1425f42958fce1fbc0d08295085d0cd619a86751699141e0f881dd0bf6032a282c81d1659140e0f885fd03b904ae335873114fa04ac5e5450183ce0b0412b44cf8b6a30c2138c1d91861097648f825d1791026e04d8270809b1bac02644b5896a14421f0c4b507c10f7625a83dc824312d409040ab899e02aa264c4c90155133626680aa89f73684055411b823602aa1eac3d5015513e628080aa89ef14140554119823202aa27ac5030155139629d80aa89c714a405544e18a4e02aa26dc4fb0155134627c80aa899713dc05544c389ea02aa1ecc3d9015512ee29b80aa879b0f3405543db87b602aa1e9c3d30155005e00b83a1119d02a627580a8863b1bb418e44758dd611d225bc6dd096d12ce370880089631b8437d44018dc21002097c751025d062e2da818a8837018420d44a18bfe38ca1b3c36711810136229804c835f018c2c1401d803a185a010c0210941007e00f81ae8033150400c44af8b6a172a09fcc33027d003e3a4800e894b198c46d449d893e14fa24ac4d516c5072e2d881ca892305542f5448d96ce2322245c4cb0155122626880aa88ff139c66e44699a4a28da039cd2500e5104e1758bd6800f001c24a43fb800e141a124c00704910fa600385f487c7001c5534049800e01221ddc0071101053e003814e8767001c5b240f5800e03d20f7c00703dd0eae0038d88823b001c08e43a5800e20421ccc0071d910dee0038e2a86cf001c6ad435d800e355a197c0071acd0bf60038d7085c7001c6ae428f800e312a12fc007126d096600383e884af001c4ba424f800e27ca125c007118d08b600389b683e3001c50241e7800e268a0eec007141506f600387528337001c3674189800e28420c3c007139104ee00384b2825b001c4ec40f9800e256a065c00713f9024e00385cc80d7001c4f989d900d6121c5f989c880d7001c01d800b06861d544f98a1113b203e409683b70a3202ac28f851d0a2a139c4638093110621f440f87e50bd20c64178813b0196042c53f84d1099a) (ReplayFast.packedGroup 6 0x8c02e823b061608dc655825904ae097c2db81fe80bb17e401480010e8a008c382805d00c2022c2238065061a04f40a08cab01fa041412c8256820b2bd46a788c881fb0ad4655825f03aa07440c2408b8bf200a4000874500c2022c35086a516ce166c0a9857302c624fa045c5f90002008c3a280290e0a0174030808b04ee1b5c0798a72811717e400080230e8a00a438280611d020a0c34580831a16076c0458d1f0b89022e2b9856d01fa103202ec0870886198c350869b046e16dc141402980c200042fc805d088600a43a2850909a22db4286850f0cc61a8413e8237046a095c04381c3174a0f8408280f9188e0b2c1538caa8053000402e8443004601842fc8399010e021433185ab19d23844510869f073e0a0c11a85970d9200a202ec00100ba156c2ae85f9038614c40458b6d04e62d9c350408b80c200b41cc406380c6017c25a405d80ba018400085f901160e64090c12d09a2114c5b6874509a601a40c3811d05a6048407c81ef0dae2d9c233827310421a8434e8809085a16dc6008256824303cc0348187025a134c1698bf7090604cc07c85610722119c4108809101e095c13e8ac08117018400080230b0a08b467182d3059203e202ec061000214241cc849317ee00b62d5854a8047018400085f9004604b401685090732124c5fb8134805b008c096817f000201842fc802d00ba0cac68283470692110c63b8d530732108c1c3812080bb0004016817b02fe022c000802d02f617e409a8398805b008c096817f00021d4402e402382fe00043a88061037e008c0168573088605ca016c1bf0bf200043a880230e0a0e640bd8134804706fc0bf8001004600b40bd856516ce0a72016c00100462db413f8061037e1d441aa802d1a09008e0df80010ea201842fc8399005a16ac0118d050515072626584db00c906fe22e81c9000233341cc817f00c217e4034802d1a0a0cf42d58ad50052165c2a586cb047606fc68941c980c207242a5832d1aa107262d5817f000217e41cc82b702f60604248808b96ce022a016c00108861d442fc8663005a1a6c2d5839882ff000403085f902fe0e643a881c3065609e40e4854d0e09072641184471b1505fe2d580010bf234f2090c751024205fc682412182421d440e5817b01e60592090c1c9052a1b5c09084430bd90a563a8828b82f60d4a0e4c751051605ec08c81c885171d440e5c6d702ff110c2f680650cc6025a09ac5ab0045049e24f84e10ae1018600085f905760af40938399051607c409381890c0a181c1f48135039604b40f3824b076e0d74190806109ba0b1c448829505f610ec3c884150a26194c29182c28267121463f81ee821b0c0c2238d4080c300040f3812707320af415d85f905ea13843a880610912133426584db00ca04cc13f848308f62b2c24f85611c5e38a404b406189c21d440f3810d00c205fc26d85710992127c0998ed885eb138417a8137021b0ccc08642f589c2122426684cb060604cc65582f508f50cce644847d05eb127c175c2bf01f104ce1b483ec824f0aec00082bd0ea20fa409a81cb025a079c0f885f905ea032c1dd82fd024e1344382858909c20adc26484cd068e0f3409986650115049e1758453024d0bf618d835c85d70c4c1908bc3076d049e3d588910d721ed43018601049617e417582e705be049c08982e9044e0bf419983b685fb1d443828b6d04fe22641bd855e85d70bac18d83b685eb1bc467242eb8f5622442ea843a858f114c60587ab0b0217642eb842f09890a563f4889105290af6283850319c90aee00386cb0d8e0e6214ac2e105be044c08885d5041e089c38e852105850a2e2d5853483971b2422741c7849e2cb4116408f897e2a3c2a9404d88f2135422986eb0a2a245c0d084bf10f6090c08984aa800301341db800101961b2c67385030b561984047873d065d0136000804d19c506ae4678c2501e637b206bc12d049e035c1d540bf891213341fb839480b7005c56a84e50a95013600080bf025a093c02684e719cd013600080cb009a16ac0e5404d80b602fc026800103961c1c027835d04ae152c07984e507c62da412c404d83e2000406580bf00b61c1c027835d038e04b412785190356013441687e7103e20ec6938b2f004203e20e3c60719c906ae127851900b602fc02786ab025a07c437280010196092c0d585ab0b5e07742928187090e2c8441e883b1072207c3f38a611aca12fc35383c3070906ae12581f1049e14640d5822d0e0e016c027835d04ae189c0e3405b8002016c0e5c50319cd06ae1758294822f0754213405b8002032c3838117039602fc02d81f103560c4c19e832103cd072e2d8835d0396075461a41ab81962bbc2d8812d19ce2ae40d586d703ce072c0ea88248357093c2738281019617e43658cab0b621b941258ab90dae06ac32285d1096e1a7c1a58ca50b461eac22581cf08a60ff427d826380e213320d5c2f71245045e00080cb0d9632ac003822d05922e6c07c410f8f820d72086c6cb19550376282846681af121c2b38186817f000436480ca817b146406b405b8002032c365828b195500e601c881a801312145e9400588ba093c1d584871196061a000c585067207c400483b70dca141c1cc86030c0215e4127824b0a4e000428a85190a3e14743638cab00b60434424881f0fb2037405f82e5041e)))) (q (q (q (ReplayFast.packedGroup 6 0xf43fe87748187060424f80c301bd020e02b86b30d6204fc1ae83b7010a01740c381dd1956032c2fc81e707f6001c0c486390246223c04181b119320244111836d013e130c1908717097a34aa04fcc99093e06041b5856f08e61b5c28a827503a61c5c04f831303ae0322111c6b30b1a1db44428d9e8363127c00381810d661ac4042805d03ba032c096811d08a6286c27084d30ade132420b8090810706240ee8083049d015e09f835d076e021402e818703ba32ac06581e707f6001c119824f00ae00ec0c48083810611fc043c4990259015e02e818703ba001c1fd81e7010a032c655813f076e0d74119824f087203dc2fc81df0dd2015c043880510ca223c5888ae50c9a0b0c3628775023a37d2043c08500ba061c65580cb0bf21b14096811d0361020e0ee824f087232ac07b85f903be00ec0c48639037a020c04386d70446090c0e9866f02ce16a41c88003100a20ec44783af0c762b942cc4087810e0e8c11d847a8447062465586d704ea000c44782228107020c074847d047701c448583eb107508ce0c381dd0302127c06f85cf018600ec0c48233025a08de64c8091046a38ec321836b07f2100c36b8b0908e61fc406442358bf20874190800305ee367c69587a1111e3a3444181bf082a053414686570425030e31480c28467061c0ee803b03122d4426984dd09c211ec2b783a3012106fe02b803b087906c64238a6318f2304a02bc6e90bf2193c21e888f112621444338b110cfe093c13282450e92293c120805703e105ce0d6809a827f021402e81870196001c09f812d0562077401d81890c72107c23f824e827f0ac431c813f02cb107c127413f89320ac40c4847903ba17e421c8a7b09ae2c8c44288870c8a219c41f8b0f04ca04fc0a983310095054e395834f0a2a2a1209fc8f5047e0c4206fc18101be18e2091c84710fe093206fc749041218f41ff806081872db43a4806108360ffc03240a3925e15ba042c58503ce0fec6558289057e05941db835d010a18ac31786190076062419081f10246092c2fc81df00060bdc5328d2b0f42223c7468883029a0834108820f169e10543ec82c305ca17743ca87b90f5606c406f80a3018502160b283b703ce32ac15f80f9000e07740b9808502fa06fa042c173031232ac214817302ca054c0de824f031200ec0ee835d076e079c6558289010a0fec0038ae5044609d436b8233027e0c8412788a90e2e07c428a85190c46046426642338bf20c4c45487170e2a10540f885190c9e09ac17282f714ca34ac3d086230f521f1c441819302461f6460182a28447093c01d835906ae30cc11f83130e2e0c4428a8519026e13320a9ccab02e600ec0b2818903ce0afc07c83fb0006223c1ae83b706421c5c38a851502a506fe31181f117ba223c43f82e282a719140a9417383ce32ac15f80f9010a0fec003840f0c6a0c240df81730e92143c12082750dae0b6c0af8b8b050905ce3108165010a06fc18983b703e21b9400381e719560afc07c840f02fa149418481dd06ba17e412787151126219c0b98b11030d05ce0f38cab057e03e41fd80070082170c29c81730dad06fe0b283b70c4207c400381e719560afc07c840f02fa149418481dd0bf20d3c1328b8517b905ce07484a31769059600382b1000e02141bd83fb02ca0a04316873d19bd05961fd81650382245a0b2c5f903ba001c1fd808503ce32ac15f80f906f605cc127818908f22e0c4428867089a0594132827b0446100c0df8b0f030d088e5c0863e82cb001c1fd808503ce32ac15f80f906f6088c0b281c10dad05960bb8ecb01d208fc71281648447001c1fd808503ce32ac15f80f906f6070436b8d431d95070633b8ec6837f01042e181c082e7060439f8357027e09d436b87ed154615cc048c3ff050902162fc81e707f6001c0df817308f232ac14482bf01f20ac401d8189010a14cc0c0873f041211c409684dd04461ca418982f70df221f43f282df040e024421f84170bee18fa111c5330ce210747448572841309ec11f8240810b079c6558189057e03e40ee824b000e11e420480870686093c042818703b6155c09641db8872135c5c18887107e220c40f8885090e114c5908d6515f6119c62980770ab2146c150829f06de0cdc0b784b90f5e099c19182090455021604380850cea33a20b9c1e707f632ac15f80f90a52079c65582bf037e07740ed8545076e17e400382230c46188401d8189037a05cc28a851907b2122409c84c882e710e4091835d08120d0c0b9864f04662d5443e888714c220fc57283370aa908ce26984d707b202ac6bc87888447076c0df81e7076e07c429286e503ba0d742fc832111161c520ffc3d90991076e1fd824f03ce32ac15f80f9093e16c41d18d3683970c245d841bf837e0fea008c73d050231445d68010837f170455c417f87b217ba0b9c4290e25054e2d8849f194a34c40e784fe827b07241ec813589c61322099c56f050a105c1fa85f28223127c119410585ee3a32076c0ed0545016628f851d0e121c443418223048e016404d40fd87a61322045c17716cd01863a48b6d0aed01760a583fa8003000415e403989be044401c84668053342473e82b2800300a41cc8061005a00a41cc80230d960cbc0308d6100520e642d5808300c200042d28b1501e60efa014c0290bf200043a2870500c2) (ReplayFast.packedGroup 6 0x317445786250c922c340d28371085e34ac155831f1c12116c18e404b995606240ee860914ca220c40f81870006219441d8479083e03c42f8824f040e10e426b8495161e1e840968265062612640a984c70096350c6cd836907b900f60c4803b03ba079c65582890496010404183fb076e0d7401e854500de1914292864f0c9a026406586090642000c17b8d9f1a56223c746802b1105016661085a3039e016202ec49f00b902662d885ef01321b241c440998b2e06d4610805880df0edc0c48cab085210ec0f34059893e070c08884fe807b0d741db8189007607740f38cab0106001c1fd824f007a01bc28f851d00b20b94214843c80b3001c0208cab03120edc12783fb03ce020c1ae803b007a01bc04c81dd030e10e4125805909da13ac11882ff0c222e4202cc007008232ac0c483b7049e0fec0f3808306ba0d0c01d803d00de02640ee81870872092c0ef8cd10c1e1844118830108a2248c442887d10ce298402c40998a3e146428a81dd0c8a1494388809f0be2081c3af824b09a613b427584cd0462042c3088d2a80df07740c3824f0872062401d824b00de026427580a304620bfc30883211d19028e0ee824f031200ec214809a813f193c2d3409b887a2b942d38712813301bc2aa8a95107620e4327864d10fe298422f8b5515ca0a6a037c45109da0b5a01ec24f031200f41808451024a393201ec24f0312077412580f7068600f42a4851f0a3a0cdc32783271262183c30884b8807b093c0c4803b03ba03dc1a1806f013222444478893112a201c43f886708be20fc0ee8187049e10e412580f703be00f42a84099887a2b94389864d066d01be0c4803b01ee0d0c2a782f70dee0ecc43e864f0c9a29845728336807b10cc118825509ce12e43bb87cf0ff601bc01e826f1742182458740918cda05fa043c74904821c1413d8b6c810b0f4c032402b829a0b940158115097a0e2c3d5405d83860b7202bc05d0105007e2c685950afa089400f4041800e0fec04180570132021406585f90312024404d824f008211e400581f11c622e0a020c09b049e024400383fb0106015c04c8189010a0a0402081871956032c2fc83b7010e04b424380a2810f001c1fd808300ae026404d835d076e021c12781891956021414080410bf2079c04f8ba701a20c8408285150a3213e426482f308e5027e00383fb0106015c04c809b06ba0edc127809103120214655824b0076032c2fc80f703ce0d0c0f888af108a21343b6884914c220fc44284b70e2615fc5aa8dff08a2151c38a832706520d7a043c09b049e024400383fb0106015c04c8189010a32ac06585f9090a027c39e83b7010e028e27387411106212440f846708de1acc1508592813f026c127800707f6020c02b8099031232ac14085f903ce027c0058ba7076e0d745d8813706420ba46198e8d17321454266409f810a0eec0f884850136093c048800707f6020c02b8099031232ac06585f9010e139c66a88831092207c2c982a108dd026e00383fb0106015c042849f0502322c6198751041233d40c0809903d21a542bb864102c61a4420f8c1a81230fec041808500ae001c140804106da047404887510302322c2548209031e30cc45a80648123020c02b80070636001c1fd8083010a015c0f3828100820474127836d0132062401d85f9076e0d7424c809b013e2e9c048409f81a20c84239871709f20fac447409b810a0fec0418057000e0a04020811d0932026c34785151a6e039423e409b8136001c1fd8083010a015c1408041023a026411f8c3306da126423980d10621026e00383fb0106015c140835906a205dc2db8ab91d4502661408a890e8e072a020c0410b92026411e82048123020c02b86c5031202141dd81f11956032c2fc83fb000e0edc1ae86e50246223c2db8d3715722bbc1d080e50dae11f4100851501921c4c0e78a6c8107079c1758caa80af02142fc81e707f6001c0ee805d030e04fc1db8057090a020c0f880df049e10e46224083800e0fec02e813f00ae0d741db8085030e32ac06581e701460db408e83a5074e1b140c48091049e000c362818900761214655828903ba17e40ef834310ca223c5888685037e2b9432680830586220c3e687d90136087417f81ad1c7603b2048c189007612140ee80f70bf2077c1a1854503a6328c24786b30122209c09187d310ca223c342809f0136087471d40a380ae04fc1ae83b7010a01740c381dd1956032c2fc81e707f6077c003834303621abc35980a3049e10e4243812d0d8a06240eb81bf15ca030c4328b1101061a143268883058621243e681730b29030e42380c283af22444478849018721fc0fd85948147173c02b8485027e0d741db808500ba061c0ee8cab019617e40f383fb000e0604061818903a604b46518091046a028c71d888f0ade21fc65384e08147030c0c481810b9e061c0ee8091046a38ec05141d3818606242e78187046e07720d8c057027e0d741db808500ba061c0f38cab0512077406585f907f6077c003858d108a1db44238a61110a21940df8083049e030c01d8189044618da041c1dd1956092c1a18439090e1a1409686c5007606242bf8dff08a2119202bc13f076e021402e818703ba03dc06585f907f6077c00380570d66020c061824f08721b14096811d08aa315c2c6864d109a202c5a183b10726)) (q (ReplayFast.packedGroup 6 0x32ac35586a9029203ac26a8bc916d2026a036c0f9009732ac00780b8807b005465580c305fa003c12b80690066078c0c240158d861b1c3628015017e00f4095804a807b0054065812d19560eec03681dd001e095c0f88743108a213c05f8ac5077a00f42298098807b003c12b87431c12211200ac0c3002a07c4655800f04ae02fc061803d000e0b2c07c8197014102fe36380d5001e00c2004c4850756002450c80eb084a2f2204dc2b51a0a12ec67d405b894a16d41ce8c2500b62c5427284fb017d012e147800f8096044400780c305620d741a6809a8097003c061828105fa16dc690804a8223003c06586ab0d52030c158835d069a34843628b9b0d8e00040c3812d01f20eb4655400f8d8e003a078c31b018501b606a83b6805f05ec1968356801f1b14007802f0b6e030c140874700da052c1ce8445104603c45b386a318d2110436b40f1959630241f1406d805e16dc061828100d9003e01780c3050216dc007806d800e012e5cd804515bd00be36386c3018603c403683bb03e20004065811101aa0edc65581dd009634845cd818701f22bdc01781168097044406a83b703e21b941dd85250002032c65581dd03ce0a24025818715ee1d8408bc8450132213c1de8ac480970e7408b81a708a61454025411789c2382a088c0c305621b0c0ee80cb076e041429281f1049e1b140968e61030e348400341058d860414655811104ae030c0c28c2b012605a2088c10506ba0a3a082c0c301e30d3400340ed82fa033c08440dd81ba16f41ce84e503ed037e682802881bb296461f820307de03bc1ed848881af0f6c58440d58d8e022a058c3350a7a2e0202bc51700ad023e5f98186803b093c09684d508a608b40b6801d038e037404780af10760db408e83bd0fce2c242da839d03422c5408580b0819315e430181a90b1d030e3638087995608b40038259010d030628a847a816b138423d40a3814602d433781c2816b028c05a8a5681470e742e280a281570f4c20340a38386069a04dc5b114420cf413081168133138426884c881170ea4003408785920922042c3d50269020e0d981cd12260ad40fe815f04a60cfa03bc501045901be0c084a9031d015e28d82e48097079c383835d07d22dca020c39d093619942da8449194a31a447583b908d2010a01ec5cf0002134c2688509025a114c01e86c3019601042db85b50066061c08e882f109a1dbc2368467015e121463581ee80831b0c01e850916da18cc02086c3007a2db431985090e8a1a9434d866304e6070c09040418ab6110c090403d8a220a64003400d83e200042f1820f0bc2092c23a83c3001a0bbc1b28048804713743fc401180060c844478a78800f0fec003803d0502010404180230e7a03042db80108047015c1fd8007007a0104041804b004501861ed85ee80970a042db804b008f2fc430e8bc50289008e00383fb0106010401e804b00460d741db805703ce011c323808b00c1011e190824f0b6e0a0465587470312011c17b8d2b17323a34322810b0a2a1a7c68385a109160ff45e2406183ce0edc190800707f6020c020803d0096093c2db81f10dca0d7402b828119560a2432386a51cbe2a0c1ac864516ce1e146a183fd02c6056c36286f1091604b4673851908a615e447d404b8b6e0a0467a8c27025e2d9c6a785311569011e0018772807b020c1fd814b007a01bc023824f06ba020c03b849f0106010400381810e920fec0438ccd10461b1418383090ae201841f9843f0096096c66286d701aa0584081404b800207c436286c3009604b203bc00707f6020c0208087199a1d240c08126808f00f4036806f076e07741ae803d0de2061c0f38077008e021400383fb03ce061c03b84f709ea019413d882309a6010404180910132085436b81770dfe0d6204cc6e9030e121c22e843903ce32ac144804107f6001c0d78cd3033e06ec32280cb023a10ec59b8891111e212440f858708c611ba03bc4870dce146422984d5164220f441d8839103e1f9c5308467097e2c64389809b06ee0dbc2088906808f11742a2803d0082020c1fd80070132024403b838d0e0a1b0c41183d301561324203815d008d026601e806f076e07743788187010b07c42928e6119cd01de380809100ee09d433786fd1b46096c1a783d302fa019203bc6d702ee098c0ae811902b6132470b808480df00f415880068097061c0f38cab0512294c065403d807a062401d81dd1956020c00382f70096032c0378099110a01dc30880a303021cfc20f81f1041a1e8416c822a814707740c4803b007a012c0658007013201dc30883fb038232ac001883b08f2061c125808301ee0d0c12784d70aae04b406b843103b502660c48cab05ee11e41718a5d02c901de65582f700de0fec0e0800700ee0206128824e80ef11e40c3808301ee001c1a18557025a114c26b843910fa1f9444187d9103e32ac001883b05ee092c243838300ee05442ac814f097101be1fd85b108f232ac0208007033e0a842cb86c906da0944096824f09ce0204589404b995606240ee860914ca221442a81870b0a0bdc01e84790076020c003804b16ee2c8c132824f03021cfc20f835703e2019c1898a490c4a08440068d2a809732ac0c481dd0c12299443e87e5110621240c3858505ee00f423c824b0082020c0f383fb000e191402581f10776) (ReplayFast.packedGroup 6 0x322a001c00301f2016c0f3801d058a095a00ec111004a000c0228011023a093c23c83b7019604b42db8281003a011c10287410776067c73c4003822203dc0088025023a093c065812d01ae00cc25081f10cb2029c2d48bff012201c4001817d08ee0402038c659174e238c2f883d3033201c2048c659019e024406388e3033a0f4c03840a78cb2016c21085f70be20f4c5d3861f01ba033c05380ac81af04441278011025a009423c805b03ce0d0c1db81df003a011c3a081f110fa298421d812b080a1f8c06b4025822211e402d83b7002204b412784e717e6059443e8a6103ce0e742da80250875016e055811108f20edc0658011025a093c273805b030e047424384a103e2022c2fc81750e81016e32f805a81e70444178831702260482077c1110ea2060402780d901d2229400d87df04f221fc47f835881db04446218c66805b044412580cb092a121c40f802c81cf044412580cb007a37f4113401f8a460ca453c400381da000a003c007003d0236046800281c707cc00140c7818e000a070c1b9000503761818002819f033c00140d7800e0b42056c2a7000502461528002810b037c296803b012600a405e827102ca01f4269808480e7000c24f8091016a07241d181b7060a0172030c13d0cda0f64437403789c2000c0708037099603f201bc00306060e3c01b80d700c202b40a181391c3201ca04dcbc904ba2c945b580eb14ee026a055c00301be198c1d1852d162e02f4055807d07963472068c003093e060467a81eb01a2058c1a08303088e177c0f440d1800604340f5402980520d340494083800607545398b9b17fe0114041807c81230604270849f012215bc71c848a819b198419a88aa817b0ad41598483065a2fea055cd11169500a61388627056600a403e866d1949024624f81811abe013a030c0910156138402e849f0302133407e866f00c204ca055c00308f2045c1c680ab060602b45d8817d019e09d40a381190dad02b6001830300ca14ac13d822f018d018603080ad00ca368c10b84fb0dad02b603081191b22046a04dc0031792247c0ec8933018e35fa038c00306060a9c06380cf09e5011e32c85b715de2d1c5f88ca500e215ac07784fb015a12240668046812f052c06e408b8122037a043c1d5099d01060d38041038500d62da827117e212940b88397006900c62da8271073a3484018405b97e6016a018cab90355004e297873b0061003e39d852f0cce14bc39d800b08f211246f88ac9001e2b640bc8012809f060424f810680871b2c001403d89e20bec57f402d89ae02f2008c6cd0005001e14c8003810e000c00380110086250c04b4011800e013c001c08b076e00f41278011000e077465581110686250c12b802d059630ac0688187051e04b421c848700062b8435584e7107621944418be70ab204c440f851f0a3a359419b403d81160edc088801103ba032c304803d049e001c655809b030e10e4068802d04ae0d3429282f702a503460088007021e2e6c147409b800e34846158097805a095a037c60f086a053a027c03d1932037a021c94301f500be5c188e509ba2742013c4e105a5008626e88e510fa1edc0924011800e00440108cab045a0cbc164866503da03e2010c011000e008412b8027005b06146554027800e00440108751005e060401e8c83008612a403780330212009c0688b670dae0194221827f012e15dc6198c8a8023001c04d8007111a001c32f825719560b2c07c801101c600040f883b7049e092c088804f14ca1aa4355802d10fa135c28c87b704361d7c38683f081c716ac003865f0cb205641bf861910da2b0c364859710de062c1c44011800e197c12b8cab059603e4154803d180a043c00840c584220c92018c449030600c40aa8cda805f00843a881811906031419680e7005e0d4c0e8827f02820412062c5ab16ce1b5c2d18e11088607641cf869b01c618bc06281d0806314c424d8574805b0d7401680f309ca120c1ce847d16d21b2409d4011876e32ac08880110062197c0f34047974e341a00ec2810b6e011a00ac0150039018e00a843c80470054011402b802a00aa01cc0150071003e0078062801b0054006416d802a0bb2035c00f00d502a600a80a8819b003c0664067801e019a029c00f00a505a600788f482cb005410c4161802a150a0aec01508fd022600a808882b7003c72b4153802a2e420a8c00f0731053e00a8cd08293003c1874145802a22ca09fc00f19f104de00a8a1a826b00541f2412f802a1052095c01515c9049e00a8b50824b00542604123802a12fa090c01505c1045e00781bc8223003c0c44105801e0c42078c01505cd035600a85e28187005437c40b98c2a0a1a021c4a70b6a112402180b90a1608fc11c86a316ce05ec0ca40478bf2011c20c40bf8b6e17e420c8659184d02e63a885b500861124640850a808716d425381971b2a010c5b384af16f209e436b40a188920dca04dc2ad1955026661580f880db13bc1be40138026342c36b40598cb216dc02c404b89c211f201ec00f033500ee27081a680431d44140802f0919005601d800f8d8e1b0c06182b1002a012c07c80cb195600f40ee800f04ae0d741db806d049e04140f8852506f20082036c01506ba012c07c8d0f018500f6363801501e2030c036810f0d8604b406580c3002a0bf4036803d049e))) (q (q (ReplayFast.packedGroup 6 0x4c20f822d05820ea40f34013800604440c380cb049e0574008812c801f04440018009019618240038257001e107c1168d3f05e2221444488670ee22d4c160842d03ce009400180010cd634b40038257083e08b413684ad19e6014c3f686d706260e6c21583d7068a2f6458b8167055e031c081400f8006044400080090196182423c824f000e095c05881e7058208b4008812d08a619ac1ce8c3d03ea10841de85f1096205a41fc851500ca28e45c0823d06f634bc056801901a50026125811100060edc0658609000e095c2e78011025a00240c3811d001e114c26e8ca7000a32dc441887d0d6a15ec2be81e504d2212440f87e50a42148c3068c1308da0b0c03a8049013a02dc11387c900de064c38880f0801f00440048003022204b4065818702ba093c0038257001e08b403b82cd093a03e2007c0010006044409680cb030e05741278007012600cc12b8029002e01c4000849f030201cc0714009800604441db8011025a032c30480150026329c43e8a610012079c007879103c2093a004c0030496044409680cb0c12329c441881f10921374229800704ae028c615824f001203e428c88b100a202a40b581e501660dd43548228802b001c12b822d00ee0b3404c401380220edc0018111025a032c304800704ae00ec1ce824f0e8221f4530801303ce1e4406082c5094603e2009c0010116037c0ad84bb03fd001e02181110006000406580070cd611e40058011025a114c26e88e51106212440f8013030e04740ae8127182611b41278485033e02bc20f8ca30a5e02b40a4805f027d004e003866b00f5001e02180030496044400380cb076e002c2e78011025a114c26e8ca7110621f453087e50026079c1ae83e90642003c031843b0f22058400f812f013e00ac3e38ac701e20be41094013800604440968d21030e049c5cd80f4801f000c08880ff14f5001e0018111001e061c06583b70016004c0f3835d07d20044096811d02ba001c327864d002a08b464f8d29029a1182003c1110642032c00581df126210ec27784f11122223c424887f000e2e3200ac001000604440c380cb025a0574127811d0016193c32684e1006e03e40f780151092207c609858d033e1acc093846b09a602bc07e80dd01590056001811104960c84065800b03be173c3f4888311220224073803d1bfa2e3403c87910f8a001c06d814d108a03c43ee81910425004e0018111001e061c065801114e62bd4096815f02ba07e4127808300c201fa007cd21012d002e00181110c12010c06540058222000c065812d023a137409b400383ba00060218111002204b400184dd002a0014116801b003a009c005800105e22cfc441881f00a20e940078012804f04440028015118a0d741db801d002204b400184dd004e239449888830c8a310440f811d00a1009e0888005003a08b4008812d000613740a88bf3023a014440f888315010076088801101ea04b400184dd0196232c08e802711ca220c424801d115e07c200ec01b000a005400e4027802a001400880f50036054400ec05900ed006e0018011000a08b40358001019600540188187119604a2002c01b04a204440028011025a000c26e801b00820474028801d103e220c06182e9004e095c00a81e7008e010401380330ea2322c0c0804f04f20d4c0748340804f1d442db828103d629bc022817b011a088200dc111003a000c0658011025a093c00d802f030d006e088824f003a00540f38011025a000c26e845301962fcc18d81f107760edc1ae8cd500461464200887d05260a4425986530ca229841e2812b00910016088801d002a0044096800309ba114c24280f5000a1d44020831b0302047401380af08da207c44180c305d2322c1a981eb04f200cc70d801a804f0604020810901a200ca002c011000a04b200ec111003a02fc12b801503ce011c0888151003a02fc32c85f90ea20284019800b076e00540f38003002204b402780ef01d207145bd8d9107a1007600a815100160d741db8011025a000c127802d011d005608880110196000c00e8027002a061c018811d025a137406683b716aa220c40f8051013603d2018c111025a093c017c02f1542125200ac01d010e16d40018011185601a41ce80f901ea2c5400a851507c62b5403e4027803a08b40a883a916fe095c04d8025859a03e200ec111003a0044096800309ba239444180250062061a012c81f0006032c008812d092a02ac127401d8222092c0088151006a04740c38b7f04ae0ea41db80cb0c2618542ff8343025a000c26e84530cf602ac06f824f0812125428c848710362084531881f007204d453087b7101220ec05c8385101a217435381230aa61ec432a83c902de0d844074003803a000c094801d01f211e4001822d012a024200ec01d000608b406580111196009c24f811d016a012c1d183a101d20394692805d0b3a009400083bb01d900965b384791b2233b419d820a803b0444001822d01960044096824f00d607c400e8003045a009407c805b01230b3412b405b810e04a2012c111000608b4008806b025a093c0f880cb1196007608e84a08007000c00e80f9004a095c02d82c503cd01c60f38047858a03e2012c041003a011427087510b6e0a0404680e10d4a1a8c0e48b6702f61a1a00ec4e10ea2060424f8d410ae2111c0e480dd04fe) (ReplayFast.packedGroup 4 0x5944418849019631741dd8023031a04dc1ba8af7030e221c41f864b0c920444000800d025a13741f4829702ae30ac024824f01f203d428d8c62801b11e4000c0070002002c08883b70a4a00340f3835d001e004409684dd09b1003e02180070222092c0058003001200041dd80cb001a0d740f383b70a4a2f74190888f05aa24c46f4887f06c60f9c0a28dfd05f6015440983c708162cda006c0430006002c08880010012001c00783b70a4a032c1dd8013045a0c6469f82f11976221443e80670dbe1ab442a87e5042208341e280f30019004e00380090496000400581110006003c1dd80cb076e149406f8011081204b422984dd194e220c442887d109221541f88af701aa389c2918519041e08341e084ab05720bec40c803f02a5003e021800700160444000800900060edc29280cb07760044007822d063234fc1788cbb10fa1b7c3568a610fca0ef40908a5102161454244400f800e002c0008111000600241258343025a0eec06583b70a4a037c25d83a3017a11ec075800f030e04ec08e8af700da04dc422876d108e13c4427888510ca03540428dfd1b6e083c0ef8464801f001c000824b0006002408880df097602f407580f9074611ec24280cb076e149401d824f043e31642738b31199500260f88007808600240038257001e)) (q (ReplayFast.packedGroup 3 0x4441258003001a146c10f400f800e000c0058111001a092c0048011025a032c26e81651106212400981e7001e1ab41dd813706ea28f443e87e50c96192400a822d01e634a418a82cf022a03140b6401580020204003800d0222000c0048011025a032c26e81651106212457b8187073a207c2298645002a03e407a8afb017602cc08f8b0104ad00560038003001200040058111001a092c008812d019613740b2888310922bdc0c3839d001e1ab41dd813706ea317451e887d0f6e2224229864b0296128c12b80c9034610bc02680210902015c06c80a480270ea4000400f801a044400480070016000c008812d09ba) (ReplayFast.packedGroup 1 0x43001a001c1dd800100220012000c0070222003400580090002092c0658011025a13740b2800f077621f422983f10006055c12740038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476223 : (runProg 6 (evenMask 217) (s2476223,get4 s2476223 0) p2476223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h52 h60 h64 h107 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476223 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1001 u92 92),Z4152,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u70 Z1949 70),Z2759⟩,⟨⟨(R u71 Z310 71),Z3875,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1207,(R (R u107 Z2221 107) u123 123),(R Z2883 u64 64)⟩,⟨⟨(R Z574 u92 92),Z3975,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1500,Z2362,(R u122 Z3197 122)⟩,⟨⟨Z784,Z4052,Z784,Z784⟩,Z1716,(R u57 Z2506 57),Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3712,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1067 6),(R u71 Z1999 71),Z2784⟩,⟨⟨(R u1 Z379 1),Z3905,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u28 Z1283 28),(R u107 Z2257 107),Z2909⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3993,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u29 Z1547 29),Z2396,Z3247⟩,⟨⟨Z847,Z4073,Z847,Z847⟩,(R u115 (R u107 Z1786 107) 115),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3434⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,Z1105,Z2043,Z2804⟩,⟨⟨Z442,Z3930,Z442,Z442⟩,(R u28 Z1380 28),Z2299,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u70 Z676 70),Z4013,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1586 u93 93),(R u107 Z2425 107),Z3302⟩,⟨⟨Z894,Z4105,Z894,Z894⟩,Z1860,Z2686,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),Z2124,(R u115 Z2837 115)⟩,⟨⟨Z501,Z3955,Z501,Z501⟩,(R u29 Z1451 29),Z2337,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1653 1),Z2472,Z3320⟩,⟨⟨(R u28 Z953 28),Z4133,(R u28 Z953 28),(R u28 Z953 28)⟩,(R Z1903 u69 69),Z2721,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z4161,Z1005,Z1005⟩,Z1958,Z2764⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3879,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1220 57),Z2236,Z2888⟩,⟨⟨(R Z579 u92 92),Z3979,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1523,Z2367,Z3227⟩,⟨⟨Z792,Z4058,Z792,Z792⟩,Z1741,Z2548,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3733,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),(R u71 Z2004 71),Z2788⟩,⟨⟨(R u65 Z399 65),Z3910,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,Z2262,(R u57 Z2920 57)⟩,⟨⟨(R u6 Z642 6),Z3999,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1553,Z2410,(R Z3262 u123 123)⟩,⟨⟨Z858,Z4090,Z858,Z858⟩,Z1812,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3446⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3778,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1124 7),Z2054,Z2809⟩,⟨⟨Z451,(R Z3934 u60 60),Z451,Z451⟩,(R u28 Z1387 28),(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z686,Z4017,Z686,Z686⟩,Z1621,Z2439,Z3306⟩,⟨⟨(R Z924 u51 51),(R Z4110 u60 60),(R Z924 u51 51),(R Z924 u51 51)⟩,(R Z1875 u5 5),Z2692,Z3524⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3830,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1170,(R Z2140 u58 58),Z2841⟩,⟨⟨(R u107 Z507 107),Z3961,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1481,Z2342,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z746,Z4037,Z746,Z746⟩,(R u65 Z1679 65),Z2479,Z3328⟩,⟨⟨(R u28 Z965 28),Z4138,(R u28 Z965 28),(R u28 Z965 28)⟩,(R u6 Z1915 6),Z2729,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1022 29),(R Z4165 u60 60),(R u29 Z1022 29),(R u29 Z1022 29)⟩,(R u7 Z1974 7),Z2768⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3883,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1231 57),(R (R Z2247 u43 43) u60 60),Z2897⟩,⟨⟨(R u29 Z590 29),Z3983,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1532 u93 93),Z2380,Z3231⟩,⟨⟨(R u1 Z804 1),Z4062,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1746,(R (R Z2565 u52 52) u58 58),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),Z2019,Z2793⟩,⟨⟨Z424,Z3917,Z424,Z424⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2269,(R u57 Z2924 57)⟩,⟨⟨Z656,Z4005,Z656,Z656⟩,Z1569,(R u107 Z2415 107),Z3293⟩,⟨⟨Z868,Z4095,Z868,Z868⟩,(R Z1825 u52 52),(R u115 Z2677 115),Z3470⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3803,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1142 71),Z2062,Z2820⟩,⟨⟨Z460,Z3938,Z460,Z460⟩,(R (R u28 Z1401 28) u60 60),(R (R Z2328 u105 105) u125 125),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1635 u92 92),(R Z2456 u64 64),Z3310⟩,⟨⟨Z929,Z4115,Z929,Z929⟩,Z1883,Z2701,Z3550⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3839,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1189,(R u122 Z2155 122),Z2846⟩,⟨⟨(R u107 Z516 107),Z3965,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u29 Z1485 29),Z2348,Z3158⟩,⟨⟨Z761,Z4043,Z761,Z761⟩,Z1696,Z2484,Z3339⟩,⟨⟨Z983,Z4143,Z983,Z983⟩,(R u6 Z1925 6),(R (R Z2748 u113 113) u125 125),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,(R u71 Z1991 71),Z2780⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3898,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,(R u107 Z2253 107),Z2904⟩,⟨⟨Z610,Z3989,Z610,Z610⟩,(R u29 Z1538 29),Z2385,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z824 65),Z4068,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u107 Z1777 107),(R u115 Z2626 115),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),Z2028,Z2800⟩,⟨⟨Z431,Z3924,Z431,Z431⟩,(R (R Z1374 u89 89) u123 123),Z2283,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u70 Z668 70),(R Z4009 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1581 u93 93),(R u107 Z2420 107),Z3297⟩,⟨⟨Z882,Z4100,Z882,Z882⟩,Z1850,(R u115 Z2681 115),Z3488⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3816,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),(R u57 Z2081 57),(R u115 Z2833 115)⟩,⟨⟨Z474,Z3947,Z474,Z474⟩,(R u29 Z1436 29),Z2333,Z3095⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1639 u92 92),(R Z2461 u64 64),Z3316⟩,⟨⟨(R u115 Z939 115),(R Z4120 u60 60),(R u115 Z939 115),(R u115 Z939 115)⟩,Z1892,Z2707,Z3566⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3866,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1198,(R u107 Z2214 107),Z2856⟩,⟨⟨(R u28 Z539 28),Z3971,(R u28 Z539 28),(R u28 Z539 28)⟩,(R u29 Z1490 29),Z2358,(R Z3183 u58 58)⟩,⟨⟨Z772,Z4047,Z772,Z772⟩,Z1705,(R u57 Z2493 57),Z3353⟩,⟨⟨Z990,Z4148,Z990,Z990⟩,(R u70 Z1941 70),Z2753,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3652,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1002 u92 92),Z4158,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u70 Z1950 70),Z2760⟩,⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z576 u92 92),Z3976,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1518,Z2363,Z3198⟩,⟨⟨Z786,Z4054,Z786,Z786⟩,Z1718,(R Z2511 u51 51),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3713,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),(R u71 Z2000 71),Z2785⟩,⟨⟨(R u1 Z386 1),Z3906,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1294 u58 58),(R u107 Z2258 107),Z2910⟩,⟨⟨Z633,Z3994,Z633,Z633⟩,(R u29 Z1549 29),Z2398,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z849,(R Z4074 u60 60),Z849,Z849⟩,(R u115 (R u107 Z1789 107) 115),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3441⟩⟩,⟨⟨⟨Z188,Z3765,Z188,Z188⟩,Z1110,Z2045,Z2805⟩,⟨⟨Z443,Z3931,Z443,Z443⟩,(R u28 Z1381 28),Z2300,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u70 Z677 70),Z4014,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1587,(R u107 Z2427 107),Z3303⟩,⟨⟨Z896,Z4106,Z896,Z896⟩,Z1866,Z2689,Z3510⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3826,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,Z2126,(R u115 Z2838 115)⟩,⟨⟨Z503,Z3956,Z503,Z503⟩,(R u29 Z1452 29),Z2339,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u71 Z732 71),Z4033,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1658 1),Z2473,Z3321⟩,⟨⟨(R u28 Z956 28),Z4135,(R u28 Z956 28),(R u28 Z956 28)⟩,(R u6 Z1909 6),Z2722,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1009 29),(R Z4162 u60 60),(R u29 Z1009 29),(R u29 Z1009 29)⟩,(R u7 Z1962 7),Z2765⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3880,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 (R u29 Z1223 29) 57),Z2238,Z2892⟩,⟨⟨Z580,Z3980,Z580,Z580⟩,Z1525,Z2368,Z3228⟩,⟨⟨(R u1 Z798 1),Z4059,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1742,Z2560,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1079,Z2005,Z2790⟩,⟨⟨(R u65 Z405 65),Z3914,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 Z1329 28),Z2266,(R u57 Z2921 57)⟩,⟨⟨(R u6 Z644 6),Z4000,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1565,Z2411,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z860,Z4091,Z860,Z860⟩,(R Z1820 u52 52),(R u115 Z2674 115),Z3456⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3780,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1126 7),Z2059,Z2810⟩,⟨⟨Z453,Z3935,Z453,Z453⟩,(R u28 Z1389 28),(R Z2324 u105 105),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u7 Z700 7),Z4019,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1623,Z2440,Z3307⟩,⟨⟨Z925,Z4111,Z925,Z925⟩,Z1879,Z2693,Z3531⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3833,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1176,(R Z2141 u58 58),(R u115 Z2843 115)⟩,⟨⟨(R u107 Z510 107),Z3962,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u29 Z1482 29),Z2343,(R u57 Z3122 57)⟩,⟨⟨Z752,Z4039,Z752,Z752⟩,(R (R Z1687 u105 105) u113 113),Z2480,Z3333⟩,⟨⟨(R Z974 u52 52),Z4139,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u6 Z1918 6),Z2730,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),(R Z4166 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u7 Z1977 7),Z2770⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3884,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1232 57),(R u107 Z2250 107),Z2898⟩,⟨⟨(R u29 Z596 29),Z3984,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1534,Z2381,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z811 1),Z4064,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1772 u43 43) u51 51),(R Z2566 u58 58),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),Z2022,Z2794⟩,⟨⟨Z425,Z3918,Z425,Z425⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2275,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z661 70),Z4006,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1570,Z2416,Z3294⟩,⟨⟨Z873,Z4097,Z873,Z873⟩,Z1831,(R u115 Z2678 115),Z3472⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3805,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),(R u57 Z2070 57),Z2821⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,(R u29 Z1431 29),Z2329,(R u122 Z3089 122)⟩,⟨⟨(R u71 Z717 71),Z4024,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1636 u92 92),(R Z2458 u64 64),Z3311⟩,⟨⟨(R u115 Z931 115),Z4116,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1886,Z2703,Z3551⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3841,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1193,(R Z2165 u105 105),Z2847⟩,⟨⟨(R u107 Z519 107),Z3966,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u29 Z1486 29),Z2351,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z768,Z4044,Z768,Z768⟩,Z1698,Z2485,Z3341⟩,⟨⟨Z984,(R Z4144 u60 60),Z984,Z984⟩,(R u70 Z1935 70),(R Z2750 u125 125),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3707,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1051 u69 69) u93 93),(R u71 Z1993 71),Z2781⟩,⟨⟨Z368,Z3902,Z368,Z368⟩,Z1277,(R u107 Z2254 107),Z2906⟩,⟨⟨Z613,Z3990,Z613,Z613⟩,Z1541,Z2386,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z830 65),Z4069,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u115 Z1778 115),(R u115 Z2627 115),Z3417⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,(R u70 Z1100 70),Z2033,Z2801⟩,⟨⟨Z434,Z3925,Z434,Z434⟩,(R u28 Z1376 28),Z2287,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u70 Z670 70),(R Z4010 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1582 u93 93),(R u107 Z2421 107),Z3298⟩,⟨⟨Z884,Z4101,Z884,Z884⟩,Z1851,(R u115 Z2682 115),Z3491⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3817,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),(R u57 Z2083 57),Z2834⟩,⟨⟨Z480,Z3948,Z480,Z480⟩,(R u29 Z1440 29),Z2334,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u71 Z726 71),(R Z4029 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1640,Z2463,Z3317⟩,⟨⟨(R u115 Z942 115),Z4121,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1895,Z2712,Z3570⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3868,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2859⟩,⟨⟨Z549,Z3972,Z549,Z549⟩,(R u29 Z1491 29),Z2359,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z775,Z4048,Z775,Z775⟩,Z1707,(R u57 Z2496 57),Z3372⟩,⟨⟨Z996,Z4149,Z996,Z996⟩,(R u70 Z1944 70),Z2754,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1003 u92 92),(R Z4159 u60 60),(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u70 Z1951 70),Z2761⟩,⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,Z2223,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z577 u92 92),Z3977,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1519,Z2365,(R Z3208 u125 125)⟩,⟨⟨Z787,Z4055,Z787,Z787⟩,Z1733,Z2541,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3729,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),(R u71 Z2002 71),Z2786⟩,⟨⟨Z391,Z3907,Z391,Z391⟩,(R u122 Z1315 122),(R u107 Z2259 107),Z2911⟩,⟨⟨(R u6 Z635 6),Z3997,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u29 Z1550 29),(R Z2404 u43 43),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z854,Z4075,Z854,Z854⟩,Z1799,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3443⟩⟩,⟨⟨⟨Z189,Z3775,Z189,Z189⟩,(R u7 Z1113 7),Z2049,Z2806⟩,⟨⟨Z448,Z3932,Z448,Z448⟩,(R u28 Z1383 28),Z2301,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u70 Z679 70),Z4015,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1611 u64 64),Z2435,Z3304⟩,⟨⟨Z898,Z4108,Z898,Z898⟩,Z1869,Z2690,Z3517⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3827,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1163,Z2132,(R u115 Z2839 115)⟩,⟨⟨(R u107 Z504 107),Z3957,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u29 Z1453 29),Z2340,(R u57 Z3116 57)⟩,⟨⟨Z735,Z4035,Z735,Z735⟩,(R u1 Z1659 1),Z2476,Z3325⟩,⟨⟨(R u28 Z959 28),Z4136,(R u28 Z959 28),(R u28 Z959 28)⟩,(R u6 Z1912 6),Z2725,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1013 29),Z4163,(R u29 Z1013 29),(R u29 Z1013 29)⟩,(R u7 Z1967 7),Z2766⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3881,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1225 57),Z2241,Z2894⟩,⟨⟨(R u29 Z583 29),Z3981,(R u29 Z583 29),(R u29 Z583 29)⟩,Z1526,Z2369,Z3229⟩,⟨⟨(R u1 Z800 1),(R Z4060 u60 60),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1743,(R (R Z2562 u52 52) u58 58),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),Z2011,Z2791⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3915,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1348,Z2267,(R u57 Z2922 57)⟩,⟨⟨(R u6 Z647 6),Z4001,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1566,(R u107 Z2413 107),Z3291⟩,⟨⟨Z863,Z4093,Z863,Z863⟩,(R Z1823 u52 52),(R u115 Z2675 115),Z3458⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3782,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1130 7),Z2060,Z2814⟩,⟨⟨Z454,Z3936,Z454,Z454⟩,(R u28 Z1392 28),(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u7 Z701 7),Z4020,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1627,Z2444,Z3308⟩,⟨⟨Z926,Z4112,Z926,Z926⟩,Z1880,Z2699,Z3545⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3835,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1181,(R Z2142 u58 58),(R u115 Z2844 115)⟩,⟨⟨Z512,Z3963,Z512,Z512⟩,(R u29 Z1483 29),Z2345,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z758,Z4040,Z758,Z758⟩,Z1693,Z2482,Z3335⟩,⟨⟨Z978,Z4140,Z978,Z978⟩,(R u6 Z1921 6),Z2736,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z4167,Z1034,Z1034⟩,(R u7 Z1978 7),Z2771⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3885,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 (R u29 Z1234 29) 57),(R u107 Z2251 107),Z2899⟩,⟨⟨(R u29 Z599 29),Z3985,(R u29 Z599 29),(R u29 Z599 29)⟩,(R u29 Z1535 29),Z2382,(R Z3233 u64 64)⟩,⟨⟨Z814,Z4065,Z814,Z814⟩,(R u107 Z1774 107),(R (R Z2567 u52 52) u58 58),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),Z2023,Z2796⟩,⟨⟨Z427,Z3922,Z427,Z427⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2276,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z664 70),Z4007,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1578,Z2418,Z3295⟩,⟨⟨Z875,Z4098,Z875,Z875⟩,Z1844,(R u115 Z2679 115),Z3477⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u57 Z2072 57),(R Z2829 u51 51)⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,(R u29 Z1433 29),Z2330,(R u122 Z3090 122)⟩,⟨⟨(R u71 Z720 71),Z4025,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1637,(R Z2459 u64 64),Z3313⟩,⟨⟨(R u115 Z933 115),Z4118,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1889,Z2704,Z3563⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3854,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,(R u107 Z2201 107),(R u115 Z2849 115)⟩,⟨⟨Z521,Z3969,Z521,Z521⟩,(R u29 Z1487 29),Z2356,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z769,(R Z4045 u60 60),Z769,Z769⟩,Z1701,Z2486,Z3351⟩,⟨⟨Z987,Z4145,Z987,Z987⟩,(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3708,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1057,(R u71 Z1994 71),Z2782⟩,⟨⟨(R u1 Z373 1),Z3903,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u28 Z1280 28),(R u107 Z2255 107),Z2907⟩,⟨⟨Z619,Z3991,Z619,Z619⟩,(R u29 Z1545 29),Z2390,Z3237⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4070,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u115 (R u107 Z1780 107) 115),(R u115 Z2630 115),Z3424⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,(R u70 Z1102 70),Z2034,Z2802⟩,⟨⟨Z437,Z3926,Z437,Z437⟩,(R u28 Z1377 28),Z2289,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u70 Z673 70),Z4011,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1583 u93 93),Z2422,Z3299⟩,⟨⟨Z886,Z4102,Z886,Z886⟩,Z1852,(R u115 Z2683 115),Z3495⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3818,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1153 71),Z2117,Z2835⟩,⟨⟨(R Z496 u43 43),Z3949,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u29 Z1442 29),Z2335,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1644 1),Z2464,Z3318⟩,⟨⟨Z945,Z4122,Z945,Z945⟩,(R Z1900 u69 69),Z2713,Z3572⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3873,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z560,(R Z3973 u60 60),Z560,Z560⟩,Z1494,Z2360,(R u122 Z3195 122)⟩,⟨⟨Z777,Z4050,Z777,Z777⟩,Z1710,(R u57 Z2497 57),Z3373⟩,⟨⟨(R Z998 u92 92),(R Z4150 u60 60),(R Z998 u92 92),(R Z998 u92 92)⟩,(R u70 Z1946 70),Z2755,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z4160,Z1004,Z1004⟩,Z1952,Z2762⟩,⟨⟨(R u71 Z313 71),Z3878,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,Z2234,Z2887⟩,⟨⟨(R Z578 u92 92),Z3978,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1522,Z2366,Z3211⟩,⟨⟨Z789,Z4056,Z789,Z789⟩,Z1736,Z2547,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3732,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),(R u71 Z2003 71),Z2787⟩,⟨⟨(R u65 Z396 65),Z3908,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1316 u89 89) u92 92),Z2260,(R u57 Z2919 57)⟩,⟨⟨(R u6 Z641 6),Z3998,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1552,(R u107 Z2409 107),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z856,Z4076,Z856,Z856⟩,Z1810,(R (R u115 Z2645 115) u123 123),Z3445⟩⟩,⟨⟨⟨Z190,Z3776,Z190,Z190⟩,(R u7 Z1118 7),Z2051,Z2808⟩,⟨⟨Z450,(R Z3933 u60 60),Z450,Z450⟩,(R u28 Z1386 28),Z2302,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z682,Z4016,Z682,Z682⟩,Z1616,Z2436,Z3305⟩,⟨⟨(R Z921 u51 51),Z4109,(R Z921 u51 51),(R Z921 u51 51)⟩,(R Z1874 u5 5),Z2691,Z3519⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3829,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1167,(R Z2138 u58 58),Z2840⟩,⟨⟨Z506,Z3958,Z506,Z506⟩,(R u29 Z1454 29),Z2341,(R u57 Z3117 57)⟩,⟨⟨Z739,Z4036,Z739,Z739⟩,(R u65 Z1673 65),Z2477,Z3327⟩,⟨⟨(R u28 Z962 28),(R Z4137 u60 60),(R u28 Z962 28),(R u28 Z962 28)⟩,(R u6 Z1914 6),Z2726,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1019 29),Z4164,(R u29 Z1019 29),(R u29 Z1019 29)⟩,(R u7 Z1968 7),Z2767⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3882,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u29 Z1229 29) 57),(R (R Z2246 u43 43) u60 60),Z2896⟩,⟨⟨(R u29 Z586 29),Z3982,(R u29 Z586 29),(R u29 Z586 29)⟩,(R Z1531 u93 93),Z2371,Z3230⟩,⟨⟨(R u1 Z802 1),Z4061,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1745,(R (R Z2563 u52 52) u58 58),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),Z2016,Z2792⟩,⟨⟨Z421,Z3916,Z421,Z421⟩,Z1365,Z2268,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z651 6),Z4002,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1567,(R u107 Z2414 107),Z3292⟩,⟨⟨Z866,Z4094,Z866,Z866⟩,(R Z1824 u52 52),(R u115 Z2676 115),Z3469⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3801,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1139 71),Z2061,Z2815⟩,⟨⟨Z459,Z3937,Z459,Z459⟩,(R (R u28 Z1400 28) u60 60),(R (R Z2327 u105 105) u125 125),(R u122 Z2998 122)⟩,⟨⟨(R u7 Z706 7),Z4021,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1634 u92 92),Z2448,Z3309⟩,⟨⟨(R u115 Z928 115),Z4114,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1881,Z2700,Z3546⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3837,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1184,(R Z2143 u58 58),(R u115 Z2845 115)⟩,⟨⟨(R u107 Z513 107),Z3964,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u29 Z1484 29),Z2346,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨Z760,Z4041,Z760,Z760⟩,Z1695,Z2483,Z3337⟩,⟨⟨Z981,Z4142,Z981,Z981⟩,(R u6 Z1923 6),(R (R Z2747 u113 113) u125 125),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R u71 Z1988 71),Z2776⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3886,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u29 Z1235 29) 57),(R u107 Z2252 107),Z2901⟩,⟨⟨(R Z602 u5 5),Z3986,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u29 Z1537 29),Z2384,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4066,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u115 Z1775 115),(R Z2590 u113 113),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),Z2025,Z2797⟩,⟨⟨Z428,Z3923,Z428,Z428⟩,(R (R Z1373 u92 92) u123 123),Z2280,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z667 70),Z4008,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1579,(R u107 Z2419 107),Z3296⟩,⟨⟨Z876,(R Z4099 u60 60),Z876,Z876⟩,Z1849,(R u115 Z2680 115),Z3481⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3809,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R u57 Z2074 57),(R Z2831 u51 51)⟩,⟨⟨Z473,Z3945,Z473,Z473⟩,(R u29 Z1434 29),Z2332,(R u122 Z3092 122)⟩,⟨⟨(R u71 Z721 71),Z4027,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1638 u92 92),(R Z2460 u64 64),Z3314⟩,⟨⟨(R u115 Z937 115),Z4119,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1890,Z2706,Z3564⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3861,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,(R u107 Z2205 107),(R u115 Z2850 115)⟩,⟨⟨Z527,Z3970,Z527,Z527⟩,(R u29 Z1488 29),Z2357,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z771,Z4046,Z771,Z771⟩,Z1704,Z2487,Z3352⟩,⟨⟨Z989,Z4146,Z989,Z989⟩,(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3710,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1063 6),(R u71 Z1997 71),Z2783⟩,⟨⟨(R u1 Z377 1),Z3904,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u28 Z1281 28),(R u107 Z2256 107),Z2908⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3992,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u29 Z1546 29),Z2392,Z3246⟩,⟨⟨Z845,Z4072,Z845,Z845⟩,(R u115 Z1784 115),(R u115 Z2639 115),Z3425⟩⟩,⟨⟨⟨Z163,Z3762,Z163,Z163⟩,(R u70 Z1103 70),Z2039,Z2803⟩,⟨⟨Z440,Z3929,Z440,Z440⟩,(R u28 Z1378 28),Z2297,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u70 Z674 70),Z4012,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1584 u93 93),Z2424,Z3300⟩,⟨⟨Z892,Z4104,Z892,Z892⟩,Z1858,Z2685,Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),Z2121,Z2836⟩,⟨⟨(R Z500 u43 43),Z3953,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u29 Z1450 29),Z2336,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1650 1),Z2465,Z3319⟩,⟨⟨Z951,Z4132,Z951,Z951⟩,(R Z1901 u69 69),Z2716,Z3574⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3874,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1204,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z564,(R Z3974 u60 60),Z564,Z564⟩,Z1499,Z2361,(R u122 Z3196 122)⟩,⟨⟨Z781,Z4051,Z781,Z781⟩,Z1715,(R u57 Z2505 57),Z3375⟩,⟨⟨(R Z999 u92 92),Z4151,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u70 Z1947 70),Z2758,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476223 ok2476223)
