import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1091941 : Store4 := (node (node (node (node (node (lf 1204357) (lf 106115557187741) (lf 9150666052579047833768) (lf 136354743648356)) (node (lf 7896026205551422750854) (lf 1630279) (lf 1024101) (lf 7896026205551422750854)) (node (lf 127004935774371) (lf 9076798002144061571222) (lf 3342687) (lf 127004935774371)) (node (lf 103916265447589) (lf 15772459235) (lf 125356405981236) (lf 103916265447589))) (node (node (lf 1368199) (lf 9298023808193998979228) (lf 139104127639781) (lf 139654620758136)) (node (lf 10805813403) (lf 8560262142083443753096) (lf 2039929) (lf 10805813403)) (node (lf 8560118005452542083208) (lf 16711885001) (lf 10201653272) (lf 8560118005452542083208)) (node (lf 9076653869361651826838) (lf 1062977070778040516) (lf 136351656640566) (lf 9076653869361651826838))) (node (node (lf 1695919) (lf 140200551866527) (lf 69826572574767) (lf 1695919)) (node (lf 14966841503) (lf 15906513101) (lf 16846250171) (lf 14966841503)) (node (lf 15906218155) (lf 9224371956933029609626) (lf 12080783412) (lf 15906218155)) (node (lf 101717107974297) (lf 8781695141208057757862) (lf 126456722931776) (lf 101717107974297))) (node (node (lf 99516339626131) (lf 13624713411) (lf 8892402629997261095088) (lf 99516339626131)) (node (lf 99517145063587) (lf 14027448521) (lf 140204310257855) (lf 99517145063587)) (node (lf 16040583343) (lf 14967070879) (lf 105564391079976) (lf 16040583343)) (node (lf 103916399648939) (lf 128108608659657) (lf 15435874388) (lf 103916399648939)))) (node (node (node (lf 1335431) (lf 139100906021045) (lf 129207851638955) (lf 131956831289446)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 827445) (lf 6789122479188201341064)) (node (lf 127005338427555) (lf 1777753) (lf 12214902838) (lf 127005338427555)) (node (lf 846777897163571348) (lf 15504007363) (lf 136351522422836) (lf 846777897163571348))) (node (node (lf 7379382255801213173892) (lf 69823350956087) (lf 139104127639725) (lf 7379382255801213173892)) (node (lf 10805813397) (lf 129206375243971) (lf 136905775456441) (lf 10805813397)) (node (lf 102815948431523) (lf 122610379350219) (lf 12886007872) (lf 102815948431523)) (node (lf 66524279136309) (lf 1892455) (lf 109963645616186) (lf 66524279136309))) (node (node (lf 1450129) (lf 9371810785588751548574) (lf 131407411994799) (lf 1450129)) (node (lf 10805829785) (lf 8707854109071898132676) (lf 16980484317) (lf 10805829785)) (node (lf 12684992677) (lf 16980353243) (lf 16644186232) (lf 12684992677)) (node (lf 136901614297241) (lf 1908841) (lf 138551351017536) (lf 136901614297241))) (node (node (lf 1237015) (lf 15235342531) (lf 2023603) (lf 1237015)) (node (lf 125906229436579) (lf 14430134467) (lf 2089209) (lf 125906229436579)) (node (lf 8855301943827363070096) (lf 140202699612367) (lf 126455112319016) (lf 8855301943827363070096)) (node (lf 105015911276699) (lf 136904835915945) (lf 16912449620) (lf 105015911276699)))) (node (node (node (lf 1597603) (lf 106115557138589) (lf 9224444023324234301610) (lf 131957099724906)) (node (lf 7969822190145161560200) (lf 8486430125394151096454) (lf 16712130775) (lf 7969822190145161560200)) (node (lf 8486322024707362447494) (lf 66526426882121) (lf 14362386518) (lf 8486322024707362447494)) (node (lf 34088619008038) (lf 8634112179769926238370) (lf 105565330604086) (lf 34088619008038))) (node (node (lf 1679533) (lf 106115691405495) (lf 9298240007368016167116) (lf 1679533)) (node (lf 14832607389) (lf 129207314768067) (lf 17114833147) (lf 14832607389)) (node (lf 129204361715875) (lf 122610245066955) (lf 14362402902) (lf 129204361715875)) (node (lf 66524279136297) (lf 495453140528185382) (lf 126456320278586) (lf 66524279136297))) (node (node (lf 14161191059) (lf 292768064666533936) (lf 9372026984762366017710) (lf 14161191059)) (node (lf 7084274890716363292816) (lf 13893198023) (lf 8523726910) (lf 7084274890716363292816)) (node (lf 11879702699) (lf 16980353229) (lf 117657945423896) (lf 11879702699)) (node (lf 136901614280857) (lf 62129454243881) (lf 128656283091016) (lf 136901614280857))) (node (node (lf 118208171548823) (lf 125907571876035) (lf 1859795) (lf 118208171548823)) (node (lf 6641602578041397330052) (lf 981902380672499858) (lf 16980582593) (lf 6641602578041397330052)) (node (lf 12148170899) (lf 1827025) (lf 138549740404776) (lf 12148170899)) (node (lf 9224227824150620029082) (lf 132506789388457) (lf 131955757547606) (lf 9224227824150620029082)))) (node (node (node (lf 1351813) (lf 139100905971885) (lf 62129722712165) (lf 136355548954736)) (node (lf 120407194820755) (lf 128107132035269) (lf 16577781975) (lf 120407194820755)) (node (lf 3837174995301750308872) (lf 66526426865689) (lf 16107217008) (lf 3837174995301750308872)) (node (lf 7010591510958326464662) (lf 130307766132933) (lf 125356540198966) (lf 7010591510958326464662))) (node (node (lf 1433735) (lf 105015911309487) (lf 1957999) (lf 1433735)) (node (lf 12819095707) (lf 13758980293) (lf 17114816747) (lf 12819095707)) (node (lf 1053937981860438178) (lf 120410684874907) (lf 16107233392) (lf 1053937981860438178)) (node (lf 66524816023593) (lf 135805324288167) (lf 138550948364346) (lf 66524816023593))) (node (node (lf 12013756563) (lf 12953575609) (lf 508967238281003088) (lf 12013756563)) (node (lf 11476983971) (lf 16040714439) (lf 17114783935) (lf 11476983971)) (node (lf 12819226795) (lf 12913148743045081579550) (lf 139648178307096) (lf 12819226795)) (node (lf 9150449853405299277976) (lf 66528037642281) (lf 139651399532616) (lf 9150449853405299277976))) (node (node (lf 6715326495144419672198) (lf 8412634141899923931268) (lf 1024121) (lf 6715326495144419672198)) (node (lf 1368103) (lf 122610110881991) (lf 2040001) (lf 1368103)) (node (lf 12550824099) (lf 1810593) (lf 105565196386356) (lf 12550824099)) (node (lf 1548349) (lf 136905372803273) (lf 136354072559706) (lf 1548349))))) (node (node (node (node (lf 1335429) (lf 139101174472891) (lf 131407546245323) (lf 138553766936676)) (node (lf 88520954929301) (lf 56630687899719) (lf 1024085) (lf 88520954929301)) (node (lf 100617059377319) (lf 9076770979996205891734) (lf 10201636888) (lf 100617059377319)) (node (lf 103916265447573) (lf 15369789635) (lf 126455917625396) (lf 103916265447573))) (node (node (lf 1630343) (lf 1564735) (lf 130307900350669) (lf 139654889193596)) (node (lf 10537361557) (lf 113813212455107) (lf 66527433523256) (lf 10537361557)) (node (lf 8560118009301034123400) (lf 16711884953) (lf 11275395112) (lf 8560118009301034123400)) (node (lf 9076653868811560468630) (lf 1062977070778040484) (lf 138550679928886) (lf 9076653868811560468630))) (node (node (lf 927837191354318982) (lf 140200551833759) (lf 69826438324327) (lf 927837191354318982)) (node (lf 8191210140627843104918) (lf 14832738501) (lf 16846119099) (lf 8191210140627843104918)) (node (lf 11879686309) (lf 9224362949183415074970) (lf 12215001142) (lf 11879686309)) (node (lf 136901614297269) (lf 9076843046387410583718) (lf 128655746220096) (lf 136901614297269))) (node (node (lf 99516339658901) (lf 14161584323) (lf 2056439) (lf 99516339658901)) (node (lf 125905424130211) (lf 14027432137) (lf 140203773386943) (lf 125905424130211)) (node (lf 8781505959783715651750) (lf 17114587351) (lf 109962437656616) (lf 8781505959783715651750)) (node (lf 103916399648923) (lf 128108608659625) (lf 15704342612) (lf 103916399648923)))) (node (node (node (lf 1597575) (lf 139100906021037) (lf 9224444023324234498250) (lf 136354877866086)) (node (lf 7969714099905612644488) (lf 118211393151171) (lf 696373) (lf 7969714099905612644488)) (node (lf 127005875298467) (lf 48934106603593) (lf 12885991488) (lf 127005875298467)) (node (lf 828761849185206420) (lf 15504007331) (lf 138550545711156) (lf 828761849185206420))) (node (node (lf 7379454313395251101828) (lf 69823216705591) (lf 139104396091621) (lf 7379454313395251101828)) (node (lf 12684894365) (lf 129207314784459) (lf 16712016089) (lf 12684894365)) (node (lf 129204227498147) (lf 121510733439179) (lf 13422878792) (lf 129204227498147)) (node (lf 35737953558569) (lf 60480119693382) (lf 12482936890) (lf 35737953558569))) (node (node (lf 1712273) (lf 9371810785588751483038) (lf 140203773452495) (lf 1712273)) (node (lf 106113677893785) (lf 6376005711) (lf 16980484285) (lf 106113677893785)) (node (lf 15906218149) (lf 14832853149) (lf 16912621692) (lf 15906218149)) (node (lf 136902151184565) (lf 57731273498665) (lf 139650862661696) (lf 136902151184565))) (node (node (lf 47832447000599) (lf 14161633475) (lf 2056419) (lf 47832447000599)) (node (lf 125905692598437) (lf 14430134419) (lf 17114800321) (lf 125905692598437)) (node (lf 12282405043) (lf 140202699612319) (lf 128654135607336) (lf 12282405043)) (node (lf 105015911211163) (lf 128108608430249) (lf 17046683732) (lf 105015911211163)))) (node (node (node (lf 873787397950718084) (lf 139101174472885) (lf 9224435015574619766954) (lf 136355146301546)) (node (lf 120407194837147) (lf 8486466154191170060422) (lf 16712130743) (lf 120407194837147)) (node (lf 8486322024707295297670) (lf 48934106505241) (lf 15301910628) (lf 8486322024707295297670)) (node (lf 34088619008022) (lf 128108474425541) (lf 109963377180726) (lf 34088619008022))) (node (node (lf 918828892453732484) (lf 140200686117051) (lf 9298240007368016167084) (lf 918828892453732484)) (node (lf 10805829787) (lf 981897982156300482) (lf 16980599019) (lf 10805829787)) (node (lf 129205167055019) (lf 122610245066907) (lf 15301927012) (lf 129205167055019)) (node (lf 66524816023605) (lf 128108608643239) (lf 128655343566906) (lf 66524816023605))) (node (node (lf 10403111059) (lf 292768064398032928) (lf 9372026984762365821102) (lf 10403111059)) (node (lf 11208532131) (lf 14966972619) (lf 8523595838) (lf 11208532131)) (node (lf 11879702695) (lf 16980353181) (lf 131951596797976) (lf 11879702695)) (node (lf 136901614182553) (lf 66527500754985) (lf 131954818023496) (lf 136901614182553))) (node (node (lf 118209782161559) (lf 125907840311491) (lf 1859763) (lf 118209782161559)) (node (lf 8412490009117514285188) (lf 51682952798278) (lf 2072817) (lf 8412490009117514285188)) (node (lf 12550856883) (lf 1826977) (lf 139649252048936) (lf 12550856883)) (node (lf 9224227824150619963546) (lf 136904835899593) (lf 136353804124246) (lf 9224227824150619963546)))) (node (node (node (lf 1613957) (lf 139100905971869) (lf 68727060930667) (lf 138554572243056)) (node (lf 120409073901723) (lf 128107668906181) (lf 16577781943) (lf 120409073901723)) (node (lf 128104447402149) (lf 16711885015) (lf 16644087928) (lf 128104447402149)) (node (lf 9076653869361651925158) (lf 130307766132901) (lf 126456051843126) (lf 9076653869361651925158))) (node (node (lf 1695879) (lf 105015911309471) (lf 62129856929895) (lf 1695879)) (node (lf 14966579355) (lf 14832738507) (lf 17114816731) (lf 14966579355)) (node (lf 1053944579064430763) (lf 9224371956933029675210) (lf 16644104312) (lf 1053944579064430763)) (node (lf 66524816023577) (lf 128108608413863) (lf 139650460008506) (lf 66524816023577))) (node (node (lf 14161240211) (lf 12953575585) (lf 508967238281003056) (lf 14161240211)) (node (lf 12013854883) (lf 16040845519) (lf 17114718431) (lf 12013854883)) (node (lf 16040452267) (lf 14967070935) (lf 98967321215016) (lf 16040452267)) (node (lf 105016045559987) (lf 62129453998121) (lf 14362001492) (lf 105016045559987))) (node (node (lf 7895918115861830975622) (lf 1026930679425286276) (lf 991333) (lf 7895918115861830975622)) (node (lf 56628540153895) (lf 122609976533143) (lf 1144052860462170304) (lf 56628540153895)) (node (lf 12550824083) (lf 1777825) (lf 109963242962996) (lf 12550824083)) (node (lf 68723839311931) (lf 132506789159081) (lf 138553095848026) (lf 68723839311931))))) (node (node (node (node (lf 1597573) (lf 103916399665325) (lf 130307900137643) (lf 139653278580836)) (node (lf 119307280507029) (lf 118210990497987) (lf 1024053) (lf 119307280507029)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 11275378728) (lf 127005338443943)) (node (lf 103915996881045) (lf 15369789603) (lf 128654940913716) (lf 103915996881045))) (node (node (lf 40134926082057) (lf 35738356244535) (lf 130307900350637) (lf 40134926082057)) (node (lf 12684861595) (lf 120410416455883) (lf 16712130793) (lf 12684861595)) (node (lf 8560118009301034107016) (lf 136903761928345) (lf 12080701492) (lf 8560118009301034107016)) (node (lf 1515577) (lf 1044961022799544484) (lf 139650191573046) (lf 1515577))) (node (node (lf 1187977) (lf 7084410014100092207262) (lf 140203773485287) (lf 1187977)) (node (lf 1318945) (lf 15906480325) (lf 9372081034554964132026) (lf 1318945)) (node (lf 12685025453) (lf 9224371956382669815962) (lf 1187924) (lf 12685025453)) (node (lf 101717107875993) (lf 9076870068535266164902) (lf 131954281152576) (lf 101717107875993))) (node (node (lf 702645114753925252) (lf 15235326147) (lf 2023651) (lf 702645114753925252)) (node (lf 99517413499043) (lf 8855378520966094717072) (lf 9408965512754617893054) (lf 99517413499043)) (node (lf 62126769446953) (lf 17114587343) (lf 11274977320) (lf 62126769446953)) (node (lf 103916399583387) (lf 132506789404873) (lf 16107044948) (lf 103916399583387)))) (node (node (node (lf 1335443) (lf 139100906021021) (lf 9224444023324234498218) (lf 138553901154406)) (node (lf 7969822186296669536392) (lf 127008023044291) (lf 17114800375) (lf 7969822186296669536392)) (node (lf 6715398561535624495238) (lf 66526426882133) (lf 13422862408) (lf 6715398561535624495238)) (node (lf 846776247694688404) (lf 15772442819) (lf 139650057355316) (lf 846776247694688404))) (node (node (lf 1417373) (lf 69823216705583) (lf 139104127590605) (lf 1417373)) (node (lf 12684861589) (lf 120410416439491) (lf 16712016057) (lf 12684861589)) (node (lf 129205167038635) (lf 121510733439131) (lf 1106004) (lf 129205167038635)) (node (lf 35737953558553) (lf 60480119693350) (lf 117660227125306) (lf 35737953558553))) (node (node (lf 10134659219) (lf 9371810785588483047582) (lf 140203773452463) (lf 10134659219)) (node (lf 10805813401) (lf 7449862223) (lf 1139548160517701820) (lf 10805813401)) (node (lf 15906349229) (lf 139103053766861) (lf 102264782405656) (lf 15906349229)) (node (lf 101716973658265) (lf 66528037642343) (lf 13422461000) (lf 101716973658265))) (node (node (lf 100615582834835) (lf 8338874188302428700867) (lf 2056403) (lf 100615582834835)) (node (lf 125906229469349) (lf 14698569923) (lf 2089153) (lf 125906229469349)) (node (lf 12550840499) (lf 1827037) (lf 131952670539816) (lf 12550840499)) (node (lf 102816351084699) (lf 136905372803301) (lf 126458199326806) (lf 102816351084699)))) (node (node (node (lf 1122437) (lf 139101174472877) (lf 9224444022773874507946) (lf 138554169589866)) (node (lf 120407060603027) (lf 114912455614661) (lf 17114783975) (lf 120407060603027)) (node (lf 1384489) (lf 66526426882073) (lf 15436128358) (lf 1384489)) (node (lf 105015777091751) (lf 128108474425509) (lf 12214501430) (lf 105015777091751))) (node (node (lf 9961593105864873607174) (lf 106115691372719) (lf 9298240007368015970476) (lf 9961593105864873607174)) (node (lf 12819112095) (lf 1053955576194228418) (lf 16980599003) (lf 12819112095)) (node (lf 129205167022243) (lf 122610245001371) (lf 15436144742) (lf 129205167022243)) (node (lf 66524279119913) (lf 135805726957799) (lf 131953878499386) (lf 66524279119913))) (node (node (lf 12013723795) (lf 106115691421881) (lf 9372026984762097385646) (lf 12013723795)) (node (lf 11476967587) (lf 16040714443) (lf 69826371108926) (lf 11476967587)) (node (lf 12819243183) (lf 1826911) (lf 136349643374616) (lf 12819243183)) (node (lf 9150449853405433594024) (lf 57731273269289) (lf 136352864600136) (lf 9150449853405433594024))) (node (node (lf 100615985488019) (lf 125907840344261) (lf 1728691) (lf 100615985488019)) (node (lf 8412526040113556504708) (lf 51682952798230) (lf 2072769) (lf 8412526040113556504708)) (node (lf 12282388643) (lf 1810649) (lf 100067638165556) (lf 12282388643)) (node (lf 9224218816401005428890) (lf 136904835899561) (lf 138552827412566) (lf 9224218816401005428890)))) (node (node (node (lf 1122439) (lf 7084401006900703232156) (lf 68726792478821) (lf 139654083887216)) (node (lf 120409073868947) (lf 119310502109321) (lf 16577650871) (lf 120409073868947)) (node (lf 128105521160359) (lf 136903762043081) (lf 16912523388) (lf 128105521160359)) (node (lf 9076653869361651925142) (lf 128108474179749) (lf 128655075131446) (lf 9076653869361651925142))) (node (node (lf 1433759) (lf 140200551866551) (lf 69826572574827) (lf 1433759)) (node (lf 12819095703) (lf 15906480331) (lf 17114816699) (lf 12819095703)) (node (lf 11611234469) (lf 8191345281055680184474) (lf 16912539772) (lf 11611234469)) (node (lf 106115288719541) (lf 9076870068535266394310) (lf 12885590080) (lf 106115288719541))) (node (node (lf 7748434236364146507923) (lf 12953526433) (lf 16175194345) (lf 7748434236364146507923)) (node (lf 8338730055520019054755) (lf 8781650092566125297862) (lf 17114718399) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 14967070927) (lf 100066832859176) (lf 12819226791)) (node (lf 105016045559979) (lf 132506789404901) (lf 14630469716) (lf 105016045559979))) (node (node (lf 7896026202252887867526) (lf 1026932878448541828) (lf 991317) (lf 7896026202252887867526)) (node (lf 96218610196643) (lf 9076798002144061571270) (lf 3350935) (lf 96218610196643)) (node (lf 103915996995749) (lf 999920078052524192) (lf 12080283700) (lf 103915996995749)) (node (lf 106115557187765) (lf 136904835670185) (lf 128658162139236) (lf 106115557187765))))) (node (node (node (node (lf 1204359) (lf 103916399665309) (lf 131407411962059) (lf 128658296356966)) (node (lf 101715631349911) (lf 118211393167559) (lf 827477) (lf 101715631349911)) (node (lf 100617059360931) (lf 9076798001593970114710) (lf 12080685108) (lf 100617059360931)) (node (lf 846777897163571364) (lf 15772475619) (lf 131953475846196) (lf 846777897163571364))) (node (node (lf 6198790635083801870468) (lf 69823350956091) (lf 139104127639757) (lf 6198790635083801870468)) (node (lf 14832345243) (lf 120410282221763) (lf 136905775456473) (lf 14832345243)) (node (lf 129204361732267) (lf 1794139) (lf 12214919222) (lf 129204361732267)) (node (lf 31339772813337) (lf 1062975421309026468) (lf 105565599039546) (lf 31339772813337))) (node (node (lf 1319057) (lf 9371810785588751548590) (lf 131407411994831) (lf 1319057)) (node (lf 10805829789) (lf 15906611405) (lf 2072701) (lf 10805829789)) (node (lf 15906250925) (lf 14832853197) (lf 14362001425) (lf 15906250925)) (node (lf 136901614297257) (lf 9076870067985174806694) (lf 136352327729216) (lf 136901614297257))) (node (node (lf 810733704834072708) (lf 13624729795) (lf 2023635) (lf 810733704834072708)) (node (lf 125905692565667) (lf 14698602707) (lf 2089213) (lf 125905692565667)) (node (lf 8855301943827497320592) (lf 122610245099727) (lf 117659019165736) (lf 8855301943827497320592)) (node (lf 105015911276715) (lf 136904835915977) (lf 16643981396) (lf 105015911276715)))) (node (node (node (lf 1597587) (lf 106115557138605) (lf 8781713157805590528170) (lf 139653412798566)) (node (lf 7969822190145161576584) (lf 7896134315035445444742) (lf 16712130791) (lf 7969822190145161576584)) (node (lf 8486285992611741450374) (lf 48934106603545) (lf 1089620) (lf 8486285992611741450374)) (node (lf 846777897163456660) (lf 15772442787) (lf 102266795671606) (lf 846777897163456660))) (node (node (lf 1679517) (lf 69823216705567) (lf 139104127590573) (lf 1679517)) (node (lf 14832345237) (lf 129207314800843) (lf 1121531562716496056) (lf 14832345237)) (node (lf 102816082649251) (lf 121510733373595) (lf 14362001415) (lf 102816082649251)) (node (lf 66524816023607) (lf 57181517430822) (lf 125356808634426) (lf 66524816023607))) (node (node (lf 10403094675) (lf 9371806279240076607646) (lf 9372026984762366017742) (lf 10403094675)) (node (lf 12953329817) (lf 14027448523) (lf 8523726942) (lf 12953329817)) (node (lf 8707709976289488486564) (lf 139103053766813) (lf 10201235480) (lf 8707709976289488486564)) (node (lf 136901614280873) (lf 62129454243913) (lf 126457259802696) (lf 136901614280873))) (node (node (lf 100615985504407) (lf 112713432342723) (lf 2056371) (lf 100615985504407)) (node (lf 125906229502117) (lf 14698569875) (lf 2072825) (lf 125906229502117)) (node (lf 12148170915) (lf 1827033) (lf 136350717116456) (lf 12148170915)) (node (lf 9224227824150620029098) (lf 132506789388489) (lf 128657222615126) (lf 9224227824150620029098)))) (node (node (node (lf 1220741) (lf 139101174472861) (lf 1941613) (lf 139653681234026)) (node (lf 120409073885339) (lf 128106595147973) (lf 17114783927) (lf 120409073885339)) (node (lf 3837174995301750325256) (lf 48933972287513) (lf 15704563818) (lf 3837174995301750325256)) (node (lf 135802505339063) (lf 130307497681061) (lf 117659958689846) (lf 135802505339063))) (node (node (lf 1302663) (lf 106115691372703) (lf 9298240007367613317292) (lf 1302663)) (node (lf 10671579287) (lf 14027432139) (lf 16980598971) (lf 10671579287)) (node (lf 837765199746654370) (lf 138003676356763) (lf 15704580202) (lf 837765199746654370)) (node (lf 35737953443865) (lf 131407277777063) (lf 136351925076026) (lf 35737953443865))) (node (node (lf 14161207443) (lf 12953575613) (lf 1974385) (lf 14161207443)) (node (lf 15235063971) (lf 14966972615) (lf 69826371108926) (lf 15235063971)) (node (lf 11745452199) (lf 69825364451415) (lf 138548666662936) (lf 11745452199)) (node (lf 9150449853405433495704) (lf 62129454227497) (lf 138551887888456) (lf 9150449853405433495704))) (node (node (lf 118209782145171) (lf 918844288368394372) (lf 1126035161941164210) (lf 118209782145171)) (node (lf 8412526040113757855876) (lf 48384350666774) (lf 2040049) (lf 8412526040113757855876)) (node (lf 12282388627) (lf 14832836769) (lf 102266661453876) (lf 12282388627)) (node (lf 9224227823600260169882) (lf 128108474212521) (lf 139652339056726) (lf 9224227823600260169882)))) (node (node (node (lf 1237127) (lf 9298023808194401632412) (lf 68727060930661) (lf 138555109113976)) (node (lf 837756402579759250) (lf 128106595131529) (lf 9372063017957162926262) (lf 837756402579759250)) (node (lf 128104984289445) (lf 136903762043033) (lf 17046741118) (lf 128104984289445)) (node (lf 9076626847213796245654) (lf 130307497435301) (lf 131953610063926) (lf 9076626847213796245654))) (node (node (lf 1695903) (lf 140200551866543) (lf 69826572574823) (lf 1695903)) (node (lf 14966579351) (lf 14027432133) (lf 16846250203) (lf 14966579351)) (node (lf 12684992683) (lf 9224371956933029675162) (lf 17046757502) (lf 12684992683)) (node (lf 101717107974313) (lf 9076870068535266394278) (lf 125357211287616) (lf 101717107974313))) (node (node (lf 99516071190675) (lf 13356277955) (lf 16175177961) (lf 99516071190675)) (node (lf 1351717) (lf 14027448525) (lf 17114587327) (lf 1351717)) (node (lf 16040452263) (lf 17114587355) (lf 102265856147496) (lf 16040452263)) (node (lf 105016045559963) (lf 136904835916005) (lf 15301640276) (lf 105016045559963))) (node (node (lf 7896026205551489900678) (lf 1026932878649892996) (lf 991285) (lf 7896026205551489900678)) (node (lf 100616656707747) (lf 8191327264458147414166) (lf 3326223) (lf 100616656707747)) (node (lf 99517816152213) (lf 15504023779) (lf 117659824472116) (lf 99517816152213)) (node (lf 106115557187757) (lf 9150666052579048063144) (lf 131956697071716) (lf 106115557187757))))))
set_option maxRecDepth 524288 in
private def p1091941 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9e2378c4b30de10c9619285248df70e8c1d383f304ed0a261f382888a530c94294468180e60c7c34045358a6a0d0a37ac6f506751be6177817708ed1bde1c784768deb02ec1a146f3820e066a378c421099915062a080070016002428246ef80e612740ce46ed80120402375c0090a291b6624982e7063e1b62374c43d09a11b9e1c083a28dcb036409b46e3887e17022fec5ff087a17f2370c0f907591b7e005800700411b761c08425074d1b6e169869e8db301cc18046d7874a0e840a580f08d8701cc0ce469381f60eb2343c5a50a3e172a2b0c2d904f506d61bf83df091e0ef20d9c1b5037206cc2ad41b58ac206d42bc41a9835206c40da85748353156c0d4855c824f049c2084431826a10c233cc15b02be0372338c109078d198e02082d3082a148c09b453f8046007c181453d817e01fa29ac0bb013d107629a8611083a17fa29dc38f0a7305bc23b445f88ba117c2054537817e01ea022c389077900ae022802a8a6b106c20f85fc8a6700bc04f4531804600841e3452d8816148c21b452181aa1482295c18b03120524079452987ce12ba293c22503560942292c3f3095d148e20581410829148609e80f08a3f08940d58630879b0f34251451d8986198a28cc30b042d004e28c80128a231444298451b8a1e14b2285c50b0a51142628485268a2f147429e45158a3614ea289c51f0a7d143628b85368a0f143429545058a0e1492281c5030a410c7628a8534848f144c29941018a0a148a07ac49b048d010e25b831c803b123c0804015802a007200cc01901e900ae00a802a804f00540134029802a00a2005c00b008500260048042800f001c02140138a72004a298c531002514b629680128a5314a400945278a4e004a29ec53d002514ee29d80128a7f14fc00945378a6e004a295c52b0025149629280128a43148400945358a6a004a299c5330025148e2918012807300e40094037806e004a011c023002500860108012803b0074009403b8076004a00fc01f002518fe1c784c10c7d10c6260843080b7016402d466f85de19e2331c2ef0d0d194626086628c6f0e0436144ff887613fa123c175048d0c760b6865085cb126c349410187160402149c46f0c6d0a461f9831c81eb04f407a41fd839607f200dc01b0ce10a3e00d866e80ab007c02a427b80460a3a0b4c02305250346011829080cb006c13d402b803a00aa025c04b05c9005e00b806480cf005c0334049809205a2023c04701a1009e00e802680530074014463b804618ea03dc01f00f501fe00f807e80fb007c03e411180420442086c0210219020600f808084ef006c13b41678092059a07bc01901ed044e0108112821f0084087427d803609f213cc01b04f109fe00d827e81e7006407940f1803203c235dc0170d751a7e15c869e80f3006c03c46d587ea12ba369c38108460e8a368c2af06751b3e1ab82f28d9b088c26846cb855e0e1c223840a8d9319542f246c788f217a2362c357099d0a2624c82888d87108c20582b907411b0609681ee8d7f0ae41d346bd88ea07c2331c66303dd1aee02780a300cd03d606a80f48d73036c06c81ee8d6f01ac2a746b5887e1782359c2bd08691ac609a81ee85ff119c17f431d89220c72357c491095d0a1614282fc8d5b13e42f34629883e116a219c275074110c60fb81ef014a18a21c8c431006210ca02dc05b07211aae25f840c87af0f5c33e42498c4e13441138590848f042c0d141a1849200f41234199834211a40cc46a980d60c4c17b435186a20d4c01946a7805e00c410e46a58316061c05680648c83190400d83a48cb7008432d46a3891612242ef46a1867e0d0413582b48d3f098415a469d80d20bda34dc0fb07611a660b98476881310241a24679801e014c33c4697881207da34ac059013d1a4e1bf869182d611da0c9c22903251a3e21c84d08d130e0426084768a9313bc34485488d1b05c423b468b844e1342178c00d00220bc2344c47d0a891a1e007809d0cf11a1622a840a8d0705b40f846818392023a1d5c43b07550e461c88476863b0c74257467f82ca09421c8c00d001e0e4208bc165022d19f60b2845a8cf710f42674679856a0d1233bc44307550eb622183ac8ceb0a0417b4673888619aa10bc28305e501e613082b904f9015602a8078842b085c10a42c185820afc1d04671858609da337c2c304f919b61bf83a4869b0d3c1a6466b84521342334c31f095d064611481908ccf08a4269466581da0fc41d14501844e134a27fc3cd09fb0a0c1d541fd82da07f40c340358a0200d427e84fe8cc711cc206465785ce195a330c1c3095d197e10484cc8cbb10fc267425382ca094a08cc16502310a2614483bc8cb70574021465986aa133a32bc35b0601195621f84d08ca70d54269464787fa191a328c20903e1193e1ab84d28c9b124c0b581c30339192e21780328c9312d419f4215842a00ca323c1cf095d19160b584930386067a321c49905120f9c18e83c308e20c0a320c3a507460b1413b463b85b218ea31fc1350829040608083e9078518f624784768c770584021463981f60eb231bc47503c60cfa31ac09d067d18ce03581928c6303ec0c8462f80d60bd2316c3a707420fd4078434d869a00ca315c20d084d18a62068415029a0af4019442988760eb2213c429084e00ca313c22b09a1189613282610815) (q (ReplayFast.packedGroup 6 0xeec06e45818b0216223e9c3690022137403c87d184fa019415f829705b9160623d85808f9f10ec31447cd854a0044261827d07e61ec427d47c186c202d41be473582c21f041be80b509ba002422782af0e951c0e39a843f087a1c0c18e479b8902091a208c74f0f35103e208846b081d1f2e04886d500551d9625f82ed0ec918d617786348f8700243e1467f888a19fa3e4c47702de05c401141a98352128a33fc4b909c906e60dc867e8333040c0cc47c58f821f123e3c63307851f1606082db02c21f0e003800b0a251f0616d80c102c2002211bc2370cb605ac0de82350eae067a0a1c00b000e00242884123824604840a181668f7b1ef43dfc0af002d1ef600b837b805e02a41bd47bb843e00bc05580b106f7012c1be430581de02b41d34089805602341bd808885ff018c0c4421185fe0c12107c211041e00ca3dcc33f0676025c15580328f6f0bb4177831c8d83130410586c08f6b06fc0b580ac81ff1d0407f80208f6712dc23b4561877e15841e1413182620022100c10b01fe10020ffc20103fe00ca3d8c4cd0f5f0834382c20b006518ae23684710c7e1034315814d057a10da225c46d08ce11c422584e505ae0f1a1b2c46d08ce0d9438247ad825207ba22cc481090a1602163c459058d02b622c80ac8ea311643a8474d88b21d32000c4590001110622c84408c971164325471188b21c42218c4590861002622c8008800f1164003400b88b2002a1a8c45906a1085622c8214869b11641a6402788b2009a014c459005118ee22c863a80671164019462b88b218aa3d5c45908a2001c005800900460f020ddc1bb062a128a3d4c383070a1452375c45900161baa3d3c4bf08151e9622c80ed0e120e9416280ac8f47187411485c48e9f11643a7442788b2109c20646ed88b2002c37647a1845208ac2e481fd0b7101162348473078601143cfc15f021904de209840b02b604da3cec40b08220e3c0ac8136875f03ec1d7444d889a13923c9c0b70f251e6e04b81f48f33110c2c244d5844613523cbc31b05f91e561aa867a8f27014c04f475788b2001c220410f838e07dc06c810e8dbf1164004800b000e145a319c15f08a3116436f42a3871a0a8a0d3c1a70c650f1622c80a300650f061e283c0889f113c020845085470a8c3ab466385b6198a3c8c44309a114a624785288ce30e2c338474b871e1d2a365c4bf0d951cde22287368dcb055c37240d185a2034239dc0d50e751c0e1c387028f1f1164004800700160c723c6c4590012001c005850a8e67014c399478b88b2001c00580090a61196e22c865a8dbf002436f478988aa10323c3c00d01d21a923c2c17908ed1e0e0b5849d00e607040cf478182d61a943b1800d0ea51dfe06f83a48e2f07ec38b40db81b604323bec3df091e12ba3bdc0d501e51de607b80dc8eef05ac3834775896e1a623b9c2e70d311dc606980f287970f2c31c4267887a0f5a068c26701a11516175847688b311642a2476f883619f234cc49d0d311db622a86aa8ed707242574767849a03640fb473985da11da0d6c1ad0ecd152e177809d09860cfa2a4c3db023300940db811888b31524241854a859b11d4175873885970b2c16684588ed310f43454767845218ca3b2c2b106751d8e0c5804d0d4904760d1811d03391d8604e81f486230c4410b475f84ca09f226bc22909ad1d7604e83428eb70244047804d01010f1623283c48eb3126c23b4757884609cc20582d904d91d562c785bb0d2616ca3a9c19f0e5a06723a5c4c1026a104a056c18b030e02b43a5475182da061c3a7c205040e00ca3a6c16f070a062c0c383a3074a02b4162874b829a00ca3a4c313042d1d1e1c283a68e8b0bbc1768508858f0b1c058803281670cec19e84c30166028404f4105820a0efa2a1c5430012001c00585088e870e0c1c285088a6f015c29b474188ea119c0cd819f017a01ea387c29b00350006000870e88830004220464b8002192a388c0010e211b7e00086de886300042184039800200e201bc001006d007e000801e8077000401d40218002008229fc0010a7d008e00080228a630004298435180020d42352c0010d4908560008214869b00041a6462d800218b2019c0010065109e00084268c570004315473f879e1c52159c2b905651cf6052809e8e7704f409b473580021cd239cc01703191cde1c38495078d1cd621c843f0a620c72392c4c1070e11243924733816e01ea398c3570cf51c9e087815f0e4d0bd61ab82f48e5f0cec16d840a8e5b0574087472b88fa146a394c28301f610fc1d8472782ae103238cc1610499000e001851484ab062c12a818c8a1f140c317851a800b121428b400388fe1412000c0050006000438c851508fa143a392c13308191c8e11281f9035619fa390c4ef0a2d1c7e090812502a6059a38ec165087e116a255c4ab06f91c6e24185168e33000c000800509de145c241850e8e2f0594293471585060eaa317c30f0c5d1c4e1df83c707ce09ea20fc41f00251c46212842300651aa614186a88e1f086410d80328e1b0a0c1d7c3d5075d04fe0f8813f03ed1c2e059837c8e1303b41d147078386066a382c44b09c91c0e1c4838b0a191c061cd839d05911106004800b003d0d6627c85bc806b00d41ac422d845a1102325c42d0c951bfe155804a8883110426846f382ea1bca37ec2610572) (ReplayFast.packedGroup 6 0x1ff2386c0fb0e191ff634f826100751fe60b5818a8f3316bc23d85b68b071e642c1428b80ee0a2c01147f3852e097c13d44f180a601ea12cc4dd09de096403c84dd09e20314119857f06ba1fca3fbc79b0a2d1f863f085148fe7002c00386eb0fc311ec123472d81f610a2278c259098601e406287e70686077c26684dc835f16f40d78594866f129423b425980f215fc06287e104b20cdc3f9824f04961cb429983fb06760d5427887f68fe701e42bf84790a66137c19e433780f215fc19b824f04961cb429983fb0fa51cb603c834308ce11d417682ef003e00843fc433780f211e4299833688f30da419d83fb85da0bbc01d43378fd2002c003879b0dbd09663f0841d05f201e406287ff01720cdc23c829b053e14cc16e846d066e118c17e84bb0172092c127846f07f6113c1db8259033e014c05987f28a67002c003853304f90fee23184bb0496093c23783e507f61cb43fe845d05b91ffe3f080790ffe0cf2400c35d00151ffe25d80c10496093c231846f06ba196c3fec7570ff309640cf47e18fc213743f587e100f203143f383430676137426f803d08f206843fc83e70926016c3fdc73d09991fe63f08079018a1f9c19d84df06aa1fde11187f4890f121c23e86008feb134c2c2425b809e096a3f9c05300f6096c04847e785da0bbc01c47c18bd61de62ec860f0a3217da23cc06504fe003c299441d85320afc13f421f805e00c410f42f9852e097c0324235846a11e4242858884830be413d42358c3e11fc2c540e1883a1f9c30140c5818a004407084c3046a0e141ce82410b0e002404d80c1067a1a7c155813504ee10341f083ef08a9161e0bc815d0a6b04bc06e4241847e0904004423581c205e426180c5002209f403c8065006208d406080090cb604bc29a858707fa137432f87c10ef11f9e30a84190c35161e0608009047e161a351c65f0b031a8c2c047cf8b4218bc2aa45858b0a18823e0c4c308e213340ef83428b0f088c3a587d106aa134c2c2c47b0c0914d6097817909860e2c1f580dd01ee197c26e423584661372070c011001a03842358471072609f403c802f0a6a0cea070c0c50b0a0a6414d80e1073a0fcc11a869f097e15ec3e080088af705840ac840c846b15ec11a80c10012196c0ac80dd08ea11bc1a180a5099a156e2ad84790906179a11ac33d0126002432d815901ba11d4237833a81c303142c28297002209f403c857f005e15ec00683c90012027c0b0833d0f4e0d542c387e10686119c33880e107fa0fe427c81a109de088c11a84d30ae6188c302860f0c2e172c30e81650f9d038626e84cd09e613d41ff80e10d4d1f463e886208fc312d426e4587801a027c1af833c89bb137430184870bd11616008806504ee0e141ce802f057215ee2bd857f818202e419ec33d08da0d022bdc0090cb615ec0ac846f01b915ee00680090cb6027c0ac834308ea037212dc0a3013d04ee2c385830afe161439f857a818b0314020803f00220f243f38385073a04ec15282af059e0b4c37d827705360f841fb83ef0fc2092c12d837c8fe30b9c24e82fc8fc3139c27687e10bc617942f085650bd21fc42de47e18fc211f4305856f0b8e184c30f87f182ca10ec22dc41b08b51f8630c84790c3504ee06287e7007e01043f8824f0fc20d7409d4215896a085426647e5841e06f40c3413b827600fc008800d0fca1fbc1a047e5807e0044006846d097e0cf4227809f005e09dc14b829905b904ee0ba839d070a010400886cb07c2042c13b80dd006204ea3f0c03f018a1f9c008800d07de09dc017809f0fca00fc006802f013e1f823f8c0c5007e004400683690fd21fbe04f802f01421fb613b829b05320df23f3c0c5007e01e4006801104fa00bc04f87e68fd7095c26647e989760da41a047e78fc21f961ae83408fc311b41ae833c8faf188c240860488b311643f0473588f21cd23e8c6130f22182a34cc3f907da0192062c35d018906ce0d984a2818b03143e883ef0d3211743eb47d186ba0044062807908ba1f423efc5d70fbe186a3f1c1cf030d1f7630885f10fba19da3f0c6030912162a3ecc60509121632129c38b0c79031612980c507e60d743ec47498e9217da3efc5f50c2a1cfc3064217842e183a3eec6090506174a3a4c5d90c1e1d242ac47cd82220372062c253018a004413e807900ca0afc14b83e706ba1f6a1d6c6230c2a0eb4306425386ba094c06287d905360a5c14c83e10f9a1f6e3a5844f05b91f6634c839d070a03140bc84c3002209dc3eb82b90e960d0422781eb076e037234cc39d070a05e4261804100220b9c34c847706760cfc24c82a503d609dc06e83f702211f361be825b0f99094e1ae80c50022019413e829b057e094c1be825b09f51f4e1ae833a8e6b11ec30145758bbe11ec2f340c582f2130c0208011047a0da412980c50aea0e141f9839d07be0fd408880dd04ee07ac15c83408aeb00441b48253018a09f403c8065057e1f4414d83e70e69137624084830bbd094e2618233054a1ec2119c4c30682077c26640c58fa60e741c28369046608f40bc84c30082088c26e84d908ee0b9c3eb829b05320f841fb827506fa044406280dd03ba04a401980a9031a094c242855b8c3e11f42f442538aea15e42c485870ab606c412947d7873a0e140bc84c3002209dc15c82bf06820b740f581690fab))) (q (q (ReplayFast.packedGroup 6 0x104c1578454825710ec33e40c580b20b0c0938393073a031425f857b032e1bec0954197897e00440cb86630182002a095c1dd018a12fc09383930af6016416182430656006c3d3841307c20fbc22a83fb0256137a121c0590e1e077406284bf024e0e4c2bd839d0586006c14b83e107de085c1a48243049e02f4108849f09c20572121c15d048613ea10bc3290f4e0b6c22a41dd818a049c1c9805903ba0ca427187a683bb031425f812707260164161819706960d2401981dd05de0cac209812b042d077625f857b02ba125c0ee84d909c1065e176819689c311dc29d8171006d125e24b8690832f12fc00782b1032d0316062836d00b1137e1a58032863311a40b781710a7d0316093805903ce003c1768261018a0d1425d84b50632137c1ef8223061b201c241830c89bf03141a28479896a156a198c18d030e070400b431983ce0bb41308059001e03141a284b50976049c1ee83ed0ea902c605780b103190c36306861b0caa188a17dc1bf0ff1079e093839d0726079c02c42598692156a10ac2150bcd091623f847d0af9090e0b587e48467037401c423186320c342a841e78692079a10ac48b0b11079e16186fb0ab50776276824483b70b6c00541b38e6a076a0cbc0c5068902e601f80b90d3e0d12093c05906921372062c0a70172027a02cc059097e049c1218393018a1bc4105820d03ba00cc15c8412818b016425f8243072615ec09380c50446079c0d980c105a6065c1388230832f06cc060812700b212fc12183930af6079c06282230fe2085416d800b032d06ce02c84bf04860e4c2bd839d024e03143b28635036608cc28d803b05561bec23e86ea83cf090c1c9812700b2096427184e1042a1aac19881e70d1109660938059097e03143b28635042d095e3a7818c8487049c02c822300f206cc10a84e30d1e1f1211ec3f907ce115210ac4bf0f4e103c23881eb068506ce25f833b067a11c40f58412832f001c118412780b212fc09383930af603140d980c10cc6002c0d083f30182001c0cb41b380b212fc09383930af603141e4876503420a6c14b83f704ea0fcc119823d0a36007c28a82110a22085c18686f1042a00040d9423d897e0bbc3688006846702e401b82ef067d085e38d851a83431fc40d08276824f0164062812683b71804240861e824f12fc03c857f024e076c1fd833b0cc60b6c3af80310f39076e03c84bf0a66002c1a1827d08e206860188136824f0584093879c80b3031412c839d0486016426181a1042e13340ef820b041a076c1018033057209d4139858b04660d0c010801f06aa137c233824d033e12b417d42318ca6144a10bc0c504b20e7402c81a104860e4c1e4821707da0f7c1fa83f30fe2162c11e823104ae0bb4005835d0621095e284850d00260404396831c8463130c0b98231092611dc17687b70a16145c289850d00260404221876e847b162c261823d08f2150c005878f0dda14343968012842f031412c839d00b206841218223042e095c1aa82d31002134c2894311898618d43fe833a8343130c020815902aa1f9c34f858b068600e40ef809704e60682169c00705a6162a17dc39305f61fc42c5851500760c441ee849b1009162e26182ef0eb90c46288850706220c7217dc4c30ee5095e26186350ffa0cec17682558e56145210bc35f047e130c12186350ffa11e40cbc00b01431cac37540598142016425a87ea80b3085c0508259073a03140cb805902ba090c12780410d3e1f9c0e5825705f5090630a85a30c1a1a4c2b8415d82ba17a4245858a82bb1214241857c80b3085c1218197049e010434f80c50fce028412c839d00b211a423182550685016606282590142085c0cb80590486093c020815d02c2090410b87558446200a17dc187031e11bc12d834284830e4c1f083c704be090413d82fb0cad0166121824f00821a7c3f3839d0726016419e846f04ab096c12a8234846f1d542af41978142090c12c839d046e119c23484630926065c3f782750fca08d23f7c7f10686096c3fc8234846f028427c80a10fde08dc11a480588a61e2a11bc35d046d1fbe050824304b20e74062880508ea0bb417787ef00052016050824304b20e741c980c500b211bc3f782348fe30ae4130827685170c0414587f08fdf1f940de82b90ff2096c19e421784b2031412183930fde136410b47ef85da0bbc3fe835f0fde0cf210bc4bb06be01620d0c14f006502860d0835501420964111880507da0f7c1f9835b100e085c26985d9061617da403c5eb0bca19542f0421789a6176410b85f6900b06841aa80a10446134c0ec48038fa21b1e23e86c6849705ac3b1819e8343090c050824b00821a7c06287e7067612d40d047ff8c2e106c30e40a186be02822a6c6a90a991fb62f185db0b9a178439f85e4848700fc34f857e8343118c23780a103420964062824b0082057434f833d04b6090c0078053012a067c256839d046a06340e0821f008e1fb2121c24b00821a7c19e825b08de0e7401c80b3013e09c413980a5031a08d41f6804b095507662f5847d0c41028606284bb0142076417682ef0fce00dc12241d9867e0cec05c869f00820912050c4bb04b20e741c980c50486125c02c847505da0bbc0108015003e1ff40cf833d04b6027c01780a5014209dc37d818d05360fdc04581d880b311dc19f833b00b2) (ReplayFast.packedGroup 6 0x27e02d84c30cbe027c26e41e981360dac0f440bf8716130c01f803d013602fc22981f701b20f1a0e2c4ed0389090e0048107089908c63a582548177026c118409f80b6016405d8393073a090c1f683df07e61bec15f809e86cb079409781e90fd20d9204fc1fd0b16130c32f84e90796027c13c847f0a4e128a04fc4c3013e05a4274844f052e07f42c5816d08ce11fc25184bb0a4f125411487a10a03120c2de44bb8c9a070c05b83b28947136423f44958b2a120c2d1447f8c46120c2f5447b8fce04e2095c6230c1e18742b985cb0c2e1ffc095446385ce0e741c987f302a9113629a800882ab119c081815510090d961b58008838b12542c584c306be0d941a081c509ca113404d843900121bb436f878d0a1a1dbc00943cb89861d2c01d83698f4e056c22a424380b6130c32f855a817705b426182b900f21d3c1ce81ef0d06090c04e83c5025a04a43fe405b80b613bc05d42fb816e01ea14fc60d0c06186c2b885a3087e0f2a11fc1db0ea502ee26e80bb09de016a112c1270ca908562e1859d0c0e147c2b541bf897e056c0988684818b16ec30786870ae502ee02d839d07261bec0ae80bb08de0e7427c821f095a061a05dc3f30fe2006c1ce84f9005e087c0ae80c501fe063417780ba835f05ac0e187f908ee035c29541a182ca18a207fc18d030e074400b40c588ea0d0c37a869480b7096402d409988ea0c6202dc05b018a089404c855b096a133427a83e307ba07e41b480ff08fa16aa07fc0ff08fa16f42f285650303089c0dc40ff88fa17aa062c2250132156c07f80c482eb1a2c2e340c58c4213d4062414f88fe15dc2bc85830d15047632c833a81ff089404c805b0ab612d4266821500b213cc27a8401089e0e743f88277057e1a9c04f8169052e03fc23e85ab029e201a07fc16b05f606fc05d846705de060408e806f01fd027e173835b0675026602d855b096a133410a839300b205d41ee83e3013e15bc30c84f5096a13340fc85c702ca16dc04c85270b41027e0ba805b0ab612d42668215072601641e484b509ea1b2c3f882770342026404f802f057e00341b0823f061211f40d784a282eb016c112855b096a133410a839302ea0fc414f445f887e1a2a18ac501062a133a0bac4b5099a08541c981750801085613a8001048a0852220c6c30f010da62db86130c4218643b485c6817f119c23186f4816f02fc05b833c84630d8419e41758fe2117a098c4bf055e1cba07ac1310461026624d86cb097e1fc40d0809f082605d407a8099017e0d0218ac6e30b890c3e0b581bf030d0a7e25f87f104ee0684205841302b600bc0068611007e1152119c4bf055e1f4a118c6ab0c6608cc22a422589ce156a10ec4bb067e0d0c1b4869e833311d423381a308a2066401041e9897613942a9834083af06cc2f985e7061e15520d9c2310bb60c542a7419988ea119c08381a282ab11d433c87e6813f1fc40d0815b0011016e0d984b5051e016c177827d00ca107403c802f0536189404f414f829e165204fc05b04fa00c4017807905de11c40d9828f096a027c20584130c2204da04fc1b3096a016c03c828f05de09f4017809f06820d54032829f05360be4266847508ce07a402c835f06e613d41ae86a702aa0ffc0cc8181837e0eca0aac2e706aa0bbc23a846708e2040c40286330fce19e422081810eb6075a081c78b0ce214c202dc1b3051e12d402d86f50dfa0a6c14c83610e16192202dc05b03660a3c25a81e900b209f4032807902aa00bc018829b053e0cec1a180bb07fe1a5404f879306aa0d741ad800d026e119408183730116075e0eb85f30f9e179a0edc04d003d075e243847b0bbd053e11285bc80b706cc14784b503d201640a7835f06ba0d6c34f8343017609f429981d7005e00c41ff805b013d06662c287f50b3208ac3cc405b8f26133402d84f5093e08740df819883af09f4032802f00620a6c14f83eb0d2a027c3c9800d099a076c27a8373043a022c0eb852a8b33166423d85a08c4b0d8411f4611897e027c09882db0681056e205815b082513c600386df00121e6a0abc157038b125433f4157870e1b2c1b584db0e6e125435581570f1505561c386cb097e0a3c13e80790062104c37a8131026d040e0aa81030336068c0e284f08be312042cc457d892e133a2a9c2d50d3d15461ae80088a6f0d7c19d4099816e02640d180d9006d02ee19d80bb0685096e12d818c888311d423381a30336070429b43b3833a066c00f81070ead08fe1a0870b013d07a627981b283cf08ac2ca40bb8176096a0edc49b08ee0ecc0d1414f896a053a0aac007088211440d1414f80f20cea093c5b9044e1722062c5b70b8e089c3e840598792088c02c82c3018a130c0aa81e705da098413281db0172049c1ce827107da0f7c11f84df029e002c1ae834503d211dc24883ef89b20fba271c6090ba617c42cf86a90aa513662688497892e10fc21e8606892f18242218610829f053c3a7820b02b90a5e1ae82dc847f0bb4261823f091a0a5a1f7c60f0bb218742fb87150c2d09e60b9849308ed07ae1f683f904f1055612c8058829f05640aa814e83b7099413082ed0986104c2bd862503d60d1406081da8653126417e423f847e0da40054297868a07a423b425782e61d62127c12d082502e606080b8848705b412b41dd898615ec09681978d56)) (q (ReplayFast.packedGroup 6 0x107401f839d013e0572098c4b5099a0d0c37a833703c61cf2067c05b09d2033c001826104ca001402d84dd04e20d6c1aa83df01e90426249877681fb0d741b0800a81ef05b423b40f58afa1f0200cc0190f81001625f8004819f13dc02d409f8e7a096a02dc00304c20bb4007805b0ab612d41a186f50ff501e62f385190be5016e2ad8003098609841768343012e016c351406589e6156a02dc2730e0a133200cc4d3003219ec1b540598b4208a42e340198b86199c2ce400585da1bd4098815b0015000e001801900b6130c04f806500b2001419d833f062206a4149869f03ca094c1058149008211641c983f500f1001600184ef00b60164261801900ca1b6c1a181e3012e000c04f8005091a033c13e803109d60882067c39308ed001602d84c30032000c02c80650db60d0c0f1809f000a094c1aa80cf01ea15f43eb40f587260cda03cc2790f990166032801900b6130c04f8059099a01e418881a902f21eb203cc4c30db61bd4002817901ed001636d858b000a1412032c0030032016c261805900ca01e431a833b067e1ee407e8293013607940a480f5091a1394203833681eb0ae40f582af00b6055c1c7810901e9055e15c81eb055e00e40ab86ab07261fda03cc00309de019402c805b03ae07a40ea807903d3016c001801907260fcc0f440cf8d32000a032c0030032016c2618059043a019426680cf0c6a0cec3dc8039007604b432884e902af115411e83df0df9033e00184e900b2016c261821d019e055c0eac58b0fed055e261833503e205ec3fb40cf80ca000c00c839307be0fcc3f881be80cb016c26184cd00060fb406740038406016402d806502ae075c0ea8019013e000a0ebc4c30e960cd40e2400383ae000c118c47309860cd434b41d780f2075a10ec1790d61080e02d84c3013e133411a41d580ca006404f805b0726080c0eb82b903a907860bd81e100721db2101c6f1046907a63f881d789860d0c0f2841283ab1ebc11a41c582f20a3a0abc065013e03f411a4065813e01942c040f783de04bc2a8406580b6130c00c839301ee05e423b839d00ca027c0ab8235099a082c0d4835d06b60d84121849e8353130c19d833f0572025c019415780b6130c00c80f7013e016429b821d012e130c0bc82b9006604a40f7820b046903de00c805b013e0c4436d80038b16000a032c05b0986016403286cb0e4a03dc0bc81350012026c0fb40f780ca0e1c00c805b0986027c02c80f702ae0e1c23483b5099a1b04205820d057200ca0abc0030986055207ec01900b6130c07e87b881ef03dc067415582f611da07bc065070e006402d805901ee05e421883b50d1103de00c806500b61c94261838704ae0f841f1802b0d96027c25d86f10406082c0ea87b906aa0dbc1b9835b06c20b4c2a181430eb6143a05fc2d705b60f1a032c0bf0032016c261809f04fa019403c803107d6162c37a833b01ee1f841ae811b82f204261c5844d0212002207ec20b099902fe1f083e30056016c26180190726095c1ee839d013e09dc3f8802f0b160d0c19d806706aa0d7c05f847709320ee411a84cd06de13d41b981e503aa024406e85030a3614443178508817f11a40bc83ba80330064277815705de03f400c80bf00ca0fe43fb827d0062027c1fe80f7005e0be403c841d00b6016405d811b02a9055e274801881fb006405f82ef05ce11d4233847100b601641e483f507e61fc407e874b0f4e0084283801f0f6e1444080843903460a0c34d874481fb006427780fc823f183c2ec85f70b4a1aa42ac40fd88e200641ce86fb057e00c401782e7017e0fcc0b487f107da016c04f8059079203f4274844f023d055623a8471098607c435c83330fb6113208fc47508e2130c05d8297089a1ae408dc4f9044103f617782e70a0e1edc28880130e2a143205fc3df07ce019200cc15509e6016c2618155099a02fc12a807905de11c400c87a708260f2c26d8364803302fc12a83ff00b60be403c841d05de027c02c87e102ae113c05d829701fa002400c811f0236058a0abc4e702ab0954067c09f08b102fe12a827d00620be403c841d00ca0bbc02d84c3013e0f941f580f7017e133406781550e96000a0aac0bb05de119c23883bb02aa0d7416e40cf84fa00c404f806507d603dc17c807905de016c02c815703d214142448246817f095413e8031013e01941f580f707ca0a6c17c8079083a0bbc02d8059038a08c4177847508ce11c41dd80bf02aa033c30084890b11033e173847508ce0f241ae829706fa0edc27d825d019e066c0eb81a8877700e401d80371009071612a806507d60f9403c805b00b20f240e2436b8f46167a1a0c5c10452166a12ac09f06d6095411a42dd877611d423884c306820b740f287d4877711d423884c3076e0b6c06e836583ca0d020f4c47508ce11c426181e906ca1ae4225844c84ab0bbc12a805b098613341f08277057e1fc41ee839d05de11d423880590e960d9405d846306ba0d040f280dd07760edc14b436588ea119c23884c306ca07dc06e8333076e13921b5c09f046a13b413b82bf05ce05a43f8839d05de11c402d84f309ce02ec20083cb089e0a5c07e85150a0e0dac3db40fd88ea11c407e44ed80b6130c13a87b10977027c11a428f826a07da04fc09f051e006c1f9825886d7004c28884ff0a1903f600480fd0899) (ReplayFast.packedGroup 6 0xe4c01a82e700aa000c0ff83f5069e0f2405380a902621872054c491092e13e43cb8281041a0eac10a85b2814f000c01a849103fe0fd41f9834f038605ac36c834d0f0e03bc3a980770db205ac0e182e7092213e418d828b0f761ef40c4403580aa000c0ff83f3069e1f7c02a800303fe0fd41f98079069e0f24193803508fe0cd411b849706de07a439f84f9042900d601a861d0bee176439f8616806b05ac2498497006a174426882230dc21c1a01ac7dd092e070c24980a7015216b426784d1045a0b2c117803481530a0c05483ab0b6502a6141868b015201a439f85e306160bda054c07f09f2170a053c16b082e106c0cb85e30bde03a4141830b013f1a743a9407f843a191202ac00303fe0fcc03c834f013e01fc1c084bf09220b9c0d880a709c211dc18f87c900aa033a03fc003069e07fc04f83f300f201fc12e87110152047c00183f3013e01fc03c825d0e2202a4271843f084a080c3b28381097e03c42d486270b2503c61f980a901e20cc42d640f1887e0fcc054868b0c4e164407881cb019b05bc3c340a983a20c8c03180cd0f95025624181e7100d01fe001809f070212fc1fa83f3005601e423384690952129c0538065031e0e9c0748137055e0aac16e8033007a00e40548061012a1d6c03f805c84bb0e0425f83a704ba03bc0748137055e0b743f3868d00710b7622a82dc813f0e0425f83f500f2124c0e1816b0d22063c17782ed074e027c0748395803e19121a6c49103860d320ffc00303fe13a41a78623000613e414d439389d2000a0ffc003090213a41a785ff0006181427c843f03fe16ba1b7c56d0c72167a0edc49303b50dae1a5806686270c2c189854e86cb034c01041db838614ec0b581af08ee1d4c1c681da869f13dc001434d8db21e020f3c1e70b550d06248831b03630b9c32b81b105f90cd62b185d10d26164a198c54d0b1d0aee266864b0736028c0c641498292029401940038ab6139c00140938e22100c1a580930679014e029866f068a0aec19f431988e60e540c342dd87020b74355430d855e148a183c0b5017a023a182c0070012107c12342f985760d1216ec73b074d0b4e09682c884db11c404e840904d90b26355847303ed0b0e096826c857f04d406e429b844a186a054c0a901560622142c469050a0c6214cc4810bd10a4e07980d701aa09c2147c15903e107fe34585be83b307fc0ec427d85561d2a138c4bf04ca0aac209426582da1044019425b897e11c4195824e84ab0e3c0bc8430847b05ec11e423f82da1d3c0ec41eb800e1bb2000c0010999076625f81f103de025c0968032829f0d1c164413d827a1dea001c05b08f2000a032c0310609000e0ec855b00ca000c0a7860b0c3206f621f84f502ea16da0a7c0790ab6053c2108381074e000c2108271048a0524210838101d200041558136829f156c27a814f000616dc032849702e9053e0f5855b029e08fc0b581bd0426061c1cd80ef069a133211fc00300ca125c23e822b8b561a2c2de414f8006156c27a814e83d7019424b80030ab613d40f5420d8b6a189c2cf41eb849207aa105c03f06c21a82001c55b0006192c106834f012e019421084d90afa0d5411186bd0c91029e1c082b104b61d941a280a70e2100d62a3852f0069065e0b583a7031611941c18385047d063e1cd84230159041e031818e813f1c9c04f8107032d06c6068833b068a0d2c3c94163845606c431841418f6e1a3418e40f18e8a1a34284409f81b21c9a03cc399013d016626984cf06d610fc1a04049828207ba002c0590c41000e001855b00920e041d3826500f20974002834d0de2083401982ab0b160f2a002c3810292077400286f080f30e041f8845d0a421aaa024c04900f21882024c0650ab6012403c86190c261ea41a487950c6901e62ad83490cbe0912024c55b00060e9c13e860b00920fdc07180eb0baa0d34266820d0066095428a863506aa0d6c03c404984fa184c305855b00060e9c032844f079210042b782650a420d2426684f5041a082c024803301e21a4c17180d30b420b24152816304ff08ec11c800884ab0bb412a82a706e21c0213ec55b00060e9c132824484e30d24266416382f207dc0b1809b001109b60bd876084cb197c077834c84bb0bb412dc2b104da1e9c16c836884b31d2c09a80dd055e1aac0af845483e705b404e81f30c69095e1768255867e0cec04b82a70065090e101833a847b027431a813f040508d600183a6843b03e42144203868e137a058c0b1066107ce1a282bb0e9e04e634181f502b204e20ebc1490441055e1c18385003d000e00182c3013e055c0eb412785da002c04d8344813f000c1a484dd00060d2404f40cf89220c1a04fc1d709d2075c00182c3019e027c27c830d08fe049c24185bd044e16aa0f5c5b30b7616c42d386730b1d07a62b385ed0c72165a0f2c4c308ea0cb409f409f89860e741c9809f00060b0c0eb83f30df61fc400782ed068a029c0f1834902b9078e3a7816d01fd0786248879683af096400141a98aca03ec2ca40058986093c096832f055e001409f81e103e5055e1ef83e704fd04c630785730c2e1cb42d240cf87da0fe413f40b382d60cc204fc36d0005016e2438574800b05e409481f68007000c007801105da0984132805b000a04c406784f7067611bc188833d016612ac14c82bf0096)))) (q (q (q (ReplayFast.packedGroup 6 0x4fc0fb87f1025e03540048747054a10d200fc2ed02d211d42a584c30096025c19c801f00f60a5c16f803304ee04a407381ef029a1d1a03dc475076606640e48732803f0bb41fd801e809711d42a584c3067a04fc0fb847b025e035406c8009021e087c0d182cf00f6021c25540478a9602e4261819f008e09e41c180ea808f02e4261819f06220cfc04b833b0a96019c04080eb07060ab4153825708ee012c051816d07ea12ac35d802b008e0c8c256808c81d714342838013063a144428980c385060f3c33b40b989860e0405c834b04061c4412d824f025a07740cf82af065e0ac416482c70072115205cc3810a961d9406180b9012e0ce438883ca8173030c23a81ab0eca09dc2a5838100ce13bc19e82af018e03ac12680b90fcd03ae1c084c3038a08fc09f81f7080a18b2063c4750986031c13f82390682146c064c48b0a81031e0e2801f803e0662061c7650a960e042618233067e0a2c0cf868903da109401c878880cf13bc261809b00ce1194233833f068a080c3f884a509ba028e1d2814b0741019e277806709b901f605a803f0afe1bfc1be406789de01bc03380a3018e01f411184d9023d01f604d84c3058e01f4061837701760cfc10587f1054e11d415e803703ee03543a340c789de02bc05c803705de05ec34440b984b2057205bc0af01360b1c0e28036815f00f401f8126814713bc0378067015e028c08f84970d9a13bc037809b09860b1c15f807d0186031c05b847505da07dc09f8037040600cc06a80bb057a1afa05bc4c306f20cfa051c09b007e130c1fa80a306f20d1c101851d01d601f410f80c3068a02e415a83830749028e04d84c301760cfc10587f108e2028a057c03f007a115404d84c30356042406380b50e220b4c0194067807e0c8c0648109037e00ac05b8307017a074404580af00ce152c1a3851c816f0c8c0df80c90136130c16380c3057e074c23a813f040602dc1be82b70415074e19181bf0056130c19f834508ee067c1a587f102da019c36b84ad012106fe0e986d4821300fc01e84550136130c1c081ab00960df41a582030e2204b40ee82c880df026c01e84c302e608ec08781f7027e0b1c0f8806f0406095c17d8037064a03641058109005e08820d7c0fb0759015602a85b8833f0e143c24185851e07d206bc34d081d005e1738491098605b423b81bf038600d43c080d7033e0e0c0d7813d002e06121d4c383070a146a120c60d0ae2175c1ea8240872b05e437b40c583a203121c9c3f5039e044a1bdc6450cb61932091c45102450dbe0d886090ad20f6c2e74369847208ec159436785ce0bf4068833a86bf053411041bf82e6124436c807303921bbc1b3827f0ea5067e00f8021033d06ae1af838108460aac0df83fb03550d7e211827c869f03b43f140a78ae6029c1eb4217842e183a0c2c18503e909b604e8471098609b41a6834480eb08ec03a864c853f0a7c311434d85561d3a1a0c4930df20cc40108394857f0e141c187430026143408082c30639060e017818283e70e8c1d282c503c6060e016843482830bbc17680130a1a1d1408082c3028104e61c0816d01d20afa02ec16d098607cc04e853d0272060c02e42a38e9e130c01980970271085e30e86170b4a0b0c2b9406383a2018a0dfc3810986108c155815b035606fc10b82a3068a02741e5433587ea073c3d2406382da1d3c3a8818901de018c0194259870205b4074813504b2109421182648347124c0b9819a824f0ac4093410f892605cc0ce810f03450cc61c68738864b0ac409a8036862b17c42d1430589f2000c1af8355062a0c142d8431589de0c94001835509ee0c52193c3f50e110c96001835f08fd0c36190852482a713bc26e4121890216fa089c0ed012a04940908153022501562e480550ae10c162dd84f70cba16d216ec00700160b7217bc0070016002428342dd8012146a165c43b0bc506be24981ae80ef0b9c03b4035801a00d212bc4c304ad0b1e261823c85870f4439640a788ae029a0d5c4bf06d105de0d58116806b05dc01a40b182d602c209cc16d02710ace00584f0853704d431540af815e0dea14cc00b0609024e1b08092824f130c093428b89821ee2022c01100890a1625f830c8503130416140a78752029a127c4c1049d0996261826484cf12cc21341c589820712130c4b70cbd097613082b2846f0534163422f88421b9a106c38108420e8410683a2800713bc001422d8bee183c30b861d0e7e176210fc47105da1902062c4910cd1019635b85da8007000c26e806509220b9c3cb831b09d213e414084af09ee05740e181cf018a12fc1c08341050a11da062c0c5092e09242d885b50b1e157c07d83d1076106c60d883d5079e15b20d8c5d307a2158a051c2bd07410256074874c80cb13e40d884dd0006057427b80950926070c0b5821d00ee12bc051832106ea0cf419f87f108d612fc03286b30741025627484f7012a11fa10ec49306461daa10ac0e90c8108363f881ff82b61cec20941e983a20c920d8c60d09d2188c27b829a832f074425741498532177a051c0170312062c10f814880ef05ac17782ed0e820d943524017809e028c00b403580ee1d4a001c03509de000a098c41904cd00d601a860d01e3120c2f04035806a0572067c61b087e188a054c3850a71029e24b843b0c2d015628f85a2806b) (ReplayFast.packedGroup 6 0x40a00cc003002e007c01082e707ce0f7c1f4804b04fe04d40bc8011001a130c04d81f5053610e41db801901ba021c1028292804305e42618252803f000c00b804b026a05e4261848f0042007404d81f500a610e4013801f010e09f43a7401f8446023a00cc0b5017a088c00180190056007c191807d06d6022a00fc4d1003d009e001848f0096007405a82e700220034013809306421d2c1d183a10656034c1be82950785014e09a81790986123c025801d013607d405a82e7002218fc1de83bf05360cac13d80d30cda0c8414a837c809702dc0294021814e005e2778003091e00841e483e907be005c17682ef0a62004c28b851308721b3417682ef006e040412387e708ea068428581d90062016407981fc802f000c01083df09de130c247801700f2019c02580b9015e112402c40b98a960a0400382370e4902be29882b10a59012e26180af006e05ec19b402189de000c2478077002e01e405c84c3003a0b1c0258021084a0ac400584490a5902e6001848f00ee130c0578155006d01ee261809d00f6152a040c2af0101029e0bc84c304a6000a040c4470c7d01ee17c851c80ef0bb41778020803b007432d863b077d01be0b084528043008401183c280cf05b431e404b858e02dc392800b0012008c025405d87860ef40af845280a70954224800880971f1c0814049887a178a00ec3c30c660ef200cc3e9091e09ec00e8018808f0f7c1bf848f03e603a41dd402786fe09ec0138640805f0efc16c83c2804f0d941e1401984f600841e1400389d2000a00bc031068e0a2a001c4f900320d6c00184c309220b9c18d830103c213bc27b80a302da11dc1348027050e191c00b802f062a0a7c0248047042d0126261816d08ee14ec13687f6805f130c23b868900a60afa013c35b000605b426182e703c20c6c248836701a20d1c1a58203068a1d3c04e80ff01ca008a00cc30509f213dc05180b900de0064111802709b2085a013c4ef005e009c024874f086e00b414080668093130c1a382ab0176162c38c824d0c7e05643fb838d0829009e017816d0986009c1c7838d0fee0274136835d06c20acc38c815901ae0612017c3810356009c212820304ca04cc20280bb0499009e261857b03ba030c138824d04060bbc19280ba803302e405180190102082426e401980de02e405184c300320c841f984ef00ee0174232804b00920b8c13a82a1004e00bc10b404982da1d3c024843480970e8c1d080e901de09d4151402f892e0174233846507e6130c031802f068e09d4025811c80bb0fcc0b684c303d20c3403d800d05de027409f805c80f713bc0b684c3057e11dc0a080e903e501de0d5823e80df02e40518019064213bc24981c300de149403d822306d20b8403b80e109b2183c30e85cb014e1812041c6230c06186c2e485710262185203bc35d0386124c0b684c303b60cc4157847105de01dc1fd83cb026a021c0c381f50312034c196864501060df203dc49300320c840e184af0a4a13bc0b6819b033a02043a78205068e0b8c3b88763031601b404184ab06ba0acc1d9807b04de0a9c1c8814e8187130c2bd81dd049a080c1b0828a8173028c0b680190642191c232833502a5028e277815c811f13443ec407b807a01040b98493098604cc19881f7013a01ec1ca803880df0d84037408d83060d7a00cc4f70031021e3a781df046e0af419e408182da130c34181ef012e027409e80fe80cf052c0f1405981920b7200fc5f70b4a02042c64019860a13e400c836d003d00660338019003e0d54277814900b21de2033c01f06aa03d40b984930032007c1ae84c3066213bc1b4806704620e3c0ea4019803e0d5400c849300b21f02040c1a70ab10066277801f06c20d5400c8081010e15f43a44087835605740b68259047e1a243f3824c8103007c040835501e902061c080668033007c1aa8323010206fc015801906460d841ae84c303920dcc047806d02ae1d5c13c82390de61f9a040c4ef0356018c0ae4067803e0d841ae84c302e609e437c83310666031a025c0a307420af4019401f89f213bc26e801f0926119c232806709de130c0258081001e027411e854b068a09341a38041056902062778067003e1194233849300960234040801108ca03a4252864081030204043408d89de007c249806708ca119c02580b9011a03aa05cc3470696080c0ae80ef03c5023623384650622095c25280a2810f17d430686230c36175c06186148097130c025824d0af6109403cc2030515012e0d5823f02b9011e26c82290241007e27784dd003e088c05c84d90459007e00f8203017213bc26182c703ca067c075838308ee05b40ae401f8172019c2a5804708e2007c111804b00f209342c380e306de0fba03cc4ef0a96088c02582ed02d211d4238844f04fe01e404b8339052e0b7c13b803301460f241fa84d902550206242813a80f3152c27784c3067a1fc416782a500f200b409480e703ea1bec0f1835e80f300cc21a83a1074e12ac06a80ab03e9012e17687b70a1a1e44289401f808e0bb40b484750a9602e4227806709de130c00f80eb0096025c19c807903de04a4097803300120b7c14b407985da11c403c822103ae0d7c01886fa80f311d4238833501d20dbc10f80790e8e105c09582410a0203c41b780810452128a040c59f0e3a1572025c4c3067a)) (q (ReplayFast.packedGroup 6 0x16f42f4801d80a6165427b801c807f13bc26e85e902ba00540e880630b560114042803f030d011619181d108d205ac27c86d50b2a13dc2de8565003b1c5c2f240198b9a13bc26e838102ba153c01484f70bca0074234816b01020f7c02281cf064e03b427c8019024a10940b3404589de13741ef815d02de05c401b816b07021594022808704be1dfa040c5950bca173426e815d0bc20e4c0d881a90aca00940bb8358803b13bc26e815d069e0074247806e80fb037c08c401d810213dc2f285cd09de057426e834f0aca0f6c2a78015010e037c03e801d04ed021e1ed84f9023216f203ec4ef02ba13741a785650702061c1d383a50396105c1ef85bd0d6a19f200ec01109ee17942e684ef02ba13741a7856507b6153c012838104be098c23b801d030e070c0e585950b7a05dc0d485e107be016200ec4bf0bba1fc427784dd02ba0e7c1ce801d00b206d4029843906361b142ed401d897e17742e684ef02ba178400e837100fa07842ed408583a20bfa041c3f502261b541d2829d005101d634585aa802b13bc00a4057802209ac09b401589ba108c1c0801504ea0fcc1d0401589ba00540ae838108460c9c03780570da60fb42f283a704e6173403a808189d217aa03ac5e10aca0f540ae843f09fa176c27c831b0b7a0264268815d044608a424a81c3088101be2e685650bc2124424980810bb5015e26e815d01d217341c08423064e159400a85e100de0fb42f28075087210fc2f584b90e4e102c154803702e211dc03c80570bb61914040c283075e165203ac4dd00de0fb42f280150bc201d425c84c10bd616ac27c845f0b7901d626e815d01d200542f0838108460c9c2b285cd07aa0204154803702e201d423b408181d217841c083270aca0f540ff80f700eb01e403a406f89ba057400a8381084617341d082c1057201bc00ec5e10b9a000c2ee84b9098217ac2d5801d00fa176c18d84af0cc2072c124407d85060d5c03e82f2803b12e42f584c1087210fc207801d0bc901f61848197062501be0ae84dd01d2108c1c083a104e600dc15c80150bc20c9c2b283d50c6e07fc037843900eb13f42ed4015870e123c277815d09ba108c1ef832707420e8c2b28275057209cc074803700fa18dc0ff815b00de111c003856100ea005203ec4f70bca17a425c84bf098217ac2ee85ab09f216f40fd8165044e020403e877c81030694128407d8636193c2ed407b88da11c420682d5082501e617582e9006d01de1c280dd02220f7c3be83a303a2192c1af406f82f61512033c09502d61fe401d8753010a1d8a01dc37f0cda0e8c16280ac80270e1c22280130e6d00e62348186806f00dc01d8039000d01960e086ee804710ac332401581a60432009c6e50829002e16585e480130e6c08340078012002c00380a10012001c005872109d21f0c27c878d0eae019c2a0837b0a8608a40048007001613dc0098023098e0054037806500b219543c7406580de1d5c033854106f6150c263801503d613a43e1806502860024003800b09ee004c1e483df07e61e3c39482f680df131c159401580ce150427c84f7001600240038015039e048c1fa87f680cf001c004800b0916146a032c31b0012002c00380230eae08441b1806509f21e32032c00b0922001c004853f0f8613dc009870300461d5c108835500ca142426a819880cb0024003800b09ee004c3e184910e06008c3ab821106aa135a02ec3570ccd00b6016812d04cd0166247837f036a1e7c1e1405389261982025c493038e1b52023c3570cb901062ca85db0bd6019417a85dc807f03bc019403d88ea0ba41b28186805f00cc3258432804f03bc1d1402187c61c2200fc421046a08ba00ec46102a21cea00cc4490209005e0e88528801b13a4001800d06fe054a006c4f909ee13bc00b800d0986000c247801908ea0bb41738333003e007401e80c103ee071406c84530e2500762478009025e07dc00e816107ce09ec338401f8032005c0068003091e1f9c03b83c907d20f7c1b080fd000e1e343c586df03d6004c21c82990cf9006600184c3003d005e00684c30006123c02080bf05ae0b6c1de83e90032005c3d9827901b50066020803f098611d41fd833302161d9a00bc003001a0b6c16b81b509b9003627b84f9000600341c3837f09de03841c5838908e2123c00b807b007200dc00985130a16114c38187ab07920fa433e81ea802f13bc001800d070e0dfc1c5838908e2130c01f80410076027411e854b068a088c12682d505a200641e483e9002d006624783c1032a0dd4257400d89ee13e400640178106005c2408018802f0384268861d0b9619f42b9400d800613bc013804b0022003400180170042010401f84ef0986123c017810b01a6093435c84dd008e02341d1404980921792025c4ef0006130c00b83fb003d00862618081055e111c14283fb0485005e27b84f90006005c2778026802f00840bc80170986000c247804b00a6046c01e809b08a607d406c83be80a705e406980d5077e01bc0f7404b8096000c24782e70042004400b805d04f613bc26e8321002200342778003008e02341d183a101ce075c14a820301560df2025c0a7004313bc0018021004f0f7c26e402189de000c24784c300ee007e033815c803317f430240178006123c00b800d0022007c1f3802105ce09ec00c80090892) (ReplayFast.packedGroup 6 0x13e400084ef0906001c06280290016115c01280090ae100961bf81cf01da0084092814700450026000848309de13e42e48007018a155c2eb800b07b604541bf80110012070c02c828d00fa1902004c31b0d5d001e27780010906175c003800909f21244000848309de0fd42b883df0c1a0f242e480138002120c2ab81b7004a002c08c811701be03e407d80130929002600084ef0906175c0038557062e0fd42b883df0c1a17d43868283092a124c0e1816b019a027a003c001090613bc1ef860d0bae001c2fa830b0506000424180030bf61b3c019400787ea00ac1ef84ef0002120c1e48007001200c424a84f907020c7c24881d107ea15c41ef860d0b92147c2dc816d040e1304344818f00f203a409a813900ee057c2064031863e12440e883f507be05ac34080730f0601940c7875301b20c1c32d837300f60c02004c001090618340058615001200c2019c4e908fd001e24881d10002120c27783f50ae20f7c30683c900160c64003816d030e03a403c80f70d1212f430a8009035e1252004c07300fd001e0e8831909220fd427783df0006001c0048031006a1e0c01e86908063000424186150ae2183400582c30929002627484c4800f074418c831f09220f7c2778001090618340058007001200c425c847f09f20892004c0090e2100c618f849103a20fd401583df0c1a0e9c07780e903fe01e419b8691013205fc15480910066032c02a400786320e641ce87f1030e11d4237816f0132056c12f830305fa01c43318006804703b438f401180220e1410a401d86fe03b4010864b0996041a00dc2f10151002e000848308fa002c30c84ef0c35003e259820c801713cc000848308fa13dc30f400180161b1c01f800b048a00040b5816d001e17840f386c900160914000816b0b2a05b42d58473001e1784250805b0d8e008c0b185648003002c36384e7001e002c2f086c7048a17ac00e80010412084c11540018bd6000400584a100b61b1c122801b09ea16f4020830f0aca00c4215803a8063002c12280010d8e006c27a85bd008206340c381c10a9e003c2f0801d0bd60f2427985e500621efc028804d007207040d2849d03660f32018c00b0d8e00c412240418bd6002c12286c7001e178400e84a100b60e6c07780448037002c363800f0bc200742f584f5003500762f5843f09e6179200dc5950cd616f2000c00f0bc2002c250805b0d8e091400d85bd00021084215842d0bc6139c2f5803b0aca03b43da80408003002c36384f30016003c2f082450942016c00087090aca1b1c013801b0b7a179402485eb087e007425b8074803b17ac2de800b0d8e09141a88261099a00742d540498016139c363400180161b1c000801b007e002c250805b0702178c2de800f0bc21b1c1228443008b0d44018c26100e9000600584a100b60e042f183a908e211ac232801b0b7a003c2f086c7048a00c407782190002063402f804d0a9e139c2f5803907a6159418780418ce6165201cc36d06ea0c040dd85da802b05c4030818c801f00542f2800b0942016c363824500720f8c2b2800f03f2082410985ab0b7a139c0c085ea801f002c00a86c7001e12c425984b70bd601242d5868b0b7a006e00584f50d8d003e00584a100b600e41f1856507c200541bf86c7048a13d42de84e70bd600ec266834906a20d4c1b683750bba03bc1d3801b001e098c12f80b3065201742ca403980161b1c01c856509ce002c12286c70942016c1bf802109ea16f421680ed0f6a165400a84210bd60124335403980161b1c12284a100b60dfc0138351007213d42de4027885e009a01cc01500161b1c01c803b007f139c2f5403b80161b1c250805b0842105c2f283d9009219f201cc0150bca002c250805b0d8e091427382610bd616ac113801d0de21ba42f1401d844e179400581f90371005600584f30d8d002e2f38045001617ac27485e68027070c125400d83a20c8c3be400b8d5a16f42f380130bc610f4005868b0cf613442d58229001a16542ee83570bb60c6c277815d09ba0f7c029400b8bce13e42f380150aca13dc2f285bd02ca13bc2f080150aca13dc2f283d10026002c2f1845b0bd100560a980030bba178400a804b09ee1794274831b0bd6011c2ed401581460fd40e78113002a006600c846508d20cd200cc1cf061900561fa802909ee03143f68013802a13bc0ae84dd070200643a7801d007200ec0e78327066a03b41fa87b50daa08dc0a6871108ea11bc1d28641014a1fc412f834300260c8c04140138612004c18d8323008100ee00e85cd002a13bc0ae8019041e13741c08565007e0f7c27b806300de12540e1803b01be17942de8549043a153a037c4ef02ba005400c820f0bd213dc2f285650b7a1d3c38b85aa80c70f7c0b5817d02de19b4320825f00b1011627b85e4807f13a4277815d002a006410785bd0e9e16ac2f5822709ee201a01cc01d09de13741c0815d08d2123c19a806e803b13bc0ae80150032083c2de84dd07021d3c2d580390aca0fcc2f48321003900e60e7833508d20c3200cc4ef09ba057401f8019064201140e780ed00721b5202ec05d0bb501162b284ef09ba00fc00c83f3064213a402285ab001a17740ae84f90b7a014c2ca85eb04520e0427b85e50caa178411484d100ba10e414485da808b00fc00c832109de057426e83f309f2))) (q (q (ReplayFast.packedGroup 4 0x122c2c4855b041216dc02d83810842002c01080068013000c000847d0ab613d42e3848b0b12016c2738621041216dc00580090b421c8c2b781cd003a001a004c00300b6156c000847d09161624104800b09ce188427a85c70012003c10c8381084212cc22b81c1001a182c010849b05ca015c008803700be01b40444011870212cc0748201003e1e0c00d400d800211f424580030b12156c104800b09ce06f43104009841216dc10d8219070200bc1f0800788be182a001c1530146002c22b8001090613bc00383f3001207a40628017091a17d4306800308fe033c36285fa8013000424184ef001215c4003800d052206940e581c30b921254274847f002201a40c940118002120c11481910c6203e4321860c801b13bc00084830aae17d427c8001090613bc2e4800707e60c8402984e9092a06b423f40098032001e0058457000e004c004800d005213e4012400980260034000848309de175c005857107b6004c24780090bea001c00885570046070c029806701be13e408c85c880470004185849500b201ac33a40138002120c27780090bea000424180030bf6183400580470065002600384ef0002120c2eb800b08ae031401484f90b9200240098571039e03b4089812500460514187401380160004241860d079e031424880128013) (ReplayFast.packedGroup 3 0x2c2738621000e184c216842f001a0e7c0c683c50086088c374400d8006156c000847d0916162402d80090b6e132432584f502da082425b80070c26139c310800b0dd2088c0028043012e0aec2fc83a50e6203a42f980790ee90026000847d0006156c00584e70c42001c309843d09ea05d2003c00108fa000c24585890ab6016c2738621001612cc210838109ea171c00386f106920d4407780270dba0024006868b0b6d0036127802d05aa0972004c381087210fc291860b07c21fc2003c003000211f42ad84f50b8e122c2c484e70c42002c0fc82090b6e089c0048555000e15bc0b281b704a1001e000847d0006)) (q (ReplayFast.packedGroup 2 0x1ea400485b709ea08243098621002a192c13086e902da08240c68223000a010c02780b0801b000423e848b000616242ad80090b6e08240b6805b001a09841a880ef030e0d242fc835309ea001c30984e70c42002c3748731000a17cc0e082cd0ee90036001855b000211f4245858900b600242db816d0412) (ReplayFast.packedGroup 1 0x847d0916000c2c4855b00b600242db800d000a03bc1cb835104c10016005800108fa122c00185890ab6016c2738007001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1091941 : (runProg 6 (evenMask 217) (s1091941,get4 s1091941 0) p1091941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h58 h106 h112 h122 h128 h181
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u65 := Z2
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3574 u208 208)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3718 u208 208)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s1091941 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1510,Z2698,Z4150⟩,⟨Z526,Z1746,(R u58 (R u57 Z2951 57) 58),Z526⟩,⟨Z928,Z2219,Z3757,Z928⟩,⟨Z1306,(R u121 Z2519 121),Z4056,Z1306⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1533,Z2784,Z4166⟩,⟨(R u70 Z661 70),Z1851,Z3052,(R u70 Z661 70)⟩,⟨Z1001,(R u112 Z2266 112),Z3944,Z1001⟩,⟨Z1373,(R Z2588 u122 122),Z4074,Z1373⟩⟩,⟨⟨(R u71 Z313 71),Z1576,Z2815,(R u71 Z313 71)⟩,⟨(R u71 Z732 71),(R u70 Z1947 70),(R u121 Z3149 121),(R u71 Z732 71)⟩,⟨(R u70 Z1093 70),Z2326,Z3984,(R u70 Z1093 70)⟩,⟨Z1404,Z2643,Z4096,Z1404⟩⟩,⟨⟨Z453,(R u65 Z1673 65),Z2908,Z453⟩,⟨Z873,(R u112 Z2042 112),Z3256,Z873⟩,⟨(R u71 Z1156 71),(R u112 Z2412 112),Z4035,(R u71 Z1156 71)⟩,⟨Z1459,Z2676,(R Z4117 u106 106),Z1459⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1514,Z2745,Z4154⟩,⟨Z574,Z1780,(R u58 (R u57 Z2955 57) 58),Z574⟩,⟨Z937,Z2223,Z3910,Z937⟩,⟨(R Z1318 u122 122),(R u121 Z2528 121),Z4060,(R Z1318 u122 122)⟩⟩,⟨⟨Z189,Z1541,Z2788,Z189⟩,⟨(R u70 Z670 70),Z1884,Z3087,(R u70 Z670 70)⟩,⟨Z1035,Z2304,Z3954,Z1035⟩,⟨Z1379,Z2594,Z4078,Z1379⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1583,Z2845,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u112 Z772 112),Z1952,(R u128 Z3198 128),(R u112 Z772 112)⟩,⟨(R u70 Z1100 70),(R u112 Z2358 112),Z4010,(R u70 Z1100 70)⟩,⟨Z1411,Z2647,Z4100,Z1411⟩⟩,⟨⟨Z474,(R u65 Z1682 65),(R u121 Z2938 121),Z474⟩,⟨Z880,(R u121 Z2104 121),(R u128 (R u112 Z3296 112) 128),Z880⟩,⟨Z1215,Z2422,Z4042,Z1215⟩,⟨Z1466,Z2682,(R Z4121 u106 106),Z1466⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1519,Z2750,Z4158⟩,⟨Z579,Z1795,(R u121 Z3028 121),Z579⟩,⟨Z949,Z2231,Z3920,Z949⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z2537,Z4064,(R (R (R Z1344 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R u70 Z279 70),Z1561,Z2800,(R u70 Z279 70)⟩,⟨(R u70 Z679 70),Z1895,(R u121 Z3132 121),(R u70 Z679 70)⟩,⟨Z1043,Z2313,Z3960,Z1043⟩,⟨Z1384,(R (R Z2619 u59 59) u179 179),Z4084,Z1384⟩⟩,⟨⟨(R u65 Z403 65),(R (R Z1609 u64 64) u160 160),Z2854,(R u65 Z403 65)⟩,⟨Z786,(R u71 Z1997 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z786⟩,⟨(R u71 Z1139 71),(R u112 Z2369 112),Z4022,(R u71 Z1139 71)⟩,⟨Z1417,Z2654,Z4108,Z1417⟩⟩,⟨⟨Z507,Z1722,(R u121 Z2942 121),Z507⟩,⟨Z892,(R Z2112 u106 106),(R u128 Z3303 128),Z892⟩,⟨(R u121 Z1252 121),(R u128 (R u112 Z2469 112) 128),Z4046,(R u121 Z1252 121)⟩,⟨Z1477,Z2686,Z4128,Z1477⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1525,Z2754,Z4162⟩,⟨Z619,Z1837,(R u121 Z3039 121),Z619⟩,⟨(R Z977 u148 148),Z2239,Z3932,(R Z977 u148 148)⟩,⟨Z1369,Z2579,Z4070,Z1369⟩⟩,⟨⟨(R u71 Z309 71),Z1571,Z2806,(R u71 Z309 71)⟩,⟨(R u71 Z726 71),(R u70 Z1938 70),(R u121 Z3142 121),(R u71 Z726 71)⟩,⟨(R Z1053 u69 69),Z2320,Z3972,(R Z1053 u69 69)⟩,⟨Z1393,Z2629,Z4088,Z1393⟩⟩,⟨⟨(R u65 Z411 65),(R u128 Z1620 128),(R (R Z2880 u64 64) u184 184),(R u65 Z411 65)⟩,⟨(R u65 Z830 65),(R u71 Z2003 71),(R u128 Z3244 128),(R u65 Z830 65)⟩,⟨(R u71 Z1150 71),(R Z2404 u48 48),Z4031,(R u71 Z1150 71)⟩,⟨Z1427,Z2665,Z4112,Z1427⟩⟩,⟨⟨Z521,Z1742,(R u58 (R u57 Z2947 57) 58),Z521⟩,⟨Z898,Z2201,(R u128 (R u112 Z3309 112) 128),Z898⟩,⟨(R u121 Z1260 121),(R u128 (R u112 Z2477 112) 128),Z4050,(R u121 Z1260 121)⟩,⟨Z1481,Z2690,Z4137,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1511,Z2729,Z4151⟩,⟨Z554,Z1754,(R u58 (R u57 Z2952 57) 58),Z554⟩,⟨Z929,Z2220,Z3904,Z929⟩,⟨Z1307,(R u121 Z2522 121),Z4057,Z1307⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1534,Z2785,Z4167⟩,⟨(R u70 Z664 70),Z1879,(R (R (R Z3077 u59 59) u64 64) u188 188),(R u70 Z664 70)⟩,⟨Z1002,(R u112 Z2268 112),Z3946,Z1002⟩,⟨Z1374,(R Z2589 u122 122),Z4075,Z1374⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1579,Z2817,(R u71 (R Z314 u69 69) 71)⟩,⟨Z735,(R u70 Z1949 70),(R u121 Z3150 121),Z735⟩,⟨(R u70 Z1095 70),Z2327,Z3986,(R u70 Z1095 70)⟩,⟨Z1405,Z2644,Z4097,Z1405⟩⟩,⟨⟨Z459,(R u65 Z1675 65),(R u121 Z2935 121),Z459⟩,⟨Z875,(R u112 Z2048 112),Z3257,Z875⟩,⟨Z1158,(R u112 Z2414 112),Z4036,Z1158⟩,⟨Z1460,Z2677,(R Z4118 u106 106),Z1460⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1516,Z2747,Z4155⟩,⟨Z575,Z1783,(R u58 (R u57 Z2956 57) 58),Z575⟩,⟨Z939,Z2225,Z3914,Z939⟩,⟨(R Z1319 u122 122),(R u121 Z2529 121),Z4061,(R Z1319 u122 122)⟩⟩,⟨⟨Z190,Z1547,Z2790,Z190⟩,⟨(R u70 Z673 70),Z1886,(R u128 Z3095 128),(R u70 Z673 70)⟩,⟨Z1037,Z2307,Z3956,Z1037⟩,⟨Z1380,(R (R (R Z2615 u49 49) u59 59) u179 179),(R Z4079 u106 106),Z1380⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1584,Z2849,(R u71 (R u70 Z345 70) 71)⟩,⟨Z777,(R u7 Z1967 7),(R u128 Z3199 128),Z777⟩,⟨(R u70 Z1102 70),(R u112 Z2359 112),Z4012,(R u70 Z1102 70)⟩,⟨Z1414,Z2651,Z4101,Z1414⟩⟩,⟨⟨Z484,(R u65 Z1684 65),(R u121 Z2939 121),Z484⟩,⟨Z884,(R u121 Z2106 121),(R u128 Z3297 128),Z884⟩,⟨(R u121 Z1246 121),Z2424,Z4043,(R u121 Z1246 121)⟩,⟨Z1468,Z2683,(R Z4122 u106 106),Z1468⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1520,Z2751,Z4159⟩,⟨Z610,Z1796,(R u121 Z3029 121),Z610⟩,⟨Z950,Z2232,Z3926,Z950⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z2570,Z4065,(R (R (R Z1345 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1564,Z2801,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z714 71),(R Z1900 u69 69),(R u121 Z3136 121),(R u71 Z714 71)⟩,⟨Z1045,Z2315,Z3966,Z1045⟩,⟨Z1388,Z2624,Z4085,Z1388⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1612 u64 64) u160 160),Z2856,(R u65 Z405 65)⟩,⟨(R u65 Z821 65),(R u71 Z1999 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z821 65)⟩,⟨(R u71 Z1142 71),(R u112 Z2371 112),Z4028,(R u71 Z1142 71)⟩,⟨Z1421,Z2656,Z4109,Z1421⟩⟩,⟨⟨Z510,Z1725,(R u121 Z2943 121),Z510⟩,⟨Z894,(R (R (R Z2191 u41 41) u59 59) u171 171),(R u128 (R u112 Z3304 112) 128),Z894⟩,⟨(R u121 Z1255 121),(R u128 (R u112 Z2471 112) 128),Z4047,(R u121 Z1255 121)⟩,⟨Z1478,Z2687,Z4129,Z1478⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1526,Z2755,Z4163⟩,⟨Z622,Z1839,(R u121 Z3040 121),Z622⟩,⟨Z981,(R u112 Z2255 112),Z3934,Z981⟩,⟨Z1370,Z2580,Z4071,Z1370⟩⟩,⟨⟨(R u71 Z310 71),Z1572,Z2807,(R u71 Z310 71)⟩,⟨(R u71 Z727 71),(R u70 Z1940 70),(R u121 Z3143 121),(R u71 Z727 71)⟩,⟨(R Z1054 u69 69),Z2323,Z3974,(R Z1054 u69 69)⟩,⟨Z1394,Z2630,Z4089,Z1394⟩⟩,⟨⟨(R u65 Z412 65),(R u128 Z1623 128),(R (R Z2881 u64 64) u184 184),(R u65 Z412 65)⟩,⟨(R u65 Z832 65),(R u71 Z2004 71),(R u128 Z3245 128),(R u65 Z832 65)⟩,⟨(R u71 Z1152 71),(R u112 Z2409 112),Z4032,(R u71 Z1152 71)⟩,⟨Z1455,Z2666,(R Z4113 u106 106),Z1455⟩⟩,⟨⟨Z522,(R Z1743 u106 106),(R u58 (R u57 Z2948 57) 58),Z522⟩,⟨Z907,Z2214,(R u128 Z3312 128),Z907⟩,⟨(R u121 Z1261 121),(R u128 (R u112 Z2480 112) 128),Z4051,(R u121 Z1261 121)⟩,⟨Z1485,Z2692,Z4138,Z1485⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1512,Z2736,Z4152⟩,⟨Z557,Z1774,(R u58 (R u57 Z2953 57) 58),Z557⟩,⟨Z931,Z2221,Z3906,Z931⟩,⟨Z1312,(R u121 Z2523 121),Z4058,Z1312⟩⟩,⟨⟨Z161,Z1535,Z2786,Z161⟩,⟨(R u70 Z667 70),Z1880,(R u128 Z3083 128),(R u70 Z667 70)⟩,⟨Z1003,Z2269,Z3948,Z1003⟩,⟨Z1375,(R Z2591 u122 122),Z4076,Z1375⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1581,Z2843,(R u71 (R u70 Z342 70) 71)⟩,⟨Z739,(R u70 Z1950 70),Z3155,Z739⟩,⟨(R u70 Z1097 70),Z2328,(R Z3994 u106 106),(R u70 Z1097 70)⟩,⟨Z1409,Z2645,Z4098,Z1409⟩⟩,⟨⟨(R Z469 u106 106),(R u65 Z1676 65),(R u121 Z2936 121),(R Z469 u106 106)⟩,⟨Z876,Z2060,Z3263,Z876⟩,⟨Z1181,(R u112 Z2416 112),(R Z4037 u106 106),Z1181⟩,⟨Z1462,Z2679,(R Z4119 u106 106),Z1462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1517,Z2748,Z4156⟩,⟨Z577,Z1786,(R u121 Z3026 121),Z577⟩,⟨Z945,Z2226,Z3916,Z945⟩,⟨(R Z1320 u122 122),(R u121 Z2531 121),Z4062,(R Z1320 u122 122)⟩⟩,⟨⟨(R u70 Z277 70),Z1549,Z2796,(R u70 Z277 70)⟩,⟨(R u70 Z676 70),Z1889,(R u128 Z3096 128),(R u70 Z676 70)⟩,⟨Z1039,Z2309,(R Z3958 u106 106),Z1039⟩,⟨Z1381,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4080,Z1381⟩⟩,⟨⟨(R u65 Z396 65),Z1585,Z2850,(R u65 Z396 65)⟩,⟨(R u112 Z778 112),(R u7 Z1978 7),(R Z3209 u122 122),(R u112 Z778 112)⟩,⟨(R u70 Z1103 70),Z2363,Z4018,(R u70 Z1103 70)⟩,⟨Z1415,Z2652,(R Z4102 u106 106),Z1415⟩⟩,⟨⟨Z503,Z1687,(R u121 Z2940 121),Z503⟩,⟨Z886,(R u121 Z2107 121),(R u128 (R u112 Z3300 112) 128),Z886⟩,⟨(R u121 Z1249 121),(R u128 (R u112 Z2464 112) 128),Z4044,(R u121 Z1249 121)⟩,⟨Z1471,Z2684,Z4126,Z1471⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1522,Z2752,Z4160⟩,⟨Z613,Z1826,(R u121 Z3036 121),Z613⟩,⟨Z951,Z2233,Z3928,Z951⟩,⟨Z1353,Z2571,(R Z4066 u106 106),Z1353⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1565,Z2803,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z720 71),(R Z1901 u69 69),(R u121 Z3137 121),(R u71 Z720 71)⟩,⟨Z1048,Z2317,Z3968,Z1048⟩,⟨Z1390,Z2625,Z4086,Z1390⟩⟩,⟨⟨(R u65 Z408 65),Z1614,Z2857,(R u65 Z408 65)⟩,⟨(R u65 Z824 65),(R u71 Z2000 71),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u65 Z824 65)⟩,⟨(R u71 Z1144 71),Z2382,Z4029,(R u71 Z1144 71)⟩,⟨Z1423,Z2657,Z4110,Z1423⟩⟩,⟨⟨Z512,Z1731,(R u121 Z2944 121),Z512⟩,⟨Z896,(R (R (R Z2193 u41 41) u59 59) u171 171),(R u128 (R u112 Z3306 112) 128),Z896⟩,⟨(R u121 Z1257 121),(R u128 (R u112 Z2473 112) 128),Z4048,(R u121 Z1257 121)⟩,⟨Z1479,Z2688,Z4130,Z1479⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1528,Z2758,Z4164⟩,⟨Z625,Z1840,(R u121 Z3041 121),Z625⟩,⟨Z986,Z2257,Z3936,Z986⟩,⟨Z1371,Z2583,Z4072,Z1371⟩⟩,⟨⟨(R u71 Z311 71),Z1573,Z2808,(R u71 Z311 71)⟩,⟨(R u71 Z729 71),(R u70 Z1941 70),(R u121 Z3144 121),(R u71 Z729 71)⟩,⟨(R u70 Z1089 70),Z2324,Z3976,(R u70 Z1089 70)⟩,⟨Z1402,Z2641,(R Z4091 u106 106),Z1402⟩⟩,⟨⟨Z417,(R u128 Z1632 128),(R u128 Z2890 128),Z417⟩,⟨Z840,Z2005,(R u128 Z3246 128),Z840⟩,⟨(R u71 Z1153 71),(R u112 Z2410 112),Z4033,(R u71 Z1153 71)⟩,⟨Z1456,Z2674,(R Z4114 u106 106),Z1456⟩⟩,⟨⟨Z524,(R Z1744 u106 106),(R u58 (R u57 Z2949 57) 58),Z524⟩,⟨Z925,Z2217,Z3328,Z925⟩,⟨Z1300,(R u112 Z2483 112),(R Z4052 u106 106),Z1300⟩,⟨Z1508,Z2693,Z4148,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1513,Z2738,Z4153⟩,⟨Z559,Z1777,(R u58 (R u57 Z2954 57) 58),Z559⟩,⟨Z935,Z2222,Z3908,Z935⟩,⟨(R Z1317 u122 122),(R u121 Z2525 121),Z4059,(R Z1317 u122 122)⟩⟩,⟨⟨Z188,Z1538,Z2787,Z188⟩,⟨(R u70 Z668 70),Z1883,Z3086,(R u70 Z668 70)⟩,⟨Z1034,Z2276,Z3950,Z1034⟩,⟨Z1378,(R Z2592 u122 122),Z4077,Z1378⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1582,Z2844,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u112 Z769 112),(R u70 Z1951 70),Z3158,(R u112 Z769 112)⟩,⟨(R u70 Z1099 70),(R u112 Z2357 112),Z3995,(R u70 Z1099 70)⟩,⟨Z1410,Z2646,Z4099,Z1410⟩⟩,⟨⟨(R Z472 u106 106),(R u65 Z1679 65),(R u121 Z2937 121),(R Z472 u106 106)⟩,⟨Z878,(R u121 Z2102 121),(R u128 (R u112 Z3293 112) 128),Z878⟩,⟨Z1213,Z2419,Z4038,Z1213⟩,⟨Z1465,Z2681,(R Z4120 u106 106),Z1465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1518,Z2749,Z4157⟩,⟨Z578,Z1794,(R u121 Z3027 121),Z578⟩,⟨Z947,Z2227,(R Z3918 u106 106),Z947⟩,⟨(R Z1321 u122 122),(R u121 Z2532 121),Z4063,(R Z1321 u122 122)⟩⟩,⟨⟨(R u70 Z278 70),Z1550,Z2797,(R u70 Z278 70)⟩,⟨(R u70 Z677 70),Z1892,(R Z3102 u122 122),(R u70 Z677 70)⟩,⟨Z1041,Z2311,Z3959,Z1041⟩,⟨Z1382,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4083,Z1382⟩⟩,⟨⟨(R u65 Z399 65),Z1586,Z2853,(R u65 Z399 65)⟩,⟨(R u112 Z784 112),(R u71 Z1988 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u112 Z784 112)⟩,⟨Z1105,Z2365,(R Z4021 u106 106),Z1105⟩,⟨Z1416,Z2653,Z4107,Z1416⟩⟩,⟨⟨Z506,Z1720,(R u121 Z2941 121),Z506⟩,⟨Z889,(R u121 Z2109 121),(R u128 (R u112 Z3302 112) 128),Z889⟩,⟨(R u121 Z1251 121),(R u128 (R u112 Z2467 112) 128),Z4045,(R u121 Z1251 121)⟩,⟨Z1476,Z2685,Z4127,Z1476⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1523,Z2753,Z4161⟩,⟨Z616,Z1828,(R u121 Z3038 121),Z616⟩,⟨(R Z976 u148 148),Z2238,Z3930,(R Z976 u148 148)⟩,⟨Z1355,Z2574,Z4067,Z1355⟩⟩,⟨⟨(R u71 Z308 71),Z1566,Z2805,(R u71 Z308 71)⟩,⟨(R u71 Z723 71),(R u70 Z1935 70),(R u121 Z3138 121),(R u71 Z723 71)⟩,⟨(R Z1051 u69 69),Z2318,Z3970,(R Z1051 u69 69)⟩,⟨Z1392,Z2627,Z4087,Z1392⟩⟩,⟨⟨(R u65 Z409 65),(R u128 Z1617 128),Z2859,(R u65 Z409 65)⟩,⟨(R u65 Z828 65),(R u71 Z2002 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z828 65)⟩,⟨(R u71 Z1148 71),Z2394,Z4030,(R u71 Z1148 71)⟩,⟨Z1426,Z2660,Z4111,Z1426⟩⟩,⟨⟨Z516,(R Z1741 u106 106),(R (R u121 Z2945 121) u122 122),Z516⟩,⟨Z897,(R (R (R Z2194 u41 41) u59 59) u171 171),(R u128 (R u112 Z3307 112) 128),Z897⟩,⟨(R u121 Z1258 121),(R u112 Z2474 112),Z4049,(R u121 Z1258 121)⟩,⟨Z1480,Z2689,Z4131,Z1480⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1531,Z2764,Z4165⟩,⟨(R Z627 u69 69),Z1841,Z3050,(R Z627 u69 69)⟩,⟨Z990,Z2259,Z3938,Z990⟩,⟨Z1372,Z2586,Z4073,Z1372⟩⟩,⟨⟨(R u71 Z312 71),Z1575,Z2811,(R u71 Z312 71)⟩,⟨(R u71 Z730 71),(R u70 Z1944 70),(R u121 Z3148 121),(R u71 Z730 71)⟩,⟨(R u70 Z1091 70),Z2325,Z3978,(R u70 Z1091 70)⟩,⟨Z1403,Z2642,Z4095,Z1403⟩⟩,⟨⟨Z450,(R u65 Z1670 65),(R u128 Z2896 128),Z450⟩,⟨Z845,(R u112 Z2039 112),(R u128 Z3247 128),Z845⟩,⟨(R u71 Z1155 71),(R u112 Z2411 112),Z4034,(R u71 Z1155 71)⟩,⟨Z1457,Z2675,(R Z4116 u106 106),Z1457⟩⟩,⟨⟨Z525,(R Z1745 u106 106),(R u58 (R u57 Z2950 57) 58),Z525⟩,⟨Z926,Z2218,Z3390,Z926⟩,⟨Z1303,(R u121 Z2516 121),Z4053,Z1303⟩,⟨Z1509,Z2695,Z4149,Z1509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1091941 ok1091941)
