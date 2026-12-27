import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2422902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407546245291) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 12214902838) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 396363501956268052)) (node (node (lf 1302663) (lf 132507192058031) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 10200743953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 119311374647448)) (node (node (lf 84022336846697872777953286) (lf 8389615723) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607913) (lf 139649252048936) (lf 132504104607913) (lf 132504104607913)) (lf 118211393167559) (lf 122610245099727)) (node (node (lf 12684861595) (lf 3293453) (lf 12684861595) (lf 12684861595)) (node (lf 9076653869361651925158) (lf 125358553464916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832738507) (lf 495453140528185382))) (node (node (node (lf 303109) (lf 59930565189709) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 15435874309) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138605) (lf 9003002018649834291348)) (node (node (lf 1204243) (lf 1974385) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 14362001425) (lf 3288703013) (lf 3288703013)) (lf 3615931174303144902723) (lf 121510733439179)) (node (node (lf 1253401) (lf 139104597410012) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 105565330604086) (lf 12148170915) (lf 12148170915)) (lf 3837319124235667931144) (lf 6778806339)) (node (node (lf 12819112095) (lf 3178789) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 126458467762266) (lf 31339638497305) (lf 31339638497305)) (lf 14027448519) (lf 9076843046387410583718))) (node (node (node (lf 40134926082057) (lf 130307900350637) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 11274616839) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148527) (lf 122609976533143)) (node (node (lf 7748434236364146507923) (lf 1007699) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 17046683665) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 51133398294605)) (node (node (lf 119309428072601) (lf 1040509) (lf 119309428072601) (lf 119309428072601)) (node (lf 101716973740197) (lf 119859250413626) (lf 101716973740197) (lf 101716973740197)) (lf 7969930299079227113608) (lf 8634112179769926238370)) (node (node (lf 106113677910169) (lf 3260741) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288604825) (lf 128658296356966) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595529) (lf 7047258153))) (node (node (node (lf 1286277) (lf 1957999) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 14630469639) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 48934106505241)) (node (node (lf 117108525670547) (lf 1108019663920054450) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 7822338331541218279556) (lf 1135028616763703500)) (node (node (lf 120409073885339) (lf 7584096321) (lf 120409073885339) (lf 120409073885339)) (node (lf 279253966913945638) (lf 131954281152576) (lf 279253966913945638) (lf 279253966913945638)) (lf 129206509461699) (lf 130307766132901)) (node (node (lf 12013854883) (lf 3309935) (lf 12013854883) (lf 12013854883)) (lf 103916399648923) (lf 14698586323) (lf 1080992019110461608)))) (node (node (node (node (lf 1335429) (lf 131407411765419) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 12885991488) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311925) (lf 121510330785941)) (node (node (lf 1695903) (lf 131407411994831) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 12080021521) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 67626341212251)) (node (node (lf 118207768879251) (lf 8523833435) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (lf 127007486173379) (lf 140202699612319)) (node (node (lf 14832378013) (lf 3244303) (lf 14832378013) (lf 14832378013)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906513101) (lf 135805726957799))) (node (node (node (lf 1351813) (lf 68727060930661) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 16107044869) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472861) (lf 52232641372183)) (node (node (lf 5570207763) (lf 132507192107185) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 786449) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 122610245001371)) (node (node (lf 3246879176145877762056) (lf 1139544861982818492) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 14966579355) (lf 3309867) (lf 14966579355) (lf 14966579355)) (node (lf 4362543145) (lf 139652607492186) (lf 4362543145) (lf 4362543145)) (lf 14966972619) (lf 62129454243941))) (node (node (node (lf 110512261243017) (lf 132507057823949) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 12214255623) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 9076798002144061571222)) (node (node (lf 46732801122323) (lf 679987) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 100065759117336) (lf 7449485359) (lf 7449485359)) (lf 97926090784102505085681668) (lf 68725718605853)) (node (node (lf 7969822186296669536392) (lf 1040497) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996881045) (lf 128655343566906) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 864779649745617040) (lf 3260743) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 864792845495894168) (lf 131957099724906) (lf 864792845495894168) (lf 864792845495894168)) (lf 1080978823360086160) (lf 7047028777))) (node (node (node (lf 1679517) (lf 69826572574823) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 15301640199) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833775) (lf 53332287332377)) (node (node (lf 117110136316053) (lf 16443547861) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446953) (lf 102265856147496) (lf 62126769446953) (lf 62126769446953)) (lf 8412670172896167501956) (lf 1135028616360984732)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (node (lf 279253416822489110) (lf 117661166649416) (lf 279253416822489110) (lf 279253416822489110)) (lf 1053955576194228418) (lf 9003074085041039229124)) (node (node (lf 1351717) (lf 1105925) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 14430134467) (lf 1925227)))) (node (node (node (node (lf 1597575) (lf 1062978719843958954) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 14362001413) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187757) (lf 119311307415701)) (node (node (lf 139273) (lf 140203773452495) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 12482723857) (lf 129205167055019) (lf 129205167055019)) (lf 869299194036617376) (lf 3468402267056396386330)) (node (node (lf 100615985488019) (lf 8255135803) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 12080382004) (lf 3557187603) (lf 3557187603)) (lf 8486430125394151096454) (lf 1144036915530023070)) (node (node (lf 8117414157133615939732) (lf 3195157) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825655861) (lf 125358687682646) (lf 3825655861) (lf 3825655861)) (lf 8707854109071898132676) (lf 128108608413863))) (node (node (node (lf 188423) (lf 68726792429613) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 17046683653) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697964) (lf 423386749323493398)) (node (node (lf 10403094675) (lf 132506789224625) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 15435874321) (lf 12684992683) (lf 12684992683)) (lf 14161633475) (lf 999920078253801626)) (node (node (lf 88520954929289) (lf 140204310388927) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 128655075131446) (lf 1482805) (lf 1482805)) (lf 128106595147913) (lf 15772459235)) (node (node (lf 8191210140627843104918) (lf 3260721) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 16107044960) (lf 101717107974313) (lf 101717107974313)) (lf 16040845519) (lf 7584161895))) (node (node (node (lf 237585) (lf 139104127590605) (lf 237585) (lf 237585)) (node (lf 3837174991453258285064) (lf 12885426183) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691405471) (lf 1777753)) (node (node (lf 46732801187861) (lf 2007251) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 125907571876035) (lf 105181121531399715726917660)) (node (node (lf 50031738724379) (lf 1024097) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424759972) (lf 109964048269376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 58829979607107) (lf 486444291670442020)) (node (node (lf 2885984291) (lf 3342685) (lf 2885984291) (lf 2885984291)) (node (lf 67624193450027) (lf 139654083887216) (lf 67624193450027) (lf 67624193450027)) (lf 5704933443) (lf 132506789404873))) (node (node (node (lf 385041) (lf 61030076833839) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 15704342535) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588751548574) (lf 53332287234073)) (node (node (lf 7822230220957683957892) (lf 17114783959) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 117659019165736) (lf 106114751783085) (lf 106114751783085)) (lf 56630687899719) (lf 69825498701915)) (node (node (lf 981886983952621714) (lf 3178761) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107859607) (lf 126457259802696) (lf 101717107859607) (lf 101717107859607)) (lf 5167996997) (lf 9003074083391570215076)) (node (node (lf 29140078370853) (lf 1187845) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844155546) (lf 8043744303020015894674) (lf 58830516477995)))) (node (node (node (node (lf 873787397950718084) (lf 68727060930667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 786437) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 8117540287063797563540)) (node (node (lf 1187977) (lf 8855513644349823500462) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 13422362641) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570601027) (lf 4501428942383386017818)) (node (node (lf 7895918115861830975622) (lf 139104664527069) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840803) (lf 131953475846196) (lf 3959840803) (lf 3959840803)) (lf 1646665) (lf 3579091739248066953248)) (node (node (lf 6375596059) (lf 3277079) (lf 6375596059) (lf 6375596059)) (node (lf 3825655833) (lf 138552827412566) (lf 3825655833) (lf 3825655833)) (lf 6375989319) (lf 135805189808295))) (node (node (node (lf 1237127) (lf 132507057873101) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 1105937) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 135804250415255)) (node (node (lf 12013723795) (lf 1085498367919390896) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 16107044881) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 53332555817045)) (node (node (lf 88520954912905) (lf 140204243271870) (lf 88520954912905) (lf 88520954912905)) (node (lf 270246767524986916) (lf 105565599039546) (lf 270246767524986916) (lf 270246767524986916)) (lf 128107668906181) (lf 15504007363)) (node (node (lf 53330676293657) (lf 3277119) (lf 53330676293657) (lf 53330676293657)) (node (lf 101717107875993) (lf 128658162139236) (lf 101717107875993) (lf 101717107875993)) (lf 53331750395977) (lf 7584161893))) (node (node (node (lf 9887797121271134814212) (lf 8855504637150434525356) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 14227767303) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117047) (lf 48934106603545)) (node (node (lf 86321931657363) (lf 2023603) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 139103053766861)) (node (node (lf 102815008792731) (lf 8389402689) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424645268) (lf 12885688384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 120410282221763) (lf 128108474425509)) (node (node (lf 11476967587) (lf 3342701) (lf 11476967587) (lf 11476967587)) (lf 4501284809600976371738) (lf 5839151123) (lf 132506789388457))) (node (node (node (lf 9961593105864873607174) (lf 132507192090831) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 16912449543) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 119311441764505)) (node (node (lf 30238650343447) (lf 16577650871) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 126455112319016) (lf 132504104607919) (lf 132504104607919)) (lf 98531217785703672605851654) (lf 53332690001951)) (node (node (lf 4093878293) (lf 3178765) (lf 4093878293) (lf 4093878293)) (node (lf 135802505322663) (lf 139651399532616) (lf 135802505322663) (lf 135802505322663)) (lf 7315497029) (lf 495453140528414790)) (node (node (lf 88253503491431971867082756) (lf 11275378728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026805) (lf 48933972254741) (lf 4501501009324950503466))))) (node (node (node (node (node (lf 548899) (lf 130307900334251) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 12482723845) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 414379549934518292)) (node (node (lf 1433735) (lf 140203907735759) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 10201735192) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 119311374549144)) (node (node (lf 84023517546408279781031942) (lf 8389615707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7084346957107568115856) (lf 100067638165556) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007486189767) (lf 140202699612375)) (node (node (lf 14832345243) (lf 3326221) (lf 14832345243) (lf 14832345243)) (node (lf 9076653869361651925142) (lf 126458065109076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906480331) (lf 495452590436827174))) (node (node (node (lf 565253) (lf 59930565189677) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138589) (lf 1761367)) (node (node (lf 1543675923) (lf 4169459615997977296944) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 14362484822) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 121510733373595)) (node (node (lf 3246879176145877778452) (lf 139104597409980) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12148170899) (lf 109963377180726) (lf 12148170899) (lf 12148170899)) (lf 3837319128084159971336) (lf 6778806307)) (node (node (lf 14966595743) (lf 3195173) (lf 14966595743) (lf 14966595743)) (node (lf 3825639465) (lf 128657491050586) (lf 3825639465) (lf 3825639465)) (lf 14966989007) (lf 9076870068535266164902))) (node (node (node (lf 79790579942186610048679940) (lf 139104127639757) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 11275395112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148511) (lf 135804116066455)) (node (node (lf 1220629) (lf 1007667) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 17046839422) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 68725718605909)) (node (node (lf 6789122479188201341064) (lf 8523849841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995749) (lf 12483035194) (lf 103915996995749) (lf 103915996995749)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 106113677893785) (lf 3342661) (lf 106113677893785) (lf 106113677893785)) (node (lf 864792845495992488) (lf 131956831289446) (lf 864792845495992488) (lf 864792845495992488)) (lf 132505178579145) (lf 57731139051561))) (node (node (node (lf 1417349) (lf 62129856929895) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 14630838362) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 5973401625)) (node (node (lf 117110136283283) (lf 16980549861) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 139648178307096) (lf 16040452263) (lf 16040452263)) (lf 8412634141899923931268) (lf 995415378645057692)) (node (node (lf 102815008776339) (lf 3162371) (lf 102815008776339) (lf 102815008776339)) (node (lf 279253966913945622) (lf 138551351017536) (lf 279253966913945622) (lf 279253966913945622)) (lf 129207314800843) (lf 134705812644037)) (node (node (lf 12013887651) (lf 3252619) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 14295916739) (lf 1049465172316979368)))) (node (node (node (node (lf 1597573) (lf 1071986469458690250) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 13422862408) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 117112149942421)) (node (node (lf 1695919) (lf 131407411994799) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 12080783412) (lf 129205167038635) (lf 129205167038635)) (lf 869299194305118384) (lf 51133398278219)) (node (node (lf 100615985504407) (lf 8523833403) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (lf 127008023044291) (lf 140202699579599)) (node (node (lf 12684861589) (lf 3260687) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 131407277777095))) (node (node (node (lf 1613957) (lf 62129722662989) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 16107217008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971885) (lf 423386749323591750)) (node (node (lf 1812127763) (lf 132507192074417) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 1187936) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 999920078253867210)) (node (node (lf 88520954929301) (lf 2089087) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 12214599734) (lf 12550824099) (lf 12550824099)) (lf 119311039013063) (lf 7181459523)) (node (node (lf 12819095703) (lf 3178801) (lf 12819095703) (lf 12819095703)) (node (lf 4362543129) (lf 15301640288) (lf 4362543129) (lf 4362543129)) (lf 16040714443) (lf 7047274597))) (node (node (node (lf 6198790635083801870468) (lf 132507057823917) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 12214919222) (lf 22542605918217) (lf 22542605918217)) (lf 96114251527134608856825886) (lf 9076770979996205891734)) (node (node (lf 29139004497941) (lf 67076786634802) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 102264782405656) (lf 4228243499) (lf 4228243499)) (lf 97926681079912863791333380) (lf 53332555767885)) (node (node (lf 7969822190145161576584) (lf 1040481) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 134702859460757) (lf 131953878499386) (lf 134702859460757) (lf 134702859460757)) (lf 1663051) (lf 486445941139456068)) (node (node (lf 864779649611399312) (lf 3342663) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 864792845361676440) (lf 138554169589866) (lf 864792845361676440) (lf 864792845361676440)) (lf 1728595) (lf 132506789404901))) (node (node (node (lf 1679533) (lf 62129856897071) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 15301927012) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833759) (lf 5973385289)) (node (node (lf 117110136348821) (lf 16443547829) (lf 117110136348821) (lf 117110136348821)) (node (lf 91880723694654925561987088) (lf 105564391079976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1630279) (lf 1826911)) (node (node (lf 837756402579759250) (lf 3227907) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091763) (lf 119860189937736) (lf 105015777091763) (lf 105015777091763)) (lf 1053962173398221003) (lf 9003074085041039229092)) (node (node (lf 29139809902627) (lf 1089543) (lf 29139809902627) (lf 29139809902627)) (lf 102816351084699) (lf 14430134419) (lf 67627415085163)))) (node (node (node (node (lf 1335443) (lf 1071985919098699946) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 14362386518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187741) (lf 134705007206597)) (node (node (lf 270353) (lf 140203773452463) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 12483436602) (lf 129205167022243) (lf 129205167022243)) (lf 869298094524989600) (lf 4501428942933745877018)) (node (node (lf 118209782145171) (lf 2072701) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 125356405981236) (lf 3959873587) (lf 3959873587)) (lf 8486466154191170060422) (lf 1144036915261587614)) (node (node (lf 1302559) (lf 3227925) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 126458199326806) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 135805726941383))) (node (node (node (lf 319495) (lf 110016824881924623630434348) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 17046741118) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697948) (lf 122610110881991)) (node (node (lf 12013707411) (lf 1085498367919587536) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 15436226662) (lf 15906218155) (lf 15906218155)) (lf 15235375299) (lf 990912328639266970)) (node (node (lf 101715631349911) (lf 140204310257855) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339638579237) (lf 131953610063926) (lf 31339638579237) (lf 31339638579237)) (lf 119311039013061) (lf 15369789635)) (node (node (lf 1318945) (lf 3309873) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 16912449632) (lf 101717107974297) (lf 101717107974297)) (lf 8781650092566125297862) (lf 7047274569))) (node (node (node (lf 368657) (lf 139104127590573) (lf 368657) (lf 368657)) (node (lf 3837174995301750325256) (lf 12886007872) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117051) (lf 53332287348821)) (node (node (lf 83417800140907063963435012) (lf 2007219) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 117657945423896) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 121510733455565)) (node (node (lf 50031738740763) (lf 1024065) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424759956) (lf 116561118134336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12175328513094859710530) (lf 486445941139210276)) (node (node (lf 3422855203) (lf 3318163) (lf 3422855203) (lf 3422855203)) (node (lf 4501284810151336230954) (lf 139654889193596) (lf 4501284810151336230954) (lf 4501284810151336230954)) (lf 5704933395) (lf 132506789404841))) (node (node (node (lf 647185) (lf 110621361578709332567638062) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 15704580202) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751483038) (lf 6510288921)) (node (node (lf 7822230220957885309060) (lf 17114783927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849709) (lf 119858042454056) (lf 132503030849709) (lf 132503030849709)) (lf 56630687883331) (lf 53332690034719)) (node (node (lf 1286173) (lf 3211529) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 128656283091016) (lf 105015642841255) (lf 105015642841255)) (lf 5436448837) (lf 9003074085041038983332)) (node (node (lf 55528357437477) (lf 1089553) (lf 55528357437477) (lf 55528357437477)) (lf 846779546229620890) (lf 1744981) (lf 4501501009324950700106)))) (node (node (node (node (lf 1089541) (lf 62129722712141) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1089632) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 9003002018649834406036)) (node (node (lf 1319057) (lf 9372026984762365821102) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 13422960712) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644342851) (lf 122610379350227)) (node (node (lf 7896026202252887867526) (lf 139104664527037) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840787) (lf 138550545711156) (lf 3959840787) (lf 3959840787)) (lf 44535120453701) (lf 1859683)) (node (node (lf 4228112407) (lf 3244315) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542185) (lf 139652339056726) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 9076870068535266394310))) (node (node (node (lf 1368199) (lf 132507057873069) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 1187975) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244535) (lf 122609976631495)) (node (node (lf 14161207443) (lf 1085498367650955440) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 16107315312) (lf 12684992677) (lf 12684992677)) (lf 55530236715075) (lf 53332555817037)) (node (node (lf 101715631349909) (lf 140204243140798) (lf 101715631349909) (lf 101715631349909)) (node (lf 270246767524986900) (lf 109963645616186) (lf 270246767524986900) (lf 270246767524986900)) (lf 128106595131529) (lf 15504007331)) (node (node (lf 87045020344130017658339344) (lf 3309887) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288703145) (lf 131956697071716) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192777) (lf 62129454227529))) (node (node (node (lf 1286289) (lf 9298240007368015970476) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 14228185172) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117039) (lf 53332287348809)) (node (node (lf 99516071190675) (lf 1859795) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 126454038577176) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 139103053766813)) (node (node (lf 120407194837147) (lf 925793) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 130307497681093)) (node (node (lf 12013838499) (lf 3162479) (lf 12013838499) (lf 12013838499)) (lf 105016045559979) (lf 6107586627) (lf 128108474212521))) (node (node (node (lf 1302673) (lf 132507192090799) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 16912539772) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 119311441666201)) (node (node (lf 47832447000599) (lf 1144050110474928310) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766697) (lf 128654135607336) (lf 106114751766697) (lf 106114751766697)) (lf 113812943986883) (lf 52232909938767)) (node (node (lf 6241624093) (lf 3195149) (lf 6241624093) (lf 6241624093)) (node (lf 135802505322647) (lf 117661971955796) (lf 135802505322647) (lf 135802505322647)) (lf 7315628109) (lf 495453140528414758)) (node (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311931) (lf 51132995510293) (lf 4501492001575335968810))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130307900137643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 12483338298) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977645) (lf 121510599237843)) (node (node (lf 1695879) (lf 140203907735727) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 11274616849) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 119311240331416)) (node (node (lf 87421443301523) (lf 8389615675) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855234388183685070992) (lf 102266661453876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127008023060679) (lf 122610245099679)) (node (node (lf 10805813397) (lf 3162383) (lf 10805813397) (lf 10805813397)) (node (lf 9076626847213796245654) (lf 128657088397396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14027432133) (lf 131407277777123))) (node (node (node (lf 1122437) (lf 68726792478797) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 15704342533) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472885) (lf 48934106488855)) (node (node (lf 1812111379) (lf 132507192107241) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 14630469649) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 122610245066955)) (node (node (lf 3246879172297385738248) (lf 139104597278908) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 12550856883) (lf 116560447045686) (lf 12550856883) (lf 12550856883)) (lf 3837319128084159954952) (lf 7181492323)) (node (node (lf 10671579287) (lf 3162407) (lf 10671579287) (lf 10671579287)) (node (lf 3825639449) (lf 131956025983066) (lf 3825639449) (lf 3825639449)) (lf 16040730831) (lf 9076870067985174806694))) (node (node (node (lf 79791760533807327459983364) (lf 139104127639725) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 12080021511) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 9076798002144061571270)) (node (node (lf 29138736029715) (lf 811091) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 92369177608216) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 51133398294557)) (node (node (lf 7969714099905612644488) (lf 8523849825) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (lf 8560262138234951729288) (lf 59930162520133)) (node (node (lf 725166411895472272) (lf 3162439) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 864792845495992472) (lf 138553901154406) (lf 864792845495992472) (lf 864792845495992472)) (lf 941365585509941392) (lf 7584161865))) (node (node (node (lf 1679493) (lf 62129856929871) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 786439) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866543) (lf 53332287332425)) (node (node (lf 99516339658901) (lf 16980549845) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 8412670170696942895236) (lf 1135028616763703452)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (node (lf 252231819058266134) (lf 139650862661696) (lf 252231819058266134) (lf 252231819058266134)) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 15235113123) (lf 3187075) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 14295916691) (lf 1080992019110232232)))) (node (node (node (node (lf 1204359) (lf 1071986469458690218) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 14227767301) (lf 125906229469349) (lf 125906229469349)) (lf 95509714830349899919622172) (lf 121510599237829)) (node (node (lf 927837191354318982) (lf 140203773485263) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 12214255633) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305118368) (lf 51133398278171)) (node (node (lf 118208171548823) (lf 8255266907) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (lf 127008023109831) (lf 140202699579551)) (node (node (lf 14832345237) (lf 3293455) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558581) (lf 119861129461846) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 131407277777063))) (node (node (node (lf 1105927) (lf 62129722662957) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 16912449541) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 423386749323591702)) (node (node (lf 3025491222364862709779) (lf 132507057856689) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 15301640209) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 8191345281055680184474)) (node (node (lf 84122774184073) (lf 572024230268092478) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 125356540198966) (lf 12550824083) (lf 12550824083)) (lf 114912455614601) (lf 7181459491)) (node (node (lf 14966579351) (lf 3211569) (lf 14966579351) (lf 14966579351)) (node (lf 3825541145) (lf 15435874400) (lf 3825541145) (lf 3825541145)) (lf 14966972615) (lf 57731273498697))) (node (node (node (lf 7379382255801213173892) (lf 139104396091597) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2066251531580122365960) (lf 12482723847) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691405495) (lf 9076798002144061472918)) (node (node (lf 46731190542357) (lf 2023669) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 105563317338136) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 68725987057749)) (node (node (lf 7969822190145161560200) (lf 1040449) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 134702322458773) (lf 138550948364346) (lf 134702322458773) (lf 134702322458773)) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 1335331) (lf 3244363) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 139653681234026) (lf 1531963) (lf 1531963)) (lf 5839167571) (lf 128108608659657))) (node (node (node (lf 918828892453732484) (lf 69826438324327) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 15435874311) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7084410014100092207262) (lf 5973385241)) (node (node (lf 6641530511650192507012) (lf 16443416757) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494649641645491191824) (lf 109962437656616) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56629748359235) (lf 53332690034775)) (node (node (lf 981871590655615122) (lf 3260675) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091751) (lf 13422559304) (lf 105015777091751) (lf 105015777091751)) (lf 1053962173398212802) (lf 8707908163813707907236)) (node (node (lf 55528088969251) (lf 1106053) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221098) (lf 14698569923) (lf 59930565173291)))) (node (node (node (node (lf 1597587) (lf 1941613) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 14630469637) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472891) (lf 121510330671253)) (node (node (lf 401425) (lf 9372026984762366017742) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 12885426193) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 4501428942933745811482)) (node (node (lf 118209782210711) (lf 8389501021) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 126455917625396) (lf 3691405347) (lf 3691405347)) (lf 8486466157489772093574) (lf 53332690051153)) (node (node (lf 4228128799) (lf 3277077) (lf 4228128799) (lf 4228128799)) (node (lf 4362543159) (lf 128657222615126) (lf 4362543159) (lf 4362543159)) (lf 5436465223) (lf 135805726941351))) (node (node (node (lf 581639) (lf 132507057873125) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 139271) (lf 127005338443943) (lf 127005338443943)) (lf 9298010295745849426076) (lf 135804653084887)) (node (node (lf 14161191059) (lf 1085498367919587504) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 15704342545) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 999919527894007962)) (node (node (lf 119307817394327) (lf 140203773386943) (lf 119307817394327) (lf 119307817394327)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035269) (lf 15369789603)) (node (node (lf 53328528793625) (lf 3277117) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719529) (lf 17046683744) (lf 106115288719529) (lf 106115288719529)) (lf 1712209) (lf 7047274537))) (node (node (node (lf 630801) (lf 9298240007368016167116) (lf 630801) (lf 630801)) (node (lf 3837174995301750308872) (lf 13422362631) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691372719) (lf 48934106603593)) (node (node (lf 83418980732527781374738436) (lf 2023651) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 119856968712216) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 139103053766869)) (node (node (lf 50031738707987) (lf 8389533793) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002839869819446395028) (lf 117660629778496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 120410416455883) (lf 130307766132963)) (node (node (lf 3615787041520735256611) (lf 3178861) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4501284810151336230938) (lf 6107619411) (lf 128108608430249))) (node (node (node (lf 385031) (lf 132507192090855) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 16107044871) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588483047582) (lf 5973286937)) (node (node (lf 1237015) (lf 16577781975) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 11275075624) (lf 106114751783081) (lf 106114751783081)) (lf 56630687948871) (lf 53332690001999)) (node (node (lf 1946378261) (lf 3227913) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841239) (lf 131954818023496) (lf 105015642841239) (lf 105015642841239)) (lf 6241787981) (lf 1892455)) (node (node (lf 55528894308389) (lf 1187973) (lf 55528894308389) (lf 55528894308389)) (lf 855786745484361882) (lf 51132995625029) (lf 4501501009324950700074)))) (node (node (node (node (lf 73733) (lf 62129722712109) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 15301640197) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 9002984002601856041108)) (node (node (lf 1450129) (lf 9372026984762097385646) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 122610379350219)) (node (node (lf 7896026205551489900678) (lf 139104664395965) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (lf 40136939708425) (lf 6913040483)) (node (node (lf 10805829787) (lf 3277083) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542169) (lf 14630518874) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 9076870068535266394278))) (node (node (node (lf 1630343) (lf 139104127639781) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 10200743943) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211759) (lf 122609976631447)) (node (node (lf 12013756563) (lf 1085497268139327664) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 16912449553) (lf 15906218149) (lf 15906218149)) (lf 55530505150531) (lf 68725987057755)) (node (node (lf 119307817394325) (lf 140203706269886) (lf 119307817394325) (lf 119307817394325)) (node (lf 252230719546621972) (lf 116560715481146) (lf 252230719546621972) (lf 252230719546621972)) (lf 119311039013001) (lf 15772442819)) (node (node (lf 88521357631641) (lf 3350935) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288703129) (lf 138553766936676) (lf 106115288703129) (lf 106115288703129)) (lf 101553901283135817486237712) (lf 62129454227497))) (node (node (node (lf 1417361) (lf 9298226494919463764140) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 14362001415) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117023) (lf 6510288983)) (node (node (lf 117108257235091) (lf 1859763) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 128653061865496) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 139103053717709)) (node (node (lf 102814874558611) (lf 925761) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 126456722931776) (lf 30239992635415) (lf 30239992635415)) (lf 129207314784459) (lf 130307497681061)) (node (node (lf 15235063971) (lf 3244399) (lf 15235063971) (lf 15235063971)) (lf 105016045559963) (lf 6107586579) (lf 132506789159081))) (node (node (node (lf 1433745) (lf 140203907735783) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 17046683655) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 119311307448473)) (node (node (lf 47832446984211) (lf 860217) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 131952670539816) (lf 132503030833321) (lf 132503030833321)) (lf 118210990497987) (lf 69825364451415)) (node (node (lf 10805813403) (lf 3244301) (lf 10805813403) (lf 10805813403)) (node (lf 135801968320663) (lf 119860995244116) (lf 135801968320663) (lf 135801968320663)) (lf 14027432139) (lf 4058752127208773959718)) (node (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 414379549934633028) (lf 4501501008774590709802))))) (node (node (node (node (node (lf 1204357) (lf 131407411962027) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 12885426181) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977629) (lf 119311307530389)) (node (node (lf 1433759) (lf 140203773485287) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 11275477032) (lf 102815948431523) (lf 102815948431523)) (lf 106115557105825) (lf 1794139)) (node (node (lf 100615582834835) (lf 8523833451) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 105565196386356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 118211393151171) (lf 140202699612367)) (node (node (lf 12684894365) (lf 3211535) (lf 12684894365) (lf 12684894365)) (node (lf 9076653869361651826838) (lf 131955623329876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832771277) (lf 128108608643271))) (node (node (node (lf 1220741) (lf 68726792478765) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 15704563818) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472877) (lf 47834326425623)) (node (node (lf 3422724115) (lf 132507192107217) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 14630920282) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 122610245066907)) (node (node (lf 3246879176145877778440) (lf 139104060407996) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 12282388643) (lf 117659958689846) (lf 12282388643) (lf 12282388643)) (lf 114912455614661) (lf 6913024067)) (node (node (lf 12819095707) (lf 3211559) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 138553095848026) (lf 35737953443865) (lf 35737953443865)) (lf 13893198023) (lf 1908841))) (node (node (node (lf 79791760605864921497911300) (lf 139104396091621) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 12080701492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 8191327264458147414166)) (node (node (lf 46730922074131) (lf 811059) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 98966247473176) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 68725718605901)) (node (node (lf 7969822190145161576596) (lf 8523849793) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 126456320278586) (lf 103916265447573) (lf 103916265447573)) (lf 8560262142083443769480) (lf 59930162520101)) (node (node (lf 864779649745649808) (lf 3227975) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 833265998702641304) (lf 139653412798566) (lf 833265998702641304) (lf 833265998702641304)) (lf 1080978823360118928) (lf 7584161833))) (node (node (node (lf 1417373) (lf 62129856929839) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 1106016) (lf 97318121808009) (lf 97318121808009)) (lf 140200551866527) (lf 6510288981)) (node (node (lf 117108525703317) (lf 16980549813) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 100066832859176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172895966150788) (lf 1135028616763637916)) (node (node (lf 120409073901723) (lf 3195139) (lf 120409073901723) (lf 120409073901723)) (node (lf 279253966913847318) (lf 116561655005256) (lf 279253966913847318) (lf 279253966913847318)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 8338730055520019054755) (lf 3219847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 14698602707) (lf 1080992018976014504)))) (node (node (node (node (lf 1335431) (lf 1071986469458493610) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 14228168788) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187765) (lf 121510599237781)) (node (node (lf 1187857) (lf 140203773485231) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 12215001142) (lf 129204361715875) (lf 129204361715875)) (lf 869299194305052832) (lf 4501428942933745877066)) (node (node (lf 118209782161559) (lf 8255266875) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 119858847760436) (lf 3557187619) (lf 3557187619)) (lf 7896134315035445444742) (lf 1004422578034032798)) (node (node (lf 14832607389) (lf 3178773) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 14362083414) (lf 31339772813337) (lf 31339772813337)) (lf 15906611405) (lf 135805324288167))) (node (node (node (lf 73735) (lf 68726792429645) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 16912523388) (lf 100616656707747) (lf 100616656707747)) (lf 7084401006900703232156) (lf 396364601467912214)) (node (node (lf 10134659219) (lf 132507057660081) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 15302008932) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 999920078253867162)) (node (node (lf 119307280507029) (lf 140204310388959) (lf 119307280507029) (lf 119307280507029)) (node (lf 6863008549520194945170) (lf 126456051843126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128107668906183) (lf 15504023779)) (node (node (lf 14966841503) (lf 3244337) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 15704342624) (lf 106115288719541) (lf 106115288719541)) (lf 16040714439) (lf 57731273498665))) (node (node (node (lf 7379454313395251101828) (lf 139104396091565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750325284) (lf 12483354682) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691405487) (lf 9076798001593970114710)) (node (node (lf 46732801155093) (lf 2007267) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 109961363914776) (lf 7449468967) (lf 7449468967)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 1269787) (lf 1024113) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 139650460008506) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 58829979639883) (lf 468429893160960036)) (node (node (lf 2617548835) (lf 3178833) (lf 2617548835) (lf 2617548835)) (node (lf 34638576115755) (lf 138554572243056) (lf 34638576115755) (lf 34638576115755)) (lf 6107603027) (lf 128108608659625))) (node (node (node (lf 253969) (lf 61030076833871) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 15436144742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751548590) (lf 6510288969)) (node (node (lf 7822122132367603810436) (lf 17114783975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524526761) (lf 116559507521576) (lf 97318524526761) (lf 97318524526761)) (lf 56630151028807) (lf 53332690034767)) (node (node (lf 981886983818403986) (lf 3326211) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091735) (lf 125357748158536) (lf 105015777091735) (lf 105015777091735)) (lf 1679437) (lf 9003056068993060733092)) (node (node (lf 55528894275619) (lf 139269) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844221082) (lf 14698569875) (lf 59930564976683)))) (node (node (node (node (lf 1597603) (lf 62129722712165) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 14630821978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 9003002018649834406084)) (node (node (lf 663569) (lf 9372026984762366017710) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 12886089792) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 4501419935184131276826)) (node (node (lf 6715326495144419672198) (lf 563017030879117372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405331) (lf 128654940913716) (lf 3691405331) (lf 3691405331)) (lf 8486466157489704943750) (lf 53332689952801)) (node (node (lf 2080595991) (lf 3211543) (lf 2080595991) (lf 2080595991)) (node (lf 3825655849) (lf 131955757547606) (lf 3825655849) (lf 3825655849)) (lf 5302214727) (lf 131407143297191))) (node (node (node (lf 1122439) (lf 139104396091627) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 1187847) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808193998979228) (lf 122610110881943)) (node (node (lf 10403111059) (lf 8892402629997261095088) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 15704662122) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 1810525)) (node (node (lf 119309428007063) (lf 140204243271902) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538930286629) (lf 139650191573046) (lf 33538930286629) (lf 33538930286629)) (lf 114912455598217) (lf 15772475619)) (node (node (lf 53328528777241) (lf 3309885) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719513) (lf 126459138850916) (lf 106115288719513) (lf 106115288719513)) (lf 53331750412361) (lf 57731273269289))) (node (node (node (lf 630829) (lf 9298240007368016167084) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 13422878792) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372703) (lf 5973401685)) (node (node (lf 83418980840616371454885892) (lf 2023635) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819243183) (lf 10201333784) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 121510733455517)) (node (node (lf 10404224882845128286226) (lf 8389533761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002857884217955877012) (lf 119859653066816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 129206509478091) (lf 128108474425541)) (node (node (lf 11208532131) (lf 3309933) (lf 11208532131) (lf 11208532131)) (lf 4501275802401721630746) (lf 5839151171) (lf 132506789388489))) (node (node (node (lf 647175) (lf 140203907735787) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 16107233392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371806279240076607646) (lf 119311441764553)) (node (node (lf 30238247673875) (lf 16577781943) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849705) (lf 125355600674856) (lf 132503030849705) (lf 132503030849705)) (lf 98530627489893313900199942) (lf 69825498701911)) (node (node (lf 2214830101) (lf 3260681) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 138551887888456) (lf 105015642742935) (lf 105015642742935)) (lf 7315529805) (lf 61029808136231)) (node (node (lf 55528894341157) (lf 10201636888) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 46734814781461) (lf 4058770143806306730026)))) (node (node (node (node (lf 172037) (lf 68726792478821) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 15301910628) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 9003002017000365523092)) (node (node (lf 1712273) (lf 9372022478413690945710) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 14228267092) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 122610379350171)) (node (node (lf 7896026205551422750854) (lf 139104127525053) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550840499) (lf 102266795671606) (lf 12550840499) (lf 12550840499)) (lf 3837319128084159971396) (lf 7181475939)) (node (node (lf 10805829783) (lf 3178785) (lf 10805829783) (lf 10805829783)) (node (lf 4362543157) (lf 125358956118106) (lf 4362543157) (lf 4362543157)) (lf 14027448523) (lf 8781695141208057757862))) (node (node (node (lf 1122313) (lf 130307900350669) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 10201653272) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956087) (lf 118211661586583)) (node (node (lf 14161240211) (lf 1007715) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 16912621692) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 53332555816989)) (node (node (lf 119309428007061) (lf 1148553160883421374) (lf 119309428007061) (lf 119309428007061)) (node (lf 270246767524872212) (lf 117660227125306) (lf 270246767524872212) (lf 270246767524872212)) (lf 8560262142083443769540) (lf 15772442787)) (node (node (lf 106113677910173) (lf 3178821) (lf 106113677910173) (lf 106113677910173)) (node (lf 101716973658265) (lf 139653278580836) (lf 101716973658265) (lf 101716973658265)) (lf 114912858317001) (lf 7047258185))) (node (node (node (lf 1679505) (lf 9298240007367613317292) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 14362402902) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 5973401673)) (node (node (lf 99516339626131) (lf 1728691) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 139103053717661)) (node (node (lf 120407060603027) (lf 794689) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 128655746220096) (lf 34638307581975) (lf 34638307581975)) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 11476983971) (lf 3285391) (lf 11476983971) (lf 11476983971)) (lf 103916399648939) (lf 14430150867) (lf 1080992019110461640))) (node (node (node (lf 1695889) (lf 132507192058063) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 17046757502) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 119311374647496)) (node (node (lf 47832447049751) (lf 8523849851) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 138549740404776) (lf 132504104607917) (lf 132504104607917)) (lf 127007083520195) (lf 52232909938719)) (node (node (lf 10537361557) (lf 3260685) (lf 10537361557) (lf 10537361557)) (node (lf 7010591510958326464662) (lf 14227865684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13758980293) (lf 468430992672604198)) (node (node (lf 99517145063587) (lf 12214255621) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 414379549934632980) (lf 131407546245323))))))
set_option maxRecDepth 524288 in
private def p2422902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240c5ce87070d69310e05f862911ba0fcc1fa8aab14ce286c61f8bb508ce119404685570ac6310a314c0bf1556299c50d8629176a313461e8813189e0fcc1f8832b065a314400c4c4f94ce2aac3148bb5189a30f4409880d017e286c6248c471766240c5ce8563011a119462083f4989b18a45da80bf1556299c50d846707e20fd446f832b065a0064623881118922ecc4818b9d0e121ad2624c41f1829311e5558a1b0aca156c621cb9d12062ecc20f841d00d918a605f8aab14ce286c47f890917662e743148565187e0fcc620c32b065a006261fc8ff1766107c62146299022305420f86db07e6237c35940bf9556299c50d80bf030218a40b38169185a30e461e8bb511fe310c5d98c15188130e64068813057e160c0364629817e06045558a1b173a311c4818c38817f053c46188c1117e2aac5338a1b1552299450c8c3f014205a405b832d017e05740588163173a0fb44848903087231345da8bb308c611942298c15165602345ac8c41101a164c2ab85a70b52152c46788d50e621cdc327892917562eb45c786b70dc60e541b083630d22089c11480ff01f618a403c8ad7130e25a44b38005094212ec25b8c5316d930fe5558a67143630b4624816702c230fc00c832b07da31344068813182a158c5d9808d11fe313a624ca1b14ce30b446188bf173a24244818bb51766315400c832b07da10e4626846308a620345958b59102a20dc41e839517622eac3dc836118921d3262acc5502da060c0bf8173173a240c5d98a1b14ce30b40a78c5707da3134628881298af125446188c1117e2aa45328a1911a6236446f8325063e24a45958b11102a20dc41e8bb117561ee43a6874b03de07dc25b861f16fe131c262805916da25e44b28963000a032405680f501fa03dc5c78ad709fa19ec3254c55973a240c5d98909176a286c5338c2d029e230c46088bf15562aa45328a190326056423381a9034a30541f68c41101a234c46c88df064a0cac18f854b10c221dc4438929165600645888bb1175a1adc2c08495094a12ac3d886e30c9e2e3c348877b0ef21bec3148227045213c403c8b6d130e25a44b38005015a03140618ad718a719f430e4c3f9556299c50d816702c230bc2b28c1510262ecc47f8c3e98a32aac53385650ac22e740468909189f11945da4c4d834e2aac5338a1b05ca023444685ab176a310447f890917662e740b08c14988f2e744818bb312122ed46208aab14ce286c1fb818107c2105420e841b16b201b4588855b0b02155c623816300321cfc406886110ee221c5d88bad1897230c45f839f0f621dec19c8c49843607a40f34c47973a240c5d98909176a2aac533808d111e2034622c8cf1241310e5558a1b11fe24245d98b9d083a15740364c419556299c50d8811101e1cf439f801902d2058c5ce8909187f2ed461ec88f111a023261dc98712f701644b4897a97c70f8c0c08aab1436059c0b48c2317c62ed448388ff175e30e660a8bb29847299c50d8c39003230bc6114c399556299c61a81e718722ebc40688110b560b8c0464c3984360fdc3dc88c3117e24045d9841508362d64588839f067207d457a8231175a30de431877a986b1cfc611cbaf1202308c5d94c3392ca0324618c963000930be39e856510212f8e0b4816707c606043a188a11556299c50d82bf00da163c2c186ab0e0e02345f18857111e204c616c73d0e7e00625f1c1811556286c15f806d0b0616342c7856f02d20f8c1fb88c314ce2aa45328a19082a106c48d8b5916220e7c5f18339067600640f781f70186125430f8b7f019230ae0688c29800a309e02c896313ca25e25f1ca1b1556058460a8baf0f7222fc40a874d17c6079c46d8c1f184710546114be394362aac0b08c15175e241c5da816714ce086c5f18c1f0d56106c3838b11011a07d41168af497c7286c5558161182a2ebc4838bb511a2235c353893b118610e4231845307ba2cac5f18360984b1ee43a64c1f920e2ed40b0816902ce2aac5338a1b183e023438386ab0abe155400c806d06560a1c42783ed1762114c611c95d16b1307e4838bb502c22aac50d8465183e160c03682b31841307e4838bb508ca3074460816102d21aac3758703183e30861f688d31249307e5558a6714360a0c146806d003216345c78b7f0cae18ac27584b5119e249260ec8e51249306e5d68b8f18332db460bc4f10ef13056422884300d9304e2b187070d5530464728928981f0c7c20783ee97df237446c8bee981b14143224c0b898a2db2604c55f0969301e46888cd120e24345da8b9d0e0e30142d586b507d224ea602c8cd126d2ff62f9808b10161cfc40788d5119e1c2c3838b8f17b62e745fe8bb31272248c15883db0529300e11382291803001403c896713ce261a5ffc98700f12ff65bf85cd0dd6202c39e8a6714361cfc00c88dd11b61b0c481862d0d2617fc07a814f018603025fdc31311952fe648888ca97ef12a4252880a97eb17a42f5801897e708c43d04bf1821e192a5f7c2370f412fb6074861c97d703a41aa4be9962a1ec458c4be796420ea45734be597ca2e3c3378b6897cb197432f8b6c97c70e2c1a88be197be2c841cf8b0297bf0e441ca8b0697bb2f745db87b117752f763d587b917852f6e5ec8b7b0cba2dfa5ecc6670cae2e3a5ebc16b000e01b25eac027016205fc0b5807b00d9) (q (ReplayFast.packedGroup 6 0xce4314c1e90ee102fe05f8b7f0c52201c5da43eb91e2119c386893e817f30f45d983eb017e0a2c5558a1b187e160436f806c987f30f45d988e5017e0fac40289208c5330f45d983eb017e0a44149828b1556299c50d8909187e2e742b285630aba18a400c808d00da05a419686db1885201e61e8bb3017e0fac14882930516230c5558a67143631341fb8c4707be0f8c20a841f083600645ac806d1622155c046880711ae0e7c19d80c3019e03040828ad6900f2aac05f83eb0516286c61e8bb3189a107c0368581100d313661e8bb3017e0fac404880505222aac5338c4d18e2119c04685a9126d31c605f83eb100a30f45d98c4d101224e261ec3eb017e0a44149828b1556299c50d88ff12062ed45ce85650ac615743148019011a01b461e8169065a119c0c783ee989b23344914c4387de06bc3574c3d87d602fc14882931556299c50d88ff12062ed45ce856518aa0064616c1690d5d2fd622883ee900f02fc1f58809100a0a444038bb3124e0f6c61f89391769201e5558a6711fe240c5da8b9d18aa24da1f5c0bf05220a4c5558a67143631341f588d711b6237c5fa8629173a24244818bb51766201c4058815107a20dc5d58bb1185a0fbc233846308a602345958b5918e200642f2843912122ed440a8b7f0b262eac45f89370b5a310c61e84bf0e9531c62c9843911b6235c24a84ad187931be07d836298a708941b04c438f4e1ea43cd8bac987b2e3c46188bf1552299450c87b9072a0d8c1b0874d01fa03fc10d81cf000a1e944b38c53175930b650d8a67017e0a4c1f58629173a201c4848bb511ae2ff61f48938900f286c53380bf05260fac3148b9d12062ecc4688c4d1002248a1f5c0bf05220a2c5558a671436310c1f58bb511fe24245d98b9d02ce05a40b0808d185a3054036880b0db216c435543eb988602fc148828b1556299c50d83eb1766240c5ce816702d2058462a8c3d185a01b4355858f10150fae05f8c4307d20fac6268291052622fc5558a6714362ff44038c631252318440a8c15100620f441b815d02fe05645d58bdd003202343a584b7096a187c27d8c0b16fd318e4668938900f02fc6218c4d05260a2c45f8aab14ce286c4308807100230f443b8887124605640b181a9034a2eb446688e300da00645ee877909d612d432784cd18c62e3a5fec0bf18860fa46268aab14ce286c0c18c1517fa30f40d48c6d924631ae466893a97fb02fc1458aab1436060c03686dd16fe0fa460a829114ce202c46a8c2d127e058c5fe808c98c713c45b64c4398861ad45ce8909176a31ac6028c6b14ce2aac05f8c4d18861ad45ce8909176a240c5d98c630d6e0a4414988c31182286c6368c15100620f436f818d175624f449b8b7f08720f94233846308a623c40468b2b16b22f6c1ca83630bfa03d425b84c501822db400c84fb096931b66268c430d6a2e744818923176531ae5338aab017e313462186b5173a24245da89031766318c35b82930516230445f8a1b10c2201c61e8877110e119c5d88bad07de236419680190f621de427584b5096e162c03686df16fe31a62fe86510c8a2f6a631cc6307de234c46c8929100224fa631c467187a317660289249887313405f829105260a2c46188bf1556299c50d8c43173a24244818bb51766318c6338c5d1016205441e883717562ec4634843907ca06bc2318453011a24945958b590b5a1c2c4738b8f16220e343dc83630e9603d407d84b715ae12d400c8c1501b20302634c0bf05160a4c1488c43173a240c5d98c4d12122ed46318c67101620dc5d8883d1756205462e86eb118222fc5558a6714360fbc469832d00321ee43a584b7096a13ac2d6808d0e1a2e3c31586510c2e2f6a633c801126a0fbc632c8d31245318e467880312453176405891918b20f9449988e098b30fbc628c8d91271310e5558a6714361acc62a8bb511fe2ecc62186db00d9313605f829105262aac5338a1b07c631345da8c511766240c5ce86290d6a31563848707011931466268bb5017e0f6c1ef83f705260a2c4618aab14ce286c20f8415083631240368b591622314462e8bb118b2233446788e51276202c5bf86eb10c230f4443839f03261c340d68bad18aa032419d4c5998ba2ec46308c59175931864778c5f8e6e238262ec8771272316e46a880a98b30e7c1fb88c30f620ce419d8c5b10c2202c46a8c5898b722fc5558a671552299450c877b0ef2073c62c88d511e223cc4058b8f165630f427a84f30452064c49080790dba261c5bf89690192259c0024c5991c2201c49c4c518ade2c445558a6711b6202c4308c3d10ee221c0c98bb118a22eb262bc0c90bfd31565bf8b8f1186230445f8aa914ca28643d8839f17b218ac3bd833909ea13cc10d81cf18a9314650d8a6717ea2e3c46b88c3117e2aa45328a190f620e7c3bd877906720cec10d84f509e6073c6288019014202ec62ac0050712259c5958c5392d208a45ff4c5183d2236c4688aa914ca28642f184a716fe1dc406880c91756309e00281f7184d313605f83e305260a2c5558a67143623fc4848bb3173a107c0368c438db21acc314c5ef0bda006205fcaab143602fc31488db11ba0fcc6218c4d176a23fc4848bb3173a107c20e86b3189f1b640364c4d988602fc31488dd07e60fd446d8aab14ce286c2338465187a02344078c491766) (ReplayFast.packedGroup 6 0x354c3508920886712942bf84e6886310cc03384309acb075c1b883549ac717843574cc591ca358465c884d19893586472892512461b7c67a4d5f8172045a6aec3b51ab708dc13a4cb9885232e26acc5890b0a1da26abc88104761e726aac3b50701354e63485669aa324dc49d845d180d346e2868d1a9a9f162c2704d4d802e142c3cd87a1110209026a5c58b09cd352644088ba9a83017402f809f10ba22f269ecd3d10a2214c6a04d479446287c6a2c72f0edd350e69e884f109a3506627806d1a7f10a44924d3d9242248c2138c4e9a77179c35a86ab0c9e02dc36d816a9a731924295864e9a6f067c0d5848e989f1b6c6274d358b56167c45d4d339106170445d4d3188b224ea697c42506a534b6281879a9a57236c30e4cc38cf2330a694c7d10f3933860c4858f19c1349e180848a9a4b13443b74d199a322832691c2fb04ed34860ff8d1f845a09ca68ec22f0709346e43f879a9a33195c6684d17857601b268ac71b04361e72683cd071441344e4af8a189a231c943d88c169a1f1cc44704d0d8b96193a685c3bb19ad32f61dd8cbc9a130c7c20783509a0f32c450e4d0587760c042444d0388020f52680c8c90c0133fe251851099fb10544924cfb909201b267cc4dd0ed133de42688bc99eb21346704cbf91e6116465f4cf390d233c638e877899df1c743bf4cd3889a334a676c2370f3933ae192846307dd33a63858c7499cf14143cd4ce585c20232671c4eb0ef13386427806c99bf0c4c1b04cdd863e0fba66dc325082a0fba66cc4251249335e180849099ab106c1f74cd3864a0e0a668c023003e332a667c7250ef5333626f806c999717343004cc990a601b2663c87d1271331636e8920992b008c00f8c949987177c3254cc188a6303a65fc31d075e0e0a65bccb713f532f61808492997721f449b4cb9884e01b265bc021003e0cf265ac31d07620e12659c847124532c638e802300421d3a657c7030c9d32b61948327003132ae18488ca995314146494ca789ba1522652c83d1245328e27a862b0b3a1de2650c4eb0c55327e28287a0938f26244f189c6993b1c944654c9b89e2148264cc5d50df613d43154c97875e323a64ac5cf0c01324e2ef86770c95324643e88ba991f10942494c8d91ce10944914c8b861a100419c4c898b1601b2643c4c50e9d321638e874c9907137c308835708463206210806c98ff243463ec5cf119531a62c08c7c98bb1dbc3b5858d109601b262ac76f0ed616342704c078b5e301a625c8930b5e023261ac2931025308e43a8812983f1c7c40f87f2980f0b940464be38e7600623fec71f0ff902fe05f8baf1202241c5d98bb5180e308c5f18c5d17c6308c60380bf175e241c5da8901176624345ce8aab14ce286c20f841d00da307c35786b111ae1554634893e983f02fc5d78be31846241c5da83dd12792f8e61a8be311a60f8460f4be3817e2ebc4868b9d186a1a9c0b08907176a299c5558c5508ca308c60389011766286c63f8c1f083610740368415127224845ac88d511de21344288bad17622eac4318c4b042e2f8a60fc0bf175e24345ce8c350d4e301c4808bb3183e24a263fc0bf175e24345ce8907176a299c5558c5508ca308c6314c35817e2ebc4838bb514ce2aac4868b9d18aa11946118c63186931ee14683f4986b02fc5d789011766241c5da8a1b155624345ce8c071846299c62a84651869311e4318bac986b316449c8921083e107446b806d0b061aca611cc07017e2ebc4838bb512022ecc4868b9d1556299c50d8c4718aa24d416f8c21083e10740368c231242160c61a88df07c21aca61ac0bf175e241c5da8c47125e308c4868b9d126a299c5558c5505be0fd435388e112022ecc6038c21083e286c20e806d124221445d5841b110a2ec45f18c35042d308e05f8baf12022ecc6038907176a311c49a8a67155624345ce8c5505be308420a8b59083a106c4428bb111262eb438488611436233c46988e312360fd45d581691846312c10b4c47980e02fc5d78907176a24045d9890d173a2aac5338c4718d216ac35586b111a20f744924c47980e02fc5d78907176a24345ce8c470b561aac63cc8d71275312e05f8baf12022ecc1fb841b07c6312c5884c47980e02fc5d78901176624345ce8aab143631ec623841f00da31e446688d70d5631f62c1892098f302fc5d7890712762ed2623c0bf175e24345ce8aab14ce311c1f683ef05be31e263dc0bf175e24045d9890d173a2aac533841d188e0fb41f7828318f3059c0464c47980e02fc5d78901176624345ce88d311be24a460f86ae980f02fc5d78907176a24045d9890d173a2aac5338a1b0db21b6c036841d180e23646238c691276315434f8c7785060fc2634c46708ca0232623cc07065a299c50d832b0032237c46e88d9017e2ebc4868b9d12022ecc36a8b7f0d6e241c5da88c10e0e157c35a83e7127e16bc25a84b718d1301e05f8baf12022ecc4868b9d0db22aac50d86db00da10745338c4707da0fbc159828302ce02346038922989b17f427584b70969311e05f8baf12022ecc4868b9d0db22aac50d86db00da10744838bb514ce114c233846516b2023462a8c4d119a248c4278c4698eb224449b4c738e6a2382638c883126d31364838bb5126e220c623c95d1761310e07f80fd180530fe56b80cf162130f606185fe900f))) (q (ReplayFast.packedGroup 6 0xc6c6d64dab827e0ecc1ab8dab151d36c60ca8a8703ea2a2c5518db31b620ef46ce4db19b0a07a40ca8a8703ea07cc0f68aa31b66372c54f8a830f822a2c55b8d6d0ca201fc02f805b13ea36ec061834701de005405080b5016215a45558db5146e27c40478db1097e00144b1896512f2016436785ff0b9e2a9c35a87030a3936c638f874b1b62205435b89289b772adc0ca8a870f8207a40fa81f303da2a8c6d98dcb153e2a0c5458d6d0ca22aac6e38dc9096e36c435b8dba9b8f07d454581e911be371a6e4c195150e07a40fa8aa31b66372c5458d6d1b9236ee6dd89249b93065454381f515161f0455b81e90e3e35b403f807b1476017c02d86e31b921a742b484ab1b760d5c46c831d1abe193a6e5caa3150e1f045458ab70e3e35b403f805f0bbe2aac6e583c912a22afc21289250c1a1b54307856b1b91373e35b8dcd896e187a6e5ca8b075e36826e4ca871b8a371e6dd83569b8b28ec4fa88dd06420c8c18e8019151e12d4275850b1566370e112877e9b6736cc6c24dbd9b022a7a6d9c195150e1f040fa8a8b03da07cc0f48d6d0ca22adc51b89f1011e36cc541867b0cf22a6c54f8aab098a36d46de80c30c0618046e0c6cf1b7f17442e98c289b7b026c04c814306b20d5407a810f084a106c1848a8f152e2a4c1cb843b06c536ce0ca8a8703ea2a2c0f48d6d1b662aac6dd8d6d06b2183c4924dbb884a36826d9c12103ea2a2c0f48db31b7310946ce4db786420c8c00c4db58e3e2084263874a9b67016c4fa835106b20c8c0774db18e3e1d2c30185fd104217440664daf8e3e17346d2860101860d526bac09f013a205440b8d749b5b243c46540cd946e27c404780c7019a30a26d5c41b152636a64878bfa9b4f06e454b4da586120c7c465890f15252fae38f88170f721d2a0cac19517d62aca6c8c9e712cd362e04f80990faa14142a14c3b987601e2665c98f01ad2fae6c78abb0fa632446ca4195832a269e6c78aba8c6f0c2c1b141958eea07a455b871f1ada027c04e809900fe01f43d58195102a207c41188210e9222e445e8abf10c2227c3ee8923124218dc6cc826c8eef027404d839f072235e454b463787ee2a6c3d582490e3e0e2c131877b0ef2073c27884ed15461ddc36a8679154e2a0c48689a7119618dc54583b108362a3c1898a928c6f0c24478830b061a2a3c5498463071218dc49d49a7946e27c404788c90bba00144b1896512f2268402c81f90efb032c19d4777953613c455188f109d61adc3288a9f1b1617f42e5864f026e1a120e9c0cf199506560f48ab70e3e1d0c6b6809d01321d2c25b877d1536131454f8195071609b410d81d30ef514764a58ac283a70e2c55b809f013a026c02f805d10c221b445c8ac310ba074c547839507222a5c6478a8a83a70e2c479893908b20dcc54b839f07562a2c5f58a82832b2adc38f81e9096e1df454d84c5153e12ec04e8099032a09b410d877b0efe2184436887110de13c45618aa30cf223c45558a83127210e40e98a8f08b236820cacab70e3e07a425b877d1536131454f84bb0e8635b404f809d00be01740ca886110da21c443788b91586217428e877f09e22a8c33c88f115562a0c49c84391b4a074e51b89f1011e0d841b381d3062e03e4600451d90da2b0c437887110c207a432881cf0a3a2a3c3bb8439134e0eec1e08a8b15060c2c6cf83628eef1ddc4368ac310de218451b89f1011e364449e88f10dd62a8c6218630934f01f403d843908da269c545841b063e24943078356934f2a3c51b89f1011e0cc418583c506c619e46218aa28a3b092451b89f106b623cc1d883b5045624e45458a97134e10e423189691526259c487830d07f20f5400280a50675065632887790ef613c428e84ef154619e45558a83032a36965478da3876a36864af8a96832b367c093819503722a2c1dd8a969b3f28dc4f8808f01ee03e46014195861628dc4f8808f06c6049c0928195018a300a3bec09f013a02643ee88bb04e2150c430821b09d61df26b6cd6d1b3b2a5c6cdc95f1555366610d877a9b2f0e7c18683f90671364643089389923027c04e8c909b1713142788aa30e062a9c55585cf0d7217f26b6cd8511ca2a7c4718aaf11ce2a2c55b8d6d07ee247420a8a931b1636526c6c97900b1362e487871f119a362c6c889389b170c34468809d0136362c21c8d8c9b1f256c5554d8b861a243c38f809d01360f540a78d8b1b1b12441c5833b0672033c0fa8a8307822a1a6c5c9350d5e31fc5534d6d956e36144718aaf0e3e239454f88e715162344466809d0136362c21c8d6d09260e2c6ca845308b236445498a8f10c224d418683631b1a232c07a8d8f0b9a13ac3278aa29b2b2b0c6c9c94b155535b6483890f1ada2b0a6c8c453126e2a4c1868c7f11962a9c2e687031545363e38f809f013a205440b8abb117a21f43d3877915653636547871f15162a4c1868c7f154e232c2e68aa3013a026403d87f31b02152c54d867b1506033c1c78361067a086c0f483c704e214bc69d4d8b813a026c2474d8988a6123a6c3c5cd1aed361655f8d8392a22aaa6c0c7bf1acd35fe1888c3192ca30c26becab31af713c43154d799ade2a3a6bbc0cf0bfd35d645e8aba9ae71e9c04e8aaf1a8235c63dc8aba9adf11642484d6d88a62a4a6b5c0cf067535a640f8d67898a1d2a258c8e10962) (q (ReplayFast.packedGroup 6 0x1d3a626c09f013a22ea4e3c9c700f13106067833c97c708943bd49cf83ea0ce24cfc837113d1fae3368d768b7b1cdc4054595813a026c1c58395191e2a5a2b9c10f029512c604e809b192d06ee03f807b0e26017c02d86e91bce2a7c55185cd0dd61adc03f807b15561c3c6ef86530d3a1a7c2b984b111aa2364479867f0d0206ec31680f50ca6026c04c8d73018636b40a141bb8242194c2e686eb0d6e28ec4fa85bd0c5a35cc07a80c3018200640e681ba8ae701ec03f870f0d3e1a7454f8aa31556377c37586b7013a026403e805d119e35b447388e3123224746ec867f0d02202c4088121110e319c14a8017039a07640ef8def0fc209b41dc81ba896301ec03f870f0d3a2a7c5518aab0ca6377c6f386eb0d6e28ec4fa84b111ba19fc34085730b2a0c8c3f5459591ba194c37586b7147627d42ca8a8f06521fae2de80188b2b048446e86530dd61adc51d89f50b7a31042ca45bd8b9a3134315459586b6194c2e686eb0d6e027c04c807d00ba2a4c14a81bb0c5617f427584b70a861e9c2ca8ab7102220f4557881310c2221c559871d044e1dea2cac72d1b5115ce6ef868102422a7c33f8aa315561bac35b81cd06420c9c0ddca8f1516146432985cd146e27c4047862d0c5617f46b980a301fe125c068800512c625944cf89cf1b4211e40dd871912b615cc2ca85bc8963379c470871b00f601fc387869f153e2a8c6ef85cd0dd6027404d8a3b13ea36745f184b10e661cd43988019156e1a046c5813f026e0302258c6eb153e2a8c5558653156637d454d8df30f4e377c2e6809d01361a043f58dd90fc20f042488493126a114c48f84b08fd72abc559871b0136026455b80b502ee37746fb814307820edc1de8a87151e2a2c112830b0ef6232c3f5874c9bef027404d807b147604dc6b7811e9bbb004c00a874097c7238454f8aa31556194c2e68c610e5e2f8c55780b51bba03026fac5cd1af537ce04f80991bde37c625784a90a8537be04f809900fe28ec02f89f50a2e139c2a14be3947627d439c8be29bdb22ec45e887d108e2acc3d58aae9bc3250455f4ddf953e2a8c32b8de10b9a1bac35b807f00f62aac389895f152e377c5418ddb1ae62a3c0678cbf151535e604e809b07160e646bc4ddf8cae026c04c8dde9bd70ba41294de181ea2a7c55185cd0dd637826f4c6571bc9379e02f805b0d361b8a6f2c5cd0c59377e6ef81449bc719646c34de18cae18b26efc0c31ae5377607a862c9bb703ec31644b1924201fc03e805d1bb60a540f181e50962202a6edc07f00be203c406869d0966159a6ecc09f013a21dc41b88b89baf13142fe4dd58b9a17f26ddc1dd11c136be36a86aa81e71c7c40b874c816b2aac55b8d6d02ee02d454180f3153e1c7c6d78aa30cf62a6c6d9c7bf190d36be55b8d6d02ee02d454180f3153e04fc38f809d013617344a5895f15862a5c6c5c49108a611645498da9151d03ce6c18abf0e3e19f43078a9b0f7e36bc3a640b582ee36ec05a80f29ae717342ff4751982e2aca079c743156e1c7c6b9874c816b1d0c0908db30ea235b455b871f00fa017c02e805b13ea248c49288590c1e2a7c07980ef0026005405a832301620a5c1f98a93121e362c47088f311e22a3c5518dd3862637362e688ca9b171d0464887d10d091d466d987511b1637326e8c23d0f49373e11e87a09b9b35b44924dcb8b9e1ae42ff4d8b80be016c30786e28ea336ec0908177156e1c7c04f809900fe01ec02f874d0ea21e9c3e087ab0f7e12dc5438ab31536362c2a186810e2613fc30786070ad21aaa6e3c5690d6936ee6b68db3102a2adc40f8923157d36ce09080c3156e1c7c6b68651013e027402d89f51b76205440f8817157e2aec6e38349068e10946d98a97129a2b0c49088b90d6e183c430887d153e03bc55985ff016a02bc3bc85cd0b9e13ac5518aa7195f23c46574dc787ee030c0bb8dc69b770fdc06181771b76371e54583a5067d36ee55b871f06920d1c3a68db3813a02643d387c104ee2a1a6d5c86d0ef13696189836299970ebc249419590c21dea0bbcab70e3e35b40ca8a8703ea2a2c3e08dab1b6605dc1fb83471b362a5c1d78425081e2a3c55f8a931202207c6d4874b122e172c6e741778ca236c40ca8a870f8236cc1c58dab03ea2a2c0f48ab70e3e35b40bb8a8301d20ecc1de867d06ae2a3c54b8a9b0612237c18f8da51526175421d8953154e0d8c1b08abf0c4e092c36a8dcd0a4105de3288db1032a2a1c6d9838b1b5617cc0fa8a8b03da07a455b871f1ada28dc4f88dc706ae0c2418e8da5151e175c2ec80fb06ca00146dd824b12c6049c4b2817719953726261874a9b8f065454381f5151636cc6d880c31b7603ec54783af1b3936ee1c58651013a026c092812304962aac0dc8a97075e2a3c1b38439091d36ce6d58db10c46065454381f5151607a46b686511b762a0c1d68db306a20d64184831d01862a3c07d8365049604926d9c195150e36cc6c24dbb8136026403d8a3b01d20d540a18323063a047a6dcc31b119536ce0fa8db9151536ae6d88195150e1f040fa8a8b03da07cc55b8d6d153e36d46d58aaa9b5f20544904dab8e3e2a7c2e68da50c4607a432886811b5617fc06183551b5b0ef46d04dab8e3e17346d28651146e27c404786cd0d9e2afc02c897912ca258c6d58daf06a212fc20d80051526) (ReplayFast.packedGroup 6 0x2abc38e87ab0eea027c04e809b013216542ff8e450bfa030c25b85430fc20f042498491028635bc212843901ea18dc5474e459bb235b40bb874d102a248c1fb8425082a2a2c5498e41861a0ce22cac38b0b2a35bc5474dc5955e2a7c7208ac30e3a1eac3ba85cd0c4628dc04f8099011e01ec02d8a3b13e201fc2fe84b7098a12fc7018a9b0a82328c3bf862f0a2e086c07a8c43002a17b42558a8f0d6a3714479816b1c87118c1c44e418b9a1bdc2fe84b71c0618aa71fc30b18dd380e04f809909d613c47014e3d87ee245a71dc325071136de4fa8a3b1b6d38e619288e09b8b371465684ab0d6938de38e87af191d25e633b89789c6b1c944368be29c3f2a8c09b8d94981b0c2c1c88362826f363c55d851d0bce06ec03d807f00be1adc4788d850daa37646f68777153e24ec7108ab3087221842778c0d152e1de43bd84eb0c8a193c6b68e31026e118c1ba8d3b11c212cc2b4413781ea086c04e809900f628ec5478117072a08941b1867b026e2a1c4648a9b04ea387c3ec8aae981b388443088f1127611645478779181a13ac07a864e9c63005405b8dc6994f1eac3d98aaf153619dc6534e2f92a22afa713c0bd02d537ce0678602995b27d451d8cac9b8b01ec02d8325065205aa671c72f192f0c7447588e0989b0f042444c0d927616546f9451d80b6017c3718aab0a3a38324bcc8f518191d460fa833c8a3b2aac0dd87510a3a1dde43e8d788ea32aac4bc8aa715661ddc3a88aa30baa1bb432e899f1af62a6a4cfc09f013228ec03f85470a92133c28b47518eee31344308ab30ea22abc38e87ab12f206ec2ef899f19c638a24cfc777133e38ba3bbcab30ea22abc38e8e2f15562a9c35b8777192e2a8c478851c992f252c56188f31bb22a3c55b890d1b8a36823bbcab30ea22abc38e8e2f155623944bc8aa7037628ec03f86b71c62252c561893b1bb224dc55b88a5121a248c1fb895f152e109422c845315162a3c3bb830b1b8a2a8c2ef8c971c4e1f742888015002e12bc719c32f11c137162ea86ed1b8938c6555894b158638bc55588e5037624ec49b88a5124611ec6d0499f813e027403e807f189a267c45e4e2f80b6017c373475180b6017c3a886e69c5b01041284ca78f4e1ecc6538a9a9bbf1754376865d0c551d463a88aab1bbe3832653c09f0132329a6efc09f013a377a715c5bb0a3d1d463a889a69c5323c432247518ea221dc6ca4751908e027c04e87510f9622f23a8cab7108e21844bc81bb013e027403e805b00fe017c559889f0e4a22f437187a70fae2a6c3a88779154613ac4788e278bbe1912712c72f041a1f3c3b74e23896e17f2710c8f1126d387e3288dd69c3b004c00b85f09c371c7c3a64e1986be1e0270bc36318860d822cac38b0eee16545454989931201e23a8c86110fa13bc3a84e1589e218ba709c7cb0ed112c61d58399074a2a5c54784b11515382e39688ca9afb03ec6f249798ca22a9c0dd805b00be2aac37186e712f219e433e8aa315361754376894b1586256c3158abb09e235f45598d7991de24da4bccaab12f235e26bec87d1af935e65418605155619440dd8d931586257c4ad8a97157635e46f68e0b11e623c45478aa30baa38463768dda9c1734c449b893b151e218443e84ef0872114c5598a930ef20c4c27583630c9e03ec5514ded813e02743d38dec92f325e428e4e078baa18b26efc847117125e60dd8e071526382c31c89791bbd383e0bb874c9bbf24ec21c8ddf1a6236826efc0f51b4a2a3a4bccddf12f22a3c6988a969c1b256c55d4e0b954617543768aa301ea19443164e0781ea19440dd8e07127623c45518e098baa1bb43164e0788a6368231bc637151530362ef8c0c9c0b00540b48dc69c07150454d4e0181ea0d8a6ffc8290e9537f647886489bf707a43a64df98baa376a6fbc5cb11c137ce21c84531b4a2a4a6f7c401122d379e1128364837706ec6c24dc58d26232c0a7830b06262a2c6608a9289df21f443b8ab30e4a2ada0ddc4ef037601fc03d86d50e1d13be2778ac31b8a37826efc09b01320e2c1c8839915162a0c33c80e9029937160dd807f00f61b5438844ef89de269a6b7c09d013635ba6d8c8631b5b1c943bc4c358e7e30d26cfc30b0671362e21c893892cf030c4b3498781c60d5a4bcc09b01320e2c1ca83ab151e2a0c0878679029525a61e180e9079113be55584ef1b41259e25b861c92cb07d464244ef80fe017c381805b0dce37642b58ab70376239455388f10bbe188c04f809d013613bc62688b912721e9c40a891f108e10e422c845309262abc5478a9307161c7c189896515661f4c54383630e9a1d2c07a8db103ea12dc3258a8b0f0e3714470496586262abc38f838b121a25941e083bb15062a2c6c5886f06c20d8c46585db1b3d25966298a8689df1c0c553805b00be1b9c6ec8ab7121a2aac37586b7146e27c404f809d0136023c430893510fa12442478ab307160fdc48f8415084a1c9445e8a9315161e9c1868d8b150e325c3eb8a9b0cde1dec3bc88cb06720cec1118225043e13b427785dd03e22a3c00283b712c6259c541896512d2032c4bc898700b201e42dc81b50e31362e18687a7071628dc4f8808f0fba0ed41e08a9b151e2a0c3bd8779119613b427785dd1b3e300c2218362992f2abc4e78a868377017c02d81bb1b2a1c0c3714c8f83ea)))) (q (q (ReplayFast.packedGroup 6 0x12a026c0250099011604880448087024402140478122011a022c02f0089010e0178042808f00bc023408d93da0232008c0110119003e007808c801b0034046401994ee006252bca5f0031294e52d8018949f294c00c4a4b94960062523ca7b0031290e5338018947f29fc00c4a3b94e6006251cca57003127a6523801893cf28fc00c49e594de00624f1ca6b0031277e521801893a7293c00c49c994c600624e0ca3b003126f651c80188107020c00c40818102006201ec03d003100ee01d8018806f00dc00c402d805a00624d8c9e9003102160428018807300e400c4059937a0162002c9bd000901e64e9807892ff277c4bf496f93be25ba4b6c9df12d926964ef89c89347277c4e0499393be26c24bbc9df12ed25ae4f1896a9323278c4c9497593c625d24c6c9e71345262e4f38990930727944d24079931a01e24bfc98b00f101664c1805892fb25f402c496f92fe0162002c96f000925b64b6800492d725ac0024c7f8e3e31fa641c02b1905359e3d68d669a9b00446a64c438062310a601c0331805338604d8ce09c6317bc7184e058bde38126a8c03d1aa107ee01081fa9cdb1c747364d65864e35926a0c09d1a8134464318d1090d31ea44344cd991ce336274fc8ef198d11be3e6846e9cfb0c9c73e4e7f91ee39fa734c3b71cd1335618f8cd499c723dc67149658f5e25926abc73b1aad312e01e8c4a85db02541764c238e6e308a06ac01f01a9035e00f80d685d7025417541f9804207e2081c031020508ae019822a89ef00d427b44f9806a13e2265c0230995132601184c8808b00740224043803a010a023c01d008d034e00f80d2983f240460f4e85855e3a7a731c09d1de5389604f8e629b8b23ac7124cff807a33fa6a7c02b1a9d34c64798d309a9700ac6a54d5f8072357a654c8f51951172604f85c88a2f00f428b450f807a143a289c03d0a25145601e85148a2300f428844e580561392027c037009d171604f85c48b8f027c2e340ed804e03b2077c02701dd03c601380f0860b02741824303813a0c0a0e4c09b0391012e01b804a8397026c0e5404d806e01320e2c09b0389301e01e8c06822f00e408b41198072046208ec0390239046e01c811a848b00ec12242418076090208fc039023d138601584e0860f02741834219805208620e3c09b038d091e01d8246848700ec12144e78056139a271c02b09c513a601584e8842f00a410b42138052084a10ac0290429084601482109343026c74249638afe3712219c02b086507ee38e87270e5200140fd896313ca268277ac6631bb53bce15683069de301ac21b4eef8092052a776c5630d553bae2b188109dd316fc2a04ee7882a33842494ee58a1a1e92749ce9308a63aba75ec4f11d793b8e41b89229dc3070c2494edf8b62168c45d4edd916a169445e4edb8ac61cdc444880a9db3158c2d94ed7971225445bf4cb391c632ca652c8e319493b5612d85429da701240a64d1b91ea346a673c8f519cd3b4647a88e09d9f05f42464ecd91de24e2765c19d07dd3b260d483ee9d273a547494ec78baa2dea670c92319c22492762c839107601b2761c28b07d93b064738922930b261403c4e9396fe2e2c54f895b12a22e1c5c48301082a122c24783c11d0a3a4c1f88c5911a60cac16f887712460acc14b4ebf91de24ea67dc4f119f536b62788dac85a30b441678360930301644e989809d7b1bf475dc5d50c553ae6462874a9d6f1af45be4eb5916a162445d4eb383461242758c0f506c93abe74a8b8a9d5b1c745c04eab91c634f26c8cd9100093a4e749848e9d530a441f64ea78826070c2464ea5882a248a751c81717093a864ad8b7e9d3f076410b4e9d8092050a74dc1e103be0fb274cc2af07d93a5e443893e9d2b252c5bf4773844e1ca43bd476d8eda233c3b94e939d0a0fba748c29307d9191e46b86469d1f25445c44e8d896e1d3a745c4fd0c893a26381893e9d0f179c4704e85833a05f40e24cfb99f61de2741c5d516f933ee462862e9873136c3b4485787ea0fb40c08c389097212c67d485590aa01ac42b4e81831a24924e2c9e5138921a638e88690ef539fe11b83809cfb08f41c44e7b80d2019c42c44718d560afc0c08c6900d911be39785030f410e1e238808708dd0dfe1c388d906fd33b647b8cec9cf303ec3184dcf8e7623dc6e74e7785be0a5a73ac8c3067139ce36f86dd00d939c6034806b085d39be3298dd49cdb1eac3bf4e6b86aa0d440c580ee9cd3115c08583829ccf2d241fd8b5e98ab3154732c02b0edd398e2c485c49acf1c746b34e61862610ec1b04e5f84021daa672c03b19c938ee2318e3a9cbb221472dc4651271396617b8e57910a22ea72ac02700561872729c6651ca3173c6eb4e4f88d624ea726c30d06162c7a725c46b1c931c3449d4e478356193a722c015002e38ca6f0c71d0e3e2f024c2c9e51309371625285689adf009c0c58cf48c6f040455f81bb156618dc56188ef129e24dc4edc87d157518de0808de08b2b27944ed410183762aac0808ab31296256c56187771575040670f851d0daa2a7c2e6862317b62aac55781bb146e023c4f886b70f561c746e28681024216542fe84bf0bfe1de4651877f0c5e18ac1678c4301461be403c81011316277c4cc459589d62aac6d0851d0daa387c31186b703762aac5ed8dc50cfe1a0454f85cd1b2a) (q (ReplayFast.packedGroup 6 0x196c2788779118a18aa82fc4dd11d21da282ec729043e1dea82dc4a520b315fc27150578d5e409c30f4cf98f9a33e282ac4f10a3d414e4ba897ca0a31cac465504f8e5625aa826c0c30c3d412e2ef86770c2d412633c861a858f0b1c129504791ca178436a861a9943173465050458afe1aca821c4dd0c3941062eb862aa07f05240a58185038d40f62e6862aa0770ca41938a469feb0e843be8ff4a07316842e3502ba0561aaa81bc8350ed140d63b88a77102140ce2f7832911c140c63e5872f108e1daa817c6bf02a21a4a816c1a9018140ae0d486b2a05308fc3d2502782fe02c4076502591d22ef27c1c035005e3e0c52a5023844a337a810c7cd19cd407e471883d125140762758522a03707ac19e5019907a1dc23bec30d07fe1df280bc1a30e2540564188a72a02715f42e2501195160034008800f13d1403e32e8b9a9d6f1b3475b4cf98e5e33e2806c1890299402e1db9009821e23e41c14de781ea379a803c71d0f5e1d3a802c011001a400e00789dea003028c2ec862c9fff15742e24ffd89ba1db27d4c8f91f513fee47484dd0c2d3fe67208f951fef07ac6144ff59f2a25ea7f9c59b0c553ef647286d5124224942f08fbd08e13fc6492892310a6313a7f7c7d119cd3fb639187211b213fae4368bae9fd31f5c45a4fe78ba2174c6c84fe583be0a527f1c04504a13f862e68b9a9fbf23dc0878fdc9bcb1bdc6f24fdd8cf614143254fdb847a14347e54fd9898a1802167c091012a0952164c2c9059e093a7ebc49b1195315e2e98c569f4f23e47d34fd58e3e2e527e9c7bd0e993f4639f828910193f3e18683ff01a20cea7e6c1a3091d3f2e008800d00753f262dc80410a493f1e39787cb0ed53f160fa8e409f8707d43a94fbd885232e4634858d0d663ef430f4471924a248423886ae9eff3ddc36c86db1efd3f0660a89229f7f16a44b14fbd81623ca27ddc72918013ee636786cb12f53ede1d18f95861a3e522fbc33d118a17dc3a74fb58d72173c6bb4fb38ba2174c6184d778cd235da7d8c5dd12d53e064728f8093b320cc02c89d897e323e45f84faf956229b461d4fad8f922dba7d5c1b9024d259e3a7896706793ea62ef86791f4f043c3244fa58e563e8e2ed88ca9f43088c10f8c009f3f0fe419d4f9d8cf2185a7cdc85312453e663b78769057a08426accd590b893e5e08783829f2b0ff40f88338938b27144df4f938bba176c0a98c009f2317544654f8f975e3e3638f88ca935b0b144d682ec9f1703547c4c96d13293e1e40a89649f0b05546144f838b76148a7c0cf770dbe1b747bfcc151972248a7bdc6931ef61a3a553cbab17221bb45cf49c3954e0044006800f13910016265800513853df618688ca9ef718ac3168f79032e232c0ab830f12d6266a7bcc71d0e463dc27bbc921124a10a460a4f75864e090a7b9cc69096a16342c5892093971c8c390871d006a17f46b984c50192272a7b8c0350b2e272e27c800513953dbe36584c70bf93db65d68f6b8e3a232a7b4cb0f0dda2c327b3cf6707520e7c5724f6795d60e8c5834f659eca0e5c1d18b029ecb2b941c88ae6939f0fe44e74f63921624245a04f61850a203a7afc70b0e1a00427aec5a30b5a151a7adcf33095e192a7acc29310ad3d5e4a98a469eab23b4075842306a53d4e7a98ae7075a2b227a9c399072e2b127a8cb31103e2cb27a7c3ad008209527a6cbbf0f822c027a5c1a303893d26425806d09be1dc27a3c2df05c6079a7a2c23b0f493d0e1498ec510193d06762880a9e7f022c2d48f3d902629ec14a4f3b8fa21e6a79cc90512022d2279bc5ad0b5212d279ac081010a1c3a799c03d0072192a2e4c5a30b9115b62d4856c9e6316b428b4f2f920624045d14f2d975e1af45d14f279e4e3cae5e6881f177d3ca60d4816a9e4f2f3478f8bbe816b02d45574f259bc23c8e40f874a9e4328e44f18f1f8e3e1d2a40cc8191792207c5dd4e658052399278ecbbf16022f1c59b871d1b853c6e014802706a93c6639f8f178642238278ac08501021c4a789c90511fe2d3a788c5e30e7a2382787c1ad02313c36786866f0cea2b5a786cb6d0ce62b3a785c4d90a813c260d6811e9e0f1ce43cd4c47988e2eba782c35306b20c84109404f8132013a40cc81910522ee2781c00700120cba780cad501f62ca277bcef7171e198c56b4eff8c3a063430b4efd864617944704c8383761b4c6414efb920624145a04ef9855a203277bc65d0ce62b4a66dca3f0cba293a269c4a509a6336a779cb110cba2c32742c06902d539f6014802706b1398e01e803b0f49353638e822519e7232c3bf862706c9336e4058a7b10bd29de0ec8a76996307d46454c838d3a1b5c53d806c94ff0d541a982bb0425273e186839b139d29ee40582b3102529de157821087270c4c21d839318a529ce0f98c8494df23b46414a6b8e723532533c6551be9295e3d48cf294a71eac658401994560062527ca1314ad292e5078a52948f28245274a439402292a517ca2f148d28fe50d8a42947728cc51f4a39944e28ea50bca0b147127a64fe89e893cf27dc4f349e5944627924f1ca1f13c5277e4fc89de93a728144e949c9942e2722531c8f71cf9297e2268cda811b27d404649c193ea27024dec9f3137900de0128036805b27ac01649b1803626c252dc0291d0927b61698e62809f0094027404b804a) (ReplayFast.packedGroup 6 0x44de01580290f4e1eac3b78a1ea22723340058009000e0e44185845d00c2009c0128065226e27dc0e0893b0e1206b40a183c113be442c51788e311ca287c37191130f8207d43a68339102a0fdc4935137919a117449d86eb1de944d63de9078a24f27d48938bd72257117449d51278b9600ac013800b0012001c46688f1142617342ea8a4b1392187c36a9125945e442e4a88a1a97af002c00480070e121c345eb49f593ea221400580070012449287ec36b001600240038901121e28bc89989d2a14b002c00480070b9e173488549f59402018c004808d110616c42d785ab11222234123829713ea42940058009000e2794513886106d6018c03290fd2256216c8998a05121e002c0038009224d44ce2299131882a0fb2897c36b004e00a4896c42506ad3c6e1b5838b07223c6c4fe512b8e4a00ac012800b0012001c014876d0f4e44a451788e30ee2248c46a893b08fa11ec1368be313bd43f60058009000e0c4c87e845313a544a64808c9ca14b0dac0318061005601940038029214a05ac229893b07da2354466841510b61dc2852c5cb0016002400390a50d6a23c45ebc9c90baa284a4fac08d111a289c0058009000e220c00c889113ca01940318859052e16c44fa8bd71402002c00480071276233487e8c9d1202243c5178ea513a543f61b5800b0012001c189830b13a627f420783ec97af172c015802700160024003893b119a23c450985cd0baa292c4e4861f0daa43f24fac08d111a0194031889100160024513800713ca16ac2d785b1140227d40308453126228145eb8313121e3274852c5cb13ea002c00480070d6a27242ea85cf149e292c852864f0cf2045a893cc9d13c90dae004800b000e0dac892c0192247256c50d512185b20c1288fc3a51ad5447632b8d72a23705ec0bc8d72a23319ec32451179f72445606885fea227002c00480070e3e1c7451c8887144544462e787eaa21f0f047a5510d87be0a52885ca4f0e062722884d0fd0031441e64e8a26a20b08cc22a837ea1fb253c51750fb8c3a292a87cc291101943c62ea85cd1e07272452586d50c3d39964888f8d144d282638f90f886d72824732800b0012001c46c830921fa28cc1b5887d110a220c43b89e5011a289c392845d21f624ea1b5c8d9001600240038937127206bc21c836b1e06116c50083bd011a279c38590f11425440e43a8fee8e8b232c3a285fca2030cf43a486029ccb399487fca3321fb252c50d4e659cca43f47818a08a1fb001c005800911b20c2449c893b10fa2214441887713ca0234513872521f71c343848a13139243e62ea890d11953c0e22984591e05331e22c8cc69c3707d470d50f58f8207d43a650d5835e06a41f84a099412257c50d4e7d8356050a732ce65146643547328a330016002400388d321ea39f287bc30104ed43d621290ef928228ba86ac94d1411399646c90d51cca1c2c3868a1b011a221449c845b21d7257c5044e65a1aa002c004800711b2237c46988dd127624dc430887d110a220c43b89e5011a289c0d587250c92193c27585110a5e399450f87ab0ef14356875800b0012001c18e8a0111b20c2401380251426435449d8937110a220c046845d034206ac5048143072a31bc4f350d5942643ac18e8a0111a639f446c8061004e00940038f0921de43c44fb814321aa11fc49c90f3910a220c04650f1861203ec1cc8362a1df1bac509800b0012001c01380250e12068c66d89c902861754876cddb13cd43ae18e8a01063e28140058009000e236421c8445146624e449d887d110a220c43b89e5011a289c38687090e4a284c4e485d51b5143a63cd87a111020902873c7210e4630c2872c9390e1a1c2c22d808c8cb3173432c8ddaa1c705340a4819f038d438641b880aa073151481c854886e70dcc3d250df834e1ad286ec0d121b7131c25f8c289afb194c6be50d991123cf286bc5a90d6543560d181c6a1a707dc70d50d1908220fc03650cf844a1c9c1b280fd12d54336034806710b9432e27887b78f6e1dfa864c4ad0b42145a863c4f309ea3002862c42b085a01b2644c923124210ac2168c889a2f248c490876b031e345a861c41d083e39cc036858d1241430641a88b2a17f128c28b50bd83060fca85dc3ef05620fd285cc8eb041a1daa85bc8c7067142d61d98ef6a167118c1f650b191a63a92857c0bf12222d0a856c905215702fc5a150a99556003c0068a3e984f07bc61350a78e460c3c46550a59aa21912684c3bd1a11428e478870b112224fa850c1a5022d0b361b182cd06c9427e06283110675333630d861d031e3332640cf55190142760248544986f1c9461b4f3d91ba3cf284dc00f002200e284cc8750f393f161d18fc4a12f137c7095095812e02442928a98a127211c848c8e31241423e0fa87c11c35423617f848ea117173c349508985fe22e2812c8e52049421e3dc8af6a10b0adc18250838cae40f2840c727119541fe15f842ea0fb14a425184e2a0f70fdc720507983ea03ca83bc1f504a133264288cc8a0eb0b3c0fa8aac9b571c946d540ad8b9e0c340648155015941ce46688d10c8941c601a80310c5d41be4b88044a0db0114162c25504a20b14176506b8d321a3c0aa81510d8230a2619c30d1f2a3f3c19e8c331b1941a61fb848ca0431cbc81050678d8217f2832c0cf0ea1418e0678600a0c3))) (q (q (ReplayFast.packedGroup 6 0x1e922ccc8370032239c18f8599000e274c184883d13c6270460a88450106021436f8c4f149628fc4e48d530b9e244479e894b119628ec38e888713c9286e26384bf184d16664a7895d145e3364523436b8c5e1664316412384460b243bd408d800e00ec01c830906160c3452189d311e6390a015c1ef061e0cf200dc45900170ed41bf400981f6048a003d0ff0036002c004800711e600ac50d912312be28ac6638a468057006c479802b0c460dac0058009000e286c891895f011a28ac52383b7076a34c422c8f0f12720e244428242811b002c004800712be252c523808d14651f0e06787c28057286c87580070016002452791231456286c00d894b146634c438690f3005544be39b888b21f1449e4438938a24b22fc3a65113834a0462885c7d319d9439647288e08f871f0c8724405880a07dc19f510789e21754376862aa1fb144432750fb822a0e224f9c9f30485023600d836b08b234c404681ad0705023600d836b08b234c41c0893905c60232878c16b0d5d43b614a880c93e70b8c4f950e583ea1d444638c86a14b0c3c61844838d9a120c4648d76a0c3118c49c408d8b62023280cc6cd1ba93fde43c880a9e6317343174f218d563c6e2d8880a9e13253c00c4f03876e043c6694e6588c624fa724c2e104852f5e22c8938943f1cc480c4a138f963512507c3170ba6232a505c4c51b0223143004a0588360d5a500c8f111c127e62e786c30bfd006e00d8a1a93ef1f4c3ce49f585220fd24f9c2db101927ae185838d1c012786148846507e926e60f88ff692ff10e449d4605921a3e3200dc01b21d517c63768ef4890710246b543d1903e3c821afc5a70f490196052815680c7178430f4061881a25bc4da401b803643fa014c57b0ea5009e1aa847b06ad006e00380090016006c89240258baa3bd200dca0100363c6c0058009000e239c1c889e88037280403189f500160024003801b119e233447388e311ca24e44f48a1f141e114c22d845d06164294502808d0e0e3cfc73289c88037280403189f50056284c0038f090dd6002c004801b0b96235c49c845b08ba023438385f119b643b4013802500522494302814909060512014c027004a11fc23d814280370024003800b00c627d40158a130dd6280400d89e721f600a2015c8f121c900a607d802b004e002c00480071bb637a4032401b8012001c005912f13d2280418589f50dd6018c495802b004e00a421c893911aa23bc4788a0b13ca3cc45098f0921f627dc030808d058643c400d40658baa3c0a00dc30b08f227cc4f5802b004a002c004801b00ca001c316862b1af603fc07e835f09ea285c863897f00f21dcc39489b913c2232c225890f07a221cc0ea88a103d607bc2e389f9143e1f6c2a140618012001c005912f13d20c2c37589f313d601840138025003601940c981c10e122f5c0a281430c5a18ac6bd83c101fa285c4ef867d0dc624941fb8415067228140f5906093ef1bac030802b004a002c0048065000e168c38389c90baa35ec50b85410cfa1b8c4928415140a3cfc488910680530024003800b225e27a4185836b0052238449c871b08a6116c22e8a05011a1c2c3838a13139224447c840298dd627cc4f580250016002400d8007005223bc47889e5142643ec1b08363043608a4112822701fe03f486389f90c560f041368bd70bae0bd40468593180527d60318a01004e00940058009000e00a44fa89e90616301449e843908b6117449b8e2111de284c08f8f1b13ca091c1b08363044a03ec4fc89f7078209b424281429447235c49b49fd81fe18b24facc0506d6009c014835506ae11ec49e4063940227d4893806313fa002c004800708ba286c5118a131c9224ec37590fd11ce254451750fd86d6009c0058009000e00a41aa83bd1dea279a724c36b004e002c0048007005223344778f1b06aa0d5c4f283bb077a103c4ef89e7140a089407d8d4786260d92511c45d1445018e0058009000e27d422e8063149e288e4788e4880c7002c0048007140227d48938087004a00a488980630f4e288c515887d13ca091c3da89f9060209c2511c7a7005600a43dc87b11a8d282e0058009000e2354477913713c9018e004800b000e188c66d911307220c2c22e819310c227cc4f58061003601940318a0f1416288c35b86e30fd6315c38489f71276070447789e50ee643f489c81b0a1fb1dcc0e0819313e627ac01380250016002400d8007034a059c0a18a050782277c112878119be418622090c69447002400580070c46336c50d845d01120dac030910b145e248449283f7082a0cec50280cf13ee07045118e55139205bc37689110c5a232c07a871b036224bc4704e558e121aaa511c00b00ca1ffc2b44a0b88ba002c00388d70be21c2449d406380160024003862319b6286c8898193010e2184013802500c617844e486ed1dea18b44fb80f5038205145058a2310fa289e4ad801880c70024185886106d6018c72a8a0b144623bc44388e1144e0a5c38d90fd1195282e0058009000e188c66d8a1b13e6006c3b9913b13ee19f4505906109e21bd431787790f021c9c621513b8012002c003862319b6286c1c8830b13e627ac00d812101f6376c34182cd06ca18bc37a8519044a431c4c280c512e2011c092513981ea0b34863862ea1f700ac013800b0012001c328865721f5) (ReplayFast.packedGroup 6 0x3a7c55f88290e9936266c98d891585368e0fa830d196239048328abf07ee307454f405d84361d0c555809d0132017454391e7063a0c9c10b8da304d9479e543821b1b262b0c4778d9b152e479622c8d54a3c70e2c1d683ab074a2a1c54b8a8b08b20c7473f51e1955604dc6c98ac31a5238328efc1371b262b0c10d8d29134d03ce3dc80f29a5323bc43e8d28995303d407d8ca91545477625b874aa3b700540764de582323922241c71d0ef50e761ce84828ca7194c6f251d98e3a1ebc5f151d78bde17b44e051d584ee09d48e9c1d7042d47462558510a39f10248e6c30b067538e647c8e38a09b413419d44d389ae134a663c8f3198d026e04d809900b605340a580af01e1472e1ca83669eeb0e0c7ba837e9c07026c04c86571c0635cc31780c301ea05128e4c1df07e9471e067833e9fe70ed473f459d8b3a3fca616c5ef185947161038356a38723143908723019a18028e0c0ef06ad46fe2b286aaa37b424455751bb901a2ada8dcc1f5202135ae1d28d019ad6033c68051b7895e145a8dac17b067546ce8258516a36320dc490451d8daa14728d7ce6f153d46b60b483f2905320a455d51ab903e1d328d4c8dd11aa0ed41c1519b81ba1a0a718c65f1af5383e37586ed233537b625484e69b7b05a43594d9d818604a26cac4a909c5362604e809b1b112f562549144826f36544d38d83157e236c467809f013a026c04c805d00fe017c6ec8dbd156636743998735108e15a44e08921117a04dc70f81bb0a3a1f5c70286d51c621ad45558be5153619fc5ea895f028a2a5c8d48a829b3b36746c18abf119e040449088151bb236f45578ab31bda236c38d809f013201f403d807f19b240444b28a870e961d3425b81770c2e2a7c6c08a9b0fba15226dec09d013e21f445c881500be1ce43978d83157e376464887d109c62a6c55787750c6e37b446d88cf0e36383c30b8dbc9c1f2abc38d8e0ea353235438d87b309e21de4430893712721bac22c8e79151d469e204833aa34b195c79851a3813602641d9814aa0370c3c80d51a1829a052c057811e8f4723543d1519f875a0104092475187461d428cec8f711c1466e35589c2a33323b4074861aa32f151c85f8548a32b0c0445a43598f9e0d628c9c4291829464620d831f07d9449e47791269fc7230c1b280fd01f60d840cd88bf0ef613c416890c7130a07b44b88fe29b8722fc6e1518f918246363358dd6a0b32fdc82c4e49870a39241c1518b831a353c8c4c01501dd461e1498810a3070d541a8818b2305106618f8351082f105c20c806ca30b23ac190873506aa0d443b5876f031616348c1c2bf00d94606195832d148545fe49f88d5101945f646c83ef07ea063c158806c8cc319846bd456d896615b28bdc7350ee145e62c7818f00d93ec62ed8fb0a2ef23d42828ca91fde1e8c78381090e7600ea8bac319119545ce20e8922a2e32494490841f19e945be60a842d124945b63e9916b846a1e726e4c82f1b9145a627f87a0a2cf224c22d8938a2cb2a3c007800d0022290a8b1c979195206b408b5161860222f28afd15f16c625345e9515f9282254c5b2515d86461cdc46c83211cc60c7418f8f3d0b061294255879b0f4a09046e283598fa6217a1a7c35911a60d3a505c66b1415456e07488ed06a5456647b879d0f3613fc11e803ca2af283c18a896a8e8f1d1c85b515581c603ac0b650d78bc2435c6b1515381763c3a8a8ca83001e004400689e6a19315248648544a29f062c076514d9726408c59f514b8a72353a8a4c05d00b61164231842e9ae337b46b85041892e4102644c07d00f601fc2e585e10c561bb44e14007800e3222861c007218532060038c80a18b001c862509b800e426a664c0071991434600390d09f83001c7e04f81800e3e0268bc0071a2d33360038ccc88e3001c2384ff1800e3fc27bfc0071efd3f6e0038fda9f97001c7e54fbd800e3ef27a4c0071e913dde0038f769e87001c7a14f59800e3d62041c00701053cd60038f349e2b001c78a4f41800e3d02641c0071905020600380808073001c01c4085800e021201dc00700753cce0038f32807b001c01e4e63800e398a7adc0071eb533860038ce09dcf001c7734e73800e39ca425c0071095215e00388569d57001c7554ec5800e3b12735c0071cd535860038d6099eb001c67a4cc5800e331269ec0071a7932e60038cb89a87001c6a14c4f800e313a62ec00718b901b6003806c982b001c60a4c49800e31228a3c18f03060fc28a2c58d09c5450e33e80eca27744ec87951418cfa051289fc57f0acd4436158910ca27b06040b5513b800e270451f8cc512be291a89cc29b058144de49a864ea24720a464250ff855e0a522ccc59921e700644ad8a3e9d03239c21281891249166647384250b32213c491459991ce10942cc8924939306142474599800e3a041dd88e71382350c4e484251ce6292c2e789230b3233d44238a39031a278c109890d0e3e32ac1ab50eb83120712740c8e713821094875830105fe248c00388e719ea211c7408f04a1d7001c473842519c2124a613c3911b3d28ce4a48a3a8b33001c2cc883d13c6270460a842d1086211441b88e7007a00dc0428a330d6e1b7c627818d1496139c51f85c713920d4c1ab86670b9e084c13585fd0a86131450b4a33800e270460a842d11ce2492515c73711de)) (q (ReplayFast.packedGroup 6 0x2abc55588e311d22afc54f867f0d9a17346c38e03150526ee3dd8aa315662aac02d8aaf0e2e364c561813700fa01ec03f88eb0ee2081c4e089c30dda26ea4e0c8f300b62abc09b91d7192d26ee4798aab0cb6016c55781371af6172c64b49a78dee18c24cfc31d11f2043c1d983848f77363c3dd4829802603b23ddcabb0c46387c6c2871700b646f238bc05b155e211c6c244ef90c213bc3bd4715802a05aa330c30d1939147e278851f0e2a35ea31bc0e90b730efc1aa45b791de2382258c2a70546093a225c1e10481092e32e8e08836f0764109417791ce106c4944101821e32fa05ac67d0c35026e149880c80b7364c561805b0f4e1ee46b8824a80b72aac02d8e2e8133179c657408f845e0e0203cc43b1b49017e1df867d01d23b4a02dcaab1c1a364c561809f013a01f403d807f1bb22adc02d8ab3192221f43e988b9150e205402f88e71c36404202fc05b1566364c5618c910fa22a6c04e809f10fa22e440a87d3150e376455b871f0e8604043a58d810e9a12dc54f81770c2e237c03c405b95561dd402d86670cde2a7c0db8a9a80b71dd46c98ac31bb22adc38f87430202016c541809f0132026c54d81b7153e017c49088150e961d3425b81770a821524275808f0fba1dfc5438965044a2a2c547810f2345017e3ba81b7153e364c5618dd9156e1c7c3a18101013e027404c807d00f601fc02f88e71ada404405a84eb011e13f43bc84e710c2152445c87dd102a112a05ac09f0132151c2a087dd096e323c543409b9b262b0c6ec8ab70e3e016c5418aab00fa01ec03f80b511ca239c6b68a9f2022026c64381f5150e0f046d040b5956e1c7c3a18101124220543a58d81096e02d454f424b8b6e2aea066c87708a624e202dc05b1b0902d605a85df154613c454b405b819a363c55d805b15661c746c98ac30e862aac03e807b00fe04046ec88e5124220540db8a9b0f5a1d2c25b80b50b96177c2f08aa313861bb433041b79b262b0c3a1810111ca248440a8dd9156606dc0bb87ab190906de0db874302022394490881515661c7404f80990a92267c25b8ca70e9506de3a181011b262b0c6ec88e5036e248440a8ab30e3a027c04c807f0f4e32143a58177096e46cc2a040cd8e8636140808aab153e19a46c78abb1b262b0c6c2805b15661c7425887ab1bb22adc6da809f013216e454d8637190a1d2c0bb84b7097e15242a087dd09d62a1c3bf896514e607b41258a8b019a04a466c8da68c6f364c5618dd9156e01f403d807f102a35d449089270fba239c1fb8a87202207d48e345b995562a7c3348d8500b62acc38e84b100fa01ec03f8d81098a2054490892711ce0fdc68090108b6f364c5618743013e027445d88771a81112e4b28a86811f2a8c2e684eb155601f403d807f1546145c31584ad0956383a02dcaab011e2a6c02d87d11c190a7e00981e103ae39aa02eceb90bf9016e02d808f1536364c56188ef02421d0c414805c843b005c273405d826e027c04c805f0f36339c27f868109ce152202dc08f15361d0c3ba86371b262b0c477807d00f601fc02d8ab700ba478411e8237150e1f0410e901103ea1c7c6c98ac3013e027483c874d1576205443e87d1116d08763a1813711da06dc77e89c0836f178c26780b480bb2aac339808f153601746c98ac311de048409b807d00f601fc5478399195206dc1b28a8b061223b477e88e122c617845518e091385016e02d8aab11ca38ba0dbcca9036b0c2c1b2405b9b262b0c443808f15361d0c3ba863711de048409b807d00b606d400a80170bc6133c27f8f110c3e1e6c51580ed0faa0c7412041b59b262b0c443808f15360174477807b00fe06d463085df0bc21c3c49b41b5861232b4547839919520d9205ac617016a187a047caab1c1a364c561887d0f7e2aac338851900ba23bc3a18137013e027403e805f117622e43e98815150e0eb4020808f0f4a06d4120801703c2138c12881f300f22a7c6c084c51f92470a03ccd93158601ec03f80790bbe17843878a22836b027404f8d93158621f445d87d3150e22e440a87bf047a06d43a6874b1b0207d425b8a9f15160c7403c85df0bc217942f18f35144506d66c98ac315561c7c55b8dd91c5d023e02083ad0f7e2aac338805d09d6023c547852109d61efc26281b5153d01e63a187750c6e364c56181f5151623b403c8616836b364c56188ef026e094454b81f515160c7447688e0811f13ac02083ad0f7e2aac338805d0e861dd431b8d9315860944291852103ea1c5c25b84c515162a8c54f88ed0bbe142c30b8db700f331840bb405d9b262b0c47781370436477c54d805d0f4e1eec4ed879c80bb364c561805d151e0e6455591df153619c410d88ef026e027c04e8a930f4a1e7427589a70fa62a1c10e82210082148c29085b70b7212ec047812700f2205445c408f946e023c4f880f901ee300203ccaab0ce201046c98a37011e27c40dc81b5036e2ffc03c897b1b2226ec0f980f7062e3d3c3a6812506c60a8c14f88bf014a0f5c225471781f639e438b8126952f2aac2ef8c8915452a4e6c98ac3105321f44d3405d8e861dd431b8d93158601f403d807f23c60174414831d064a40446d18a929053017403f807d00f6366c54b821b1b262b0c477845907020ebc80881f523c6477c54d87bf0e861dd431b8da3152636241fb8415216e) (ReplayFast.packedGroup 6 0x455c7b18b4f218a16042158e73031e1094009873f02de204440582df111a46ec8e381cb23a223c4479892f023606c28e8c93b1e321c3470e51c780b645b4491841b229210ac5a191571ec62d3c86285810e7e202c430881105be2a6c1908e73167a199c8e19127168e1adc46091bd187a0d528dec8bf07660efc8de8b1ea387016c8b68923083645248ab8f63169e10ac5a190c50b02109459c818f235e468c4b09162a37b350457451bb80b6003c006801113a545b68a49157122245b42128b572367257c5ce51879016461c40751af91aa24c44054e17872a385a4c5c98b132d468e02d88771e82203c49c91878e7e45be16e8294a2db24448a49157079a248c41b916312b62e728b1cb4b12222e928abc05b0db21b6c8628fc0a293016c8b78920a247016c20d8fc1124a06341a9511380b6211c61c8d16a21b016c26e8ffb0ed21dbc77f858f057a01b23dbc2250f6d40b646e88db035a40b2882c5a70956159a87fc0170ac20a5a64fc7d5193d434e0898388a18f224c49f4e87834a3a1a7eec1af1fb942ce3e5879ca0d71f343ce502f8f562c5280ac5010c8936263ee8d88a0270e645814fdd834e1aba0ccc46b08d24042032c6970d1e06640324f799ef22c6c7e5c95116213de67f28b1d11a2233447288e316162c4c8178fcb1ef224dc1729097163221dc43e8c71162e378480881a708ce11ac3578b0516062c3c189890f18f93de68508fe5163a3f2c7ee8b0311ca2c2c7bc81af11c62c4c83c845308b62c1480883130e0e2c3c80a8911106e404a7eec45920f13f2e81788e3162623945858fe5163a234c466893b127216c47bc88611622257c4ad8b071632221443b887d20222c5c6f08b150e1206b40d187ab161e24347ee906b11523f2c4938415160941ae247841520d540be81790a19632425e4ad8b10a05f40bc83ccb0712be2c42835cfcb1609419617988b8a05f247448c88e3162623945858fe5163a234c4669015127624e42d88f7910c2221443b887d20222c5c58a8de10e1206b40d487ab161e0fbc4868b051f963f767ee8388a02b238c58988e516163f9458e88cd119e116422e845308b62c0c58290110626220c6388f790e0e16a4587880b1222404e7c68b169fcb252c5884fdd8436120a7e5cbfb16053f2638f8d809f5f167c8094fa5820a02027d0c8d3119a06b40d783829ef70ab41814d55846635527bcc5cd0b9e2c343818b0e9ee308c41394f5b835e2334467879d0f3616b451b4f4f85760fb27a2c86d23b13c8e38f8f22922b1d2c48a85fc8f5b13c43d68cf09e7f2c141898b029e6b16042b44f258a0a41ca788cb4503ea2ba277ec1ab08d93ae64688eb78d6a1aac0c1816a9d0f02dc0b54e7980b624ec6c989369cd7016c006909a873b0e745c14e3f8e3a38fa1cecb15175a2d741ce8ada9c7f1de43d787a915f938be75b8b7f0d862e72615c5d103de30aa70fc59f0afa171a70dc4330d6a1aac707c1830b161ba2706c233070107260e381c9030a01240a44e0388d236da6ecc70b111a24da6dbc88f1271369e17288989b4b1c2c6d1c50120e5368602d800f002200345174d9f8a2e366e2a285470b0a139a6c9c1ab180d363e02482769b13012413a4d8785c627c602d89f09b0b016c3868f5f001e00348b2803b00720e226b6c9111ad935363d78d4c939717344e54d838fd23c926bac38f1c7d33a63d49122994f23a467448979046434a44ac8d5194d1e8e02d817f00d91e7e3d1879e8dcb225404588968dc31b8403486e49ae317547bd4d6d8b9e41aa6b5c8c722ad286e3368d6a8043008450d4d418f6a2f8a696c035218d34060198fa099f323b449244d38952134a510ca211f5d33a6424909699cb2444817449d893a3dc224fc49f1ef132be4868fa4995b16c479f4ca98f923d3a653c8db1eb529ae47a8a6a99231ebc80a4c8991e233a2600c88122d92f5647a8fdc95871cec7a24abf91da3bf255dc73f230d28ae4438a2a956f0ed48824ab391d233e2557c32521652aae16d8fe49547169c8e8475b8eb62f5254fc1e322192a6e0ec90fe952f02dc8504a938a8a16842a44a8f80b6003c006801113c92a2e02d800f001a00445234a879a5a29ca541c0b7222529ce02d800d0022003c7314a3780b633924f8c00f1f95276e022825493832e245e9865317311c5e1088770813f1b3c2ff409d91f23a1a02dc05b1556383404f809d0e2e22f203dc8e909ba187a02dcaab00b62abc03d8a9b0fae38324ddc3af08b20e023ddc44519bd14763668e6e89df086c66f42c991d6004c1038e6a83770e346cf413786562382062c8f10bbe238203dcd83157e016c55788e300f612dc06281bb1241031655586b71c3e14748d7407f818a0cf203dc05b155e01ec4718d8480f701ec02d8aaf155604dc03f876883772aac03fc7171c1901ee555805b155e01ec3e58e0c80f72aac03d8e0c80fb23cc1928463070101ee3dd8aa3156613c4555865b0f4e146402d8aaf026e22843ec8717150e06ec54783971b262b0c03d88eb0ee207a41128a3713e21dfc3c088c5118e1c94394859d059221cc86789dc80f72a1c112871700b62abc09b807d00f601fc80889c10ee21dfc2778a770e4a46ea0ddc7170f762a8c5598aab0cb6146403e807b00fe364c56188f3137640444e08d83157e248449181bb229224ea4e0caa300b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe24869926524de4aac01c50fb88d643ea94ed29925394abe6c387a0a55b045422b8388a557142c3d252a99e96123a953ccb9124d4a966c98ff2a5472f444ad8bb4a5431ae46bb529f85ae22e294ec1af0b620b9494dc00d002228ea94cc5b1035e0b940075297896e2faa94ac457146e0c741d784551cd60e12949d26f0f4924562628914a523222c4448e6aa51f21fc4408e6aa51b030c092528b917622cc15c8302a5131c3408a846b010e298c3cb92610c9e17ac040528790fa24f2942c31d076239fa941c23d0e76003c4488ee4a5030044006800f149d49fe18e83b10c9949f69028a730f0e236c327527b92be2a2a93cd0a9001a003c5134fdb847e3f6c32752778846071293ac18d01dd49ce442888321350c1e13a8273056a0c1a938c31d07623832937c73b0e7200e2716c3ad1c5949b615a8304a4d71684287526991d6081c1aa5267847e11a41c052659122224c7354d2f91ce34ba931c8eb041e460c3b852619ebe17a4327525f87f60f52886c8e92219497616a8304a4b71f4c8b0525788ba24e248fc8e7123e495a92cc0e506a5495e1a980e519e9193611b88f70709191e323864c8d2f1b0c34b52558846108403652538b1a01b2927d24f0d5d49462f08d63249f1aac0b0855d00d9493653d8aaa9d871074761524ba4962b341ca8ac8a4970eac1cc8b20a493243c4868b40a47b3584472923d2489491e1fb83f919d62d1a922c92312421b74862524385620a62920ccd9057a163c42c420184021dba91fc925124248f642690c4a477081c3b852358bbe48d4913d22717310a3e147800ea46b177c91a8b972473331491bcb5512be2e3a91ac5df245148ce13c81e6a463237c468820308560d5a917c8d7112624e2916c23d045e1f92915cb972453256c5c7522792a22e3a912c413082201b2911c7cd150d4886494921f883e487620e806ca4372494490841f1991486620e8e72a2ab45541ab521791ae236c448893f0b5a1e9290ac44d0701484e0b6806d034e107414383eca4230e2c1aa8f64a41f21e443d800ca41b037405a5193a3262bdc3da8bb6a3271eac3e08af880b7016c8c9517980b645e28bec05b22f9460e02d91828833016c20c517180b645c28c2c05b2309001e02d8006a187016c8614c8180b63202862c05b2189426e02d909a9993016c66450d180b643427e0c05b1f813e0602d8f809a2f016c68b4ccd80b63332238c05b08e13fc602d8ff09eff016c7bf4fdb80b63f6a7dec05b1f793d2602d8f489eef016c7bb4f4380b63d0a7acc05b1eb13d0602d8f40801f016c007400d80b60032008c05b00213d7e02d8f5e9dcf016c7734e7380b639ca425c05b1095215e02d88569d57016c7554ec580b63b126b7c05b1add358602d8d6099eb016c67a4cc580b6331269ec05b1a79354602d8d509973016c65c4d4380b6350a627c05b189d29be02d8a6e9897016c6254c5d80b63172025c05b0095013602d804c980f016c603406d80b601b260ac05b1829312602d8c48a4171eac0fb8c8505560ce2904c7d110fe481e281879ea40b016c4f8800d0022003c01e879ea4071c743d5874a8ae70ee42b95201906e203a8ffc05b0dae1b4c03651fd8bbe19e430e51fb91da237c2f185e506aa07fc01c4e158cbe38528d5c71f235547e615d8216a3ef0fd40c0816ca3eb0ee47cb51f3857a0d5a8f8c9391b0e0e228f7c05b1ce6216a8f6c58d0b1e187a8f5c05b041a23ac85c876f0b1a460a8f4c7b723cf231c1b251e3965608945d6441780b6105a8f0c2bf057a0d3a782c0e5077a3c12802c05b127224dc64481af08d240128efc05b182a20328ebc6450c9e19ec08b500380b6004480151d180b643144238c389b27016c47b83850f42364c3ce51c78b56470e2f386b501321aac0c18e86a37b253c8b6c9511761458e4a7895316c1455e0578116a24711941f682df127d3b260d78ec89fa7236446e87a11e0e37ee17182409ad7005400984e700d6085a6b3c8c31ad530f632d8d7a90071b4c359425984b22f4c4818ba884b323fc4848ba68237016c8a491570236205441e8837123e30544228183031a30f418f912307e60d5c4018801052607a410983bb04b209ac6b38dfb1fa62f444848ba49fa722fc6124dfb96b625345df4d67817e20dc41e88151ace2f74477879c9acf22fc3a6895f16b530f602d9149023630540c6891f106e20f440a916d22ae22fc7b18b45169e30f446c88ef1acd30f602d916d2292455c08d883722c620f45a28c15031a247c40a88bf187a0c841ab81e903fe3f4c5744c3da2da45245a191571ec62d3c61e888f1272116c8164c3d80b645b48a4811b182a455c7b18b4f106e20f45a2818d123e205445f8c3d127224dc0d791bb0b5232b479e87371acf0d5c5ee8dfa987b016c8b691490236305436f8b3d1686455c7b18b4f107a2d145a08189031a211448f881510c2223444391bb168e359c59d8c3d167e1c3449d845d205b257c59c4c3d968e199c376902d08d606ac61e502d968e199c49d81ad205a30f658f8c3d159646f474e8f04a05b0c741c4835706a609641214c3d9182376a08dc05b22da45248ab86b71182248c21590c5083639cc2c08f63167a2d0c5a791c30cce046c0e588d50e7a24ec49c89d30b62223c0068c3d2059072e408880b05be0a5208dc05b238645b4491841b2292) (q (ReplayFast.packedGroup 6 0x91271cd3511c7136ae2788daa9c731d3c6c18b1703ea2bea08bce3121ae0f7460881170b522aec3d384b722da38e4793cf2b1e4d23fe47f890717954ce64768350a63f120445c4f2b9282252c5d94dbb877a456a08bd16d1c62435c1ee8e3902c20fa42f080170f4e1aac2aa85a70ac6138c29c87d10fba01b400b84e3182212dc08b8f271b7623b44a093549b773044195915f089a0bfc47d8dbb05813c9e7938bd2822f4d44044801320e64054323861b11f2045c074935e9c73435c0b085e10116022400b87a708c61c1c9b68c130aaa169c27185390a761f443ee8e2926a20914231806d08a60fa41958439096e071c71c88cf11da3de40f381e926ca1d3c57b8b2d1eca4c9a71cc61b12d246848138203083138c68b68017096e3cac39a87630fae1f643e584e100d6161471c931f0dd61c042d8892117b60cac045935d089a23ec47085cb264a4d644a08b771c622e62992cbd317164c745da531fa2da3cac71c80170fae13842bf87cb0fb21d9439a832b01164ce435883e903ce0914226915ea6134c245e94e398fae1c1c4418e3926493cae8b6832b0116005c25b87a709ce10cc272806900d6161455d87d10fba4d8c46d88d126da3cac2d886a7263e08640ec83f3081e4d7298fc5b10656022c009931f12524d5c9b0531f86560f6c9b381e69e57005c8b6843326da1e9c25b84e700d201ac2c284e50fa21f749b188d111b62aec9a893390d624c7c1f483dd10c23cac0f493689e574d44195801326ae079c10d8f2b0ef64d62795cf2b17a54db63838883263d4d8e55d93510656022c35986ab07d20f7438087070b624d8c467936703ce07a410c817726d34da44a0936b8e9e2ef29b4c74f177d4d9e122844d26b94d9657c8c8f176d4d8e195808b002624a49ae844d26c223ec6dd9356a6c34d449afd35512823caa9aec30311714d6e47081e706f223ea9acc94b17593cae5808bbf1e5643d458e5357811602241a8835701de34241d98474a6ab2ef45e28aff1c6e2c6a9a5d34b17212f465e88b970dee2ec29a9c78116e613c45ca53519bc22ee43928bb6a69f4d3c5e8894517614d3e4a189551769240647f8901179945b68b68763269b2484991533f970e2ec498ec6cd0bf938e63b287630e6a0cac04580170bce38e447086ab0d5e23d42aa83e909c2079c3ed8244a2db45b486b83dd18224c8a807d00f17691e3e3c781e6a2db12dc2198abb22da23442e585e712424c745ed93410bfa1b3499f8bb0a6971bdc5d5516d95761aac359870107ba249c98e87a722d94d2647d88e0a68f1b345d5516da2da4d029a2c35106ae0efc07753438e3e1d3a9a0cb81170a2fac5c3516d97b645b499f86cd0bfa23142e68dff17214cfe5d58beb175d4cf65c88b9717d62e5299dcadd17d62b6299cd3370aaa487c98c53378d561ac4468933587ba24a2999cbcf17322ddc5e28d1117954cc65aa8b6116a22d746888b5ea65f2c545868b19265b2c5c6888b08a6572ccc994c95516554c9e1858c52a64b1d9439a832b002e13842bf85850d6216cc1f485130f22079a991d1bd179e256c5d9532191de31d298fc6ab0bc2139c27285850a5216ca98ecbcf17962fac5de531b96322c5c5f58b12a63324a4608876309cd4c5e2c284e0a62b48d47fd531391ea192a988cc0306c14c3e036855d1e814c360d280b7023d4c2e034806b08694c264a88bb4a60f1f5c82f53058cce2ed28dfc5ed237d4c0e220844317fd4c0610683bb069d4bfe11188710ef54a6e007929aa5fb0bd422a8490a5f70c043e98274a5f3249c035892316f2238c5df87bf119e3b0458e8bb50cca0a7435b8a7d14622b042e285a50b3e202c5e6871f25ef13146da8c2b990e315c3018c2b0bf94bd662784270db6297c226816725e7122c24783b703893f8e215884f1d812816473831f1409271e11284830b36230c7f1836506c20b4427b819b138d4bc62f090d712c61aca977c6d50bc223a47f89091107a33240c0818b21ae1acc4b1861ea5db22e445982d3055a1f6418152eb899a150c2be84b4a4b301b492a92589ee307fc7b852e98b164952973c8cf11ba0d52972c72f0f361e943e78240a5c70c8c19092b4a5c348d433c9198a5bf08241a752dd9c521924286810d1cd54b6e4b98042a5b323b407491fc9f0b1cbc3e7879c82a305447c252d785c2090296ac4330a854b4638692d0a2ef1f448bb52d18e1627c2911c72f24454ac60d4832507ea3b241588296a5074a0c43e922aa50724e422c9236a1a72bd43e38bb0a00b1c343859005047e434c46e8327256a1e92869c23f07124ac43208ac2a00b0ca4006823f21a50666968870b0e1a06640898329001a11a48f84199a5a21c2c38692d512724014231846908b2066496391bb250629cc545872f139e278a96ad2d10e161c34449887d1ebe4a0c969c01912b642a2968cc891a6224ec71092c708d211ac43e92832577003495d52cf924224942148cc8a59b043c1db837ea597221449c50158cee4052964c23307114b1e234846b00214b1630e8eff01d94b0e119837ea583187c0978616a57f1f5427f8beea46748cc1e952bd85ea09b2930c0110a0e4982903c891240d44de3ea82370a0a327c6e78bef0f3e236c95892b3226d4aee545895d00314ae623592b782160dfa4fbc87d13ed4ad6285803ca567045493252b1a1f6) (ReplayFast.packedGroup 6 0x4ea640f908ea72f4d5c45c51f99202045c25b87a725e2069c8fc8707126a4d5c9cb93a785ae4dfa9cccb49168a2fac5a55381877e0d4a9abc5350b0a17128fcc90125e2069c98485e10d56258c2bf85ab094a4e042714901920210cc8fc8921124e23449ab51f9a3f2045c9cc53a5801a00629ccd399096e4e0a9d1ca2f128228ea9d0ca3913c62fac00c539988660db425b87a726c24e5e008800d272336841e8ca3907a2278a61bc225186d47e64808433022e113c23293370d660f74493915e920310cc1b68299022e24048fc939708e64e4474292930d5616c49cc939fa5464e6e4a4939aa73b0c74697539b92962ec29ccc8b908fa249a9cbc43306da4d8474286b3272b234449051f988660db413584b70f4e47e4793539188661acc35885ed0bce17bc78a51f988664d8425b8e8523f14d8638386ab252717b42f78084a3f345b435986b10022003451b8da111b6235c49a8a3913c61e946c14e858022003474284e692030a641358433022e022c04382e505c20b5c99b86b30d56240429c853b26c24e449ca88b90e264a4c3f08cd9124e47e423d826ca72b021c2198117266e1acc38a9360a7274e4c485890716914e4e5a7890f17994e46043845b0e2b248449388e71ce2060438a84e6a6c34d84991530981624c22949d31311ea02dc9494f399e722d344878bcaa6c30b5c172829911714cde2f685ef0105435e5b9866b1709240627284e9002a3a1214cc5350b0a13a2135c5290946139208bc11721ae2f3c007933704d6435c97883dd1822045c5e7890084d7045c86b8bcf001e0b74172826b0e6a1d9426e84df101a258c97882990302304400782e505ae4e3a9a7d34f26c14e3e2e2937f91724c8a9b0d36117a54df6319850ea04b4ccc79c937d1696340c58c4bcf835e069c6b1426ba66e435c04382e105ba2f3c29c937f0026409416b85e125e205ac984818102fa019c30d904711da0864135849322bd4dfe2f0801325e24c2430d88cf11a6079a5e7c08721ae005c00984e300d205ac978481990322f3c5de5025a04a4cde39f9384a04b045c13082d705ba0b84172808721ae178400b8013087212dc3d3896325e21aac0a7816b261224cc03484e30a7214a429a861b158622e446788d311da3de49a881e71c9a07a43a7937f2049435e08b801721ae4cdc39a876527164e3c0078167035e1ac44b1855d0526138440687cd0fae22729c7c32b05c24e3614681e6a7171194233800ea66f435c08b843327164cda5e7cbcb102e2f3a9c5c1af001e1194227915f0e26179c35983dd124d4e2646788db12524d5e1ee86b2a66f4cdc35881671203003c227846522bd23fe48088fea1af045c86b93570fae4e1e8489322a70b0b9416e880ca6af045c86b8535002e139c219836d00d24d5a47fc8ff17a54d6e5de8941177d4c169828b8aa6af004c0b5800f05ae0b9435988b926ad435e00b84e509c21cd43b280690afe0a6614c836d835e069c35842998026003c51b816b05ba1acc46f81e684c311ac234800e822f12dc08b836d0bc2098414c853909ba435c39f856310164a6435550d78112004c3d390d72612411c793530982fe05aa14cc089022e022c1308477064e0db42f08013270a1cd43b18765270e4c2438085a90b62202c86b935b02d6019c14c53098bc23bb42f08089011611dc39a9387064e004c86b88e102d623e4033829926b53cae7959308a70f0c9c8ce53858112045c1b680170026138c034816b21ad4e0e3d38f2684c30db42f0811701160224009870718261aac86b85550b4e16ac0b5806702fe06040be829904c24e0629c8c050c354dfe40c8f391a061d2c5a25379861a340a130c5e1002e138c39a87630eca4de49bd87e5269a09829becf39265a340c59d8b3f168e34445a4532d962a4cb45864c9b97862dd464d8b9684c323840f388f304c60984249846ca6f723bc3d281e111c14de639a87d90f9638c49a6c8d9126d38c647081e711e609121b6c0171c621d8c1b6855509c21f5c9a653778bce23e43225375921e19829b9c149029606140785371970e17345cb536f970a1c945c15369979e2f2c57f8b35178a4d9e43187251a81478e8f18af48d5b2e1c58c81d315bd0e76479893686f3179c714436d822e38c4044808b06da11dc23987650ec61cd41bc86ad0b62202c1ce84db26464d9665c8928a6c7495499fc3af06a148b659f85cd16790e76193801709c248b41ce46ad8112005c00984b70d5a1ac4355816b0b9601a40c0931917b64c9499f936192922f3a99fcbdb12924cfa356c0170026179c47c86ad02d601a427085390a5219121cec1e700d60a621bcc089022e022c1b684731c621d8c00b8013096e1f5c6a184e100d205ac35886b30e02172c5ed837886db38c43b287630e6a045c0458089002e004c21c87a70e0e45b4355814f02d6237c034806702fe06040be931909c20d5c29c853b0a5214d43e687db0fae16cc430888d0532079c10d824506ee0db422c814b073a4d7e5e78bb312c22d8a1cecf39073a1dec46387251cce0f545a45347a68e2e02718c117011210cc009801709ce01a40b58e310d664d5e468934ca2db1c1c3584e318866022c04484b726da11cc35886b30e0223442e58bdb1a860de67959324822f022c195916d1c62435c2f083e9022e1cd43b187650fb21f2c0f388e106f2))) (q (q (ReplayFast.packedGroup 6 0x162c25b843304d60a646a58ded002a17b41b6847b0d6a1e9c71581af189e407c00884730b6242249cf501f85ca0b5c45c939e86eb25244a68b60813b23e404e83750c9538ae0d78c4f0bda005c00a86b7126a1c0c499870700224b1c51b82dd05ae1e9445c93511c560b040f48bdb267a1d3c6404e2b923a43147194c819baa2e0223dc1171a960a6421984b70f4e11ec7934bcf9a9617b42198931802a24061b686b48d4b173432b85fc88f700541b685ed0d6a06bc49a8707274e00421b6c183034e05aa08bc47b12020db43b187570d4a045c79585e1126224d4499880d07ca2382498c5e124a2358c14583e7101a24c468746a5a03e107420f83db00da15fc40841179e560db43ab8763120211ec08b89351266416440686a507ca343a08bc90108ce114c231847b06da1d5c9c287650ec6045c21c84b7237e30b46408a4b010a00ec01c803d148e290c2ae8c9b145602643ed8a8f149e277c2e68657072a314c3008309011a030c8088959882e0d5a1b6c90106da17844ac8c11083a107c1ee904500d92566795836d179e24049088e2b08f6114c49a870715162fdc9df90a912b23682715d21106da2f3c2f0890108f6045c04582e508ca117c9c28e2b20b2233c46a905b0a7214a4906861b22ae324c389521186da2f3c480847b022e46fc6168d63010602141ee8c1121df48b46d04dff9bfe00621b6c90108f6045c219836d1b7a32047159059126a4a742d8801121de4e2440883e907b61acc4688928a0b3202c40788db07d21aca715c2e517ee020a640c6ab0d62236c1f48810920341648488f2b12022f3c23d90590eae4e1408b84b70ec61d9426b84dd09be3204656800d142e00f451b87a7126a1c0c515880d149e4d5c8548a8f052a13c432d82ad117238ac00c4c818bc24e1421c87a71ac61aac996814f261205ac2b189d30c36019c0c0865122de30444068a2f120a4844239847719024de48085211a65a285c01c803b007a1aac2b18099145621dc5278a8f003213c471590a8920311ec82c8757270a045c90881af195a004400689010fae00644a790911b414d86006801114961c0c5278bdb203242a2908c47b20b21d5c9c28763022e46fc48084db0fae4844996801922124d944ae8a46a65b17bc776800ca423069c04085ef0d5d240664d890109c1416623d811724224efc7959059022e11ec9088bcf0bc2304c6d0811708f648445e790590bc2304c916c01124594a4e2f086ab0d5e416c98485390c35416623d82e5270a147482c88cf0a6a0b5c172892126fd4846219836d0a3a484494986ab195a16c46f6806b230d48462198e8500221acc27388db120301ac0e5451d85ca3d848c3447b9202424408b890108f61d5c3b1851d0bc24bc48fc83e711c224cc795451d822e11ec28e8f2aa3f330b49e086aa8a3b114c28e4dbd8bde36f228ed3c9096e119428e8465279230b49e093611516254c6d0447b9202424423d4987a4aa0c8c4c34c81863a0ebc64083509b572f2c5cc8bc51b562dda812c7cb269d399e5e2905516ed340e3eb932288f711ec7954c9b8afe1294270447b9cce4f2448087650ec6045c21c84b70f4e116422d829b1a06178426e84df25e2053c984861b0ca247e446c88ef126223c449993d1048e1aac4b1859f2782057c03690890fca0bec160847b04da409401f8e4d265a326a8fcd3c92612399c22d845912021d943ab8763022e47e44708707126a02f45399357065e49541a79301263e1f92681c45b08b23ce49e487650eae1d8c21c84b70f4e4f3c9e288d911de23c449986ab0d5e15fc252814f261213843ed87d717b64da490893d1186e453480c8b3d16163934681514d964e45345784c3797622eb45d78b2b186e2bd29e8d25506ad4f3e2e585ed0bce17bc9498a2f14964a0425b8657263a42a29e2d3c9096e47e428ec7070e0600440068da121524a0428e8a4a9ccf24048488e66a4bf2de45cd8df5178d399e8af89010eae1d8c08b84391cce135c2f092f1029e4f1449992ef11c23ce418480bd148e28bc92f89d2a78b4f1447991f8a66f17b42f79163145d399e99b893312021d5c49a93c90e0e28dc38193af0f4a4d5c4b190910dd61d8c08b84b717b64f3447086b3017a053c9848f290302399c1978469258e4cae6d0922d92a242a2733c7570ec623841848f390eca10e464b846d05ae020c45c84d1069e1f941df93332656399c9168b3f1dea2b2a733c3d51cce0fec5aa8b5116ba34445b053cd8b9617b42f793cb945e292c98e8a3ea79302244b1836c86df05141b7814ca78f0c349c8c3f9223d4cde08b9391278a17b42f79337010211b29e2c6af0d56069c4b193c3811611b29c8c9010eca1d5c3b1811708d623cc8fc88df0bda17bc01d803700724f041c286b1261205ac034818102fa13841ab85390fb605141e551f991c21abc35580bd278124063d3890123f24bc41ee8c112722114c9e15391920247e408b92f102d24f041ee8c11179e12dc9c8915ea197089486553918f4e11949b0801127214f0e25b8f26a783258c2528084a3f324048fc93bf91ca24829dec8ed2332186c8ab80e3256a4c4a9ddc31d06a93c467888b04a7732cd458d8b991aea2b829dbcb3707222c729dac4f119e14ece1d78a7ea3f347e479553b18e0223e4008800d1e654ebe29493ad8946143a9d5c0b70231) (ReplayFast.packedGroup 6 0x4e145fb83e90d6a06bc77e4475822e162c274853905320dbc90684a9094612942f680270d6e12dc822938326ca4f6c3729377268211d422780110e0216ca23acc4f083a11d449182dd11a641cc34f83f2a6ef17b422f937726814f6e1bc9340a7af2fac5c25365a6ca4d069a086a526794d962f6936527b14e0e013920d0bda411408b858b09d214e414c836f0946129435b84b727064f5c9a753d991ea19129ebc7a708ca0de400885b311224d4440c874b17021a945c85383a7060f76232870700210dbe90684a9094a009c08b836f23fe37941ee519d965a0e4458943dd822e0dbc36a84b7004e483425284a323fe17b482283dd270522c6192919c87bb17b43d3846508a64f2400888b10b464c8435a935107d20f749b5c2c103d24dac3a793b192a62d6a1b7d20d09521294013811727ae313c1b78de5851620421b7d3d7004e045c627841d0db6162c27487dd0fa214ec29c8299241a128c25285ed002e41141b7844f1a86422400888e70b62085435a83e927b10dbe20e93c90bda4e249d88475002e00542308325038e248c46688e701e20dbc1e58de4a7af48342f693d71c354f661609389115616cc00853d7804e483425284a305324f2425484b7035e4e0c9c28bf710f200429e4c46508ce004438388830b65483608b920d0daa4f2479553d58fb21f742715045835e41129e9c8f511c20cb41958f329fab3f545c853cf8e9e278a9d8d37708ea06ac0d78646a6ef11849bb8701001e4ec29e4c117241a1b540138453278b4e5c5d9895f16c53b66383888d1db14eee43b880ca72f25449afc95316b10de6381837892b30c7c4ac532d835639aa906c1171a96353c3eb8763004e352c991839d989e02e620e8ff0813b1c0c04e4027822e0e743ab8027270a02e400b8387195a06bc008514b8c1a452a05cc0b9073a045c9b487631a9e1f5c78ccf2b1a7a0dd205cc027073a1d5c08b80b90d3a24d440540b9822e009c1c380b9073a1d5c9c287631e32178426e86d523fe4834225932d0fb24c8a996c027073a1d5c3f28877101620342b182ad272d112e3ab876311de3b6c3e78c61110e4ebc22587a4a41b4e14235845911e62384906903b12be42a21c3c5ed070d3c6605c8bdb004e0e743ab93850ec6045c35b84b71a9e1f5c99685ef0d42202c446935f08ba003c78c532da70a162c35b935f08ba34f437481830d6a158c9954f19a5023bae6ea8a4a92030e5c629447391c23c6419180808173009c1ce8757270a1d8c08b85e711e223841c3809d0c1a47fc32481ab01723bac01c4387802a1594480409d9a9e452c2948378804f4cb41ce8027035e1d8c04e8f2b0e26022c69e8472813b4cb41ce809d004e06bc3b1870100224d5c9dd838708aa4e241bac37525454eee9968f2aa71f3aac9af5365835e23d43808a3700220b943d2532d873a02742688017002a009c0d781170d361d5c3b1858b126a24cc38388e1258e004419782d7000e4e3a04ed32d022e4da404e532d822e02748ff86d5004e1c1c9ab8935264606bc844938924f642a204ec027022e1a6c1ce87570ec61adc6a7914b0a521f5c996934f070e02749e243879a7a0e1a9b0c8d906420c8c799532d8d6e1c0c9e4511f81064d82498c35706a20ecc0774027804e17b42528931022d4166186911ea0ab06340c783569ccf0224996451d87624eea013c027022e4da49b24027a6ca009c9a681168a2749549804027822e0e743b1875726ca178428e90450daa183430a86d709ba1d9421c84b70f4e1f643e5851306f22f9482c85b526ae1694045893708da23640138f65229a41544a88e66a0ab2db482a8baca0b347fc2f093cf08b6407c82c53cf8bc241149c4846c8a3b11a4479851c8a2717842898aa3018a389c35a5365873a1d8c08b86b71a9e452c29487d7279e4d3c36d93c50bce4d929b1c31d26c54f3e35b837927934c8c9e2cd3d26bf2f6c25b89611baa48da4b0cb8716fe25845a95163a2c64d7a6ffc31319392f3e1d993ba8a3b416490688e0873b045c1ce8bcf035e1a7428e8dff17ee3bf62d880109bff0e7408b8bcf0d3a14740d78efd23fe3bac36a858b096e1e9c2718535278a4d3c36a81af126a1c1c641800d1b421c6c6ff89e2a78b3cac0d789350e0e42249e2846c9dfb162c6a58ded002e32b40084bcf822e2f3c77e93689dd70a24007873f1dd54ece18e93b29dfb045c5e78efd269b1b54991529f88020fec5834efd822e0e7423d85350b1641f443b8bf709ce178430a86d523fe3b647e8908910ee4f1494f846d1dfa069c040934d01814a7e43b929ea0472d3459a8bc520462bfa9e2c46b08d24caa23dc58b08f613a29d3d25506a54e26172929ea6ff0ebc1a9447b8bc2416c49884e2873b045c23d839d26d31b547955365a53a4ddc323896303564cb60458476a53b191c74386b4873b045c23d86d5096e1e9c1ce870726ae1c1c49a81af274e48466d083d18022003c00683d09c571c6c3d29350873b11ec2f08117073a00542528900873b11ec2f09045022e47fc36a86130b16138c29a8e2b073a4162906c327065202121cec39d203e4c8a8abcbb30cba2e6280fc88321110e76236901f073a22442d58ddd120141668228963001a2402822c089034e258c35a501f88b223cc4708327065240ec4af8a3e9c57045c23d85350daa0b949d3447b822e)) (q (ReplayFast.packedGroup 6 0x50544a89412a82b2db45c78bad1b5a2ebaa09cbc517322ddc6d68bcaa823422449e85a326ad503e47883791d1216bc288540d9a06353a775c32106463bac527540b821639aaa04c8f3063a325c2f789309007074c3b189211005147e5c5866717363f8428f86a48c6b18d4470540796c60ea457f501997962e545d790191709501605b8038a8070f1c24853259fc24c929fbd3f7169150060d2864e9fc33f845c553ffa5da2032401c8031e553c862b18f20a7fb0bc41604f1b8ac63c6a9fdc31d07620d429fcc2b70869200e0e987631242200a9fbcb3b168e2cfc6888b4aa7cb1abc359870712c54f8660c8baca7af2e4c6ed8adaa77f2b7464e8ada9ef72d0c5d68b1126ea2eba165c93f07f61ac2140c3d707aa0b2c1404f3f920a3dea401c803264639563848089004e24ec46b8e550d5e15fc4b188771e7d4eae9d5806ca65735ac3554e2796462ccc5978b311a222c9a401d323100617847138c1326ae074c3ab8877051e203445c92ed05fe0be414a4e279c4e4c8a767c1811d9d389e40192f10bc2074c3ab8763004e4f146b586ab0e0e4d5c713892f11720be49954e2791c224e471388ab030205f4247531d967e2c9c5aa843b229931165918d7b165d200e0138803188931e600790a91b424c7452548038bde235c63c9323096e1c1c401911e987b2e0c5bd8b7f187a2d9a4e4c18b139131166229322a23f1c1c88f8a2ea733122c24783c1134135ae4b183fb0e0e24f2622c1d30fae326c27086ab0d6601a42c2870726ca221445c82f92789074e9f08efd272a074a1f4c3e916491c565398ac31cc5074e9f08efd03a640ac9df84328d5b03f469641d383a64f8477e93bf0d5902be05780388d5b3bf4273843300d201ac359816b002631140e543e988762d4a0e9d3e11dfa4f941f480270e2a1f7c3f085390a764fac273843300d21acc76c939f1d0e05ac71393eb096e1c1c381936512422334473909b1ad6239c2e888cd17b64d4435682f512720b8c13683c12732074c98d46ad8ba22f6c9a881c7263605149cc81d3a67a1ab40e98e85a7ae2e020e9cdcd03a6243c56e47158e2a0fa49cf4715a7c23bf49f2870712c61acc9df88ef1d0a459c38a46cd8d9a2eb29fac3bb06a94fce40582df10214fc61c883a515914fbe0fe826ca7db45040a483c1038d4eae447828510193a5e4778e96a137426c119838107120ee49d553e9912608d43d253e79e8e2b0a9f1c93f07f61aaa9f0c3e926454a7e1049338a373224c7664f29a3724bc49f4861a87f716ac4b143e987d20fec77e8f2911a246c2794c3fb1dfa0fa494f88cf11ca139c21980690d561acc815880b241e3ca294fc3e907f63bf48d843fb87d20fec46d85e10866202c811c8771e553f46247848b077a43aa7bdc40107ad0fee1fd8f2a851f1cfc147880c9ec31cfc14488109e7f056c0b293e100d93b6635593e90d6516f682d87e310ea16f21fdc3e910ee3cfc2c58d4b23fe138c29a908907d23cfc2c5907d09c614d476c8027224e21dc6a591ff1fa24f5430a861307f6408c94f870919061a7446e880f1ec20abc15883571ef54a7e1f48027207721dc49e4f7b801a400c8dd901113c64a7c7e243fb90ee23cc1fd893b0e121a747b0909a9e7f0fa443b802718263cfc29a8f7b127a24e484488b90e12235417c880d001e0a527bdcf3f0fba14d41f488772076235440688b905a63dea9f0cfd1010140ee01383e910ee24e21fdc31d064e0ca481d89e9145e277c4f189d307f63f1279fc3e910ee416c271880b00d201ac46a91a29c9b2e645e28d7b16ed17467268f3e87d30fa42e888d10bc2352c4908f2a991f0e0c1c08039047239aa2e8d3e11dfa4f949f3853927d6139c21986b300d23ca43e88ddd017a02841f493510fba14a49c98027096e1e9c9f185d127da23ec47088e712963f945d58c8f15e94fb674393ed0c9517465608a3114fa2efc5a78bc716022cdc5c58313044a0e5c465874f0ba23c74241836103da36442cd9302a7c73bf49f584330d66139c0348f29017a004c0d48e8727c61c4c045824307124fb64668920a7d74bc482393e983524c229f3d3e11dfa4efc27253e58d5610cc47291b8a137003484d89f107114f8e47c864aa7c30fa479553df96ee2f1460b8b98a7bb2cb45988f511e3d4f6e82d84e30b161aaa1f4c027096e1e9c1f488d111ae178449d8d4b12424b2c908537783ea2c6a1f4c02707d23bf449088cd11ca24ec96584330e121c1c74286b29dfb1b546a543e987d214d477e8027096e1e9c9e2937724224f26442938385f222e2908c7070e1248429bbc5390a520de43ee853b1c3624ec49e84d9119a23644428883115646e44b186d70c2a1ad4986920d26ca06742489141078d4d96006816aa41b49546dd89a1091d408e5a68aff166a2d8c1cb843b204546e635592930112258a77ec02711e624ec384870707d21f7425b87a72596003c4f8800d200639ac51c89e307124d0c18e91b890074b2c00743e9804e3a7c82d84e309ca1f8c03485850b16200c9b68e5502d6003444282f711710dbe0fa9342822f10ec5ad4027804e045c1b78763073a0fa499146e98d5a2e5a1f4c36f022e162c013920d094a128c2f683e9208a135c79585ed08ca4f2400885a308eb1ad40c186e886df009c90683e9022e0dbc9a6847487d312a425285ed1022) (ReplayFast.packedGroup 6 0x7d4613436f896e0dba353c8e5218509ae1f082cb013a009c13592f102ce05a43538c791a1223344f34d098e760cac6844dab8b5a16c43d24d0991c223949a74c79896e4e82353c4b711de4f8c3818707275e4e8439d800f11261c52135c3e1059602742dc8027096e139c272843304d601ac3ea8dbd0d6640ac35582190d4e4e84684832b18f1342639d85b12646248446687a51d360dd620a837498f31cec99b823b001d1a9e477870718f2237446986a698f34e8439d93370f1a1c521f0c2cb013a1d8c3ab87cb18f24bc426f816100da0f849a7841d182131ee14381e687c305a42db83e1065624a48844c798f9a027416587630eae1f2c25b8c9b1b7a1acc81586ab0d4e279e490934e8d4f16dc1f0832b1252447a165c8d112420b2a1b7c9e913c6277c1b78a388cab097417342cb8bc2195421985ef013a009c99186a705962aec9d142cb8caa0b2c99185e10b7213943ee85e7096e1e9c9a8922f26ce38e44a2d37715fd1a9e2f084e700d601a42f788df11ae236c25b87a712764c748e086a718f64842165c8d1124219542f084e50fa24d3c32a85b90bc2139c03584e50faa086421985ef0bce172c04e8027096e449c1658bdb27951e8e82789888cab17bc2f385e10b9612dc3d187cd272a25145258a17010602140408a4f0caa31e24a2c7a3272a17843e68c9b0f961d9404e802715764d3c165c8df11ae236c16589451d36485c99b494591be235c46d8d0907ea079c353878d127d1e8e9ca85e70bde17842e584b717b64f2c2f385e117b64e543d18c9b013a12dc3d38abb2646279c9928dab26b2406443689452829279e2f087a309c216143b288df11ae236c04e80271caa24ec3838f4692d34f0400c492f828a279a3d1c8d1013a136c9108d028c6b0a4c1fa45b9813a009c18f87a311da16e42c5861523fe105c74c89588b7302740bb87a311da178418f8027096e24bc29c861112d2416c27193db1b7a01ac2c28f0d1e9216e40418a2f052e0fb42078f568b73178481588ed063e1cec31a88e10b6e1a0c3c48713011645b490681ff0b7148369ae87e6a2db0c7c2078dba9e9340ac76d873718c218d43894f0d863e1e9c3f18f0d26a23d240f481ff279d3d263f18f23a7ea4f12786cabb238125a6476876509be2562497c09d02ee1e8c47685e1004e12dc3d3861b2332030c07580e3125e25a48b6905b205648343e985bd1e1a1cec0418f489e1b1f4c78687a727a622c47918aff17322ddc59a940915c13c8e9ee93bd1e462b645b78af728122e429decb73172a2b74a048afaa41b1e8c47685e10c3603ac013809d02ee24bc4b487a701c645b49ed905b205612dc3f39285241a020c5178085277a1c4c89383d0a41b0c7c3d3873b157616dc793516d863e12dc26c841700da0fb466e828705160a0c0b38f49945e02141e8496981d623b418f876509be1f3c6718419082e01b44b483ed19ba0ab4906492f8f4623b42f0861b01c602740bb91c1013a1e8c2f087a7096e009c0bb919911da186c07580e31e9245b42bf84d9009a1f8c8159323125e4db4795516d863e105c03683ed050e0a2c8b689e29e934c8c476831f0eae1d9426f8f49082e0fb414391c0a81303ec8cf4a3394660062497c31f03fe003c146822d05ee0fb41a3826c8f470274013892f0b16352c6a784170f9a1f5c66e81690f453bae3528a4e925f027418f80271dd624bc29c84e50ec61d5c33f86358bce18d435553cd86ae04fc1a84dab9b562f4a9e0cd1114710b2e0b3870905954e365de895117554d1e0f48752a4bf449c9a7492f813a05dc4978f2a9e8f003c99b8f4705aa22e2497c92f004e027477581771b7a497c8e0831f26da3954007828d268e0fb29b3c74f245d4d1e20793c4a45f2f6c5de8b91268e32028e0ca2f12a228fa8b6ca391b0628ba684c3e3051a0b2c8b691c0925f1d943b1809d004e05dc4978fc7063e3bac3b187570f9a13846de876500d23424917934ea66f4e34007522f91de16dc766893b245e4cdc44891c18e12003a497c09d063e009c775817724be36f43b187650fae13840348d09125e36f4684915e925f1f5c013940f17b624ba684c31f081e34248e0492f9caa1f5c27085850eca1d5c3b1809d1b7a009c25b936711c21aac4978707223e22e4976800f05aa079a9b3c5cb11ae4f3449d87070d4e31ec63c531d90ee4c3a44ec80b27e6227292fc09d02ee4c8a3d1c7650ec60c7c3ed84db082e25641f68cdd02c21e8c498828b050e277c51c89e500324d9c5214eeb863e15fc21984170ec61d941f68cdd12b205a43d1828b050e4f02737cb4515d238dc5a34d3d847e0e02401c0af1c911b3692f8b8a8d43178476c92f112c60224984439396be2cc45e0839315f50fa65db8af916ba273c58a41d397061b345e2409d83a61d8c401940d0daa353c3eb8f1903a6200ca0686d51a9e1f6c3e687650eae1d8c25b809d17b634f436d8c4f0daa1adca0994171dd63d9c3508e6f0ba24c743528b8315de2c941f48c529cdf23cc4708327065228fc5258e6f149d1a8635b85cb0bde1a842fe8a4b17062c2c7b0937517093bae21594091dd6030c3018b8315de0e4c5924eeb9dd60d5aa06d40d03a61f2c991540da81a3caaa0bcb3d0d4a2cfaa09cb530d4a2d52a06c8032296074c01387a7281a13748ff940f26464f14a08886110ee)))) (q (q (ReplayFast.packedGroup 6 0x1b5474893c486df277c013826b127623cc46c88d5043218342c5894520fa0de436a91ff0c2a1b5c25b87a7013a16e427193d522fa14ec29a935502d21a8c0b3930d1bca0f440e381451ece0dbc14383ed07ee0aec4f381e70436112a1e8d3c9203e0f424a2c2190daa4c8c10c86d509ae137401389df0c1a503c04e87650eae47fc36b826b0b1624ec8be81690d46059c6f293c50f4e50444a2880910c2220c1438a8f2502285c6d68a389d230bf491293989a0700f401c864693cb489414584e5042a251617f922505811a6e1588810859748941f8426b8d3609ac381939e84d71a6c10c89450db6313c4f282cb04d61a7c2c580271a06001c748939f0e0e1c248dc80109d233a443f04e9985f6352a748d39b25461c1c384801118ee0bbc6a58b6112c1001e47380069a9732e4247910f0915340e10c86b7271d2d8691b85cd1ef6257c527c95b16c11a6e10c89450db6313c4f2826b09461a6c2c58027149e340c74882f316ca3aac6a5853909d1352e6a18cb9091e122c4668f4b0266192a63bc41d18ed340e5278219128a313c2c5802716ca32e417f848f0f1e405a527c219128a313c13587070e124d5c008888520c924c618e8930928b09ac4a28f2a93cb086436a826b13be2516384894493bf4da410c42cb84d612a400b82190d3a009c6178f1b27e6004438481a30596072c15882ad0c6b123c5b242cb8e120a2c6278f2a84d7086434f869b0b161adc01384b7013a452c8be863504d63bf462786d5059627941968a4b1e663baa135c58b04d6139c68184e084d7162c34f917d22961a6c8ff89e521760cb4517894f00324f5425b87a713be09aa4f2c32b050e0fd2135c083242209aa4efc4dd05961f2c19583252302279451c8f3313be285c39290cb149d18d610c858b004e1a7c04e917d22961a7434d86b7096e18d46a588dd065a2044799828b149e47fc5258bdb1ba9352e2c5869f22fa1a6c1fa82cb051647fc6a54e918e021c140084e858b62226a72ac31f11c12f9e1f682d309152026912880900d9291e17c848e8433086425285ed0d56086425285ed002a2f9c52386b3205644f44934e3996ce19bc5bf4117822e2d12684c8f720512f9e10c84a50bda009c359902b02c2291c5f38927124210544668b650e0e24e400888931a112d965b2894d12962d625b2cbb512be2d92684ca330fbe1334036841d124d28ce519917098f32c2c0fa8aee97cf1d8c26a921d1251291e10c84a50bda40ac7958945a6461c1c00893c526ae4f22497c8ef27d1112e4a2844a90130a0c9fe46e98cd62db232ac2830caa0b021f1cbe7072a0e5c57543e18bda40ac79093f300210b2e3b1875711c109ae7998f1484330b2c04e821904d60f84991909112421ba4467843687c3249c991426b804e0274165821904d60f8437486b3086e0f8c467880f1242408a374c57f08661a9c91293c487c3009c04e82cb043209ac3ab909107c210dc8af857f244909ae27289270dd230b49278a2f051625041358a3a8dd313943748dbd23811ba635483f110123164795463595761aa41ba44e586563a4221bc6b307c620421f0c2cb0eae3c8404e8877101a4d5c145930f08264ffa1bac32b0c690dbe4f489e313ca38dc4ef426b90ee45fa10cc2cb013a16e41b7892f06560dd41f08fbf205609ac4938921083a105435388cf09ca0a643ee82191e8e022c2d8935c84d709ac79543e184d60dbc165809d0d5615fc2198f2b0d4e4c621bac26b013a4d3c1ba892684d724bc1b782cb013a009c9f281670dd209ac3ee905b26da003c442828d045a0bdc173426b8dd2027416593e502ce24bc1b7826b0b72009c3d387e30a6a0f843838437001e2484519c8cd259510de9f28161065612dc9088885051a0fb49e49065086d112e5898b2d17222b6407d81b487c3027419582cb004e4f8c1f088d5119a0a1c7a7844a8dd3027416593e502c2059c497832b00260dbc13585b9004e12dc3f087df0a7214ec294837926561c1c007828d07da0fdc991841d226601b40e384d901e22f6c37488f321351ba6986931b028a1ba47428a1b267524be165809d23f23efc6de892f14763cac4a68927082a291a497c09d05960dbc01391f91f7e36f42dc86b302c202140418037007240ac37584b70f4e1c0c52792111242249c46688d311ca47c420a84e5149603c45218659038e14e4497436fa12209ac3b187570eca0dbc9c387d908963caa3c7c5a30b6222e2225c09d05960cac72a844b0e0e4d5c7a3444b86561aac1f08963050e022c71843e18d561abc2bf816100d90dbe3b182cb013a47e47df8dbd06de45c48e0436f813a0b2c8fc8fbf1b7a28cc165809d23f209ac25b93e50e121c0c0b48161149e00644f28a391a22285c26e84db223e1e3c036426b813a009c1358edb225e0dbc22583e106560a4c00785bd82ce0fd2225c7d10fa616f21f0c26b07c20dbc39b82cb013a009c2258c790e6e233446c878912523b0c405841f0afe01b263cca33065a36f447088e508651e3e20e9318889709ac9a783e1804e449a1b7d091059609ac04e912f0e6e1d8c4589025004e23bc4438e89089509ae165809d0b721e9c1f0826b0fa21f4c272905b09c64bc46de806b04320dbc195873b18f2239460888e107c61e3a63cc26b004e3a7c7954945a6863c7c40f894493cf2ee458b8afb1662) (q (ReplayFast.packedGroup 6 0x432e40a908ea18720dc2ae92a6a1571734592509b909e109c4934dbf83d2321a6a5c8970e3a0c3406783a5119636d47e7802b1b7d22ae0f4833e85df25144a587a705de1a7c79586d9189e1b6c4278fe316ca2eac5d68b111a860bfc65c88d30f1e426c84088ab0fba352c2e281af271228fa455c71d1e8e2dfc4558af4a1370fbc764844f147f00448544387a44a113c24742ef8d6e25144a587a705de42ac3f18f2b0db2313c14e82fd1fc62d941b78bab175a2dfc5b68a19155229945888cb90e3a13146f98ad70782122c24981a1070e4bdc5d743878db232e462782fd109e426c1448387241e28fa855c2ef128a252c3d387dd1e56313c7f18af517562eb45bf8f471622420438e88ab83ea0e8c2fbc5f711950bbe35b894512961e9c455935105de3cac627829d1fc60dbc5d58baf16fe2db450c8aa914ca4bdc58849e58776082413642ef929622ac3d387dd1e56313c5b28bad05fe4bd417748ab928a27943f18f2b0db2313c41b921f05fa0a2c31a8289115628fa4f2c7dd1e561b646278837243e3f8c1458b650c6a42c44f288ab147e0fcc0d390169b83377419688e098570c340f78c2b1b82232a84ac66b2129413e2f0904ea12b131484a500392e6400a154d18f1b02321c36782a8a137313c36c88371a864224467855f0b89423659f830d161942065a1830d16210aa615489d8a09f239430b408f864e023a225c8ed0895412e04b8091154213c42915029919e0d42615c4c51855409630185fd01a236fa80fc0850ad140664308c16a02f1cfc2af800f10f60a3a144c1fd05120b02801c0430a4918d639e85650abe18d40b54ff9a18a24927fbd17102c223443574f7b91ca412a7acc1672176291a7abc73f06563d627a7d1ff24a13c0e47c8f02907320e42ae85c309b21b4c2c84f49801a400a6e1c9c71b853d1e48590aa9e470a2c0364f21806a00cc3bf4f1f951235fe1d19074836f0abc0db4bed898e20bc3a549d791da2fb24eac415124d20ce1d1883313aa275c4c080d1203635fc19e4f1b8616232a78cc0630cfa409a78ac0f5024d3c3627e803c9dfb4a541c14eeb80d6498a76dc3a907562b12761c38b1c363d4a75fc3a916bd3aa68408ff897db19f45f64e3991d638e2748c1070071200e18e88eb0ee20d5446a87330e6a200a71cc761107e460a70dc0e5069d3866393877897db17845f64e0f8c9e14bc3244ded83061ad267dc65f09e2386467d4dad96120e445914d8396160e4459247638bc203ac3b14cdd88020c341e94c81931231ee39490ce858f088c1634c2f95d20e5c58f409d8ebe02725fbc41105660fb2523d1ff1ac50b9e44282f905cd279e3838c7093bf2ddc2788b98928b251479588e31e31251679588e31a862d92455c32d2359227620b83ee8ec747fc30f46e988223a6c63d40b994ee02e410846e5877a496232ac325230118d643d90f88c1b4e1475445b99546193a2d9c0111cd643f22afc5631fed13a62278a4688eb2bfc1d68ae08897185c30f80e90d0510ce85d91fe883b26144d582ec843f07ac187821f03a90f462af801086df38e433386e885df2bd45d78e3516550a6666e83f305ba0a5a135c30b188102e615d83f0804f009c04e826b1d7e02e210ccf091b4105ae2f6801102ce1ad205cc09d0432162c79586d5017213a43e8939e817302743b187cb1e3102761b7809d0432162c273826b0172313c274853920fa1adc01384b702d60de414c9341185e0ac4636429997b613a427384b70f4e112c49d87dd11e624f4003886107a105ae1b7809d086608642c584e70bda09ac05c86b50db6005427485391bda41f435b84b705de4a740b58089053222749a0429986de027421982190b16139c2f6826b01721ad400a86db05de05ac0ce80870112313c013829917ee30bc45582b10c690a6614c889f21122d92177c36f013a10cc10c858b09ce17b413580b90d6a313c14c8ded20fa009c20e8de502ce11d43f086e50b660044177865488eb0dbc04e84330432162c13580b91bda313c6f2841d09d214e414c907d0d6e009c25b87a70fba248c00388d320e60fb45ed82ad117221845b292f507a34d442708c810d4a31e43a740b986de027410c858b09ce17b41358e1a813b086423a8c4f017202743b183d1185e14d6158892287a316e405c809d004e086435b826b06de11d436d84a50bda1ad400a816b0946470c1e88087011214d21e8c4d1096e1e9c3ec844b127623cc49e886107a213822dcc0b9013a005410c84750db612942f6826b0d6a05ac0438089189e134400b87650eae1d8c2c58b651a8632e43f2889d05f644e229dd08d00d914d644c893c89c32bc45c98b95164e089466744758172027425285ed04d608641b78e0f0d690e768b98c4e817302e43b1839d043102e6991876306de09ac10c858b0fae326c27085ed0d6a060c03680b906de08642c587d7193609ac27085ed08e90f461e886a517050f461e88dad0d4a2d9a1e8c6a517090dbe10c86d52646277c10c860d0b16251483e83790daa47fc30a86d70c2617841358027127623641b78015002e129426786b50fc60f440b5808708960a6c29a82091e4514d69a887e305fa12dc3d3853508624daa29ad351096e1e9ca08886127be25445d58d83175d112e43b8bf687a3009c13582190b1625141b784a523fe133c3f185e10d6a) (ReplayFast.packedGroup 6 0x369a9b9cc6b1efd44ce0689132840b238c42982050ee14dc65e1937117924dd458c536d95f22bec3928aef15e22bec57285cd24c54dae2d585688a3b083428e53699726218c5cb536781124f0a78ccf19209d4d965958b25160635dc5645361980a3dfa9aec3b302314d5e044808711314d060ad86b0a38f16bc8e3533b91ba1d641a8532d877607fc1a7532b87764e9a992d37117f62cca98dc45b08ba368298cc2fb09114a4e949929ca5f32d345c48b991ba62cd280ac8f12029443e442845b12793ffe47984691275157e398855e851f1cc443b8835221e3ffc406828f27fe42249e48294a1bf22942b490dea5ef06740be9364a5eb1c9467952f18b021ad266ec90519b94ba66b18063034e4c2294ecd632612018a6f6c13d027e1242609c563253a37b460949d18ac627428dfc837237d4af616e883724024e1434e88cf23614a9e43b8837237e24da23dc47b25254a76762855e9d1323c47445263921e3df292cc45b25953f763d3893b126e11747ee4cf3872e08941898cf297af23cc5eb52518d521642825c3010bc20eec22591ff084208244f28cbd069e04e40264ab19562412c54c4e0f801e00444f145b98e06383c2dc5221a4422dba219c69f08650d763bf835d119539964798e64a49f243c6e649cf939e2bea917cc7111e6371a707c5e711e2463c70789e7127622149965221976e2e046fa8b90a383313c42791c09fbb21844428a8f001e00340089281142e4ed44f14dc78112022c441846d127922969b280111b8d11c645288cd11ae11c2452c9e7126e24ec45288851242249c46888e71ce21aac7ee83d10ad116e62f3870311e2463c4f3893b110a16e42d9521791e6279c90b521d88d224e21bcc65117b60de42f3870311e239e4324521791e624dc49d888508d636822dcc7030356069c35a88f11c1e16e2908c5e1043e463c49c89c9119a018c30d85390d061f8c0e1920d878212428e1c6d7238547e62328f570105380e4798e02a387178449b86af119a056c94991ae9f8b10047e251af8bc224dc35788cd2612187a7ffcfff0e0e1712887c06900d6443a7ffc877126e24f446a91af0abe3ffa8e0cc4f0db20bf42e288b8a37f23348df8c4f12410f8639e856507c146fe033887711aa233429a91de8ec723b40338762a35b233446c835285cf116c17351a391b223340729380a31f1c0c7105183897e370a887d31d221e01b28c0c45d0e1224f28bfc1090071443e46a855d2345087e10f910f2545452e1fb841506760c345a7513d81ce02d289cc049078219ec9b9482b90563634015833d1f661d2430051338192008288fc82b2049443e10f939aa1fb1b542f089251242106c862858d0b063b640314f978e3a3214010874a9e9f19cc3368b7e9e3b2b443338ad69d170b6c0ef82469bab0e445994d4b8cfa185a05ac5e1016934ee15d82b704d915562aa85590a2d30ae104806c93a329ec7a74945976619cc57046d18cf64b6436884cf26c1250e4a18bb08da34b6487c92e91b7508b611692bc80b301644e886d08d9b0a4c0f34635830a061c1a9451f91b23a2c9b042ef970e250c5c442a9972e250c5cc421f928a1e9c1778bc7177e1c7428f86eb1e56087c3ee8b650602350c66288d311ce2e2c9828b1d0d9a1c04382929b123a2d3c5da8b79122629f45188ac11142360440a82a90ade36d42e2863517990aa664381f71856243c154491d882a113c9cc83ee8c6b21ec45c451f928a0bbc5df8bc714fa28c456087a716ca3cac6a18cc5119a23444738b8b163a2ed4333821f0fba0c045bc84c50c6a2d3c48e86ab0d5e10dc5519393179a352c57183c1186610a4743864f0a3d30ce4938493038633d248ecd4311ce2c741808cc517162ed433388cd0d6e313c48e89191be64be457190890782349c249938903824a6c60385ab1a76375231acd4311ce2c746628b8b0f4e105431a8bcd1f2e1c7453e8a3115821adc627829d25ed087e1778f2b16ca33145c58d4311ce2c744698913128a2efc5e3871d14fa28c456088a10f4e1f8c580851903ea0e8c4b2874f102a131c25f8f1d21fa2d3c7ca8c33106609fc10f50fd882a113449383ed189e0ab497a4f1d977e2c040fa8bc70e3a1d3c25f8a7d14622b0459b8f1d0616271c2fb50f98cfa46626eacb8b1baa2e6a6dccfb31b7230c2865cbbf178e25945804c6589d633ba51dc8e508e118d641b90cb0c6a313c51d828b18ca0fca51dc6a302d23d8451d50cb985a46fc51d8293065613941f981a702c23b1480b50c386560fca7e6c1af1f993e5e4938ff719e9306e16e83ee85df0bbc795891b8daa23946b091b1124233d46b7818125e2018a177c94b128a1e9c1778c1b0dd63cac5b28bab175a2dfc7a38a19155229946a18cd90e3a23344698f79086e2ebc43690c307ee105448d90811686432c57a83010f1e352c56b83c121f210e422284911656068c7cb8712a1f33d1c49650cb83ea0e8c19c50c3886e2ebc493881521962bd43ee8d8116d910de6a188d1119e20dc2af90c3124e1acc815843727e610a49b250cf92163df260dc2ef128a252c3d38f2b16ca2eac5d68b7f1e8e350c66c871d119a23447bc86af0d56430c5d7886d219e2db45518d81102a249c20a84291d0e193c60d50cf9a86234435590c3175e33645bf87a70fba2bd40fa83a32196249c20a90810bed))) (q (q (ReplayFast.packedGroup 6 0xb5412350379fc6313c91f4fe98e6240da147c88f05f220d47f4828ea5870ee496152bda57a4b2a25cc4b909413e2e45d8e259c4a22d26dbc45b1b6d0e3600680110719285e0068011001e285a1c6c00f149506ee1c681bb067607bc7c5486390c62e129d2cc571f2d4e762c485c6a6f70bec1058d8e99ef170c67b409f81a2027a88bcf6f26f6445c4bd537b905a07dc64249c78f5e271a679c5e119e533ee3d98cfaa42701249bd419991ea06626f9c66b1be53c6600992128eaf239478c47558eae1d529bcc6d526f140162349004a33f19d48cf4e2d8f9238b293ec8f524f94ac60d792b0a2271f5c88951d18fae47426c2c8f11b093c162118f048d2f173c34b4dd191ee37426ecc8f11bb14c46443918f0e6e449c64488f1126e1c3453982dd10264e142c18a37220a1e92794c36301fe03f4988482b905a20aa679cf290c2d157e3da8cf2851f157c147537b8cfa4fb248ec2f51239484e909816ea3e323cc8f84f198daa3c623aac72f0ea9107604a841c97cf113c5f34299863e0a62374c32b0dd14de69f5904ea00b224c80253378e764dea7edc8f91fb54b7647a92dca4fb39ac93e528391e64a0a958c0872561444e4719112a3a3239c8e84d858e1636128f4c22523d13c160338f049a2f238c68b4ec39d863d927fbc6db1fed1a8630a86a0a5130cac99b47958f2a4a2297fc72525fd1a5e48186969fa7005c7e94ccd91d2333228fc8df0a3d44f636b913c900723ac40146d18bbe1b42707c8eb1c1d47e644791f8a677233c99d49e585f6279269ec8f71a7928ce2328a32930f23b44c34f3f861a3cfa97ec90526f10f760d783dca4c323c493049f791de27da89bc8f3226d374639d8dd0a4cf23cc933506b8e5e41aa87dc8f121f54b861da92fca55b188c970524591ce49128f2c8f323c947d647c92aca3df163c8f7510791f247d232dc65b220d431e47790c6a293239c8a44c9f91ea327a80dc3a320353d0e39f8f42840b1cd4102504f8daa413a527d1c1149d43f647390fca6fb0ebc9ce52698b5a4df28c5c32124d143fe04590fe8237239c08d51678c2a462a8a9c8ef22cd329e3978ca69fe3238c7f8463d8c7a454a89fc4a5227d45e615f91789b1f0f046c753a381a21b3c88e430791e6023c1178469060d4e8639287ab1ede482c6518d8d130a4e6e4388229199d4d8647193608abf20d42af4281814a0a029cad35111954e3e9eb8b2ea70f169c2a35377856e4dce45e8edd0b894d865a888471a2d4bd68c2820d04ee09cc17a8246a30b081c8c252a78b161da262ac20718a943c69f98a9b10211f0e9b3893e87430e843e14eb991a200340088eb926d601a42c090f092872ecc4a18bb4a45b0aec03640ef816205fc07752298f5e46aa90bc58f0b0e22f2879c423031a46b286fc2e1048d3c5e2c7885e9bc72e2c5cd8de315c5383e39a8f169007083c97391e10ee11d660408085010622923aac7590eaa200a6dfc00f27490b2619082c89b4f13145bc4c17801a383a609c31316412d866558dbf06a116e60eb803a8727087c1c985b914774a9c8e08a4f26c24dcc447888d14471174007800d002243ca2dcc5b9264525861898f6a8fbf235449b45b98726087c23dc877126e288c238c8d518260fa649e93c5221e4604916931a8727087c23d89150fbe0e4c6d387e111c63aac7f88b5112c243145b0439388f6245451d87d726a2087c2dc87df0f4e305c86f8471246e313c7f185d1205a0e4c1f4502da05a2d0a1c9c393121e485c85588caa1bf24546a1910f119a31c449d845d151e4594007800d002246ec9409217121e28e251dc21f08f624543ef87e3013a238c7558ff1108e2d44490922f0db6313c2e282b7057622e43b8888511aa236c39990df127524562f086d514751f7e10f87df0fba1f6c6d390a92382245452751c192ba257c5d84a4f949e2d6248acfdd121e4d4469891c1122a48a499251c19666256c59550a996963ffe4ad8b42922b3f7448789149fbb2f244ad8bae922b4d44992895b062637345bf47df88f6087c48a87df11c63aac7f8896116a243145b08da791e238846d3893a96a3214436c9090922b087c23d87d9182e24545a88dc7975a257c5ae4c1791e63ffc9bb8c711276257c23592c721512d4610f847b0b721f6448a9237043e11ec3ec93510f4e11c46e391c110c24f8460b895f16a124562dc8d43119a31c47ee447b843e4c8c48a847b0b723ce43d390d72702489c97a8d68a7032cd44a88b2aa5eb4bd44a8938117954bd657a92f5175d4e0697a8afea42f0c4c6e68cf315dd245690b895326ed11ee48a93230fb24d4410f85b91ad2435c23d8bcb238725445d750d7969a412e4a88b429ad32eb44a88bc488f71f749e28f390f4e11ec5cc8b3516ee0c4c80c88cb17321f745bb84f10f4e24f498d85930efe2e642ec85d716ee13c455e8a2d17662f946218c030df218c223dc7dd0f4e25445c78b6d16560c4c89485d720322e3c3ee8b6d09e21f6488785e10f4e24dc49e91c32302233421c847b25261b4c45285930efe2e3c5548a190436310c8258c0d16212456991821f1ad21f649a887dd0b721e9c5c28bcb172a435c5b98bb90b9a24526b4d3230fb24d4410f85b91e7235a490b92f89ad34c8c3ec93510fba1e9c4a88bab16da35a45bf537791e634c47ff893b13ce11ac5454da7a38e) (ReplayFast.packedGroup 6 0x5ac1e88891112608ec4778703269a1cbc2f088e911c21aac35783fb181202f494e92b5280108ee477872f0bc223a44708703026e0cb49ed93d682d705ac10c887d231d05960b28f3482d74d340b5821904761c0c60f43d187a208620b5c21904761c0c47785e1285e05ac1e888911c0a4abc9de889111de1424625871487a31c0c6bc423ba69a08ea1afc8bf0fed08ee3f382190e0623bc2f086ab0d5e416c11d892f06be22443c5940115850d7e2f087030d5e23bc744835f034e1164984927d0c32143433c8a970c9d08ee2f087030d5e1aac477942f185a059c1e893d718ea003a10cc219110e23bc11d89369a13221c6bc423b8432221c39b87070e1208ec68485650a1e28ac51b91269a131cdca1882dd224d086610c87771a1136be4778089217d307e47785e10d56416c48a8c1f127e21f49914c1f8bc21aac9748c1f119e503a684c2191cb532ee75c929c983f178435792e9034e233ca0d4c09802e076c9b585830ee11d7e3af802695873ae4949435f8bc21abc35588ef127e069c974846d119e08dc1af8a72925f23bc44989368433086448d87070e1243bc197d1532789086647787070e122b0c497873904321c24383800d065e006210cc707125e1ce4287821911de1c24449879f146e24e24e8cb2b1cc22d62497c2190e121c1c47794112836312c49c4219a69a23bc38387091586086465d47858b0624a2197c7070e12256c51f421991de1c1c3848ac304320cbc46787390e5e50e467980832336018a197d323112623bc3838709158608642f088e526f243943c2892f1a121f9c197913b016602f49f2432f802a135c225832e8f0b178493484a309563b64a20421991de086439b888723f208ec4e88e9708ce29ca11dc8ef0e0e1c24539421991de086443e823b126d142639c8c09002108ee10c88ef0e0e1c24561823b0daa14248778465240a020a11dc8ef0e121c1c561823b04321f4c3e5887d0bc20f9c3c2850f1cba00344f88a73182e3d246d08a391c5650e440f90f5089627a23c2c2190a130f7474f43e791ca45c210cc8ef0bc21424a17821911d21cbc09b88e1065a0f9c36a893711224f6c88443e791de178447086af07ce24ea10cc5090476178410c802720b636bc42a42198a1250bc47785e128121e1436a89371122381479a8167158608623c2c509285e08ec47785e10d561abc616854b02ce1e1449b886111222b0c60f8a388f0b23bc47294430b6e1cec3c2901f127e160c99a5443865644eaa04c509285e23bc2f0873918124f6e9de80108a1323bc38487071586142465dc935001a4b4a284c465237105aea1793db20b614240b5423b91de08ec65d94088a1323bc39c8508983f305c60f8da0a81308ec72dc915264531360e08c4c847723bc3838709047621f472d52bb8f7e1f045764283846a3e1211dd2bb04764c8c4728cfc8477114c47787070e1208ec8ff86d30d3e10cc16588dd065a0a0c49a9408a883178436a88e50c3d4aee47787070e1208ec72d8893126a4aeaa1fc0b3065d50f611a879ea40b0cb42194e5b9cb6481285fc93f034e3cd435a84ab1e0d38ce85f93dc98e70c9c63949358e0e1c24008475ba0b61d6c40944b388da24d40d386b51e6a005400b84b31c6550ee7c585e11172009c2e2861f0afa3b62a1cc75b004d4f962f093e500c550de3839320a86b178498489c90c1e0714359848f261615a2076c9c901d945ae445916aa867503c2559410a863222c4094ac3802e003c2878893158508ee39d832b001e4e2c449823aa85f1194863542d8b0e171a284c8910a121e6aa15c08701020cb412a4d579aae003aa14c2ad052d509e2d685b10f35095612a83f4a84b0b6416a879ca8470b6c16f879ca8432c4ca0fcb91165a35d456c541d851620ec4064e0582d2381461652f18f2e22da778c0691de10a1e14383f29c0b4bc4702541ba82228dc603879ca8330b9444d5417807600f43d04c098a123022a0ac011001e4f5a957c7390e764f5a7e9cb1306162cb238ad2af0e2916f627f8fd284771e7411d81df0b7a4812a09cb8117222efc9a5903ca8231e846c3879aa81f16ac2d3879aa81b1e742d787a0a813143c01d87a0a7ff1c943fa485791b223541488856a7fb0af410b53ed809a09da9f5d3e90ed2160c03650aba1562c9a9f4c76f057a1da29f1c45312754f860fa85f6a7870be422a93c2a7bf01a4033885e956b28945388ab51875287650e8a69155a30ea9ebc03d0072193a620cce9177d0e3e1c78c40a79f0bdc60dc23304e904de39a813696cf306c1f94671917a22cc16c83028cd3179c3228649279e14049eb46658cca2d9c3348ace8ccb19943388ad0a7bb151c2a285850b8d4e465a18b7f16b22b5c9c88b10a7af2a5c79ac6b51e6a1aba9eac5450952366a706c32508be38329e9c20b0ed54f3e2f386450c9212ac54b86b49a3b043c68e53cb807200ec1c253c38922122c9e0c1870389390e4248c3890b701a4033885a9c33019c1078c5c8cab27c40088e6b22ca19547214255a1760a5a0f8c4f31c3101164b88d8d008a07c412a53bd8e1240ce233893a9fe33fc45a8921e9bbb3774819439d873a24828fcd1f9065a05a44f053b588ca119c54551f9911e0a448fc873d0aca204a899d13306711ab607f86ac85df0bbc5c54bd3920a242c5e953af841a46149d3c27704e6)) (q (ReplayFast.packedGroup 6 0x35a49c687ab0c4e45e492182bb117a14f43b983c71eca38c424887590366157c2ec47738f5636641384165802a0592313c193091e122c0d9819d07160f1c79a82490bb312544658cb70bb21dcc3bc877b1e42364427a862712e6300c0238127150110469e281c109220f042084c738ab202f448d93c5221e0fa46d78509a86e0e4a0a0c0bd12361c1c38485c901da04fc3848703017a246c9e291ff05fe1b5c04e85e117ae381446688ef1266142445a9179028114269e287d70fba1044875940288234f1433e861d018604ec1fb93510ba23ce491390d7270235a47b2855f06762b9209dc48f0276122a09fc69f0e121c1c36991ff017a246c9e2845308220b2c62c82df21dd03b605e891b278a027463980ed221e142409f8c0481db02f448d87070e1203b470285c9910a43ba076c7090e0e31cc05e891b278a02742f088cd1266185c031867d1db2172417c80ed002a50d2702c7090e0e02f448d93c51272116c8774c738ab202f448d93c508a61c1c3848c731cba43ba639c707013a178446688d90c2e018c33e90270d660fbc2e48c73229d0db60b292f706da123a2aad0eb091d14ee2aa92550a7515562e185830aaa22f42a1830100950fee1fd89630b8234cc4598ded85fe21726e0c049228104fe05e88830bc21abc09f81a7197536be05e809d0bc246048d786d723fe1b4c17f8d33114905960b288a49af308dc9034d6b8fee1ad2334c09d11e219dc3344cf38cfa427263ac04904e131ce00a80bd123602740b48dbd065a11941f785690b86160c9e48ef0989721f43e8879e985b212c983423991e611a411c832707110506245848f1e96050409d861c983f2a2483a8a84981323346db40bd817a4c8c561cf81149d18de4768636930f1f0457e496992522054901492fa2f247ca48ac3c504dd08063ed8200912711a49644819a7e2404c56340bd813a4c8c97780bc8ff31f3439793e88fef169c2558f348f5b4d5c0d3893e8ebf0f0477745098bc2352c2844757840e45ea2dbc72f0b6d17263848707013a24d400685c90ad10d7e1af87f8817b1b5447290fd1242249405e82bf10b11c565e5871f17791aa627f84b48d4f1c6c2db93508cab23bc87245c980d213642f086172286018a2d9c7d504dd02f62f084d90b061d5c359409d817a02742f089150b6621dc238c471126d16ce05e8e5a8a13178482b43dd971e1eb45d540bd813a1c1c38485091f0243bc04e85091f024c8c43b87090e0e02f48fc845b051e0f7417c8db711aa2334641943b24223b12284c09d278a1b5447291b1149d120610d8cee843319544799164813b02f42f0809d122a0864478918f12760b9499185092789086604e8915278a34c4991910f017a17849138d69270215641c98f3921ae086436b91ff0da616cc17f842126e6205442582bd26a2261c2408861110643bc22e848f091606741dd86b50a96157c3f98afa843302f404e8393122a4f146989323221e178435582190d5d16ce04e8915278a34c49c0855921ae0c4c79c80bd072635a499186b70dae47fc36982ff26e6205442593510b6625446f78b108b6705ac9e28d3127024c8c5168abd16ee2c6c80c839107d224f42c984391196175c7944559922a4f14991910f08a624f449d888311b23d64877450993ce11742d9448191763e2c8c0859f1d6d098e17e820904ed086698682190d42416c4b18d6b11d234d430d848106021214341804f028508662f0809d0d5e112c09f81a7235e220c65d413f92361784357893d1276220c46692f71976018c30b815b204e04fc10c416b8f561ecc5b7409d817a1c1c384816b1236027436b91ff0da617149e290ef05fe0f7422d93c922f2212c159848b0fc6098c17344a981d20d3a04ec16b12361c2438390ef02d6246c9e2809d0e0e1c0c05e888507ba0be422d8939119a50ec254875f1096272403144a98bc21f8c9088cf30d060f04248848b027a0afc929861e87f323cc639409d82d6246c384870721de05ac48d93c508a61c1c38180bd07ba39741fc88d9004e2fdc2c6809d10b90fe622985e11cba0be446680630c2e37b434143dd910a0be47c543d185fa09dc15e88b6851b0cac007828d27160fb20b5c16b264508ee1df91ea843312349fc849082d74bbc9a6816b0e0602f411d84b7043223947de8921124a43f473d907e84332f749a8821884774c8c0b58703017a17844728fbd08964fdc9979331061a0fe41cf904c82d74d3405e823b17ba4d44381816b119a23cc1ee84b707a208621eec5e10896018c30b80c30d0604f409f83dd1c4e4ccc997830b0722469c826906926610f7667e892507ee389c5f091cd265d05ae99180bd047605ac46e83dd0a1212a43a0828d0d4e0fb2284c0bd02d60f7446e88cf0476172438185e10896018c30b80c30d064b0409f80e70706142442a8e2726664cbc1858391067a469c82681e926620fdc404925107dd14264678cfd149d0f763848707126a003c3a0416b82d64c8c1e8c8e50d4e24920b5c0bd047605ac991423b8e121c1c38183dd08ca4e2c5479281001a25a450b421990324cf43a58bb717762dbc6888bb882d702f438187070a2a178447290e52882413c6e086832886039c49a84b50d52156463b806c817b02f410c87031a1102f610c870311de17840b5872f017a21f43e58e891a3636bca0d40bd8432) (ReplayFast.packedGroup 6 0x1c24877409d851a0e3447983931d5634c422c8707082224e46c38627013a350c92c88d31cd647c2313c8e71bba189a04ec28d072634c438388f308b224e42088899013a009c8548eab068e256c9b84393871a23cc52789e705e63a221c6c8f30e12393a179c88508e10a36146839305e60e3488789dc871b0e4c75582f3071a4d4414680271fba42a448788a513b50e3647794370eee454c511893a85e7009c1c98eab051a1c1c384893505e6350c466925910720e3249ac28d004e0e4c20887091d5612cc22d893519b210947608c4f05723f4249ad0a91fba243c9a88347114b256c99244b38e121c1c49a927888231c2438388ef22a624d4006800f147e256c00c8d4310fa233c5394393804e0a3452782f3114a1ddc1c9841109664d8444287de882348dc9a8834712be10445a948a5949e0bcc013828d0e0e1c247448885114a27a496588d513ae2d444239113212217148328c4e88232d7c2e6841093d30b5c4eb8b51108e4e2445a87d70b89275e81692370ba24d441a3895f16a6493c5af48a5949e1c1c3848e89110a009c47791b905c21d644528b5316aa2d7c5ad85cd0e3e1042452c027149e23bc38387091d1222148dc82e10eb2257c1a3c8a516fd0a360138ff106f238c41a389d7082a1c1c384809d051a24d460b8219071a003451f9281151e26f44d8802d0b3228e44f485cd072202341ced3a30d424e821a3ca4f068e3fdc67a839d119a4ef44f38e5b12750d1e52787070e120d1c744d27b147d38c64779437277a38c48a989d708a624d4006800f147e3a7c5134e3191de38c449c8e5b88ca4ed472ac95f147d38c643e8a4e9c4f1e5487d4e1f82ce3cd2702c79b04621f9a6f6c72f0f961e6a6decb831cda2e026d7c31f06a536a67a78f1c93ef08c44fb4d6b821a446204cc5e70356069c6b580989b330034a0a4cbb802e3cd2641d1330bf9261e435898698ef077c1204c739b1e075c1234c218e36232a48dc91b175d302e593839116193026599839116310dae4be8d8d12d60dac07e82cc9807036c28e4b7191e611ac963800d27951476475851c9467233c39d8a7e93fb08343b649dd9a86233449b893b08ba31c475c49db92362dfa4ebc453082a24ec63688cd11b22fdc6278cfc93a30abc14b44b3a45e0bcc471936111aa236c49d84b3126d1bd61df93ae89eb13d437a491b975a1c9448d49cf96221c944e4c30b1b99261e1148482930b08dc7c24933806a00c47988a5c914b2ebc4528b1086d7261461880fd06d51bd637a903c8bb30c4c2ec491b971e2d0c59585cd1b5122965c78b43175617340a04117822e2cb241cd281001a004400791bb182e40442e6814114711fde3fb898717751fde3e390868ee72dfc6058baa8da700543694763967a199c5a147598e5e42ca37ccb43165610ec5ac46d791d63952369c4fd23ad1ab65e5872525f11a8637c89fc8cd32fec5954627863a0e049ae83888c27387c96a45d9921e3e32287c50f0f49172617489da8ab321dc860453d8b9a232c394903d0d5a37a229dcc091efd14de4b589dc8a1346fc44792bc857f122c248922524aa0afc21ac1870869027622d8415013a308449282df18c511c6479921c88232ce49318b0687f72eb43d98b6c878f05ac5b887bf176d0db684088ca868f119404e8a3285e7239c81b42c1939e2c5a14dcb3b1e221c7c6d9416593a22d0a0a0c71f24c504fe3ea943c81db2ebc5d58b11226a2bd205ed3ad1f310276627869f18ed018e5bf8d73171d009e05e891b0bc2009c43b806301da11c2031c0bd004e21dc48d93c52302027441c91f9065e443c17c845b1b6e018c14788d51906484409f4063817a027441c88770bc20be422d8db7028222ec46686d71392018c299861a82833b1403682f3116904fe76293aa804f02f448d809d0bc24f14013813f221e15640a084cf09b20f1c92a86ab0d6a1b5c8ff82ff07f60db20a0c0bd123604fc2ac93c51a62443c01388ed013a17843b189d718e619a443e8883072605048ff86d305fe1084452845d1276123c24588d511b206741dd8e190d6a3cd402586a70fee005c2a1829b114e0b040f48f39244e435c9c08d69271a464c2af8afb23562bfa0a0c39313ae1d8c47685e119761aac35792e9033a14ea09fc027017a246c9e2809d0282381446c893301da0be40b284d9027e495436b8dbb25510596476876313ae3d2c247849124aa0d1c369806281db1c2438380bd123643ba013c0bd12364f1404e85e101da137426784d9004e443c2ac83c70d561ad436b91ff0c260bfc1fd83e9114a4bdc0b2886110fa4114040848f07264d4449d917924860aec46a88d9117a38c429b8d690ee64e321fdc0bd013a142469943c7813a136426e80bd1236258c28483fa804f027407684dd096e02f448d93c50282381409f88ef23fe0bfc01383c71169009e04e80ed09ba050470288ef017a246c25b8027078f20546b49203271905063848707017a246c2e4413f9f7e04fc350809d09b2137405e891b278a178470288cd0c3614cc29c88b31bda22ea09fc7090e0e027426c84cf017a246c9e29225027e36f4146808321dd03b60a080bd12364f142f080ed0da61b5c2ac910f18e6220c452845d1276233404e91ff05fe34c443e88f1072623549f4841102ca4b1477b935111b2064c43085d11e72146491390d72702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95c3d088cf11ba4caa4e0d255092524d605d87d5009214ec381491b846a0bd413a48fb820a020427f8543114b170c9914839825e02ec3ea837d078201247b88135069e1c24735810503560204937848909fe095c3d047038a06194e2df85428a7704bc05d86530faa0df41e080491ee204d42668039064614ec0838d2f0e060d3c38483531cd6233c41c940c8e071f5420785f104ea08d4381465381761f5409783c10ca60d3c6c784250be1194e05d87d5025e0df41e080491ee204d4452842524aa23ec17a82570ca523ee3ea8275046a23ec22e849091f739ac93285030b7e150c2c688b72645229605d87d5025e0df41e080491ee204d438486531073095c2494653a40e39ac082808124de45a205dc0bb078204bc33d81350ca632f4246845d08b2047c29ec3230a79194e05d83c1026a10943099323060234cc6c48d0b08ba28da309c7dd264502ee1e0812f01760d3c243c4251e550bbe28e87db25e902ee1e080f50ca204bc33e867b0c26194c0f4820d05de0aa492a8d2f26fa0c8c08f81ab189a09a424380ba8ca723749738d2f03d208341544613826a04bc1e0804906021f746c48d8f03ae08343cc925508460bbc2e18df100721d0429d8ec5241e22da177c1ff041a07a433d867d025e194407a82ef0072194c26686130551194e0ff82ef007219ec09783c100921094697937d11be047c0d58c4d04d2121c975461380921f742e184870a850bbe10681e90cf619f4097865101ea0f040248323020e34bc15487dd0b86121c30942a985520bbc4a185cd0c5a27043298bd118822f1a309c1ff0a8613342c68039064634bc9918301116e09d417182468a6738bc35c8ba6817719ec0ff8209041a04bc1be81350cfa0f04024925500da1e6418086130176150c2738015023e06ac24640bb826a19ec33e83c10a66171c04485a310724c3408f8191064602ec69786b50dc120e61e08107063a4f2c99588d109691e66384827509120ddc12347098116021c17a8275146e1222350c3c100923b4c2a385450386161431cd25525be01b2243c3c10092121c084850109fa043401c8d211cd5121e1be83c10092121c13a8d8f03ae18e43218e69020e08cc73584fb0c4d190e123808b010e1a8231cc323063a091c043811e890f13ac07a83c10092121c191831d06424e9c08f834303560704246448786020f0469782a9234a0bbc6dd848700bd0aa61548b9a8c4f00e408f81ff045e09ca1bec3c100920df431382748a7b34bc991437d8782233446c835503fe46b4207932b11aa235c02482570c86050c1be863911de08d43cc92eb0a7a14ec381c477092118e61e088cd11b20d5412b81ff0c71190e1e088cd11b20d5412b81ff235a4cac6978049038211fc32181490cf61c0c384808b04660b8c47d80270e1e24f2384c24711e63caa383c58d117a4c8a381c3c111b234bc356c8ef1e55190e02481350c8608d43cc89f10b7e151a321c37d048e022c1718eb527ba190c350c517002a047a31cc3c10092050c769863906fa23ec123869d88b61242313c8d91a5e17c618093228a7b0f0402480390b723a7424382748a7704140e08e9c80ff0e94188807e814f029c0bc8c2888330c7c1a9841901d60af403645098baa17c20e5c73121a21dc410782070396160403644f58e5e3b42259c027273d11ee38f8f1a886f3f843508b9a8843446c19d441186263e321f4c72f0f9e0efc8f588d928210e4e5c58da7177d0e3641d8ef911690de6107876a868f00446df432f8f9e42e2161c4b70d490a3e479846312750a36008800d001e28e204ec8cb1a2a0d8204cc45b0915009e04c809d111e463c013409d81320274991828d08f5027604c8a3b0e0e1c2474484b31efe20dc21b8877119e1a744054027804e0de404c808b010e0b0c70191f9111e02749139323278a0cbc1f482f91b6e0a3c22d86eb11aa233446c938d21ae4e046b48313068e3a3c4a885cd19a22af453c838716360e341de8ddb15c10e3604c8491091618d4210931c870f17341c8920b27463dbc27a86a118750d1e5bf8a1915522ecc856853c813b026451d853b0a12293a04cc09d0bce1c0c4788e2112760b9404c8d99238e279c2298a4e813b0274991834711e60e3417989e721dd0d1e04e832f004e0d1c1c98f391ad20e1c4a886ac873b07049064393851a4f149918453127624f446b88d911060e4c0b390ee872732ec12a428d8e0e0a321a3c09d244e0cbc9e280272646116c44282f9221e24e446c834707263ce486b93811ad20e1c74789510b9a37fc5e5438792362dfa1a3c347013a4f1422d9323110a24e446c910f0dd60b0c913832f004e0de41c38f390ba24e046b4839d1d1e254455e8a2d0a790e1e91393c52646104474785cd070e2544313438785f23ad445a9225070e212c5b381c31341189e3eb8e4c88232eb45bf80bf1656273c5d74347813a4f1422d9323110a24e446c910f0dd60be41619227065e009c1bc9351068e0e4c79c90d7270235a42088dd31d1d1046189839d96fe2864554853c8727103c6078be7091e05841de8f4a868f02749e29323221e1bac1619227065e009c1bc8393073a0d1a1c9d22707260e7674785cd271a4e046b4895120e22af45168bcb16360c2c1c8839c87272eb45bf8a1915522e3c05f8b2b16220c2c29e432fa6460cbca1b8777051b) (q (ReplayFast.packedGroup 6 0x101e11b8c9e86f7211c98342ef9c5e2e9c5d986b917110aa61858c7c845b232c853833f062230c42038d8c8413503c2b441d3835a041209dc4ff09a2150a097c8e300da332461c40bb80920f0448d830125f6363c4f881c101760aec24940bb8092017c18083c125f6363c11880bb038201b41ce84930356062c0a140bb80d201ac2e1821709b6212c978854280bf0f04024805f0e1e02ec3ea891b1ee204bc03681d306024bec6c7820913e207040a180db027613fc2dc42098b861c0c43f858d116d074e991870f025e01b405d83c100921f547b8891b05de13ec06d859909fe13342a1412f81761f541bd40bb8e1e02ec33e83c10092074c21288e7045a14e4297853b0c7201b406d813d04122794154812f27f6437a29dc8e7084a0f0429d8d2f265a0c8c2cc84ad0b021e1229dc0db0552166409e88e7084a0f041be835111ba237c7b944ad91ba237c25a437d84d2124a116c1d311ce109438780bb0cf619f402f83c100920df417d82f500da13ec06d813d0552166417784cd1be208b42a184ad0a764f3412b85f12692115c1bf45f188ba123229dc31d068a4e9a27dc42500be0f040248d2f1d3a4cb419181c1045a16621bec1d3084a0f04024827506fa4df41f482e109150df63878d8f041201b40ff83c1009209d40e984250176036c09e85b90e1214ec11642ef91ce10942c385891251087e06d859883a7017c1e081d301863a740e0861306fa4c8c180821f1b1108b6266801109f6194a10fcf2b017619ec02f8cbf07d2022c17182e1020a24fa0e9c0bb0cf619f4328805f0782012410f84eb0a5e14ac11682ef26460c046c4821b03a632fc72c83e883a7074c5c98e6d1721074e6de85cd0be217fca0987ab03a517c62ff941319de074a116c0bb043e14bc1e0804901b604f4116863f03fe0d2401e84fb002214ec2f882748a77095c29d82468c7f17c46c7421f81761c1c09e870f0c7e087c04586130be20fa46c7834919951c1e387863f043e0f0402486390c2617c42df87070a851c3e02f83c101ca070c74e463f80be01241e081c10286021c30985f11b1e0fa41a4853b88ae31321f4c3c1009231cc13a421f8782012410f80db001a18e417a861304ea361c99185c3116e16342a1422d80be01241e0814305ea1c241a48d8e843f184c02483c1045a4c8c09dc3c10092098c03683c100920c042e18d890a86133401d40bb80be0f0402481490c7e1d7c06d81c1017604ec10f822d0a761c3c389870f043e017c3af81c100920f040a480e90faa0fa448d80111b351c4e30991970a8a4f742c2826300d91c3e05d861300be1d7c02483c10292036c31f80bb0276087c0e0822d0a7600f427f8011156e465c9d38209114a01b229dc64709fa340a1bdc20905f6363a10fc0bb00be01241e0814901b6184c99183c100920c042e082751b1e151c0eb84fb007504ee05d80490276184c7ae413b80be1d7c0e080490782052406d8105045a3c3402483c100be1d7c0e0822d020a052406d863f0276087a116c1ff045a003a10fc0bb00920f0402f814901b603a444a803b145e327c4cf821f0fba3c2210fd2f51b3504ee0828017002217a444a8ab72626192c4788711043e4e9c9758c2a820b1c3c0138712817701241e0805f0292036c074863f05521664212875f038202ec27d801105ea04146c482e11a4d041602f80490782052406d80e90c7e0aa42cc875f038213ec008810508b64e7a082c05f0ebe01241e0814901b603a431f82a90b32070427d801105ea109409d40bb80920f0402f814901b603a431f82a90b32239c21280bb00da08244f282fb26c6363c3ea824705c204ea05dc4cd0a8a15043ee85bf273a161c494405f8176041402f864306f61b4431f853b084a336476086a18b1e1b8a31fc3c101ca14f60e18ed28a77184c02f437b80be02ec1e080490a7a041c18e863f0d420394095853b084a239c1548931015e0824134806d091213341bd929509f63ba229dc6a1018614f418e863f020a017c32187dd01ea14ea350c53d00be1f749be93228c7f02ec1e080e911da47ec30e932b0b1643e229ec05f0fba02ec1e080490c7e468408f812b0a79190e013821e8c7f017c3ee83c1038206ac9918425091914ee5ed853b0a662dec7048b7c8a67189c29985fe8c4f173c2e68b8c8a772ec44a78bb2855307fc190842511ce4d1202fc10501760f0402482a90112043408581c125ea017c29d80171b3d14ee05d83c1055207047698105021601240d593a706921232154c105017603d41e080490a763b4c35082ef038618fc73585011eba13ec2d785a10c4e15240098323020e34bc9d3824703d2082413a806d0602121426c893d17b60aa231fc0bb0d420df408283c100920bd46c7827503fe08cc321810909fa18fc32093d68a77041405d83c1009203a406d80e502561e64057853b0a8a13ec27e8e6b023e0bd460d4799802e07fc8c28d1f001e189c2808d9a8a7702bc266925500da0bec3cc410581760f0402487d51ee2246c0828e6b0a061a842a3854501d2036c05785a509a24f546768ce7023d04163ea83c100923dc405d8105035607040408ed309fe03942a385450b0a04be92a931900d902ee1e0804901761f547b8812f011220e421292550a7623ea097c049078202ec3ea891b025e0df409a8e6b0a0624d492a89c1069e) (ReplayFast.packedGroup 6 0x1824918413d8b1a185a091c4c5159d03c618f841b07e60a64033806b05661b8c0bb40a781d63052046cf5d27b900f618f841b1d8224946528cc910a6060c82a8207053100462158ec0801f3a8c5c0400d801e004400692d321de00b45478a3b253621f447789391d1200b45478a3b253623bc43e89f1001e0044006803d145637b4715802713860a344868599198a2f5c2298a4b0ba231f2030c33d067205e41558060805b28bc008800f001a009c4e1802d0b9e0a9c525402d8022003c006826b13c61c7401389c31446368448188cb011a4044495813d1e9226c40168e6b014e48a48038ce901e2290c65f8e8881e31c743da8397044a2f8c18b8315024633bc2cd84970a6e21ca053c2190022003c006826b13c61c7401389c31446368448188cb011a404409e8f4919221ed460789bd136200b40f481ed014e292c1a38e8900220034007831313a602348088309004e03c42079154868f39ac008800f001a290c65f8c1a814f240c36189f917da17f425f80a684330044007800d04d6278c38e80271386288c6d0890311960234808813d1e9232443da8c0f137a26c401688cf11da292c36189f917da17f425f821903da029e3a480a7122d086601389c3181e0044007800d04d6278c4a78347027a3d243da871d17da27e464889bd136200b4914874d051a205443b880b101a152c2b3869700d605d414a897d1ace0862511c011001e003413589e30e3a009c4e1813d1e921ed44de89b1005a288c47288e7149640441d1808d03ea17dc8038c87122212fc4e98dc30431288e008800f001a09ac4f1813d1e92288c80883a3011a07d44b28339102a0fdc4914a238022003c00685991d11285e4868c9c8c17238c41e873120690b1e1cb822519be11042218313193232042af419b844a0e5c3da877b118e0d941b0819b0e4e1e0482e8cfb01f603f46968c3120de0b1a135c26b001a003c00882a7a27643ba135c00f0022003452590ef004e270c2e7813d1e9239545458c0f0022003c00689bd136200b42cc88e3202228fc1d1808d12b61ae41a3884718ae027c49183f7082a32e44e9856f12223aa20fdc8ef032b1f3c39787a0830b1c7c154413d80323a2201bc5cf1939006651f80191445006e60a8928803328fc0078011001a00f401b8e6b13e2009c00d89c322ca00643d38c3b068e0c0409e8275151e0eec1e087b30f5640448a88a17182e3ed452584dd0a8a19dc2849280803327c451f800f0022003401e8019151e289c09ec30118961f4c43e8f8a81e30044007800d011a0c4c8088cc113a5006673589f1003645940078011001a00f401b826b142e07ec0ca818500be0f040e180192022030c09e80f1011a0e4419e833b0bbe182c0f483f7020a15142a0826d0fba4e742428c6d2211061646f88d11cd627c400d9165004e270c51f8011001e00348a881c50a1201a40c292352656292c7da901083f709ac50b8e6b13e2006c8b28027138628fc0078011001a00f40fd8c7322a107ee7358027138628fc008800f001a00dc3af83c1028619ec33e80c32502292c35c911c832b09ac50b8e6b13e2006c8b28027138628fc1248c0f0022003c00689bd006e26c40168c9322a2017c1e09011011a0e4400c80c3027a0cf419d8c2903d20a9c940810504da377c7048c99090a13cc07e8c43127a07ec0ca40198022003c006826b142e017c808808d038639ac4f8801b22ca28fc60789bd136200b462089e324262d4489c8a4b0fba4a041c389870031324e8b28027138628fc0078011001a00f47358c738a124a044788c9314963ed4808859921dd310673589f10036459401389c3147e003c008800d007a1f6c5a89151038a142403492810a2623c48088c931f6a292a5a8c7751cd627c400d8a3f0022003c00683e90602289a135c027138628fc607800f0022003401e8e6b0cb64a044788b5122a2330c52586b90b9e17f42628c1712b60d1c18087d904d52d4601389c3147e196c94088f10a32303c008800f001a04846208a4b0d0a1ae47da85cf1e6617fc2fe901111a2237c06184c516a24fd2620ca3f0022003c0068a27198a43ba61dc00f0022003401e89f10f4e1ee43d88c17151e1cbc47787a090d732643d885d51af613c470a86ff10d509ae008800f001a00dc4f8827504e20e2c1dd83b5078207a4808916504d6454261cc45906fd30ae60a8920985323c47994c1b92a62a2a607cc0f142e19bc51f4c0f801e0044006803d1cd628fc66d86671496324c4788a2e96a3083460b4a7380ce0a2c8ef4a3b929628fa51cc5d720a128be51f8a2392964a6a435c0fd18861e043bf886b1f7527a618e91ea8a7714eca1288811c49279e47a8641035a50424eed427282206b498949db9bf61e824ebc04b0a91273e5ea8fef021a4a3a4e0c8d911aa0eec8f54935884a211c760489d91b22272498d2350c35246e2a7886f0fe51a6e8bc818f0e7a1dc42c584a50d3601b247dc5e311d2135c30f91790ee122963e091aa912b009c5948b57174a2e8c43b8bd690732a940138ac08f331bdc3768785966e009c594471380ce1b9a387c27d07a51c2639c84a321d11c1e5c785cd16fd18fe7f080270c4f18fc3138b7a8e073d4459a4653973e2e9c40f8ba28c7f189c741453ba84a3522119c23323c914e6a118c76850f0cac143452fa53e01b227dc20f00d9))) (q (ReplayFast.packedGroup 6 0x159a55fc5eb0bd202024fac62b0c5e1bb478049e7876a334a3dec45f13e90ba617487bd049d27965f7864c90bf50b48cb48558e4a2eba422cc6721a9200673d89228eb7119c232800c8e4f1c34006463587de2fdc0c1806c81c30384040438f86160e3a2f8c635038917be14990c28bdb1c9c7d1452f88ba116c016450f8bca178c04088d111b6080626e820089a74c4c4f393d8896723b43b58769041e137c036447d801a09046d544738e5e1f3420c444b857a084a20cd42728210df639b8583220a143a1acc8cd11b20d4212ec45107d9087e3cd825d0f49029e228800c81070eec21288e706b2087c0538843182a21140e18ad301ca1b941a7932d063e0c8c0408493091a0bd413482671cfa020a10fc42507760c0467a8cbd031230ca053c3bb06b2087c473842500761064053831d046e49fc942937d27f604ac1be8d92883310940138cd90b1e1b8c0c693011cf5029e1ac84250776029c3e78e7b08320c7c66c858f0c7201b417d8493091604e40e08e67146e279220cc0a70f9e0eec473842524820d4210fc8dd0e721cec10f8d2e814f0d6420c82bd041a029c42c4419884a0eec1a780e519b2163c03682fb04ee04e4249435991ce10941dd835911ce10941dd8419069e4c041a991ad265a0c7c66c80810b1e18e40c48cbd092639ec17a8269010617c49cf4419807649d466c4359864634bc1a880df057a029c03643458bde17b4040426396660e6456f42358c9e19242828684837f06bc72340838e6e0034a1990d880770eec01d805b0b1a160c2c782630106109499c81ff01021ce42f186a9096a4ad422540838076016c2c6858f04c6371447683bb010608d411881ff0e7618dc0f3834510aa20040df88d70f3a1f54026826d08fa497a1a2c7d3060209ba131c8ed01c6179430f4235810600ec02d858d1b8a160c47683bb01021ce42f186a90eb603a41a4804d046a1f4c87b4083807623b41dd83532672038c0ff8263010302040414263807623b42f1805b0b1a0eec8ad85830e721aa42c7861706a6038c99c81ff096a4ad4341423590aa06fe630934e810b1754317405b87763d5492a852e80770eec46e88d906420c8c01d9417037e016c04284d70b1a433431c80e9068a1062042c05b007606fc46c832306422374a0b88df11da0eec6e28855060202142c1858f0d52187c074834527d9021602d803b037e371442a8301219a2364191832111ba505c46f83bb24aa18e403680e904c60134354885f2865016e01d81bf11b20c8c19088dd282e237c1dd8cc500b6371473d80a710b218e415e80e90109029e2c78cd8810b216417d827704de013411a84ff0d521e6ca07889b004e15aa02dc3bb09ae163473d88590c720af4074841880770eec3e987d50f9e00ec2c6808500b639ec31c80e922ce336202dc0a700b502163ea87cf0b1a138c3e9885506b2134c02d878d01d201344f2403b8f9e1f543e983230642236446f88dd11da00ec03585830b1e187c0748345009a336442a84b3095a11cc041c08501060032259c7cf0fa621541dd87910f1609b417a915c80771f3c3ea87d306460c7418f83210776495401d88551cf6216489d863905f603a402689e50f221e34256888b157e12cc2b54abf9cce122a445c8d911be2374013856b1e6e24da01dd2550faa0c8c19083bb00b603ac0748c1500da013417d89e5046a1e4401d84ad0ac2003442fc49303420afa0dfc05b068a0c8446c88df01d6305407480e30e6e0eeca0b8419037e01b417d8277009a13fc354850f8ffe1e6a20cc58d099e01b40268d22837f236439b916b11be01ac2c1915d096a1aa43cb804d04e5016e39b88ed0a1e10643ad88d922d6016c8f681be8eb723b41dd8353265645e42c6861e883323b446b88df0bca178c9fa81ff282d06fe1dd91e10a264cac42f887522b9016e28783bb23c21cdc476883d182a016c4218e731a5e0d3c8d6932d0832237c191913b1536187c26784a30eb61e8444482571b0e06fc0c881a70911143e7c0850f0f9e1f4c1dd91e10e6e23b478b885f17c6163444487890c3e003455f88df0bc64fd40ff80808a1f1f3c3ea87d30776478439b88ed0116222c11a8bed1e2e217c2c6861f11ae178c2ef850e97db478439b88ed00b6210c7398d2f235a237c3d2907d0c3d2f8e3e787d30776478439b88ed1e2e217c8ae858d27ea187c0ff88d70bca178c7314b518c32187c2ef868295a701a486291a2951f15f4405415b82b61aca525ca4b1e552a2e0438295244a11442474a4ba54621d43e98837232a2d92415c17b1055290e47b82370fa6289a440c88110fe0032310c2251cd9186630c88d10c4128ee39b887f11de342406685a91b5649346114a2f8a063cea513c7372131288e5698af116d22dec1d08b9093e31cdc7a049e38e161c34282813f0019245663a8914855b0ab418249d3967e0c4c59349c3876640224dec30b142d26c643e8fee90c71f5c886484183ae09022b9c46908d635e4006423b877e01243ed88eb041a08ec8c293af1a8a236419184d1282d07260248fa7021e15cc0d181c88d2f009c34b880d101645bc03591048d2f009c41f8841220a45bc409459b8e1a1c2c0164599806200cc0da8a488a6f0f0466b43478e6220f4153d0910ed20a662c58d16851b11ac006426b90c62e1a10cd367127216c449d41779ce6) (q (ReplayFast.packedGroup 6 0xe8c80d833d067e436c46382ab21e91d1e1d187c11f861d3c9a189d905561d1a72ccb4b1c6a2d3c816801985e6234c4668bd7076a11646988883070606b400c4e3592962d0a707c3b90cf6072268ec31101920cf2464c8c1118a23242fb4cd1a1ce436c1518044897b3fb43a6874b03de12f2057c7390e7602ba259d0d10965219633b910c8f470d7c3fd886710ca1e8a647c03b21711c3e189896b1b222624981870e980706b494843878cae0e1a435c65f10d51ea63d49116816f009c05b45338be614ca4e5ccd113952b3e3118ace8e13005c38447ad83521eb25f4d08127212b1e0138f2a93e317a472c49c38f6a38d248dc72512351b4e2f486d2933f0c9c68e498782c650aa305c31d0c151ef643a89f08cc31ea44c345eb8bbe40522f2c3250f790ca618e89c282df4afc071416d8bc605ba071c32702d90206071808082bb0574040416382c60202089c1130101036606c808081bb037404040db81b602020b4c169010102ce059808082df179404040b1816202020b6c329010102860508080802b00540b64013802605ba235c01302d904660098118823f004c08f42c9863a01f447c89c3021e267c235846924c24b447ed8e0f0486300c04042618a0219ec3234171975e257c5af407d91be23e403e8383070a2afc11c92d104c211646388a4e80fb2afc2f588df004e04540b8846300fa077c8fb8e9a82e32afc2ef810f0592172c3a1817115962c1459e87eb0bbe2cf40e6c02716821ae45a14171822a17ac0138171021e18f407a8abf039a177c2f488df0b9623e4742893f0702023c647886124ca49cc446821b0cc22c545f48ccf162d19860138cdb0cc22b1c7414e89942e2f22741cd311d052b1e1868c9d14e22e8c5c28afb144a17b405680cf0fd619b48cf86c1000919865638adb0cc22b72742cabf0bbe23e422c82611d0a2b344af8ad69d0b3a1483c8027278e2d5c7da8b589d0b2d4c638895d170d19b633690629d072c545c18adb16ba491c82c8b469cff20f441a9322858f24441634e7d8dfe03fc6f44e6b9712240c5be4e63974e2ecc3768b989cb70cb46874187830e05f42f74e599ebe19126bdc15906e92b3e9c78c450c5a35ec07d8ace98f7124c63d848c9c9745ac725415f82be020272ad18501be0d4a5e9cbd31e262d32727c027107a20d49a7432d86560cb2455c3f71155392e0068889150d38962c7848d0916062415c806c97a3188c3768e2517a1391e21280831d81390e66c858f1d8131ee16b926c8f6f03a466c83bd248a478473942d1872e066c8f487b701fe23144638c7b0b3a0b444c44e3181d24df2717c03b065d38960138ba49c3703a45e74e13924a1b7c7e04dfb88a61232084c10924dd37c60d7941a9bbb03a48714ddb975a3fac5da4dd3a0b6258c2cf8049270d1e665958799164d0c8e19083229b87124c24581a121d536f67978dbd1795199690d8e7310a645ca05bc32508c60a3c49c85b126ae22648f882df155e0fd420f80b702d909161708244824719946bb85fd02462b626dfc70b110638826dec90d174d369e446888f00193686130850d1ba1327e1188c9e9b3f4b447424323863a0c8c95a89da9b331cdc89388871a1206bc0828219195a16b46e84d8587060e047878013048535e667084929acf003408584571ee92dc61308b709a472e842e78b829a432bcc2e78aee9a3f01ac03386e3213534569a88cdb11952b9e5818ae7164a2b241d08b229a070224043889e99f72ba41868ae4818303040404ce9927206bc49b41e38306451c1f781e3052d04465a7830d163900e6088803899b749245a4891117450a6614c909085ab0b8c16a88b499af16c42694cc3927611740064cbb810e4f0a64cc7d71c852b46640838b19322b147a98edb07320c745758af515a2252c4ad88f916022bf4698925908b2361264ccc8119322bd234ec2f90d3932664af895112b62bac57f8afd084a239c649c923192324d47828cf499030e2c5728f651ece0e945628af515a2252c4ad810f11f22c0457e8c391a6249649684c7595f6207c57b46358b1e45e431a4c7391e634c47348c678b6624e2568caf51296256c5808afd1a62116447982f317ae21f444181d31ee9048e0918ad093b7276c3cd4c55877e386a350c9250d42248a400c42d1001310e6ec8e031c960032620cb0d1ed21bdc0138b1c987703948064c29802e1cd462a4c2389aa1dc260dc1af0209305e2168cc8981f1cd41084a1f8e5e384a50dc321064602023b0cec1124a33243b0905492f72d4c4af8b7e8c1703941d98352839700f441e9149194a001c0c781ca81bf037c040437990a60de2293c527262d16ce2d881048a5b123424982d706090f46634858b0c150cb61968080820f08dc3e98e7f0c9a06ac6c9928f24de1cec3cf8113020e14b4935804d07a2085c139452d846e1f4c3cf9209001a0bdc9e785b30a5a4ff445b47af87724ada2dcc1270252028c06b4405802e004c2dc878d0ed50e6e43c887b001908b61cd81f50f5e1c744b2874f080a0cf42bc84bf11862324116489b8026373c8ac85af113520ae55f84f480ff238c50f402b8cda033c1d2882d0056180450d88c9105500ae06783a500561d2403f833f02f6436a25ecd91097a25ea48ac7dd12292fde18f83f297df236c5f6c80d0b5620425f1c8891dc92b4e40688130b06) (ReplayFast.packedGroup 6 0x25445ce400192a200022cbc80f101609e446a8d8b07a5000648993c5004e2414200882f122e00040fb8e41072223f49c08897190a116479691271ad100062008905105e245c36386c91432299401384cb061a25f40008f2d0e3e232c3458fb104fe1fea000ca190802241441789170d8e1b24265897d132226044d48d8d0d86299448993c5237a0c343f4887717ae4e041c88c8b067607bc0008fb1213e165a417c913278a46f47e28af506022864532874309962414200830d102a2104418882f10ee2f5c8ca88b927021f743e98faf07222eb44078c8b0bda09e40f783d782a20f5a2cbd0e7119515c6a138df089f3253c55c44cb92a22aa224fc02714c1126624c8fd68937126c347903d0ae2127c2cb84cb138a13e27afcabf1fbd3d6e1a9834f11d6084a77ec3b91505353e1d18b009893237c8e28abe846b23d411a49b7a056041435546438f9a190a4bac72322e91a6e471883d194a0d1c03f90910d361f6c6a74807a23e01722e4c8dd0612201a151c92118922492022c1f50f8e0e8c2e48efd0546439c02245c9930225f44db89750b9210320adc345031e062c0ad8565018134f647b8d3d28160e0a7acc0dd0c393d4600b873f1e5d3d3e36a8c109e930aec0c5806c82bf057c5234f3990f62034142930e900320043504f3589b61522799ca9b011644fa2dec31d0b7a286a1d3c0e911f506e60dc83a7024d3cc60d3846a9e5f203440885ab0acd117e1f6846108be003278ec08b010e0414a174f1792723d6c49b497993c625e2789c7390e760202788ce7322f20ae46e14f0f81ea32fa666c7d51ab523ee140820f11d2333430e835309ae286a140c8e906aa23ec1a7400181aa000414045b7865a16da780c8ef0f4a0e24448828c91f7237447d8a1a885739cc2158f009d6f1cd475b4f0191da1b7c7398cc9041e3c041ab88dd14363c3626b87709e0339cc10786df199223b430a8f009e1323b43324f018ee2081475b4efd905a309238bc06b10a21c5a239c8f517aa19ec086847327b13be600a832c98ff0c4c63f4ef18e72044a774c5b103a53afe47887270bd635ac0064ddd877e377274ec0db1cf33a440a44e6f86263452705c58b1b2931d673c864497e70ecc8ad4aab81ba0522393c70b0e4d280e3df852486ef374447b811306ee1ce43d2489f8fa608dc3cf437391ee23741b9484192a215ea413c8b51dba227a381c3151c1510661dc8702821323d441393130c8a04340848418904f23d446d8bf3157d207e2c385c48e8f220445b4703821e2794326850b01c515ee2bd8baa8ca7209c40f8a1c88eb11d49c689510af7207c5d7447595fe11d41d18b1a88eb2bfc23a83970e0515d622a84570019138e18e8efc88eb3cac23a84e3004e116465f8653065203d45cc8bb322ae3822271d40718ea138c1d48b5a89c731d440f8ebe88eb11d463a83ad15ba207c56c44bd90fa114c76642d591de21f43e58fc70eb20b544204421884206942354421a80a069400a42ab8a16162c27142a59b260e020e6c7d50c85015e5018a91149a108459d8aab0cd60a9486b88e711c62c145a284c51c6a17f402b84bd039a2d3a02bca4d1522280c2108b3b155619ac15290d711ce2c144718b450f7e131471a85fd0cda180406480571226233c0fb88971b661d4c5a4871d105a0aac5a38b4b0e8e309c43a8ae922162c7a25eca4d1522280c2108b3b155619ac15290d711ce2c144718b450f7e131471a85fd0cda1804064805712263634873874f1b020cd44658909120e3a744ec405780ae15ec2ba84bd1f86400a71ac4c50f7e19ac462874f1b0207d40fb81ef1f6625c46c6857b0aee180c29280cf00850a961528b0511ce435a152c2a5168a238c86b42a588422cec555866b098a0a940688391061646d43014aab967a239486b4a87919a233c43b8939126e202c2d4852e944f21d446688cf144e0e34555459b8fa64652210c4210f4e14645018a91149a435c47388e311ca2c145a28b3d150e2d1c15290a91de21f747378ae92306166a543c4210fa242a22cdc8e5167a10843ba86431682173c4718b450e3a239c5828f1b0549108686b859b167e38d45a78027168217545438b4714062a44526891311ce238c47282a5160a2d1459e8ef106161c743d586571196285c90584211686256c35c8f6f13b24e922cdca87168e166c7744ef1872a3bc459c459b919a40b48548dbf24b214bc2cd893a99af233c673850511a2335c7924ef186b60e441cc8c2f160a017c5654eefa23a17f462b90dc950f2a1c774ce35169d2a1e81690a9119a233c8a9887d24ae2a1a772c8d3119e08dc7f983b51b253666988912708b2366276dc5a918353b660d581189da3075c1084eb993d214748c28eb78e660202755cb3b0cb62cfa754c1ef1192429a741ca17168d336e7418cda97a72d345e980271df5108646180d108413a8e472913c9d3b2d040138949169d3a3e1808459197e3a14685819f24ed3a1622c83b5091539662e78f8c99a317547c6433f81860302014c0290bf90a968258b43163e2d3447288e311ce2cf45a28b050cce3ffc72c8ae91e221f041d188c91ede027c1d187c11a3a280c5488a4d0e8e131419f80cf054a1d343918cd1216d0a9625f84c51a3a23245018a91149a0a9486d89d9214e1fa49248e83804e4e4a152c2ab054a0ce48528044867f)))) (q (q (ReplayFast.packedGroup 6 0x24d43728345157e05b455e8849154a2a8454e87690d860b0a06fc72f0f12093406f87890e5e3cec43e852795820f5e4a58aa881bf1e2439780df049b23bc108cac11282444c55e40df8e5e037c1bd860281bf002427f85030e5e165c3f78c990ad21f341248a9d01be2af44238769096e149c126821100da0ad445e42118a0a2a8428184eb00ce08446ab81d71a522b0484186a50dd61bf435b93411549093642391d11245037e39785970fde326427f81e9012a02443f88a89041e081c03680df104a093410d83d6904b0e2c1d4835308462a521ebc72f07ad1fc6397859703d2025404883a3049a086c1eb47ef91c6180a2cbc5970c050f5e69483d68b2f165c54487a58746014c039805500e20144037868d15721fb447187a48fdb0e8c029807300aa01c4028806f20621e9650e81f50f820b3a2cbc5970c051e2e0488093075a04a22cbc78b01861e94048809311ce1fb43218a95084a0d441de85968fdb239c1c583a906a2109454a47e791ce44b21bcc0e506f204ba3d2c643152a1e3627c8aa88f17132c55e88e706ae10943a4ca950c87257c55440098012180a2cbc129150113e6333866f0ce6197454e8a990e922a021e9c0fb024d0d1e4718346801300243c4438d8b022042004c009049208fe39b8875106e203440588b511660e34169859f0afa0c0c0068cb900da3b8c493818311a62fd451340098f4e08fc00483d311ce3c7a1e9cabd07a61f4427c43d380120f4c54488ed153a014c02a806f00e201cc028823f143a1e9c84a8a9887a708fc3d38d7e8013180c1e9838b001208fc39b824907520eb41cb83a3152a2a045468a89084a4df4782831d06a2305473481b70b2e190c3c591de8e931b44550460389962af21f0c4c50a490f5e4a08ac087a708fc00487a7049202540488c1f04a60b3c10d81e907ae0f4c3018ab90fce1d241f083568e93286c27f8a2b12922b02301c7a70e6e024404b88750fa21e9480e8a9887c3257454a84250d8d0f4e1f0835518be0f4c54c87d11572257454a83bd150236a4331923487c3194446f8a1b07c22a8432f865715322a7421ac4cf0c390f8639b860287af025404887a704a6086c167823f0492307c004805300aa01bc038807300a2287439b843511be286c1f0865107ae2a84301c50b0f4a1914601864a87c3030c048809302522a040748a9d0f1a20543a486030c021adc2e783e1154910d606187a7059e024411f8249183e014c02a806f00e201cc0288a1d00121cdc049843502522a040748a9d0f1a1d246fb86008f1b282c54c87d10f132ae4346c95b155110d621a8a9d0cce2aa221ac3d70e6e48d447043d78cc6195c1eb4009847e1e9c39b88cd11ae236447788f70f1223d45608a8d1542002454c87d112922ae21ebca9d01d22a02004c39700a60154037807100e6014450e82490122025c32f8c1f059e14940f484b7098a2a7400483570c3e45e482a880b101a1604158806c8013024c06180e900122a0211fc7a70f961f3454c83d7047e23dc47a8a8d15420e5c32f868c847f0f5c3e68a990f961e9c11f8a89074610d434646c7929e2af221ac435153108fe1eb87cd15321f2c3d3823f086a1a3211fc3ad047e2a02346c0950122025c12982cf0a4a086c0f484b7145601fc9a7423f91d60f5c1c583a9072e2a54546831d1c7239a4321878d047a08fc2cb800d06aa0d4c107840f24aa0a542ab880e8c871cdc3d292910709165e39b878d047a08fc06d800d0ac2202a1ebc7cd15321e9c27583d7086b19bc554440191d223821ebc091012e148a1e9c66b0cbe48d454e4279863a4dfa105c737220507ae3988e4f0c86417a0e8c59f227d055600089131e55032e38e8b9080331cc49dd4001804e24142008913061a00048de93c512a22eac105815500322ebc39888770b2e203413c83d3087223f481d401982aa1004186895100322bd41d1833b0186322c0f58f95237a244c9e280011756082c50c8a65004e20bc2658905195e074448b882507ae054446583d51e7e172c2e785d50bba10e43f78b7f244e26e434a88e901961bac7e38ad7221e24f433c91fd1d7e220c67f8e2883a3286453284cb12260c3417786c70d9223a44be8fc70d1a44a45d6415592a2006457a83a3191607ac7ca8001175628645328027105e244c8de84cb120a10041868815106a212c48b8f2d02e61b1c657897d02a21a341ea8f3f2252232c21c8d690fe24a1c3758698803325440008bab14322994013882f12264f148de84cb120a100418687d90602006421c845d08b2116c66e92fd270228fc0a981550722164c76e8c8b102a20d40e889171e5a32bc387401992264f148de8301000225445d587d90416009c41784cb120a1004186833100320cec0618435102a20d442489171e5a0afc35b82ef195e0f041da88e915ae4e0484f87ed127a22ec76f85c509ba143c30f47ed94322994430887d110622145d68a3f12364ffc0c9827f0e1d10d618087d9232a3b743f68885147e2dfc1ce8c3e80330c043ec838b07220e9413b849127022b5c09881c3003246a462e420b8802244c19883cd03d239041d18391074a32049c08ad70602082c22c8e85086a14da4c8c7d9232923f663188318b5244fc3b847ed8fb20c043b68edd117a137c26e85c487af32bc3f683d68d1b1a347d881d11e7d00060138001105f) (q (ReplayFast.packedGroup 6 0x8dc94283b124fe364c057835280e73bec4888ba680e3119c1f781591d923054636406f98822c4202ac2930516058c0ac855b00d9014e398911280a31f748ca40479f16168445d401d8e4e4b72004c003003a414c02340038f121d24029805500de01c40398051012228740498009150a0c040018ac11072009c554895103f22af454e8d1f049a07242e786b915122a643f587dd1502474c6c7400387ae2a44049821b00062a3419187ba87af149c0498003097a114c74583d711a631ac63183f50b6206a46c343d78006024c25e8e8b08a6009c554895103f22af48b884151246163c8a386e2859f1054771409181221e22161cabf0a0a11ca048caa900122a143ec895f12a22a5455e80910602211c4719217045732e4491409380122a140498a99058608ac54e81c9155a1a3455c8aa912be254454a8abd01220c04423921726e508ae11587888587024c54c8009150a01cc038806f00aa014402987890fb228740e48a9d04572aa40fcc95f12a22a546628abc839319ac301409395520f5c41c8009150a257c4ad8951152a2ae455e824d198a031c0498a888253143c7fd40c78602031a081c7db041a0d4446e8d251435031e1e08d888153105446c88cd19fa028e31a8922812f0574036409587023bf41c440039552000c4af8a948007000c5448009150a2aa44ad895112962ae455e8ac110720c0466284cb012702a4540409192b6254455c90931579000e0048a8500e601c4037805500a2014c1d8831d0392000c5548643152a017c54c8091143a180c54e915b084a0b3a048c009150a2aa43218a95041a025416740038392002454283230122024c540859715020724198835b06460244037809300a2000c54c84f90c06188c09481270b72028c4c5810280072a040e4831d00122a141d8835b06460244039807100de0154049805100a6146404b80c714421eac0018aa10252049c05181f8818f0c740048a85076201cc038806f00aa0144029823711ee4a1493f87d51b2606ac39b80af25ce0b0c55a81e9241203cc55c4003953a23b41988323001202440388055012601443d5871d025216e4061898f132a0d544c189a303d21d3c264800309e608ac677409795522a040e4832300122a14048807300e201bc02a809300a2014c0948127018e03d493f8a210f5607e455080970dda1bdc41c40978126025c38c894b0d7220e20fcc06f00e2014c039805100aa002454280f524fe2884198835b146a27bc31188f9020632d44cb8999043626347f689a519de13dc001849703f21d3a301c091012e13145014597955a367428e44f9950207241918009150a024404984f91e2a49fa27cca99039201cc038806f00aa01440298a210f662ac2161c00909f22a120e4c1c9058513e6006927108d215d4560894d152907260e48aa10cba2aa20e4c65100122a141d888f9133e2aa455f84f90cde072454c43238e922aa4191895b1571132e47984591a6224e41ce85b10b66361c966432395520024542830106462a241d2839115022a344a58ac11a6223cc22c925912720e741e9c7270b650c8e5548009150a0934167c95115790936473842519c232f20ffc63703fe05b210ac2fb045e4fba004c3d7001108461929214812b0c744738425267d00263a4868d1572132c55e8009071609341d183ad15122a044738cd9084a247c491400989962af43468ab91582331454e883915521ae4333806f00e2014c039805100aa002451087b5012a0244049809704a61c6411286eb1a622a32107c8ed1c35037e479831d137502a67da8a9c801302a454480df11a6014c039805500e201440378009156a09243468ab9041e28749d48abd0fda076c10a420f8d1a2ae405480df11a6237412487cb041e1f2454c82cf03b63e643b384d101c60b5410842cf81522a243d28602841f1a3455c87cb01522a242cb80df11b2237c46988dd0492083c4238abd02aa0b3c54881e911620cb43848d44841f1a3455c859701be234c1078fc681531d2405480df0492132c55e84251d821e2406bc8d3192102a60548ab90d8e2a0416180df063a2a3450d859711b2237c46988dd01ad0b0e1618a80839f133c30b40d78122024c04b812701ea03ec550850b1ee6193c7fc86eb0d6e1c6455440a99502002406f831f19b6165c18488d300a601cc02a807100a201bc55a824901522af491e8fe3247e2a746278aa50b9e3e3419187cb155902a63c680df14361254004831f19b60cc42cb830900a601cc02a807100a201bc55a8249146a025404889ef059e094c0e783230f961f4450e8a990e3e19d4465878b0152194c6c08f8901ad0c8e18e8a8d11b2237404880930b7a0c8c54c8aa10cea0f4a3c6c0df04921e9c3e485bd1531165e06f824d87460e5c544831d1519037e029807300aa01c4028806f00122ad42cb81e901be287438f824d1572205c612424d80a60154037807100e6014406f8a1d0f82093478f42c38ce62aa2126c24d157a037c2cb81e911ce014c02a806f00e201cc0288a1d0f820b3c1cb83a9075a2a3454a8a8126fa350c06180e90f1a2a945548dcb15390936029805500de01c4039805101be28743e0859703d200248d58ab481bf1a3406f8ab8841f07a416740df8f96037c54c87c90b2e1fbc39781e9059e0e8c1cb83a9075a2a245468a951502083c10388f7192e) (ReplayFast.packedGroup 6 0x6e4017803114820eb41d18397147a29147188a48806301d4536849f006228f40198085148a0e4452484190069021600e8a5100ea391c53640318372239400e8a5100ea29b41cc83a5149229142128090805f29a40188a45005e1662019c07514da1974191402f837201d4536802f0ce619743378a3d14ba48d47ef8a54805f00cc017808514821f0483b4085803a29440dc807514da331453a84cb14aa0d6c01ac10114b900c60178031006a28f4339928d003a2944019803126fa29241b2836706120c4c21c8d2f0fce293489883bb036d00d600e8a51084a06e4019803101d236ec9be830906ca292200ec1b9003a29241ca8599148a2994019803106ca049c51e80e9239610fc53e802714c223b4184807514da021401a8a7514ba48d443e92ad23fa13d406291771c150216042801d14920e54019802f080d0216520801d14920e5404281b3147902160fc8307148a0ea453e802714c229940dc80e9077e01d4536849f006a29741b4867902124b6495688fb055500d601880350cba02121d4c01d080a2922191ca5d0cde0da452a4307803a125a0fcc01d14920e540dc88df03fe0c8a00ec1b9003a237c0fc83a9073e0eac5208a4503fe28f20fcc07514da06e400e816d047a48d446d894d14fa11e4019802f03f2197c3318a55147a34a453a83071482101e3e38dea860f1f5402483b9060d07e60dc801d246a172c838401d803a07e452e401d929a29f4532801d147a0eac093401d80ea29b447b81b90cf23ea4802801c880b00cc01884d286b714143ea83b5080e27946e78ef085db10143d042a18e5e16f44758c991c321b920dcc1b90a4e29f2128c8e3206106e652c807514da00cc0178031004e29842e782a11482148c522835b037229241cb82ed14aa19ac3e4825103d217f42ff8365096e131406188c306120c4c5348a4d0e5e23ac3b88a0506ae205471e8a7885db29941768a5d00ea29b428281b914b2148c522835b0542009c53085cf11de199c2398a690e5e1f3447589db040e388c6a2447394b2199c1508a41037229241cb8523148a0d6c0138a610b9e00cc01780310f8209440f485ff06ca030c1898a4d140a0f5a0dcc0330542290401782ed14ba148c522847314b201d4536855914aa2994333859514d21f0412881e9063a0d6c0138a610b9e17fc06181b90fa229d44aa8deb0b2e29e20dcc07514da2994282831d005e00c46e78f5f12a228f453c81b90b2f1f9c52845958a0a23bc39790210f9a22443d08795282115661768a5d054229042918a4508e629641ad802714c2173c03a8a6d006600bc33587c904a229940f484cb14ea17f472984b714d223ac509447388e60ea422c8a508a470a8452082ed14ba01d45368331074606642cc42a194ca127c52c802714c21ae41508a4505da29742e7807514da1fac51e841914920e442cc44cb8f8a16e224fc07514da1e9c3e987d514ea16e452a42a194ca01d453682ed14ba0a8489b8a4906d228f41cc812714a2391c1ebc95114f10da63ea85050cf60422150ca5906b6009c53085cf14aa19ac15085fc86b7009c53086b914c90bb61eb8a58854301d453684b7098a37145344101806200d43188e090dee127c53e407d927238849c2872680eb07e452e852714fa0da403a8a3d00fa01dc53887250202094c1508a41078229240fc8a5d006600c42cc8365148a0c4c2cb8a4c85431ed479042539a6205ae1798726820307e452e816b14820e5c1d18a49020229120b5c1f914ba01dc53887250eea094c5248391148a017c081816b1e41094e08786031a6101f603a8a3d06d2149c53e81f914ba23c4528807d07160e541cf83a914922914520810f063a0ca44498b710e4e31c203ec075147a0da40fc8a5d0a4e29f44788033006a39b45348253149201f452087b51e421c946218a7080fb29940fc8a5d005e00d41dc87d900fa383c52a87b30cde3c8429187250b6a156453842538eea00cc018835b09961e9c3d987b5036a29545208a4500921bd203ac3690a4e29f431a807514a206ce5328127805e00c43398faa80eb07e452e852714fa0da403b8a710e4a11e431a88f1006600c403a8a41024e29240d982530e4e39746a38a4c84a7149c53e8033006a24f44308782836700cc018843906cd01de47888770b4901d61b488a10a4e01dc03a8033005e00d43da825104a61dfc3c082a105da1c9443985951355049e2938a7d08b2299433983690c6a00bc01883b5060212440d981268c6b04841cc83a507560eb45248a4514a23a3c52043698a4e29f453a87b103f229744788033006200d46d8877f0f0229c44638861188624e4524843906d1180e55b87268b7314643378f828b4b376429789388b2f23c4207831f27c62f9c39345279296299227cc8f90772267a239c3ad072e11ca081c8eb041a0eec18087d9230a09dc13784f726024fec08190df009a04e468244f787761f64106830104ee461447592550846212462e876d0e664b9c26d80db0099134e21f91ca899700cc01891e71e41125e1cf859888e728f41948a488647166452241f9864607e21ebc6230cae24ca191c031006a009c53e8a650cba269a0fcca610baa41c432e8a6483931cd43998f5882c71f3439788f50a0a339c66b87a10a7e35140eb85a5157e134a057c7d11a920b5c74f409388b6235c9654091863a))) (q (q (ReplayFast.packedGroup 6 0xeae00e8db880b3000c02c43a9800600747cb438d803a000c70b4367803a10721adc01d000620ca1acc003003a40921aac003003a4c0a0a8c01d000605421a7c01d21cd0d3600e8fb0804300740018020869700740018d6c8647000c6964307803a3f9a17cc01d1f650bc60018fb885cf000c7fa42d1803a25b2156c01d1b210a8600e80031f25097600e896a848b007461841e7803a000c5ff41dd803a000c4c441b3800625ba0d8c0031301051e001897c8273000c6c64131803a35c2096c0031a0104ae95d8fad15ed049e0ee81d9071a3d42084c3851db20e02062c003003a197c27882d08133239c20d90bd0d41024e4af8c128123196c5bb4077902616a45694069a2a61c9a031c02711ce109440040338faa1cdc725401380c619ec36880910066017c06283070dc2004c92a840f084601a404984db02c63cac9918d6900ee23c42e187d71096326429f85910ada3542039c07317a5024e99180930fa206cc46d89b11e55024e79581f91ad2435c47882250132024c66f872712fd02667958d69271a07e411288f1232619ec04c8c650c95026686b83131ad2379c0fc40698026495403180c5060e19ec1de88cd069604249918069029a026423f800d25963caa034c8d1119a19ec2e18099001a01a417c81310c9619242988e570e2102666d28f2a80d3003434e8f2a80270c1c06280630cf60ef40098069069e0d640938501013204e40968649264604ac3868f2a8257003434e871081334c8c095864902960704388800d05f20262095c10d0c8200348878f2a824f0ef40348359069e004c178806b00c61b44062867b00be04ac322864b021a04b40938a1b05420d4446788eb1b361e9c0a38541096e16342bf852d0fa21234122929903ce202c16e87271e4d051e2df85c3001a4f9c3f04127899a15042be84b5095a40a2034c2f100d6031402f83bd00d2084c47581270e663264991412794360ab2034c1d903ae01a406280631e561c9c173932282130704086814680d30764103832100260bc40348307018a018c368867b0122017c1de8109235a0d4c3228d6b1b463c94235800d07e63cac275845b024e24fc4628d211a4621846a0410983ba0c840098063069a28041ad401385e201a418380c500c6024402f83bd11a2172c46b88df157e0d4410381d90646004c0e0810908d613ac282850107e60034795812788b624fc093888f1cdd004e0ec80691e560d5422e810d04ba004c0d84355a64600c66df803086473cac393809326450bc603183bd05e2234446f8abf06a2080c37242f180c60c8c1ad83bd06aa1c9c22d8367038601b4178848a86cf1c9c22d83bd0919087610e821286ab23c433d86d100be0ef47148d6b0da61924280917f001a4614887845b09ce171c2a4813109120bc4890893e8647018c33d805f077a0c8c0e181c100da0d6c1b38e2906aa14040184367838601b41de872705e202621adc0c51e550d5633d851f0212141429487e126763baa095c34f06b204ac325432380c619ec1de83230a0214c40a5814d021a0394006806d05e2124a191c0c500c619ec1de8f2b264638a434e8726860f031456342c780da03947ad42a181b645fc0a341b38cf6273c2828a6b26261cec8bf4127968e2d143108ae8821319ec28f90730c8e04ac1a940c5818a009c08440c580be018c36880c4810b109429680850021031621288e7077a06ca031c09100be0ef40938027018a018c4738425036706cc350892303860212110c22104522be200ac027077a103c18f8cc108a60a84767848b03820bfc00a846b055b036c7ad42ab85a60ab2031c1270066018c04842a1881e37ea031c0c5004e017c1de851905de4c8c91382a11a320aac6b488ef10fa1f442de8f1700c6030c519835514fe075c694406397b6035c4a880628557000c00e81f9271a1f0438e822503361dfc43084f3138e35342af830921ae103c229893907da06dc1ac42a18006007402f81f9244e4c8c1778bdb077a23ac3eb82a1230a35a468c82ab174e2e2406b82c70d4a030c86b84b71006103c18f8f5a8557000c00e922705de2f6c4178951058e018c86b80c3081e36ba0fccaff0373254457a40c5804e0ef4476867d01d245b403a8355018a34bc92a84d90c3a186446d85cb02da45e42c0918b03ae43c499190d71a5239ba093cf2b024e0426084939e824f4e7c093848700be3cac0d9c8e7126a3c143504127877a19f407480751a5e3caa06bcb99223a2e22048c0912701031603a8dba8123017c47384251656256c6498b32806703141cb80910066035c594410991ce350a06bc3971656009c06b4101929e2cd2019c0c5072e2cac0198dbb164a199c1de86b90b9e042459985ff12aa0402084c687006636ec0628397077a4e046978d1f01ca390c0364101966a030c6974091818a0e5c2129380806703141cb805f00662cac9c0809101af252c59b40339436237c469867d0065031602f8ad08123009c46983bd084a1a844918ec30386035c63d408589260ae429640759436237c469803381d210d200ec01d14c900c6887800c803b00741eb402f9436395200ec01d14a206e403a8a6d005e00c4559803314ea00d665387cb19724dcc49382ff1ce500ce532807514da00bc0dc80311566132c52a4031805e00745288851197206e44298e73183900be532801d14a2) (ReplayFast.packedGroup 6 0x49e03580711dee2f940248bdb0ca217840e6812702b63d74776415b8ca22f945ed8ef700e201ac0e68127016a009c80785e122ae01d477986d30cba26dc2b2819d12860bf441d816501ba07f414490171b1e056c218416590760bf40e685e100ce012410a861b119e3ce41f48164833b07342f0865d009219440ce861b119a00cc0ad815500ad067606e81fd046209c417d8165928e2d62093c5e10252049c4db856912c612ac679412780922a4c7ae8dd30d5502d60388bdb11ca02d42138924816b293c427892080e301d4369865d1dee2f6c5f2807107160f041dc8b2b016a01ac0938a4f1ac20bf415d921f122a2d0c37c84ee82931f5402486e110ea3d0489f910519e5049e369865d16b2254c8ab40b59dee01c41e0812680e33bdc5f280490da619745ed8651016a01c4739806d22ae13642c385490fba253c5d8407180e219445f28bdb1dee02d403a8ef30da6197417d8165029206743ed81cd17562e7431a85d5215e080c0e38b2a8407109c17d8e85273d071e5d681b58e3a3c6a0cec04910be022c15a83e882930bec03580490faa333413a90391656086c30a830b07223ac40a4416580e23bdc5f280490ca21f740b286e101750596369865d00e22f9477b87dd26f62eac024820303d2031c10d8bdb175a1c743d58e8d175a2eac6328cf280e319445f28bdb1dee02d402480751de61b4c32e8b59073e438c0618615024e05940a581c7034206740388203055e0aec1f890811f3e2d0a038c08900d62ec481c85c70f4e1f6c3ea81cd0a822eac5d68b9d0c6a13ac38e85d5215e39b4465821b19e2295c18490811a76311c0388bb482cb3bdc5f280490ca22f6c05a90e30c2a049c03580c300ea3bcc369865d16b203d40b28203176240e43ed87d5039a2eac5d68b9d084218d438e85d5215e232c0da830921020adc4f683f2836b0e7c13b826d0faa086c5d68869036a1c747be8bb516562d0c90f8cea84071f7417e827682cb01d4779839f0da619745ed81e9055e0af415d895322ae3d3c210833d06120fcc840412797b639cc9e240b581ce062476940758da6197477b8bdb17ca194403a8af500920efc02f86f50b3101d65ed8ef701d219445f2807511da1b4c32e8249016a42d45f98bcf04060e9c53f83f70bc22e7485781650c321adc8bc8177024e455c2bd891682cb1b4c32e8bdb17ca3bdc12480b50406178432890b5074e2eac3e085e311b623b40748bcf036e07a403a8bf3096e1364862871122ad02d65ed8ef701d219445f2807511da1b4c32e80130e1243e405a861911b605b42f184b709ba13645d587c102ca455c8628c1106ae20549a3416597561f045ce90af04920f8c0b281e9036e1c463a988151e5e15ea0b2cb2b06ae25641fb81650df22d0c10d831324651c2677b8be500262f6c074865111da1c2430e817727891c26369865d1dee2f940098b5917b603a4328807511da12dc26e84d9099e2eac3e0895322ae43148238e7306ae24bc15781e90e121d3a387d23d149d1c2638d871f1e5e2eba37acc3b1bb91b8628185c10a8d06760ce81a50295072647481c88da72f6c9159239244d080e32888ed233242d41d3807501d2456c5e78a7f0c3a063c10184d900d916fe4ad8b96842b0ee40a490e3042a3a4215ac049077216fc0368a93099e09d41178e91155509d613982b504e916fe26c85bf0a911b461dc8ed28d8f1cc436b40af8fa221f4057928a8d7f4df4594469d88a20e6a346c68d1a111a6649c8edb10151a362b891268ceb022c04381048ce7009c27382cb07da1eb477c442d91ce0634216835286f7333c9a940358e5e0dec01a466b9052187a01ac8470069195e56a86ed15ad194e0cf83828c8f02240438511002e091a084c3270211151626e85450a9216848db90c92219190e36e93771ce505de0bb816c8bd71c2c2f546378bbe412231ac06b0e2518c646f84591a6231cc31e8a628c430c8439d88e08c0723d43c38602874f03a41d3918b02d9180e97188e08b732f445cb45a582a20f52102c6190c3a39cc102816c8b3303a41df867d009243e48fd814883ff237c0ff459799ea249c73982ff1b850a0607483bf041a0a022cacb77176619bc3438b991cc639346ef887d09d637b22c8c7d909f70ec475c446989f64d8a146c469051915b607593d08ab3236c91d816c8a7f1cc487887708a631f5c7fe45299242248c36e8cb88a4f13647bd4523943629ba06dc7330e6a036a219c8f7130901ee287807a86eb2c5c1c88b3082b7059c013832d02b6358c52386d5217611448af415b86ea0cb42f081af035a10cc0ad902a86eb009c1ba88e51e550dd62f0832d0112387c0d78433004e2d9467e8f2a82b7059c1f790bb0aba0dd40ad806c826f04dc72d89868a3f116449e41478d321a541a686bf028d139e22980a886bb0d7431744d384ba0772266c2d11339132e7568b82895b1b747398cb91f35032e0658b92803b091409c400380060074403404580060074022449f803a000c71a4497800600747774487803a000c3874473800600743d1402b803a000c015443f803a000c9d2422d803a000c116419b803a000c0cd443580060074435441d803a000c86d4061800601821b5c01d00060daa20cc003003a320a1c3c01d00060e1a203c0031e51101600187a8837700740dd4005803a00121ebc00313b1)) (q (ReplayFast.packedGroup 6 0x43349e28f2b1b6e21dc49b92571e6e003205ac815006601d477986d30cba212c7628bab211e2eba050c03300ea3bcc369865d1dee2f945ec8bdb0ca201c405a815b22ae04a4050884b1d8a05965d5815fa7522eba050d0ad02b6163c8bc88150d6e019c0738183014237bc5a140a184920cb40af8bab10ba17bc050415f89ba23a43eb861d11b61dbc53b83f282532f6c03880b502b601d477986d30cba3bdc185908102522caa0adc6df19e902d603880751de600cc369865d1dee2f6c5f28651016a0c24463830b21022cac0a28bab0f8207d40af88e50dbe056c0b68e8d1eb1057e0948ef682b71b7473986d5243e3c64143414589ba4c1c06ac8db039102d6038803300ea3bcc369865d17ca2f6c32880b501aa2ebc0a2915727522eac26e88e91a564c1a0a2c8e50daa2e742ea90af02b6187446d93070289056e26e81459f1a2eaa06ac0710da619745ed80d511ca1b7473986d5173a17548578c210a6a3cba06ac071006601d477986d30cba3bdc5ec8bdb17ca19448ab814502da02845d584dd0392218a050c0a11142048428c81f50f820e8c19e833902f2102c20480d5132a264c4bb906c828b0e8c39f9307175607d419c8cb107ee2d0c2f784e51576060c3518f30816b01d477980330da6197477b8bdb17ca030c07380dd016a1d445d5407180ea3bcc01983a30da6197477b8bdb17ca01c406180e701ba02d45d581f5067a0c2c8408b2b07ce04a69e28f2b076e116469888f319a63ba449c40b58e6a30b2038c6d30cba2f6c5f286510c32056c26e8bab00e21c7438f8be500660924369865d175a02d45d741278fa223bc29c8d28816b1f4443a823f278a3cac51d8027097a23bc6948ad31b3236dc63b4071806601d477986d30cba2f6c5f286510c3213745d581f50f823a32035cd61278900ce369865d1dee2f6c5f2865115ea01ac05a84d900da039c093803311ca4f12019c15f0ca22f6c369865d15ea01c477b806b17ca02d426c806d01ce056c019812917562ebc25b81450e3e186c0b689f7175a1eac3a588150af624848ab415f8da619743288be517b63bdc57a80b509b201ac03680e7024e2d920adc8cf11b6186a0a4c5d5215e232a0a2cbeb176102d6369865d0ca22f945ed8af500e201ac77b80490c32039c0368145149e1b4c32e865117ca2f6c57a80711dee0124035861901ce01b40a280b5264505163ee85c30a9102d60358ef717b61b4c32e8af500e2194430c80e700da00cc5d78be502522eac0248cc517621ee405a85891e16152427587d51b622eb205acbdb11ca1b4c32e8af500e22482019c06b0da619743288be517b62bd4038812917563bdc0248075016a455c4728033175a1c740a28619209e185c0738b9d0b9601b460a90af06da178c0b6829315762fbc2be85171e150516369865d0ca22f945ed8af500e204a45d58033175a1c7405a915711ca01ac03a8ef31dee12dc26c806d01ce3a8c30d8b9d0b9642bc7be8b43243e25a2093c3c10a7900ce5ed80b522ae239403586d30cba19445f28af500e23bdc3ea8737024e136403680e70c36235c0b68033046206f43ce8ed3110e0f045b2412791ca18640738c2a816b01ac369865d0ca22f945ed8af500e23bdc02480751de6049c30c80e700da05140a48bad0faa15242c4857d157602d20a4c913009205243098a9282931dd400b89130a2e184c67941458c32039c0368129175605b410b80dd0e7a156c25a86a909d62eb43d584810186051448980490c2609ca0a2c38b07820ee45ac91cf1655049e03586d30cba19445f28bdb15ea01c403a8ef31dee2f6426c84cf00da039c093814502da0524469861a828b01240ad815f0289056e489815b02bf061c05a415b8da23b4c986811f078206440d58d7b086105260738173215a04a45d58049143204840b682170142052430d88cd00662eb438e815b16560c2c0af940502ca3b4c0c883c107ee2d6446585d70375059602481c302662d6413989570fba2ec20afc14502fa03020adc3b91d220e12093cef717b601ac5f284d900da039c26786d30cba194457a807102522eac02480751de6049c0b6861b119e23340a4803302b60ee473c415b848e3a2c045867505c6057c569414981ce06f47d28dc0824f086c32e8231045e2eb459587ab06160e441b2862519dd02d60aa8b4280d71b4c32e8af5016a455c035865117ca2f6c038812917563bdc0248127175e210438f814902b605945d890390f7247720b2c0490dc202ec9af415b825221045d7806b175601245d6815b05fa4e5c79583c11b1e34cc15d852f0915056e5d687ab0e3e477481c41498c262bd2093c0b517ca184c093806b1dee2f940248bdb0ca205248828cf303a2151a0a4c0b50ca22f945ed8ef700921b4c32e814902da05940ce41498da619740938b9d0baa01ac3288be517b601c40948bab1dee012403a8ef30292133c39e861720721aa453d883b10ee2eb46f2900f0e3a433c02b41498ca22f9477b804917b61b4c32e8071016a056c0ce80dd02910676033806b03fa1cfc7b08a7b1d8a0ae481c93dd1c661e5c13841498ca22f945ed8ef70da6197403880b502b6049c033806b0c32186c4678a7b033a0524991419d9dee012432890231c65056e0248a93099e059406e861b119e29ec43c815a82cb019c39f8f6114f63b140adc88d1285) (ReplayFast.packedGroup 6 0x137442388e91a8a0464295812910fa3caa094c75904ae22ea08cc0810f9a23a426e8d450e5e417c6f68195114e3b52070c18b22f201ea040c7cd0e5e23a426e8d4520be020442380e103ae0a92070c0e10f9a1cbc82f8081108e03ec43283e71e5503863e6872f09ba23a4070831d064e3e62070c8f70e5e03ec20040818f9a1cbc07d910d0cfa012c47484dd0ff2351482f813b01023324739861f01c2076c32a939e81031f3439780fb221a19f4025813b10ca23a426e87f91a8a417c13a85bd040e0204259883f023203ac30f91790312060c1a980c106e21e7409488f705560f24545811c86e30dc496b925d091e0f2209dc0fb09ba1f34397905f02761aa42cf939c81031f3447484dd1a8a081c07d87f90e5e417c8f7885b0c3e4fac354808084eb1f3439780fb221a19f402588e909ba1fe46a2905f1da23e6453b801703b604a48f7885b0cd504a63e6872f01f6137482f88e903d604643cf850315a5046644488e1273a1e4c2a140fb91d213743fc87cd1a8a1cbc82f88d70a1e1254768906b04ea0f2c07d81290c3247bc4438f2a81f723a43e6872f09ba3514287849511ae1fe476887a1023219f432884eb0bc2172c91a80fb13ea2caa07dc5e10b9648d4315862f01f6195a1e5c50f11d213743fc87cd1a8a1254768872f0796417a08cc50f11d213743fc87cd1a8a1254768872f20be04641e5c847054b34a4795411991be0a9446b87cd0e5e143c47484dd0ff2351424a8ed108de177c0b6905f09520f2c2ba83890232021c991883d0c62226a254c8df054a09d426e867d076e04a48b1427591ae143c47484dd0ff21f346a284951da241ac397905f0c0e09d426e884b114e039c4eb42758c0e143c26e87cd0e5e417c991827510a2012c81c42a58f9a1cbc47b82a511d213743fc87cd1a8a08dc11e8ed102da338a24ac8eb09ba05b41038d4481070eec041420191d21cd4100448182da185c30d84d901c201b2232c72f191e0a04925443d90fa3ad20fcc90d11960c6c0fc44318b3a219c0f3440b9656257c9c0895b1642331459943db87b63582204c71d1f21101e477875887f71cdc477868c87cf23bc43e875925ae090433a9286828b19f40a243e391e6319c69843dd8f1e48ba1edd21907cd0c5e2338465001a220c190883707ba31c418b85a9119e0f6c40743dd906e2354466880d07b70f6c4914385a56247241c4432191e236fc72e800d0e4e40ca18bc83710ee1a6449b40f18eee21f474f889f0b5a0a3204cc8e708360c7c350809920aa060c0ec80f0862b239c91f8027007a106c18f89230d42247c04c9055077e06da17ec50518950b462e78a16859b08a421e8360856b117481d408391d608344e090b913d247ac3b7858d1436144c26884d72312128c026916725ea09dc0418f070602216c443934e855f036c973428786160b3213accc901ce04a2139c8e9208509c62a686c10d1d091e1e08ee0847f383c27c8abe846323149b785fd0bfe126426081490e5a1ca45e0422d9256085e4a58dda842b19dc98a4205962e033c56e40d381a60b444ca40658aa60192101d0050e4d055e6358fa118cd0296052817502ad07f635c8dd683f3232c3f987f5063215442a6827b0039074680385f9045907362d68385035e28da0e4c51d1c91071e16d8c76837b075c12141bb88c63d5a0d5d0850919067639985e911e21b5a0c8c8eb064247120bec849254d05962dc8bb082bf060421041498192034400e4121927624dc441852e8003244c37591bd244e4f147958951004e2e7485680010cae1ddc090404786021f4c023879a82431bac6989381004e2e7488780331ad204841c8839716222b440818301154e061c38e800d110624f422990d706260522090c6eb221e05f46b48d312702009c5ce86fb0dfe175450c81652076057c0908baf06ba0c5c18a939b0645059621c845302ca0c4c86b418788ba0e720becd690f6a05f40fc852f001a0c041ce417d9ad21e9c1fd87b51a660c040fc41658bda101a090c6eb02be232a000c5d512a242bc4898165270223cc22c851f27c64a1c0af886121ae35a40908001162104860908e8f01be07e410d87b50ef505960908a1902ca0c4c18590d71622330422984bd081e268449e8d69197a21840cd81f882cb0e64465815f087231ba0afd287207621546b44127877a12a205acb6d07ba2eb2050c94b16d9020e2128083125101d61da816f046e4a92019c65117ca2f6c77b86d30cba01d47798033074602d45d584dd11d2028409480e71992049c7fd81c90dba1dc47a48922824f04a406188e9024d04a64748204824f236c304877111563042050c0a1264502d6369865d01422ec405a894f22ad02d6369865d01422ec4019824900ea1d0c5ed8ac301d902865ec8be50a321b4c32e8a1900ea3bcc01980a1092a19445ed8ef7016a05145d585e3099e049c472861d018607d43e08751118e0c3c18890f50e9e09142bc89bf0991049e094803300ea3bcc369865d0ca22f945ed8ef7016a0514050824922ae059439e85e3099e4f14795802710ee20345eb880b024e156c5d686e7150e185a094c6d30cba19445f28bdb1dee02d40a28bab0142178c2678017006601d477980671dfe233c46688e522ae057c9e28f2b1b6e033443b90ec816b2f6c05085e317ca133c32880b51dfe233c46688e911ca))))) (q (q (q (ReplayFast.packedGroup 6 0x309c2bf862880ef2b1c0058903173201cc12c802d0e622034038880b00aa330458d80e1166a0e4422985a9017e04140e9913f0a122b8403b88d307be1dc43b48a7704d2313203bc7311d920fdc912855b118639d40f487710676234419f402d9cfe4c8c563800b120601c4039825903764f144778bc511b2235c46688d51d8a114c209903b00ee215c1f78ec9089600b40ae817f1e6e0d5c25b9354837703349e240e191e6418203bc45308260c049cc8c5880e32b1c005890300e6096446181bb186a026c7ab8b350b0610e42298b63072a01c42f783f7082e2c6c0708c2680e32b1c005890300e609640dd8b351eae005c149873f15a601dc04d8e7f158e096403984531e62060c005890316c610e440a8017177a01c49ef40e186c207a410d80e080e3164c563800b120628b412c88c31b7e3424731807117322f14901904107191046442800c880b19f42a24401884a10ac67c432986522eaa0d5c1ab09210e066e1892680d301a40f5415791a6055c63583f107020b8c39343f1926e11c43934365804e002a0a3c1470d761a5207cc31301f20d920ecc1d913a10f2e58c8bc9172e2eec1d0c5d508f50df6562850915e10de65a986b916b104f62c7813c8687159c89f85810c3d038639f80e086532c445bf8af516da0e8456b401d8aa2153400e407f83d201fa193cfaf25d9026e39f809a839319dc13940db8e6a1cbc46a80db1d220ecc0e4431791d6237450d834318450986194828d021e1c2c13042f191d61cbc27a87cd06f231220cec19d28090a0e18f88f30766118c3058ceb08420e0a005cb9d00160a0a159c50100190aae3998f0c854b24e46348c5a847721dc41b823b062e24e490f841f11aa23346348f4084cb0be4465423b90ee248c18b8c62824321dc49c893d117223543c7823b0b89002e132800b17422e744a5895b02420a945d48ba50c4e0aac47781eb04423a7c43e8b291682117408285ad147637b45d18cdb064d0abe18087d31dbd088e1858c0d119603d468641eba2a623bc9908cc2801704844178ba700160df40f58221882a114c273893b127216cc7648fcd115242c204cc41508a6139c9f189390b6606a44224043998a239420a8f8108a633f44918e730dba1b7c1598672801720bc5d3800b054a2df2005c3cb173e002c2628b9d0cde1c743d58b4101322c3c50a8c8703ee07bc015897112e60be417885fc80571eac38e8c8703ea13140158043074a19b43be849e80571eac38e8c8703de07dc6c084c50cde1494290857709da0d640a486cf093e1802001c4c50cde1c743d585bb1b66480c0fa81f703de000c292802b05e24b6a005c3cb173e1c743d58099161e2d041868b9d142a0abc5be866702422e343138401175208842028ca307e22ca422c8d3111e60f8c49c8193035a21840f384830446086c0058af287e319841c34221905e2e9c04c8b0f16820c341e58b9f0e3a2e741578b7d0242189c2008ba9171a0fc45d18b6b0eea11e450a8ba5112a20dc43b8391070e0144220822119bd10067b188ca855f0fc41578ba287e30fc44178ba7054b2e7466282a487e31fa41e58099161e2d0418687751a2a048431343cb81322c3c5a0830d105e2e9c5ce88e30796252c4ad8ba9174a0e1442380311246189c65c8c690b1614fc5d18cdb19390f9e471883d194a32e463484db0a7d0f2e4178ba70793238c256838591c64b3a0e7c67d039d084e207831f06ae0d4c1dd8212813302645d18b9d105e256c5d3832b174902664178099174e0e145cf409982421fa45ce882f12b62e9c5d2842519b2026491e8e430dc62d0466d8627031a104435f4385973a256c49a8ba486e30ab41aa403191e200c492c8726806323c4895803082430df45ce894b06e22ea44788727024102664738cfd198a02621bec2a517390dc65ce894b12b62ea45d288f124b10cae21288e71dc504863bb812117410c9e2088b9e855f2e74417895f174e3e045ab4181830211aa0f5c1eb17390aae5ce91b316ae116474f82a592b62e92141c95f16ad09d622c8c39035a0f8a132c82f174d073e0b681cf0901096e1d98cd501de28120afc32508be057c1fa42579e463cba04bc2e5035e16c4006405585220a2c02a800d0aae43fc04b423b8b122a3a053c44f014d087e18083bb091508061d7831d0aea12242f8819f010e138c1bf88f7037907ae4a58ba882df1f6c10682af13d208ea09dc0fd064504de479893b245e0a32094c46311e60c9444185b303a606a41c24119978e009c5d040fb973e009c5df40e186561b32040cabf0c9d01ee3e6872f11d2417c26e8d4501f60204100807b107a04640708f2b11de221c2db8697043d03863e6872f20be01ec41e80e11e5504663e6872f20be01ec41a80fb09ba1aa43ff816e81c31f34397905f00f620d407d81eb0102080447488ef18c2221c1be8283244605bc09b8f3c80f703ec4748119025201ec2db939e80f704a43e6872f01f6443433e84dd0102371482f88e90ff204648f7807b204e08046a284ff0d52476c09d816f01c2096c73b85ab07e207eca0c416f81021f3447484dd1a8a13fc09d825b0f3d04a604084dd1b8a08043e6872f20be23a43fc811923de01ec094816f287d06562468265091d04a639780fb11d2046447088ef273d04663e6872f20be211c35687cd0e5e417c04080fb221a) (q (ReplayFast.packedGroup 6 0x4e342ea81b481bb02c400c802d10ee009c0058bab16b22f5c01880d716562e3c5d685d50e3a033406ccf1b1621033643b80cd11aa50742298f5718c600646608213023a05fc76240b1a78a435c06b803110ee2f5c00c802d004e002c06c840b244e35a4058938c81b3035c018887717ae0064495863f005a35a49c089612719035e018887711de1ddc51d925702090306390872306d502e632f84f106b902c61898408810f17447b594208033021c00c80b081232e640488bb28033006443b883501361cc44058055004e114c4c88cc12076318c05c88308163021c11d93c4810f21dc0588c05018202c404380330e6221dc41a880b0032009c00580d70fae1f2c3ec8faf01b22a6c3b8857f1936037481d8bd721124c7c21c89371ea601b446c8f55229a175456786570f3235d403740dd8e6221dc41a880b004e006406b87d7064d03663988877106a202c013801901ae1f5c16e82d30241035e41a873101b103063988877106a202c00c802701821f5c06b80d98ed63ccc7f440d7816221dc60240c18e6221dc41a880b00323ebc06088b705a62a6c3b6876b11d2326a060c73110ee20d44058faf0162021c00c87d9009e030481d8bd727920ad4844931f126e22e454d8295119a12143b8811f0296326c3088142818321dc398883510163ebc97680188163021c3988877106a202c00c80270b5219d4082913f153606bc0ae40878e6221dc41a88f100f9006641a801880e301c4070828f010e02c203bc02700161bac39380331c0e2e62038c07108c63a7c991407191e60c942318389004e01c404388f3064a118c1c480770485021e043808b08c60c9401380e123e20b7c0af40b1835a0f4a038c1df00e20fd40d4828e80ef23cc4f393c480e733ac077819080e30fb40c083f4805b00b46de802711fd00b65638259005a21dc991402d958e096403980d9005a01c439e880d05221c9c40585a9020a119c0c9800b12062e6401980bf0516156c03680b10dd601dc5de8a2d118623046ef862d0182236447988ef113a3b2459a8bc516360fdc2098bdf06722d8c0f782cd0275030606c8ac704b201cc01680710e7a203414887270d3101c605880d90dd62b1c0058903005a01c40398259065a278439380ff1016236c06080e1166903060058903173200cc039832d118218b477a80f515c2030406180dd05de035a07fcac704b201cc06c80b1065a278439386eb00e216a489f8567020a074c2c084670016240c039832d04b2038449c8ecd166a233446b80c10186002c4818b99006601cc05f88c10a66393477a8b891a962b82058c0d90dd62b1c005802d00e201cc12c88c1029e047446788db0e7a02c407f870b0e4e0a44407854b06860bbc34840ff958e01cc038802d023a235407f411d901a015440540ff81b206a40828ac700e6036401682590b522ff440740d9958e09643ef8ac701b224f412c40d9805a2034563807300e2202c02a82910016240c12c8e65166a10e4233845307ca00345b185610aae0e5412b80d911ae23c45cc88c306c631bc07a834915c10366563802d101601cc406829104b2119c00685570ac2095c00589031cca2cd42298b63072a169c2c983e5087201c402a854b00ee2ef451688c3118222fc08e8b9906c20d8c637821b01ea03fc5708a2b01b22f1406082cd071a089c09d816d094212fc735411d91862afc700864e80ef00b40388ac70016240c03982590e622034405829100ee2d8c0dd8e65166a04744788abf07d624fc363800d08722c6c2d389eb0c9d0476563800b1206096403981bb1cca00b4398880d00e2202c02a828b11822e6419f84b7227e12942bf8089065a095c1ef893f1d2e0fbc46688d722fa2f140c580c101ea047470a8b77039e39ac35286891bd10f7e563802d0e62202c19f857f00e6129412b913f0b2612dc0058903173201dc5b182590376399459a880d00e201542a58a2d1186230445f843907be10844778417178a1dac4808aff0fb60e344ef84a088432b1c038802d0e62202c03981bb0016240c5cc833f07be129419684b71a1e05b473582ef0d490f7e6028258867f2b1c005890300ee2d8c12c80730376399459a8395005a1cc440680711016015414888c3067e10e423383e5001a15842ab82570842234447583de88432b1c0168731101601cc406829104b20cfc233800d0aae158412b85a70b260f9421c800b12062e640dd8e65166a01dc5b1807100aa152c51688c3118222fc3b88769082e343c972816d178a39ac4808aff0fb60e345bb89df0971105e03983e50872002c4818b63166a0e5412c88c311ae23bc5e2890115fe08341efc363277203d41a4c0d901810cfe563800b120601dc5b1825900e606ec7328b35072a00b4398880d00e2202c02a88c3127e3a5c46688d711b22f143b883ef03d20fdc6138b1b082e08341a4855b15fe379c06041bb958e01cc0168731101a0a4440582590b521c9c082846718a22b1c12c8073005a1cc440682910e4e202c2d4810508ce44fc0e9800b120601dc038805507de0fdc0dd8b1b11d6105c3b8855b0692030446b86988377002c4818b6304b20e7c73a81e902bb318c3b84077958e01cc0168731101a0a4412c815d0e4e01da0aecac70016240c12c8073005a1cc4405880d00e201540708b3519822c6c229893f119a23641f783f7244a) (ReplayFast.packedGroup 6 0x10f64658623165e075c6d68be121563e04688837487c324444858784807f46741f48b2f0e3a075c6d687bf10322f847b2838b06024e042608cb9084e16d42c285871d6a47545958861007e19bc3bc84f118160f841a9c8e506a510a64a88b3487d33d945f08b2b095e0c049c0894b197210f459b43e187c2360a171c949276d04be214812e83af2cac0eb894b276d031e06387dd06020b8c1f4887f0175133e3ee8301011617043a383e883af20647b2804917c20e2c26483010fba031c0c38d3304ee361c75a8a3703ae465415f884727f913262578b2a89830c048b084b9909a33d465c82468967058400544afa73e01bc4ad8dd486630cc41d18c80880b1f6c03d8049080912b659a8071169912ae05383ee834b06941c443aba2ea0eaa254c0170e72142c55f84b482fb063c3e58fc702fa48b2253c72b0e5a007a15acd3108b20cfc15a92cc858f32640e79255058d00e647988dd0e661cd4018836b05e6090c01c437f81020dfa01cc039071112962538e448413042c217858104111286203842e893f1cd472f44718e5e1f3c9e943538bbe3e72176c42b08e103be784841b06a60d44077841c85871cbc3e688f5058640842828cd705d9125640e881b027104a60a5812901c1121e240859100960ebc3998eb70eaa23ec45986830a8616bc28b448591d61d5a240c8eb0ab10fb62e18f34842311341f6821117ce122c74d942888e31064036441d97ee2d9c0ec43b18ca23e9c5ed41b791ce106c8c88cd501de0d4c1ab83b1036d04ce64690b1082a2754113913101520fbc2158419119e296c0b3841d00da202437482ff001a05a4245848f0a0e0714099864e889742c4180891d104d105e20a859b24b6249c43f881e880f105c203800c844f248c49084191971075638f827f03de089c0ea43dd8aea4bca0a8c90d02a21544347437789e640f2181c95f175d0546465908b06320542040c28d112223cc0a1850d1b420ddc040401181e20f740088302801f003c5c3437f91e6050c851893f218e389c006406f962201bc4af8b06838f071c120880d1026005c42185a9089505ae0b5814a81a71ae48c6406f80de00c4850406f962201bc4ad8b1880df0dfc5818b0d162200cc1b28e0901fa14242ea806f13f602c458b890d1f961c0c58d8cc504422c2c58285d10d7235cc6728caf01a50dfe58889fb06ca24ac22c9097163202c458b8951163633141108d3100623a7c1b58bdb0c7e2c14375837f161a2c540c983b515ca1ed450b862b06320c6c97f832287cf11ac04c83e681470c242e8841501450dfe33a845911e611c408281d303460dfc1c1849103c20c0474f824288e323cc237c459110624e2060c8c501810e1e1858386816f23cc05b438d8f9e0e32017c8eb005d078e03381e2823b026c08e4149921a052206dc73301b50886018822085df23d4177428f91ea0a3a235c8f1188511a634386e688cb1a1c371445f8d0e11aa22ac6871c39113e343856a88971a1c2b3400b8d66002a217c6af001505a60b4800a88571b6c00544218d46002a20ec69f001505860b0800a82cf059c00544198db2002a20bc7050015104e2b1800a880f1c0400543f58aca002a1f8c55d00150d161a2800a87d7179c00543e594be01c2060c8c701810f8e487848687bf106419d43d391a61722091c5f302450efe252888a8773022c29d439fa1a630da1c6c4fb08c90dae22c83e286c7238c38b435d876e359a0f1c18f03c5041e07181068507238c3b04271851a47c206ec0dd17b5055e4668156804f009c14141498b9e09c200fc01f029102ee3ea80ba8047008c20e4005804600121a4c4551aa90d0e4728528867f23c41f840db9436036a10ac62304290cbe4758468864f1cbc71740758faa01d2177c73925550b7e4688c4885bb109472142d3a2f23892166c8f113e10ad61718d9e8557239470942a591c61992149c87f145d0a3e39b8be284b31f542b9425791d630a211fc90d123508ee1dd86388427239c91f42038d72394a0e7c8eb1c31025e1dc8096829734c40a541c98bbe07220e5c8e9055505be1df816e80ab0a4c02a41bb90fa101a0d6c6dd0a4d062e39d8c9e830302c4525417f91ce072a0afc72f065d00f6473803c828723bc101411b823600b203ec881028500667b38be120f20e7c00c807d16b9025e08784f9157e025a03ecb6501e2293a00cd079073e2f849e28b65149e0bcc013800b0032052c3938b5f16aa243439285d500fa232c2d9830d01c22ce20aec6ab0015053e358800a812f23e411b864d06fe2374071850b2556025c327410b8d6a002a03ecf6717c20e2c1cf83a5159a01f45ae823725722d9203ecbe1073e0e94566810b01120e2c5b2802711e6002c03e828d0baa2d7c1c1890d0e4a32aa0a5c28f026d050e3e9823711ee227c7c28ced095e2374083413b8c9e168469c851082271ccc39a81128243043c96140dd9b5208fc1b740cd8c36187c33b9144816301f400c84792789006600c807d90ee08ec41b807d2362248c0668427016232e2066c07d2362033441b823b10ee009c0c7842f056e0ac41ee91df0e7a354c900407d906e21dc46788cd126e01f434c40cd906e08ec43b8fe31d82452447390c501630a942c0918680334f1406e80b1003221dc5eb803101ae0334090895116350486013800b01ff00b49138d692702))) (q (q (ReplayFast.packedGroup 6 0x54c181413780d62d941b281370dd624ac0b5863f04261adc8169237140e05420a9cb65013a01ac08b8a4f02d648dc81682130d6e06dc495863f026e1bac66d83651a26054638f88cb12ea06bc2fe85ff0d261a3c18d8ebb02a213140ba8153093a208c0fc8871064506de035897a822f0c744738b6500d6106c2318027036d02764738b6506ca01ac527831f19b6107408b8b4516b62e0459685cf072a0c4c4659351037e23bc43e84c30eee086c04e8e2b0c76180a20ecb65149e0c7c66d82130d6e0d94035841d170a2cc45a485cf231a0c4c5b988cb0e364d444d884c2883b2d941b2806b0e3e2434816897b0b9e10745fd8b20883b2d941b2806b12f6173c816890d0e3e257c334431f8426239c20d831f088e33d482a818308390fc662b83f083a32dfc5888bab15ea07445d643f18b9e17f425f90a7099a02921a7c3d702720d3c3a6400b906e05a4230841907e2002c55d834488c31794192921f0bde0fbc1f9834508c20a2c006806d082610ac25944bb820210bc215806c88ff2c943338b2a88e710ac20c8f22814b173c052446d970a199c5d74335878a225c38f8ea905f2232c18880230c020cd49a1440d8e3e1032052c5ff014a422a1e2cdb50789107e1098fe305d9040620c8100856320f44718921194a063c398880d10160ac4634806c8547107c46782a30856106490f8fc0883f29cc1f580bb0856107c0b082a3085e234c5b3840688932d4c3338b58888f106c760430f83ea24342e7871f1f1a0c3c18888970e9e0e4401143db8d4a1adc83d8926879f21b437e8909119625d4496844708920f3a1e2c89702710e462e786c522290dce40a8cf50e9a1d2c0b9802085370a6c5a442f78e3a31f2177c313142d0b861688bc685af243415442bba05e2c4a0dac5cf03690ade423829991c61f2c3978299143d0a96360801e84b31fac57141d183ea074210ccaef18f20ba20e5c01f067906fe1ca8e60835f173c26390668177305405d419782c217ba055c0ab032e11ca035c06b16ca03360588a4e80d71c3c0668b6506ca01bc5278171003201ac1ed84d3121a056c38f81af0c46177c478867702d608bc205872725960b8416b843905fa371c99381bf07221f7457a895f15d506fe47289211ade24c20d7d02d061a08641b2415b96b6257c5d540af9d3e130c12c828d0b8202ba066c70f16ca0d9403780cd054a336c5278171205a12ec0e5830d1b8e1c9410c40cd8e1e2d940378365149e05c41ed890d205a0c340d79351043205ac3878a4f00d60f6c7388dbf0b8a23c42ef88e5019a2484739864305760adc3f188b9110a1c9c006893b045e06fc33c8647078a069a066c8e502b635bc066863705ee2d4210ccf91246d06be3878b6500de293c1ed902d061a0d940b8890d11ca3a7c3bb887d035e05ac941828d0baa16b46e8837302da11fa0d7ca4f1d3e1ddc0d7887d11de1c3c03583db1ce22394261821908da171451b938905de056c6b780cc8397211c0e544bb8e5e211c25d44d3a12632cc4238e73057614c2267ceab168d072e47885df212632cc6df8e730dba0aec15b85c5039622e428888850e4e00340df893a8977329c3e58d16894b3af45c742f79b2a129211cc77710fa130c3e98c890e4e278c17b8f8a81c723bc1bf81430102038c49f850b2566193a00bc01701c61cec1b28ddf1c1213ac07a8239097513265a581411791130e4778e9f0eee086460d447b921a11ea25dc23d1e0112e651588871c09002e1f8800b02d305a40b3839a895f2e6c5df811119a22f3223fc6a711951036411840c879f0c6c1e787fd0aa2153c26944779596142459f443d86ca113c2d485ab0f850a1639e839b1e82477c2b08285001910a62ea85d888431bb43788b9a816b376c05a441196de2e4432d8bb6881b07cc3a640cd8bbe0332117cc751bf9042646b85df02da07fc117810887c31c7c1f043e982223e421f0d263169d079e37981e6816702cc3a090e4872322140ad88b486eb104c0ae426f8fb227f2136c8f513ba19120d3c26d04de1f74026416982c20dd47a18168829f070418088bd26e614dc2c381af034e053a1bac3f50e7a202a19bc45118990cce23f8e6708ee249c40f9388807f070401f42cb86662fb4165433391ba1cf40b483f285970a2c6f280a708420b2a0d9c6cf0d9610340d989b481770ccc405408981760224267433387e201b2063c0c700a1000e001839105c701bc155cfe5163909de18084b8809301243ee91d5057a09da086cea7109500fe086867b0ebd000e5f08f651032000c01f8b3306021f641a98b37030e075c423938083af0c048ca8edd0821000e1f08c0905c60f84604800303ae36b48ce87bf160627fc5f0838b06ca0fa459a8b2b04062c9415588e506860dd449282d317d603cc48688970872114c26184bb066e07bc19985a5163d0fa61f0932918110f8600188191eca2f841c5830106a62cdc0c382470916116c006888327020d946198cf5198a22e42c3846486a7252c595410187e20572001cf65000600fc59987d316562cbc0eb8dad17c210a44a58b37198a00c46c18c0b0f32299a01fc8a10991000e8ce83e9007e30240808b2f03ae36b44ff8b0317c232e420a85d1163e0d4c36e8b2b0006360a1a9c3e1165e1c740eb8dad103227fc5818be1087a302c5958003164a3e041a9929706e9) (ReplayFast.packedGroup 6 0x2cac50c8b7f215e03c45c787b90fd2019207ec95b273e00147c080fd0086336c2e8935117ba0d0c73d806f06ca2eac5958baf175a03c45a18c4711e2177c08b85eb0cee06b4297822f1d32216208bca19102a0924037836508f22db446581d50e96225c1a686611b6226bc28d82eb114503f69cf806f000a01a41b28f8101e7256c078cbab16562ebc5c790af074103961de81c301ca053203fc00507ee32e419c84db00fd038656b8b1122222dfa05dc94b175d01ce2ba8d3c807f00142269130804b043c012803f156e0aca012c4f90cf62afc5f84007800a1054003401b96562b5c0128b8e800f0384039801b119e2344469860d01e2101c76485b3000e29cc05d40f186ea10bc0b3800c81df2ee45b982051415038e1f586450c922a8c54b810a81bb2cb45818ac91646033c50540078036234c4688005082a019c0b084b30976104c003407381c2006c46988d1000a305448e80730966104c006401b800a105406e801b032e0d12070c005082a10ac20c8c1500da0a2c17d82890595037600284151252006c25983f50826201419680a72261033614780a6810b00141de8084815b2e1c5e48bc316962c642e7830d142d02ae18985cf14721c0c1c88e7d015a09141568495086202ac37d854f06be09ec1a540ab848a1254156825d06260f8c0ee835507fa0a1c13e83d9003a02aa056c0fd015902be2e983a8814b08147ec8b7280b305ec02c409d98fe2d3a04ac9071391019673e8391035e0c2c4658ea90e4203040fb882d06720cf468e875307fa17ec12e83f11336273437d80648103173c7634073800a1054228892707de056460a406b872617f200bc4010009003e0528c57099900165b2800500de0d940358017149e02c4007807316422d4c5ae8b5f00f30c2c1684073949e003c4af8072801f003c5b28cb32126063c058800506ca01ac0b58465025239c2039ca4f010201cc03c8b6506ca173c0588093942e2eba040cb65000a01bc1858b2a80f3005c5d6407380d62dfa022ce891785005e00788e30e5e293c6599093108e05f2007cb65000a01bc0358019001e23cc00b8da917b6112406e816b021e06648c98d0703a2199c5c08c7915de2e1c6cb82e90ec6086c71d401782b606dc00b800f149e2d94002806f06ca0e4464a85cf016205ac0a58de102521bac66d88cb061a4204188908d168e1ae410183770261005e0ad801716ca003c002801900de0d9452780b102d621f407880e101de02bc0958c9507220cd45af812b05360cd4160401780d62d940078045002e2e02022c92b0b96038c31f401780d6001400c8b5316ca01bc00b8b87016221f40708b8502822cf200bcb7f06ca005c0228a2b09d6377c5bd808102863a5a022c21b046e086200bcb7f11e601bc1b28b850e3e181493180f306122cf463c837f08c608dc5bd8f1d012a005c12a400f96ca03345b2836501de2d941b2806b12560014037800f008a06dc2e793511196293c19085d0808b18fc07793510125003e0028b6500de0d94035804508da11fc486830b00f201ac5ed8da906de0da45b2836508da2434224800500de2e040398aef0e3e1d8c87a8321001d0116002801916ca01bc1b28913013a06dc2e78117118624448578cdb121a1ae41908a2517722f248c685ff18ae2dcc10280d1019e17f41b483df098e011457d411796ca0d9404e81b70b9e23bc002806f00d6293c74f887d0eee0c8411c8dbf19d217441e18a3705fa013c4658e2b0c66190481f8be90d72048a04ecb6506ca03bc04e84c3149d03be4868170813b01ac5b2800500de0064477809d0e36231c5278e9f0eee10e43ad84670ae20a4c6d587d30cfe086c96b83c3009e047c81f941f06c22b9a04ec06b16ca24ac31f800500de024e78d8b2112be2caa01ec4cb17f22cf2013c6ef03cd00165b2806b000a00f40138da904c20dba01ecb65019a00143288b6506ca01ac013809d1b520dbc224847f02de024c01e876308760c4c07785cf0cce04da077cb8312022bba01ec00500d60dbc6d4816f08da00f40778667175a2bd45d88725188e3502077cb8315de4dbc1358d40812705bc0b187cd09b616f486282f080f3173c3338f8f175501ce189839517021c7c46585cb00f203d45ea403d96ca01ac18a4027800a01ac5ed4011970a3e345c04005822e05fc00240079d920412002cb65000e00140b58a4e800b06dc0358b65125618fc08b8007004e00443a18365149e05c491b8dc7205a084c659814b142e1adc86286eb06360c642fe856f14ce41040024027863a2d9447988e700d6106c2318027155e33ac03980ef04b6076489182db0cea06741c44011800e045c01e8a4f108e004201ecb65063a0dfc473806b0836118c0138f1d155e03bc0ec825a800f2d940668b65022e0d940db85cf000e05c46e3803d205a04dc0498a16826f2ebc5958bad05de2d0a003c007036e04dc08b803d16ca23c41b285cf11ce17f42ff84b70186054c4158a1b095210f44288581062e24a20a9c191182e1212003cb6506ca06dc2e7811702a6293c0b892371b8e084c7f1803d1966211c81690c5000e161c13786710fae285c18987991889054e08b8b65149e00f4261413796ca045c1b2806b0d6e0de484991c0822f2d94066811702b500465b282f31d3e00441464117813a045c5278cdb036e054c09b8b5e82a7)) (q (ReplayFast.packedGroup 6 0x749cf800519b2239c64682dd06ca005c232803d00c6010c0c6842503224df4033807922a607ac47783051f9a11f201ec01d00f200149cf8cd905ba0d9400b8465031202140138681125618fc0258067030633040c6937d191a205435b88e7107a019408d87f70fc200f418488c720aa07a410e90390e9a01fe2088baa807b1a046d4803d119617f406584b720722b3c3768772804f007403c8005273e336416e8365002e11940c48085031a4df421280670a5a323447388f1023e018c16f804311c2009c50d84a309a21a14117864b0e1a357a021c8dd0eba4152013c005273e047c478806900f2007416e88e706ca238450d83410ede1f9427e84b5077e16ac227401780f200149cf801d002e3e0401383af00fe0234021935119b6028c57e8bc3172e2ccc2af8b4a8147256c1cf4099972a4da4270408d800a009c1d78c8d19b239cc15e82b902ee1094473915303d623bc3108fcd08fa2374789835680ff0074002939f004e0ebc6468cd91ce60af415c81770f6e3e0416e842511ce01a4478807f1c423544117864f26ae183c6af93d080ff1c9c386845b1fa101e6002939f003a0b7466c83650776009c2328005273e007466c8c8d07760b4c22d845d001a114c21290f3085a063446e9301265a39ec6568da7126d009e0028c8d19b21edc788401d800a4e7c1b2892b003a0f244718385011a009c03c863f013202ac03f8a2915fa2f0c5cb8b33142e066c5e4886105610266002845911e60dac49c9357068e0f9c3f2407fa73e01bc002801d011a009c1988079079224ac31f807e80f34e7c0468005003a0e1447183c906ca047c03c8bc3170e2f242e780ad142e02dc0514079800a4e7c08f88f100de009c198801d070a238c03c84591a620ad419f87270e161c3487582d9091e0fdc65c91790b160f4c13881130c7a238203cc005273e047c046801d070a238c1e483650156026201bcbad215e2dfc01b8bae804f02349cf8005003a0e1447183c906ca24ac01380790c7e02ac0768b3317622f0c5cb8b8702ca35f456f8e89000a0f241a382b11b4e1a6c134818681db4e7c00e8005004e0f2449580790c7e000c046806f00ff0d944ad807e815700142e880a388a6028a049cb31142e2cba03fcb2b14322eb48578b8f061617b40498435194a01fc5b64079a73e001400e8027011a0f240378365023e02ac5998bc9178601e45c340ab800a4e7c08f88f1004e023403780ab1aa224ec9f1843919b6256c5958bad175e1c9411140ab800a4e7c00e88e3004e0e14393845b0146047c04683c906ca026604c85cf1d4102664ad809381262eb2046d39f000a00741c286b7079201bc1b2892b22a601a40f5863f011a1164013836b034606ac1db80e112b62b7c3f58b86811b4e7c00e808d000a07ac37583c9125601a431f80330e5e454c1c286b711c601bc1b280990166064c22e80a3015628a45998afd17922e5c5c3890d0e0632bc6b98149003e3edc00740b391de0d9400685b308fa16b422a933681574e7c1b2806f000a00741e483850d6e01a4495863f03d61bac046800312b600cc5958a19215e2ebc5c78b7f06161c0c6578e7d0156003a04cc005273e07ac375801d079224ac034863f00661cbc4779153070a1adc47183650f9e15c4a13800d034602641699179091e065412f876f03f612dc27585fd1d762dea04cc8e3054d023644382b0803b02349cf80f301e202dc00e8365013203b40564099800a23cc22c893926ae34c42d982b50b62226416c88e50686177c73d83dd197245e40d6858d16a220a48ed80b2811b00740798005273e03c469888f308b224e42d8886100de0d94495846b1f02380c04c81d30c7e0d74046811797562e049508ad8811b1fdc07e868100961f84375871d1c7e120c275821b011a0e2419484cf187a288c18489111b9903f65d68b8325422b6a079c005273e03c469888f308b224e42d8806f06ca454c0349127001a06a41f280f317762e5c2ea84c881e74e7c00e800501e2116489380ec81e34e7c037801d0fee0d9407880f301fa2eec57e8bb11792048408b8b868243199c1874117978600147c3834281fb007407980ed92b603b2079c0f1273e00147c0811f0132045c2e88bbb01fa1c745e140f1a73e01bc00e800506ca01a403280f316662f2448683ca80cb23bc00281eb22a60d94443873719d2071c6d5800c803b4e7c00e8027800a34c44798459127216c4013806526ae22642d9812105ea4b849e08e8480cb00141da845902ae34c447989390b6211ac7018da71eee074c0d182d3070646a42468a9f1022160465c4027800a0ed46988069046e09d200ed39f06ca01940378b33061603c45dd8bc30e3a03f45e4890d003a31f45c3401d80ca2ec4001939f00de2ccc18580f117ba2eec5e1871d01fa2f24514800506ca0d0c02188151696243438e830b119632bc0ea920b047e17749cd82ad05420d54013814707aa0ffc00e40fda73e00141b2892b1f02047c31f809917f22d2a078d39f00de0194599830b177600141b2806901e22e5c5048bc880cb03f4032811792b6045a08fc8f11bb236dc3938cc2822f4e7c037836517562cac5bf8bad215e06d2032c0fd00064e7c002806f06ca24ac034863f12b60192078c8ef000a07ac0349153110e0fec39b809919d21f5400685ad097232b2032c0331756) (ReplayFast.packedGroup 6 0x112c67a89190966058469a84aa810f1dd4495894b016900de66d85d10132232a010c021002e00dc9ac4021800a005c66280370656009c0048087010202ac0108e92815724242e88f6b0109021e0048005002e331404c8007002e019402b890b004e001419585d10012331401b8837060202ac3ee8cf7018e32e449386b7010e11149b240ab8066232c38e934b2441028e00283010fba33dc0638cb9070102664a58706811f0014473842516c1009e00b802b26b2005c047802b1256085c013402b800a0ed418087d31dca028a013c0090066023c04680170056009c04c894b0949009e0478017014200141da83010012009c47380a2804f1dd401340a3800a028c65c884d242e2482051cd79000900ae3ba93510012028466d892b083e019402b80a301562da45c78b0d14222e445bd908d1b66232c0f7802b060e25ca055c775078e4d444a58c18814701944698005119a0d2446883b506021f7467b8827197209dc69384930aea268476f8d35021501960328004811f005c0508005076a0c0441b80510736023c22b822709222334469865280a320dc0508005060222e40288faf21c2480446788d511ba1cfc7718349084e0a52050c005076a10542268d26811f242400b8a43000a0cac046894b011e2dfa04cc7dd014102360028cc5002d009e013804392962e3a013d3510baa02ec0138b13219e2d12013c5d5129628641e78b42804b33140024009800a005c1808079007a002442387d9068e458402c80250086009a02cc84726e6161c8494043802e00f400487d911c6211c24f8abf000a45841808edd132200d4397888108e235640978042807b09340024009802e0014662803d002e01e40028301001209dc0469351004a01645da8bbf16f22e2c1c9836f078e028c47c810f09f22adc55f8099014b173c0fe40a3979a2c745188005166e0c2c44b8c871b6a07bc1ac86b70d9e27541e28cdb04c9016674a8005002e002413b8025007a0234180805911f2043c78184f9156e336c55f808f0133089c20388d30c9e39a48838c07001a168445c4059878e0dbc11689130042252c683800317562c445d68baf1e8e2db43b98b2b19e2225c6da8ea9061613b400f835900b20cea012c025018d0236004803d002e01e404680a301322ed45df8b7904062e2a04cc017007a0024051800501323a52051c08d000a0f0413b807906020fac0038227119e23340498407020232e461982470926349c17681c106660a141cd810f027622e204cc90900423c0c047c94b17562eb484082f6804324244a58bab16222eb40da8b2a801300f400b8079000a11e44898da9004202349a88027102a33d40b98009179a2ed45188b1d177e2e2c5718bc7074a033c3d5843f011e480c44b833b0bea498c0d94009802e01e401e8021011a009c67a884f000a0c043ee8cf719720024176892511a602640428e9519b633d40b9881526a2252c5888bad06da1eac057409987d600140b0891d0941009e00283010fba33dc65c8051104e249c68182e50aa9002600b8021011a1f7428c8da91d2a242401e9351002e01e42e7800911f2009c4a5836c8013173c1248003012e0aec0048bab1f6a2b62004c7ab175a2cbc0048ada812f173c4849351000a232c7e985d108963f94047c31106e5023600283010fba33dc65c88371dc601448b088cd11a20e6c69b8fcd1a71008601e801700f200140108b1d177e2de45c5839315c62f1c1e3866d1be60e94067871d0ba61adc04640218d0a36a401e8017012e023c04c80211d2902661f5800511f20ed40138cbb080e19243228aa302ba042c2158e8680433f94042803d078e341c9a88005002e0084113881506e603bc06e8907141d00860018005119a234c0718407123a336c2e8805711963aa42fb8fcf0ba60be40fb8021078a04e43a58baf040a1b2c88040978d0a00f40028017106e023c1f58227119e233404984070c921914071811515460e6c8704093906e001443d93f31f5e4e0a047ce951fca173c6d4811712962db461f8fd8811b0dcc8a5892680f300c40024069800a1054108403d800a005c66280170fa60014180803d06d2062c2828cf7157e32e40218881117604fc2e0800c808734dc7e682348013033c6bb86cb0d9e18041c781f70042002407b8124807b00140348eaf000a005c18087d3007a00dc034804304ee130420b859b1f5e174466d8881029e01e458e8bbf179a061459b407999b601e4042c94b175501e62e780639f1a02ea021c36f000a0c043e9803d006e01a434280630b9e01e458e8bbf179a2cdc02182d680c700dc031800480f301e45d58ad91f6a2c4a03cc5cf008601e458880d3161101e648482a916563ed4564406380c6233c032c227109e33d41768d3e80c70fac3e988f5180209b4203850b046a2a5c1044045800a1054053848e80871c7c052403d876a025c0268d5a806f001443a88370b35009e00283b5082a113452f83251c1a023c89889a126320a5a00bc079000a4e7c00e82dd19b20d94495801708ca06340c4818326fa021466080270c7e00f466d804300c600dc0224063808600149cf8017003a00f4031807919b20b741b28465031202140138681125618fc6d4804b084a060c660818d26fa3234473830913a60a0c82a8767207204dc3768ace806f024c01b93bf06fa14243e380988087)))) (q (q (ReplayFast.packedGroup 6 0x7c4238299006a00a400288e3108e002c0328007004a11641c28cb3007232e42c5836308aa0fe201ac029000a238c423800b00ca001c57a8b8f16862c448408baf0746175450b8bad006a094450f8b7f03d212dc1ed402b92962c7200fc01f002e00140048cc502d600a447188470016019415b80248053238c0028007194a46c41e88cb8804b252c5e6811105c22e2a00fc8f9002e00244718065000a001c00f8cc50e62014c15891b1056e024c43c86b706ba038200fc005002e00245d78cc511c6211c005908100ca2dfc2e782b7142e2eb2005cea5000900260028017000e002c0b58029003e10542268a5f064a00fc78180091342296c274848f05fe0a5c0f28e9b23ea4a2422f81e313aa20544568d1b055600944a590ca804b2eac57a89651759007e00b800b02d60aac00f8029002e002c0b588a1000e001423c8331004a2efc5188bb5179a2c047a68b4f02221c7c09081f5171623942ef89670e9a103433b867910422de457182e7195226b47164025800e0cc40148cdb12962eac57a8baf21021f040fa871f004a17dc5bf4025975600a45d7800715ea1f048408b430662002c00b88a1000a11e447285df0e3e07d450c89670e9a103472086770cf220841ff8b6d15ae06c402089b30589007e0148cdb002e002c0b58007000a01941f58cc511a6015c0128f79003e0cc41868bbf179a2c047a68b8b0e3e4f82014c00b002e001c0028837005210542268a5f064a00fc16789d509ca015414888cf030643843de839b048647d2014c005002e3314005816b000e00a4155802380562efc5da8b011e9a2d3c0888b8b260a244435c85cf214e1d1402e839118ae3edc011402b9212252c5d58b4321022dfc2e7801f06de082c7b64029800a005c66287e9001605ac4508007122601941f588d300ae3de41988025003e2efc5188bb5004f2c047a68b8b03ea23247b7809f1f6e34741a7401f861a0cc44a5890b17562bd45bf87c103ea232485388cb067a3edc7e78d1d0e42008c014801e804b23e43288da907622fc408783b7039a402a005c005002e002c0128415089a297c192803f015201a41db8a8313420e24274848f03be0bfc14b4025804a002c0198005002e001c66d802708b223cc9658cc517ae01bc1b58e9f01022184441819326a2464c1ae811701fa294c465908d19f60c440f88483194604b2013c02719b6252c257402799b62eac5d78b8f21023342012c00b002e00141b280650012331402b8cdb1ef20c34012894b177e2f3431f8f8c804b2eac5d787071f19002e0028017000e331405888370016008420a844d14be0c9401f82cf13aa13940548055119e060c87087bd073627cc0d24021810200cc0038021177e2e6c5188bb5163a353c5c58b011e9a2d3c08886ed03ea1ae41ed8911223a131406880c90bee1d1421f849a8043252c5a180211621002e00b88370162001466287e90066228400389130016019402b8f79066200845df8b9b14622ed431f8b8b16023d340fa83db098e027c7db8d1d07ae008c391874c80430c3400383311296242c5d58af5171e1c1c5bf81f507b6126426390a71f6e072a004c06511a623340028415089a297c034816102ce0edc67a81c513aa123c17f82ec800f001400b8007108e1f648b088e30602016467b822a800f008400280170012009401e800717362c9c5868365044233140588cdb16f63f541544007802e00840128007004e17540028009005608842e88cdb272a07ac74f82af183500ae01280170042001c01385d5177e2cdc5e6847b1639009e0028009198a0cac0588181106e2e2c58e8bb5178e1ae42108de314ce031c5bc4007804a00840028017060200241b2841f01f601945188bb5166e33140018b1d119e23344698b8b0c7e001c5e68027123a01140158047178d00ae1c387ab2735009e1f08bcc800f0d940028017198a2e2c20f8b1d176a28c40c0800702322d3c1c382290882337a012c021000a005c1808009076a010c5cd80210012005c0028301076a010c5df802b178e1eac01380a10baa00dc66d935100a210946658025043e3a045c5857519ea023c76e87dd16f1014600b80a119b60fa2021c00502961164759836a806f00141808cc5065602c40288b8b163a2ed41cd86b908ae0e7412c4027802e00ac0508021000a00241b2841f01f604645a78cc5163a1c7431f802724c62f32013c06511a200141da830100a20e6c22b8fa10916040465c40219296001400b8cc50012009c040890900420252013c0171256009c021803700420014180800900ca331446788cd11a6018c48e808717260114023c87f0526011a022c005082a01140538ecb0019021e0028017198a002401380211256010c01b806500c63a4c20a88cd119e0c0404387d3012e02fc48386f71662420c32c84eb15ba1e6c19b8880812f005c01380211256010c0028cc50012018c74985cd129602565d58baf0e3e009c59580171256010c06c4087a6a22f0459780951629018e04c80850ba2336c0314043800a0c044738425077632f410f8e811dce068467a80a3066500de01b890900421dd49a88009004e24ac00b8005008633140408e9311963f4c3d5894b012e1f7405a404381561754021403780421dd49a88009004e24ac0028017083e331401b80ad0fba021a056c005082a019446988d10602) (q (ReplayFast.packedGroup 6 0x10e0028ae0808300145c4403f800a2f1201ec005176500e60028b76805300145cc401f800a2ef200ec009122d005e0028afe801f00145a6400b800a003c5de8029000a003c5de93b1001e005c058800b26a2007400f800906ca3e445c84035800a4e3200fc031002f00149ad800f800a002c6b4800526460024002802300de002c00790d7061a4f1438e8365119617540189226801f00149e28365006201c407f400b800a002c5de8b131282254c4a78bbf16b62eec25e801680170014005932301623caa005c005001e008c1b2806f26464f1443e84bd21ae00d4012800b003e25e49c092270066055401bc0050baa2ecc7088ae0806b00149918023278a12f486b806f006a25446588af4806b0014011806f26464f1425e90d7061a0d945e58031000a00246689226805b00240028bcb1196498c18584ac802321f42cd400b8022002a015c0052645003e002800f264500a64a78bba80170ed4005401f8022007c0444011876a0042005c00b009a08dc03e84570f5d009e00293c4804b1f4c477887d06023e2c45d85a3126d004603a8739020d003e0028ed7000a4e3400293c505c6003c004802306ca02c42e7935111960014185802500e24e02007c2e300460d9405884bd0b9e0094008800e804b001418690d68047001479540218012232a00fc3010782012200ec00500de3f4c18680711689005e0aa8b44802300240aa8f8d1691003e00280090e2a3df45a6400b86021f4c6ae4009805a00160468004800f0c4c112848318a64bfc07c886f06aa0d9c15681ed049d001600380090016239c00b8065000a0cac007801100f210946598cd90d6e24ac31f8c8d19ea3c1400f8cdb003a11dc189939522a607ac74f845d184202ca00ec01d1755007e0198cdb13fe2cc45968b25163e2c9c3cc81508023001400b800b126a0014004800b002e003c19588e700ca00445df8b37171602745e6401186a600444a5801d96fe2ebc63f8b42801f0014195831e801700740028cc5003a003c4718847001601940148009000e007c3288da917b60dbc23f846d00f20b0c982802515ea270c5d6401f8046007c00e800f0052001447188470016336c00485d100ca000c003802100f20e1465982d501021adc1fb8cb9084e15bc2c5802700561f5c465936d196e3edc19d936f0462129c5b9402b8ed2303c3b640279d062d22010c02700460074007802911c6211c0058cdb001217440328007004a287c25b8b3716022e2c5e68021169d009e4a58023803a003c01488e3108e002c66d80090ba201940038af516562c445bf8baf1686173c50b8bad143e12dc010c5cf0e0632bc30085fd1f6e0a92007c01d000a33140074011810a2efa007c01d114200240018007001e0d940328021006600443f488370046009c02b8f7912962efc5cd8a31166e2c047a6843717163edc0fa891307b612fc26393a306b603043a64027906e01944698005082a05a44ea847307e5008e00e8011106e0084019800f06ca002400180071756286457a8b8f16562c445bf8707176a3d1c0fa87c106163aa419c83f7124e1adc176829d092d008600e800f00ca234446783650012000c0038023260a36a41b7847f139e009c01085d10ec611144a591e306c1009e003846d045a009c3338b8115de47645c1402797562bd47a28bac80470074007806506ca22840048003000e244c00887e90046008402b8f7912962efc518802680430014151869d0041008e00e8011106e003c1b280090006001c5d58af516562c445bf8bb503ea1f041858f47119217dc19c871d07ee2eb4493820b0d6e1dcc2fe4011801e0d940048003000e001423c891300222efc5188b37163a2c047a68b8b179a0c2c0fa871f1192498c6da80610e9900460038009001e0d944a580108043001420a806511a6234409983ef02c233d2008c00317562bd45958b1116fe2ed45d781f50f820c2c7a3871f0bed003e00e80090006001401180330102003c0108221016201bc2e88cdb272a23bc0f58e9f10fa10e422e81050b2616b400886b911963f547158ddf0436272c1b08b2c8043003c01180810066001400e80090006001c23c8913084200d45df8b9b14622cdc58e8b011e9a2e2c015830b03ea1ae441b86a507be447401084c72082131488d9001079a01848928130806b252c007c023006600740048003000e2eac50c8af5171e2cac8578b1116fe1f040fa830f061617dc5d78ea90e4242dc05888371cfa0fdc5da8021124e1bf41e686b7001d008e00e8079004600d44a59304806b00d4011801d00f2001c01b8f4d171600ac35c85cf041601aa01ac023003a01e445080090006001c4899193006a1fa401c866708fe28345858b8115de132c5c1830b21ea31e41128e370ea2309c2bc84b102f20f5a01cc0090006007403c8023006a1fa400391931142244c6838037177e2cdc58e8b0117162f1c1858391035e259490583d6806f252c0114035800e464c4a5802b977e2f3458e8b0102422e2a011c01d00f20014004800717562cac8578b1116fe0c2c0158bad1cb22ebc41b802310ea1cdc89784152162026c08e8241019a0fba015cb7f0b9e2c440048b2b06162eac8578f6a8013005c004831d000a0ebc0158005083e3364646842d0b1e1192015c005084a36ec7aa8596803f01bc0154009801200141e480170012) (ReplayFast.packedGroup 6 0xfdc00e4049800623ac30f861b0eca135c29140018056000c002800100921f2c0258257004600ee02687cb0e5e23bc0dd8cc7007500be00183af063a013402787cb0e5e00bc0398d1b0cfd013600187cb0e5e057c041820d09ee3154425404b8006001400087cb00961cbc4758049064e329c92a806d01d609e40c8802311de06ec01dc3b9048100060138001009a01244208951006a2dfc5d78fc916d900060158023009a015c019800312a20d9402a805d000200ec7878e0680af25440248005004600440958365009a2104129840b006a017450c8af5175e2db438f88a503da17640f985dd0bb609146e481390d92021a01dc035175e2cac2148b8e8023000c01d8010809b46f402680b116c9013602691bc80a31b0c028404d800a035c0114049809246f2025c0030e5e073a024c049004d006e000801a8093000c011803100660124009809306c901260028023198e009a002c005005500b600184dd01d219f4139861902da12048bc81908033000c1de918502da23ac18e88f301b62382004c0df197e000c47680e91aca4eca003c07f000e00245e189551759002638e8009171e012459540098cb616fa003cb7512aa2db2002c027001200fc011800f000a00e401e83650cb600c40144005800600f40588047007e0d940168043000e040c0258019008a0c4c02680050a1200a2026c2d100810066001810304a6018c00c4007807e00b402184790162011c02688a106ca007c3d58057002e103403480450bb217742ed800680d3000c1d7845901be055c65d8243037a01bc14f4057800601e4058804706ca0c047478075008a015c01b8313043e342c0148a17084607140cf85cb0b9e3d2c6fe8677008100b60018013197e094c69880f50cea01c2010c00307660b22004c027004200243da809a8013000c00481030371008604d80210012008c0588365005a02544a88b8f0baa04da016c003020602c418e83af11e6116406f82531976086c6c282430a3e461443087d706f5008600180090206008c058836500f6004c040800b081600b43928069062600842ea80548103008c058836512a22dfc2e7813680f7000c1de810306ca037c1298d3100a600cc3758675048606f48c5820f018602044fc8c3c801300240134069963e2cfc59d80498baa01a2004c059001201ec8c9400980b2012401180b126a221041b2807b1a0e00d44a8805d240632145bf8af5097e131c0f986c30b9e0024043813880f701240118003016221041b2803512a2480c5bf87730b9e017c747813680930164024919312a2008c058884100f5021e201801c80f7341c0588365006a2d0c5d78af5190a08fc0f681e900de478c595813719be17742ed837080df000c18e83af11e6116406f820f043632ec66788610a3e094c6c2404992a201243d58baa8093000c011806f06020eec4a880b1108201740248003004602c41b28035026e2cac9018c850baa337c25b81e900aa086c96c81a68093000c01180b110824d4402e8d0700de25441b28439043e0fdc00e8137175e2cac2ee85db0d1608fc22183e304fe012203ac7dd1a6501be0018cbf08b20ebc18e88ed1d1e342c03a805b021204d409e406380060c741d78f55065e137c425810300a64c1c2e18486805f000c1d7918511d6036c072884b065e1da426a8e9c80331f5c029868100960fb4001805300961f5c1d788eb24aa0cbc9b1802f0e6613442a48a9300321da2029c003075e1f5c8c2831d11d6036c1634019915e0802005c003077a19e41d340038056002c00c80230016000c22c806b00de0e2c1d2833106023a14029806300ea2b5c4a8804280eb0c041298d31030e1e3c08240698f6601d2005c00b004d014635e8b7e800b1f5c33b81c909ba08540c685490b860012016cbc1144a2e545988b73018a2bea005c095005a008c03780b106ca002c0198069010201ec0148041008a011c01e830b0dda014401f887d11de32846f6407b804601bc044802306ca02c40378095238601a40168059010225444de8b2a80d3025401183650016021c01485d5011a00fc477807b00d10236011806f005a01141858365012a00a42ea80b10119021e011806f010e022625e808e810f002c0118365016201bc04a91c3005a022404880870132025a043c09b0e4a021c4a88b8f16562db42ea80748133114c3ec83010782061c08681d6811302540448098813725445d6409980460d9404a802d012f00cc049c95100aa01840008df915ad022600584dd0fae23a4011806f0cfa10140a280d51f32212c3b781db01ce29dc30c917903060fcc047402d8046116474f802306ca00b404a8081016201ac0378093007e022400740958062008a016c02300de00c404b80b106ca025401f8029008e1754392802c812f002c474802308b223cc43e872f0f9606ec943807b086637b4a13823d01790256011806f012701ac047409182aa133c5a1408f82aa0172046ca17008d02269ba8046810f1ed43d98aec801300241d54005800a11a2042c0091bfd01f6002809080f300144a240778012102203ac009017101c6002807680d700140384069800a1652032c00508e9018e00282be80c300149c0405d800a435a02cc0051ad1015e002931a80ab00149134053800a4c2a028c009193901360028a2c809300243fd4047800a2f2a022c0051669))) (q (q (ReplayFast.packedGroup 4 0x30c4a889f916fd0036001802306ca037c18e8051000a00041c581bd003a0d42003c0050046001c000800992a200da003c009000500160008005001a004a002c02b0006017c002802306ca0094081836f000e007c0208039014a00f2003c36f00460d940288951006a2dfc7288b6c800b000c0068001000a0e341408103000d00160118005002200aa002c00d000200c40028007809e012a002c00300620034011836500be0014003807d007d001600181ff01d2008c000838b0cf24ab496c80050b16286c92a823b0946049c0e180e5059a099c22d84888027012c4a880128063008c018800d06ca0164030805d006a00ec02a400d8006008c0068e8f00550036011802b00060c7411988f31cd211bc006405780060c74475832f00ce1b92027c94f04c5005e00b83970089012e02283990085011e00b83ad008500ee1898076806f2bd41cb8b2a80272cac1cc8ad6801f2bd41d68ad6800b000c33c805b2332162c96c40018056008c1b28001009e00a42ea8005001e004c0138037037600ec11e804c806f02c4023801f0bb2012c0224013804e000c66380450026010c331803706c9013e0158095004d013600187cb037623ac026803b05aa095c10381e1109621242b6404b80060c741d78459197e4a1c93380f500e100060008026803b) (ReplayFast.packedGroup 3 0x60138001000a001c0238951001d001e001800500460d9400080070012005c65f802101ea0032004c001000a002401580050046001c01080330016014c0178d310dd6254402a805916fe37d45b6400b8006001c002802306ca00041c580e9005a002c8c58011185e00dc205839715e217544ad8afd0162013457d808515f10046001816d001600b40748cbf01be036c02b80191d22137c0248581096a1e44121808b0a29001e001800500460d940008007002e32fc07a810f001b00f41258028800f001400080090056000c0118cbf021e00cc06f8459000e00141b28001071602c4698806502ae19d4006823d2766)) (q (ReplayFast.packedGroup 1 0xd94284803c800f0c840144005804600ac000806b06ca0c844a8801b0007009c01580030002001400a8022800b000401180030602103c66084532731) (ReplayFast.packedGroup 0 0xac01180050002001c001800500860004011806b008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2422902 : (runProg 6 (evenMask 217) (s2422902,get4 s2422902 0) p2422902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h60 h64 h112 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2422902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2730,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3910,Z875,Z875⟩,Z1488,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z2839,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3979,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,(R (R Z2272 u112 112) u124 124)⟩,⟨⟨Z495,(R u57 Z3110 57),Z495,Z495⟩,⟨Z1207,Z4047,Z1207,Z1207⟩,Z1777,Z2419⟩,⟨⟨(R u70 Z667 70),Z3378,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1370,Z4116,Z1370,Z1370⟩,(R u70 Z1940 70),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2759,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z3927,Z903,Z903⟩,Z1518,Z2169⟩,⟨⟨Z368,Z2859,Z368,Z368⟩,⟨(R u6 Z1069 6),Z3995,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1661 u161 161),Z2307⟩,⟨⟨Z527,(R (R Z3205 u125 125) u128 128),Z527,Z527⟩,⟨(R u121 Z1251 121),Z4064,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1823 u164 164),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z720 71),Z3488,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z4134,Z1389,Z1389⟩,(R u71 Z1991 71),Z2644⟩⟩,⟨⟨⟨Z161,Z2786,Z161,Z161⟩,⟨Z945,Z3945,Z945,Z945⟩,Z1545,Z2214⟩,⟨⟨Z417,(R u57 Z2924 57),Z417,Z417⟩,⟨Z1105,Z4013,Z1105,Z1105⟩,Z1704,Z2334⟩,⟨⟨Z572,(R u64 (R u60 Z3265 60) 64),Z572,Z572⟩,⟨Z1297,Z4081,Z1297,Z1297⟩,Z1847,Z2537⟩,⟨⟨Z771,Z3637,Z771,Z771⟩,⟨Z1418,Z4153,Z1418,Z1418⟩,Z2043,(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2806,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z3961,Z984,Z984⟩,Z1572,Z2232⟩,⟨⟨Z454,(R (R u121 Z2945 121) u125 125),Z454,Z454⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1741,(R Z2376 u112 112)⟩,⟨⟨Z616,(R u64 Z3284 64),Z616,Z616⟩,⟨(R (R Z1344 u59 59) u155 155),Z4098,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1890,Z2580⟩,⟨⟨(R u65 Z832 65),Z3824,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1460,(R u121 Z2096 121),(R Z2695 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z3914,Z882,Z882⟩,Z1494,Z2150⟩,⟨⟨(R u71 Z312 71),Z2844,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3983,Z1037,Z1037⟩,Z1634,Z2279⟩,⟨⟨Z504,(R u57 Z3117 57),Z504,Z504⟩,⟨Z1216,Z4051,Z1216,Z1216⟩,Z1784,Z2424⟩,⟨⟨(R u70 Z674 70),Z3385,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1374,Z4121,Z1374,Z1374⟩,(R u70 Z1947 70),Z2625⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2764,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3931,Z916,Z916⟩,Z1523,Z2188⟩,⟨⟨(R u1 Z377 1),Z2889,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),(R Z3999 u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2317⟩,⟨⟨(R Z553 u140 140),(R Z3209 u125 125),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u121 Z1258 121),Z4068,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3524,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u60 Z1393 60),Z4139,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u71 Z1999 71),Z2648⟩⟩,⟨⟨⟨Z187,Z2791,Z187,Z187⟩,⟨Z951,Z3949,Z951,Z951⟩,Z1550,Z2219⟩,⟨⟨Z431,(R u57 Z2928 57),Z431,Z431⟩,⟨(R u7 Z1120 7),Z4017,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1715,Z2339⟩,⟨⟨Z577,(R u64 (R u60 Z3269 60) 64),Z577,Z577⟩,⟨Z1312,Z4085,Z1312,Z1312⟩,Z1851,Z2560⟩,⟨⟨(R Z790 u112 112),Z3647,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨(R Z1426 u124 124),Z4158,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R Z2062 u112 112),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2811,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z3965,Z990,Z990⟩,Z1578,Z2236⟩,⟨⟨Z463,(R u121 Z2980 121),Z463,Z463⟩,⟨Z1181,Z4034,Z1181,Z1181⟩,Z1745,(R Z2381 u112 112)⟩,⟨⟨Z625,Z3320,Z625,Z625⟩,⟨(R (R Z1348 u59 59) u155 155),Z4103,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R Z1901 u69 69),Z2588⟩,⟨⟨Z845,Z3896,Z845,Z845⟩,Z1468,(R u121 Z2104 121),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2751 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z3919,Z892,Z892⟩,Z1509,Z2158⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2849,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3987,Z1045,Z1045⟩,(R Z1638 u128 128),(R Z2298 u173 173)⟩,⟨⟨Z512,(R u57 Z3124 57),Z512,Z512⟩,⟨(R u57 Z1226 57),(R Z4055 u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1795,(R Z2432 u112 112)⟩,⟨⟨Z682,Z3413,Z682,Z682⟩,⟨(R u60 Z1379 60),Z4125,(R u60 Z1379 60),(R u60 Z1379 60)⟩,Z1952,Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2771,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3937,Z928,Z928⟩,Z1529,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),Z2904,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4003,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1684 65),(R Z2326 u125 125)⟩,⟨⟨Z558,Z3255,Z558,Z558⟩,⟨Z1269,Z4072,Z1269,Z1269⟩,Z1835,(R u121 Z2519 121)⟩,⟨⟨Z735,Z3548,Z735,Z735⟩,⟨Z1403,(R Z4143 u112 112),Z1403,Z1403⟩,(R u71 Z2004 71),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2796,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u148 148),Z3953,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1563,Z2223⟩,⟨⟨Z440,(R u121 Z2933 121),Z440,Z440⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1722,Z2353⟩,⟨⟨Z590,(R u64 (R u60 Z3276 60) 64),Z590,Z590⟩,⟨Z1317,Z4090,Z1317,Z1317⟩,Z1869,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z798 1),Z3749,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1443,Z4164,Z1443,Z1443⟩,(R u57 Z2072 57),Z2679⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2819,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3969,Z1000,Z1000⟩,Z1583,Z2241⟩,⟨⟨Z472,(R u121 Z3037 121),Z472,Z472⟩,⟨Z1191,Z4038,Z1191,Z1191⟩,Z1754,Z2385⟩,⟨⟨(R Z632 u69 69),Z3351,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1356,Z4107,Z1356,Z1356⟩,(R u6 Z1912 6),Z2592⟩,⟨⟨Z856,Z3900,Z856,Z856⟩,(R Z1478 u125 125),Z2112,Z2719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2755,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,(R Z3923 u112 112),Z897,Z897⟩,Z1513,Z2165⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2855,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3991,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1649 1),(R Z2302 u173 173)⟩,⟨⟨Z522,Z3201,Z522,Z522⟩,⟨(R u57 Z1234 57),Z4059,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1799,(R Z2457 u176 176)⟩,⟨⟨(R u7 Z701 7),Z3427,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u60 Z1385 60),Z4130,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u7 Z1976 7),Z2640⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3941,Z935,Z935⟩,Z1534,Z2206⟩,⟨⟨(R u65 Z408 65),(R Z2909 u128 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4007,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,Z2330⟩,⟨⟨Z564,(R (R Z3259 u125 125) u128 128),Z564,Z564⟩,⟨(R (R Z1291 u58 58) u154 154),Z4077,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1839,(R u121 Z2528 121)⟩,⟨⟨Z758,Z3610,Z758,Z758⟩,⟨Z1409,Z4148,Z1409,Z1409⟩,Z2022,(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2802,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3957,Z979,Z979⟩,Z1567,Z2227⟩,⟨⟨Z448,(R u121 Z2938 121),Z448,Z448⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,Z2363⟩,⟨⟨Z609,(R u64 Z3280 64),Z609,Z609⟩,⟨Z1321,(R Z4094 u112 112),Z1321,Z1321⟩,Z1883,Z2571⟩,⟨⟨(R u65 Z824 65),Z3817,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1454 u157 157),(R u57 Z2080 57),Z2686⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2835,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3975,Z1004,Z1004⟩,Z1587,Z2253⟩,⟨⟨Z480,(R u121 Z3041 121),Z480,Z480⟩,⟨Z1198,Z4042,Z1198,Z1198⟩,Z1769,Z2389⟩,⟨⟨(R u6 Z650 6),Z3372,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1366,Z4112,Z1366,Z1366⟩,(R u6 Z1924 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z866,Z3906,Z866,Z866⟩,Z1482,Z2132,(R Z2724 u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3911,Z876,Z876⟩,Z1491,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z2840,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3980,Z1032,Z1032⟩,Z1619,(R (R Z2274 u112 112) u124 124)⟩,⟨⟨Z500,(R u57 Z3111 57),Z500,Z500⟩,⟨Z1210,Z4048,Z1210,Z1210⟩,Z1778,Z2420⟩,⟨⟨(R u70 Z668 70),Z3380,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1371,Z4117,Z1371,Z1371⟩,(R u70 Z1941 70),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2760,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3928,Z905,Z905⟩,Z1519,Z2170⟩,⟨⟨(R u1 Z370 1),(R Z2882 u184 184),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z3996,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2311⟩,⟨⟨(R Z550 u140 140),(R (R Z3206 u125 125) u128 128),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u121 Z1252 121),Z4065,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1824 u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z721 71),Z3489,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u60 Z1390 60),Z4135,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u71 Z1993 71),Z2645⟩⟩,⟨⟨⟨Z162,Z2787,Z162,Z162⟩,⟨Z947,Z3946,Z947,Z947⟩,Z1546,Z2216⟩,⟨⟨Z421,(R u57 Z2925 57),Z421,Z421⟩,⟨Z1110,Z4014,Z1110,Z1110⟩,Z1705,Z2335⟩,⟨⟨Z574,(R u64 Z3266 64),Z574,Z574⟩,⟨Z1300,(R Z4082 u112 112),Z1300,Z1300⟩,Z1848,Z2541⟩,⟨⟨Z777,Z3641,Z777,Z777⟩,⟨(R Z1423 u124 124),Z4154,(R Z1423 u124 124),(R Z1423 u124 124)⟩,Z2049,Z2663⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2807,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3962,Z986,Z986⟩,Z1573,(R u60 Z2233 60)⟩,⟨⟨Z457,(R u121 Z2977 121),Z457,Z457⟩,⟨(R u71 Z1155 71),Z4031,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1742,(R Z2377 u112 112)⟩,⟨⟨Z618,Z3317,Z618,Z618⟩,⟨(R (R Z1345 u59 59) u155 155),Z4100,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1892,Z2581⟩,⟨⟨(R u65 Z835 65),Z3854,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,(R u121 Z2098 121),(R Z2697 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2747 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3916,Z884,Z884⟩,Z1499,Z2152⟩,⟨⟨(R u71 Z313 71),Z2845,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3984,Z1039,Z1039⟩,(R Z1635 u128 128),Z2281⟩,⟨⟨Z506,(R u57 Z3118 57),Z506,Z506⟩,⟨(R u57 Z1220 57),Z4052,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1786,Z2425⟩,⟨⟨(R u70 Z676 70),Z3386,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,Z4122,Z1375,Z1375⟩,(R u70 Z1949 70),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2765,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3932,Z919,Z919⟩,Z1525,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),Z2892,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),(R Z4000 u112 112),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),(R Z2323 u125 125)⟩,⟨⟨Z554,Z3211,Z554,Z554⟩,⟨(R u121 Z1260 121),(R Z4069 u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1830,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z729 71),Z3545,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u60 Z1394 60),(R Z4140 u112 112),(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u71 Z2000 71),(R u60 Z2649 60)⟩⟩,⟨⟨⟨Z188,Z2792,Z188,Z188⟩,⟨Z954,Z3950,Z954,Z954⟩,Z1558,Z2220⟩,⟨⟨Z433,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z433,Z433⟩,⟨(R u7 Z1124 7),Z4018,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1716,Z2340⟩,⟨⟨Z578,(R u64 (R u60 Z3270 60) 64),Z578,Z578⟩,⟨Z1314,Z4086,Z1314,Z1314⟩,Z1852,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z791 u112 112),Z3651,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨(R Z1427 u124 124),Z4160,(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2064,Z2674⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2813,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3966,Z992,Z992⟩,Z1579,(R u60 Z2237 60)⟩,⟨⟨Z466,(R u121 Z2981 121),Z466,Z466⟩,⟨Z1184,Z4035,Z1184,Z1184⟩,Z1746,Z2382⟩,⟨⟨(R Z627 u69 69),Z3321,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1349,Z4104,Z1349,Z1349⟩,(R Z1902 u69 69),Z2589⟩,⟨⟨Z847,Z3897,Z847,Z847⟩,Z1471,(R u121 Z2106 121),Z2702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2752 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z3920,Z894,Z894⟩,Z1510,Z2160⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2850,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3988,Z1048,Z1048⟩,(R Z1639 u128 128),(R Z2299 u173 173)⟩,⟨⟨Z516,Z3158,Z516,Z516⟩,⟨(R u57 Z1229 57),Z4056,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1796,(R Z2433 u112 112)⟩,⟨⟨Z686,Z3415,Z686,Z686⟩,⟨Z1380,Z4126,Z1380,Z1380⟩,Z1958,Z2637⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2777,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3938,Z929,Z929⟩,Z1530,Z2201⟩,⟨⟨(R u65 Z402 65),(R Z2906 u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4004,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1685 65),(R Z2327 u125 125)⟩,⟨⟨Z559,Z3256,Z559,Z559⟩,⟨Z1271,Z4073,Z1271,Z1271⟩,Z1836,(R u121 Z2522 121)⟩,⟨⟨Z739,Z3550,Z739,Z739⟩,⟨Z1404,(R Z4145 u112 112),Z1404,Z1404⟩,Z2005,(R u60 Z2655 60)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2797,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u148 148),Z3954,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1564,Z2224⟩,⟨⟨Z442,(R u121 Z2934 121),Z442,Z442⟩,⟨(R u71 Z1139 71),Z4022,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2360⟩,⟨⟨Z596,(R u64 (R u60 Z3277 60) 64),Z596,Z596⟩,⟨Z1318,Z4091,Z1318,Z1318⟩,(R Z1875 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z800 1),Z3756,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1450 u157 157),Z4167,(R Z1450 u157 157),(R Z1450 u157 157)⟩,(R u57 Z2074 57),Z2680⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2830,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3970,Z1001,Z1001⟩,Z1584,(R u60 Z2242 60)⟩,⟨⟨Z473,(R u121 Z3038 121),Z473,Z473⟩,⟨Z1193,Z4039,Z1193,Z1193⟩,Z1760,Z2386⟩,⟨⟨Z633,Z3352,Z633,Z633⟩,⟨Z1359,Z4108,Z1359,Z1359⟩,(R u6 Z1918 6),Z2593⟩,⟨⟨Z858,Z3901,Z858,Z858⟩,(R Z1479 u125 125),Z2117,(R Z2721 u181 181)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2756,Z35,Z35⟩,⟨Z898,(R Z3924 u112 112),Z898,Z898⟩,Z1514,Z2166⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2856,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z3992,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1650 1),Z2303⟩,⟨⟨Z524,Z3202,Z524,Z524⟩,⟨(R u57 Z1235 57),Z4061,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1800,Z2488⟩,⟨⟨(R u7 Z703 7),Z3445,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1386,Z4131,Z1386,Z1386⟩,(R u7 Z1977 7),Z2641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3942,Z937,Z937⟩,Z1535,Z2207⟩,⟨⟨(R u65 Z409 65),(R Z2910 u128 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z4008,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1696,Z2331⟩,⟨⟨Z565,(R (R Z3260 u125 125) u128 128),Z565,Z565⟩,⟨(R (R Z1292 u58 58) u154 154),Z4078,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1841,(R u121 Z2529 121)⟩,⟨⟨Z760,Z3611,Z760,Z760⟩,⟨Z1412,Z4149,Z1412,Z1412⟩,Z2028,Z2659⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2803,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3958,Z980,Z980⟩,Z1569,Z2228⟩,⟨⟨Z450,(R u121 Z2942 121),Z450,Z450⟩,⟨(R u71 Z1148 71),Z4026,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,Z2365⟩,⟨⟨Z610,(R u64 (R u60 Z3281 60) 64),Z610,Z610⟩,⟨Z1322,Z4095,Z1322,Z1322⟩,Z1884,Z2573⟩,⟨⟨(R u65 Z826 65),Z3818,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1456,(R u57 Z2081 57),Z2689⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2836,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3976,Z1013,Z1013⟩,Z1614,Z2258⟩,⟨⟨Z484,(R Z3050 u124 124),Z484,Z484⟩,⟨Z1200,Z4043,Z1200,Z1200⟩,Z1773,Z2393⟩,⟨⟨(R u6 Z653 6),Z3373,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1367,Z4113,Z1367,Z1367⟩,(R u6 Z1925 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z868,Z3907,Z868,Z868⟩,Z1485,Z2135,(R Z2725 u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2736,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3912,Z878,Z878⟩,Z1492,Z2144⟩,⟨⟨(R u71 Z310 71),Z2841,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3981,Z1034,Z1034⟩,Z1621,(R (R Z2275 u112 112) u124 124)⟩,⟨⟨Z501,(R u57 Z3112 57),Z501,Z501⟩,⟨Z1212,Z4049,Z1212,Z1212⟩,Z1780,Z2421⟩,⟨⟨(R u70 Z670 70),Z3382,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1372,Z4118,Z1372,Z1372⟩,(R u70 Z1944 70),Z2621⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2761,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z3929,Z907,Z907⟩,Z1520,Z2179⟩,⟨⟨(R u1 Z373 1),Z2886,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3997,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2313⟩,⟨⟨(R Z551 u140 140),(R (R Z3207 u125 125) u128 128),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u121 Z1255 121),Z4066,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1825 u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z723 71),Z3498,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u60 Z1391 60),Z4136,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u71 Z1994 71),Z2646⟩⟩,⟨⟨⟨Z163,Z2788,Z163,Z163⟩,⟨Z949,Z3947,Z949,Z949⟩,Z1547,Z2217⟩,⟨⟨Z424,(R u57 Z2926 57),Z424,Z424⟩,⟨(R u7 Z1116 7),Z4015,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,Z2336⟩,⟨⟨Z575,(R u64 Z3267 64),Z575,Z575⟩,⟨Z1303,Z4083,Z1303,Z1303⟩,Z1849,Z2547⟩,⟨⟨(R Z787 u112 112),Z3642,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨(R Z1424 u124 124),Z4156,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R Z2059 u112 112),(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2809,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,(R Z3963 u112 112),Z988,Z988⟩,Z1575,Z2234⟩,⟨⟨Z459,(R u121 Z2978 121),Z459,Z459⟩,⟨(R u71 Z1156 71),Z4032,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1743,(R Z2378 u112 112)⟩,⟨⟨Z619,Z3318,Z619,Z619⟩,⟨(R (R Z1346 u59 59) u155 155),Z4101,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1895,Z2583⟩,⟨⟨(R u65 Z837 65),Z3866,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,(R u121 Z2100 121),(R Z2698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2748 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z3917,Z886,Z886⟩,Z1505,Z2154⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2846,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3985,Z1041,Z1041⟩,(R Z1636 u128 128),Z2283⟩,⟨⟨Z507,(R u57 Z3122 57),Z507,Z507⟩,⟨(R u57 Z1223 57),Z4053,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1789,Z2427⟩,⟨⟨(R u70 Z677 70),Z3388,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1376,Z4123,Z1376,Z1376⟩,(R u70 Z1950 70),Z2627⟩⟩,⟨⟨⟨Z88,Z2766,Z88,Z88⟩,⟨Z925,Z3935,Z925,Z925⟩,Z1526,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R Z391 u137 137),Z2898,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z4001,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),Z2324⟩,⟨⟨Z555,(R (R Z3237 u59 59) u191 191),Z555,Z555⟩,⟨(R u121 Z1261 121),Z4070,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1832,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z730 71),Z3546,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u60 Z1395 60),(R Z4141 u112 112),(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u71 Z2002 71),Z2650⟩⟩,⟨⟨⟨Z189,Z2793,Z189,Z189⟩,⟨(R Z972 u148 148),Z3951,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1561,Z2221⟩,⟨⟨Z434,(R u121 Z2930 121),Z434,Z434⟩,⟨(R u7 Z1127 7),Z4019,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,Z2341⟩,⟨⟨Z579,(R u64 (R u60 Z3271 60) 64),Z579,Z579⟩,⟨Z1315,Z4088,Z1315,Z1315⟩,Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z792,Z3665,Z792,Z792⟩,⟨Z1428,Z4161,Z1428,Z1428⟩,(R u57 Z2067 57),Z2676⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2817,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3967,Z998,Z998⟩,Z1581,(R u60 Z2239 60)⟩,⟨⟨Z468,(R u121 Z2982 121),Z468,Z468⟩,⟨Z1187,Z4036,Z1187,Z1187⟩,Z1749,Z2383⟩,⟨⟨(R Z628 u69 69),Z3323,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1353,(R Z4105 u112 112),Z1353,Z1353⟩,(R Z1904 u69 69),Z2590⟩,⟨⟨Z849,Z3898,Z849,Z849⟩,(R Z1476 u125 125),(R u121 Z2107 121),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z3921,Z895,Z895⟩,Z1511,Z2161⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2853,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3989,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R Z2300 u173 173)⟩,⟨⟨Z519,(R u64 Z3172 64),Z519,Z519⟩,⟨(R u57 Z1231 57),Z4057,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1797,Z2437⟩,⟨⟨(R u7 Z694 7),Z3417,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u60 Z1382 60),Z4127,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u7 Z1965 7),Z2638⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3939,Z931,Z931⟩,Z1532,Z2202⟩,⟨⟨(R u65 Z403 65),(R Z2907 u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4005,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,(R Z2328 u125 125)⟩,⟨⟨Z560,Z3257,Z560,Z560⟩,⟨Z1277,Z4075,Z1277,Z1277⟩,Z1837,(R u121 Z2523 121)⟩,⟨⟨Z746,Z3602,Z746,Z746⟩,⟨Z1406,(R Z4146 u112 112),Z1406,Z1406⟩,Z2011,(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2800,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u148 148),Z3955,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1565,Z2225⟩,⟨⟨Z443,(R u121 Z2936 121),Z443,Z443⟩,⟨(R u71 Z1142 71),Z4023,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2361⟩,⟨⟨Z599,(R u64 Z3278 64),Z599,Z599⟩,⟨Z1319,Z4092,Z1319,Z1319⟩,Z1880,Z2568⟩,⟨⟨(R Z814 u145 145),Z3810,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1451 u157 157),(R u57 Z2076 57),Z2683⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2833,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z3971,Z1002,Z1002⟩,Z1585,(R u60 Z2243 60)⟩,⟨⟨Z474,(R u121 Z3039 121),Z474,Z474⟩,⟨Z1194,(R Z4040 u112 112),Z1194,Z1194⟩,Z1763,Z2387⟩,⟨⟨(R u6 Z638 6),Z3353,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1360,Z4109,Z1360,Z1360⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z860,Z3902,Z860,Z860⟩,(R Z1480 u125 125),Z2122,(R Z2722 u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2757,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3925,Z900,Z900⟩,Z1516,Z2167⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2857,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,(R u1 Z1653 1),Z2304⟩,⟨⟨Z525,Z3203,Z525,Z525⟩,⟨(R u121 Z1246 121),Z4062,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1803,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z714 71),Z3446,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1387,(R Z4132 u112 112),Z1387,Z1387⟩,(R u7 Z1978 7),Z2642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3943,Z939,Z939⟩,Z1539,Z2209⟩,⟨⟨(R u65 Z411 65),(R Z2911 u128 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4011,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1699,Z2332⟩,⟨⟨Z566,(R (R Z3261 u125 125) u128 128),Z566,Z566⟩,⟨(R (R Z1293 u58 58) u154 154),Z4079,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1843,(R u121 Z2531 121)⟩,⟨⟨Z766,Z3613,Z766,Z766⟩,⟨Z1413,Z4151,Z1413,Z1413⟩,Z2034,Z2660⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2804,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3959,Z981,Z981⟩,Z1570,(R u60 Z2229 60)⟩,⟨⟨Z451,(R u121 Z2943 121),Z451,Z451⟩,⟨(R u71 Z1150 71),Z4027,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,Z2372⟩,⟨⟨Z612,(R u64 (R u60 Z3282 60) 64),Z612,Z612⟩,⟨Z1336,Z4096,Z1336,Z1336⟩,Z1886,Z2574⟩,⟨⟨(R u65 Z828 65),Z3821,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1457,(R u57 Z2083 57),Z2692⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2837,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3977,Z1019,Z1019⟩,Z1615,Z2264⟩,⟨⟨Z490,(R u64 (R u60 Z3070 60) 64),Z490,Z490⟩,⟨Z1202,Z4044,Z1202,Z1202⟩,Z1774,Z2394⟩,⟨⟨(R u70 Z661 70),Z3375,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1368,Z4114,Z1368,Z1368⟩,(R u70 Z1935 70),(R Z2617 u179 179)⟩,⟨⟨Z872,Z3908,Z872,Z872⟩,Z1486,(R (R Z2138 u58 58) u170 170),(R Z2726 u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z3913,Z880,Z880⟩,Z1493,Z2147⟩,⟨⟨(R u71 Z311 71),Z2843,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3982,Z1035,Z1035⟩,Z1627,Z2276⟩,⟨⟨Z503,(R u57 Z3116 57),Z503,Z503⟩,⟨Z1213,Z4050,Z1213,Z1213⟩,Z1783,Z2422⟩,⟨⟨(R u70 Z673 70),Z3384,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1373,Z4119,Z1373,Z1373⟩,(R u70 Z1946 70),Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2762,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3930,Z913,Z913⟩,Z1522,Z2185⟩,⟨⟨(R u1 Z376 1),Z2888,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z3998,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),Z2315⟩,⟨⟨(R Z552 u140 140),(R (R Z3208 u125 125) u128 128),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u121 Z1257 121),Z4067,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1826,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3500,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,Z4138,Z1392,Z1392⟩,(R u71 Z1997 71),Z2647⟩⟩,⟨⟨⟨Z164,Z2790,Z164,Z164⟩,⟨Z950,Z3948,Z950,Z950⟩,Z1549,Z2218⟩,⟨⟨Z425,(R u57 Z2927 57),Z425,Z425⟩,⟨(R u7 Z1118 7),Z4016,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,Z2337⟩,⟨⟨Z576,(R u64 Z3268 64),Z576,Z576⟩,⟨Z1307,Z4084,Z1307,Z1307⟩,Z1850,Z2548⟩,⟨⟨(R Z789 u112 112),Z3645,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨(R Z1425 u124 124),Z4157,(R Z1425 u124 124),(R Z1425 u124 124)⟩,(R Z2061 u112 112),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2810,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,(R Z3964 u112 112),Z989,Z989⟩,Z1576,(R u60 Z2235 60)⟩,⟨⟨Z460,(R u121 Z2979 121),Z460,Z460⟩,⟨Z1158,Z4033,Z1158,Z1158⟩,Z1744,(R Z2379 u112 112)⟩,⟨⟨Z622,Z3319,Z622,Z622⟩,⟨(R (R Z1347 u59 59) u155 155),Z4102,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨Z840,Z3868,Z840,Z840⟩,Z1466,(R u121 Z2102 121),(R Z2699 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2750 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3918,Z889,Z889⟩,Z1508,Z2156⟩,⟨⟨Z315,Z2847,Z315,Z315⟩,⟨Z1043,Z3986,Z1043,Z1043⟩,(R Z1637 u128 128),(R Z2297 u173 173)⟩,⟨⟨Z510,(R u57 Z3123 57),Z510,Z510⟩,⟨(R u57 Z1225 57),Z4054,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1794,(R Z2430 u112 112)⟩,⟨⟨(R u70 Z679 70),Z3412,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,(R Z4124 u112 112),Z1378,Z1378⟩,(R u70 Z1951 70),Z2629⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2770,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3936,Z926,Z926⟩,Z1528,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),Z2901,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4002,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),(R Z2325 u125 125)⟩,⟨⟨Z557,Z3254,Z557,Z557⟩,⟨Z1263,Z4071,Z1263,Z1263⟩,Z1833,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z732 71),Z3547,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,(R Z4142 u112 112),Z1402,Z1402⟩,(R u71 Z2003 71),Z2651⟩⟩,⟨⟨⟨Z190,Z2794,Z190,Z190⟩,⟨(R Z973 u148 148),Z3952,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1562,Z2222⟩,⟨⟨Z437,(R u121 Z2932 121),Z437,Z437⟩,⟨(R u7 Z1129 7),Z4020,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1721,Z2342⟩,⟨⟨Z580,(R u64 (R u60 Z3275 60) 64),Z580,Z580⟩,⟨Z1316,Z4089,Z1316,Z1316⟩,Z1866,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3689,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1439,Z4163,Z1439,Z1439⟩,(R u57 Z2070 57),Z2677⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2818,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3968,Z999,Z999⟩,Z1582,(R u60 Z2240 60)⟩,⟨⟨Z469,(R u121 Z3036 121),Z469,Z469⟩,⟨Z1190,Z4037,Z1190,Z1190⟩,Z1752,Z2384⟩,⟨⟨(R Z631 u69 69),Z3327,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1354,Z4106,Z1354,Z1354⟩,Z1905,Z2591⟩,⟨⟨Z854,Z3899,Z854,Z854⟩,(R Z1477 u125 125),(R u121 Z2109 121),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3922,Z896,Z896⟩,Z1512,Z2164⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2854,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3990,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),(R Z2301 u173 173)⟩,⟨⟨Z521,(R (R Z3183 u58 58) u190 190),Z521,Z521⟩,⟨(R u57 Z1232 57),Z4058,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1798,Z2444⟩,⟨⟨(R u7 Z697 7),Z3424,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u60 Z1384 60),Z4128,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u7 Z1971 7),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2781,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3940,Z933,Z933⟩,Z1533,Z2203⟩,⟨⟨(R u65 Z405 65),Z2908,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4006,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2329⟩,⟨⟨Z563,(R (R Z3258 u125 125) u128 128),Z563,Z563⟩,⟨Z1280,Z4076,Z1280,Z1280⟩,Z1838,(R u121 Z2525 121)⟩,⟨⟨Z752,Z3603,Z752,Z752⟩,⟨Z1407,Z4147,Z1407,Z1407⟩,Z2016,Z2657⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2801,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3956,Z978,Z978⟩,Z1566,(R u60 Z2226 60)⟩,⟨⟨Z446,(R u121 Z2937 121),Z446,Z446⟩,⟨(R u71 Z1144 71),(R Z4024 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2362⟩,⟨⟨(R Z601 u5 5),(R u64 Z3279 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1320,Z4093,Z1320,Z1320⟩,Z1881,Z2570⟩,⟨⟨(R u65 Z821 65),Z3816,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1453 u157 157),(R u57 Z2078 57),Z2685⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2834,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z3972,Z1003,Z1003⟩,Z1586,Z2251⟩,⟨⟨Z477,(R u121 Z3040 121),Z477,Z477⟩,⟨Z1196,Z4041,Z1196,Z1196⟩,Z1768,Z2388⟩,⟨⟨(R u6 Z644 6),Z3355,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1365,Z4111,Z1365,Z1365⟩,(R u6 Z1921 6),Z2613⟩,⟨⟨Z863,Z3904,Z863,Z863⟩,Z1481,Z2126,(R Z2723 u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2758,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3926,Z902,Z902⟩,Z1517,Z2168⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2858,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z3994,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),Z2306⟩,⟨⟨Z526,Z3204,Z526,Z526⟩,⟨(R u121 Z1249 121),Z4063,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1820 u164 164),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z717 71),Z3469,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u60 Z1388 60),Z4133,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u71 Z1988 71),Z2643⟩⟩,⟨⟨⟨Z141,Z2785,Z141,Z141⟩,⟨Z942,Z3944,Z942,Z942⟩,Z1541,Z2211⟩,⟨⟨(R u65 Z412 65),(R u57 Z2923 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z4012,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,Z2333⟩,⟨⟨Z569,(R Z3263 u125 125),Z569,Z569⟩,⟨(R (R Z1295 u58 58) u154 154),Z4080,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1846,(R u121 Z2532 121)⟩,⟨⟨Z768,Z3632,Z768,Z768⟩,⟨Z1415,Z4152,Z1415,Z1415⟩,Z2038,(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2805,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3960,Z982,Z982⟩,Z1571,(R u60 Z2231 60)⟩,⟨⟨Z453,(R u121 Z2944 121),Z453,Z453⟩,⟨(R u71 Z1152 71),Z4028,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2374⟩,⟨⟨Z613,(R u64 (R u60 Z3283 60) 64),Z613,Z613⟩,⟨Z1339,Z4097,Z1339,Z1339⟩,Z1889,Z2579⟩,⟨⟨(R u65 Z830 65),Z3823,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1459,(R u121 Z2093 121),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2838,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3978,Z1022,Z1022⟩,Z1616,(R (R Z2270 u112 112) u124 124)⟩,⟨⟨Z493,(R u57 Z3106 57),Z493,Z493⟩,⟨Z1204,Z4046,Z1204,Z1204⟩,Z1775,Z2395⟩,⟨⟨(R u70 Z664 70),Z3376,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1369,(R Z4115 u112 112),Z1369,Z1369⟩,(R u70 Z1938 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z873,Z3909,Z873,Z873⟩,Z1487,(R (R Z2140 u58 58) u170 170),Z2729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2422902 ok2422902)
