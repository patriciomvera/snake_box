import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1958055) (lf 286739) (lf 286739)) (node (lf 1306066984232058915) (lf 3457327) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 105016045559963) (lf 123157382692916) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353741)) (node (node (lf 1695879) (lf 69826438324271) (lf 1695879) (lf 1695879)) (node (lf 11342749833) (lf 3440993) (lf 11342749833) (lf 11342749833)) (node (lf 69823216705567) (lf 125358687682646) (lf 69823216705567) (lf 69823216705567)) (lf 53332287348809)) (node (node (lf 100615985488019) (lf 8523735103) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 13422862408) (lf 35737416622121) (lf 35737416622121)) (lf 14161600707) (lf 999919527894007962)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (node (lf 100617327796375) (lf 12482723857) (lf 100617327796375) (lf 100617327796375)) (lf 12175328513094859710530) (lf 140202699579599))) (node (node (node (lf 303109) (lf 16175112393) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 3277117) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026781) (lf 131953610063926) (lf 35738222026781) (lf 35738222026781)) (lf 8043744303020015894674)) (node (node (lf 1812111379) (lf 140203773485231) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 3285391) (lf 129204361715875) (lf 129204361715875)) (node (lf 140200551833775) (lf 136354475212896) (lf 140200551833775) (lf 140200551833775)) (lf 123709622509781)) (node (node (lf 84628054252200188107210772) (lf 70927023841345) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607913) (lf 16912523388) (lf 132504104607913) (lf 132504104607913)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 2214846491) (lf 3260685) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136297) (lf 15704342545) (lf 66524279136297) (lf 66524279136297)) (lf 1679437) (lf 106390194929471084095537232))) (node (node (node (lf 40134926082057) (lf 131407411962027) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 3342663) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187741) (lf 109964048269376) (lf 106115557187741) (lf 106115557187741)) (lf 121510599237829)) (node (node (lf 46732801122323) (lf 1153054011731607728) (lf 46732801122323) (lf 46732801122323)) (node (lf 368677) (lf 3539321) (lf 368677) (lf 368677)) (node (lf 96718788228421268019740704) (lf 139654620758136) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 136904298930377)) (node (node (lf 7969714099905612644488) (lf 70926084087873) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 12885426183) (lf 1482805) (lf 1482805)) (lf 12027628456416746422278) (lf 139103322218653)) (node (node (lf 12819095707) (lf 3277079) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719529) (lf 116558433779736) (lf 106115288719529) (lf 106115288719529)) (lf 5436465227) (lf 141302345474257))) (node (node (node (lf 1679493) (lf 7584129101) (lf 1679493) (lf 1679493)) (node (lf 12282290339) (lf 3473749) (lf 12282290339) (lf 12282290339)) (node (lf 9298023808194401697948) (lf 128656283091016) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122610110881943)) (node (node (lf 117110136348821) (lf 17249018041) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 1105925) (lf 4228243495) (lf 4228243495)) (lf 7121298999747529801888) (lf 1558296054712582170)) (node (node (lf 102814874558611) (lf 141304224555201) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571364) (lf 16107044871) (lf 846777897163571364) (lf 846777897163571364)) (lf 12101460473106039095364) (lf 69825498701855)) (node (node (lf 87046201075363972919820304) (lf 3506467) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9150449853405433594024) (lf 117659019165736) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040714439) (lf 15369789603)))) (node (node (node (node (lf 1335429) (lf 130857051930790) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 3375413) (lf 15235063971) (lf 15235063971)) (node (lf 105015911276715) (lf 136351522422836) (lf 105015911276715) (lf 105015911276715)) (lf 8855446076609906966672)) (node (node (lf 927837191354318982) (lf 140203907735787) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58826892337187) (lf 3539297) (lf 58826892337187) (lf 58826892337187)) (node (lf 106115691405471) (lf 138552827412566) (lf 106115691405471) (lf 106115691405471)) (lf 48934106505241)) (node (node (lf 6715326495144419672198) (lf 141304358887615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446957) (lf 14362386518) (lf 62126769446957) (lf 62126769446957)) (lf 8338874188302428700867) (lf 68725987057755)) (node (node (lf 6241624093) (lf 3416479) (lf 6241624093) (lf 6241624093)) (node (lf 828762948696850582) (lf 13422362641) (lf 828762948696850582) (lf 828762948696850582)) (lf 120410282221763) (lf 9371954918371161194654))) (node (node (node (lf 1351813) (lf 15369576617) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 3408193) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 105565599039546) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293)) (node (node (lf 10403094675) (lf 1974385) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 3441009) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9371810785588751548574) (lf 131956697071716) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709622509769)) (node (node (lf 88520954929301) (lf 70927023743073) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 1105937) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 125908377182403) (lf 123709890977997)) (node (node (lf 2080595991) (lf 3211535) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 16643981329) (lf 66524816023605) (lf 66524816023605)) (lf 663629) (lf 106390194929471083827036192))) (node (node (node (lf 6198790635083801870468) (lf 130857656139946) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239321546787) (lf 3457353) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021045) (lf 123158187999296) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573217476)) (node (node (lf 46732801187861) (lf 15168323762) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 3391869) (lf 12684992683) (lf 12684992683)) (lf 141300197744829) (lf 9150593986187843240136)) (node (node (lf 7969822190145161560200) (lf 141304359002305) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674337476628) (lf 14227767303) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13490512067) (lf 8265136760400524181660)) (node (node (lf 14966841503) (lf 3473689) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 125354526933016) (lf 136901614297257) (lf 136901614297257)) (lf 6375989319) (lf 123709622460577))) (node (node (node (lf 918828892453732484) (lf 8389435469) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 3424599) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (lf 118211661586583)) (node (node (lf 7822230220957683957892) (lf 2072701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 1089553) (lf 11879702699) (lf 11879702699)) (lf 9445602264933327044768) (lf 122610379350171)) (node (node (lf 120407194820755) (lf 141303419248833) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 16912449543) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912455614661) (lf 140202833862875)) (node (node (lf 106113677893785) (lf 3211559) (lf 106113677893785) (lf 106113677893785)) (node (lf 1531963) (lf 128654135607336) (lf 1531963) (lf 1531963)) (lf 53331750412361) (lf 15772442819)))) (node (node (node (node (lf 1597575) (lf 1876137) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 3506485) (lf 15235113123) (lf 15235113123)) (node (lf 855787295844221098) (lf 105565330604086) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698586323)) (node (node (lf 401425) (lf 16175194319) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 3457381) (lf 58827831861283) (lf 58827831861283)) (node (lf 140200686117047) (lf 128657491050586) (lf 140200686117047) (lf 140200686117047)) (lf 53332287332377)) (node (node (lf 7896026205551422750854) (lf 140754603065534) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318524526761) (lf 15301640197) (lf 97318524526761) (lf 97318524526761)) (lf 46734412128323) (lf 51133398294557)) (node (node (lf 14832345243) (lf 3547567) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558581) (lf 14362001425) (lf 35737953558581) (lf 35737953558581)) (lf 129206509461699) (lf 1843297))) (node (node (node (lf 188423) (lf 16711753897) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 3522881) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977629) (lf 119859250413626) (lf 35738221977629) (lf 35738221977629)) (lf 1531272257522401300)) (node (node (lf 12013723795) (lf 7583965233) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 3539313) (lf 1417261) (lf 1417261)) (node (lf 1581121) (lf 131957099724906) (lf 1581121) (lf 1581121)) (lf 119311441666201)) (node (node (lf 101715631349911) (lf 70926889590881) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 11274616839) (lf 12148170915) (lf 12148170915)) (lf 7822338331541218279556) (lf 139103053766869)) (node (node (lf 6375596055) (lf 3326223) (lf 6375596055) (lf 6375596055)) (node (lf 35737953443865) (lf 17046683665) (lf 35737953443865) (lf 35737953443865)) (lf 14027432139) (lf 141302345490653))) (node (node (node (lf 368657) (lf 7584178277) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 3195211) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557138589) (lf 136352327729216) (lf 106115557138589) (lf 106115557138589)) (lf 990909030104334484)) (node (node (lf 99516071190675) (lf 1040471) (lf 99516071190675) (lf 99516071190675)) (node (lf 846773498580123812) (lf 3506557) (lf 846773498580123812) (lf 846773498580123812)) (lf 141300197744817) (lf 9150593986187843141784)) (node (node (lf 50029725442067) (lf 141304358904033) (lf 50029725442067) (lf 50029725442067)) (node (lf 101716973740181) (lf 14630469639) (lf 101716973740181) (lf 101716973740181)) (lf 118211393151171) (lf 9298167940976408625308)) (node (node (lf 53328528793625) (lf 3195163) (lf 53328528793625) (lf 53328528793625)) (node (lf 101716973658265) (lf 138548666662936) (lf 101716973658265) (lf 101716973658265)) (lf 14027448523) (lf 8302034753247350751392))) (node (node (node (lf 385055) (lf 13429788193593710182444) (lf 385055) (lf 385055)) (node (lf 10920724715757726105608) (lf 3440987) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 69823350956091) (lf 125358553464916) (lf 69823350956091) (lf 69823350956091)) (lf 972895731106496662)) (node (node (lf 84022336846697872777953286) (lf 17181941980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 12080021509) (lf 11745452199) (lf 11745452199)) (lf 5033730115) (lf 122610245066955)) (node (node (lf 981871590655615122) (lf 9482770506746634698944) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091763) (lf 10200743953) (lf 105015777091763) (lf 105015777091763)) (lf 13490512009) (lf 123710025162911)) (node (node (lf 7084274890716363292816) (lf 3408169) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638576050203) (lf 139649252048936) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192781) (lf 195719848296484)))) (node (node (node (node (lf 873787397950718084) (lf 2040009) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 3359035) (lf 29139809902627) (lf 29139809902627)) (node (lf 855786745484361882) (lf 119858981978166) (lf 855786745484361882) (lf 855786745484361882)) (lf 14430134467)) (node (node (lf 1450129) (lf 17114718443) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 3441003) (lf 102815948431523) (lf 102815948431523)) (node (lf 105015911309471) (lf 139652607492186) (lf 105015911309471) (lf 105015911309471)) (lf 66526963769417)) (node (node (lf 48930482233365) (lf 2105473) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607919) (lf 16107044869) (lf 132504104607919) (lf 132504104607919)) (lf 55531042054213) (lf 53332555767837)) (node (node (lf 12684861589) (lf 3227913) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558569) (lf 15033171985) (lf 35737953558569) (lf 35737953558569)) (lf 1053955576194228418) (lf 53332689952801))) (node (node (node (lf 1237127) (lf 7449960491) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 3227973) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810909) (lf 131953878499386) (lf 68723570810909) (lf 68723570810909)) (lf 119311307530437)) (node (node (lf 7748434236364146507923) (lf 16175194289) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 3424633) (lf 3288703013) (lf 3288703013)) (node (lf 96716463925156082222497824) (lf 136355548954736) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 123709622493337)) (node (node (lf 119307817394325) (lf 70926889394241) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282388627) (lf 12214255623) (lf 12282388627) (lf 12282388627)) (lf 8412670172896167501956) (lf 123709890928845)) (node (node (lf 10805829783) (lf 3277077) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719541) (lf 100065759117336) (lf 106115288719541) (lf 106115288719541)) (lf 14832771277) (lf 123710025179297))) (node (node (node (lf 1417361) (lf 8389484645) (lf 1417361) (lf 1417361)) (node (lf 11745435815) (lf 3342673) (lf 11745435815) (lf 11745435815)) (node (lf 139100905971885) (lf 117661166649416) (lf 139100905971885) (lf 139100905971885)) (lf 122610110882003)) (node (node (lf 117110136283283) (lf 8658034777) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 3408255) (lf 4228259887) (lf 4228259887)) (lf 141300197728441) (lf 51133398212635)) (node (node (lf 10404224882845128286226) (lf 141304224751841) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447573) (lf 15301640199) (lf 103916265447573) (lf 103916265447573)) (lf 7896134315035445444742) (lf 69825498701915)) (node (node (lf 53330676293661) (lf 3211553) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184553) (lf 102265856147496) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023) (lf 9445746396616225063072))) (node (node (node (lf 1433745) (lf 62129856929839) (lf 1433745) (lf 1433745)) (node (lf 12416524455) (lf 3342685) (lf 12416524455) (lf 12416524455)) (node (lf 69823350956079) (lf 138552693194836) (lf 69823350956079) (lf 69823350956079)) (lf 53332287348821)) (node (node (lf 118207768879251) (lf 140754468700348) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 12482723845) (lf 16040452263) (lf 16040452263)) (lf 13624713411) (lf 999920078253867210)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091735) (lf 12080021521) (lf 105015777091735) (lf 105015777091735)) (lf 1663051) (lf 140202699612375)) (node (node (lf 1335331) (lf 3522857) (lf 1335331) (lf 1335331)) (node (lf 1414163272302936090) (lf 109963242962996) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 123709085573321) (lf 1958115))))) (node (node (node (node (node (lf 548883) (lf 1630375) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3178801) (lf 11208532131) (lf 11208532131)) (node (lf 103916399648939) (lf 125356405981236) (lf 103916399648939) (lf 103916399648939)) (lf 132506252353737)) (node (node (lf 1433759) (lf 13503521126143666798638) (lf 1433759) (lf 1433759)) (node (lf 12416589993) (lf 3473761) (lf 12416589993) (lf 12416589993)) (node (lf 96114251522628260181950494) (lf 128657222615126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 66526963769431)) (node (node (lf 118208171532435) (lf 69826438225983) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 14227767301) (lf 62125695688745) (lf 62125695688745)) (lf 15235342531) (lf 1810525)) (node (node (lf 6241394717) (lf 3260675) (lf 6241394717) (lf 6241394717)) (node (lf 105015642742935) (lf 12483436602) (lf 105015642742935) (lf 105015642742935)) (lf 12175328519691929477186) (lf 140202699579551))) (node (node (node (lf 565253) (lf 16175112361) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 3244351) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311931) (lf 136351656640566) (lf 68723839311931) (lf 68723839311931)) (lf 1744981)) (node (node (lf 1812127763) (lf 17114718415) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 3342703) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551833759) (lf 138553498501216) (lf 140200551833759) (lf 140200551833759)) (lf 119311441764553)) (node (node (lf 84628054252196339615170568) (lf 70927023808625) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7084346957107568115856) (lf 17046683653) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 125907571876035) (lf 105180088500219139439820828)) (node (node (lf 2214846487) (lf 3293453) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136281) (lf 15704662122) (lf 66524279136281) (lf 66524279136281)) (lf 5436448843) (lf 106389051217826615441096736))) (node (node (node (lf 79790579942186610048679940) (lf 131407411765419) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 3375433) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472891) (lf 116561118134336) (lf 139101174472891) (lf 139101174472891)) (lf 121510599237781)) (node (node (lf 29139004497941) (lf 1859795) (lf 29139004497941) (lf 29139004497941)) (node (lf 499757) (lf 3187075) (lf 499757) (lf 499757)) (node (lf 96718788228420168508112928) (lf 139654889193596) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 123709622395033)) (node (node (lf 7969822190145161576596) (lf 141304359002361) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 12886007872) (lf 33538661720085) (lf 33538661720085)) (lf 12027664485213765386246) (lf 139103053717709)) (node (node (lf 14966579355) (lf 3326231) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719513) (lf 117657945423896) (lf 106115288719513) (lf 106115288719513)) (lf 5436465223) (lf 123709890896033))) (node (node (node (lf 1417373) (lf 7584129069) (lf 1417373) (lf 1417373)) (node (lf 12282355879) (lf 3490133) (lf 12282355879) (lf 12282355879)) (node (lf 9298023808194401632412) (lf 131954818023496) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311441649815)) (node (node (lf 6641530511650192507012) (lf 141303956054201) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 1089543) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595545776) (lf 1558297154224209946)) (node (node (lf 120407060603027) (lf 141303956250849) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571348) (lf 16107233392) (lf 846777897163571348) (lf 846777897163571348)) (lf 12101460469257547055112) (lf 69825364451415)) (node (node (lf 106113677910169) (lf 3227941) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150418326558640242840) (lf 119858042454056) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16040845519) (lf 1925347)))) (node (node (node (node (lf 1597573) (lf 1974501) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 3391797) (lf 11476983971) (lf 11476983971)) (node (lf 105015911276699) (lf 138550545711156) (lf 105015911276699) (lf 105015911276699)) (lf 8855446076609906933904)) (node (node (lf 1187857) (lf 132507192090831) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 3375461) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200686117051) (lf 139652339056726) (lf 140200686117051) (lf 140200686117051)) (lf 66526426882073)) (node (node (lf 7895918115861830975622) (lf 141304358756543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446953) (lf 14630469637) (lf 62126769446953) (lf 62126769446953)) (lf 1613893) (lf 53332555816989)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552431766) (lf 13422960712) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206375243971) (lf 9371954918371161129118))) (node (node (node (lf 1613957) (lf 16712081609) (lf 1613957) (lf 1613957)) (node (lf 88255274414894044026257412) (lf 3440961) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860077) (lf 109963645616186) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456747122756)) (node (node (lf 12013707411) (lf 8657969263) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 3457393) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9371810785588751483038) (lf 136354743648356) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904298930391)) (node (node (lf 84122774184073) (lf 70927023743041) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827363070096) (lf 1187975) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 4228112411) (lf 3244303) (lf 4228112411) (lf 4228112411)) (node (lf 31339638497305) (lf 16644186232) (lf 31339638497305) (lf 31339638497305)) (lf 6241755205) (lf 106390194929469984315408416))) (node (node (node (lf 7379382255801213173892) (lf 130857655943338) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 3490121) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100906021037) (lf 125357211287616) (lf 139100906021037) (lf 139100906021037)) (lf 8117540287063797563540)) (node (node (lf 83417800140907063963435012) (lf 1040505) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 3416479) (lf 11879686309) (lf 11879686309)) (lf 106115691389105) (lf 8265118743802991411352)) (node (node (lf 1269787) (lf 141304358969585) (lf 1269787) (lf 1269787)) (node (lf 1387139475112755220) (lf 14228185172) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 118211393167559) (lf 9298167940976811344028)) (node (node (lf 8191210140627843104918) (lf 3490073) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297241) (lf 128653061865496) (lf 136901614297241) (lf 136901614297241)) (lf 7449731143) (lf 141302345441441))) (node (node (node (lf 253969) (lf 8389435437) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 3473751) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244535) (lf 117661971955796) (lf 35738356244535) (lf 35738356244535)) (lf 122609976533143)) (node (node (lf 7822230220957885309060) (lf 8389369917) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 1187973) (lf 11879702695) (lf 11879702695)) (lf 9445602263833815416992) (lf 121510733439179)) (node (node (lf 120409073901723) (lf 9482770506747171700960) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 16912539772) (lf 1499191) (lf 1499191)) (lf 13490512069) (lf 123710025195679)) (node (node (lf 123705863938201) (lf 3227943) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638710399019) (lf 131952670539816) (lf 34638710399019) (lf 34638710399019)) (lf 62128917192783) (lf 15772442787)))) (node (node (node (node (lf 1335443) (lf 2040049) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 3522869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295844221082) (lf 109963377180726) (lf 855787295844221082) (lf 855787295844221082)) (lf 14295916739)) (node (node (lf 663569) (lf 16175194287) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 3506533) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 140200686117039) (lf 131956025983066) (lf 140200686117039) (lf 140200686117039)) (lf 66526426865737)) (node (node (lf 1253401) (lf 140754602934462) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 15301910628) (lf 106114751783085) (lf 106114751783085)) (lf 55531042021443) (lf 68725718605853)) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813353) (lf 14362484822) (lf 31339772813353) (lf 31339772813353)) (lf 129207314800843) (lf 53332690051153))) (node (node (node (lf 319495) (lf 1117024664285675688) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 3547567) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311925) (lf 123157785346106) (lf 68723839311925) (lf 68723839311925)) (lf 1531274456545656852)) (node (node (lf 14161207443) (lf 13577380161132323012656) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 3252619) (lf 3288703019) (lf 3288703019)) (node (lf 70922862583857) (lf 136355146301546) (lf 70922862583857) (lf 70922862583857)) (lf 136903762043033)) (node (node (lf 119307817394327) (lf 70926889590849) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 11275395112) (lf 12148170899) (lf 12148170899)) (lf 8412634141899923931268) (lf 121510733455517)) (node (node (lf 6375858207) (lf 3391763) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 17046839422) (lf 66524816023593) (lf 66524816023593)) (lf 13758980293) (lf 123710025212065))) (node (node (node (lf 630801) (lf 8389533803) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 3342667) (lf 100616656707747) (lf 100616656707747)) (node (lf 139101174472885) (lf 138551351017536) (lf 139101174472885) (lf 139101174472885)) (lf 990910679573102740)) (node (node (lf 117108257235091) (lf 1040439) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 3539325) (lf 1433647) (lf 1433647)) (lf 141300197744801) (lf 9150593986187708924056)) (node (node (lf 50031738724379) (lf 141304358904001) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 14630838362) (lf 103915996995749) (lf 103915996995749)) (lf 13893165251) (lf 1826911)) (node (node (lf 53330676293663) (lf 3277083) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614280873) (lf 139648178307096) (lf 136901614280873) (lf 136901614280873)) (lf 14027448519) (lf 9445746397716005191840))) (node (node (node (lf 647199) (lf 1957999) (lf 647199) (lf 647199)) (node (lf 10920724719606218145800) (lf 3490139) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 35738356211759) (lf 128657088397396) (lf 35738356211759) (lf 35738356211759)) (lf 999917878962077846)) (node (node (lf 84023517546404981246148614) (lf 17181941948) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819226795) (lf 12080685108) (lf 12819226795) (lf 12819226795)) (lf 5033746499) (lf 122610245066907)) (node (node (lf 981886983952629915) (lf 9482770504547611443392) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107957927) (lf 10201735192) (lf 101717107957927) (lf 101717107957927)) (lf 14027399365) (lf 140202833862863)) (node (node (lf 8264866511433774596240) (lf 3424553) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414164371881812010) (lf 100067638165556) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62128917192777) (lf 15369789637)))) (node (node (node (node (lf 1089541) (lf 2039977) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 3391803) (lf 55528088969251) (lf 55528088969251)) (node (lf 1548349) (lf 123157516910646) (lf 1548349) (lf 1548349)) (lf 14430134419)) (node (node (lf 1712273) (lf 16040943823) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 3309933) (lf 129204227498147) (lf 129204227498147)) (node (lf 140200551866551) (lf 125359358771296) (lf 140200551866551) (lf 140200551866551)) (lf 53332287234073)) (node (node (lf 48929945329673) (lf 70927023841401) (lf 48929945329673) (lf 48929945329673)) (node (lf 106114751766697) (lf 16107217008) (lf 106114751766697) (lf 106114751766697)) (lf 55531042086981) (lf 68725987057741)) (node (node (lf 14832345237) (lf 3178765) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558553) (lf 15033573472) (lf 35737953558553) (lf 35737953558553)) (lf 1053962173398221003) (lf 53332555800609))) (node (node (node (lf 1368199) (lf 7181262891) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 3342661) (lf 125906229502117) (lf 125906229502117)) (node (lf 95509714816837451367415836) (lf 136351925076026) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 121510330785989)) (node (node (lf 1220629) (lf 17248952529) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 3449251) (lf 4094042157) (lf 4094042157)) (node (lf 96718788228421268288241712) (lf 138554572243056) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 136903762026697)) (node (node (lf 119309428007061) (lf 70926621089889) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824099) (lf 12214919222) (lf 12550824099) (lf 12550824099)) (lf 1630279) (lf 139103322218709)) (node (node (lf 12819112095) (lf 3162391) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974313) (lf 102264782405656) (lf 101717107974313) (lf 101717107974313)) (lf 14832738501) (lf 123710025113761))) (node (node (node (lf 1679505) (lf 7181475917) (lf 1679505) (lf 1679505)) (node (lf 12282306727) (lf 3375445) (lf 12282306727) (lf 12282306727)) (node (lf 139100905971869) (lf 119860189937736) (lf 139100905971869) (lf 139100905971869)) (lf 119311441748167)) (node (node (lf 99516339658901) (lf 8658034745) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 3441023) (lf 7449485359) (lf 7449485359)) (lf 106115557105825) (lf 1558297154291458122)) (node (node (lf 10404368998033204142098) (lf 141304224751809) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101716973625493) (lf 15301927012) (lf 101716973625493) (lf 101716973625493)) (lf 1646665) (lf 53332690034719)) (node (node (lf 53330676293657) (lf 3277089) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184537) (lf 105564391079976) (lf 136902151184537) (lf 136902151184537)) (lf 14966972619) (lf 1876195))) (node (node (node (lf 1695889) (lf 69826572574799) (lf 1695889) (lf 1695889)) (node (lf 11342766217) (lf 3318163) (lf 11342766217) (lf 11342766217)) (node (lf 69823350956063) (lf 139652204838996) (lf 69823350956063) (lf 69823350956063)) (lf 48934106603593)) (node (node (lf 100615985504407) (lf 2089087) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 12483338298) (lf 16040583343) (lf 16040583343)) (lf 14161584323) (lf 999920078253867162)) (node (node (lf 4093878299) (lf 3195139) (lf 4093878299) (lf 4093878299)) (node (lf 101717107859607) (lf 12080783412) (lf 101717107859607) (lf 101717107859607)) (lf 58829979623499) (lf 122610245099679)) (node (node (lf 2617548835) (lf 3162411) (lf 2617548835) (lf 2617548835)) (node (lf 1414164371814563866) (lf 116560312827956) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132506252353743) (lf 1859783))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15235342503) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3211569) (lf 11476967587) (lf 11476967587)) (node (lf 103916399648923) (lf 128654940913716) (lf 103916399648923) (lf 103916399648923)) (lf 8265082710607389065360)) (node (node (lf 1695903) (lf 13503584176538449985582) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 3490145) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691405495) (lf 131955757547606) (lf 106115691405495) (lf 106115691405495)) (lf 53332287348761)) (node (node (lf 118209782145171) (lf 14093889002892771967038) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 14228168788) (lf 62126769446959) (lf 62126769446959)) (lf 14161633475) (lf 53332555817045)) (node (node (lf 4093878293) (lf 3326211) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552530086) (lf 12885426193) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410416455883) (lf 9371954918371161194702))) (node (node (node (lf 1122437) (lf 16711983305) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 3350935) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504365) (lf 138550679928886) (lf 33539064504365) (lf 33539064504365)) (lf 51133264076869)) (node (node (lf 1234000593027235859) (lf 17114718383) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129205167022243) (lf 3375473) (lf 129205167022243) (lf 129205167022243)) (node (lf 7084410014100092207262) (lf 139653010145376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136903762043093)) (node (node (lf 84628054252200188107210760) (lf 70927023808609) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855234388183685070992) (lf 17046741118) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 117111747289283) (lf 105181121517887267174711324)) (node (node (lf 4228128799) (lf 3326221) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542185) (lf 16107044881) (lf 35737953542185) (lf 35737953542185)) (lf 5436448837) (lf 106390194929471084095537184))) (node (node (node (lf 79791760533807327459983364) (lf 129207851638955) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 3408201) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 117660629778496) (lf 103916399665325) (lf 103916399665325)) (lf 119311307415701)) (node (node (lf 46731190542357) (lf 1859763) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 3219847) (lf 11879686315) (lf 11879686315)) (lf 106115691421881) (lf 136904298930329)) (node (node (lf 7969822186296669536392) (lf 141304359002353) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608667668) (lf 13422362631) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12027664488512300269574) (lf 139103053717661)) (node (node (lf 12819095703) (lf 3408153) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184567) (lf 119856968712216) (lf 136902151184567) (lf 136902151184567)) (lf 6376005711) (lf 141302345474209))) (node (node (node (lf 1679517) (lf 8389533773) (lf 1679517) (lf 1679517)) (node (lf 6715398561535624495238) (lf 3539285) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9298010295745849426076) (lf 136352864600136) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122609976631495)) (node (node (lf 7822122132367603810436) (lf 16711884985) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 1106053) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595545760) (lf 122610379350227)) (node (node (lf 120409073885339) (lf 141303956250817) (lf 120409073885339) (lf 120409073885339)) (node (lf 828761849185206420) (lf 16643981319) (lf 828761849185206420) (lf 828761849185206420)) (lf 12101460473106039095304) (lf 123710025195735)) (node (node (lf 123705863954585) (lf 3309861) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405433495704) (lf 123156577386536) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8781650092566125297862) (lf 1859779)))) (node (node (node (node (lf 1204359) (lf 2040037) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 3424565) (lf 12013854883) (lf 12013854883)) (node (lf 105015911211163) (lf 139650057355316) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176)) (node (node (lf 139273) (lf 132507192090799) (lf 139273) (lf 139273)) (node (lf 58827026554915) (lf 3391845) (lf 58827026554915) (lf 58827026554915)) (node (lf 106115691372719) (lf 123159932829786) (lf 106115691372719) (lf 106115691372719)) (lf 53332287332425)) (node (node (lf 7896026202252887867526) (lf 140203773386943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 91882494582086001678942224) (lf 14630821978) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 46734143692867) (lf 51133398294605)) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (node (lf 855784546461073558) (lf 14227767313) (lf 855784546461073558) (lf 855784546461073558)) (lf 129207314784459) (lf 9371954918370892693662))) (node (node (node (lf 1105927) (lf 16712081577) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 3473729) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860061) (lf 116560715481146) (lf 68723570860061) (lf 68723570860061)) (lf 12544200349672429617172)) (node (node (lf 14161191059) (lf 7584211025) (lf 14161191059) (lf 14161191059)) (node (lf 1053944578930204834) (lf 3482023) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9371810785588483047582) (lf 138553766936676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709622509721)) (node (node (lf 101715094462613) (lf 70927023611969) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282405043) (lf 10200743943) (lf 12282405043) (lf 12282405043)) (lf 125908377215173) (lf 123709890977949)) (node (node (lf 6375596059) (lf 3260687) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119913) (lf 16912449553) (lf 66524279119913) (lf 66524279119913)) (lf 630853) (lf 123710025212121))) (node (node (node (lf 7379454313395251101828) (lf 129207784521898) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10846928735012546469894) (lf 3539273) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 139100906021021) (lf 128655746220096) (lf 139100906021021) (lf 139100906021021)) (lf 990910679573217428)) (node (node (lf 83418980732527781374738436) (lf 991319) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 3441021) (lf 12685025453) (lf 12685025453)) (lf 106115691389089) (lf 9150593986187843240088)) (node (node (lf 50029859676187) (lf 141304358969569) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674136010772) (lf 14362001415) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 13893181639) (lf 9298167940976811278492)) (node (node (lf 1318945) (lf 3522841) (lf 1318945) (lf 1318945)) (node (lf 106115288703129) (lf 131951596797976) (lf 106115288703129) (lf 106115288703129)) (lf 7449862223) (lf 141302345375905))) (node (node (node (lf 385041) (lf 13429734147099646853164) (lf 385041) (lf 385041)) (node (lf 31339370061833) (lf 3359067) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356244527) (lf 119860995244116) (lf 35738356244527) (lf 35738356244527)) (lf 999917878962176198)) (node (node (lf 1237015) (lf 1711438235534327868) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 10201636888) (lf 12819243183) (lf 12819243183)) (lf 1597507) (lf 121510733439131)) (node (node (lf 120409073868947) (lf 9482770506747171700928) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 17046683655) (lf 34638307581975) (lf 34638307581975)) (lf 14027399367) (lf 123710025162959)) (node (node (lf 123708011454621) (lf 3309863) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399003) (lf 136350717116456) (lf 34638710399003) (lf 34638710399003)) (lf 53331750395977) (lf 1876069)))) (node (node (node (node (lf 1597587) (lf 1974473) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3408183) (lf 1351717) (lf 1351717)) (node (lf 855787295844155546) (lf 116560447045686) (lf 855787295844155546) (lf 855787295844155546)) (lf 14295916691)) (node (node (lf 1187977) (lf 140203907735759) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 3539301) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117023) (lf 136354072559706) (lf 140200686117023) (lf 140200686117023)) (lf 48933972287513)) (node (node (lf 18143619768341) (lf 1153061708313116862) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 15704342533) (lf 132503030849709) (lf 132503030849709)) (lf 46734412161093) (lf 53332555767885)) (node (node (lf 12684894365) (lf 3178761) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813337) (lf 14630469649) (lf 31339772813337) (lf 31339772813337)) (lf 129207314768067) (lf 53332690051105))) (node (node (node (lf 581639) (lf 1925227) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 3424579) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311917) (lf 125356808634426) (lf 68723839311917) (lf 68723839311917)) (lf 12544200349672429617172)) (node (node (lf 12013756563) (lf 17248952559) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 3375481) (lf 3020251173) (lf 3020251173)) (node (lf 70922862567457) (lf 138554169589866) (lf 70922862567457) (lf 70922862567457)) (lf 123709622493385)) (node (node (lf 119309428007063) (lf 70926889525345) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550856883) (lf 12080021511) (lf 12550856883) (lf 12550856883)) (lf 8412670170696942895236) (lf 139103053766861)) (node (node (lf 86441664369572614550798358) (lf 3178773) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 92369177608216) (lf 66524816023577) (lf 66524816023577)) (lf 14832738507) (lf 123710025179345))) (node (node (node (lf 9887797121271134814212) (lf 7584178253) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11342766243) (lf 3539279) (lf 11342766243) (lf 11342766243)) (node (lf 139101174472877) (lf 139650862661696) (lf 139101174472877) (lf 139101174472877)) (lf 1761367)) (node (node (lf 99516339626131) (lf 712759) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 3359103) (lf 3288719403) (lf 3288719403)) (lf 106115557171377) (lf 1794139)) (node (node (lf 50031738740763) (lf 141304358772929) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995733) (lf 15033171975) (lf 103915996995733) (lf 103915996995733)) (lf 14430036163) (lf 53332690034775)) (node (node (lf 35736342732825) (lf 3522847) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614280857) (lf 98967321215016) (lf 136901614280857) (lf 136901614280857)) (lf 14966989007) (lf 9445746397716005126304))) (node (node (node (lf 9961593105864873607174) (lf 69826572574827) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920724719606218129416) (lf 3539291) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 35738356211743) (lf 131955623329876) (lf 35738356211743) (lf 35738356211743)) (lf 999917328870719638)) (node (node (lf 84023517546408279781031942) (lf 140754468700348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452267) (lf 12214255621) (lf 16040452267) (lf 16040452267)) (lf 1450199766641705027) (lf 122610245001371)) (node (node (lf 981886983818403986) (lf 9482761497348356702400) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107957911) (lf 11274616849) (lf 101717107957911) (lf 101717107957911)) (lf 14564270277) (lf 140202833862815)) (node (node (lf 8265006124671624773776) (lf 3457321) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1414164371881811994) (lf 102266661453876) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 101553901283135817486237712) (lf 15369543845)))) (node (node (node (node (lf 73733) (lf 1646761) (lf 73733) (lf 73733)) (node (lf 29140078338083) (lf 3440955) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738222026805) (lf 125356540198966) (lf 35738222026805) (lf 35738222026805)) (lf 14698569923)) (node (node (lf 1204243) (lf 16040943791) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 3342701) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866543) (lf 128657893703776) (lf 140200551866543) (lf 140200551866543)) (lf 66526963769369)) (node (node (lf 31338296188937) (lf 70927023841393) (lf 31338296188937) (lf 31338296188937)) (node (lf 132503030833321) (lf 16643981317) (lf 132503030833321) (lf 132503030833321)) (lf 97926681079912863791333380) (lf 68725987057693)) (node (node (lf 14832607389) (lf 3195149) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023607) (lf 15301640209) (lf 66524816023607) (lf 66524816023607)) (lf 1053962173263995074) (lf 53332555735073))) (node (node (node (lf 1630343) (lf 1630363545428901930) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 3211591) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187765) (lf 138550948364346) (lf 106115557187765) (lf 106115557187765)) (lf 121510330785941)) (node (node (lf 29138736029715) (lf 17248952497) (lf 29138736029715) (lf 29138736029715)) (node (lf 401453) (lf 3473785) (lf 401453) (lf 401453)) (node (lf 96718788228421268288241696) (lf 139654083887216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 119311307448473)) (node (node (lf 119309428007049) (lf 70926621089857) (lf 119309428007049) (lf 119309428007049)) (node (lf 12550824083) (lf 12482723847) (lf 12550824083) (lf 12550824083)) (lf 43435608825923) (lf 123709890928797)) (node (node (lf 14966595743) (lf 3211543) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974297) (lf 105563317338136) (lf 101717107974297) (lf 101717107974297)) (lf 990906280989769924) (lf 141302345490593))) (node (node (node (lf 1286277) (lf 7181475885) (lf 1286277) (lf 1286277)) (node (lf 100617059360931) (lf 3391829) (lf 100617059360931) (lf 100617059360931)) (node (lf 7084401006900703232156) (lf 123158724870216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311441748119)) (node (node (lf 117108525703317) (lf 1693423836756377656) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 3506559) (lf 4228243499) (lf 4228243499)) (lf 141300197728417) (lf 1558297154291458074)) (node (node (lf 102815008792731) (lf 141304224686305) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 15704342535) (lf 103915996881045) (lf 103915996881045)) (lf 48933703852101) (lf 69825498701911)) (node (node (lf 87045020344130017658339344) (lf 3391779) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614182553) (lf 109962437656616) (lf 136901614182553) (lf 136901614182553)) (lf 16040714443) (lf 15772459235))) (node (node (node (lf 1302663) (lf 69826572574767) (lf 1302663) (lf 1302663)) (node (lf 11879653541) (lf 3375457) (lf 11879653541) (lf 11879653541)) (node (lf 69823216705591) (lf 119861129461846) (lf 69823216705591) (lf 69823216705591)) (lf 66526426882133)) (node (node (lf 118208171548823) (lf 8658083951) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 12885991488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15235326147) (lf 999920078253801626)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (node (lf 105015642841255) (lf 12214255633) (lf 105015642841255) (lf 105015642841255)) (lf 58829979639883) (lf 140202699612367)) (node (node (lf 2885984291) (lf 3195179) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559987) (lf 117659824472116) (lf 105016045559987) (lf 105016045559987)) (lf 123709085556937) (lf 1859751))))) (node (node (node (node (node (lf 1204357) (lf 16040648871) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 3309873) (lf 12013838499) (lf 12013838499)) (node (lf 103916399583387) (lf 131953475846196) (lf 103916399583387) (lf 103916399583387)) (lf 8855378520966094717072)) (node (node (lf 1695919) (lf 16175194347) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 3514795) (lf 1400875) (lf 1400875)) (node (lf 106115691405487) (lf 136353804124246) (lf 106115691405487) (lf 106115691405487)) (lf 66526426882121)) (node (node (lf 118209782210711) (lf 141304358887647) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 14362001413) (lf 35737416605737) (lf 35737416605737)) (lf 15235375299) (lf 53332555817037)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552530070) (lf 12886089792) (lf 855785096552530070) (lf 855785096552530070)) (lf 129206509478091) (lf 8265145767599913156766))) (node (node (node (lf 1220741) (lf 16711983273) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 3375425) (lf 55528894341157) (lf 55528894341157)) (node (lf 33539064504349) (lf 139650191573046) (lf 33539064504349) (lf 33539064504349)) (lf 48933972254741)) (node (node (lf 10134659219) (lf 9372026984762365821102) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 3408241) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9371810785588751548590) (lf 128658162139236) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 119311441764505)) (node (node (lf 84628054252200188107194376) (lf 70927023808577) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497320592) (lf 1187847) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 6375612447) (lf 3162383) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542169) (lf 16107315312) (lf 35737953542169) (lf 35737953542169)) (lf 6241787981) (lf 106390194929471084095471648))) (node (node (node (lf 110512261243017) (lf 130857656139978) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 3424585) (lf 1368103) (lf 1368103)) (node (lf 103916399665309) (lf 119859653066816) (lf 103916399665309) (lf 103916399665309)) (lf 121510330671253)) (node (node (lf 46732801155093) (lf 1728691) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 3375485) (lf 11611234469) (lf 11611234469)) (lf 106115691421857) (lf 136903761928345)) (node (node (lf 7969822190145161576584) (lf 141304359002337) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674337476644) (lf 13422878792) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 118210990497987) (lf 9298167940976811344076)) (node (node (lf 14966579351) (lf 3424537) (lf 14966579351) (lf 14966579351)) (node (lf 101717107875993) (lf 123155503644696) (lf 101717107875993) (lf 101717107875993)) (lf 5302214727) (lf 141302345441489))) (node (node (node (lf 1679533) (lf 8389533741) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 3359063) (lf 1384489) (lf 1384489)) (node (lf 9298023808193998979228) (lf 138551887888456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122609976631447)) (node (node (lf 7822230218758660702340) (lf 140754200232120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91277957943850287122169894) (lf 1187845) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9445602264933595480224) (lf 122610379350219)) (node (node (lf 102815008776339) (lf 141303956119745) (lf 102815008776339) (lf 102815008776339)) (node (lf 846776247694688404) (lf 16644104312) (lf 846776247694688404) (lf 846776247694688404)) (lf 12101460473106039078920) (lf 123710025195727)) (node (node (lf 123708011454623) (lf 3162407) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405299277976) (lf 125355600674856) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1712209) (lf 1859747)))) (node (node (node (node (lf 1335431) (lf 1876169) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 3473717) (lf 12013887651) (lf 12013887651)) (node (lf 102816351084699) (lf 102266795671606) (lf 102816351084699) (lf 102816351084699)) (lf 14430150867)) (node (node (lf 270353) (lf 17114734831) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 3424613) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691372703) (lf 125358956118106) (lf 106115691372703) (lf 106115691372703)) (lf 66526963769429)) (node (node (lf 7896026205551489900678) (lf 140754603065566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494649641645491191824) (lf 15033475168) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 55530236715075) (lf 68725718605909)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 14228267092) (lf 1515577) (lf 1515577)) (lf 120410416439491) (lf 9371950412022486253726))) (node (node (node (lf 73735) (lf 16174882985) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 3506497) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221977645) (lf 117660227125306) (lf 35738221977645) (lf 35738221977645)) (lf 1531274456747122708)) (node (node (lf 10403111059) (lf 7584210993) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 3506545) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9371806279240076607646) (lf 139653278580836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 136903762043081)) (node (node (lf 119307280507029) (lf 70926889590897) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 10201653272) (lf 12550840499) (lf 12550840499)) (lf 125908377247941) (lf 121510733455565)) (node (node (lf 4228112407) (lf 3293455) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119897) (lf 16912621692) (lf 66524279119897) (lf 66524279119897)) (lf 761933) (lf 123710025212113))) (node (node (node (lf 237585) (lf 1071985919098699946) (lf 237585) (lf 237585)) (node (lf 10846928735012479320070) (lf 3162443) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557138605) (lf 131954281152576) (lf 106115557138605) (lf 106115557138605)) (lf 972894631594852500)) (node (node (lf 83418980840616371454885892) (lf 991287) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 3473789) (lf 12684992677) (lf 12684992677)) (lf 141300197744825) (lf 9150562459341049888920)) (node (node (lf 32437539397651) (lf 141304358969537) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447603) (lf 14362402902) (lf 103916265447603) (lf 103916265447603)) (lf 14430052551) (lf 9298154428528259072156)) (node (node (lf 35736342749209) (lf 3162395) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184565) (lf 136349643374616) (lf 136902151184565) (lf 136902151184565)) (lf 100949364644900102929465414) (lf 9445746397716005191888))) (node (node (node (lf 647185) (lf 13429788190295175299116) (lf 647185) (lf 647185)) (node (lf 10920724719606218145828) (lf 3391835) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35738356244511) (lf 123159530176596) (lf 35738356244511) (lf 35738356244511)) (lf 999917878962176150)) (node (node (lf 47832447000599) (lf 141304224522429) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 11275378728) (lf 16040468655) (lf 16040468655)) (lf 4765294659) (lf 121510733373595)) (node (node (lf 837756402579759250) (lf 9482770506747171569856) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835849238) (lf 17046757502) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14564270279) (lf 140202833862871)) (node (node (lf 123708011454617) (lf 3375401) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064422427) (lf 138549740404776) (lf 33539064422427) (lf 33539064422427)) (lf 62127843418185) (lf 6778560549)))) (node (node (node (node (lf 1597603) (lf 1974441) (lf 1597603) (lf 1597603)) (node (lf 24741763391523) (lf 3424567) (lf 24741763391523) (lf 24741763391523)) (node (lf 846779546229620890) (lf 117659958689846) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698602707)) (node (node (lf 1319057) (lf 140203907735727) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 3391851) (lf 129204361732267) (lf 129204361732267)) (node (lf 105015911309487) (lf 138553095848026) (lf 105015911309487) (lf 105015911309487)) (lf 66526426865689)) (node (node (lf 18143619751945) (lf 140203706269886) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 15704563818) (lf 106114751783081) (lf 106114751783081)) (lf 55530505183301) (lf 68725987057749)) (node (node (lf 14832378013) (lf 3211529) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136309) (lf 14630920282) (lf 66524279136309) (lf 66524279136309)) (lf 981897982156300482) (lf 70925010329681))) (node (node (node (lf 1122439) (lf 7449960523) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 3178821) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311901) (lf 128655343566906) (lf 68723839311901) (lf 68723839311901)) (lf 121510599237843)) (node (node (lf 14161240211) (lf 16175194321) (lf 14161240211) (lf 14161240211)) (node (lf 368683) (lf 3408249) (lf 368683) (lf 368683)) (node (lf 70922862469153) (lf 139653681234026) (lf 70922862469153) (lf 70922862469153)) (lf 136904298930389)) (node (node (lf 101715631349909) (lf 70926889525313) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388643) (lf 12080701492) (lf 12282388643) (lf 12282388643)) (lf 8412670172895966150788) (lf 139103053766813)) (node (node (lf 10805829787) (lf 3227925) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 98966247473176) (lf 66524279021593) (lf 66524279021593)) (lf 14027432133) (lf 141302345490649))) (node (node (node (lf 1286289) (lf 7584178221) (lf 1286289) (lf 1286289)) (node (lf 100617059377319) (lf 3211601) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472861) (lf 116561655005256) (lf 139101174472861) (lf 139101174472861)) (lf 12617996333166656798742)) (node (node (lf 117108525670547) (lf 2039929) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 3383707) (lf 3288719399) (lf 3288719399)) (lf 106115557171361) (lf 52233044189211)) (node (node (lf 50031738707987) (lf 141304224751857) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447589) (lf 15033491552) (lf 103916265447589) (lf 103916265447589)) (lf 14430101703) (lf 53332690034767)) (node (node (lf 53328528777241) (lf 3178785) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288604825) (lf 100066832859176) (lf 106115288604825) (lf 106115288604825)) (lf 16040730831) (lf 9445746397715736690848))) (node (node (node (lf 1302673) (lf 62129856929871) (lf 1302673) (lf 1302673)) (node (lf 11342766245) (lf 3277149) (lf 11342766245) (lf 11342766245)) (node (lf 69823350956087) (lf 136353669906516) (lf 69823350956087) (lf 69823350956087)) (lf 1777753)) (node (node (lf 100615582834835) (lf 16980345020) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 12214902838) (lf 12819226791) (lf 12819226791)) (lf 13356277955) (lf 120410684874907)) (node (node (lf 1286173) (lf 3162371) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 11275477032) (lf 105015777091751) (lf 105015777091751)) (lf 7969930299079227113608) (lf 122610245099727)) (node (node (lf 8265006124671624741008) (lf 3506473) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11584834534455803985946) (lf 105565196386356) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 101553901350691461298487312) (lf 125909249589412)))) (node (node (node (node (lf 172037) (lf 16712081637) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 3506491) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738222026797) (lf 128655075131446) (lf 35738222026797) (lf 35738222026797)) (lf 14698569875)) (node (node (lf 1543675923) (lf 140203773485263) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 3162479) (lf 102816082649251) (lf 102816082649251)) (node (lf 140200551866527) (lf 131956428636256) (lf 140200551866527) (lf 140200551866527)) (lf 66526426767385)) (node (node (lf 84628054144109948558278664) (lf 70927023841377) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607917) (lf 16644087928) (lf 132504104607917) (lf 132504104607917)) (lf 97926681115943859833552900) (lf 68725718556749)) (node (node (lf 1302559) (lf 3244301) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 15302008932) (lf 31339772715033) (lf 31339772715033)) (lf 1053962173398212802) (lf 70925010214945))) (node (node (node (lf 1122313) (lf 131407411962059) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 3227975) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 139650460008506) (lf 106115557187757) (lf 106115557187757)) (lf 117112149942421)) (node (node (lf 46730922074131) (lf 16174948529) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 3506553) (lf 4094009381) (lf 4094009381)) (node (lf 96718788228421268288176160) (lf 138555109113976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 136903762026649)) (node (node (lf 6789122479188201341064) (lf 70926620958785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6863008549520194945170) (lf 12483354682) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 47833655337027) (lf 139103322218701)) (node (node (lf 10671579287) (lf 3227927) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 109961363914776) (lf 136901614297269) (lf 136901614297269)) (lf 1695823) (lf 141302345474265))) (node (node (node (lf 1417349) (lf 8389533797) (lf 1417349) (lf 1417349)) (node (lf 11745419427) (lf 3424597) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808194401697964) (lf 125357748158536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122610110881991)) (node (node (lf 117110136316053) (lf 17249018073) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 3539327) (lf 7449468971) (lf 7449468971)) (lf 141300197630113) (lf 12765570287955624935450)) (node (node (lf 120407194837147) (lf 141304224686273) (lf 120407194837147) (lf 120407194837147)) (node (lf 6936804533563976614036) (lf 15704580202) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 44535120437257) (lf 69825498701903)) (node (node (lf 87046200935750735069642768) (lf 3424547) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7084382990303170461848) (lf 116559507521576) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14966972615) (lf 15369789635))) (node (node (node (lf 1433735) (lf 69826438324303) (lf 1433735) (lf 1433735)) (node (lf 12416524453) (lf 3408225) (lf 12416524453) (lf 12416524453)) (node (lf 69823216705583) (lf 123159664394326) (lf 69823216705583) (lf 69823216705583)) (lf 48934106603545)) (node (node (lf 118209782161559) (lf 8523735135) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 13422362629) (lf 1450033) (lf 1450033)) (lf 13624729795) (lf 990912328639266970)) (node (node (lf 2214830101) (lf 3227907) (lf 2214830101) (lf 2214830101)) (node (lf 105015642841239) (lf 12215001142) (lf 105015642841239) (lf 105015642841239)) (lf 58829979607107) (lf 140202699612319)) (node (node (lf 2886000675) (lf 3309867) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559979) (lf 119858847760436) (lf 105016045559979) (lf 105016045559979)) (lf 132505178579145) (lf 1958087))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc419980189d6b19dc7588b9b0d522e2c759c5190c613ac61db81db127e237455c8abf1316263c51589cb098609ac0934eaf80ae2bac1b0836906660392756c35511ed3aae5d188511d53204c5d34ea7926e2e9a752c8d516fd3a8e5938ae7011602fc0628cf49d43250c4784e9f8e6223c274ec81b17553a167428ba29d37075406181209d3300144f4897b958a25ea74bc1d9133b267403a4e95857e0ae42614e9383a611d42604e9190b22eba747c0c306913a3620e84bc9d170ea420e83469d132e7c743ce7717453a1640b8e769d07096c1c64e81911e230273fc99b00a939f61128d349cf7124473cc8cf16fd39de4288ba69ceb1a8c7324e7391da39c6566898b141a0d22737c25b1c91396e72d8ba29cdb031c3174e6b919a2eaa67cc97919f139a63b78e6791962eca732c8cd1725398e55f8d6f0c5d398624884e89cbf10cc49988ec9cbb031c1a44e5b90b22e7a6d1c6171b45396646485051c8a1bac478428b85160a4436e86db02a6055c2bf857b19e9395e495847112093956063822507560d2a527cac3149d118627c85b30a6d117e230806308bd394e101837b06c9394630886fa9c9f257c6cac8f31b2a35ca726c0b1021135ce22b8d729c97185c307874e9c930f041c24e479c8e1cfc4784e4791e223cc3a08d729c8b34bc2cb4e43921e244c24a8d249c8316ec2984e3f99361aac6404e3d9c7a31743558c589c7b1abc3608c7e9c7716ec29b4e39812e026c5c98b9b0d561f5a71bcba712522eca71ac45711e938ce47888f308aa33fa718c3ab0082049a717c6170e021be433a80af0e6e05ba67fc73719fd38b62498897122938ae24889129c53114c1b14d8d8d4e3632713c76d0f9d389619084e29c47094c1c44a49955a2922710c76d0a9619ca70fc2610711387629d88089c3719d440288c89c33357455b4e17883623ca70ac8891a452a46548898d141e0d2a534cabb14d1299e56b8a669c270f544734e11861609d2707c7dd119138364c48a5d0c61382e39d88f08c6b008c00f86349c130cbc21e836093630db4260498780ea261c4d84e0788520fd2702c5f30f51373e30b8dce9c070e3c4734ddb9bb618b2700ca5d159629fa6ffc54f0ce137f60b684189bf72b0413889f9932227e26fccabb13e537de0e48df585ee12aa6f9cce111d937c66b48d349bdf01a429787f69bdb12446c44ce199c228326f5cce114bd36f62428dbc9bd30cd424d84129bcf1fc454689f09bcb1e046d94de38852354a6f0c25b1ae1377e6ac8a7c9bbb0bdc0444ddb94be1eac6ecc98b1501375e1df88e69bab37445144dd3879e239a6e8cacb1415373e3b2866e951b2b2c5464dcd957e36de54389ca93eb27d46db84c09b97153c3394dc993162ae24e7cac3139d371e197841293a32b144e84dc5866a110c2094d479a8e159a6e1c335070e13642094dc188a60ee42724dbf8892104a6dec335070d36ee1ae87f69b7327d425d8db7931a28b26dac8af097536ce451890e9b6325744784daf8a5e01a26d6c32d077e0e1a6d5c42311d936a64c689f49b4f1cec6d2c94711e1368e3bb85930e01368622188f29b3f14943244d9d929223ca31ac7170c69366e1e0838a9b33223c4884d978aaa19d26cac74311e1364e55b8d9195962b226c7c6a511cd363630786709b171d4c3374d89865a0ee41c34d8787823616248838a9b07183c350876f0cdd36063bd86749aff11244794d7d8d4219ba6bcc6111af135ee4ad88f29af31c9c37d4a139322284a6bbc44d11ed35d6447890e9ae711540344d71865a0eec1c44d6f931e298a6b6c95b11cd35ae4ac88e69ad318c46b3ca91155a29826b2c34b1ac7298c6b0ca871421357e5228d5d959629726adcd0d141d356656b8ad49aaf2ae455d8aa89aab1de433a4d538e1223b26a8c3391a9b0cdc00c49eb956627aa50ccd4d15e1264e4c98a189a9f25244784d4d8042007c1a54d4b878a239a6a4c54f1a85351e4fb8a4b931e292a51fcab3147d35161dc8d409a87183c35186709a2f345c5054d4188a613aa69fc32d077e0e2269ec9491a77114c4794d3988520d1a69bc5bb00d134d628c87f09a6706743a685b5109934c64a686c511cd34be2da88f09a5b183c352866e9a57293c5618a369a4b17846924d29914a17840444d27854a213a692c2fb0111348e4a5890e9a431f9c00c4d1f918e101437d4d1d852a105268dc7e11191346644a8945121d345e5658ab69a2b02ec3174d13893e1e0c48b4d0b9336342a688c19d0825343e0b686fa9a1b26345484d0b90c60152684c6770cda3312683c841122134163f188c89a07262452e862e99e700141138cf29a03187c30e801899ff1cd40344cfd86760cf400c49a9842a084a4cec9a912fb01544be899c99f7214464e4cf992ee001267bc7e90b2a213267ac00519e701544bb8ac3133533c62c9877d0df133be197843d082533b62a7866c99d7146462e4ce98b1e1422673c00500ea25ec56289a899cb26a403a4ce3829602ec05c4ce193162b3266fc4fd09f2211a66ec0ff0ce1336e402838c99b308543fb4cd78a521fda66ac22d06c9334e06f864e99a30ea46084ccf982233361d98bd69997332c63f869918b1332e341868718b933266638c1107522fca663c397073a2fda662ccc5198e31ac3418c6e998f1a3c33e8c7e998b31dc64386791941) (ReplayFast.packedGroup 6 0x37c1f24f1580ae016c3b787790e9a2514740c09b01323a02787c50b0c9d263e02d8aeb069e0d64464864f09fa14ca3c7c05b00ae1e3c4c7876f0ef21d224c7cbb3131e3c3c5d34f1390821062788c6b31c253c3e4658ea2931f263c5cd8bb3171e1d4c3818f0f171620647624f0f92521a347818a7f131229744658bab1e1b18ac28c8ef29e17234c5d94f098d223c1e0ed87a49e0b031c1a54f038d1a3bfe2f987a0931f2ecc4c78b8f0f5a1ec47338eff17553c061e58b72942f2aec50b4eff91ce20645c5881b16ee20345cf88f308360e3c77e8b7b1bae260277ec225068e356c69a46278696189c3f84efb81fe0f0c0a34ef98fc6211a77bc0ff16e53aae07f81469a8b026404b8d44931f1e3c02d80570ea21d943a7478f97263b5402d80570f1e1d443b4874e8f1f01dc03d898f0f0e1b9c5c9878f1cd62e4c75583371d493aae4a1880d173e3aac44c88c500f20164488884f08120a9a3c7c78f119239945d58d050fb63bd67558b9e9a432cac57587e51a41263e5c987ad131d3b9e04b8095071e0ed40a38b72931f263c7354dd99bb22ae24c7c07b00ee016c02b898f0f621e344a18750931f239c5c98b8f0e06263c5b983cb1d49263e7738b7b0cfe031c3178a63131e284446a8b7f07922ddc72a8ef3901a2e7a778c22506893bbe40c880d10262e2c5cf8ba71ddb01041128e109dd708943f84ee9861609ca771c62f1dc3298c4c78a111c2e0d2276fc097012a01dc595810b02220ef40a4478f80f601dc02d80570dca1d3c3c78749128e23cc372805b00ae1d243d6874f00ee01ec3c78947171e2e4c3818edf16e63b8c20d8ee116f63b9e46688d517560efc5bf4ee18cfe031c3178d631dc13b9603b8057016e05c2771c8e71cd53b861c783489dbf2e4c04b809500ee2cac7708edf028205240598111079639aa770cb931c2639aa76fc05715d602b40744e5980f601e402c8911121e23cc4788edf07fe0a9c10782111cb2211a76fc07b00b6212c42486e70a0e165a76ec88911813b6e38187d49db31da43ea4ed78a3218aa76ac8d117653b4e30f816e9d0b0f241c441af835e19dc05d8e8516e63b445c78ed50d8e3b4a76ac1af1d0a2dcc7688b8f017619dc7358b930d623b4e5c585191be13b4635f86a71d9f39945d54ecd883623da765c1d10f513b2613088089d8f1cac47a4ec183b63812742ce85174621644288baf174e3af45d98ec112ae3b164658baa9d8716643804ec19d0a2e8c42c88f3175d3af64a288f29d0b02ec5d186771d562eac42c8851175e2e9c75e835d1d0a2adc4c48a5d11962ecc75f87030c8618bc5c74ebf928a23c275ecba310b22ebc7558bab0836044c05d81af0cee015c5758b7b01d60ebc32183451416262455b88dd123223c2742c4531d0a2e1a75ccadf097a26464c88a309d6f166437f4e7790362dda0d7cba3035e39da75ac3bf065a0d820d7c1af1d47204c5d54e91976626064698b7e835f19dc0d78989156e26045c382151d0b232c4668bb317263a1446e899b919e2dfc1c783b313362dda742c93d127e2e9c5cd888f0ede272e48c890e9337026404a825b0509260610a8099012e23345c9898116ee08945bd88cb119e2ecc5bf84911bda0ee427480ff12322dcc1db88dc9303026404a88cf16fe096c1e0828484d309a425d41af9d562eac46681ae92f313a448688c0835f3a145bb8eab175608945bd8b931d4606bc4bbc3bd1cf106be5d18e91042a3a145bb82250446086c7558b931d4606bc5c78b7b14ba2e8c33b805715d6260405d835901ca02744bb8b9b0d522e2c28c88510c562e9c381895d11f125de42d8b2715ce022c4e58513000a25dc4bc899b00aa3ac638c862e939718ac38188f693033aac7428b77042a08945c98ea3035e2e3c5bd8a5d139626045cd49cb974619dc04d8099012e01e403b86a917161464428862b174e1c0c4ae87d511ee2304330876f069e114c22484ab07ca20041c6498197463aac5d58e8516ee0854112822317263a8c0d78b8f10b62dcc1c78b7b0cee2c9c573808b1d6a2ae455f898b131e28ac4e5898111ee106c2298eb108922e1c1f280bf018a2e0c0ed893f06d6015425e84c3133611bc1358979024a26ec07a49818cee3a145bb822516f63aac5d58ea31d6a085475c41af96e62e4c5bb8bab16f619dc31186a30d422e2c5cd8eb515722afc4c5898f14562a044e581af07ca2e8c4c08eb70c8621645d78851174e257c47c4eb79d6e0d9a75dc7030a1619424c0c4531d2106be020838f16f62c9c573808b06d60ee41968b8703b624fc09381250176027c1b3841b097a130c0d7830101ea26ec4df8979130226d44d580cf00ea061c2f487aa9d6b0e3c46e893f119e3ad275cc70316e60e3c5d58ab9131628ac5408eb706ce106c229844911de2e1c5c181db127e12f43d2846908e21d4c4898bb29d6f0cb473c4eb5970e0ee45bf4ea397463a447558bab14ba19dc7518b730d621a9c5c58b8f0a323ad405d86309d6b025c04a813f01fe39e2751ce8516ee3aac5d5822516f6297410a867717460edc75186a117363ad420d845308923ac45c38b830176076c49f836511ba0cb455c8b7f131611ac51584bc9d6b0da432188f69d63106c2298eb1170d3a8e089822516f6086c1118215171e3abc20d8453170e216c75a8b2b15d602ec751836509da)) (q (ReplayFast.packedGroup 6 0x31c3178f4114ba2e1c565893d156e23726a2c6ad16e635143508b8f0cee23cc20d8f5716f6031c6b0c62f14c7298c6b083489eaf23cc5d384690d5a2dcc6a2867708a62e1c49e88dd15722aec5158f569ec32eac31b88cb121e2eca7aece750f7e18dc7ae8b9f1daa243c7afc88f11323a1a6a0c099012e0f3c6a04f5d919a3d6e4068baa9eb3004c00b86209eaf223c44c8ba71e522e7c4088b7706163bd670b84ba935726ac03a4d45876a0e8c1d78b8716fe35145bd4ed1911e124448a4e75972e015c02d87490e9a3b4431b8e7517561a945c98ed51286243c44c8eef901a3bd273acb9b0c6e232c5d98e75127e3d0a73ac8cb17662dcc5cd86370e063d545d38e750cee2ae47778abb17262a043518b8b0be61eac0ed8f429eab232c5d986371e9f25146ba4eef95722aec540875511aa1e945bf81db1ddd39d673a88d70cee1b4479b88dc9e97257c4604f4991a22e4a7a1cb871e83340473c4dd983b624fc3d28dd911b93cde79b8f1b16fe3bbe5c38d01929238aa4c6c98d12252a165438a849313263424d8b7f00b6015c4c4874d129a25e24c5c60f19d926265d7898d121226244a88ba71dde2ebc5958aeb13161bac6808d271e65262e31b8b2b15d6232467e840b0e0216547994989975e263424d8b7f09162e1c23489190c6e1c0c595805b00ae2bac5cd87510c223d044648cfd065e102c5bd870108660e4427c88ed15922b344c4898b1452283425e834903b602ec5b9864f0d7e25e27a0c98d09362dfc48486371e82348c4bc4f41975e2e9c777cf4b1e653a8e00a816d1d85263631b805b00ae26347518943129625345d78ba7122e1d343a88f330c2218dc5958aeb1e823bbc2084f4196562bac42088c91ddf39dc67e4ee78b2e211a751c98d0c6e01e403b805900ae245c751841108263b9c0b88ee500263bbc4644ee78dda05b4752cd2111913a8e5d583351cf139de46385950e02103c67b4e4b8a52341e3ff8508931b18dc595805b00b2015c57588ef175e263446288c719fa0cec197840508ce254c4aa8ba70e9a1c0427c885f173e1fdc408823c931b23bc4c6894d12a22ebc5d5805b00ae341c7258e649a0f2e9c4648d07174621443ed8b9e9a0f3d2c5d3498d91de18dc03d805b00ae1d443a68611122e2324690801502da1c0420c88430b3125e64678baa8f1f223c4ba46378e0601dc59587530f1e26345c98e7712f23a8c5d38ee717563a945c38f4116fe341c1df832d1ea22dcc31b87b112162e6c6d686851e9e042c53f80d913120d8c5648f488c6f3d045bf8d07065a3b9c5d583bf1d4a39dc3c78f43131a01ec03c807700b2015c6eb86b70c8618dc3c3836306ca1ba423188c90936244410484191ddf21041544d079e822dfc7528e771e8601dc02d805900ae2dec2338eef170637a419a849b0dd205c4772874d00261ec403c80591192104468382a89ddf3d0c5d78ea5170e10cc7a08b7f1dce2eac3c78ea3174e25e44c68b930ea61c0c6d58ac9159a26244c589f114fe28347aa8b9b0d6e1ec4473838f07960f245b98eef16ed3d5604b80951eae1e843d285f303b62e2c5b986bb1ea93d5e04b80950cee1a143408b7317163d561e58149106202ec5bb83a506913d4e1128b769ea3025c04a83d50d7e3cd27a7c097012a1e843d285f303b62e2c5b986bb07aa3cd27a6c8c5108d3d2e3ee8f309d4b26345c98e771dce2eac7a38ea49e93106c4bc8f43175e1c0c4764f47929e026404b8491078a13a27a2c42911d93b9e4c68e649dbf0e741da8ee716fe2dcc07b80df1dbd3a8e4c68b93119a3a8a7a0c98d11aa2e4a76ecedd174525e64c68b931cd624647a18baf1cee1e3c04d8099012e3d0447386b7173624e449a8b8712f22e9a7a0cf431e822eba7a1c98d0f1e01ec03b87310e761e1a7a0c98d172623545bf83c51d4f204c7538b869e7f217c5d34f3d80ee2cac09680a702113cee5698a13068d2b5656a8ad715493ce642382a89e6f025c04a838f072e0e8c5bd8b730d4e3cd606f81489e67214c5d14f2990a22e8a4c6c98d1cef39dc5d988cb1e522eaa798c85f173d3ca64098f289e5f10cc796c7a511da3cae6c88a7e9e532ebc5d3885f1de53c8604b809501fe3c561e581469cef1e3c03d80770e621cec3c5498d8f1e183c3818097012a2cac02d805715d61dbc3bc874d1e2a39dc5bf898d16e61a9c07f814101a619c4730cd210aaa35366a688c8931b39dc5bf8ba70ede2e6c3a9898d175624ec34e8f2117163c04540898b157223741c783b51cc22e1a4c6c9430d4a239c1e4898d16ed3c9e22e88f29cef233c5d5898d1ced398604c809712923982790c6a30c1e026c04a8b2b15d6153c6a48577020a148400c8d211e1f0cdc4644f01927617cc34c87a0931b250c35288e7071e2e9c3b78b9b0c1e1d4c02b8aeb103220345c58b9f0be626345c38dd307b62dec5b982250d3601047928a0b131229142b385650a1614ec3278671014e038a4c7c0bb1e1d26365c585f3173e250c473894106163c845538aab131226345058a830f4e263c0ed8f00931f2e7c13388e7071e263c5b98e1316f60894792ce17068d3c864a188b310a221cc790498f8962044c1ef898f11e53c8e07686709e4339645d14f1f9bf22a0278ec0d906cd3c6e04b8095071e0e741da8b7f16e603fc35381469e3303fc6c64f1787c2) (ReplayFast.packedGroup 6 0x263433a8989119239347a988df10263cf24c4cb930c6e046c30b898d0cea01ec02d89891a4126365c9898d1aea1f8c3ed8e88931b046c5c986170c6e232467e8b7f1c361c04798840b131a3c2a70dc63702362e4c30b88c919fa2dfc03c805915d62cac03d805b09fe166470d807b09fe016c2cc88991e15351641f8ac9175635144a1811b172618dc30b8f61121d351608d8b930c2e18dc336866f1d22041467e8ea4938f2aec4e34cfd9e82354427f8700907f2e4c5648bab0236185c31b8077165601ec02d8baf19fa19bc41f89191c7224d448f8939174e2ecc5c3890f1e8e239c44483db1cf2042267ecac917562e4c02b805b0d4a1aac3a8483f9a8a2e4c5648bab0236185c31b807900ee015c03d805b0cde20fc73880b119fa05bc19f8701002e16644c08bb31dbe22644a784a5122d3d464a788e699fb046c31b8b930c2e19b45758b2b0aaa33f2738c11b1a8a18dc5c986170cde39c407c8ea49ce3185c3378077165601ec02d81090c2e19bc46489898fc639e241fc11b1ce22b245d586371726185c3378d4500f201dc595807b00b63d440848e4d015e26045d988c91cf21c0441f8917121e253c4c484a49efb21143804e718c6e2b245d58d4516fe026c04b805700b61d443eb894d1e1535165c98ac91756046c30b86370e0635143c887270d5638e45c7866f1e42259c0828b73170e2ebc7388b7b065a3a92738c433018e0e9c7388f769a8b2e4c5648bab0236185c31b805700b61d443528d2d0cda041430b8d44948f2aec5234ac997262b24733498b8d46262a7b3cb9b0e4e2e3a799c8b5108d3c6e04d80991182221c4058e5a9c37232442388490b2a083c7b34d758236185c31b807900b22bac595807b00b615543fd88c919fa3cc43808599110e212410782a69593386c5d386371e9e2ebc6ba8b9b12622b226bace1b174e18dc4a88d749593386c5d3888f159139e600a80af1d852b2631b8e1b174e2ebc5cd805700b61d4478d8ab715962b243818917121e254c5c38dab1706126c73c4f1b919e2dfc447891709222e1c78d88dd0cee1a644c58b8a9c37046c70d8731175e3ccc733811b1c361cc439388a911ae18dc44c8edf122e39ec4ba4e1b9c3639e27b6c8450831263631b898c9e6301dc02b8e61816a05ba70dc11b171e398430b863700f6016c79886b101fe2e2c33a85551aa2386c46487010fc616626a8caeb1656354270dc0ff0c2e3d044648e1b1a421f6c1c4816d173e0e3c1e183bd078e2e0c5c38b7b16ee3d5620e8efc9e8301dc02b8335067205ba798c11b1e621cac5c78e610cee22a446b86170c6e01e403b8aeb165601ec3818b730da6153c33a81051a4223241c0832d1ea620245bd88a7075e3d027a9c6170cea041419a83371c5e165400c4f3d80f201ec464838106fe202448988a69e632e3c73086770236185c02b805b0e062ebc3a886ad16e639e479e8b7b1e623d0e3ed8ed49e7b24bc1d780c71cc7398c46e4f37802a155408486749dbf22644874ed5865a2322730ce790c6e046c30b866f020a19b46a2caeb1656398255cc3d709c11d3e0578412823718dc04d809700ae016c6a2811b0e921d3c7ae8f6d14173b145d9411b82362eac7328edf0c6e351455c8b9f0e762e6c08d8bab1daa2e9c4658bb3013202545758b2b00b6183c79b866d0cde262c2aa8b8b0a661a643278f430176029c55b8d2100322b2c4648a0b041a0cdc19882071e7a2dec1428f5306953b5608d8bab1eaa3b7a6a6c33f1191046e55c86371a9a046c5d9890f111e243c5d38b9f1463226479449f39ede28b208dcedf0e762e6c6a68ab91a8a1c0c754811b170e239c1e28980823724a45cb8759173e23cc20d89811bae239c5bd838f07960f245b98b7703b60c2c11284c3145628c455d8a3313e628345448275068a046c3d24d4d9dbe351431b894317663b546a68b929dab3b7c4a18ed49dff1a0477f4d4d95d62cac3078d2d0cda234c5bf85550ff604146a64edf95722e7c6a286370136025c02b805b175e1d343eb8f7d1e7e25a44b18b8717560ea478d8ede9efb18dc04d8d45012e015c02d874d0fae3df47bd4f879f022e7a7c2c9511e7d3e0e6e488dc9efb183c31b809b1a8a025c02b805b0e9a1f5c5d78ab9173e3df45d58f8192c63cfa7bec6370136351404b805700b61d343eb8919175e1c0c46588cf0cda19bc5d98b7f0a9e25544c480ff17162e1c5c18b730d3e3d8e6d58d939b26237255ccd4500ae016c7b1874d0e9e3df455c8bb311963d6a55cc6370c1e19bc336809b012e1f5c48c8baf0e0625344aa898917562e1c5c188cf1e3636ac5bf8acd01fe153c55d8b7317162ae47bfc69f11b93df631b809b1a8a025c02b805b1ec61d343eb8f7b97263de646688d1175625345d94f77886623b27bac2070fed3d8e4068bab1ec6351431b809b012e015c02d88cb119e23345d98b7f17263d7448b87db0e92183c7b9c66f1ee30dfc4644f6f955a2aaa7b6c9590fad3dae2f985609ed30cbc4644f639ec63d6a7b3ccfd054d3d8e7b18e669ecb38643154f639a8a016c02b8097013618dc7ae87490ffe39d47324f618ffe19b276fcedf16f53d764a387d69eaf0ccc4644e758c1e19b26a2c63700ae016c73a87910f7e3d745c98e390d422eac3a78f611cce223c3df87030c6e399c6a289129e87237449e8f429e83))) (q (q (ReplayFast.packedGroup 6 0x2bdc5594aad96422ab2550cb0f15412a1e58f8a8694f72c9453d4a73962e29ca537cb0114dd29b65798a6c94ab2bb452a4a519626294251acaef146928ce57d8a32944b2c345124ae1890a3712044caeb0111286e5758a1a94032ba45004037804a00da016cae3005927f600d89fc95af00a47f14acb85d24062026c025009901260128048809700940254045811a0112021c08d008501160178044808700bc021408995ca0222008c0110111003e0078088801b0034044401996c60062562cb4f00312b0e5a5801895772d0c00c4ab396760062556cb6b00312a865ab8018950f2d9c00c4a7b96de0062539cb5f003129be5a3801894db2cdc00c4a55965e0062528cb5b003128d6599801894672cfc00c4a2596a6006250dcb2b00312806594801880ff01fc00c407d80fa006201ec03d003100ee01d8018806f00dc00c402d805a00624fecae1003102060408018807300e400c4055944a0152002ca250009270e51289c280eb29ec03a49a1954226824c2caa11309260e550898292ff2acc4bf49e39566278a4dfcab3137d26de55989b693332acc4cc49fb958a29424f3cac513f9278656189fa93bf2b0c4f349bb958626ea27acabb09e9269655d89a4935b2b2c4d640a5959602924eecacb14dd27565658a1a939b2b5c53641b5946606d24d9ca33139926be5438a7285cf2ab417345cf94aa173a27aca3509e90b9e50082e68403278410049ad93ba08024d2c9df040106d64ea81b4814b26cc0524075935e01d24d0c9ad00e901564d28054933f267c02a498593420152002c9850009260e4c1800492ff25fc0024d278fd6349a725c7e51c95341e3f28d069e6f004479b4ea38c3e3a8a721c03d1c85407e4af8e329f8706647e14e9b874e3a6a729c3371ca539664a18e589b87126c6e14fab807a3eaa7d7c3371f5d3e661e18f989b7f0cbc6df4e2d92a638b2694c03d1a5103ce01880f2861f0244187430d81220c320eec08f03b9078604781e083bf023c0ef40cd803e0332067c01f019d08ae010822a8453008411440f5806203d2078c03101e1092e019824a849b00cc126424f8066093a2a2c0350a89150e01a85428a8300d42a0451d8046147228fc0230a3d011600e80448087007402145f7812617da2fac0930be9032e00f80ca9fc70b1c7f1501d92b6368280dc3cf1c11406604c90189a83256c6a04f218d663c82720c02b1c8138ee0158e3a9c9b00e4726460b8136182a2acc03d0ab114d60158534809b00dc026460d81361832302c09b0c09182604d86088c0f026c30340e3804e038a073c02701cd039601380e481d3009c074432581320c92191c09906450ca604c83288657026419541f1812e07c20fbc09703ed012601b8048809700dc02541f3812e07ca692c03d1a49042601c8108821700e4085410f8072043a086c0390219099601d8264822300e40884531805614c2075c02701d50c9e04c8326848b00a412241f5812e07d229bc02b0a6d14ce01585328a7300ac29c42438052090a11fc029047d09060148240847b00a411e4fd1812e3f427f2c0271fc93a462d98e9088c300ac2305019858a0c9a80bc1db074e12f280ac19d0ea2404e0338466a023164c37c500f8b262132806c5571011402e2c98846a013164c3f1889b108d401e3f18808a00b164c2f25003808e0522800c347141b2aec5064a9795962a5a7ffc18b09c93ff60e184129ff718043ea4ff9853a10427fbc5570bc9269e4d380749feb1dbc4894ff3839a1eaa7f8c5650ace13bc28f4fef8e3a10e44764fed830e0d224d1c05514f6268a7f5c70918d93fa646a8c6a95572aac5568a829f7f3efc638497b92f6001251ccab314713f9e05d83489fcb02a40c680e89fc708141214fe1841a082c2084fdf858e10427eec899122d3f6e4698c149fb30a94208474f867a1d3a7ebc5470cd93f563bc89169fa7185c4644fd1836e062c0f94fcf90a231ca7e6c3351f793f2e63a8fc118f13f262c885089f8f1f8c4244fc585e221227e1c19b11ed3f0642f8c709f7f217c63a4fbd84b60e127ddcfbb11a623546454fbb982e3ee64688c269f6f303c7dac8d5185d3ece4668fb1919e305a7d7c261071912a60e281c91a59129e2548083094d3eb65668a810e3a23b40c087a49f5712646924fa985ea0aa27d3c7450e8601a27d2c73f0e8201a27d1c4d909920e127d0c06500ce11727cfc1c909553e7633c862a9f370d941b0819901c93e6624780fb070d3e5e61b842318993e5649c8f769f27357c2b14ddd807637727c8c897093a24427c7c0270056193a7c6c68d1dad3e2e1128f898a32359a7b0c4a312253d4e17688c09e83183c352864c9e7b2d9c0444f31838a19d2785c0151ddf005c6a64ea58df61bf42828598934f2b0c4d34e9189f21662744c0270056194273cc917121e122c4ba4a9f95862a7a738ca5d175638e6466883e9c6f01d407889ad154227026b3c62b1ace1fc270dc49b071935d66af862a9a8b250c4874d21854a213267ecdeb0c55297e55d8a5e959316544234a5d901a204c5cf8ba714ba2a3e42f8bae94bb20645c5880d173e204c777883f023618dc381872b0e622e6c5c786810a3218ac52e8acb14fe2a3c4a18ede951f2e9c5d98e370eba3c0a4c6c3351191262655d8a8e907f046c31b807715d62cac5c9861715922eac41f8d450d66) (ReplayFast.packedGroup 6 0x46c64cf8a391fe146be353864ca35b1844398864ca357217c64d51a990be2f9a8d3c7f7104a14c2670cce11e8946961d58e5ca347183c308906ea34314b4327519f90be2f228cec70923373d148cccf2b0f41419e0499066a32f20348cac85f18bd44961d39124a32705140a3819303e9464602091909e2b03fc3598f14a32343dc2b2850d0a89463e19c8337157546364e68a7ca3170eac747842512f9462623890a7883a429a8b6d16d0df1461e3fb8b21109914468998510a30b187c8c1c339119146062f990f6a2e71c2c8b9517f90a232ca8bec47122f7107480b51798bbe1e2a8bbc33722eb1fac464517382a61b728b8c0410ac545be8b286fea2db070c37f516b83ba26844ed45a78f52169c3d2516984c620228b3c579108d45960c680a901c5458e4ea8a28a12700d4017909316893fb62138feca2c308641a54e8f884e3a3a215c3f3050e212215bc42b056e0fca8afc87d214145762389158a2b716c430251598846455e0ed84bca2ab2dec0068011001e29b27f5c7171fd5454e1fa8349141a28728a8c723130a29da8a7c011001a45360078a34a29702840665149801e2a1a8a0cc2322822f3a8a3c9d507e9425684a80cca28b2b448a1ca850f4942fe38d90bea2831d4c3ae90cd190d44fe07f8144a27b28446db8122a27714b43245139843233d289bc5290c9144d6064834ca26703043174511934e14446725131980a21d4603512f818a049a896c7032257106c47a497b83b62eda288ce7f0a2225ea051c0a301e91e765088db71ade283c52480c70d22010428c8ed71c621e742b35129934e33944d5897f1cfe43ac288512784160a9a6c5c0ed1b15449620e9106a24731542358c26a2431acc84c511f866e0ce453d4dff81fe37fa88ec6172236098433a877721f537fe3588dfea23709842ab90faa2330234048827485b70b6c171826ea22f269c6728e7f21d6146c31645118a2218aa88aca7f1e05444e5bf8b731e422e4a888cca910ea329a887cc4d10ea313a886c5190c59442e3598aec9c6b1cdc71a510996122bb4877c3db21dd441e0639017220b37541a451038fd60a6c4245101883a074c25e50ff884e43f60648348a1f70044006803aa1f31f743fb50f78082159a87ac851197129e602a8a790e4943ce2ed8e90a1e30b3c11e50ef8d66239a876c50b19b143ae38c871512f943a628c8a5f0c55439e0638d6521b5439638a90bea1c73c0c5e650e1901a312a86fc5f30d361e8286ec0ff0285436e3488e6ca1b316b44be50d790a22faa86ac0ff1a91434e4288c92a1a32a346e887f1131e0d2a867c0bb0c9d433630786a7219703fc33750c98bce2302863c1d1134e28da862c6a70c91430e10a8e8aa1831c1c85fc5ed0f4142f618584baa17703fc1c34425884a42e61108346a16f09d413981fb049d42d61858b28a16342c47d388f0a16732c42f98c60a1631f7447982cf05921fdc424884d0a52177472250af9c0218aa856ca1d14e20a2c1f950ab833a1d22854d0a918de19ec62e50a98cf21a0462b50a786160e9425d50a591aa3082851c6130a521422850c3031165427e240847f1339427658f8bab1b29426e35f90998796239a84bc15719e9422e35f908aa12b26dc4cf50938be61592848c093011e1ea2847cd7311e5423664d8c810eaa323a5cbcb97002200340078a24a1170f6c473508990a232ea843cc7b11a231aa842ccaf2107234464050819a5e14242dd88f0a0ff1c0c478507d83ba26144ed507b8e2a146c31550799132320a83bca5f14e141d683a83b307522f5283acbdb075a2fda839d07307420eb45f9507397aa0e5c5eb5071883a2cca837d06f20e232343b18c7ea0e31d643ae8c7ca0df32946458755193141b614b884aa0d732843848c94a0d31e043c180108a07413c2818670a0cf17c42f5899ca0cb294442c8a72a0c7307c42c8c1ca0c3070c0b8505f876e010413a505d994a1c2464c505b85ea0be4109505984be202282bc2a5109141562ed8846a0a7177c2ed8508a0a301f40408786a09f00f401c8670821f071c087504d8baa182a825c47108fa3042824c1c302dd411e65b8859195d41164698c0ea05f40bc65888591951410e041878ca08300a40138364a07f1fac3c4c33111911e163c480850f0940f6040807d0f1940ee30987e9119140e60e3810aa06f40dc81c86990d3e2f1a81ccc5d0d3a2efa81bcca1179e1a6c63250358a5615da723c5210aed2d7e7238b5ea067071c088404d812a0132818d03117ae0e6c5da503187620e645dc502f90a6217c653502d8fba2b22815c00700120cfa814c85f1955409e60e8b4717e5391e7238c7f0d162f1a812c017041e165c42750238fd21fac00c5021a0321d3432450198c9e066c3244fe3866618544644f37820a0e1a723c6830d3a2f0a6e2caa10d062b125b7ca250e122a8259fc01306662cfa5b5cf4516cf217c6014b63901215bc4194b5f9942321c3428bce96b70cfc01c803b07152d5e032816e96a700a40138368969f00f401d88089697308c543820b07092c861028b20968f089469c4b438dce211a59fc0d916770d941b182cf047d2cde299864896670e941128346965f11ac1cc84ba965716542844b2983b60ec42614b21858e08f2586c9611c8d2b9630c8f3680332c6c00c4ac596122b12561cb0515852aee57e8aba9567)) (q (ReplayFast.packedGroup 6 0x240059293155a28d4792c2251cfa2a545098f24a527002c0048007252a29bc412882b25254a569659295250649d4582805d004e00940058009000e2034589929911c24b3c58787170d1a4b0c0638aed029205140dc929f03e94b3e0058009000e4b364b1929ca5334a0c93a8b05101a2c4c94a865500160024003929908662aec88480c70d2a23ac9615299a50649d4582880d16264a540058009000e4a6494e52cba52a4a0c93a8b05118a002c0048061000e00a433b86af0d661aac5808a55161e031c38b92c325154b2648887830f02124c04452c38016002400385190c5a2994509834b044a4a845775295a52a0e3c941800b0012001c47392c315da4b1457b839107262aec5778965258f209c94952c387564b0c577882716254b160138025227d4b0e0058009000e0e9c94f8abaa52b4a0c0058009000e1acc94a8a54a58339f45805283901a2c4c94192bf90262c6a941c009000e002c941885f155944f689e834aa57b207c94c8b12a5770c2c597529587562bbc413882d25254a0e941895911e2002c0048007252a4ade40c8a6ea52b4adc3818b0925061cec582867b12b2001c0058009252a2c4c28c881b146a4ae66b3822511e60d3c57952b796124a0c39d8b05000e002c004870312b22314030802911ce1b143608a5516024a2c47386770a3218ac5308a491b52002c004800711aa2acc40d8813065a28d400c8a6d008243dc1d58225116209d295ac149028a06e40fa52b390a20062941cb0925064a02958c679255f076c73692a99c021e92953cab3065a2bca952c6790016002400385190c56204c6ae801914fe24a477f528ba34e2c4a943c2251acd4a0e58492a52506001c004800b25162ab49538943118e017403092871222178c45280890efe071c3a48f8f25522394400838aa50f001c004800b25162ab4953890d250e072446292af010e177c252837d86fa2022957c8c50016022417b92ad90124aae40c8558a54f250c6a2891305f64aac451808909464a9a955c94312260ff447952a992864a9e81988f2a50f122c248902b20664a1a952c33525114a2e8f08b130016002400392a4a3c323148f05283961e2c24463800b0012001c7448b0525062ab494592a7101a2c4a953c009000e002c1968a6d0e2e19e49518a35044a20647c48b00a54b204c94e52a38016002400392a1905a4a7294fc965253b217c00c529b95de20c45374d639ac618aa94cc00b0012001c416882b146a3bf458052978a36144c67a5295918a002c0308029234d4a4e00c929190be2c4a947c85f251b1fdc589528b96124a2646a8af6a50f0f3c5a9528591a22c22941cb091d424a064688b24a4ff256c478527d8bb61bfa934c027004a078c07d813ea06749dc02e800b0012001c815834f206649a452a527b8382129293bc009000e49da93cc74911e149de2298443067d49d646386a51f1d49a64a1902b15f62bdc0058009000e2d4c473841b08a62bf4235839b24d22354562876f161e076c3a9800b0012001c3bc86a50d5e204c5128b0516020064382894121be49ce8dd84bca4d32bdc8158b5308a6250c463800b0012001c6a2891305f612940e288d5158a1ffc33a50339286239c0138025000e34c493486b3206649c609f926f837a07d2936c8d5161149ae0fa813ea4d3351448982fb094a07140dd813ea4cf250477f52658d42478a931c3d524c3037c1b1525f88b2116c0344d3791e623c422c845b1a6d49762348412a4b719fc063925994c618c292bc4130592106292ac64f18f5494e0db87d0a4a30c2c459524f886e0754261524d837a07c2925c3bf077a2d7a924c49b0821491e5cd800f001a2a82922d22f19e7087c6795243877e0e12918c03512fa48c2920c4290e1e358291fcd630c5d0f361e68e08a47b1e0491dc8a3122d48e64a790eea46f25547fa5235837e0422919c7e50fce29ca918c5c903663392917c0bd069136be326864f033a36ba916c7f50b7948ae0078011007148a60f78148a44f009c01586529c4f17ec71352258d3e1a2464352238d6e352a910c093011a159c5c4521f83de0f0c0a4521d814e038a90dc31f1181486668b8348856b07f415a8292a42f259c6a55215859a0c92909c853196543760f790dca423055c0a980cca1bb0f0c86e520f860a12ea906c3a71cb9482e7a0864f0e7248262b5920789ee14ca902c6110e4e1932901c851190548064288c1ea3ff106c1a351fd89fe47ee2ec8558a3f31dc43b690faa3ef21445f451f5805e00cc5ac822504e147ce0498091116547c604b809b107e1f528f7d119044a2e728f6c1ef078613928f5c72b11e147a60d181e0a3bf2c343ee91e08c6f18dc8ef51e7804e00ac582873b0ca518de04b809b0c6e1f628f2c73b23c7183c3264efb83de1ab477d51e1805200ac3fb51df812e026c3eb51dd84ea09c416b830ea3b7015452c51d98dc61b6c0ab81530e1a33d289ac4272269475e4288caaa3ab1c3431551d3875a0e9462851d1883a42f28e7c6b50e4e184489d4ced8d5233b28e6c51f1472267a85fca811f5a42fc73f51cb8e063b328e4c3b103b613028e3c649238b13e48e1c5b30a6547068b28650a2af11c48ab51bf90be32ba8a2d1451e8926664cc899ea37b130c8ddc991151146e62f585f103a611b44ce51b7817619428dac851196d46ce30786a30c91) (ReplayFast.packedGroup 6 0x1c38b8d930c222b0a946caf725c24a34249849501121e04936528d800e0024005928d15ee4ba498452ed85460222974c94f12214b264a492c8a5c34a349708af6a5cb214c00c52a3904e4a8c58952e1921e0024003800b129e4c22946caf700160024003926b251a4c22953c77512254a3624a894f12261e0c9365277818e4902935c8a5114602228f0c48b2067110c208502b823a009c014845306cd2d4e0058009000e1c0c37c8b6e823b002c0048007023a2a1c5a98019206624f44918abb164a49dc8f08b1300160024003811d150e2d4c00c903312762c3c4918b25127a2aec974832d1a0240ac3b98775011222848dcc851162d40ce462802b00524a34004800700164c2c559832d14da04745439033161e4b949778ab71ba20cd457d92f315fa3a2c11391b916a600649708703157e2a146ae87ef11624bb43158b04a3730024003800b26162acc1968a6d066a2bec9798afd083a4a9c9359033161e4b949778ac113222af47b78b5300322ba4571801b098622cc25d81d923714bce0058009000e4c2c55992f525d14bae1778324a4d7001c005800926162acc979887325c21c0c8198b0f25ca4bbc5608991000e002c004930b15660cd457d832d14da4ba408e8a8711964bd45928afd083a49ac52a90171bb211a4975526b800e002c004811d150e233456288cb164a4c2c55992e925ea4b843819033161e4b949778abf150a2d4c00c88c701fe37fc9358b0106e23c04975c753122d4b86003800b00124c2c55992e925ea001c005800926162acc19a832d25d2017c02e92e0a20311bc880502ba5d225248158910a4d740cc02e8027004a49ac09f926f122d49ae8198007001600249858ab300ba009c012926aa5c3117447b526b89460dfc9355033a5d24b8481988f0a5c3001c005800926162acc9708aed00160024003811d150e232c4668b25158a03fc3b792eaa0674ba44a3903316494bbe0058009000e0474543930b15664bcc46e52e1a5de2c140058009000e0474543930b15660cb453683af25c2031c46e8e199c324c1a985c00b0012001c08e9309919e2a1a983c7030c5d4c164b088f2a6071d5477f53018982060425d52ff928e243a975c8c725d54bf676684baa5db4b9497488c70056009c0058009000e3e3c32887310e0628943d587a103b61d5497652fb88060a9a93bd2e924ee3672974c00b0012001c97452f98ed2244a97bc75524cd4bd6196800b0012001c08e8a87119623345928ac51292340481587830f0224444528088a5c3002c0048007023a2a1c463802b004e19dc34b92e0a5e70024003800b065a29b408e8a87075a2bbc1d78aed254e2aec1c788cb119a2c94562902b04b603fc1c552f184ae12341c552ef8016002400388c70056009c328873b25d14bb657686a715894ba69748aaca5d71ab433752e9801600240038b5300322314947c02b00524a3a973cab308e20cd451952a780160024003811d150e0ea41ce92a6a5cb002c0048007023a2a1c463802b004e19dc34792e0a5c7164c04452e18c9e2b0a96fc2a31091364e0058009000e1c0c38b8e8915852d4e5a9891900160024003811d150e232c46788cd164a2acc5628951128a254c196888f102a2c3c5568afd14da2c041d4869925be245c3bc8b6f1b263dda96fc0070016002408e8a87119a2b144678ab311962c94463890b0942128c1bf86750aae022296cc859162d2d4e0058009000e04745438b5325a3232c5924b5396a6366496892d9000e002c004811d150e22544878781250540ae245849120554b762488d98a5b707240e18414a5b302247c884a120554b5e3b98d18a5ab225c44a92d38eea0222968c49f094640aa965c8cd150d4a0e4668b08a4eb4b14562503380160024003811d1c87232c5434b5380160024003811d150e0cb44678af6869f225c44a8088823b204c08e8af3069e2d4c20d832d250649d458288c715d6002c0048007003240cc55d8453155a4ae45878717126a23b45688a8525962c9491c894f11ce1abc5808f030ea6390c4898675092a3932965c11d15e60cb488552b98d564a4e4b38dd2a5231aac6b55033823a2bcc1968af7069e2d4c197805d00be12c423190331b150d3e470811d15e6002c004800707a628d41ea8a55069e4a0c93a8b0510260064406881916262c0434a851925222ab447a870325714a4640692909b17234c592411da506002c004800725262ab408e895b12b2362c57686b311c24a5602e8027004a05240a2928b81fa07d2885c8d315ed362e003800900164adc6c5800b250649d458288c500c200a428c928a9b17047446f8d8a8f3b08943ce834a9b174a0c93a8b05000e00240059293155a04744ac8b0f0d22031c4ad8afd03b624644ab8019074e206458085f31bb61c0c6c58a111d9a0d226c5c8c71b6e2a140908d8b0f510476005928324ea231403080292516206458080070012002c9498aad250649d458286550a32442c88480c7252a0e3c1ca83ab11ce2acc57786ab105a2c3c00c907f0be61a543168a611aba292453f8567023a1eac3d189290ea63404592510b95fa4a54941838f074e442c473529590322c049419275160a1464003800900164a4c5569295253e2954063869511e223cc381841b14c618b2961c70311e94a7e359929987ba239a94ac81916024a0c93a8b05000e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c00480071612371434583d715d94c261709308a64f07ec1a3530985ae12ea966c5c30bed4a362868cf495ef047402e80610e9a1ba43bf877d263e02224cccaf700160024003899926114a2638b88eca37322c42614999a37219dc999899915e64a3457e8af7023a009c0058009000e00a41b2836707a60f54471841b146a2954409801906164a24234846b08ee4b345198b25161e4cdc0ed8941155a244c2618d930ea6450e8a18a2ea513002c0048007102600644cc8af3023a009c014836507aa29541e98a3506ce106c8dc867726664a3457e9289158a4b1c35586af160a2c3c58081db128201042f984bd145628bc4e38a47150a049c9938566a3732bdc4678b1f257e2664579811d004e00a457b88cf163e0d9c20d800b0012001c1b283d3146a0f5452a928d15fa235456288d3164a46e4587830b12822ca49798b05266620649958b00a373002c0048007129a1dbc409880d1dbe00648dc8b12a66f0474013802908920d9a947c00b0012001c429885f251e29cc3ee8b12a59b2bdc9468afd08ee2c944a692cca5a71dcc96953258016002400386970cfa2bb456293250ede0d3c487533393322bcc08e838f20814cbe38788eca657010434a8a2f150a28ac52389c7001600240038b0f03b6049c40980190be643dc993c6290f5549b6387862e93332bdc4cc926ca52b0c2c2f988b2a4f32444489926b00ba01843bf9278a17310bc85c510b857212ea6c5c94311e52bae49c87171e8926665758aed15ee002c004800726564a345758aed264e266407e808315fa2bdc02e8027004a002c00480070282073493781bb036e442c5928913122e24646c58e8d252a28ca6c5c99915d62bb407e8025004e05040dd805d251a4c9c937910b164a244c48c89171b162c145878007001600243378617144a1c140db808315ee28a46c8929515f63d14556894326114a5608e805f0012106444c82a89b17017401380250d4e183c571c14124de19ba4cccaf71b162bac57680070016002457b932b023a2bac576928d264e01740fa8999265e23243c08089000e002c0048779144a41843a98b0f15ee0d0457e8ae915c600ac013801b252a193c5828705119e2c7c1ee926b1a0a1f6c51a8b1716264ccc57d846b083a4cd68568a0d20e14cce08e805f00ba127448884131286119a998c2a308314cbe01380250cb2199c0a0532d928224fc98dcb1b142f204c58f4999942e4c6c57b40439332010a98dc8cf163e49ac6a24a17a51a4c9c02e81f515d62bb457b834100be002c0048007155a119c98d8a1726571acc984532992fa26f250bd28d264e2bac5768af7004e00940058009000e4a540a080ed26124a3457e8433264e2c3c49c8aeb15da2bdc0058009000e4b1c1ee8b05146a1c5c7ca8391159a2b4c5068a1713220d1c134836ea64f442c5928007001600249448ac50ede2bac576932515ee233c58f894d24d6243a98dd28d15fa2bdc08e805f00160024003846908d628cc208931b122d4c963568027004a079407e8140a64728a46c88f76a6430bec25652cda51a2bf457b811d00ba002c004800708d211ac489891114661dcc3ba876925994c7e151849d083147ae4ac91eaa63b10cc49084baa273088489c50fd886243f2746c39108d63a3298dc2f50112227c154510783720442575caf7001600240038aeb26113b860fd8cf495d72bdc9468afd0722002c00480071dc22c3c5758aad2632441c56153198866031c38b86911ac1441e8838af69b272c3c0058009000e364c5b75107a58e49b2575cee1161e044c57b928d15fa0e44575805d00160024030800725122b149638b0526364c645928943102600644a09107224a106c51988f50e92185c3bc890f1226127c69281090ce94c66003800b00124a24562931926363b8458792c7160a4a3457e8af7072224b4883841b11be23ca98ccaf72632250c6c55319800e002c0049289158a4c6c7708b0f258e2c1434880c7251a2bf40ed811315ee0e441a0931911ce2c4c1ef882d1062006458089410a3217cc883912d1bb54c6e9468afd15ee047402e800b0012001c234846b08ee28cc59289431222244c3bc87810f064b36830808905ea1062963c6a525e53b8657b8ee124d9298e063867f14c639b2770c6ab25e62c147708703018e044c57b928d15fa0e441a092cd06924b1c5899319129a362a98cc8e7104e0f7a966c00b0012001c20d8433155a256447a52c78d564bcc58280c702260d040058009000e4c6455692cd258d4c665088d6f02264a344ac88e707be20c458086951d653b869468afd000e00240058ee1155a10cc355811315ee0e440638349141a2b3496389191eed443634a910ca58f4a3457e843315ee0e441a0800b0012001c47383df257a4b1a770c6ab02262bdc9468afd07220d044ac92e911ce031c1ef882710622c4c58085190d2a3b84316479d818e1e7298bc05d0056009c030864f244e18443a652ef8d8a4bba98ac26510114c4e43f89a6a6231f6c3fb530f814205621ebc3d724514c36015802726171cc497ac6110ca128864c28a209c4b257c712528d95ee4a346c551e7800e002c0048ac30d72479a979c60f1f1d4bbe1ed9228a4b7002c00480070d561b143608b0914aa2c0428c925aa5d3002c004800715861adc8f35229804e009491452e18d8a48a26c9c00b0012) (ReplayFast.packedGroup 6 0x2ab44ad91ff11e9496e005800700124104536899912ce488c582933d1626204c00c885f155a239c479841b24b54af68208af2a54b1a9c962528f8a1e1fc2896d34313312d4e0ed8120826700a408e802726ae0c9c0058009000e04cc54388dd156e2a345a98b05225a2c6c947881715dd4a3e0058009000e49e4942c81514dd49e699e8e7d162544b6193800b0012001c0998a8711ba2af46d48ab71ba24cf45898afd133204748968a35044a0c2c838826f1466091c1c2849b25a144b64548999023a017c0128029269904ce99e8b1316a62c1457e832700160024003904114da04cc587912d155a256447386c50d82295458080c70a3218c45308da926f544b61938afd16a62c140048007001641045368433251e4af458d4f279332047424d8911070a244c17c92d282670024003800b208229b44cc933d16262d4c5828027004a1e448968b25250a2bb4934937d0d8e04cc5848b01027e146407d8f27155a1c5c7ce8a5f159a217c7a28b1b1466252c1a793789e4f410402f805d12863c9c4a18999093649e2942d12d164a1e44004800700164104536899916a62c1457e8327023a044c942838726322ab44a192a511ce244c33086caa54b239c357903912254a164cc84690936449457d512d8012001c005904114da26645a98b0515fa04749af8aad250a239c9528a55270a0e1c23492b7267a2c4c0ed80c7225a38c49b0512d818e27144e38d5d145644348969016a70b076c063933d16260c9c0058009000e03b409089c51aba234456286af16024e0e83f910ca54b001c004800b26be2ab494288e7267a2c4c5a98b0524d21b1c5848b010eba41fc952538183a626729bec05d004e009495a5285a50a002c004800726be2ab44ab8019208229b44cc8b53160a2bf4193811d24d2295406381db26fa2a0454489c713220484076838708d213041859360a6fb2bf40058007001249a452a81db26be2ab44ab801927024e0c9be87a8a7070474003800900162d4c5828705144a185c464875311be1fec33653818016002400387ab26fb17cc95b535f8012001c005904114da2d4c5828afd064e2344562926926322952967d2cf15592d4e5a9935f164a4b1c942535f8016001c0048b5326d629549638b09208229b457e832726de2c3c0ed935f155a250c98688e7144a1aec3aa8b0126fa2a049bfd07f0f494df699e8b13001600240038df926f7206c4098a351dda00629afcb0f13324cf4589800b0012001c47484331b264c5c35d8b0126be4a3c7a28859163628cc539894b11124de624d8910a6bf076c5688ad3150a264480b87a50f5611a42f9935f12962c6a9b7c6b7129a239a5a9c02b004e2d4c9b7860f26ef1a84327536f8016001c0048e89a5062a1a044d33d1626266425184a101124b4c44f890f10be254458d4b538016001c0048a8726de295457e8b0f16a64a0c004800700164104536832713320474744838696a72c3c005800700124dbc52a904114da2bf419388cd158a2d4c744c4691d122ab42199375a02e3e3e7c18a2a9d1311a430783271332002c0048007261a3a24512870311ba3764560875913222c948bd849b14652d4e4cc800700160024820936f161e233456281070c1e295457e81db26e22afc5428b53155a4c347c78e89144a1a8c330870316021e943d587590be62c9458d9373928a244a5a9cab71b220024003800b14da2bf402f805d11d2119c5a98b6f1cbd4dc619388dc96a710cc3078b0f267a2c4c08e800b0012001c55b8ac11b22264442c901714e64dc45198411054602242c9877716a63dda9b8c05d000e0fa42388dab02de2c9438187791ca14dbe9b786a7250504ce4cc811d00ba04cc0fa81bb070d4dbe4cc92c525054db64cc8d4b12b64c5a9b5c99900ba009c012909b0d7e05240a2922703721f1498b895b03e94da62489280a4d34da44cc4327871e002c0048007064e2c7c8208a6d24d229541d59360a4d349a45928327163e0e3c4cc800b0012001c4688ac526d31acc96252698012001c005838f064e2c7c8208a6d24d22bf41d2936190362bba934c38f064e2c7c4cc8491129e4d849349367a4d624429b0c999071e12440048007001641045368a5507564d8457753658bc602229b1c5190e2e18aa9b0c11d071e3ef44cc535f8ea6244a820c11d20810c9e1c7899900be0094014935f26c22bbc12d828505da205c9ae8326a6c34d7c4cc800b0012001c1d9935915754d7e4cc838f023a002c00480071f7a0e1c51a83b715da233407f8ac4a5db4d44976535d933204744658b2509223ef2944c41b25114d6e4cc935989224b429a6c25b1f7a4d34142535786ca2bca9aac6f926a7178c4235351913e1df448b534f870619d29a6c2ed064d4d2e48b88b512254d261e180ff1b794d1e07f86ad1b9d4d1624d8916a68712842518088a68324644cc811d00160024003893d124624ec55d8b25161e340424892d30eea1dbc48882f9070a0e341e1810aa67f266408e802700520efc1b2533d805600a4988533b9b2228a299cc999023a20241c6866925054cce20d8afd1332017c02e84690936128425184bd08c602240ed92d7161d09a61a08ac113222adc6e88afd001600240038a3511ae2664123933308d209a2999c999023a0e141c680ff07cd09a624d8afb083a09a4745532b92a6124448843d78cee)) (q (ReplayFast.packedGroup 6 0x1f8c44e92de8053001c0058009267a2c4c4cc813300362bb41de8a6d078e28d411283c315fa0f2c543832711ba2adc6e88e8b1466047402f805d093600a458d888f1b32245c4a28aad08ce49246f4906103864b644cc849b25d900a6003800b00124cf458989990266006c57683bd14da0f1c51a822507862bf41e58a87064e237455e8da9061609bc1349282803726640998327267a2c4c0058009000e018457983bf07720eec5438afd146a2374560899100364cdc57d926b15d2076c5878b17164a00a44a380190616214425d8a7308d2359644c8910962f04cc4cc806115e6002c0048007077e390a574c1331332018457983b915fa006c99b8afb24d60c9c0058009000e0efc54383bb146a23745608991097a130c238830b164a2c6c014c01b00c22bcc08e802700520d9c193800b0012001c0998999077e2a1c46e8ac113220ee444793330b872514488401b80c22bcc08e802700524434003800900162ab458b8327026626640308af3077e2a1c99e8b13077628d446e8ac113222af452483b915fa2ba400d8d650b86493c594885f10d21fbc6c9897d16023bb652b804121ee4b342b14d93a67a2c4c42f88151635170e0058009000e04cc4cc806115e60ee457e83bb146a0c2c58d9285001600240038aad026626640308af307722bf419383bf150e4cf458983bb146a23741858d6504d62af452487ef21ee158c2e18d931dda2b0a6c9d33d162621a458b83270016002400381331332018457983bf150e237455b8d9115d2006c4768d930e42476c2fb4eed8016002400381331332018457983bf150e4cf4589885914e61f8c08e88c90c1e4a0a6b2c00b0012001c55681331332018457983b9064e0efc543933d16260eec51a88dd10b229cc3f18abd1b52047402f805d004e00a442f8b1b110e2054580804104e2091c1b38463119221241ff9338962f002c0048007267a2c4c58b800b0012001c4cc813300c22bcc1dd8a3507722bf41838327077e2a1c99e8b1311ba2b044c8933715f649ac42e8b29097629cc587846908e22c9444c894712212c5e4358aac80c3001c0058009064e4b8c0308df91b922c5c46e8a86962f001c0058009267a2c4c40d8a351026006477692b680c3001c00580091aca2b0c08992e326be2ab49868a25267a2c4c5408061162e214458d9361258e4ba44ab8b09161e076c3aa937e80c328ac003800b00123594561811326be2ab44cc811d0fc623243078b0926ce01849b2838d08d2405c58792e925954d9600380090016044c6b2935f155a12c41a081331332096c1f39365257d0186003800b00123594561811d02264d7c55687e31192183c584930d00c2042c0428597119a2c7c9b28b1b110e211a9b3c007001600246b28ac3023a044c9af8aad0fc623243078b091502106c9b392caa6d306fc0855367800e002c0048ac3023a1f8c464860f16124c34512813325d22c3c3aa81db0f4a1c0c91388e311e94d960058009000e206c9748a35216a2c3a9b0c11309620d04099881707cd4d7e258834102664cf4589885f16364d6e40b881307cd4b8e003800b00124cf4589899902660c9c55d83c507822a1c51a822511ba2adc6e883470836002c00480070266266455d83c5150e4b8c5568d9d25a14b8e193800b0012001c0998999078a2a1c99e8b13078228d446e8ab713ba37445a38a33090a001c0058009267a2c4c5a38a3308360474475885f10b22c6c53984130822221c3f1814b0546211c2bc86e1144a05ac9714d65a67a2c4c09983271332002c00480071aca2aec1e283c1150e28d49acc8dd156e374472a4d65818e4cf4589832726b208946b280c726b618c26b4c5191ad239f29add33d16264d6425881330682044c13383e70016001c0048519256d4d66577935b26b22ada9adc00b0012001c4cc813307924dc4543535995de031c99e8b13001600240038e0d0a3220745375357860e088c1374d938f22364a944c7bf0df549ae20e8af3023a009c014910d88360d9a1afc107071904ce0998999023a44341af8b2509220e1c94489111226071c9355289a67a2c4c0058009000e254c94e435fa21a4cf4589800b0012001c94e835f00160024003882b1c8544360058009000e2ab41af910d24f3206458f510d82664b44744c999023a12446808e89038e0e1a744c999023a12446808949070a244417c936486bf002c004800724f22a1c9418b011d122c14193800b0012001c93c8a8711ba2adc099899926ae4b14968800b000e002452a8999023a12441c3810726b22c3c1af8aad12924d9a1afcd911aba4cf4589811d004e002c004800700521c5c944910d06be031c5365359933248de2489236a6af3a240058009000e49e45438133133204749ab838701fe1b4c465923716494d5e0058009000e2a1c9ad81329d13002c004800724f22a1c09989991d124d64979800b000e00245438999023a0e1c33092d1133204749a18384a54b4a944cc4e898016002400392791d114d3635c9228a687200448b5279960204cc1938999023a002c004800724b647fc56192c726d64db458488df103649e49699369070d4b4e4cc805f000e042c1c18083037213a44098324a4f3266408e8007070a0e24247810aa3ff2c3c99e8b130012001c005904114da146440d8a35044a49e45498a951ade284c31587030e2e) (ReplayFast.packedGroup 6 0x1c4638039007a19d46c68d430ea629547608a6e933323741c78007118e231401d8039007a233c46588cd156629ec562838b1012243433a405f800e017a232cd3b129229ec4ad8e42869f066c3a486470c8615da193c2c7054d0476003811c84d3114c0cb88f48447065c0f94133832205c208ec873169d02261b1836707a608fa02fc6771b8a231c8274029800e2c32013c75d0f41009628d851319e5006e111821b19e9002e1e084851f9900260778120800f00949408029003624644cc800b0012001c02f8b0f004e2a1c9a0893f16364b7455d40279032009a02fc02724f200a44cc801b1232002c0048007268204cc58d8abb1a02124408e40278052006c02f8afd004e04cc58f92e9161e250495f405f800e002c00480251332017c1e292ca80bf0024003800b004e2b0c044805f150d022600d89191332488c044405f8016001c0048029004e2b0c00d891900be382c5874027960200940058009000e009c9654133803600a49a08b1b1232249c49f8b25161e4b5c8969373023b4b54488405f8052006c0058009000e24fc492805e804f006c48c8999004e2bb41e590990d8a022658792bf0052006c0058009000e2504494805f95763a2459240278012001c005933f14da4cf45898027018e206c6b48a3480534cf45898009000e002c00d8aad00522bf449c8b0f12422c9449b8b1b1232216453988890112244202ec0c71ad100a6003800900162ab4013801b12324cf4589899900522c9448d891d123e2c7c58d8b0f24460f1495192ef160a410451a8a5514da031c6b4882b14dd00a64cc800b0012001c02f801900522c7c1e2904100b9017e0998b0f1332124400380090016009413492ca80bb04cc58789990922009432a801b1232047402f805d000e0e1c793846509ca47b40dc810a84d3009432a801b1232266408e83c525de20b41c292d3070d04ce003800900162ab400d8931126a4c6a012c01b123226640058009000e2b140128b0f04d22c6c1938aad126224e448f8b1f15762c941e2849102660d3c4884327800e002c0048ac5004a2c3c00d8327265a2bf2193c00700160024562826916360094587801b13320c9c5438925164a34043c1834f25910c9e0048007001640ac5368ac504d22c6c0128027003624644cc92c7078a2c144159109105a2c048ff83ab146909a60128b0f1332006c0058009000e24ec49a894112522c7c5568abb164a0f1474440258012001c005899900362464012801900522c7c3558dd714da4b1c582933d1626239c890838f0792295451a80c7044a2a4440c92c08053006c0058009000e24bc9a08aac804b26640058009000e00a455d802515de0f04416935d150d04ce4cc811d091e041c1c340258016001c0048025150e4b44004800b000e00a455d801b123226643b78ed0804b002c0038009004a26640148abb1df629541e292b914da0eac92d40299332006c48c933d1626002c004800700522ab44998b1f258e1aac4158b051bae2c045368433105a28d4015c3a51df900a600d8029164a249c50b4029803624647fa92d72259009e00d89191332002c00480070cee009c5768029150e00ac56292c507862bf4499893d127e249c5568b1b161e2c9499291e68057002c004800700522a1c0138aed0036195433e8dc51586479c5568933125e2aec57d8b1a8053009c57686770036246484c8998804f002c0048007004e2c1434a869724f229ba013c01b123226640058009000e04cc1938aad004e2c7c963922316122bf4344893714de20ac58d4027800e00240058133155a0c9c00d89990d1624cc48d8ac5157648dc592401b9332002c0048007003619dc0138af300520efc1de8a8714aa1a5c3458ac325e62b12014d2bd004f006c33b800b0012001c014838f004e2c7c1348aed26d62c1458b8ae914de2c3c9148afd074a00aa134c2691612009c58f89990016002400383a70cfe1a1455d8ac3161e0f5e4b3922284d3009c58f838f0016002400392c724d22c1452a8b1707564a6a015c83115dd009e1c786771332009c012800b0012001c1d483ad075e2aec5778aed227e0f5a014c01b0cee26640158027004a002c0048007005209a454386930d2e1a3c33e8a6f15da2c3c56280ff0282153c33987bb0aed09a6014801b15d209a45874ae99332002c00480070d2219e45768ac5079649a2134c01b0cee09a45744b178cee26640058009000e1a5433d927515d92ba699e8b130016002400388e712b24b3a134c029003626640058009000e0f2c52a8695256d00a600d8007001600245618133155a4cf4589899910be2c6c014822515de20bc580882d150e1a1c34f8ac515da0f1c9524029800e0024005801b158604cc556802914e619dc9138ae904d22c9257dc3271332002c004800712d2488c543868b15da0f0c9a64327826619dc98b41338cee489c0058009000e1cec9798dc516120c9c0998b1e95d31c0c99e8b1311d2217c58d8ae915f62bde6708d3895d322244cc849b1222245c4a88af6864f19dc0058009000e37149b68b1e84d3002c00480071196234458f92c7158904ce33b8999161e1a1457683cb26f900a633b9227267a2c4c4cc800b0012001c42c8851155a2c6c39d92f3161e2c246e28685163e2bb44ab9098803726640058009000e04cc00d8aed07962a1c01492d080c3))) (q (q (ReplayFast.packedGroup 6 0x39ae3678b8f123218de31b86b70d423b3a08dc6cf171e1c9c08d4437886e1c844764a178e3e145431546cf942e2ecc7628a1717661b3c08986c50c6e234c7bc9112942f1b3c50b8f791cd534de1828d369cd72e4c3568e698136025c5c9883f0ede1f4250bc6cf0c6e47c43628e6a9043459c36d46cf942e4b245d78ea71756246c5d98919125e2e9c73486230c6e195436788211dba2e7a753ca171cd24b245d78ea726362eca786c9b302453a9e46a8b7f1e8e3a9a50bce6916e64b245d7809b012e01e403b807b25f618dc98d8bb3119a23545d58b7f14ba1b047a387d5142e2e2c5c38753259e2e5c7868a5b14be273456686dd265e36ac0a5841b1bd22e0a786c67f1e194c6e4688e68a62f12b41058418a61b34fc25652fb9ef239a2963c61d11914ade1d88b7710be209c5cf4d0f8c3e343a90cc23506cd3abe9638b9e9c2301041d88e109cd32e4c7348bab1d5e3bca7c2c81917153e067bb8deb24d93abe9648baf1f024ada734ce69173e4c3473392c91f0a2eba734cb730c464bec757807700f201ec9868b931cd24c5c5cb861712321a5c9648baf1cb601e403b807b119e232c5bf8bb312aa2e1c76a915511ba031c2199218a62f246434b92c9175e1c3c46788cb16fe2ecc4a88955174e2e1c46e8ab71b22214c6d58ba3170622649a252fba5f64c368f88e66a5f74bec5c952fd842a09c297dd2c9175e016402b88cf11962dfc5d9876f12a225545d3846310a6126c7ee8ba2a5e7231c30d92ef81ca0d9a757cb73071e0ebc1db8b7b16ee08e475752ed886a12ea964d2c912b2251c50552e98b2a1be2964d2c911e109e613c813ea5cf218467a4279901209e441952c98e56046a960c44911ed396e9648bab1cb62ebc73892c1174e3afc73351b9a3721ea2971c365014e2c1296fc1d10f494b7615e84baa5b322bc97e52d582da105a7b3c11b107e1a0c33e8f66a5a7034c3684e5b8fc61f6c72d52d194ae17d2967c07900ee01ec38b870f17361da45cb52cb8f1619ba964d2c11d514b1e4ac8a8ea58b13f429b52c18fb62e7c42887e317454afe0b686fe9dbb026c04c88591db94af627e8532a56f1aac31b51f197261dbc8f852a5816602c446452a38292051c0538110a537037c32652859e7e2eba941c48525020634677528187720d8a93ec32f065a30442118c0ea4f311241978410a387337c8e15275932212ea935c19b1c8249a600a80e4965f11ac597925fa2c60fca92dc32f06c2493e222844700d12a8e4c38aa2a4570cec19e8ab2885b23b4432842d1cfd48a633f8e6ca0c310640c79060a3f3183c8fc52278fc21fda911c85f183947fe30f877b02d21bea8fcc6a50c9147b63bc8596a3cf187c30e8ab2a3b70cbc930513f831605c2896c8f11612448622588f2a23b26243f8511b983e214c610510d9292379487d90510f06442624a8912a1f72524858c8a5211f124c488505196fe003c00680111565413e8208c53124e330a820c91b1266315281ec33306621f8c4238849161e162c58980791b8921b602a8a9d10d940ae308927d1ca1407e33c80c91f363f36700862e9f4f02cc81c4fa596e6003c008800d14a93e6e0ec87190f493c9e4638385071207140854ed98332038a768cc85185e31fc6228941214d3a2648990390719393e2ba8e409c87016402b849109361172719c365015a2c126f7cecd097934de184899c800f001c69b4dc5800e497a6d7c00723f13656003922a9b27001c6ca4d73800e36ba67fc007223533ce00390fa99c3001c88e4b5b800e37ba5a7c007216101fe003807e964b001c81e407d800e01f201cc00700712c7e0038b5a8103001c040403b800e00ea58dc007209d00f6003803c961f001c5a74503800e140a586c0071f4d2c260038fa4960b001c7cd4b01800e393a57dc0071c652bce0038d7295df001c80f4aed800e33fa034c00700d1285e04d80971db126660ce819108290d3e35e80e280bf001c4638039007a2bb400c8a170e061cec550834f150e24ec02f8999157e2a145778ac50cea350c3a98f0114dd2bbe965834f942e1cec550874315da006450d8afb15761aec4a0834f15891aee00388c716010d3e0038a170e8a01f439d8a1b0e862bec0fa8abb1542020457686090e6228943818019007200f401b875515de29bc1a786bb106228d4185814114aa076c34283b10f4a2a244c884c32392106c57988f3128629ea57dc00712b6423a577c007142e1cc4512873b15421d543818aed0032231401d803d143617cc77f8a831ede202440d8873116628d41858abb12b6365250bc00715da231c01c803d11e223dc5778a171286256453d8b0515f5285e5438aed003223dc478891915de2aec586867713322c3c55f8a85142e2c2258bc5b30b2d285e9328a1715412c4e16492fa961f001c01c803d03320d540718d8d16112c3600388c7209e2c264668ac4960b001c463807d010225cc3c68b018d4a413a577c00708a6132426c844316b52bb657788f11d7e2bb257ec18f02dd2bce23b92e695df2bbc00380810e622a44463807d007200f45798a7b0f162bee33a88d115892bce00387430e62286c92f8a6d0e062a445508e4f1576231c01c803d15e6204c33a904f1b1a2a1c3a9867714aa0ea46ec4af3800e41447a74aef91e63af4576c9571c8629ea574c2af05a12a4639d8db0942f) (ReplayFast.packedGroup 6 0x396c03d805b0b8a34143088ee68b8b354459b8b7e836706cc5d385c5175626045d989e710a22ebc5d188991cb117160d98ba70c6e1c6c5c389811766252442885c517451c6e4c08bb30c6e046c5cd81b3174e24ec2f9869b1ce2076c1da8f7f157e2b0454289910f521d4c4288ba31132245c2348dee8c6f4a140d9c1b30487205c5bb41b3848624644c08bb310262eac4a98b87076a3dfc55f8db7157a36a455b8d911aba046c5cd81db128a2ebc447869b036601049ab8125024e09c404f822516f618dc5c7871b1b5621645c18ba3065e3b3c682471b82362e6c0458ae70e361c74442c9851372033a31bc11b17361a6c9b1424393023a045d941b383662dfc121881312f1090e5d38f291d8a2e2c08d8b9b0d362e9c2f982471cb626045d98243101214ec0d98b7f1a82157c5d58e69157a29242b08519171e39c403d805b108e212427f85590b2e183c3bc86370df51e7e55188848b9326045d989490b8b39ec6b2455f84863a1c125c9811766279c72c8bae848726047af8bb2836726045d98f5f1d8a2e2c0d98bab10362ddc4c08bb31e8e2e1c08d8b9b0d36204c5d3894121aa1d4c6a28a8e83673b145c582471ce226045d9811302362e6c72d807900ee015c03d8f490366090c463832d1aa20ce48aa80e30f3a2e3c3288f5f09ee2022121c9811766090c5c384911d8a2e2c0d980411e92046c5cd869b048e396c1c680ed049627145228ab7024a39a446e879f174e15944478e1c849706cc03d807900ee090c5c3824713022ecc2488385077245547a48e71022637441258b830abe13642218d992509157e4c08bb309220e3472d807700ae104c3a781711cd6042a125c22513022ecc5a38347175e106c4a488f484873b145c581b3008226045d98f4902362e6c34d82471ce2076c49f8f7f156e2afc5608dd11b6e264409280ed04860e34234849b097a13045c1841b08460c2c5d78ba7128a23d2121c07900ee01ec196833522aa41c45c141b393022ecc7a4836b048e1fb408d8b9b164e026404a807900ee0164573807b16ee06cc1968d51066a0cdc8aa84ed1706090c14283c1102e2e1c5d3893f083a39a455b8ac11ba22644917932726123a6412541b396ee091c4c08bb303662e1c241c4911c9106ce03d807900ee2ddc95b915513022ecc7a48ec517160dac08d8b9b0d36091c593808b15ce076c49f8f7f156e2af455f8ac1151a37445248db7150a2644964838d01da049474d8f7905c209344f489ed13d6288c2af81b3090601d474585c90b8a3a5486c85608abf046c5cd808b15ce1ea42d3855f133e089c3f84f7993022ecc964811b1736076c089807700ae45ec25e8b830836104c3a781710216185c7bc52c982362e6c234849b22f62e0a95bc98117663d2408d8b9b1d8a2e2c34d82471ae20eec0768385102e11a42488ba7170e24ec73481db157e2b046db8991024212f48f8c0bb2227106c1b14f49871e0edc1da83af16ee2e1c5bd8491065a3ef2762c24710322eac74e8a319cb626045d9881514622e9a74ec54f1cc939a634e893b11b935061cf83a31d3a2dda518ca3110112cde46788191755260676288191a822e3c52e8981170e1fb402b805b1e922cdc8f88e69222547c6329864d0c2614ca7a4cd41171e1a947a45113a116374c0714b37802a185459b4f85802a038a734c95b1cd135067348981170e256c40d8b7700f601e403b8d4122aa23ec04c80971f0a13a4275841b088620642578b8b06d6234477e83ab22253e1608d8b9b071e0f6c5b9879d1f09435602083b103b60c2c2f987a9150237e452382750fde43da790c2bd0586130a757c11b17361a3c34e8699171e2dcc86a8b8a9d4f25f44cb8044930326041b5811b173612c447d807900ee01ec46588d1175639c45c9911310322e2c34d8f211d5e12ac8f88b8f1ef23a9c30b8a81172e297c921c7051dad47c672d860f13193c86790811b173624b403c807700ae01ec19a8339065a2e0c8aa80e308e244947a08b8e9d5f046c5cd898106d6444c5c9881917161a6c40d8b7700820ec40ed892d0fda01648f880ed024a271c5158a811d4e3de45c18eaf22fa455c1bd826116f6106c11f8360a3e3010408d8b9b00f201dc03d8dad071a455412382250f3a09c45c789f10c1e1a948684ea782362e6c4968b932226076c7534f87874e4c627bdc611172d3de672d898c9d5f046c5cd892d096223ec03c8077170612ac8be8b7b1d530cb49214ea782362e6c03c807700f6185c3078b97171e1d6434887050f4939ae30b898c9cd32ebc4f3c85f1d511b3e101823e8c6f01dc02b863700260a940b7463780f2016450d816d054d0b8e30d88c88237046c5c586371cd22eac9648baf104a3e1a08dc11b1cd22eaa08dc637129a2ecc4c08f791ef62e0c7538637129a2ecc23880970236026c3678b8f0d6e1f443a98963174e4b245d784231cd60dac757911316ee4adc020830b097628ac5148a271bf227546ac827304ea24141718875216e0fcc4f489e705693abe31b8963174e209c7574f7b8c6e3dec8f852fb8d723cd27bdc6371ef61b3c5c7860f1cb6234c967c98d16fd39a696788cd1cd2399a967c6cf171e1a847324f799ef218da8f8cbb31ef21b3c5c78b930d4239a2767c07b00b6184430a86130b2e349c50d4ea78c6e2e1c4aa8967141518de3678637171d)) (q (ReplayFast.packedGroup 6 0xce479b474b80ae063403447478e8e01943a54e67928246e2732c8ab25b1396e34a91908037008400d40258042009272cc92d22ad392e49c915c9c8724e48ac4e39811e45aa6f7c8c5204937661da8dd892ef24dc4bb4ddd874a42e26aac93d24a13546496917c9a831a348724d218bc64152281c8c30a0533ce3098e4a976724847bb4baf8fce41625d5c7eb1a412e9e44c900697470f049784b9f8d4247925cdc3352491028e0d480a297271f7c8514b8f85e2449a589c20f16250c9e1028326971702bc91a4b878fc648ca5c1cb67180d2dfe02b800f001a004455d4b7ba11232d25bbc89910912dce0579368966f218c7534b27a1ea32ca573c057001a00440078b0e9547096c5f64a8f87960f1c5f088cd17d9297602b8ddc9463003c6794a1b9eca23724cdccc30b9323446444279959a3dda04ac23d0fed015e04a8b9f00ae203c5c5411b861637445148b28812f26cc532408b888623d203dc013046a2c1203cc43300ef0e441a340578b92015a02dc4fb0c1e14c202cc33b1191015e04a8b9f1eb6399c03b8ba300ae156c72d807900b201ec02d889919be211c42485310b2e18444cd8d0480ef2e9c4298baf14362eac03b8e3911ed01de5d38853175e286c5d5885510ae046c5cd869900ee17cc20d811b17362e1c4a08b2701162b9c04b8abd15823dbc4c8827916ee0c2c92883b3098621e443b8a2183a63a5a50dca5d1d41266e1078a1b067a0a9a03bc0771335282e30788c893cf1d6438487a093372eac4cd8baf1cce38e46a7499b9756282c4cd8ba712a63c6a4cdc05710a62e8c72d807b00b6233c4668b7f1726124444c8917108e337c8f6497980820ec413a4057812a2e7c7ad80571cc920fe19a849b0709015e02b8ba70b9302544058b9e84ff0cb407f83bd0711026600980e280af02545cf80571eb501de04a8ef280af02545cf811b173601e403b807b12761a6402b8dc911ba02648aa83ad10222dda04cc11b173624ec34c8097170e237446588cf17662dfc7a48ef71bd9025e46e8095173e0ea41d98b7b16ee08e44cd40579cce025c32a883f012a2e7c72d805900ae026447b87f704fe231c30b89791dca08d4102845d119e10647218b7e84ff396c02c805711920d4c22e88cf259d026608d8b9b0be61a6404b8b87150224ec46b88a90caa20fc5d7897510a62e8c04c8f010f521c5c2e481db171e43145b940998ea63b7a04bc9e7175e214c5d18095173e396c04c809700f201643fb88cb176622644248205054e122c4bc8e0f08060cbc270827f1641279e32a883f1a9e399a4c0c0c7072a0d224bbc423257520be06f83d106c9157e2198f3a84f302544088b9e849708341324243817636dc09340958abe02520d7d33b2575026e27f8f4c812b026c5b9898117661fb472d8097012a015c5d5824b0486251446788cd16fe2e4c07f81af118e354419683391bfe15546c6867501d2241c13c41af81362dcc5d588cf16fe23345c980ff1d5e26045d9824b048625245c38945174e246403c807700f606bc1c783bd078e23748aa8b77156e2af4112830b1ba236a4745826f1706091c70d41af81362dcc5d588cf16fe23345c980ff049626045d98097012a051c09f81af1cb601e402c83870712242424d912710911a0e102823e8877288421d4243975e217c1258bab13022ecc5d38953170e090c341838f07660e745bb8b7f065a279a341c09b16e62eac121868304962e9c5d7891911ba2adc4178bab0496246404d8b730d06237455b8e5b10b22e8c79988b50fda046c5cd8a8f12ee1c0c38b85c914622e3c8e186bd0c9925de125891913022ecc4a98b8710b22e8c72d809b16e62eac34188dd156e2a3c6c888b510921fb402c88ed1b56106c5c182a5047e25dc1b44a8f9aba026c5b9811b173602ec06f8b8f0e2e18ba417cd911aba2a3404d8b731756090c3418e5b049626045d98baf174e21645d18f33116a254c5c389190fda20bc1e88b8b238628c44768dab08362e0c8ed8b8f1a6a146410a862d01760da2518c11b17361c0c38b85c9171e18de06f86508487092c5d38baf13022ecc4a98b87175601e403b807b22aa0ea42198637146208941214a319756092c48c88dd156e37441a34637974e2eac08d8b9b0d3220545c5424b849618da341c11b173619dc34786831ece2e3c5c980df23c5288e06f836693d7185c6aa49e781362dcc4668b9304b603fc1c4471b84a60e12366c01301d118de5d789811766217c76e8ba68b93046c5cd807900ee01ec38b87091ef62e3a16cc4bd09860b6418645c589162442125ce7111e106ce00989ea8137044c0d98b8b0b8a092c5bd855f103a205431b89e7175e17245d3871b013517262af8bab03663a745c5409b8236396c04d8095101215dc36685c91e51279e0d98b8b102a3cfa2e4cbab00f217244f383e504ca004c10689eb84062c124f3c261065a34144bcc61b0c32286a38dcba70fda396c2308851108e2e8a31bc8010ffe28c22afc8130abd092e4c08bb30c6e226438d824b17551c6e2e28b8f02362e6c0d98b8b075e207440a8b77174e08947348ab71ba23c1231bcba3036618dc5c545c583662e2c2e28ba30c6f214440a8ba68b8b26045d9889903662e2c738811300f2015c2e28015002e184c29085492076194480380e3103a0cb413245c593022ecc44c81b31716) (q (ReplayFast.packedGroup 6 0x321449d893d125e31fc6228c890e76022a830c60f274e322c48c86150c262b1483093c31911418648c8f91126224cc63f8c450916244448988951d0f1dd40074e0991761f4a6bbc417038205c208bc60f1d0e320440588c70c2218543078613158a38248308ab71b22374455e8da9158226447438c81190a4f2c6bb8c89022e230c3fb852f23c2214c64151e1854a21245d5889f0b2d0696220843f00d1045e63e8b91160e08541018205045e08d45f08bfd022e31142458411083211040b888cf037e0e3460b411790ce0c2c2198f7710ca09d425d84c3068a1c243898985034a045c4ed81de9aef4f2c3078c851d0e32048308ac113222adc6e88e090c2a184c5628611118e35dc8f08c451b4e31fc9e98215040608bc119823517c22c345fe830b11ee106c22684bb165201dc2348bc3182e10641c680fb02e14f4e46187f70a5e18ec9e8c8f7279f11349e6c44b00d135de30786150c262b141028299161a35da9e5c60f275935de6bb8b5aa79315ec4ce4b5b91862d6a743c60f1d0e4eb29e3c85f19114ee646188489d0f183c7438c8927724f164a293c39d7e4f0647993bf88962c329dcc60f2772230c64293bd90a2320c83c88489d0f4ee43078e87118621644248c82a777254463f53b98c1e18543098ac5054a320c9dc885919114ee630788cb191618543098ac5054a320c14c8b0d1d7e4ed29dbc945276b214464253b392ba44b29d6c8cb1915418670488d70c1e18543098ac50c22231c46e88cb1f66322c24d8faf04c241849d88f4901f64eb29d8c8c31146245c2ef8808a0c3126c14f930f20c22e6a9d7c77324754eb624d8b5f1d1240e44a38951122e32249d5cc8510a641e29d4c3c316be25547444e098c1e382460b839727522ff2704c38f0c1e18543098ac5118e38245fe83ad07522f846228253272712141c24e09871e183c30a8613158a231c7048389070a3c9c24280df188a4e4c1d98be09c130e3c10182531c122f841d98c44a7530e3c1ce83a3188a2f0c21e91daa74f183c48d8923124e32246428b0118894b7616192dca2170afc88553a582e201a40e0844b27470a642084f6b8a323daa92dcca10e0a325202bc05724b544b602b912c800f015c0034dc580ae37126d7c0571b5d365602b8d949b27015c6c951df80ae477a6b9c0571ae533fe02b8cfe99c3015c6704b5b80ae2d6a5a7c057169d003e02b800e801b015c006401180ae0042834c05720d12c3602b8b0c9f57015c7d54b0980ae2c22580c05716012bee02b8afa8053015c0144af380ae2bca577c05715dd2bb602b8aec9a53015c694404980ae0122025c0570095349602b8d2480d3015c03453a1882e10449cfc1c102654e761a3834b0fe206142d6899e9d570f1c755539b8aaa3eea9ccc0570e661cbc03453978c1e4e56353864ea727231c309861506ca08b401c539181be06540cb9261118e19329c7c8cf049d11962298363014e042c232866d0a12191429c806501c94e3602b8285103a012a9c5c18f02e14e261e390baa70f25447fa514980ae00448a44f3d80ae1df43bf8f3ca6ff015c9bf87830f0200329c2cddd12f94dfe02b87830f02003c8348a869d37244474d838ca6fb19ac08745b98fa61f5c2dc8606a6f719b4339861b0211493e02b924ea6e30674231514f80ae24444878de5039212848a7536d80ae18740348aed0b121be28a6c057002245329b5c5dd26d3185c38089eb0df24d9e0c88f66a6cb4d944978931193d4d96650893519714d8e4978933189d4d8605381089ffb07247fe50c79fe2431c3d4535f80ae1ce439e8068a6bb0ce40098d3f077e029c59d53578e5e1bfa9a6c84d108e0bd4153534180ae003c006801114654cf6423933d10954cfe423884b12224cf63f5933985e60a9a99bc0570e6a37144795333a09e32fa996cc29124e30ea993c5d909fe165a992c0170b220aa298dc10507194c6600a810aa61f229448b4f67837e3d9a979c19303e14b660e492d8a5e31a4c28c8560a5b3070437d52cf82ca105a964c54b0cd94ade1308080a50b4a1460352af81a603e40a15285a2ae300a928c4a309424552924c851180510d621a8309097517be2f785170ac148d64f1822aa46707bc3eb522f90a63012370c6e10db606b498751ed912a243a8f2c53b174d478e4288c048f671ecc27351b980ae486c5845191838a02e28adc5d122b545f630387cea2d7234c606515d858a0c8a7c9c0411f254566355866ca2af217c605512791a62fca87ac8d517e543962ca8558a1b316d42cc50b98cf21d543d050a3989e217c6255059986a08945ec5027a04e2f5a82ac391074a2f5a812c1c509493fae38086f9032205ba7bdc0630ea13de661c885f18693d9e057816e9ebf14643468f6a9eb7217c6034f4980ae00346ca4f479fd631bc3878c8c9e7f17442d886089e77118438086f9032216ec3a84f3781fa19ba794c691255d3c6e12b838496a7031c1d38b5283ef07d40fb8193008e051277bc19908cd3bce17988489dcf071c74d4ee589423b1276ec7811d9f227c4874ec591422442757c057001e00440068aac9d4f211c8174e9d9902217c6424e9b85f228c274bc1070cdd28c602b8a309d0f216442f8c83111232125bdcb7b19593a0602b878320d2003c0069051007600e41c6479d87561e7273dc60f25e5376634e8dd89ce3) (ReplayFast.packedGroup 6 0x18646c68dff0ce219d463d8c690cee1ab43a981c9194a297467090531932142c382862b14b629846ae89cd1a1a29fc36e91731e02055c65e880b195e14e43f885a10035286e1de832d1196233446b8f39191642ec13f80ff04c6096c1308485093229746708cff27ee315464c8d8d18f649c453d87e50c3219c433a86770d5a414c652850b127e1c1450d527184fe0ef419690bb0932098c67f848504b603fc30d80d11bfe19c433a80b9009a1ab40b092709e730ef4196849b107e0e1c07d80f704c60984518803911461f949a289110efa1dcc2ed8f39088a10f4223844902e225d420c8f3305513ce65cd8de902e2018c79c53f7871e322c5f890bb0766121462a53f598361a847d953f385d60c92989c88126254fc61e18dbca7df125448853ed84b60e22710c6c3065a09fc07f90bb1f32388452e53eb810e01a49f4832905a14fa645e82d0a7cf11442278068a7bb4f7437d53df8c2239449eec6f902ca163403453cb9186211a9e1c4bb1baa0d1a9dec6a51ce93fe62258ff8a75b251c7fa43a387462ef41ce8bb887470ed41d18c10a49b1f6492687ce9bc724e46f153a991e623c43a18dc4a74f1c1428c90af21714a9e4298c84a3f70b24155412b871e3ec480183891e9220242a98ac5021617641c28491121e04ac643894b101a35147538c88825731141c783a907662ff45f08817045a084c565836502560a12801c8c506720cdc57388090aa62b127d8c4a1261d07960f284a301f6072a729c9411ca53a264ad8d929d0f10ac6414e53861647221cbc22d06c1046611a87f6822f183c9d6860f0232322430a8613158a231c7d88e87022e2b346e48e89071e0e5c60b8491070a0e1c1298be1075a0edc5fe8bc301be394a744c8d711ba3ecc248826127520e12743c931125e31fc7438c84872f0e3c30786150c262b14463839707460e845fe8bc317c2037c66a41179f62183c08c8c890c2231f430a8613158a045c6428e8718fe354c20d8e8909223eca744c953122624442f18897001e06f445c84e69d0f254c7448897112a003c24a92a6822f3ec430786150c262b147438493092a003c08b8c7f12aa228c74441178c1e0464644861118fa045c61786150c262b1446388c320053a1e3078e871f65400e3848d531e8a217c20d8bfd190208d43fb863f06cd3a1e7d8860f023232243088c7d022e18543098ac5185e231c42f88531902320c7438c7f0e12354c7a2841b17fa0ee411a83609d0f255474489131dca178c7434fb18c1e233c60b860f0c2a184c56282611f62400c4a88c8502323224461885310be320c83c8c81108e401c40791faa0073ec43078c45200604646448933022e30bc21188d70c2231f463f89751aa62b346e4924b91ba20546654fb18c1e046464481170c2a184c562861111863ec463e8c45126630bc2118c7f1aa62b1c4e689930e12492c489890f05f6228c00784a31f65492e6228c2f18fa492c3c380871146177c488880904c21292925c75317222d3458381c7039224447d79079182e0a2c23583f2a007183c30a8613158a0ea41d98bfd17c208b48014fb18c1e046464486150c262b149258c8310a632149d38913121e0bec44a8fb1001d4e9e3b98775001e225c48884a11f65492e92588a1113e003c3ba89131f63128c7d8524b9186243c42487730eea4186150800e8233183c08c93a71916492c6428b01188a24fc830524b8c1e04649d38c8b127641866d38c7e9d13243c48881c90ee6124c00741198c1e046462288cb19162d6e4a48d928233183c9d693bd0c1e2d6c64093cb190a045c61788d70c2a184c562811917fa400c7d982611d12237483080df0c7a3c9c1ac93dca0c3183c46393e306ca2c346d2924a9d132adc56089d513223a22801c60f118e4f7a744c60f185e231c744841b20c13a2630786150c262b1446188c704260a1c1f9846908d6305c1c283bb077a2f845e18e890616251c5948c7e82332b1446388c3278604641094ab5903a156208cc287075210749e188d7118e230c7d993e7044a2f849f5834901764fb45138ab511ba19dc9f4846905e6128c25e800f039a04644518bc310122a3c80185df0ba63d7466553ed93260fcc23483851f5e2a3c81c891710a241e29f5cfb311ae28246e88993156e0fcc46e846927d30e145478e89128e2d7a9f3cfb3050e10744618e8b1412264c1f9885108d2320c83c93b11f5e0a8448b81c715cd4ef63078b5b19024f2c64286150c262b14461820511964ef464553e591ee132447853dd8c1e231c47a894716be492c93053cb8c1e18543098ac5118e230c9ee8b0d1196322c75e82c9059e4f2a9f1c8c704624f8622c8366a7bb183c9ee53df871e0ed41b280df17854f7675f93ac96b7183c30a8613158a2d6c11a8bfd045e2f841d6821504662c3447b841b068e374455b88cb11ba322c4078da519952d6e5ad93dca7b7082c9ed82aaa7bb230c47b863b0fed4f6e043905b27b320249ebc80f0ab14f56452891096b7183c461811723c22ff45ad819d1016321422b8c450752018c30a8613158a231c3fb850b0a5a31649e182131196322c6d28c7f199617cc46e8abd1492158429d8ba7101222941554b5b8c1e18543098ac5118e230c5ad82c92797084c9e1c2611f6547868f0845908b62d6a8f0c8c720c30d9c31e88f6822f045c307891920c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0446693f724754ff655e8abf15821c2c6d48a85132209bc3d48e9520cd4fde3a9824711ae098c51885bf11461e043be8bc3160e2e445a68c4517c22d7c63f8c7d03b624449fb88e9128a321497e830b11ba376455e8ac10e161c1c6d4899104de130c74a843b12fa11bc2368ce4a7ef31fc6228c8927971c246ec523b865a032c1c68263247628c29ddc26319fe19d29dac09f01e94bf634e8f8f1ca54b362118e43145236446a952a783360392889c563259a159a6fdc93d076a3dfc5608991157a36a4020830b117609d425d80bb042a106c1b4456d913e245a065c0cb020a1b0c6fd8e191012155c335856c9ec701a47aec52f0c91398e03281930c0e1f4270cc7e70fca00e26fdc0cb020a0e0c131923d1b29373658280e51437018c11f49b590b2318245dc3b7008223746e681228f734ffc0344289876e01046fd88dc8197032c3a9803f021602cc05780a7119a2f0c1968289188a1ee4250890b1e921dcc63f8dd911761c0c4788c888f7300fc4668bc305123114065810b016602bc05386c3065a1ee464488bb18fe24447a189511d3922ee3a98dd90e061c2438b8c7d18d61df437f86511a0a3a423dcc32d1a0a24447a18c83128a4ed46404289819600fc08580a7119a1b0c5e1832d11ae124473783b91c522f843e68c89076e3d243b9877d16be31fc63e82e70e12237455b8d91222623b2095c2cb0649032e46686c3019631142488916819700fc0858015019604ac2ec87b90ab104ae46686c3139600fc5e183b50216029c009832d025631647bf8abd1b520a24404824706f6096c5f0804125fa0d92144c32d0fc61f6c48b8c8319020de459d8817276904ae361832d02561f6c48b8379103a2cea095c6c3065a0a22065c8cd0d86032c62c812b0f7217942b647b98a9a15b67d88f48842f085c644412b919a032c62c856d119a032c62c86c3007e042c05980a700260cb46828c8302560a26404880f06f6096c59d412b8fb6243c64088bb276904a62e98558819700fc361810b014e0cb4065836506f2245a065c8cd007e042c059832d17861b0c4e583b51efe2afc6db8abd1b522adc54680a7042a04a41b180cb18d634d47a18c808253235c91283b501da0eec1bc8be1122a417c020830b024a32140ed93ba8197233401f810b01660cb46828c830d86156c05388d70196322448788ef128e1b4432640cb90b2214c640880b190900fe19688cd077a286c9fb87b9007e03ec07f86c30f9a3654065808104c21f9c1c28809092215342e985df0bb2311462c812b0252080464089cb051226864fa8c6a8b471ae49af864c85131a4c46e8ab7151a34d410a8364840308d41b24129919a30bc05d80db01be04bc094816f18d61a4c10087d71eba1f4448c8c890e063d8a100c8cd18d631fc731893f18fa237470c86fc819700fc07d87b9065a0ef49fb87cd1b2a1b0c4668a1b01fe30bc08984ed0fca154c06588090176037c123838304b62f841008c450766245c3b9877d1cc631f2100c4b10402245a10bd2a7190508064668c6b0b7e2d345c88b0711ae1d4c3b9877d18fe331463e82e70e0a18bc52d8d5d1ade273453f86dd22e61b6c3d087a502aa055c2d181dd13ae27645278cf912fa1604144821704011f3613184a10709032e3f293f7007e03ec361880904b6032a361c8a3114a3d22065c7e5007e4fdc4048383122e0cb41de8a1b27ee00fc07d80ff0fca20241c182630f72365406580170bb61b0c5c98b3a8d871df43b985db0baa0cb471480170e8e0d941b18b3b245a4f9a173c9191221032e2df88cd17c21f945a68b91185e044c1a088d7188a27d41d98c6b122e1d4c3b9877d05ce31fc6628c7d08de11b449f88dd0e0a398c4d08ab71372277436e917302ae032a173c8cd18d60ecc2df8247169a2e44617834111ae1d4c3b985db0efa31fc6628c7d127e398c38288dd156e2af46ae8d9113ba36a43158dab0dba45cc2858c8902aa055c06590530b8626d49e58365190a269c641821506160a3c16d82e6807f1ee49fb83bd065a233446b8ded07120e1c9f6824704c6098423484a3007629743f2855311464fe43e689f5007e1dcc36149f5822e232201fc8d7007e1b0e9fe86c28f9725d448746c3809a1b240a2403f97c2311446b803f0f96243a01fc3b3102a1b0c642814502860c2c49e803f039a27d413947cda7ee37b446683bd065a0e2413187b904c200ec1c384a314ba154c9fc8c4527da2f841d988a30176037ca0185050c3a31f47318773121e17943e685f90f8e01340a34e63919a31ac46b8c7f198a24fc3828e62a8070ef419683890f72098401d94018fca23229ffc23b0fed4fe683486190ce91ee61de832d01ee0e241c393f70946297425080d10026286c46688d704b6228c9fc93ff022e2cec407804d0f96051409f890f0f721b223e5c04d028a04fc3e586c8a7ff0ef419680f707120e1c2518a5d04b6034400980b927fe128c3be8f4302e6018c0c7823f06d14ffe06880f7065a02e46f683bd07120e1c2518a5d1146096c00993fb009a4ff64078b3aa7f7051409f818b03ea1f2c48753f98c3633fc3c08674a7ef286c1de832d119623346458c3f217609fc07f826304b6098479c803b0c3603446ff80b9009a070409f8ce1095649c60f481729e73232c12d8bf104c6233464580ff16da2ec427687e50aaa) (ReplayFast.packedGroup 6 0x22d440a8891116e31a4369800f0a3206ec76d862aa5fb2fc41da88d711524bf4a108832a827232c06587e704c2202401f8bd3089e31541718469119a322c07681c506f24fcc6fdd2b7197a32dc9f18811101e2fc4634869f1bf5113e46688cb0196322ca13846505c600fc5e9832d090a0ee4247848d2832505ca0987db101e31a4a128a7b04c208d41c4880904260d8495b844f0555509634f87db065a186433a80ed070622ec40480bb0bba0d943fa8508a827032c4658caf065a233464582e30772123ca098cbd282e099ca0c942711ae20cca1280810fca186433a866d07062d8c2ba85dd0a11509e082861b0ce9509613087e707122024a0ed2b72369505e06588cb065a233464582e30772123ca098cbd17e2096c6f081051c32202440892b7196e232c9f1c851195d119617188cb01962334645803f065a505c9f18bf10776096c6f081c5020a386440e8811102e32f449e8c5508a650641b08557045a202453d85dd0c3211929f1c8cb01962334645803f283a4f8aa11c93d283f202c65e541d9e860cb4307861b0c3229ec03d880b0772278a9f1c2671196032c4668c8b05c6505c48c803f283a23c446b832d1916505ca1188c30c36186453d826110120124a0f8e3b284a0e241dc8c55127e32943a08b0901ca4f8aa12c2fb038a4fcc32e8f491066175c2bb54238cea04149d554218d523292a0fc32d022e39d458686750c8611641bc8362a833123ca0c541d919a032c465803f17a6246446c8c8b05c6505c657941b275231eaa0dc8cb119a322c2a78c69008214ec28c8563148a357483f862a9afb045c6be541994ba0cb41dc848d1e920e22a0bc32d1986413c49783b9091e123465e94130aae50560079410a8274fcc33a83890c3618649fec26114f54fce0828383206a49d670c880885c7232c06588cd191600fc5e9832d05c64fcc0828e191192041470c810701da073c5f883b7065a0d04307861918f629ec34b8261070a20241dc8873206a4adc62a8cbd196e24f446e8abd1ede35542d49274a7e73ebc33a88058c36186453d42e3865a15549f9838d1f5e20141718a7aa7e70cb408286692757386446452b7913a226c7a4527586160edc46e8abd1b522ec4591885710a232bc4078c69008222ec4bc8273018a07ec11550359122224c7a449e398aa24f465e42e7901632ba065c32d0196128c17381070f060e3477a8916845708ac4f1899e9deb1e0c08384a301063ebc40393f90cea186c03e49cb92a2223c48a454d900619d2173c0cb0946067c01f832d119a235c5e18b07169a073c5f082e71912153462289cb071a091c9a1875303861dd43bf8dbf16be31fc91d8c7d185e3bd46428fbd911e170a77ac1db076e0c2c97e8dd911ba11b49fe49cb8a9a31145e184a3039e2f841db8b4d160e067c19688d701da071c0df81011e9e244c48b8dbf1c32321448c894710e630bc4648b5f18fe045c46e81db25fa31ac55e8abf158211b47b78db7132235540908f21018a419a2a6c4a31b12071c68042e78196128c46681cf007e0cb41738c451b120ee40e3810103720e1470c82610072153420d844f087a3bd4642892f13953bd644789531229272e4668bc317c20edc46b8c8527e613a44aa8b5f18fe237455b8d9110a6354c6418c7d0e4716549a6454d89ca13844a993f305960d82173c8cd0196128c01f8bc311ae24cc2a682e70ea6070c3ba877f16be31fc63e81db0e121e9453f8d911b5623b4617841b1b8d1536466888f27550b9e06584a3122d0b5693a8ad2839f0cb41dd8fbc819700fc19688cd019637b417384690936128495b8ef517862c1c5c88b4d188a30bca068de1076a16fc451877300922f844e592ff1912108c0e79413097628a46c889d51b560adc1fa85af02fa261453b87230a9a0b52391c77311461e4446e8f7f0cee1a5c62c8c6b0e4617e47239035022e1b542f28d050b39504e1da830b190a205416acf7f18b1073e2118ab7158236444ea89911b560adc1f984bb097a060c2d782d5039e267277ad2b705ce12840658ded007e1dbc6f0940b28224fe433a88c30c362c3c52a8abb1132223c77a92e5a5ca29ca77ad4110ce619dc1da8ef4a82315542ab800d00793bd623493f90cea230c30d8b0f146a2ab44478909003224f418588dd1582264477a540b84c21f9c00788a320194fde0ca81f0a56f0b9c250849b08d2032c6f6803f119a235ca0292b7178631145af8c7f076a37845f092fd190a502c447890f0ea64fdc64493a918d650343be8c7d281f1c146ec540d802200340078ac4a7ef0ed49fb8c2ea8170ed44668c2f08d2242c7a78c8927ef3e3c72152b785ce128406593f71212242ca04855727f219d4461861b256e2022a04cae70ff6230c33a53f7919a032c6f682e709425014234803f065a4fdc1c48d71071e50244878d251146223c9fc9247001a2dfc8a6800f1f4a4bf400c540981960cb417393f707120e3c4668ded0942501424d8469007e1d4c3c0877920d2491c006934116fe003c7d28b97259a3764556870527522b0aa02c91924765014487878120d2491ca03c93f16fd501669288a3111e4fe4923800d001e500e49d8018a7ef379452e523b988a24fc63f42e781960cb41c6923b04c628c445182e6a4770cb4065838d2476098c9d78a30a4770cb4065838707760e3c1c68ded007e)) (q (ReplayFast.packedGroup 6 0x2334645854f18d21a7c06c8c7b28360b9a0eac8cb193230fc1db80410d3e02745b68bb11646233c4668f7f156e2af455f8ac113aa27746d48a491b6e26442b185651bf6169431480b90176036445d812718f6075428685f68c5316940a5817307f61b8c0bb84f10b8239fc5278cf905221602181c69f127e076c6ec8f7f0e062af455f8a491b6e158c093850b017618a43258c7a848719ac6f08bf1076e153c63480410d3e1554402865f16360cb41c68d8904c636bc62a8cff194a24fc0ed81c31efe02e41218abe8573232c06588cd19160b8c40280a30ea600fc5e9832d06820c0c0e78bf1057229ec082931b0ce2362412382631b5e19dc62a8ca5127e076c3d68d4918f6221400681c30ef602e464c80bb0e0a4aa431748858ea61ddca078c988573032c46588cd19160b8c4028303039e2fc4051803f17a60cb446787e5057203b40e3888518d229e47a4876d0bb6178c829880906f635f459d8ca517a61a7c05d88bb123224fc4988c55198637040c981f29afb2e4c3fa92e294f3073c5f880410d3e03b41db8bb116460cb41698263070a20241dc9035256e315465e8cb7061624f47bf8abd157e36a46db8855216e049442b89df03aa39fa442c0a30572071c46580cb0fca233464588850eda00441318809206a4adc40789ed9db632f2442c0a3119a232c0658c8b057219840e387e5007e2f4c17188050606073c5f883b700920cb465287b51fa61e2a3dac69d11961f944668c8b0baa1ddc8298e47193220542858c7b197a1c147b28e688573232c06588cd19160b8c4028303039e2fc4051803f065a0d041c686711b12098c62a8daf05711eb65e98ca503b624fc33b83b718d201047bf8289157e2b046db8991024e049474a87b485732f4c65281db127e19dc12383b70ea620046ec88dd157a2afc6d48db70f5a31a4020828904e6049c09282b90f6b027c44247ad8fca35242ba8c7b20a61c14573877b19310c0e465803f0196233464580a303921eb452e838304c6338464c825b06ee0b8c196867111962f4c4668c8b0eda329434e8bf1076e16fc123875311ae1ff43da8cbd1276237455b8abd157e35744ee8da914922a141818d490aea31ec829870514f618bc67186dc860732f46528bf116da2ec45918bd318d220cc36980410be643043f6862304e60c0c86347b5901620543698b3f167629ec32290528f5b232c06580a305c611940e484690ea62334645803f17a60cb41a0880911861f943ed8a7b013a04146f0867107122fc41c783b918aa27b465e88150f5a31a47bf8041157a2b046d489911bf622143b687b505da0032442cc6917a63dfc55f8a851b6e19dc5d88b2311ae329436981db1bb2188c09385a7030e22124f6c93d25f922de62a867717e232bc3a98bb116462f4c46b8c69106601043d68f7f157e2b0442e8db7150a26443da8ca50f161b4c0ed8e431bb21b5431181270b4e061c53c47b58f6e1ed446047ad98aa2464827893f194a1eb447844658392178c17d844f801a004453d42e38146232c06588cd191609843f382e31bc2073c33583b5819e2022171c8cb01961f9c13080a3119a322c01f8bd3065a235c5f882e318d21a7c02083b50a76155c32f866b0cca0e341c481c9001e0bcc1098215046a0d6c657844f1526292c2b1850b0a324952227c7f11a6a142c92a43b58fce098419688090bc6033c7d781c71e9240d482d823510650b8e46580cb119a322c3f382610146153c404880f102a32bc65e80cf1f5e071ca0e40cf8bc6072417d800e8147032c46588cd1916113c2a78c69007e2f4c1718557116e3b845f880410fce09840fc941918aa0ed434f853b08ca11a45d88b23065a233c46e8ab7157a2b044ea8da91492264406785630aca37ec07685a50bce0e24885819f093230fc4f68213050e0fec1f980a302f64ca24f6c69f11ba2af46d4804103f2232c5b68bb1119a322c10a8235051209d465782d7271e14644f68c7b00ea35f42f48ca4a217142c46587e7119a322c2a78c690aae235c692800f05da0bcc109823504620d6c65788330a3231ec08b8d7d0ca22304586896e9dc309841dd8de1045a07147a482ed2719033e1da869f11ba2b044c88abf1b6e2af45248da916da2ec45918c8b0682010445d85630aca049405d850b0b4a07540ed8ca51bf639fc4c289b9019e02fc63d811726ed033e67c850d019d37ee885830704e922de465803f01962f4c17188cd1916113c2ab941918aa0ed42a78c690d3e155429d846508d229ec082861b1bc219bc5f8804111ba2af455f8ac1149236dc54289910ac6159428585a5116e31ec28c8f43195d26ee0ea912e8bef01042fb84bb04e625e415f8ee08bef0c2c1838e7f00aa26ec52c80f500e617da45bc0410c362db45d88b230d420364652865103b647242f48703024a049c3d284bd060e0c040d881851339113e17184691196032c4668c8b007e2f4ca13844f18aa22dc53d87e50c3219d407681c506f20e0c9f98dfb10113b6e9f18cb6916f232c01f80cb17a6113c62a83b508ca0b8c2348bb116462334645834103f209843f3880910e6504c6f086750ce62fc4307867711ba2af45608f6f1b52264445b87ed101e202c6348cbd00820c2c6aa8275260216a4160822a916f232c5e983b50cee237455b8d5d18f60bec23488cd1916235c65792fd197a) (ReplayFast.packedGroup 6 0xfc15c8cc3209e24c465282e701ce03a46ff83c303de3bec0cc84eb06420132173c0bb020a0ce4442881505cd22161e093ec85cf31a463d8c0d17e235a417347bb890a104a3d6c339020a37fc1e18efb27da013215cc8cb096a31ec05180bb11b6236401f8c0d119a322c15c8703033618bc07480eb14ca041419c8a130696202c657822517e20f1c9f642b9919612d463d80a30176236c48c803f181a233464582b917e223e420d8199069203ac5078dff1a1a31a473e82e68573232c25a80a312322334645803f04b60ae40058629078e03ac386c19911f112d605188db007e232c4668c8b096a3154827893d127e32f465286a10e764ecc324850b0e1a205c5f8470d981a02ec62a8c3f083a0d245078d0d10163bac65744b5919612d4652893b126232f45808cc2896f0e241c28107091a4fcc2ab8f48896b232c4668c8b096a03fc6ff8d8d07863bec2aa804d223e4fb225ac8cd1196322c35080a3123200fc25a84b704b60f04386911f0c5239bc1c48013038a1234071800f0326066c3b687d28e1b00542aa80e30cda01940c9819b0eda205c30387d88c53447c314464b918a1f9c3f286298712041453d44b791962f4c01f88cd1916246405184b518d22fc402086a10176236c46c8c0d096e202c6578225227a434407689f1148a19c482f853b0ffe0bfc8648564898b47a409144b7919600fc4668c8b1232028c25a86a111ae32f44978cc30e761924419852f15e623e225ac54f1a92262c08381050eda3d2470c8ed901c6098c246881d1012018c0c984e7102a4baa051c8cb119a322c0518bf1096a1314661892f096d15366a481051c3113165cf8ca5127612da25ac8cb01462fc412d88db007e30344668c8b18f60ae488f800b14f6041405c931b27da052c23483c707822f4c62a904f018e24f449f8cbd194a4ecc61f841d22a5002e465911f18f6002c4088cae8017232c4668c8b04b61f9c40e8c6911b6236448c803f181a146426280ed01fe041c5e980c70c6229845328d0d1366284c3f88121069208540e6841b096a084c62a83c1001639bc275848d06420c6c7a48cbd0556155c0659006898b232c9f683c118aa24f425bc81719790ae6465825b119a322c00b87e50aaa20244088817195e32f449e8c55019619d42328d9a8197041ca0e40a391b6236401f88cb181a23346458267014603b407f8107020a38645e980490572091c1c1837b04c609845188cff14f612dc65784c518f6031c2a680ca8bef24bc65e454d8a16148c3188c6914ca010478640cb91962db45d8803f181a2c8c284880f0b1e31a464c80cb131a30fa262c5290c9e202c3508cbd1276329225bc4ed16da2ec45918225096e2a346e887f1068e0d2c28585ad0586061405e85091cfe164467c8cb7135a26341488c3e896f24644e289f104e209bc02082ff18d20b8c63d80c70242073425b84e918a90b8e4c586a30baa391a15cc8cb119a322c05180ff17a6041470c810701da236c46c8b6d007e303459182b9197a40d440488150a76155c2aa8663101631a47a48a7b195e010416981f9044a017463d913d017a43444f88a4504e2158c9c7850f1d310ae646588cd1916028c07f8bd3020a386408380ed11b200fc606893b127a24bc6528c5519862e7c63d80c7057232bc6b4885118d232dc2a792b7200d0ae648c88cb16da2ec401f8c0d16462bec4c68c99187e032c09ec80f18d1032e06388db11b2010409189c51aba374431786311d1e10948b0870d0a1a39fc67c81570149028e13388db11b200fc4658c0d119a322c46b80a3118a0ce419b8335223e30fc2aa86750ce20ae4404846507160b8c1f3813d01950b8e1e18bd305c61d943508c9918f60ed693b83038052330a15cd11f0aaa0cdc462891904c636bc652893f12623154661908103d72bcc47940a384ce232c4668c8b007e235c05181eb057231541f3893f0712329413182611b5e365c53d42b99196233464582b904c21f9c7d7848f091a003c2ab83b50ce90ae64658267014607ac4668c8b14f6155433a867105720e341318daf05c7329449d8cbd102a232c6528931198624ec65e88d716021b4a121c50b0a52090a15cc8cd1196322c2aa87e517a6236c01f8c0d11ae123c246846500222024829876d0bb6091c28585750da631a45c98041048732bc1128de704e107ae46588cd191637fc02680cb27e20f0c61f83870712075679c93fc8197246462a893d127e32f465286ad0cde19c40a0876d0ee215543dd8a7b1f5e003c0678f528147099c46588cd1916004c05c80a31bfe01340658c55127e329435693470cde19c40a081c3282207ac1318173092e4c6a065c3c303aa0e22051c01304ce246446588cd191600fc051824326360e240e08485098a12340069411284e1db43bb8ca502e624c40c880ca8487232c01f88cd1916099c00980a30a9a098c00988d7038636bc67f8ca50ce224ec4988cbd19862c0440a86d283ab098c48c83871b7a070467093bb02e636bc0c8818f194a24c4065c8f91985028e46b8c5507ce24fc1c38389194a07041318daf277500fe46588cd065a00fc0658bd31916028c3a982e3100a0ae429d85570cbe19ac2aa854f163637846348bf100820edc121846903925064a088c55092e0c0c652876503aa246449e904f197a17dc05c81730322063c47c45f79196))) (q (q (ReplayFast.packedGroup 6 0x1a7c33880ff17a50a2601f88cb181a08941d688cd191623741448ab717a62a3407f8d8d1a6a31ea25bc0a3014a0ae446588cd1916235c25b88c5066e202440a880b1122224c4438caf089e32dc083848f0ce219d41c5877107861b4c5808859198512de15c88cb119a322c15d82bf096e113c246889311b249d41c644b791960ae44668c8b05760afc25b889110121f94040931b284e132c26785d511810afe3f388091122224c00742bb820e123c1c642b991962db45d8803f181a2c8c4668c8b0aae15542a7911f18d209347378bf1075a200c25b838d26360f0c07681071b2a29ec5e99035063207e434f8f7f05fa202c45d8ab7054232bc05e8a8d1ba232dc112928f10ba25fc9ce424d8aae123c2469414814b232c4668c8b014a093400981050672236444282b92822123c401838c857300fc4658c0d17e20eb465e88cd191604146a48c690c46028c5d88b23284e3634338875317a619dc3508f7f0082329455b8abd157e17cc6e88a49150a159c3d487a10a16075c38185ab147e46dc1a5424d814a188c4658cbd01462ec401f8c0d1646233464582b917a60ebc15d8335223e30fc2aa824d05ae35243388675057e31a433b86a10ea6096c7bf8ca517e22adc55e8abf0be601041448dd114922a142b38e8f0f4216ac51f42d7919a232c645911f0aaa13b419a8c3f118a00fc6068bd3075e188c65e80a317622c8c083838106ea202427792b70cda262c65b86770d4231a446e8ca5156e2af42f98dd114923a3c42a885710a2267c6578a391022147c87b8bf0849b23344658c8b0576447c2aa8335187e231401f8c0d014a0ae45e983af0c4632f40518bb11646233c123880910e60afc0838375256e32dc277866d131619dc3508c6911ba329455b8abd0be637447b78a4911663a3c42a885710a20b5c73f899f13be28e412680411fe113be07688cb119a322c2aa880917a60ebc33085e31b2a0bbc277881d10224e346348caf042a3dfc8688ab689df2f4c02484ef0a42391c8d985090f5e3cfa277cbf111ae31a4419869f117614a486742bf919a232c64582bb223e15544628809066a30fc19b803f181a029415c8bd3075e188c65e80a317622c8c46b8d490ce219d463486770d4211947bf8ca51b362adc55e85f317e220cc6e88a4921ee01043f68e8f084a16b48d842bb807e232c60688cd1916029415c8bd3075e188c65e80a316da2ec459182bf275635243388675110a31a433b86a10ea62fc47bf8041194a2adc55e8abf0be637446d48a49150a43dc2b287a90f4213bc0eb85ab147e0a241a3834b20be091c15d80bd071a39fc53c81f919f129e653d87e508ca202251fc221044a46c24c7c81127c5236e51f899e8f5b203c9f142bf807e232c60688cd1916029415c8bd3075e028c29d85570aaa153c53d8c6904c21f9c34f88dd157a292415f8e49071a2fc40768663008222ec4c785628c9732bc25ac85f19850afe247848d1a4a2b9a15cc0ff1b1a0f0c32540a5919632f4051803f181a23346458c7b014a0ae40ea911f0aaa0afc5e980ff1bfe0f0c338867518d219dc3568753096a32945f8804d0be60eb409f88dd039a2afc314ca850f510afe46688cb1916447c2aa84ed066a30fc63d80a3176200fc6068b2311ae044c1d780c70d2e0afc5f888dd156e35746e8862f0c62469472a90ff084a1c0c2d5841b085232bc4cf8cc31472203c47a851d12c222ec3698f22857f1a5c01f88cb181a031c1d7881d18d220447bf81e1995e2adc28c8e0c83ab12c446588cd1916075407f81071c322f4c0f08bf104b639bc2468d951022155c65780cb1011075625888cb119a322c4428bf103c22f4c1e193f1071242ec0ea8c3e83c300fc4658c0d075a2ec459188cd1916031c34b88dd156e2afc6ae8dd11b6e18bc31891a51caa3c142d58189057e32bc4be87db13b218a463488bb1c62068c0f087051fa63262314c80f195d0ae605188cb16da2ec401f8c0d16462334645809d020a0ce44428bf1075a0ae45e980c70d2e237455b8d5d1ba218bc31891a51caa3c148b085ab03120afc6578e7f19f2143409e42b9820a0ce444288d9017200540098dff07864fc47cc804d0c5204fc670927081cf2db45d880e6814b232c63d8cbd01462db45d8803f181a233464580bb0572329434780a5013a041419c888517e20eb446e8ab71aba3744073c62f0c620d2c1a481890e0a009464c8caf0fb63f4a052c0bb119631ec05188cd191600fc07380e901fe37fc1e1817718d217cc05286750c97155488f8e1f14f5029646588cd191603fc9f88c3f02261a3c2588b6d176200fc6068b230ea612d45f883ad11ba2adc55f8d5d1ba22a14317863122c210946a087a921d6143473f89d919f207740d181a1014912d61e180ff04b64fb46cd864b066e447c23282e78aaa202215cc8cb01462334645803f05ce258466182b901ce03fc6ff86ad1df619bc338804d0eda1dc45d1941485733f9405d8c7b181a1eb45e980eb075e1a5c0cd88dd156e35749368c990eca1bea051c8cb119a322c01f8919014612d415c8cbd127624f46528c5505cf0b9c009810506721eb444280eb00c6064c0cc88d9064a139c247800d28221db4a1348d98672098c246931a85cf039c07480ff1bfe1ab40f78065033619bc3ec876d0c0d0ae625a80a311b2246446588cd1916) (ReplayFast.packedGroup 6 0x28c05e84a12822386458d83890cea0f1c3b786d28197028c05e84a12822126c9a088a30f022024a1387e5146502f6051838d26361b0c70c82e70071029634b8693177d028e251835e801700fc46588cd19162c8c6068bb116da028c463860f0c2e18644028c7b193207e413080a507120e341c78469017a19942a7824d027a31a462a8c3f0d2610740658bf100160f1c5e980c7069228245088dd1132627346b78a2907e60fd4317863109760acc36b86d90a1a4762065c03f119630344668c8b0146201413088c7014a0e3405e824d18aa199409e8c3f083a153c634846907120e3c3078c7b1dfa32bca118c7b18d21a4c46e8ac113224744a0f40bd9196233464580a3100a098446380a507120e3c1c681f90c2e32643078c7b11862db45d8803f181a2c8c40482b90ce619dc05e8bd30d620f0c1e386ad18d231545f88ca5127e1c1446e8ab71aba374431591331bba43f428a928c817b23344658c8b014a028c4028261118e0e344618809057219cc33b8389071e183c63d8619007e303408980c7017a31a4065800b1022078446e40cb91ae044c46688cb19160294051880504c2231c1c688c310120ae4339860f017a1b4c01f8c0d18f619dc1c4838f0c2e32641f38485076a30fa05ec8cd1196322c05280a3100a0984463838d1186202415c86730712183c63d861b007e235c354881d102a32941f38cbd12760752052c8cb119a322c051880504c2230c083866910120afc95b8cbd196e02943d68c68814b232c4668c8b020e028c40282610cd20afc65e88c3007e30343078c7b01fe2f4c0638697101203b40658caf10222fc445d893b127a24bc652830318a9028e01f88cb181a233464580a518aa0ea405e80e701fe041c0828bd31c32028c123826304b6098467f8a3117e2012453d866d0eee1db48298753193232946ec87b50e0a31a463d80410485028e07388cb119a322c0828e1901fe2f4c05e80a5007e235c0518c690a9e20743368809096e0f9c40a82b90d2e0e1416b8c7a8147039c46588cd1916041407f8bd3020e02f401f8c0d014a315405188d70d3e119425b85570aaa3d2488f8a7b070a0f9c40b8cbd0ffe0a0c40882fd195e0a848da44b791962334645803f181a028c0528c55017a039c23281051c3203fc5e981070752202481a88dd156e374425b833505ae30fc63d841d1cb912de46588cd1916039c08381051c32202481a8cbd256e32dc07f80a5007e235c1c2898f07cd11960828e19020e0ea41bf88dd156e3744232866d05722022232c5570aaa12dc53d40e7817a00fc4658c0d014a31541d480a316da2c8c4668c8b0ce219bc2ab85550a9e447c63480e707120e3423481c908ca283c5048dd11a1a264c5148ab711ba3dfc349869917a631ec65283c7268e2fc464c84ef01a629ec0fc87e7001e125c1798c3f042610748e8821507ea12f465e81530342055c40581df195e275c9478cf889df132c5cf81cd198610cc25e4465919a232c64580bd0cde19c42aa911f01ce0e340e484690712153c6348557007e30340528c550752028c25b941114f6125c2328c3f143a275420e8dc914520d2425e80bb039a132c7bf8bd289970f1c0268140896f1f9c007849705e630fc861821288cb11a40068497187e10741a48ce307e9039e46588cd191602f4338854f18d2155488f866f007e30340528c550752028c46b826304b6098467f8daf14f607240e18ca5013a0e1c05c869911ba0f9c05d8ab701a635746e880e718f502f601f88cb014a028c4668c8b017a11944018677181a31541d48bf111ba2b044c88ab71ba2155488f865f0cc60e34234813d187e41c4853941f195d119646588cd191602f42aa911f0cbe198c33b803f181a029462a83a90146096c9f6838d078e11a45e9813d187e1074232917b194a1a8463d80c705120d22232c3a91f1d04f62ab8fab092e1264a0440bd807e232c60680a518aa028c4668c8b017a03b407f8107020a19845e98e19027a2fc412d8811101232bc40b92b7236a32f209ec677075223344658c8b027a31a402088dd11762afc0638db718f6049435081db194904f633b83a911962334645898b0d5231ec6528b531b6e2afc46e40bd8cee00fc4658c0d014a31541d480a3119a322c09e8caf017a31a43588d4917a631ec40e935917e10a2668b88dc817b232c09e8caf119a322c33a8677007e30340528c550752028c5b68bb11646237455b8dd105122fc412d8817197a119419c8337066a447c53c8c3f09da0e2c20e8e8b078e0d2410f822717a6030c05e92e688cb232c33b813d195e0a245f888cd191619d440b8cbd04b60e3415c900723690ae60678464851300fc4658c0d014a31541d480a311ba2adc6e88a8d119a322c46b8267044a41c41448d35187e091c63d83351b1a0f9c1c4413d919a232c64586750ea619dc01f8c0d014a31541d480a316da2ec459187ed10222fc409e8dff1b1a1ab46348c7b194a237455b8abd157e37447b78a851bba43f46a08e7f13462a6ca0f8d410be63c046aa87a90e2e21bc43b887903a6269a09ec8cb10221f6c4668c8b0cea19dc01f8c0d014a31541d480a311ae202c65e88dd157a36a409e8bd318aa2fc41f3830b008209cc123838910120e2c19b8464814b232c25b825b17e2091c05180a5057223346458815101631a465782890cee)) (q (ReplayFast.packedGroup 6 0x1ed44858907017a3a044628ae6817b1e0c3c088b104c602f44628337057e202205ec263071a02f43358bae91630ce4006826326351ed63d687810f061ed40828339001a128474d47b58f5a1e043c1876f0f6a24448a7849b0942124492882b9075a4d04a058d9515ce2dfca0287db0a06294433b8289851241c23dac7ad0ef21e043c1876f0ea622944478899121a41a4740940b22aa453400c9247118e29cc1d6893b163619dc46e8abf150a2144528880f14de3c043818b6f11e23aba3d6c8b10f6a243c44787ac9163004ca1388b10942128ca0848b1a84e0ce448b880726351ed63da8917261e0acc7d782bf0cea4fe4463803b07191ed625084a31212502ca0887b501021f9446c838310111ed66ca94088f5b1eb46f28e2b1226243c15c907508d2126c25084a324a20acc6929341281600345bf8673146a00648e886771f1d1eb648c8de51c56244c48782b90942128c447940b001a1ed22e1ce7f139e056225bc70521b5120e07f83c307150ebe44b85c286bf1a8c96442b98942128c00842838c9e406407141d584ae0e2a065c2830016233412d82b901961eb4635811706be231419c8337066a205c5628c2f190a13b440e8c5903aa14ec2a984f71162503469484a1261e12dc4888753102232041d78bc3078e0e2c2418c7f0f0e17cc2f787030e62466c64445ef8ca204bc32444838f6e120a1d7cb4d17222c1c08983af1efe042c55b8abd1b0e37445248c451d1e17bc20e92451d1522c61af833700160a0c15c80cb119a0ce456281d509ee096c40b8c85103a316463581170f5a235c25188b117860ebc7bf8abf150a268448b87530eea31fc36890df144b1c0c32449a189fe233483c885119e632020eac00b05060ae406588cd04b6205c0ea8c8491630f1c44244b78cee1284452930f101224442a484f71996120e3d8864886bf2334141800b0572032c3d6825b06be120c62283a9096e1f9456288b1103a316446e869f17860f1c07b93ec931f1dcc97f48b18572002c14180cb119a096c2418c450f5a31ac25b87e319060d7c3f28ac50fb63204458849b185e107423483a9022e2adc5608dd113aa26441a3834907ea12ec10a80bb02960bfc05c837901ee4e32458c00b116223341c686c3122221649db8c88896f002c14182b9019623344d0435f80160a0c15c80cb119a31ac08b83038fce23220eac811174e039e9018c808197096c1af80a301961f9ca0584a1114a3ebc18188088197096c1af80a3103a235c05e80cb08d21284248941103aa12dc40488c30fca039c70c88170ce2020400c8abb1b06363433b83a9127a1074923937514a912de250941103aa228c159890d002219d43078ac286bf096c4628339066e0afc40488a5066e0ce446388c504b6202445182b31b0e27ac9fc86750ce22aec512807d15861d4c3b786a71f4a017c92393cb1d5d0ae612d800b007e23345fe82b9118a0ce419b8a6d0aaa202445282b327f10ae601f800b119a2ff41418bfb04b6282c05187e70fca02f453684a12822263a141c00b007e233446b862306be2ff440e825b05720a0c3f380e701790a0e00588cd007e0d7c5fe82b904b6028c40e8817180e0a0ca0584a1114a3ebc40488110cd2300c68291e2857300fc1af800b119a2ff419c833714da155415c435f801600fc466835f071e0ea41d7825b147231145e184911b0e221436184b69473096c51c8bbd01fe0e2419b82b90aaa463a51cc25b107e12447248e71066e0ae42aa8b1e931f509c3c181d491b300442a893f886bf20741af48b1894604041c6435f8c46002c46688d706be24643d688b11222096c45282b3071a3ebc1c588c706720f1c4898ff520d21b4c58d48b184b6235c25084910946502ca0881d501ce205c40488a300221ed65bf893d0031039e25184a1281650440ea88c501cd1eb648c87ad09421244251923b281a228c3b9890e8f5b1eb440b8c848f5b246412d892f127a24ec6448c4518fe34046c389110eea1b0a1afc25b001623341af8c590d261eb462287b51162128c1c681bf01f62f0c06388d891630d7c4668c590f6a1eb4622869304b6099c00588b1071a0e145478bc30216031c05788d991ba2adc6e88349083610746f48c2e916323343d68c450d26096c005846909361284617940d083a228c45887e30fb6320c640851911ba2adc6ae88510c56216464287031d7e3222458c693119a205c4048c850a76204446e8c81157a2b0428c8a491322158445884ba8f6b23343d68c450d26096c00588c506720cdc19a8ac5185e107440b8c850f6a23746448ab7157a37445248349018e2f0c1e3888511b2128480188a30021236612d8817190a0e2c3618809122214ec408894719023dac63f4885894603ec1c547b58d26233446e8ab71b224cbc4298c7d190641e456447ad84b6002c46684911b0e12dc44790790d8632140e3851f9a0213be4298c88896f244440b881112923214232d3c719010ed68698c9086bf002c141825b066e028ca0584a10fce2294404838d060719ac98742d7818e30a49208c528507002c141833905720afe2aa803c85730ce4462825b10222e9c4048817114a0acc9fc82428567041c361428384b6188c00588d7014602f4250941110222e9c0ea80e71012205c4518011048729440f0d2b314e50756a1387810019039e3f288c304b6) (q (ReplayFast.packedGroup 6 0x11a44528fb30e0e20244fa8c1b163f1dbc4874b0790a6307a54dc93d076642f24fac8cf001630440658c2113ea0ecc5eb8811183a214451fc849183d28962858519182a045c06f939493eb233c0058fb30a9e304c34c80cb184217cc29d893d11ba2af455f8ac114922a144c885610a1627d460e881117ae0c2c25d841b084623cc61249f5919e002c0658c211f66153c60985f30a76232c61388cd25e2305408b890f0ea6197c5128f008e0f233c00580cb18421f8c3ed84ef983e214460e40cb919e002c7d988cb184e032c608910d184a254c2778edf13e913be467800b1f66232c61380cb1822254c3c1878120a2124c6b2880b0016233c7d988cb184e30448868a3e8197232c467800b184e223c7d9880b01961c1c3c187810512297417883af184a13bc00588cf0fc6418a383c0cb1196233c0058c27111e205c38387e7122e21be17b82648e0f205c467800b1196309c7a78c250196202c447870704ca0bc42774707919e002c4658c27111e3d3c61280cb1016082c277c84920c50a263c1828885cb262c6a487830f023d22065c8cf001613bc5f988cb184e21bc4478a9b184a25144888a791f663d3c3c08783001a127460784690ef230643b78c1b0ea602743f18c1f05ca202c60e80cb0e0e237434c881518251c1e20e8b07119e002c59c8b7d15ea2adc5608dc91ba22644856885d06923fb48bd870721292c1e467800b16722df457a87050d1e3e0c8564a9b801621bc3f188cf13eb202c831486f919e002c2778bf305ca202c60e8fb31196309c065888f119a205440b880918262f5c2aa822510de306c34c88dd156e2a346e88d3520e23054607811724562322437c76f12a23d3c76f8a3e89df232c467800b184e223c7d984ef13ea21bc60d876f12a2243a4fac00b1f6613bc46588cf184e223c172880b183a032c4fa8c1b0ede25447a78edf184a216460f49f58016233c53c89f5101129e63f387e5156527d600588cf183a3ecc466854f057e304c3f383310d32237455b8d5d1dae27d460a4a3fa0c63092437c88f10de30643bc8f4f184a1c5c60a8625057e1f9c1988a0a8c4b202470c89ea89df0b94467800b1f66232c61380cb102a304c27787530ede1de460d8c190d32237455b89dd0c4a21be3828709182a30943d6c94527511896199800b1f66186c4678dd90dba2ee40a580d101f202e2277c00b119e202c4658c271e9e3094199800b1f66186c4678d0520c50b96467800b0766205c5eb42898f0228c20c2c51919f9032e499893f184a306c01fc76f1e9d002e46687ad030a002c4058c808017233401f87ad17fa002c0c2888f265631140658be1147e0b941448911128a32242198951075a2ccc6e88ab724950a261d6849b0942128c617940d0ee620544058ccb05123202172c8cd0f5a002c0c2888f122e1284251940d121e254463f9345185e3d3c6448a3f01962f8401f8bfd075a0b94640822510b22bdc6418709201231f2172c80b030b233400587ad147e032c5f0803f17fa0eb464284ef14f2061448b934508d212446178ed1188a1074515830b2786372411288dd1902203c665418594f213bc3d688cd190a032c005803f11ae0b94640885f10a2322464187e31092211c2ed81850f0e50342ca8263094243ec150807f06720e341c2834b81ee0f9a0c2c7ad119a32141728c8110a2320c3f184ef108e217c644803f17fa032c5f08225075a002c251877f038e244463e8faf12923114185818504de091c404838d09fe0ce458741858f5a233464282e51902214464187e309de211c2bc8863007e2ff40658be1044a1d4c53c8c7f001628fc1d68b91160e27c46d48a8d1ba2277455e87f106960d1c9ce86db0dc623747348625030a26dc8a542e58ea623343d68a7918fe13bc642800b147e00fc5fe88d70fb60b9464488531906211c2bc85db163e098c51884a30efe071c0e1891118fa25d43848dc30db630bc4d78ad11e890b963f6880f11d21d4c46687ad14f231fc0658be1190a002c51f803f17fa0eb45a68b91160e316466585f311ba2adc55f8ac11ba22a144c88f010f521c0c0c185af1a9e23dc622841b06162a6c6ee81d3097639fc02a82e5153a269c43b886e96bf0ce419b805e94f313bc46680cb0f5a2f84642800b147e00fc5fe851f14f21dcca068263094224444a38c89163f214c42f8c8319021f8c5d3884709fe4f5a53cc90f122e4d1497f895508d230bc6448c45214e217c2148a29190227543ed88531d0d147e2518775122d13be46687ad190a002c45188a520f250342518a791226147c4a384ee8a3f1eb44668c8514f2002c83c851f001623343d68c8520f221cc0658be1147e00fc5fe83ad163d29e600588cd0f5a2294451940d20f221cc0658be1147e00fc5fe83ad0eea29e458fcc4510a232044078a9b98fe316466585f311ba355c6aa4a8f83860cd420c8ffd05920aa253cc801001623343d688a51146503425181c71f5e1dd463f877f18fa41e40658be1147e00fc5fe83ad11ae0e341c588c706720f0c03e8bc316be237455b8d5d10a212dc6408c6b0a520a0c536c80f0da128fe48c8a3f11462294447940d190a128c49d89130eea31fa51fc9191222243c2508491094648ec3b9940c94734cec85347ad8196002c01f88cf119a1eb24d0c70f1eed1ed661b885318711eb63d687830f02) (ReplayFast.packedGroup 6 0x2ec9204a258c46289424a90511bca203c53cc9550da528968868707984a144648b830991322c1a115c6231196309c0658c211f6613bc46b8c1105b60c2449e8c1b14f208ac35486ad18262ee41d185111efe307455b8abd1ba236a4383867527f2231c559881117ae0f94185804100f609cc5f98247234a202420e84331146303c6129051093e4eb2383c0cb18420b6c60d8fb30d52304c35683a3182224f45dc8f7f156e36444658c270cba04245c581c5275a30943838c192512244a383c0cb1842304449e870f265e397c4298bf3183e49f4682422b86120b6c60d80cb1842232c6138fb309de19b433988c70c32185c60c822b101e307438380fd1b2a1b0c4c789f48e0f0b6c60d80cb1842232c6138fb3021207146c3422b861200e40fc80ed01963084608893d0c463ecc46b8c130d26144460e881117ae08ac07e8bb907ca22ec03d80c717e508ae0658c211826304449e869317ae0ecc46e8ac113222af46d48ab71b223574185851105b6306c18488cb184e3ecc27788d716fa2bd46ca86c3131e48f46798c2508d2091c3878a17086e10d41378e5f04551446467800b05b6144460d469980163ecc46588cf184e306c3b793f51ce914460058fb31196233c613876f019630844288c1f10be226497f8c248613002c7d988cb119e309c16d8c1b0ede032c61084ef0026186c1d4867520a21b0c4c78c250e0e2024132881124450b6e467800b05b6304c40e83088753186c08186748613233c0058fb31196309c27782db1826153c0658c21101e3074184826504161f9c4288b77183d0c26467800b019630844658c27174e480216dc8cf0016032c6108c11127a2ce45be8af51196309c7d985f30d320ea460e87db0612183c30d86170c3230545598c1903f21c144088bd70766237455b8abd157e2b046ae8f6f1b522a144c8862b0c5e35543d58f010a1605fc43981d30ea617343fb8917042a08d423482db17e64b7428843098016233c1d48c1d0d32032c27788cb184e3ecc184855720a21e0c2aa87db1842304449e88c92456303c3ff891708d2289446e8ac1132220445eb90a717e6345e1998331057d289660883b30c4b20445eb43098d3230842f98c11127a2ce45be8af50c4a41440cf87830cea03b407e81bf038a2ee41d1891703b623744398899157a2afc60f8f6f1b6e2a1442a88b302421eac3d48309060a061c381897d0df633943ab8c188c4b1f6c4518809102209941258d1a8753002c4678c1109de232c6138fb3119a345c1c783a907660e8c5128bf317ae379c3818dd9182a1c1460c86170ef21bec37c8e0d0cea03f47a480af0d86163c31282551565383630b85570aaa41448ff8a790f122aca6f3c00b119e2f5c34c80cb18423ecc466885f184a379c76b8c15022e37226f3c699119e002c0658c210be624f45be8af514c235745248a7f0ace1eac4308863008537263538cfd01be19342dd8b0d1b8a355e11b83689a2f1a64467800b019630842f98c11127a13bc4658fb3119a237455f8a851a2e146460a81171aae3c043d5875303b62ee43538d7d8cda19bc2ab80fd1e91355e613870310be21446128c1f0fc6226442488f71626341268bc8cf0016032c6108c11127a1a6446e8ac113222afc5428abd14921fb42f9855b09de2df457a88cb184e3ecc46b88510ac2159c42f886110c6307c29d8c2511322e9c1448833122e099c2348043097a472c3d5404383b2076c02144ef919e002c0658c211196309c7d988cd114a13bc7ea8c191a2e09644088c1d103a304c6be8c11127a355c60d85f30d32245c3a98dc911ba2af455f8a49150a1e843d487030e0a076c60a8bb9022e1a9c326864901a6142c53c8e1d0ac1372634c85f3182224f41d483a3144a2fcc6e48a810f421c0c3828c151bb3045c353929a9b93291c428856123ca307a6c3d3ad13e935f6467800b019630844658c271a2e204460e8fb3221a27d268bc8cb119e002c61380cb18423ecc6ab8c1b1afa30448868c2510be30743ed880f1a2e304a6bec8cf001613bc4658c27114a2444467800b019612c46ab88cb184e3ecc45284ef1faa235c4ba89171afa307c3f188a51092211c03082f11012199499385b511ee341481e8fa09afb232c467800b184e229427789170ea6032c6108bd70766355c60d893b1f663f5460c82d316722df457a8d7d183a203c60985f30d32237442a8857157a2afc7b78a851aaa3c043d488770e164e026bec8cf0016032c6b4c8511841355e467800b09de232c61388a51f661dbc48b4d178016233c4658c271f6622942778fd518321c240658c21122e1d4c7808a7f13ba214c36d9167183d338e467800b1f66232c613910d19c533f606f939699c730740658a3f984227d642f8c2489df232c467800b184e229416980cb18422ce45be8af51f66235c23482f709260bcc608893d13ea242c6718bd707660c2c2778c1319e614ec67e87db147e309497f8c1b0be61a6446e8abd157e2b047b78a49150a26446aa856109824c0496e85ad1cca074c73f8703134e17347804a3f919e002c0658c2110a628fa67ec8d7106533ce40487db106513be2a7880f174e13ba671c00b119e232c61388a51022307417988cf0016032c61088511f8e307a512cc1107520e8c5128bf296df054c84b49f5919e002c4658c270926127460782f305ee))))) (q (q (q (ReplayFast.packedGroup 6 0x16142ec85dd02de06340c788f71f6641e62ba864c9f67184400b85330fc2193483c910b1f66237c4874fb391920cdc8978fb3197e23346444fb39f66484a897cfb31971447e404820d1191442e3f088c9066e243c4a984a4a0f327ac50586a7066e39327f2c0171fca41e42c29046a1ff214c65f50fd828a051c0c980e8a1a730e46278c07193e44945e647cb89221f2a861c6170cd941e66c38fe5010a021c83c90c3095d433e9f390c987720d8284bc337002e425a863c5750ad619b2861c3370fea1f8404380172012203c84bc2610a62084c03382aaa12b24c465250799fca361c042801700263a2c0b78065208f203c298503d92b62dea7f2cd87010e02142308013002e14dc032816f1d1612bc29a856b0dfa1bfc2f188c31d913a2e3be86fc9b0f0cec81e86111a36361c4098d87102e40f4815840120f2361c82387770ece17542f18fe511ee021c00b8e8b00ce418a7d5d0951f5632fa84ac91b124a328a83ccd87207a184400b86f90b0a418e40a8532a0bf045c999504f996632ac42c8cbea08f184400b877d1b2a16142ec85330aea19b4820c49b1bcd40f66c3880b1b0e005c801c8150a693fb68238cc29b2b1df444a8d949fcb12147dd4fab923e3282745c32312de23026c3c33b1d16361a1cbc3d3072d3e3e1e983609e733ce46404f83997a32143ae8c9e9b0f361c4068d87002e3dfe40c85349cbb397465e891f193d397648e89351949390e65e8921189d361e19d8e430fc2397c7218d871cba1ddc2ef85e30fc220241308fba9ecb484c65c4e5d9c86203c3fa87e10676005c2988e5d0b661bf420688010425390e721902b08023d942c988f716f53dae643875d19413d96721902b080223dc70e4e439b0e11845d58e430ece2dec79fc8f711e2110c4b94f398eba326a791ccfb19353c366388c7310a231d2780cc811dd7480c6424ed1979621445e44d878efa3b446c3880d0efa3b446c3848b06763bac8158611081a10040b286f9119216142ee8209257a243c41893ea9dd71df4721ced11c853b8649b893518913b6e76d8ee117821a146374ee18cf219fc5e34edb98fe31ac3488bc29da33a6c2c293d09d371bf474cc40111ed3a5600b85351d171f9c72fc6111191361e72f8d869d0f309446a8c889cd348bc6034e5f8fc2126c19d88c90c2e379a72ec7f50fc20cec00b85310b6616dc37e85e5081a392640182129b0f361c721877d0c221be42ee890e9c87118470ecbab16f538369b28cbb197e24ec6514de78016308c6ecc8d5190d361e3be80171212361c6cac6f90c2214dc29a85b70ad617926c3c59316f740bc5bd4d83980e35569248c0499c732ac5bbccb910be32fa583c44d00d1047608e8875170d2bd603f807d01022afe0059148957b214c7574ab7a53a294254dc58d108d289692792ce925f07140df841891bb08941d282708d3325a4919465b8c3a4ba20e8c1d10f4a06c409246258ee21db4227c00f089d14462db85bb0fb113be24684e88613116447942db8c2240ac74886fe81973304005c00b119e032a115d1c3108d045e8208c5112423302081c29b1099032e27780cb11963ecc6108c270456045c1848c2502062afc16d410389de3ecc4658c270456040c60a80cb18420c2461281171836360c0e285108613045c2778fb31196309c1158103182a443418482db038a360c60d4117819630847d984ef1196309c1158103182a233408b90510aae1a6473a867505b61a9c8868af509b3488c612422b8f021e0c82841039196309c0658c211f6613bc115854f0aae414426c8469093e12540dd8c0f18220b6c49e8c1b0206185c32d8c190b72251c6128423265e217c5698c1d1322204454d8bd6820713bc7d9822b0aae41444658c2709b2125416d8c1b01963084608893d093e303c0e081030a9e304c349866f0d5a0e8c46e8ab71b22189461287ff25fd1c1e4648331066600f2312ca251b5513660658c211196309c38383099196309c1848fb2820713bc7d9822b0aae41444658c27038a040c6128309a75a443416d8c1a820713bc7d9822b0aae414407e8bb902061554331866916360714076854f18261a4c0658c211196309c46b892f10be307418488bb0c490c265dc80bb018e2fcc1988235102208041b387ff07ca136448a422b9196309c7d9822b221a3094184866d0ce6230c46386190c36185c01c8c19157a03f4361890f1012245c4aa84cf09a60954101848b0992306c6718c0f06c21a3c4078bf320e6013492080bb02912af67d988cb184e08ac8868c25061219b430d86730196308455f81088613032c6108fb31196309c115910d184a0c249114a79918a0d92512c7030e1e1bec60c4309819630847d988cb184e08ac8868c250c4613bc46b8a25157a2bd424a8309101e29e448a4ac18fb62b0257ac7db02121b0c0098ac1901220441324abd8fb619dc0658c21125e232c6138fb309de2ce45be8af5026a03f409786ad0d621b0c60d8c1310121c5c4088265049607e41008bf320e6237455b8d5d1b2218ac50b91331fde219c9464a258fb619dc0658c211f66232c613822b221a309427788d7144a1ab43588811009a2af48288abf892a144255ecfb30cea186c4658c2709de4fe455988c713d63064115910d184a032c46b88a31bca48f44048e79099e13242698203181e0d8409f8bf320e6) (ReplayFast.packedGroup 6 0xfd4928813f13aa3e9451490169cbf50c43db87f31cbe50be3be890d0ef22974a1754358c3a187ca19d2e5155950c60428e9122a550bea0f8808a85b10741fa542b901650a600593329cbf361c72f94290c3a187c97e807d094950a637d86f903823a44a0bc0870949397e3db87f50fe6361c2518cd1118e187430f803b006e00e445b83890dfa442c0b78065031e062c29891a706ce15d4414814107cd35c630b8cd191921bec37c80b5116d1ede6c38cd10c22492c3db82db02da100420588f7116e1be46b884870916397ca0b8e9b964a13f44644e5f8eee3a6a6b8ccd10c221edc6c382db02da22dc37c840111ee102c9258d71285212b403f84fd1cbd50a624e93b31d3535c624b849b1ae2505e3b38e9b80224e326b8c6111ae2232427e8b250d4a2c6a6b8d3750eee2afa45bce9109f202023dbccd1249618442348e9b11ee0b6c478841b0296442c0c784c9235a05bc7b3857511be005405a91c50a661be47d0890b0f6e12ac253808705f60bdc176878d0d4e35c41c4838f116e4fce0058c3b18a232845e783f522c6396245bcc3f196e22dc6604e9b9d362dea9cad29b0c9a4d8406c82bf0ce14bc61968364a0b341645fa4fed9fda23448178c88a59f1844a0b86fc9d373a6c668924b27e64e5425792cf25e1505e885864ca7e7505c74d8cd124964e54257808705f60bb48db88c112ca48ea9cad4171d3633449258d8727e64e544099374a72b12343bb9394a84b25946a554238eee00440068b1aa7e7204c925861126ea12349f954218cde39d47a481050aa200f29f9d41127e619d2a0bd41716f5507e2b593fca82f204c668924b1d3612ac17d82ed25e2021ca0b941d8eca4dd2a0bd1b71182204c4b752f1810e3a4437e92f116f54ff627b8558a5e3334430880832216193417682fb010e3a6c978848d27fa46dc46088df24754bc666886110106442c32682ed05f6021c74d92f127fb1adc3509374a5e346dc46088df12dd3a6e6688d8705b6070474d877d121a242c3b491b7272a49d617688c116f53b867708c4f1272327a8dbc5730b6e181274dccd105b6070488586110df216cc27c91b699a3361c230927525e23a6c478890b19a2256447b8401282e187437f4cd1a4ea11849788cd11b0e50749fe844311ed4ff674d88f11216454c4b9876727f9507693a846125e23a6c478890b19a2454c6c3895d282e506e9c08010a82f118429a8575282a185c30f8b24a82b1bfc0b6941396362c92978d2f116f5503e40d9314a8171a3463f54058c3e4fae55b8aaca5e3361c93a8cd110264bc248dc91b150d4bc6978846122a64faa9fec01127f3003412153f5a56629429f5d3eb27024fc60068abea7d7118468786f90c3a4e768328aaca5e311848a993b32729334693a84612402361c17d82f725fa1bfc0b6807f09fa2022663ccc718460e446284cc7998e3342967c7651f7549d623091531b0e49d4967939d095e12ac9788b5727561be43bb927f26e94f5e4928c9e9c530cb471453cb997a329449d8cc0a76f214461c539d88c2454c9d98b5726ee1bf2967c46122a64e7425784ab25e24b3c5ab93ab0df220649c052f1a592118437f86fd118e187430b861f0a6a00e4592803b0aea4bc41c4539d88c24ecc5ab939ca7671df437c93ab8c3a187c040539d9d164e56008938f801a4e368328eae96af00440068b570a6d4e063bb9374a4eb11846c392fd0dfe020c967881924e94ca657e88f6a4eb020c2308d8725fa1bfc99486f926ee4b3c17b82fb0aea480493a937580164dd46605377921623c2994c4611b0e4bf437f932916f517de2fb8cc1123a32e2978c4cf25e1442e054910aa4eb19c40579274a6eb234464353599976314c4a08ca2a6673d9465f532981064b3c415918ea60302bc085910b02914bf630e861f00fd4bc626687d8a5d339746618cbb1252328a973c2f725bb0bec40452cf8a6a14e400a8b56a59315cc2db853888c701940338462a40315ac27b85349fcb1f843fa92009b0f361c7f28611253b0cec1815213998632ec4958c52a29f312c2198c029b0f361c7f2924b001e0bcc17d8611002e484c3f0852d1092453c74886f924aa2eba93ecc2124e3235464245f7923617da92ac65f0ab1492e0e481c11ca149261858c4aa29f1844009914f05b549164098b7aa477032c917c00b11a6308a909d2130fd64792909c0831fca184400b801305b605bc8858065236f41e42994fe59b0e005c7f291b70fc21fd4900800f02d6072437e8e910b1a411a900c33b05ee47fe14f8212a3d3127424f800ea36f3f946c3801708c214d42b591b70392033c5d7800ea3b32474721517f997245fc65551b78dfa05ac8db4fe59b0e3f9440791d8a3cb0bec77951e38ef2379a8eccd871fca15ac2309153236d474666191b5a36a32ba8dbc00f05f62eba8dac85f197946c64b488c0a31f002c82751619322394a7f2c0170a6a14c43f087f500ca16cc7f291538392070437e4fe58026003c52e816f05e61bfc46382129f67128c250800e9b0f361c7f28fb30aea021430880132056453e326910b831a05ba7d9c0851b0e021c7d984af1fca1844885914b8fc23c3a665cccb18ca321c3408ca0a12b3eac6609095198544be0058cbea21702146c38fe5002e004c299806502de40aa7d9cfe50c22361c043808500261df467886f92056)) (q (ReplayFast.packedGroup 6 0x1f5a867c32d219d19f634b867d178551ee4a48afaa8e7328465c894118a14d8e63a8c6f1282310a919c955246549d693a9363197224dc628527598a632fc49e8cba94f70ef497844afa8aa5184464437f86e20dfc53d81c90dce47642578cdf200b178c00844af86fe0dc453d86e723b207248029399201e1c9c25785bb0a66205493a90090f1949d639881c90efa51ca802c5bb1c764b14690801094f712bc1b88a7b200a49d2a36d17728d5403e14d800f0fd6403aa35c1c5038201f419c80b8a00b0dc41bf8a7b28da14842b984af0b764824a359004a8f3003ca395005a7321cc480288191bcd51de81f807ca8eb10a42118bf6a00b128c2509005113e3ecca395005a00a440ca39ceaf28e3003455b546d88c238ec00a861d119551ae1b8881514f541d683a903118a151a661a8dab189529ee2dd946b0a7112be1bf83710b76482425781c90dce1ddc8ec80111e9214dc6a18532895f185c1b885bb241212bc2ba866c895f185c2dd85390c8219b21bfc3710b7648241bf86110e4e29eca3481c928e251b43c680870bc612bc40c92bd06fa2322a36d47128d207241b8837f0c8218442dd92090eee29743388f4905f62064904946ca8e329ec1b8837f0e622dec9ba946903921ddc52e837106fe190430885bb206b48243388815206a51b695e88089ea70bec7a95469a8d22064a36546f92e2375aa36c3710b760dfca35c611238a14cc00a88caa8d329ec1b885bb24120dfca33c6110c8251963369374a4eb20649ba4a7b86e20dfc398872714f61df48db877d121a242c0e4927528c73abc832c011001e00348324a7b86fe18441b88a7b002a486e27c88ca94f70dfc3088d8706e24e6439887270b7614cc2b98a7b28aa206490d5461866e0ce4040521ba8c22dec4a9889524355186252881511461f2aa2acd871d220034465c8cb0e01361e04281c11d221c0253dc37106fe1cc439382fb0926243c40c881512e90dfe1b885bb08c2480471d92c50a72005430e8575119629ec39587010392361ca2a837f0f1a021c25584af094f256c6a5437f8ce223241bf8e4d094e51764ad90eea8ab361ca27c1c925ce506a8e1c31f1e95361e0e4890d0efa29744044a7b86e216ec29c92c51c764b24900846114f6470c0e492e70022361c9c051c386e216ec2309201259238ec29c85751b0e18743368a7b26e9361e4158b7a94f70054465861d0e020724485890d0efa49d400848cb832207040b743719b0e0dc44658a7b0fe647948e185292496513ca1f808128b9513e3088e510816383a8e1ca7b101e470c0e488cb06e229ec3f991e5287651842f1945ca3870dc453d88cb2386203ca1d4abfa49e0d9a53dd463157e492c465944f28aa50fc30883711b0e51942ba852128ce29ec5625467a87e2c6aa32c611238a1bfc20687e31099518e55f924b1196513ca2a943f06e2361c24d890d0ef21df48288cdf11aa2b12a2dc8d31841513e55f861111960dc46c3865b1a1e1be401c803d238a15d43398ac5289e29ee4688a7aa89f361c1b888cb1a1e196ca2d4abf91960dc46c3846122a64afc8e1944f28c2178c00885350102206455f5461908e212c461840d0dfd513e17d8cdf00fd470e37c86fd1186103442648cba386513c2948d8724960dc43f991e511963484a2ec80d27e1404652e8ba691974794808945d14f6232c4068a86a8bb4044a2dc03b28a1513e1b891c30fe647946c3944f039234840089423104a07249f8544f86e2470c3f991e51b0e196ca118825289a2bd4808c61f20220032a26c1c100fa187c37d5423a876513429851c3a8aa361c1b8944f24961844a2b9423002a003481585e3221641e48e15423a8aa361c1b8944f2496516c308945d0aea1484a11808114f6517e468940ca8bb471437f816f00ca018c95e934ca8b751546c38371289e492c3088cf114ba0044a2cc00d28a300f45d351c3a386514429954578c221be437d91c5221641e2a2ac37128a71f8c8f2544f88c2454c8ec944f27561be469085e3258a5146033933ca89f11845ab80110dfe14dc461944d80ce4d328ecc2fb20da4cf23dbc40b11910dc63db880d06e139ae0088d71a5ca3aba1b8cd870f6e1fd41b891d90fe635c4735944b890a48eaa18cd0f116e1be2735c7f31ae250c473584aca3b3021c17982ed25fa3a4495f86ff00fe10040b2852723b139ae3f98d711cd550fe00685db257d39ae3f98e6b26e94f9619a92c6a57f187c95f4d718936478c24d8d711bcd0dc61b893e5287d51269f38f1d86663c72a23c6750cda1acc5c5491ba12a1d9c2278011001a246c757543f8f6e2034a1f5445914e2b9aa21c48d0eee4fc2a20c61726e917de2fb8cc3197e248c65d5131a2623032a1fd42b0f6d50f62b590c2a87716cc27c8530a3074f9c1b34abba0a22354a064371a8621edc3f98d8706e2129c255808725fa3a4455d88f70dfe063c8c1816ea8730fd461d543781b2035c22f91d985a201a255dc7b7101a2aea721ce4323b224dc62a525190a631d272fc85319712aee1b88abb286212ac17682fb010e4dd43b291b712de2304a144cd1865a4b8c1c44abba8620dc425580871d22361c97e86f886e350c43db87f31b0e11a472f85290c220b6c0a5910b19a2242c3be87691d3e232405a816f00fe2aec5568037007228cc550818b094a108c49c8ed506e2) (ReplayFast.packedGroup 6 0x19c49ba47b7a982518ca4f88bd06e21df43bc8e910dfe51043db88f7235a23c46a7818f0aea1b444838e61200a14cc4198e95119209640338fa1055a0f4417e827d14f11edea0f85370a6a2d5c033881d21f622941958baf0f6d5306a6094c91186184423088470c2e531a51fca3f1839536e42382f5109953664698c1c9fcb3f943b494950df21bec2ba857308c21f440db9456a9af228483654d584a2084aa69c8a1296201faa64d4c1299a5322a68cc391e8a301aa67c8a1052e212255bceaf001e2adaa66c81d20121f8ca6191c50a665254423935700ca22740e19004a997532c7ee54c9a98222f441985750ad6530ca62837129924dd4a65c7e3201235943bf8907174e21241788ae6a993530445e88330aea15aca6194c506e23f749ba54c791324dd2a62c7e3201219b46a4877b1e924adc4248809052e2e3aa61c7e3201238ec29b846100ce21348b690612699530645e8b7aa97f229412c8808a97b245ca5c86f8a9771d9473a4e9b9d360b6ca51864ca973177474854b7985211dc60754b588520fe2a59c671014e2c6aa58c7eb295f418442441038fd6040a45ec8bd102a4122a56c1bf02d20e34105807ca957234c828434b871a0e141a58038a8831be4a5186fea09347144438ef8917b22f4a209048a953231c1c68385077a3e9aa53c8d11905529616d91ad2947070c88554a191921ff41c6549f8df23a6c230468797861a1c5df51b191260c648d8549784c60e32824d497117a0dc440a91c50a6614d4032935720923d9c0e180b524760e341318ce126e9441e6508bcf0d2231da59fc149167e441c0a2549d91a63092a4dc6a11b9d526661a84711895525e40a9495a38a14cc2dd86f8a00730f42388c52917b22f43089002a91b089460554638e6238eaa25c77d0efe518a802c00d02dd3f963938e3a9d371be4a2b80851d2122f61b88815111e4714299853512223f5448b806500ce4d5c45e877f0efa05bc009800d0f6f0ab417e83fd84c6379a1b8c7b7101a0dc21bfcf0318810dc61bf948d200a0dc4a4a873116f60dfc3db948d0c3a13f41b89495131a4e6432390051b0e13dc27c8017105a512ca4b84ad087e0ff47f2824111730f3c1b143fd86e252549cc837f0f6e523430e84fd131a40146c384f909ee512c3939497095a0c7c3209063002e00541fe8e9b1171525e41682ed11923f941fe544b893a512ca428d230bae0042a4ac7b706e216eca49c8190a7152463b385e4a91b1edc40683710b761edca43c8190a65418e30893bd20c619c27f2c32f290d1ede7f2837f0c3a40146c384fd09f21edc9f2d23b09fa4f923dbc61d290a1eda45cc61d0e02103420082d1117e22e2a44c73116f5401627e84f90c3a21348f28cdf081a1c040e49004a90b12743be80108f6f1edc380547f931a48ea9f4c29d109922e69f482d11ea622e42f28010a897127424f80110efa22542f24fe59fca20441b885bb1fca20742994fe5a90a0dfca258fe4a0c71ddc7a44fe5a0c652141b8947f27321cc439386111c9e0dfc2dd9489291a1fcc3fa948f1fca018419483fd1c1d3f967f284ad1b0f07246c34fe5810e020c7f2878d1d4601faa47c8c9067a0cec58d548d86e20dfca3f94850e62418ca44861116f61f8c03084ad11920cf419d807ca913184419a948929171fcc4645489866a23243f18b7aa0c7202c1b885bb20c5521e19d8240a90b0dc4a3f87310e4e393c1bf849b0916127ca429487104625d46f387792906349448749339266328c65f893f18a5521e1bf849b06e2393ca3f849f290a1fcc296804d0e4e122c39981f50c8e16ec3fa8abf07c205246f386110ef2282c726866ea90b0dc41bf8e4f0b764824a419040926724cc6288939194124ce49889331891520e3bc90c2957f0cbc55f547f86e251b62678e3a921b1034380445f838a3d221fec40907fa0b421bfc37106fe1fcc22f91e5201e2034486500f919634840e48010921b2434a20900e9c9f1904727500f921a117c1bf87f306e2133c323923b23ca4024a3693f0921b117c1bf87f306e22434406900ea8fb253c6e9490d8dce2434423544f98763d14604500f86e2117c465900f06fe1fcca3e86111bce479425188c928c20ce4a0688cd2291232e30e88caa87b232481f833300f9403e22f837f0fe647941b886171192232ca1e8641273219bc0e280b1201e00e2465c0150b2a232aa1ece411c9e50f222fc37f101a117aa21d443289e327c4958c48a89f24a44968c4ea887329465e894118a939a665c8929194112be4938923189d117e734837f08be13dc25787f3289d50be3968068a5bb07243bb8a5d25ba004222fc37f101a39a49ba837f101639a41b8947d0e624e6425781c90dca1fd43f9877714ba511417d82f305da2024168870708be510c91d4e6986fe12bc0e487f3285d1ed673487b4a4370cc41998b1aa42701fc9f844af86e212bc00a861d2435390e7219212a8ab0bb41424e699e8a39a27b9c36706c20ef407244c9833606741b344af86fe0dc4a3e84af101a1322268c3bb25e1132691d86410c221fcc7b99374895f0dc4a3e837f0c221fcc257947f0c22361c1b893990e621c9c1bf87f50fe620344649483092651546d984d109920b4410782aea90725d4252948185f6243aa3fc80b06fd12be25084aea8fb0dfc1b884cf901e3902266c4cd099e))) (q (q (ReplayFast.packedGroup 6 0xc0a48dd48f26e922ee625885118991a1e197852b249e01a42088dc705320a7414a816b04a32ab4040906481df1d2c308864d01b202ec94d84cf25820cbc1b894fb04a2205440b91c5292a45b491294e9284652849d78a8714de01fc52a8a35158a2acc343891b01de22ea128c371099e1d2c308864d29f60364a7e91c5106652548b6876715ea0cbc3f3822d04a153f6308864d29f60364070832f0a56493c0348411053a0a6412154fb8c2251b6197948a8e9751b43a553af8ece4ebaa74c76926950946007825123fd530e38b8c729fdb05ac3bf94e88e973fb429a84cf06e21d2c95f92c1102a38729d7c32f0fce003c14f84190de6232270ece1d27d54bbe0b5876b0df93fb64068fec9d17101c14f94e91d164eba7f6c7f50fe6133c1b8874b257e4b04197880b101e14c40328fed25de4dd491d86171da9521e30b87f50fe6507ca1a51ffa3fe003aa1ac7b729865112977c8c925de25d46b2891112264f54a1a88a3275f1dfc00752efa57e1da49d786fd1fba4c3c0b5800f1ae13fb6197843d079a4bba3a5c32f0b66118492787f50822371c55f816d0e960a7414c88b6899f133ca7d8fed28c623c447b895b29fa3e84a4354fd899e3fb4a7d946311e2237c47b8dc50b6653f4308944123593fb6a7d94f5099e53f440c8813238a14cc2dd95010d4a23947dd91c500ca16ec33f806706e20e143fe8801171e21247f6550390a230d2a11d4230215410e0439042aa031844a20864ca9ff098c1c254fda9f63dfc26754fb901a133aa7cc61128820b6c74894f7810a442aa7ac4cf06e2203440c91c50a6614d403285bb0c2219fca2088c90c9a1fe4a7654f1844a2bdaa76c8df1221530619683bf25e223241048b3aa89319e46b353599dc24d62a05d0a918b2502c63552f9a98232228a0ccbb0e2e327a51cc36706c20f54072467f918e1bfc8b68e608ae7253497c44cf8ae619fc51c8731099d3dce22c8f72947319fc2dd87030ae61fd43f983710a16202c40788111c82184432387271c1a53c40058c3b197e330465c8c6517da32842f98a392892513c604922f26ea234c5668a47228240dc1e194eca283466c87b9140947332e46608c3b17da32fc706870318a211c4a7a944f14723022a7aced5247553c62b9880b0cfe1fcc1b894291fba22645a15449a892460c1988a86a9db120c73894eca8eb23b4a3a8c3f17ea2ecc61454bd91da51d46198bf51f2a30a2a30d475297a2fd29dbc0fb1e913e5e4768f9710a630e46d58c4e9ee70cb476a861f1ee5489630b87650df12d7e5af88c88cff15cc405867e8d170e14096838c8d0f1a1c912868b18b1425e615847118813c3e5188f49071519fe33f923b212e4edc33f857329ea185c3f9837128c204147878038a8c353c4670944528c20e32a7ac67f26e953ce0578038a9e33ebc131807f06720e32891d123187d360630b8d80a9df30f461987171859508e0e39422a95b0b2410950978ae619fc9db9097010a3a44308916c9ed73dac660549f837e19d2a11c1bf0df9425e91d80851d22020c3fa87f3101e425c03e81690dfa1dec9ba53b78cfe4edc91d418b831639829aac59326a9507618982d0a76f50742b987f306e24edc804943b2846527c42683371f5e52b40e386fca6a7164c9a954ed84c200eaa6fc32d07760d82a0ec80f0ae54f6e0c78e60a76f1844464833706722bd233fc5730fe60dc4a0e88f70cfe537c9ed94e7031e4edaa73c6fb0dfe1df474854dfa9be19fe2b9941d11e223dc3f983710c2e187c33f94e715fa53a43be8907283e1edaa75c8d519055376463838d1462537401d54e9922e52e437e54e78c2215cc3f9837126a2203ca4f467f8ae60dc433f42bd857a22caa72cbc117be42d4621541d8ae60dc4a0e867f8efe3f749ed467d8cfa321c63b867f179d19f633e8c6b0d162f02a71c3f907ea0b7414953db8efe02143fa87f31d221be446386110c2e187c48b807d101e2004298821300ce4f6aa67c00d02c6533c03454bd886630a2a0ed41d0c2252f4a6fccf106e23f743bc94dea97b15cca0e861106e20b6ca7194bc9fff063c7ff54bd8fe62324a5e80b50ef2379c19b9432a9c7202c2b954e187c204faa0ec57306e2507430b942b26a2537ea0f94caa9bb231c12e838ca99b24c475754c9a69650a2a61c8c720b64bf2a0ed41d0ae542468488b98a98331fc38b8c6aa93f50eca1194db001d484e3be9212a83b1fcc407943b0a621bfc03293b79cc22322929cc4f08d630827f2d49f182915cea6094630ae6187c3088fe500fa185c9ba846106e21dfc37e81bf1f5e379a924d24917cd3f962b9861726ea53042b9861108c2518c30f853700ca05bc37e88f12402230c3be88bd920e1ede5738baf161d15cea609463117a1edc042916d1d2216348e288f715e615d42b988f11fca25cc3b592530df53f96a6094630f6e45b40428e910b1a48241b894ca8f6f5304a3193b71fca1edca0e94568f6f530c3db54c7814e00e2a62c8d51845527e2358c42a76f1edca609463117a0dc480494c3299a20cca2b85750ad65314a65878c8f6f5304a31949f0f6e1da4a0e4fcfa76e30da53ccfcf18e11edea609463117a0dc43db8a7911ee3a6c16d88f1031e15d44b98e61106639bc91789ec9d2b30745abcd69183d29e63db94c128c614dc29a8461240201942ba86ff1ece) (ReplayFast.packedGroup 6 0x14a427e84f7002e005437293752896225c464904726a70cb46f35047a2d20cfa175c0ef0e620ff42948fdf16f60dc407786e9273216ec39387310c820ff427b90472906507c14a8415034a25bc175504786e203bc374939924ae0cd46f34fdf87fa03bc37384fd29b6507c9a980110efe4dd2727ca851dfd0ff607786e90dca0dc42678e4f07fa3f7ca318aed2916521ca364fdf8b763f7c82385369fbf1ba472786e527321c9ca439257067a3f7ca1a548786760a6420c543580fe512ca094fdfa9160ceca1a43fd81de0dc42678e4f0dca3f7c1fe946d867a50d619a8b1b1bcd0ff637486e50832522c14e93991c7503be07780150c3a13e427e83fd06962bf44099342a8570f2ca1153f5a7ea302a57ec8f70dfe45b4464840515f9507e3bb877b0021418e3bd86a520c5506e2f188a6a82b326c49a8ca8a7eb319c63c8bef195a328c3ce8bd0a7d7206402653e5931a3eea9e6d3d5002126d64da8c5ea75f306c38b8c14a747530c64e5343901a2dea912cc5f18e21a545e443fd81de0ff427c861d0df138266c09374924f38243e843fd81de13e430e801507fa249c37f916d265146de62589e3989a214462742eb89fa13dc3bb877b236e0bac008492781de13e427e834b124b50ac8c744af895e330465c892b18a112be25789e28d0f1a1c6608c51125a3282343c687124e24946244687994a24fc62a43fd81de13e430e84fd22da13dc343877d0ef2004445283fc8d0f03bc27c861d0dfe0594912934309fa0d2c34392ef801645fa964c2a923cf0bc417a88088d0f03bc977806709f2187437f8165244a4d0c9ca92c909fa45b427b881711ee101422191e72836021c343539d97f608945ef51e792ba479a977c0ef09f2187437f816525de48929cac8f70a4a4f329a1c52725df4f3447b522581de13e427e834b0c3a1bfc0b2916d244a1df400892ef26862dea9c0d4bf10654d0e077861d09f213f4912877922da1df400884f7112e0ff61fe8808a5df149c0349429052a1fd418a82d1080a522a950d24f082148969f280eea427308c23b8c50a4031874a3f4a35852a28d416851ff844a2fb28f3c2eb23cd333e667839d07422f6a8f3c01106463f82175c89311820bac404514184ca41227f0c5d50bc6230237ac8d3183d0d2e30e916d26aa536c0084211926a0062077c34b099e1bd410880ef2862347c18140ef84221bd4077834b099e43cc95f86ff080a3f84478894311be256418194129fc3133c1a582110dea43cc37f84052282522c5bd4af5a9d6307a108c6f501de0d2c267837111ee0844a188af506764e8a108d0f322da204c8f3833b1fc2104414f82112092003a8f3d0f3257e50ca832c21111911bd6077834b23fe1bd4077834b099e0dc47ef9065089a112c47880691286237c4ac85b3282941968a08371099e3f7c8f3906523ce03bc40c91c48deb03bc1a588f70dea47fe37c8819101a47127f6c40f10991bd68a08371099e3f648f390650dea3fb28f3c80d01dd450640980eea0cb4afc9f54fed88260cf49f54fdf97561bd41044f6d918a1bd47b64fd986763f6270ec4071099082619d820895eb1be437d85b302ca01a2077c4cf06e203bc804806115ea0cec152800f1b2b05ac20c4af581de133c3f1834b15ea090e19e88c881df0d2c7ef84cf04862054a4a91c522da03bc40b92bf06e2365457a853300ce09147f64d95902a471495f8d991b2a223c3bc8945283e512c5d7807e84873f7c1a584cf1c3a0b6c0b6929d048541262ef85e3101138767ef834b099e03bc29b853508c24804033881d257e45b437c82451c3a090c7f6d38106761f9c8ff825f001d38763be8fed118a38727f6c2430fce47fc40087b69fbf0d2c26787f310163f7c16d816d1192101419d88f728653f7e40784cf06961fcc405943b257e45b437c8e1d11923dfe19d8e489c3b232419d9212869718441a58a55901a3dfa51ac27705f91d2ea468bee8697184451a853700ce480423092c90a6a187c46384cf01de0dc440a881d048a387447b84430e963cfc52a8bab150e00ec1a588cf23cd2956977861f11863924a1a876714a91d2e308853700ce03bc29a881d048a205490084610c3e133c1b894cb0e96090a745c85114e5387651a86110a6a2054230861f1c3a133a724c07f010201f4a224a358c3e2bd451a8611101e50ec40584cf175650a2562d14118e9295652a88c711861bf42f284071c91295646388c31002178c10984070df91d2e46388c31fda1d2c7f093b123fd28d630f8af5099e23dc308880f0a6216dca1d880b0fea187c46388c306e22eac3a58f3f25de521c3b386fd080e084c401880129211d2e46388c31d16106410986f326850826152841881df133c1b8832f0e9603bc2dd86472732493c7ef8abe81df1d2c30884cf065e4b04077946d146a15d432288e5238a14cc1b288c9257e019c104823f14a24a845564a35899e1d2c30880ef28da4b04197864d01b2204c18193ea84a34fd45c340ef899e4b043a58611065e03bc2ba864504a2471495f8d05273a184451a46879fa61e32128c7f50a5e2afa077c4cf25821d2c30883710c9a038406c946d0d0e47148b680ef20923da43f3807f04a103be3a586110c9a03840778371099e4b04a3680d90d0e52548e2916d1066073c51a803d00fe2ab404093950f1a532c8324a35865e)) (q (ReplayFast.packedGroup 6 0x211aaafcb7f08d64142aaec23729bd556e627841d180d55662f085dd0a120202aabc95522114dae2f0936aaaab0b1c67b54cfa962533c03f55538fba402aaa8d39921f20b1c424554f8f96245aa95c91305f654aaaa6c1bb038a051aaa5d4692a9323b47bc885f0846313aaa3c493092a3abaa2bd4572a65551624f807d29eb187ca7a55438fba431aaa0c1bb094954fe2da8700aa7b394497a81c1221554cea998e50aa771f748f28849064e1fdaa9cc9452a6f22244875535884627542155533a2164bd2a98c00f00222942704c6e91c1154be00a85989d8740140088ec2aa5b1284488552b89463abaa94d4fb00fd0d2e3f4859506953df6461816d1efa4b520d8c0630361549e3bc890e9657187459552f999124be46228dab185d5496747897c8d3b21445e546978d3a1a5c6375523853a4b52a90d3cf11e5547e0b68080aa3b214461b551b8d7a1922a8cc59500fd545e3048576a66f4cdc4785515854a084a90dc193032a0d8a7ebcfd72435544e2bc85bcaa230cec20b550f85d22302a86c7f11ab601daa85c2f308253b4e37c8ed30df9542614a8410a48f0044923550780260392a82c6110c91389657686e70dd2112c14e93e9118a105a23ec46908e211f46288c2315e60f04712471b866e1c6aa70c445046e0cbc1b0520181021662391c0170fd21c8a8c8c33d240246440064a25944a16344264a25865e28940344a5794ae5382a7ec16b24ae4eca486c90d109553ee3f59056a9eb0cf490054eb8932125c8a454e199ca17d40e987a6a7bf4e649ef514d801a45322ffc5ff0b792c1ea708ff9160d53a66e288f6a9c3104c208816529c12cae3f48b2aa9c30a7403453dd95da4f72976c58d0b791a7e18392ec8d070b1c34140a5814a2f0434f8c56a83350641c354cba68e2f92a64c0d925e9530e390871f1cfd4f1e07b803899a718446694cd99ba2336469c51c1a7664e648e041b18c2203849e341a78362069aa3fc42907e5519e1d683b7176d069e0d38124a8cb06943ddc3350f75484e9098cc0a7674e647284ae995d24ecaa31c77d23d950be205858f0e01507e24c8497001d4b5619e92d4a78f4e643284641865e05b43208d0ea6a7187437d86f902ca1624034520182da343c92b84130e024e64900819d0b6a1d421b8cb2106e208f28a4c00d22914d2e30e861f00f94b164638418a4570cd491552018e5250ba863c5931116211a81ac49700193dee324865101be1b42175d42705d5382692b939895d3163c040491b8b1e00423f9c0671ef50bae17586748c831c042da924f08c3371c20b82f305510dc6167841485d71f7c3f0803881df03bc2dd8461101a0bac81a873110260dc43208fdd16f5190623080ef0b7640d440682eb24124ef43988813278d118617580ef0b760dc42308fdd261e4d2c489891711461fe4a5c864115da1cc447789490fe6518c29c80170c3a133c40e90c7055e232419482d126a609023f9c46105d60dc44898641129203bc477873115da3f7448b94b911464d2c98787f5101e20447208329002e133c574464186e20bac2308fdd2991133e30e801102d61c02230c0ef08c2190426784f70e6e187417584f90e023d9c00a8e088c8303bc230873115da0bac2dd8371291a190490485390aea5192320c37101de1184576948d0fe651fa230c2eb01de16ec320920908c2133c00a861d09f21c040c894c288c303bc2dd864124120baca33864101de16ec1758461258a14e429b88150c3a507a320c0ef0fe6480430886410a52246c2675201901e1fcc17580ef0b7650ec29880150c3a13dc38081912402530e7b38e099c1205baa0fcf3b0e5a507c03454a198a210cc6045493859223ca825d04b2245524602694e0a91b231c3769256a91731bc2f98c56a9071f0c27352a1957e0cbc16392a0a79b00f401c8672a0c71c04a439257067a22da81ac80d29253f7e64e894118991b96974941d28850bbe164884c85d70bac40c82ef05d603bc2dd880d0a710bbe9e687790eca03bc37486e506e219049cc82ef0a42133c92b9487067a504a177c0ef0e620bac9e682ef0dce16ec7ef9209257a40d4831544b97d632ec6548c39180e2f3411283ab15ed4f5e0d28414a79b0bac077837127ae512c576894311e6112c9e694f4a8974f5c3bf877d05de03bc37385bb28963f7c9628537206a0042a25c2ef27ae3f7c07793990efe1df41b886e90dce512ca7a801129ae2deaa25d257118a507e9f48b7aa7af0bac07785bb27ae1cc47ef9492a83b256c57d53d79fbe0bbc9e3d1d1210a23449e38c84a08f139c47084e0a06b536c5bd4fdf901a0baa1fec2c905f90bbe40982eb81de411c395944b0ef20bac48c93d685d73f7ca25877906e203bc374904715da0ff4a0f8d1d206a1cac17586e50ea616ec38182ef25dd377e64d8cfb193d0bbe27e84f7002e00543fa85232916479ca0e833f22d221cc17782d100162bcc6508c77197231946608c3b18a23c0c6ef8e56a83b001c6e2941d12e5512e1fe84fd09ee512a9ebcafb0d0d4f363be877f2799248e49193d6a8db24ec627544b80164dd46f38f3d286b22948b44d1d88963472823cfdf285240d607785bb05d6202c40a853885d73f7c1fe80ef0a521cc45bd80ef0c820ff429484fd09ee1b942dd82eb29061dec91d867111920e0481a42eb9fbe03bc39882eb07fa) (q (ReplayFast.packedGroup 6 0x16f49e74d699ad23072b13c5d90e012bf657e962591ee588e2c493ceac430b3c1224ddb9bb632ba711c0ff1c45587e52e8388ac3b00e401d83889c4b185c19d833d16360d2c7128e76ac3319ac0a0522ba4564fa2b0bc8d520a1582611c8f8e9efb05b44618f7d2c321c02a91d31f001e47a4b04530d865e1124b0b95231ff200ec03f807d00724c32b0dd49d198558662c6924eac2f2bb496055458efe5512a8ac7dd065e08d4a8a561581de1fda915c6ef0829386e51880111e9241449158e1aac27495c154430588e60c1426056118be634dc4594995932a39fc022822104e9583e3bf849f122558360eb87a4ac17074c3d45529893e582298fd529067a05b498f560982d60824041877f2a8a581e2ca84ceaa53228415195290fd21654427490d8efa4d442c9889f1a4e4eac486552191e21cd4a905605867a3ff492b8ef701714b1e3f492c6ac07020c0b586fb0e0216d480a87f30ea2105c0cd91912c06166400b82a8ac071654152807cabd3254cb0194631e7a55e4af4560392a6244ca319578ac031b9ca6b8aecabff217c61e55fd91aa3072afdcf2b1e0557e61238ea883ab0f1c0ea55f792b223c2afacc8b123a3212af9cc4b241a2f22af8c8d1187d3b162498ec4abdf235461355ed878a124478755e5801a0044af255eb929657a644b891094df0034008800f14dd579e4598ddd20cd57960078ac2abc7375483855e1883a48348388bb4abbf005400b833eabbb310c49c8c6eaaeb11bca164eb181923ac2a52c0c90c5d3a6e3088e9a885b219c21653a78cf24e9a0bac01302e9435634d90d49c1725647054b058c2e2c126ddd5751b753dfe19e8f7ea7371cc4a524043811e010a05ec4a101792a3e0e48a8ea31324ac8c452dd8aaa4b726e4c3d11b914c6e19c931aa5070dac9cd4447888e4a0a5a7ce9f169d576e44c87e327f735946f2890f0f064feaaecc95d2baf0c2458488f0ab7f22644a69517921e1f8c3b9891103924fee8f28ae6a217442c9fd4e9b9d3619227b9c0631ee546460b69190a59b24e496653a5806e545a0bad3a502e943564a090d4aaef19e4aeb4f7f918a3dfa230c32f08c14c060df9300a94b529499254218c1e5082a3cc01128f1010e00e8042817b229405e511f8fce447aa04cf492811554615293b8951f020c5474e638336398a8dcc96923713a063c08e80a03f1c6480f54f98fba5542950c0672541513632394f8a5bb1f9496e500f83925132710c7e9201d017634a805c85c7152c17144cb877a38820a1c4cb028537263078dc8886b24dc21a4b538d222d4a4f3c91f13cd42e638290b8a6d31de49b44ce184c633827ebc8c71fad54a64509528aaaf1dd4aab42eb91860baaa5dc6a1297550fea1f8d0e9197232c32d5485839252121cbc331072d07963ba81e49d931f9c764435f8c1e0d7a86ec6ad21b94d5e3089356a55f1a9c9575283865a4a0a134c4d304d133fe1318cfea0970fa48255505896256faa36c7e12aed4f6e3b492fea64b1cc4a82493d927a51b2663c341198d38a61dc8e28a4ab177c92a46258ede1892100c331040149ae0439324a27f191c93541b7880a4f6a0c5c1b703153e9e0db913e8ccf199c7d34b1789f22c5aaebc0c90e323582aeac1d30f49574e2518ec2aba30c3425f55cf8142538a84bd09718ba31045fc9125177d56b623895acab9b019ca7455cb91ee063c22e55c988e2434a6edcddb1979571e5e98c0d224a3152a2dd45b197957166548c07179a318c3ce8beaab5356a465755afab5e301aad6d5ad17f9570e6538c611dfa2fa288dd11b18494cee637891f18f5392e6d5933b1c95570611c94dea747214c9d155bfab6e0e6c5db55bda9b656ee193884cab73505c48b4d4d8df61c042da85992b563532adbc391072a2ef2adac85f28953c9e1678068960b0cb430f861d1e4e554c58255b38152063407255b19a2a0d8aad6cc2f18d631fc62295ad178556be5fb8941180156665f58c39180e313caad83a52b31434e8698c74ab5b250489255ab802a187cab98700ab5330346348bf10f3a2f4aad3cc4b186a300c6578c7119362f2423891249bb722a4a218c0d18d231ec62a8ca517a614642f980c703b6376aad2c6c72131568e4688c84ab4330346348f8b17e14bb697694e8ab3f454c769551daa3a30d2aced045187d566e18593c2ab33321463a8a6317991e263f08788aa2f00f40409516ab2f53646575595865a2324ab4850705724d9c6d655938c221c9c35b8648ab23214c630407b866201eaac7d4c71675563628c8c68ab1731bc49a8c74aa630034a985589929e38aaac3c21501764bc2ac2c85919612cfe06f83d50d7e2cfaab2c6c5213137c628c836306c202ec10a8df0aaa7080c01d5403802a0422550d539154232e4650894118a25594abf889f2af12a86a9c893d28da5594abf88a1113e1254007800d0022500c550493f913e554a49ec93d127e327aa36d46d1891560e68c9148ab030e4c60453678df24d9c380557f9292244aabecaed0dd6040aabdc469122d55e62498495229155de11987f6aaeb4ffc57655738bba16626ddd2f51b7623daab8c8f70fee0b3c22e556f80ca1662ab6cc9d03b62f2a6a6c0170fbe3532ab5c7312a65505e0429416aad3021400a858f02de1c02ab3cc1b182a2fcc86d8bb8aacb25244875563953653a2ab0c8c30dd6) (ReplayFast.packedGroup 6 0x479c57e8d1d082a2bb498b93ce95fb418c3748afc836f25643958ec7279e06dc98bc5890dfd4ab67528059262e231c30e86170de650ac14f808303921064104820b114e4ab214fc00f053e106417d88190ab22ebaa15d3170c2e187c30e8ea500b24bf4592880d28554c5e94e8f691d4a0164406934300c251e40b5931700fa165442380ef0ffe2caaa15c76b28f150163bd8fbaa62f071c0e49604a5cf23b442f914ea593584c20c4ea580b2021c824881b1d4a23244c6824a9d4b021c04288c727561bcc1309316880310045bd4059902601643f187db1d4901664098058a02757f46404243a592301a02cc059048653448099342a59331d4962cca9179a2fac02e8c62a45748ac63a5111abe631c2809c89b2015090e409805929a2090c9a14ea580b253445bd4ddba22232ba121c05904864a7430b94d11bb6507c7dd45698ad21f426edd6512ce1090e02c94d1101a090c30e94048487203402c94d10486376c030800c9bb72b2444e947895932b245874243ac9e090c03e424582da0914687405990260162094d0151d4a022e032901280b304a4043808b11861f943f387e3010205b468787010b6a01643a8c7f30ea20aa40ce92d480b304a404588c30fce1f94040816d0e0217643ed8d0f0e061f8c4628087010a016480e9521095a509c40d88190ffa2384a05935d071203dc6ed919191a23c0255bc85118c51bdead086ed91a23bac842408b82521bdc04593430803164c44d8d2681171bdc19d88c90802022c3768ab68803016437b833b119204a40438085095a39dc75184010dda23da751cab70df939de2ee85d91d912ade19d873515da4f3c512c299082d1bde02c81292756418c464942f010104a609488c30fc63dfc37b816d048b54fc751412980b204a41228489090e003a122ce77101a2dec40c880d103604a419d8017002639dc15291910c2e2adc0b584172aa2200410982cf144a09128c8c33b2ce23da4b0141299cee20345bd8e772322187430f861700fa04a28c8c819101a39dc02c919102d605b42068cf72589464640c880d1cee016438086fb0b6a16543a891e50336464403e92c5ac8a2ada73bce770fb659ba73bc0591cee0ceca0f8fd31f75422617d88a69cef418c73b88c70c3a4bf401c803b00fa5074a9084ad11c20e2273bd0631192263420587011cee392427f92e7258939de204941d1cee212403e9320a0c7187c121405990260162674c55319d13dfe3ed82509333422465646f78fb659aa094c61d1032203455b408b92b6022a02cc80d0252185ca4686f729ea3ceca238999201201624ccc1290c2e1bdca7a9447101a3ceca468f7f00b301643f98e49057e14242da8751259226627bfd4f50c2e5944030874f8022003cb2246f78252523430b880d0e6a4f3c37b85570cda19d4357874f288e50aa37bc7350c2e1bdc3f18ea3288d1bde57687350c2e38744c68fd31d460cec7bf86f7057e418cb36548d8c2e343c37d86f7288f1f943f396448def23244c6833b057e511a094c6f7025223143f287e7010205b4a7a8d0f24ae2bb2094c8190dee2034094900916f650ae8048087010a1cd45768539291a232419d833d1efe55642a9891b2c5d04a637b942b0252203437b967316f550ae04380850c3a246c37c41298dee203429a942b02521764b14542b8dee343cb398f7f010250ac7dd567598f631a46068bf117a60174657542b84c23b247d783850bba50aab39cd0f1136196ca7d80808def203437b94f504a2206440686f716f653d4406965100c2004455b5671a9f622740074ab78ab21edc44e8ab68def203437b966f8fc659ac39a8ea304a159ae68782508def59ac37b55c5ab8a327ab36caed291a387428486ef1a3a4b16453940ea45721d463946f790322c1c687880d0c1659b4463861d0ab214d47248d95114e4b1437b96289b2b20243db820b1b29387639a93cf15da0a749154b07acda231c583858d11ee387437e566d9192347c47b42518fce1f94128566b95da52349f2566987aa34c2b33c70102da102cb2d88c89e370f2478d56658b1216f2972c00d25c9598e608892b184159863ef87e100fd597e622965d91aa3042b2dc7df0fc202026fec33d1bf9596615187dd10915686ad08caea6a731e46568c6718162fbc02e8bd0a58b4d4c96286faa6a7343c14f829526a601fab2bc7dd27d159568cf8bccaca70e447395651ac9e05aca7a820900f9593e04180852c0d53464ac952096d72daca68564da32a318ab25d41d16f55926063834cabcb29bc92395e5229a3e948aa879d2a612c5658a8b5d17422672b23cb1116b22e744ce5645807a00e433a56438b2a536ab20c085010605ac03e84cf055216d49eb561f81fe0f2cb0f90baac7f12ac787537d918a0e327bec617065e23248ba803d02da3df43bd937d001a02e41ac950aac7b1f8402c550baa16105ab1dc8d3182503e607c8670ac73041c7a45175867645d2859d0b318ae1a445df50b38d1a1a6c5e05097a12e30aa7cdd0b31899350620e868d14562a0488084bb1a823e6c69b5635ac6a34fab1bcc2b252a2f62b1aca5d1b5956a663d95a9194958ce5428a10ac630aa420a50d98e02436437d556d91a63a52859cc9d2ada42cc3d4562f8df2179439a860cac5b32746588c61179643545f44f1b866a125c78d562b87220e645ea562991ee))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6e18b86f70482184400a80170fca33a426780110b12583c24f816b0df64b249d98731065e25d40d2831b15710c5e308877d0efe3dfc18b87db11920cf451a954500be35c251ac3170fb61844464832f067a090440887690efe1df47bf904d093a4f5403f8f3b0a524bd432486d1027604e451a8975012a10fc18984e0946b23dcb119628862f03bc3bf877d1efe0c5caa293f8862f09043bf877d1efe1da4308849d27aa3cec18b807f02da4b949698648862f09043b48611093a4f5479d8833114a41343f294bf09fe1bfc0b2962912ea16f40d28317146a01a279dd3990e5e1cc4374829527ae25d2587cde70dee0dac9a2849b066a228ca7e8e1a83c30784a984ab995721b441414ab983c62ae2120c8190c2209043bc8d2d277a155c2aa8b0f1cd622646828fdd01621aec25494b09cd74d9c2cc90d900ca3d9a587c779277a15542ab86a50c224a74587824516350906735861104823cec3f18899161e447c3be877f26ae2b9c9fe91e71091447e44c87e31fba40144658559174e447c17b940ea6af3cec58786111a0a22643f1877d0efe2d0c7bf8ae70ca251040559518961f184468288990fc645d498f833d2a3e2c3caa29606a697223c5bd52a383b212f28e0c33d1c112afe1978abf088a0b1c20b4f3b901a204c79d5005914656e279dcea526950ca664d8c5f21be2f2215cc88f1a450abea7392a284831844a9582410fc622646829185161e16547a64241901a51c43088241238a0abc15c877d0efe4ff419480650e5e4d5ca80900511c658c2194c533257a50d4aa242b9a38a525479d82b911c2244a157d1c50c2254ac1b5898d0fca4af4a4a872f0efa1dfc95f807f1c3509061df83c907961844a958e6b2b2653d412088e325ba58c415787530efe55140068fa516fe491c8a68a6f2a62204cb2542afac624b7430891c11226019c03195d284831844a958241264a192432782830e5e459419c80a7055e1df43bf800d0942525a157c0151cd6184486c95ab010e348c1578329286d53d61df83cb06d6126c19a94f511c64b74b0796311c3553d630893250c920a0c70494f4a8e3203407786112c0a584c9b7952b1cd65654a38877f0efa1d4c40d881311be58c4aa28fa516fe491c8a68a6f2a620034b25d0d5003158c625093d4a8e33ec4a3855958c22193caca96310efa1dfc81c9635050558164069604aa570cdc1815201a4023faaa38c81311be4b744898e9f121e0ae47d984a328e254aaacac6112032193cb188283065a5654181961cac630ce48c280a72c5f1ff41c456138936263419a87e7070e1f345b992c8ac0b426c4098ea4a403246c73b9200ac073ec44518801110a3b0aad0cc5317de32b461e8c0b061655be1129569883a4f0aaafc3351c1155662508916aaa30e945da51c18c224702aa2c77d0efe0042a9fc4332ca5547e308877d113e164c80587010fd2547aa73c1f50326065c3265341aabe4d02a68c015002e0cfc81d548d81a6193a669c6bf01de334aa3ccc7f28a3235460d544792962deaa22c77d0efe51e2a17d1c510952af674f8abca857235464054058c221944a2080e30a0e55ba9a5ce9f16f54c5e76c8414a5cb1844a7392f49cd7253c95690b125ba00440068a31001e514473552dd8efa36ca735c94f21624b7440992ad001a003c73552dd929e3a7a956c94f0efe44226e6cdcd1675418e44e884e9e771c0437c81912ad106de02c81b70efe127cb078d959fba250c4a59342825305ac24f877f01060214aa292c90c3a0cbc37d81290fe658c20dbc81300b206dc3bc877d101a20647bf8d951e76003281ad62d189940566298bef18ce328c86a8bd09eff005c0078559114a2eba6cac059036e20343be8d951e77127498f93d51d4b250c5bd4e8b98862f7c62b8c711c4b43545e04d95802228c4a988019007a2e9c7454401893a4f520dbc0590dee20340db8401001d2e1e6a28b7a8ea3486c0fa41b7901a06dc3a880590dee36543f287f9170e00640408d45157936560db875100b21bdc6ca801115ce54c400c88991d15365602c88a3275602046748d451e751d4602c86f70026187c0b68d0f001a1c0445185930b0a35143a846f7893a4c3a200c8a31a8a10022b9cc6f29ca31d2128c8512a6106de02c95bf129a1da42b98db329a212748f48eaf00224b9202cc059036e1f943f387e304a205ac0e486f284a3204c12881b70fb61f8cb254251836e1f6c02c87fd04a2365437b8777206a4c6a37bc1b70fb62064712825110361ff46ca935d0fc60164821940b287e1c0c37b8f0c9b2b20640db87db04a205b440d87e30fce2314752950b083636542248b7a9b2b55b46ca8c5520aa3032763caed20293a9625692c89c4b01643b381b7118a3dfc0b6800d2a1606dc3ed87e316f6256439593cf1a5e4afa6cad56d18f630346348bf1164b3bf465741b7902606da379c08300fa0cf496441b780b206dc0b581c90de608249a58059036e1dec9f245398b7614e257ec683082d06de0db86f3283a2034030900928f11bce0db901d268506de40981b6853f3ebc7dd41b780b23a9483181b7002e0cec1818fd30de60a7c04181c90412229c9558d94836f4ab48318059036e187430b94d1164906de9568ea500b22634a0288c900b206dca6895210f1a237c71241b780b2418c4648e49288a06dc3c682bf25ba) (ReplayFast.packedGroup 6 0x94499942af81c61df481640098482002c65c8cb301c6092c2968009062e00ee01d90fe801309040058f3d093a038c125852d0c2200249cc872f0dd220a47048295067a4f5c2b782af05050026120800b18123cf424e8ca1197232cc071824b0a5a184489d92f51f8a19dc35e80bb22ca0bc45e783e3067a029ca85841b21fe09043bc8c870ea651ec62883a703b60e346118009138e28ac5408e6687c71844071913b0d7a14b497a82411e7a127476c88f707c6404218bc6e90e5e4e64071832f157e0c5c222950b0c861dfc3be9545001e4e922b7c6e701c6127455c856f172520a624d955e855f038c29686110d7a193c373877f0ef2090424e8ab9172620a42b88f17055d233e4678e1a95771f6c464403b8ef2038c308913b0d7a14b4a6490390efe1df474f8dbb121623143f087df2cc200ec1c68abaa0c732ec6038429187140b6308852d25ea44ec35e91650dfe0d3c799940500c616643fb8017105208f21f1c52d1f8a0ba497a861122761af48b2834f1e663b640c9946509c220a41f15011848225d4071852d093a3f1417a8910a0173b6447b4fc59bfa3f1255cc6e92732521c55c4fc58c22192497a86bd22ca4c5a756c8d51d2916ae75688c88b4b16ac2d287a09eeb15bc3db45498a921422128c2511e773e8447b4f3380ca14ac1a741e1801e0782761c7e50fce01fa1a7c6110c920d3c97a4e618926228448a4d71aa5245226a6c23b21f1241e30886fb22ca4bd2203c3bd070d017e483890b0e621dfc308931f287e45d4aa2805f11923db442584070dfd347e6598cbf2bd2397a51ac04d027d101e20388f6927b225c847491b9e7a133ea66924684a3252474f424b84824bba09cc93d28e5038e128880b01c604e4aed825112a61f8c30890c70ef254e47ee824b1196246444c8241099e1c0c9cc910323ca5914a048fe3094606ec40b83e1255e41d40058cab197e2fb461d94f11811133e3f18611218e3f7446588990df21bec2c681c1299e2b9a128c0e30272092c3bc8ec30e4e2c3a125c8990fc61de437b900b1a26502209cc2511016038c1288139114622941258779099e4e643ed861101de1ffc9b486750dde0acc9ff8d4c899f1f6c30888c90df21beca5c8f75016a54cc15f949e84971f6c30888c90ef258f419e9645102228d209cc2510fb6184446480e3099e1de409c891b0e661cbc39888110495246e7ea87791cc104e62678779048239e439881388f971de40438557200a509c90042519a3e09420b4c16921b109465bd80e30ef20942267c7790c22526c6bc94bb015e06fc2ab85551a5200f473591e91fa904e630887790df61be412086f71a1e05ac48d9645099e003c4518e7881c7184407181390e4e1da46bc8cf10cb63f740e08559202104e607188990f9604e407794f88273038c09c8d711d873f74730c0ef2a7935c607186111a0a22643f1877d0efe2d0c81685590f6e03bc05592f48f97038c44c87e3027218443e58fdd119652546b890c70ab22e9c52e82f7102e0704251884927660a6c1324d719fba54f4587c899121e3f743f182410e62402c79d8975092a2b9a3e5c0e311321f8c3be831b0f962b2644c87e3159216542ac8fc5174d2b263f190631e660bcc6b247cb8efa1dfc7bf80e30fc6226418d82412702156400a8ac88d731f943f3807c84a309047a792ee81c709046b8880b157a038a125c2411e76184448b87cb223e092c7618e612c4e33ca071cd7101de18443ed88c904a204e412086f90df602d4a9e953325ea192448b815f10023dd403e858900d22c3c35c93ff01c52c3e3688b0f027622126b8cd1f1ae1447e04281c10946436438080170fca13fc98a4d71a91235c279dc8a5261e243c24989749ae335c4777cb7b128e3a7a6b8cb7b0482184412886f9238a3dec37d81391d3e4c94985894928ae54f436880a902760634ae58085122e019c3fc96031dde1662128c251101635c268fc2411a3d3a6e4a990b09d33002c79e4d718482094468fd18f128a3a7a574cc4118264aec5ee42518482094455ec731285109463be877f1efe2ba4aa2800d003229cc55e831b0fb6094255ec77d0efe241c55e4ae98efa1dfc7bf87690272090457487e50fb603bc74d807f25a64bd2574c8a50efa1dfc7bf8769027209043088ae9119235c42ac8d1f0f6d35c63088529161e4bd48b484ff28812ba65bd88a50efa1dfc7bf876902720904308939b11922ba4a5f916910662c3c02f8d1f815602d49724b0f802a14a47bd833e95d3184492a84f709fe5104985413982721f8c44c931f0636402c7ee849f15cd0c6e3be877f15cd0c5e06c8abe827304e41208b0e827304e440586110efa1dfc7bf831727321cc4373831b271e2ae624e91c100fd0c6e44787e5290a551414a831505fa03bc4018508862f04e475f880b0482463a09cc2410c220c5c37b831b0fb658f440888c9067a04e439887271cf2228ca198a358c222324197963d0a52004424f816b06e30dc43fb41398c222324197833d0dee0904a1886f90df64bd43248ae91a3e05ac0b2840b01c600442cc8ae712261ae409d8139099e019c4ba92eb09c10c6e07783170dee184418d87271af21be4687816b1236133c5bd431b848220cc18d948904820c5c37b86110df6343c0b584cf1cf2228c7bf938c899f133c46487f91d32245a267c33b00bd)) (q (ReplayFast.packedGroup 6 0x2426788a5036e4c3c17b8217010e15ac9558ba68ad7021c00484cf114a050c98782f7010606dc10b81631a8a348c5bd44cf8286002c2b584cf092657a448b88a12665133e0058c51001215ac63b8ca1197e1c5c0a184cf0b56127461d8dab158e264c2118c8708d20fd40a594530c2e127417b82fb0106021c10b90d88b57244c48b889712e915ae0a1856b092655fa2b5c1431f62002c2678c870b5622842b58fd48b57002c2d581431e9e133c643917f0c2e020c0438009261e229435c87db05ee202410b88111cd6436438383e1009a19bc88586d28d73185c0418087261e22942a782f713d6085c73545ab82861bda2b5c7e31de514b66198c1b08d631221cec39d1999133e32a8143261e12846f3441f883e25f210bc0150fca202430e84ff1fd5058e3ed93d882871dfc3be8143001e5514006803d02c606be406953114622e9c53988132565058e74c814382c6050c10b81ae87fb2064a0542178fc622843be877922d22064b218558835f058c0a180091036068c6b28943129e57ac98f8779099e3edc10b8c4525f2305c6428be1084606ba10bc4cf0ea61de40b1931f0286068caf58d65129e0ff47db965d214a108c40d87e31142085c38b8dab15a22b4c542899124ce2064574421798362f94235821712ed133e0b18143034635944a187791d0d0ff60b181430012068c6b289432bd631d463c880d1f81085ea9a8a2883471f8c450877d0ef20bdc1798ba7109e206487241438012058c0a1821709261de466288a1263e0b4c3a98e9b0fc6002c5b28ba91942321c63b8cb9197e1c5c8f1836b04c645a429d83fd159a2b4452f8a69150a18bc32b87a10f4a027c0d181150bd638da1fed44f065a52a4682421792923b120a1c77902c61df40a188151591050e0b187e3028625d48f28d64828700240058c770ef2321c65c8163263e30ec6288ca117522c743f188a10efa1d4c8f182630942401cb0082171956050c5f688330616156c1fe8c09203e10748e99071044a283c6e88da91452218413a8b29166d050e0b182631142401c29d84a1263e30ec0048c770ef2321c6508cc50efe1df43a981cf099e20746048a45148629243648f7f18ca156420e8dd114ce2a0c97e85f30b2a483432b87a928822f3c07681cd0285133e408881d19563d7c63243fda9523b5210bc80f069615620b1c163042e253c85842178ef2058c74d90fb042e058c87d8e9b119a4cca0b1c1631026058c405816323c612841d7918e87c7002c61d416382c620343bc83fd190a23541f18c2087fb058c1fe8c4d194e00240db8c3710362fa42678c0516f6250c99b44cf8616107411283a510be4f0c65a846912864f521fec1630ef20ab41f1cea52c610cfe1df832d0f99058e0b1800b25de1de4643877f0efa203c7bf92fd1e865312195d1bb0981058e0b1800b196632e4428880f1955058e1f1816325de1f6c3818753001203bc408800b0fee319465c8ca1181230ec6288bed18ee0854781841d074a40045404311a91631d20b1c77902c625d4b188de682c74ddc0b142ad90a2404a0b1c77d0ef21dfc7bf92fd114a0f8c0b180ef10221f6cab888c900ca018c156832b05fa098c19f8015016a3ada0b1c77d0ef21dfc7bf92fd114a0f8c4198259099e09644648ec30fca23dc7d085990dfe058c22e831107f9133e46288090ab213fc00a93290dfd0f8e452849d122225d41f18aed0dd234721f1c49d07c625d448843e38efe1df43bc8f7f209a4bf407793d12cca01fc19e88c90fb64bba071c62f18dd0026004881501c50d3e26795e884830f8c380405f893e245a01dcb7923de2dd2004c03b0ed2038c6bc86b5001202a49024009801200ec3b48d790c221c9c678865b00be09049f881c11fb9017e04194d2807700ec02f80e30a5614b40048611161e3f743f1889919e2492c128ca5d2412202202fc00900be00ec3be877f001a228407186110fc634145a180ab20f105be6548c9b17922f9c9248b291895017e01d805f02dd06c6450884882df038c29585210a5a00243088b0f1fba1f8c44c8cf1249648243db405f81c6002401d85210efe1df43f188990ad61eda01dc00900762c3c01d80090c2233c432d86fb00be06c4a64816f04a251dca994251848205ac467914882df020c98f816e80bf00ec1a780e28077002402f82510dce00ec3ee94f921f22284add403b8076094437393990012535ca22456f998e3324604425180121f8c44c831b00be002444c87e301c60904308864925ea341440794410156165403f881d041a2d8a02fc03b0efe1df4004931f2a465514518945880771dfc3be800901c618443989325261600eca2085951a0a1f8c44c80ab1ee900ee02f95208013002407191cf1ddd002607180090a5a15bc2958b7b0e6253a2004c25116f615bc01d80090c221cc498594c92ad61ae42d5456f81c609042b7852d25dd15be00480e304822af41a743e38bb213fc86c434f8c22546c483403b84a200ea18bc235244d0abe24e950880772dec01d824b8e624b0201dc00901c6090401d852d157a092a128c80f01c5092e30886fb1a1e05941a7403ba91200245bd80e31a1e3ccc9e840098482092c0058cb31972002401d873121fd00ee1208cb3007632e2004c2410016002412582510e624cca128c24101c614b43be861125ea510415780150b32) (ReplayFast.packedGroup 6 0x243a02fc00912a2251ca14400980be246400481291aca22643f1890f03460c6a094c00900be246409488a12a4e050a094c00900be24640948e0d03c254da094c00900be2464550877d0efe2bec094414380be24640048ee51bcd002602f89190012050c30b8779121e244c17d8b630e9e4daca3181b7091604e20a1c05f1232050c1a792dd0b1e08443bf92ad05724d62108c00d0022003c923881304223aba2c7c9192162204c9ac434f8286017c48c8e0d1266379c2c2821728c60d3a0f0c05f0efa1dfc48d414380be24640f0858502864b74b188813001a0044007924700322504af68b7e828707842c781431a01163e02f89190b0a04e4a318217025116163bf8f60842f225ca9641e19bce50746f3881300be51e493e89412cbd050e3bf877d00be43ecaa29149001a003c923893b15de0062094d149280e491a02fc05f028600240948899121e253c7ee81b7042e161481281e10c2e16aa0f0c05f042e050c0948585103207822c2d009120d0786004805f028604a444c81b71fba232c3f1821703c215645d3940f0993082c424412980be203409441e1801206dc96e894f200904a6094814303c24d2c48743a984c223841c242ab899228e20f0c129288e017a094c05f0286250c6a28913113204a44068b6300be050c6a288991286244c09484a31e9e3c04afe8f0111aa2d5a094c05f0286351444c89431b663d3c10b800d101a078202fc2170286002415586170016328463b805f187604a465f87170b0a1ba48a4858f13d64da41d4810701fa16545438c23179e1e3c3c486968f1f0aac0948585042e002c02f86e92292163c4f581c51faa222467146e98c2e00249a8889f0fe51a5e6048429072a19060638e728b1f16140058ca1001231dc0948cbf0e2e017c61d82ab02863f7444c87e30aae11a4abc8c511b56108c563842b932610aa2c2c00b025232fc65981430556185c320805f0d2e4da42c280850b1e1f2a34bc2ab0286017c320936b1faa002c0948617042e176499987012bd22c1c93d46418556050c10b800b22922d8c6598129197e1e3c2c7cabd1cbd04a602f82ab0252163c2c9855726d1163e094805f00163284155821702864524a9c8cb9001231dc30b8fdd1132071496c884113d619bc38187ed0a76153c33b856b18ca35d47af412980be0aac0a1812926d6243c4a48cc88253002c0a182ab042e45245b19373197232cc30b800910a232ac59b8b630ffe3f5202fc00b0556085c0a18129268a017c65f8ac91966163c44a8e5e8b1f050c10b81290556002c02f8ac91685017e02f88cd196632e42c786e923ad163e19a93452292091677a80a28253002c10b8143048a1a5c09486411ae104a634b800b048a0aac48695e9025222542c78fd4921b0914a144697848a002c10b8697121a35c234bc00b048a413a094c00b0556185c10b8143001204a48a4424580160aac30b821702862334666963d0d2e0aac30b963d0286085c005805f0012452412282bf166f27ac33680fd166d333602f917e961f05ac86c4b0782864dac7ea84910c2e2c3c04286170aae1f2c2c293688fe7164c5834641913e550c73c458f8c2e050cb33963d0b1e085c0a180090102343c3f982a90c823b1c96a4cc9810a185c2ab87cb0b0a38ba374c617268a0cd42ee86e88d2f155c4518ac08d1f1a5c5e0868f178d2d8e30b81c5038209044f5474f801a1d3a094c16b0252005c86c4b438556050c10b8617048a2d8c7ea80090f1e2d0c0b590d90df6005c3f9964096c7127c8f480112c892d0e7a48d2913d52cde40786d285570aac80482ab0286085c4838de6908321046554b0f8b26227c0048b0799e21fcc99e442d90ce530c2164ae784160992483cfdd11321f8c2518ae6908303bca9d405f920e4524b27849f1082017a564c36b09364d44b288e1a920f227c483484182d60824564807d108237f2564ce1d160d241e2c98d2727564f7414e884a8557002c48382ab1a3d2af64478953121d241e0a1821700123314155800b1942314465f8c770e2e1e3c4838c3b1b562b3452f862b1bce128c8a488a32a9e202c40a856a8f1f245c3c78912920f050c483888f268a379a55cc7e71675241e1558975028636cc10b960f27e11ba646486e90e0123364a2960f2b051ba60b6965a8557050c1558949122636cc00595788557050c7a786e91bce23340a18009042e002c6508c77190e32cc6288c3b23ae0aac6048811083a2fb48e995771486241c8a488a32af6203c8538c65145228b44ea8f6f07e620e494a490798122fb48e987db230a3144251891710e6241a521c41d08da0a3c92f90a6920f067c185841d16ca2c744838a2b145a28347b7842520ce22ca483c19f06161f6c5b28b1d09862ca40e68bcf01f63ebc0e58a8702be4db4158906711662aa45068347042a5852203c32d080d233e43c90a08557379c3ed9185119a085c7a1861d05564eac03e93f085570cb43ed800904c208d41098f730555101e07d8406919b050c7a782171bce0dac9a2849b066a228c70d816b1bd2106496493cf040a1f9c75185b30fee4bba414c1db177d1c1e02185668dd3002c65c46b990a231822b5cc650a3232aa267cc6f19d6326a0f0c01103c1085e0a1930f28a6133c0a1856b0c2e002404188a5036e4c3c17b8217121e021c73585ab91be19ba2b5c1430106))) (q (q (ReplayFast.packedGroup 6 0x16dc2dd87d493872b5c56582848af731ec38b8cc282a335e4315411f98d22fe462086230f222efc84b805918b61c143ac8f2881eb03d44a0893518961a4c65640f59032317c2f9801b2bb6329c40d8be71e222f2438290b301ea291453f8aa721ee0ca43d58857119e14543ad875703ae591a07ac81918be17cc00d95db194e206c5f38f1117922e7458890b30caa35744ee80f50eb61d5c08f8151148e2aa442b88cf10aa591a0a8d0f71cb6215c28a88da823f3c445e488190e0a42cc7b040f5808217cc38290df0db61b74540857b0afa271c5238e5b147a29044e1885712fa075c0a880c5029a049c08f839f01e9006e3828f11103242cc40d865500362c445ce8c5f195e2f245f385f312521d6402090df150229fc52f8a4713ba43dc2b286db0a2a14342e38545147a27ec2c0885712fa3d86062862e80371c1478888192166006c28c8f610c562f4c6ae89290eb2445200dc8190e0a3c448598bbf18d22f74494875900361e943d081db18820f3c4698c131f6e11a47e28adb15b2297c6c8862f01763dfa7e2c929115a24127dbc32d079e3aa46c48f7384c2029a00dc929168a2e243828a8114fe2a2452f8df91b222644315862f20f6144c05d80c5017e006c7b98c41079e58ec7bfc32d1c520d8c6338f7588364cba7b9c30b0762234c729826f182611a4afc4f618d221c1428c85f30c5629846ae8a4914fe43dc5f88f3d92521d647814cd38d4a0f543bf80df19a605140a4895b25153c561ea832d1e2a42ec0dd87509e6717cc86a90f7149a291c4c88aa91ca6240c94a4ef790be325a3ebc7cf0fae3bce0cb81f085df06743f482ee9ddf06743f487f705df16ec27c82ef00d13b665ca800917613b1e3ae8755184e002460c4cd38c1e1afc3bf8cd319fa4a6c2dd874c9d87018c3a644218fc63da220fc421083d3ade6618759192d35ae0ed8d6a9d474c9c4234e9ba1d22a0274cc8370db539e682e8cc2814f2cec0538dcc9cd7176c4204e678c2222dca09807d28624b3a72fca4721ed38de02a8a59222538be4698c189c3b31bc26789230c5537f647d8fba9bdf105c20881c1264136ee891904b296d35ee93686311af3319c28c8cac9aeb2f0c63f8f07188935c6629870f188535ae85787a49a531dc4355866e9a3f234c6524d1d812e049a51bc8d118fd18e631c864528d5172e51b8a3b134e01542e582bc9a17495c77b841299e3306c3ac8c1899d7234c6084ccd8dea234c6108c11181e21d472b4b438c1e19c433681c71685332620e91051d19289619d8a2496c746b4398916e96874d84084864d002a2cde3a18532960f1afc30a948c95f721846854aef818e1a543184ac981fe43f255ec30b141e36a44bc4aa1847601a2543c70b2c1929ce92d8c7693d731c46478705193524fe46386192aa60d8249dcf47192e328c3828c78924742cc62e8695178d24366018c8f19361c1479445718ae20132310c959225915fe40d862119761c242bf8cb1065a0f2c3aa8791121a004c00b87eb1246498c84d80df083624641b288ed2aa62b1c1c28fa3139a25c436d890922cd248e3f5832d0caa1b547ac88c8921b1fb43108cbb0e1215fc658832d07961d5459d80bb01be034463a90230cf218bc52d89cd0db615e44688cbd11323a9a310c621121a384a48dd26301be23bc6e288cd8a56194a310c81b0afe32c419683cb0caa1b543f686bf0fc623247ac8b3b01a21884282884711322332486c943119b234465e457f865a0f2c3aa8b1916c22e944688cbd121a250c84c95a5213619dc4668c6318ea296c382851910b637c44e6944908921b6c36e881b187215fc42e8beb04362dba486c8350fda2dea483c0ed27d9233633b86c70d7e318c9218c749197561c3184841838e1e1a402c8c5118e14223f9cc970f1b323c42f8c928f0f1e1c004878c8f9717f42bb8e3b0fa11e3e180846d23911e262eb85e30fad1dfe07083d50d7e4e440a4404394c235745248a7f0ace010c3d5469388a635ea065cc7b0b0a1a4c3bf80cb19311dfe65e8bf118f632bc2c28c690d261e44804860b0efe1e24381834b0a6a4bb23c4ca610c5631ea3bfd0090fc625047b78a49252a3d7c439853b2ac6212442388092ac2479c2ca943d1461032e5f88c69195e32f40658705128217cc315800b274e29846ae8cc119163dbc5248a7f252a3d7c87b8f0310e614ec5e987530d6619b446188051092082c40440cb994a032c3bec9592bad1a4e6348c7b0cee1a4c34a868d19822f4c65283d51ad51d3e33780fd0e9d1de63538cdc8ed310cc1858937264612ea058c66d0ce21e043c180b100723d244508dee8e471f743fb823b046a4d342da80688dd35554391469792464f2a2d5c0092475161663d958d195d017e2b58c768013002402f87692b7e47ac15c934280bf00243b4805f0016161444f93db197e243c4a88cb9127e40a22c2c58500121da476f805e8b0b002402f8769063616122c7c39b179d16162c78009128e16144aa805f0ed23f7493d90251bce185c9448dce8b1f002402f88a10ed2514c48b45858016017c98f8d70869f2284aac431b9fba128448341a3853a212202fc1a300be4b720d1c00b034600243b4914900be0c6c5b18ff48637002c0d1914900be16146f342118936244a0f0c011001a003c53941a380121da402f8128828752047fa4129914a) (ReplayFast.packedGroup 6 0x41bc13d8919065e1124b0482990fb62f8476d8c6b1eae1c1405b8d751b8e2a242349160853309ec6bf832f0892185406c8f1d06c608ec4718b0d0c99092e224832f1afe250c13d824b11a21f6c7ab80ad0531092e6bf8959128609dc837827b1232038c1978449049623446528c9917a6076c34282c718f61c1446a87a5184e2a041df8a5f2b610b1e06c829986c60efcaf7427784f600540098d7f1286256c02c82771a1e4afca64930d21e50a0613d8013065e11246df80a92542022213dd2c11afe250c071832f089209dc9d0827b161a0b1c14c8367086e18f4a00427b8502066c13d428181ca09ea13bc73100b1038e22488f3065e11241ea836301a20d848ed81b701b609dc10282c712b2250c07182811f75170e40d86788a070cbc0b8950b095a371a21bc08100fe01f40064281865e0f541b180d101b6476c0db86b30502020403e878b27990a0619786191192140c3f480fd02e2118213bc32f089210da071c9571286256c4ac8919065e11241ea836301a2036c8ed81b706c20a0413b80e3191631ec6528c99197a170c33cc80d0d05170eb048831195e31a42f993a681c70cbc22483d506c6036c1b091db036e034413b82c700d20814b0e89591286256c140906f1232038c40686831e360aa43f488f70b16211c43985c31b8e11a448245c3a73e101c0b84277865e112493c8417093205c2071c80d12b20f5422491db036e250c4ad832f06c20d8c068828120de02ec13b86b918fe06dc6468ad913ba2b6c52f80e30dba42a40a5883115f909de56d8a5f07aa11248ed81b712b2256c197836106c60344140894320de02ec35c827718da31f433c862e8ae306bc78142818d660f5478a827f01fe0a042b8893f0ce109de56e8a8515b2277456d8a5f065e11241ea836301760d844ab894312b6256448c86dd0296105ca858dc70d0609dc3d088310c5e0c4213bc3d50cee20c4a058277050209fcaa684ac8497255c4a1895b12b224642248c4918aa313c12583d523b606dc6218c470e0a1d642e18f030c49092e4ad824b188e1a2435cc703258110de6bb9278849711244ad89591892250c62a8bbd049610da344c44912b62564624894318aa255c6278bbd12321d642e190df0c4b206462045c38eb20cbc53f89dd0b8510de19781b71886311c38286910eb210dc52d89cd0b871b74469814b1822105c1df881b089f1a0c1b044378c5e02ec13dc8e106c5078638290df035f38047c641958eb21e820a1c97921da43da099c1db0d361eaa08ec6b31e2a09fc07f827b0ae219ca074c76f028500f635c8c5e806f1f748c3402d928e44b200cc70521cd004600693f0801f258447c400d801a0064227400d8022003c006803d035d0066a2f800f001a00444098019007a28c40169051101a294442881e1174e3f12016cf49146234fc01686ab0d661abc0078011001a1a24406881b2bc900b60078011001a1a245618813003200f47a48a31163619cc463811d0ede491c5378b7f128200dc0168ab31d02386c69f961f08d228cc8aa91251f4900de0078011001a00f47a48673023a1dbc9238813003229bc5bf89411636185c5cb868915861c143a988c70c4a00dc47389431d5e03a43d281cd03b6051c7d240e98e0a18945408a7f14be3644936932f1f2a02ec20d836322a900b6470800f0022003401e8f490ce604743b79247102600645378b7f12822c6c30b8b970d122b0c3828753005a4a641e98fa51e524552016c38f06d6003c008800d007a3d24339811d0ede491c409801914de2dfc4a08b1b0c2e2e5c3448ac30e0a1d4c4638625006e4534185802d155a04cc8aa83df01d205040e69143032903a6074819b0e1906560e681f51f4e3a34260819524ba28ca099ca6f16fe003c006801110260064185803d1e9219cc08e876f248e250458d8617172e1a2456187050ea618947888fa503b61e9454489911ca6130c2349341083636fc09988f4805b29bc5bf800f001a0044409801906162c6c01e8f490ce604743b792471282185c5cb868915861c143a98625140227f40168f7f22aa3c447d281db0f4a2a0453f8a8914be36444ee899124da219421b8dab0dba3a4c05f8f210b853dfe18589410ed23ddc219846908ea11cc5668acf1ce624445068f6f019221ccaf34a6f802200340078b1b0c2e2e5c3448ac3007a3d24339811d0ede491c382894f21de374c7a88fa522aa0e3c1ec90e7229a0894537411d802200340078b1b0c2e00f47a48673089e1e2c08e8b7f12ce352ca55411d802200340078b1b089e204c00c811d007a3d243398753118e1a245618625146224ac7e28ab31a7e53741c4961f22aa11a41c783c91f4a24148a680c715b62b7c1858a5f1322238425d931d0c5e106c9618aac94df2034a9846898d4a3faa312c00d001e004433b93f10c4a3faca068f7f14de3f543448681248e4dbc4b3844f29560044007800d2c3a0cd4b1f4fd59faa1a2631293f11efe29bc006800f002219dc7f5940d0d123e9434092472aca585a7f5c60f16353f5647093f09f8b234c2274625801e003400893f115861894a06867b1f89189e5468dd10c4d18969f88625248e1a347e2c81914dd18960088677001a003c9f88b1b279a18944638f7f14de1a547d2961f29553dfe40c93f09ec3192437385089b97193c565c5bb1e811aa63548dca93f7)) (q (ReplayFast.packedGroup 6 0x246440690ff97ce576c87f5103923225044948bdb17e243a68588de521d23c6a87fd0d717d143b648990e9892a00426e0c32d070e37040dc8e18a1cb25246808f9920a341ec48844ef863213ba3b9ce2b2aae1dca071c0e317810e6e0ed839b20a141b6198906ca1b34bdc55592949d3329fc4ee8e98a18f116c47947738ee60042857c009191e250c45480e901ea326a833d0671ddd08361068f30a15737e45238142a15353ec812482990523102852c1c90f0d428647890ab11e54266812898ca11f0cc4199807c83ff07fc5b74ff59fea11646bf4ff5928e23ca54ec0db153935fe5848da4953b0ef41b14871953a21c2391c009128e1d22003cd7f11e223cc003819d0e451dd6229800e886f1dcc3ba40e990324eb4355876f01d23cbc6f28ff5086d41ee2f187869feb25347fa86ab0ede128c47392ff06f23494339507995420d826dcc91d07620c2c21184711b7238427a6c8991e9941d68128f68a0db0cbc199934d09f201f2192c4e509d60bb41924eef8fba23cc478819d00d20b3c77791a6a0cf23c4697905d8b7600da828d2731c79412e00b850526991dd63ba80109cbf397c5404df7935e287a19ec33d00f9222e445888d0021047619683cb217609fc6fb811ca0732564ab2502da04a2aea80dc1bb03720e32806c32f082d40264618f7d909217744264d7591364032281cd75065e140c3f188c90c1e409459382a52b660d8c1df90088a0735d419780870546542c208849705f62e2c281836706c64ee48ba88c91efa08fc3f486a500ce41b40db85969efb021c1979175119219c411f87e91efa019c2cb906c8a070cbca8582a30822125c5c5849d010602a40c695b30a06183c352903b1a5a1d948ba9412a013104420b84ad03822e2c0088781113e3b74471866f0ce6230c2ec884e9aeb0cbc80d843d079e1a0c1b184111aea105c2438011015206348048170a053017463750258c36186403e5023892e4cc2808c30b04dd401635f83d501be0512800c8a90f223154a2192949fd7021404384aa8197032c40c8c688197303431188a918aa156c40d880d195e21440658cb682870c2c0a14fd58e0a32626bbcd7718dd3f1642f8c8e9af72a0453f8a5f1b2235ec8f8932e9f4f318c8ca8c66808721840214fa598c63e346544f7f91a22ff27b1c851191d12b620b8411038212b27abcc6312823102316d443121a18b408f490d97922434625462d9eae18b460381e117fd18b628c8f570c5a311c0f08c4e9eaf15c45e6462d818e076c954862c86ff436c6ae8a7f1e520dfa7a4c33b1e633d641814f2f9bca3c6c78ec49f093a004278dcde512264f543c180109de7228433c4ecf9146004271ec9411c793abe6038bb7180256bc5fb8e3d17f13aae6528c55288632f471ec5f30265035e06b807c9a1f196c687807c9c7731ec6378c6d0622279a70cd21b03e52dde34a926d0c56285c06280bf25192c9e1529510898f131c9fb47cb8022097c830889d05f91f069af8f628cfb038439e864c8bfb2f4c43a8bca8a6f2ddc33b867d1c7a0294347800b101e205440e804919722c9c3548619205232fc70c85370aee17f46e288f30f8223da29bc5371c761f2c47b81b927ed38662299304964f186c30c88c30eda1dc4008880f0f6e2054655889d164d2dde34780a50cfa38f433b86710cda071c407876d16ee004470c810922d2205444e92ee8d1f1a3c8834b77814a207402486771c7a19f43368671002a205408283330026203c0058cab179e31dc3488ca11d562ddc757958f08a60f92757c8f92b1e25841f24eab9c761ebc2bb4e49a2820042719c8c71c6538f633e854f014b02945e78c770d2a319270dc75918dd371e62e875918d136be6578c9b0eb2323a6bbc3110f4135d624484109ab7226c5cbc89d00212dfe244801096370afc4048aad14b92bf630f861d00f92b0e60c870518352ace33a866f0a9e1b4a556c1c91e61020646283310666392203fc875197101f603e808100fe0042537c6530ca2183c368415f82be1bfa528c22507263c146ad8e7c946731dc3878c949127224c4488010946336bc33a4a0197862f8462c8c6b00ba32024fec81704c9255e6498c85180e2f3464f8cbb0d0a1d540ed87091e5d20c64aa90b0858b0b14192470da2da4d543c346b9877a42ea344cef30f9d0eee1dd94e1161a4b020fbc9cd158d011e02390cb01fe3aac0de81f68cf31e0c3c0801088c300443b98ece886f55042dc4299853200a44ac88f3083611845088d6f018e0d043c8843688c348344c08c10886f044c9c18c1311aa38f4473881b07bd0a664ac86c1005220c4089834107be239a140c4a3002109ee1a0841d068e4444af0939c84ef311c5f19071191d092e1e78d6c81c714645df40d584f60cbc125861b11921f6c125832f04f6186c4648277002635fc4ac80e308920a0414c95b301aa10dc3f18460886f019c3a492c0853309dc13d80131afe256419784490112019c031874929d10a06140827b0c3609dc6bf894312b62564197844901b23c74352881b0952530434184ad082e021c05792ca849709dc13d8d7f12ae250c4ad89591232038c19784490496321414c8c81086e3f8c3f19202886f31f463f906f1db631ac3828d751502297c31780bb1f760b1e1df83628533038c5e18d7f12b6311413b8c7d12ae32144ac8c7f1286) (q (ReplayFast.packedGroup 6 0x1681286170c1e204c8598101019e231c0028c75125202fc439922b03ae31b470d88c31aee29fc08fc9dd104102fe63a89291c3642cc0eb8d7714fa356448288d308d230541e282610709001681286170c1e0ae440980052166040406780bf178a047c0ebc70324fe24ea08fc61718b6324c32a811f10362f8a08fc9290be6436c6ae8a7f0f56075c3d0875f0ec229845248f6f172a2d4458590f70a2a047c5208e5a823f01544c3887d057902fe81286170c1e0ae44098005019e206c3828759101a475c5328d5d142629fc96289291e060ca45df8e5517b9001685981f916f22cd45788c07176e2ffc5fd8bf9181a17cc38287591252437c5408a7f1506297c4ee8f6f0c5618bc36d850d0a2a031405f800519f2294c73f8857057a21ec2c041019026033c15c860f0c2e230c0808bf7180e2edc5ff8c0117f62fe460685f30d221c143168e3d104e2a048558bd48203204c06782b90c1e185c4d4880d1036510c08f90b32cea04044e18c431782386c5ef90d518e9270e3168bc500ba2f8a316c7050eb218b24d4c0cf0572183c30b8ca5178e31bc62e89a917ca01744068100935326a406786170c1e204c15c8c6f194a2f1c06389230096409446388c3104e27ac267863114c2234c6868c1b0fe20f2412982151386084a4d4c0cf0c2e183c40982b918de32945e380c71246409446388c30c5e450c5308d0d23b6234c4138c1b0202133c6ef82530fe20a944d451db8c1e033c40691da9f033d1c7c051e3985a2eec6158bd900ba30d28edcbc718ba2f948148c9aa3af42cc86d862b1c3b038c5e440cf9026033c0148e1ca2c358844794e1d8d56033c4b38fbf242e186c30c88c3101a3874332876d00221edc891c89d16f5387630d81090ce638743ff88bd16f53efe04281e70ee216e221ac41927161042067c81b102610d43b687710022199c332861b0c324094461880d0f6e033c44e8faf23ad2866a4e945b0d13217ca6c44358d561a2415c860f204a07e430b8813101a206c89183df22fe239c48c895922c21ffc33491d727720a946dd82d7239e3efc387947528962b345698a5f1bf228344c8803b143210d48ed8b31176a2ddc5ee51db90be0b4a8ebc6ab07be440c473516190360f7c47389190572183c40696751026186c70e8617204a230c33981091716020c0e291611012082c9dc8b7aa2c345fc89188a7041236ec16b9161239f568465d5161a2fe3efc5c1870f28961da44698bd69c3b021470e46898d560ae481288c304c2204c4068689239e507c2ab8d7522c2440e4ac8b7a8d13204c81282610d56231c7d783850cd2041c4708ec922061e242eb8688a39f204c81282610d56231c7f591c111c20e2433481071d920bec00851c1a206469e0dd85b8a30f28a48c44d0393761c4468189c4a2ff45fc5de9551176d45fe8bf83ab074e2f6a8bfcbf707622f52881c5b9220607c216bcc43177a310434a82d6a2df45ec8538bb4a2c319cc1bc88e6a28731245e38c33083a031c91f920ca0c31e048f64f2b9e564cba6caccbb18a62f446518e3d18cd0b5e6218bbd17ee0b5c62348bda04a41849dc4659913e228400842b985723c6c91e8d950c36186446186650f0622f215cd02505722424874881b0cb143a67d985571d91196615c88df129a185c30789431276242c4a5891921d2186c812880d27ea19648f4849f1c3b155c08486728cb3448ca5e8acd15a2297c5068a852ace3874757916f216645847df927722850ae687490251bca3ecc40d83df11ce1964874881b07be239c355880d2bb63cbc15c8ddf0c2e183c406879122762dea874c94f21d13f567ea8c7a823f047c62b517d9c0238f28b7d5052b6e2fda8b3c9431e5d45866188c2d177612dc5fa5155ab8e30fa8a6c57d279134863f18d651dbe07246908786a2932eec34d8c32a2872f245da8bbd20e22eda577cbb50a322bba83bd0770db5450639f8af29e970c647a5513b91e63e848504e1b9c3631b25a1c66d0ce22d0c0e393610c9d448e60c8c8f18b62f8c5ff8bc514a231b288fcbfb188631bc5ef8c2d178237568388dd51aa14456468911394022ff2888c8d1188924b61128018842f4b5c49682170501441e5de8bf700ba310a691cc4708e230c205cc0b900f924b61d7843726e5243648881c9121d225e0088787112e348a080cc9b1b5e31c4625892d121900e60808038a16f2f6c5ea8bd9176a2f7c238892d224928d651a86ca8b8b253c2e242d39066373c65782d30ce619c43b687711186231c81286190c36004412f87b705f60e34a6c42d39066317c6e782d3195a25644738caf1952200c2ab87fb216e34a48838b9f0e764bcc324910b8a224822883cbc918960ec4a6c8dd7131a300c61a91891456283413d50b7918e19942dc910303e2406caeb83de9b9f25343b7890f0ffe19ca169cbc918960ec4654830b1b9e323c657902f05a631c438790b7220e11a423b8c1d066a3ebc1c69025100619c2883c70f17920ec418587691806140c16ac41b05aa4cba85bcc4b186a5264a34842305a90b4e62583b100820c2c5ce8b110c1e34b469486710bbe200c00882d310ce21940308c352932108c25d8a2b1bf2283446994d9216e34fc4f495251805440e2dc8065032e45f287fcbeb123220348818bef123a43fc5f8510397d6440c5f2910717e224ac0148bdaa20f) (ReplayFast.packedGroup 6 0x2f3434d84ed0a12149447380410a1624641838c071676386405d80e100d20ac41ba81230762313c9f390cf0256411a1bac69b1392271c5248a810ac62a1c86088db0a890c1e11283ab21a227c41384283997a07fc0058cb911a2321430786a511a6308418386ed0ce2041c65e88d318422344642860f03fe002c65c881b101a0c1c3768779179a1a943388ca917d600441318ea9180e089414183ab0a161fc454a8a13068e1bf419a83751872418c473895b2ab51bf665e88d1190a07fc3078ed311911bb615f866b1f5d0c1e769860f0392004417d952b163507fe0058cb9101a32a440d8beb11a2321430786a511a6308434e8c63174a2d8458c8105067234b433885df10064d7498d8389180e11a412681c9071e0f2c11290d1189e00445e689f11452125c020827511ba30e41838d512ab641c464f8a0f14121d94686899319261fc4947942d07e6145c0ff469d8016206465c461f81be4ad2111c1d90f5105a6352829e81f3306c7638c1681cb18440728701116e0a0a072c61f002a02140b44081a48a016670d808115da0394406822308b2016411b83d31f1e0da419992a680b3386c0408aed101a088c22c80f901ca19fc14f80590d3a19bc3368b8b04811a7646f83088cff0efc196952b1b9a23243fe935c80b3206470d808115da2034111845901f25074072872b0e06204c00480590ea61dec3bb80110cfe0efc131935d065a54ac6e6467f93da510c6668add150a377c8598f9b0f4a19fc62781db1799088e40d82228557510c6278cbd2b9230e2111d41d01021cac07280091026510c70d80592b4e20644f6911f0d3a57120c5c4eb09c606ec11140f9918e187430f82ab046201f2072c0810e5620644098e1b0012039437e880d0dda27b207bced30ff603e2040d5f71032020407b881b0099020670d80811032039437e83cb1026002402c88c3118e187430f807d04c20e241c280fb031639dc7f5904912b638d4acf418b8ab242243db40f781ca020407b88c9065a062a07bc3cb118a3b4c07b962e8317039470d952b230a01f4464808110321bf41e5800900b203bc674818b11be23c20c5d0fd10821bec0c593008dfb0f2c00480590c2e5174359881b01fe337408e804d21fa1fec8c240e5901a002440980e528b619fe9f188d31ad103960048e5a816b234461740afa2c612fa040ce1b10260394a0e880d015e002400a8081016a55b44f640b5802a004c0048059077e02d440d80a6816b00246d68d3f201e37d2057c80d11e2256448c941d01ca187c4098e1b00120164ad386fd0dfe45b437c80b5015e335440c867f0eee33844588e8508d2434cad4869da23e425c491869d0a3233ec85b8f33220d33563a988131c36002402c8dbb2016206466a500b98f645546524cd59b76434cad38ccd15ba2a146ef90b310a23e6a37ed41d0012386c02c880d01ca187c00a8f3b0b32176c2ec86fb015e19d433fc81b10324454b3a429f80123eea0c7cc75125231ba072d41d1c360394004805911e2256433f88f7031e1bf437f86670c2e1874821807d1f3e0a7a33fc0091c36016447889591da6039433f8fd31192508c66a861d00fa3eec7d7915309553b4e3f287e700f9399e305904d010a3b4a66ac0090106410c76946e587a63352072c8f70836002440995f70dca507470d80591032206c40680e52b4e45fc6c19675223e570c42892c481cb23c447088131c36203440d88f7001253a422d858901ca01f40408ab906063f4c5828fba9c371cc447b8e67264a1afc39886111c364c2ca208e9f12b6402ca6494e906aa1624181807ca0171cc4308944122ca402c7d0902b2a5d3c960cc82cf06ba1172733ce1b1d3e513446f91ac9cb71bd465b4e1b9b9e237c39886110c920b6c0b28dcf12b205b4004929d272a399a6e7ce9f036d35de4898db302522b2624f8010947f4f0447849a9844a1a347c448f5a3a2234c51f462d800a409446383cb1352388c02644cf9026327c81c8c208263206c002804d0c5a133c4d481311026373ca2d8dcf000a1acc4ac88e7071e204c02689a911ea30445f98bd7184e0c2c4069663183a089489688f31b76106c9e148f59b9e2b246bb8dcf000a1acc4ac88e7071e183c47a8c4318823c948704dcf92b203a640980e891eb35dc00286b312b2239c1c7804d1352183c6e7892b18f631a447a880d1649373e4ac880d0616234c657822511ea4f0c8968dba91eb106c20e88f5187e44845844d7792b2204c074916a826304c42674ac991a62fc2098c005009a26a44098ac9026234c66128d1f90be2bc64068c1c8263001402689a910262b24469813103af075c6614ac9984204c4520c8d3197926a6359860f0c360f2c564413190261acc3b7894d1a62373c6f281310b71133e31684cf19460ca619488219026327a267c005009a2f9441083cb180220346248c1b0c1e133c64d8225135254324e1c9432bb511de23b892b278526a64098c9f1892409420d841d1866459c4288c9d164e3f6415281c126424ee2410c0050d66183c30d881321fa239c4068c9f01fe326c60d885f1946250c68f462d800a43bca2e896512ce14566518c9f065320348d540058c1e033c0028bc718de3174600881b17ca017415ec80d19350ae64069674817f21440804005800a02fa0ebc85f0203203465740bf8572183c406881b2ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x3b430c861b118e230c5e78c77181210d40638c3b0fa60294347923718a20e9c20e83491412264c5a5846907063ecc1f985f9050e084c11780490fea15da5a5d387122e4eb45c593328fa7031c0048c950fa631446808491197e1c6c92083ab17d910d6004836b09362d2c21a47d3874e031c0048c95083a49dc1a48cbf142235bc6db84b70c5e04846508703039a251c3e94bcd904a18b25c5c8a1113e4fc259fc7052ba90d3e04380830f0e0d3a58dc9550ee73b943b94b07992e328c3aa8c8895db09e44ab47c58f8a2f4a574c33d1c1d2a1e13c8bcc8f8b2efc5e387c521c5248e859892318dd29ee834866c8f07253c7628a411dba1e0c0064a41929e3b144878913113e12540064a39839a130a4f6c94f1a95255e9ac8957189d0436952810c88c33b942518460939340c45de8bdb073e304249fccbb193e30e45e68c4f24a64b3464948dd95d230aa46dc235042522f64a689131222228421b48b798f231b46168bc118864b3463748b19fc640ec03e488397ca1d645f147c5978e1d645e246ed89d61bb4272457b8af632923ded18522ee01f23dbd14918551de6738871b00f91bf611794d4867b0cec19e43338caa1e443aa83331f051bb6176812a8d7714bc3a185bc8d3b0374399864c8cff184c3a18b0d02060a6c804859686670024649411181be0f5435f804d0efe3cd480281b90cfe0c1c0888b3f066614bc9308f2706c90c1e30783071e2119fe80283d50d7e3cd40dc8b0719fa04422bfc0df14f5137e9f49398899f0e6426f43758dba1b6c0bc84f119e901ce03880731105051e1c38147028a553406e81f484f3061406dc0db06ea09e465d84cf07b643ec93e84911222200445188851e1d133e06d927d06ea09e465d88f301b620346548009192632141b583cb213640e426790a10afe3e8441f849b1002244228bd5bf1a4109e613c85168abf1f8c44c8ec5174e213c105940e84f309e44748375101a2dec6b295bf09224d6213cc8e904f256fc9a1427986ea09e4627880d1952145c2488d652b0909e664f85170012324c384837501b6321484d8c750abe1b1c4068ca91f4a15fc52f8279180d157e1ba909b18ea002464987091c26203460388191eee37ac7d2437581b6250c4a68cbb06ea145c1e5883f066a126c40687fd10020e1c48b88410bb63a9a28bc0db24f90dd61ba880d19510dd60048c93128632ec4a78c4f129a327c384891918720dd47bb8acd141a41c4269c81b17d50dd606d8c85180e2034654857f24f9036e35981ff1842036c40c81850012324c406881b01ee32a45f5804d06ea32ec2698919129e25346278c9f07321c2428b8c392a922b3452f8a0d1f4a41c463a8cd3180d145e7b48c0709bf089417e44d386ea32ec4068ca9030a576cac2437590362fac4068ca90d66036c07b8819030a00246498c6303fe30845d28b611632250c8b38e132bb6232478d8c3911ce48e46038cb12bbe11a4aad838f189e0894838950d1dfa282428585170a1e31d442e8993160e1aeca1681f916dd0c1e1ea86b32536334c3e28f34837b37cc1a340db9036036c1ea880d03790bf62af8f76837b301c5f5860f18ea185c6498ca9044a206463181310a321c143468d6681b7409446186b3101a239c06d80fd0cd206f4404820b10923a940c241bd8d86061206dc8190c1e1acc406881b009a239c30d88c703fe308487e8145028e036c18381bd0ce6155c3ff82fd06ea553448b8a4086eb231c3a888bd22050bf626e84d303c6137c51c80110d060bf20dec61711861ef40de926f209248e43c543078c36200c49f867309ba1ef49374185801632e465e88d111a63214610818503ff0f2c07f81ff118e0afe70f902483ff0f2c35990cb19ba155c14181c903fe2314b0f42839ce21bb20ffc6b319ba155c86581c92c3e349419b8339163506160058cb9050607fc65e88d31842002c65c881b030a230c3ed867e830b0afc0058cb903fe31d434e8c63179a1a54406800b197232f44688c852572234c610832d077e07fc63a869d18c632a46f8841b08a632ec9748ac5030a1bf215fcbcd0d3a318c65e88d31842002c65c881b17d601041df81ff18ea1a5462783b1057e327c18381db010e020c131963519a203b410a8125138a20345468374857f32f44698c2111a232140058cb910362fac19683bf057e11a40ff8c750d3a318c5e686950f221aac6eb880d123225646548cbb1be2106c3bc902f0fc61bf23bcc69d18c614641d880410d2a2e9458c8acd15a6271c6fc8a47132221a44dd8dfb1c6d1bf665e88d318420cb40ff8c7511a232149978fd319250c1e65e88d318422344642800b19722f34627869d18c60afc0ff8c750d2a327c0ed83070956041c69f8261204a200c55643758d3a318c69a8ca8860f510c64f8cbd11a63084196800b19720efc0ff8c750d3a06dc06a8c9319762b143ac87a5101a35ea15fc1ff197a234c61088d1190a002c65c82bf077e0cb440d8ea91ce209844068dcc857f002c65c8283901a002c65c869d180e07fc63a881b258907fe65e88d1190a002c65c8283277a234c610860f03fe54ac15f4283997a07fc769800b19722034654881b17d62344642860f0d4a234c610869d18c62e9458c87530506021404385bf0bc641242ab876d0bb61ddc76482470ce21de464f8c9300fa03b41c1837b0702) (ReplayFast.packedGroup 6 0x30f2231c80d102630e440c83d3185a2984a8e8d5d14fe29246158c350a32206c5ec80b50be63c0c87b87531776290461f8f790eba30f4a2e8c2e87a7203440d83d288771f8c3de43d387a641645ec8c3515962a2457d8e0b102630e44758c2908c62eec05a8c331c7a10ea57dd5ff1be52b2e4fc8463177623ac61488131872384421d48eb9d1223aa4d8cc37101a540a3dbc4911ac9118e231909b03fe204c406879b986a30e461795ff128657c2231c4631232422c31fcc291bea3b1c61f83e31865118e231908b099f25944ad879a88c7206c5ec83d317ea303c05a8c2908c630f42678e8488c7204c61c9045187e250c4068c3510a230dcaed851687c756fc1f143d388c60f4c31ec81b09bb206408843d391d6382c26e83cf18520f4c1c78463181e37cc5dd8c3303b63b1c5ec80b50616206461587b7008238f45408a89138e37e44c8812513623ba226ec463181e137447386a51f69137640984dd12861e6a26ed59d08c718f4231863f1679118e0fa863d077e4bc41968363059e206440d880d047e005c57c8acb0a6507d61df8819065a206c35f909b01be15fc931804d028a0b3c3bf8f3501f601a426e81f512b2118a31ec3bf15f61afc84d80df0ca618f43274afb95f61a946748af902e22cf43284e5b877e0cb41c28d3f038a4c6257cc3bf065a098457c4ce9877e204c196864306c64bc41678b0d0f371e6c61e4afb877e375c57d863d167a193a66ac3b11dd12cf6196952b11921f9403e463d865a05c431e87fd06c64bc47d188ef04624dc257dc3bf065a47e432481710ffa2be61c28d3f1527071408540b5902630e405a870d8e1a30f238accff071902d638a8c2d1c1602d2475cf3318791e6e61c870d90be3a1232dd03f00f912fe35b92930c1e47e433e924d031316dc30340b59be630cc25f8c3f125206242d780b483131c5461687030e3a1c2c0c18189030e30f46188611283a016461487e311920d2c06c908f181e36ec5fa8391220a12f225fcc330e06002461887091d4230f205ac0b5185212fc61e895b20fd12fe8228715185a30cc3848c310e0612fc07791f8897f1c546168c330e1230c4308870310a630dc3f187bd0cb6165438640b5816a10ee40c8c2a816b30cc49485f3152602d421d84bf0f3633a43408c2f03fe41123cdcaf917022cf457d8e848b97080c11e44bf986622a438a8c2d0876206c05a892917b20c2c54984b111f61c0c57c8b81167a2a244c89045213620344b88c3515f623dc23d81d3083612fa21dc0b50e2a2a4c619855b17761edc40d85f30ab624a457c8b81167a2f6466a804110fa10ec5448a4d19d2159457d85cb1fe110ee1d880410616076c4d989f91322049c7088b291e420d0c475843a816b1c546168c330be624a43818aa9155e2ac45238a8513221e6c05a8bbb03b61ea43a9875d185e47e49de850b0a7615823cdc55b096230cc49488fb0e2a30b43db879b0d02206c6178bd9009a07fc183830b181e36ecb1584c0952730cc40d8e8517b21d7c86a8bbb016b234c60781ff01691c5657c8b81167a188c77c87910e0a1c5438c871729de30c44098009283a30e461f944318522064615868d0be6203461a8e5b15262a345428aa719d22bec43d881b19a933a63b0960a95f733a443e8afa9e6720344098f789e4f423c4644f0f8c62025c0914ef9901a30d44098c3918661c0c42f95f7187922f623088bc9da71f7c03e4ec7928237ca762c0b5187d3a964a1913a9ce348cc9bd43e387c639c4742c80d186939c64098fce9ccf155c3364e5b9cce002c72d8c3a9ccf1c0c618951d187a188c4549337069614d4725895907c5396e6158c350a321fc440d90589c9753a497680650b1a399a71bd08f06cd38d68f0823502e1388e3b092de808f0f1c35880469c37251c2308ee51bf710dc4894df589624cb44958df3902630e257dc9a715f537363f287e7298d35c6506920c9ad3071c95b46078c0e174c3b68e749acf1ab48654d41a6de1a943c34d1d928624423fec7fd04c2340e0b888c899fb34743174cfb994617cc65d4cf5928235021bac01f06e933a64a096108037188c00d40c5818a340a058c009016109ee258827a99c324a47994cd5928258da23bc39108ed334e4a0916e873725041cd4cc99282436230ec61d1ec115ce9b18572998b247c7254a31a04a28c23b4c3a50ed12f361c88cc887530cdc1d4447d902611f25c5d08f2b1d29ee30c8a7a96c718445b143fd87fa33125a5c3371c451bce0b386f2960b250494a4a9da04a52ca46dc33111b51a76308869c8cff0afc33f46e586621b923e9c32d15391ae63088b048d2f0cd4811465d865a1ae230ac8991df1152e30991368673235c34b42bfaafa2bf20b8c613057d036619b817080fb036403e416182c201f20b3c16700f90416082807c81a7034c03e40d181a201f20b6c16d00f902ae055807c816f02dc03e40ad815a01f215fc61500f902a6054807c82e30ce403e40b3816601f204ec09d00f9005600a81708027004c0b8410980260422085c01302150a2619682bf0f9a0a2215fc32d057e152c1c381071f6200422a5c4a314b90afe15f854b020a596c76a461b99762fbc6298e1118cd17e65f1870f17bd15de6b88c468a97021415f93ba886b152c3588672857f231c15f800b0cba409430780ff00f62f343348667020e)) (q (ReplayFast.packedGroup 6 0x10400480db10262ffc6008c0703b61a6c28886a517f61c147578a811512271c6fc8991024a3ba41b68e528a23204c603880d11ce300c4a19156897f324c54384b7180d062630781370d5612fc0c485110f621ce439e8d2d277a4874903864e8a23206c8fc851109ee499409b84bf0a66019404c94c70c1e34a4a08818912b2036c05591c523a2259c8bf860f1a52256406d8a1912ce256448c8cff071a11a424b8d2505e6473c4258afa8a2304dc25f926523f206244ac860f0d56456433887d70eda1dc403280110fb24d820c4c60f026e1aac0c491590ce21dc4288894d26c226c2288c60f031245643b8876d00221aac25f8137187e144439c873d0e761f5c32787d9a57a448c8b447d79f0a026454e4511826e1aac8fc926525e61f64288860683131aac473838f097e183c09b80db11ea1f5c61f83c918664bcc2ab8555100616e400880d90cd60e3423484970312442c8fc41898e061cec72191cf2b6a062247ac60f0d56482a3ebc6ab11ce04dc06d87d7227e482403285110b6e493426b88f911e92e1e48e8ca88d131a2461c47d78d5612fc307813720321fec2aa80990156232225fc60f026e1aac3eb84bf1bae1ce44a6864b8ff6192a4a6c60f0d5645643388771117b4d84a0185330c9d1f5e355860f026e1f5c8ac86710eda1dc43d8801124ca4d841df832d04c653fc6e680e910111f5e3fd860f0c97155479342d3a11e1fec464418985a62f9a09bc80d0d5604dc709895904f2036c32581370d56384c0ff895904f2536442f949c826f22f4355880d0fae256481c88e7253e0e3c09b81890c42449c0138ceb083a234c5eb8c1d182a3bf460941898d562564473838f253e22f406d8caf18d230345f88c7b01b631543108f55004d04de4ac86ab173e1cec09b87d9031247e245ec96721dd1f5e40681ff04f21f3e06d961b2446234c8df418d831a06fa3c4c0611c91036e40680da8d8301a49af87cf0b6e192206dc81901b61b044a6888f114a228c6fa8437002202148d3445f9c2a2eea074c2fb08bd036e360894d0f12036c94996691bae2064074876f10261f5a074c0db129a1b046eb80e9117a3ab461248bd8efa036a074c0e92b7e204c46a8eea8faf2454a0b91c08f132444487849d086d1786487952d086d036e4a680db1d4213364c7890d2a5a004206dc0db102603a4adf8b5681b703a406d95bf10362fa440990d681b703a406d95bf10263bac4a68b1e81b756fc06d84019026360a06dc26706d6100401395bf01d21b044a68ea11026243c40c88e7086e20c41ef88f101b61c0c39d885118c231cc62685190cf6358c83841f190a23242074cdf501d21b042498491092a10dc60e801103e217842eb8e71285507c607481f1092610dc5208b8683e3124c24a8011086e1b042fd84cd1ea103a6360894d01d222f46538df50942128c21b801103e23514656956510a632a42fd87d683e303a46fa84a10946004421b894d117a1b0444a87890bae1f3c0cb81f120722dea074cead195a30744a680e928553ab6adf8bba8d831b043be880d1d4356fc92244a5a82e129452e88a51011286e4648b3b1c6602b450d926899d30cc479846c1ab7e37d436086c50d6e33a425084a3086e00444518d45103620345dd935299d3204c40695bf0d561e4493e8ead19d2320a531cbbf18822fe420e83a714c53a5e1d890bc926f1c3c49b8daa9d0b001c8334e6797aa2f8c5ef9277176937ee62d8bf918ae49dc5df4b778e1e2dda6fac94d1be74f546fd4d21901a2eea674c8511c7d10064a68d77080210da61fc6ab242d30f661c88fb1336217c8414c3991f6061261bcea91d6a0b245c74c358fc60cd44c6806102e22eac1528e77283e00444978fae95932b244894145816602b40a24c338ee23a5a618c5bb257930be1de9260985b25447c88c2b886e243a186c30d098130a6764810507061f944044bf58eda1dc4008437d918a0df25ecc26326fa45a25ddc8e91442463a57dc8e9205e258c8c749b5936a20548174acb8ef61ddc00846418e2e1902510c813205d26c639c8f4091d7010467e47bd8aaa03623cdc48d091e0042386c32d283118fe922904e83db25a49f384e509c607b418f80688b5310dc48a41bf8b5206fc00945a9a9e606fc00a44cf8d42399a231c7a10f4a16a451043e38b7614ca05ac6ad19b9009e40c880d102630e461a83e3181e133c01386ab1036217c61e89591bae02d2013c81b1856203461a8463187e30cc0138bd8899f3b14231c8131872118cadf89b088c7204c61c870d102630e44a189b107a7576c69040b587c6303c40983d317ea478c0ff879b2ac9009e4098c3912520f8c60783d3185a02d428c85f30d1a18ac5308d5d149229fc87b8027177607fc61743e3903230ac4098c3907c630cc2f984cf101a30d41e98c2d11a630fc0048c31274e30bc7bc8851187a270c61b43e3899e204c61c881b17b2118c614830b07320f4c61688191856203461a851906d60f8c6dd8f33187a2564479841b097628ac4c487f10efa4162267c63f08c720344098c39099e118c3de8c3d2a3a00a46198929187e18543c18a411aca176c85247bd901a204c61c8935123a30cc61f95bf2a39118e267881918560f4c61684630d2a19ec5dd90ef185d118e1e98c2d103230ac4068c350a32204c61c80b50c56118c619885f0052) (ReplayFast.packedGroup 6 0x1e1c37b4747876201040ed869b0be636dc5258a85024e43dc71e80bb1d751bd603e83628bfb23143f387e500fa2ae22e3cad1150a214c6268c61193a38f45e545ad8c1e1a947a08c310c9d12960a580b885a731d4382959884a31f943f3807c81eb03d42528875294e4d0c07a82d3221e094435284a70de9129661c80f485a703d4169887518710b4e12880f511f620346ed88191036234c47f88d1183e320c0c481ff2c59094607a825124550ab65468d5d11961fc2128c0f511f620346ed881910364d0c02c88d3030a23fc46888fd10ea320c6488be918c2307c0ff85fd00ba07848988c9d077e4a4207bc7051f4903d640688190c3e4d0c43985c71a8a0ab433c90fb101a46dc9a188730b8e34746a282ad0cf243ec4a187d90b5a243407b82d3094a1f944628baf204a203402c90c702e6206c78889c9004e2064234875301b61d1c128801f01762cec18480b911ca02240768b430836248c07a8b61174a2a1c6588beb193e31d402081db0e0a04944e390ac81eb3c443328c9b01ea31c23a3cc9317c6323464790d5178909469a188730b8e34746a282ad0cf243ec4a187d90b5a243407b82d3094a1f94462880d175e206c78889c910321d4c06d8251157201f4491877f12863c4406d8f230e8e31c47128bde8e8f250c78880db215e1996428903484a34d0c43985c71a3a3514156867921f6250c3ec85ad121a03dc16984a5118a2ebc812880d10363c444e490c7004e2064234875301b623941288b430ce20c2449180ed0112106c3a38665115e1dfe5438beb193e31d402081db0e0a33f23a3c9431e22036c49188731a8a19e487d90ff26c622ac5438ca9008214647874665924612ec5148a2f13aa2a141f988391f350b4e2aa866505a50946472835b06b20d449b08e7b11921fec33840f7a68621cc2e38d1d1a8a0ab433c90fb12861f643c08819103620342d6890d11e21d1c3bf860f0d4a1d0c473838f07be03dc128864f017635549a1802710e6347423480db1e4622ec4a0841d220a36d23bfc94301b6016489d474781b609e4ae283df18ea350447342ad8b5a0ab493e461f807a318a0a0c0d302810ab62d6880d055a2bd22d6c8730b8e4d0c4a1890d1a3a351402c952d0922126c33c8011004e16fc30f95a504f2426c40686af0b5a039a357cf63192116b606d880d1e4600f4406934310e635143a98059115617cc06d940b0b5a4e9c53c45ad994e312c4f58c7110f24bdc5408a7f14be277431591730dba215c2d681552c8d187e40d934310e6347424d8d45128654b433c849108d21d4c06d861f10321abc013880d21c232a464d8c8118be300c4788cd312821c0c7278a2e8d5f35144a1890d2a5a00442ef867901b6375c36586af05863b240b846af8fb638d476a461fa68621cc40c87ed1a8a250c486952d0022177c68e849b004e19e424884690ea6036c02c8ec90c3e05c416188f10e0640d455b90350d5e1fb44288d8316c22c645d28c93189e556c99a46af97d62f6c5f28bb517aa38f48dd8cd28c3f250c06d80590d96375c89d45c7997a32dc40688511bb517061968dc119d6123c70c457b8a321a54315451d87aa1afc3bf861e84d709ac1df8c0685872cf4a60417b866a4b1c308898d22ee343c0b686970dfe40ac008900f1ed90566355861922b219c43b89402800734a4562857b0d4a1aac35986af0cee000c3e2815901c620345e44159830a19dc35286af0d661aac2bd8ac500061f140ac880d0b0905662f9875913ce2a0453f8a5f148e36444ee88ed10a6217c16188650836008c36e86db02f613c40ac8b8d239905662f984b724da02ec1638b7917aa01540208a530aca171c2c0400391d21d1c6318dc718d2315c5df800302b22a0453f8a5f1b2212dc93688ed17f202ec685400398c6214c00141598f4a076c62087a10bce142c0ac8a5f096e49b45fc80bb058e106c9f3932f158e2734a8986da82b329c4429885f0a39000e3e28b4518c6371c57f8b8918d2315c5df862b14b6357452f8d59139a29fc5668fad0dba1b6c3d08e2311da21942e088ad058639fc48289cf149e427c2c0800302b11f163e28bc106222f7c72f8e3a8f8b18ac5308d5d149229fc3e28d2b17e2460465e4d2b8eb2437c0c24d2991d21fce40687f28b4b3aac634451d8eb21b6c4f390df0b4a13c42e0851d1a561602562c6ab193e195442f880d1c7d15ee47486a50d56204c56293a311d21aac3528f470af634a430b8d6381de10ec2aa8b2a9a53234c9d74d258fc63f4c84785950aaa03bc4024d0b88360b1a675c4530dda0d82594cafb24e9255e8b28d0a84d72a1c0138c4f030a036c64f8f8718ea076c219834111d22e9458c8279071e2bec6498957127e354c38492cd07922b345688ad315ee39cc2368beb2896183c3528a47150a264411080bb01862ca4412864f04d6318c285869b0266158c8a285ed2461335e6498009030923d647a823b1ae6193c1b18529211d23d647a836495f723a472180db1dc1000606680012b9d2a7687b85650a1614ec80c87d70c9d286619e8aba858f0cb416349b18fbe335a323cb0d08b2191a4a6c7e11da5191e586823b0c8e0d9c47ac8c519ae423a323cb0d0476191c3fb946d1da5025603380948fb3243c488849d0cf11cf621b8ac88a230f7c5f98bf72c562f5487a8bfd22d62edc5fb881917f2))) (q (q (ReplayFast.packedGroup 6 0x2e140058ba91ba22cf44168b7496473d045914b3da0e22cf2592c00b1752204c5924b3d90162e72592cb3d0176002c5d484bf171a36445d28b2516fa2e8449a891d167d2e8625f8b8d00162ea46c8842911da1c0c7a088d517212cfe5d880db17312cf625f8b8d00162ea46e88d9108520d244098ba5164a2df41c98b7510be209c5ce4b2588520f5c5cc89351aa623b44298b9510be1c0c5d08611173a1f741a582b8964723445c84af590be2e92562c75d1721294e4988d52897f12fc50dc00b175112fe6c88a1b1e8a35741a08ac514a62e6449a84bf10562e247c6881f1739294e6c88a1b1e8a036c5298bb0958b364450d8f450daa3b64529c91d10262e9250dcdd10e2e2e640058ba9143602ec0638b7114a62ade4068b9c94a737445298b75168e41c41c78b8527d64b82529c82d10be09e250dc06f00da01ac029804f00a210a41a6880d2c8e08944ebc81b16e925fe18c896903de3d4c27448ffa04a37fa472c00910f1232e00588ab998221e640d809e8ff717ac3ab87a08f47231c90c90248c6f38d432386368e4f1d6c59f46e193ca08a2278c985133e274c4bf84f10dc1057e57e819d0332057c2ca80b88a7f03fc1c68faf04c614fc00846e9a9fe4edc1c345858e4e05ac3b58e508a7f1ab48128c328a6b1f8c355895911ce232415c83730aaa401a25ac0d30c9d0e7e00b87eb09c505a63ee96150dd2184415c81690c22232410380ab01de193a15cc0d91191075e25f8c9e820308941d282fc817f0cf4464409f90320ae46068879013e040405f880d10260e7c36581d71232374a1cfc813197a32bc74484b4817f20341cf8c55057230340808bd310f23294634809f19162fc440980d5197a02fc4068caf21aa41bc29a95ef0fc61fea29acc6917e2329465e8c55195e43543a991a30e621be48e28e4a857304041a082b9101a31a45f8887902022f4c6578225115632944098e89197a315470890d5043727dc0abd1a30e8d040604f81011f75051e7328b048203027c43c8101028e055c40981d798f6322c6348ca5197a17cc0eb880d283a32bc9d38c9882af051c258809f020231ec0898879194a31a4645868117e22c8c5b68813197a4ba42f9880d283a32bc2c28c9920de3f547c6901d14b629846ae8027139a292453f91730dba3d7c3d1815502ae14fc0ee89d719f2086ca24414790f20c1c43c8ca50202315440980bf11fe330c4068caf028e1c0c7ea81b7069614d463d8c6917e223dc725841b005630320a3c10118aa204c05f8bf110f23294634809f19160f2c47f8cc30fc632f42f98c7b195e16149d38f9d1932298453281b71ede29245098027160a3d7c83888730a7630344248ec922d2558c1968683186e2cec71080d08203204c43c909b119625c405f8cbd009a147462a86bf0796027c6348101118e05c430987fd028e0e1407d92b71d92156473b8d271fd504065f88c0d020208943f183a510f232944c6802720e2283c6868f6f1b521fc458290110a1621cc1238649264a211c4048743264d232e84d86bf1195032e06f88f4813f21e404f88e503fe032a472c91921de0c1e40994428197013404f80cb18f623946618bf128ba31544098cbd061602fc1838c0d184e0e4c08082250f12009c4f3cdbb2ad11e263f1860f0d66523c8ba8555277a36340e3878891ff20348da48e5901a1736474839e8b4b1f8ca4740cb901a032c1cfc81323a1032e311809f18d221e46528bf11026517405f8c5503fe309c1cc80cb1faa06dc6928027101a303420e8b24819720344098cbd10f2329404f945d18d232bc311858517e21a3494380ca813f31a443c8ca517e22f4c34d839f18f6027c2d28813283a256c65e80bf1faa3a142f98caf0b0a3e346af90f68b4b204c0eb42e1885239ca0d3c8131cb9027e1cf887917e2204c5e98c55076232940ed8c7b18d2010434d8bb116462db465e85f3101a32bc2c290d521ee29145268a471aba26cc4fc89911552218c4dd88af024e069c7748e111ca6400404f82e104361734894439f97e231a45e9804110f2329434d86a50c1e0e7c2d28671277a03b43a988e518aa076c45789c71502204c6528cbd28863812472c6a51a96232ea12895b03af075c65e48af83b60ec409245a5873e183c2aa80d91026341405f439f901a183c35285a5073e4ef433881c726c2372a1cfc5a517e232bc5e98c27073e31a40208879119622bc8fc87431157330c42f88aa915f14ec30786a5194a31a45e9869b0a1616ec2b18f41149a292405d89b31506048c09380ed03b619bc62a8753102622bc65e48cb8a76183c3528ca518d22f4c34d870323f23d0428591c509ee02ec2b18a4d1366049c0ed8c55102602fc3f1948f288249fc73c45a5917a1694381920723f122f630786a5277a19c40e388bc8b4b2fc45e98c27073e183c3528c69008221e4652869b0a76204c65e85f30aca293452489b3150616942aa85330c9e02ec09180ed0cde1d4c457d0df1232364c974487990f222ae4098cbc90f30404454881918d22fc442f8cc30c4200a43be802718aa30341129071141e36a47088bd310eb40e409b8fba8ff70efc1968af9143507060e0801289d70cbc82b88b089c7212442685dd0b2d09a62088499092e00420f9c95b079e114c27184eb037609a40f947c58e8e2aba05fccb7017e32f23bfc0870106) (ReplayFast.packedGroup 6 0x4a02021c5f31f1a218c0214001834e05f40c2800b00e20a4c00042b5901632aa149c80b102e47fc65541e5a9e619d208bc887109100060be807100163304917807102fa10a46e88347069a02ec000800b11d2425408b81e517da0eac5e790dd26e9079640b81e48003000440581e4830f041405c40019b222eec41a8dd108520d3447681870b5e079400f834700e212fc4ea8a8d001632ac40b881510d62fb4632898513460eac4dc89ff1a6a00020f2c1a702fa06120d3c1e50daa069c6c8842900e205f447488a90bee23b4381885f1ba2002c9ba923b195641ac30786a1101e193405d881106922fb402683ab23a63bec5e741e59b2210a4038817d11d222a42fb88ed0e06002c9ba923b192a4ccc30b834b0875069e6c8842900e205f447488a90bee23b43818853097e27546e881e500162c746608c9518ee19ec2168ca113c24dd491786170eca4d1c37d8bcf0296069cb2441e59b2210a4038817d11d222a42fb88ed0daa002c519417d801605f20d3c42907ea52d416e82b482fb07946c8842902fa23a4038829324ea23b42d78b1d0012325438984bf1972219c4be8c51034e11bc5b2846d19ca16fc42f8cab26661f7466c8b170c290796038829302fa32e442f8cab23a620445f641a782fa23a40388293001232e442f8cab26661f7462881a713aa51fc703828702962124426889f11422c5c0088cd9074e331c0f28bce852701c40be800b1972069c4aa82930ede214c6598e6105810a4e038817d001632e4429800b034e25540388cb30ee60a4a2e6c9551132075a160c9551dba555c008417d82fa069c4a882c08aef31c43878c8e87b32d9458e8ce683af075c48842c191122c7c2f0829380e2379a0ebc4931855069e038829300e2075c0d389311956202c9b242b7801632520d3c009034e1fb403888e903ae246449982b712622eec444891113aa2224038957920c20b0215bc0710527002c65041d7801201c46c8842911da002c83541a780e2364421488e91c1a23b442f906b193e294c6494071901a2eec03889190526036c4ea81a707b22bea0d3c293101a2eec038891901b6275444495db058101c614980db00e20adc40689d51b2210a44768bbb0e06075c0d3894f052620346c88bbb056e036c4ea8071085223b438181d7034e0f663c188990581069e0d3885f1896326c6f18c8e85830b0448741d781b6252c4158e151112244423481c928fe0a1c425942f0bb647e444b4071901a01c42e682b7101a27546e88d911aba23a41a080db12763d145dd891907b2075c70a8889122211a40e4947f050e212442587e90bb600342cb85b11ea5075ea0a885f03ad0f6606d958b2bba31c4444882d26562f7c60a8393168d0b064888469039251fc3c382870bb6212a15bc07111c90a4e40680710b99087e642893518fd069e6278c9f1bc6324a038c80d043e01c415b8967034e0f5c35b8dd10682239c1ec88d3204d087e03882b712ce069c35b8e02819b217c8704071834e03346e884290aee01c46248965043e326c160834705260eac1c98bc72136306a160c225052720b45f2421f903e15da038c577103e3644214891f11da1c0c2d78fef1aa615dc45481a7097e37445dd883500e2323c588886d05820d3405d80ef25e901c66c8891f177620d421488ed0b5e3fbc6a98577034e12fc43580711616268c4c289ff13720a4c112821e8527188c4ea8dd108520d1c1a680010756087e4168be280e3364448f8bbb085223b43818577034e37443088071069a02ec077865080e3364448f842911da1c0c1a581a70c2221ac41a85af1fde354c25f89d50042089410f89a3130a27fc4e994e311a61b148bb809d02b601c4240829328fd1b164168bd68aef23ec6c8842911d24ba42bb885f193e354c66b45779b2210a447488fb25d223b438181a7057a354c4068c8f205e18441a5843b29b1069e6c881a70bf215dc15e867b8e2e247c7a24577885237442fc885f0aed17e62fc8688834f069c33d8689901a31c233dc1a70bf3217c4098c74834f069c42f8dd1085215de409881b150e46945f541a7834e374440684291026206c5f391a521062f249a38688856f0334870885f1026313a0d3c0cd1b2223a40d385771e8a07f64098afa834f23ec6c888e903fa24ec0d38f4483fb08a4214880d03fa217c4098c3883fb3644638932f03fa2e1a114c80d10261e320fecd91265e24646e88d5d03fa30744158c5f105a2f9c02691a517921b14877921f190202ec33d926c83fb26045e483db105620b40268be725c20e4c7f340cd902603320bec80b177503366c88bb313aa11c4703817d0b5e51fc15b84b1097e374421483410dc2007c05089a3133e39fc4f289ff136e273c5918b3d10be07f41a383a5074e033457588d1103617e482a917f29962f820fec1fd164a08a259ecc75241a2a1a592cbb302fa11c44908c3910a6429c15a8a2700e221f46ac815b0dae395a591cd91176616bc4ea84711c0e05f415b84bf08523744a3f86e1003e267c4db89a313ca028405d870311f6188c7a080cd074e34e40fe8b2320e220348414b238452217c0c246e186920d341d283a7004207f454389a310be1b8225fcdd11b2210a425f8b8d00162ea45928b85167e2ecc59e8703174a217c5ce8b2301760d241d2882716e92cfe5d88ed901b6378c5cc4b3d964a)) (q (ReplayFast.packedGroup 6 0x308222bd0a91ed10e4e6ba8b9685d3019427140338d6200ca162c487082900c64a990610061027e0df867080f30ba41624035a11e231c35e80df08dd00ce301869912fe2fd2018ce2d002100be26a8773005e2d3401987630ab600bc5a68031006a002406d8b5116aa12e4340865714d62924849403391a22db2017c033005e00d44068b5910322d1403c8b2d013e2d0440d8b3107620e4c5a486950a32158c52689f91dd21d8a1c9c09f168201e4596881b16620ec440c8b45101a00cc017860f10262d840c48ee916aa1d1c4fb409f903601e4596845710322d144068b591662027c35586a516aa2d243ce8b3510262d844288b5d2bb6349400d8b50813f115c40c8b45101a2d6403c8b2d1ba62cd400283ab23ea27c4546809f16720f146c78e7d1691027e4068819168a2d6403c8b2d075647d44f8822514a243445a4407988ae20645a2880d16b207fc3598f1116722cd494c8b3100f20e4c8fa8225168227c48458a8d1a6a2d2203cc4571e222cd40ff8b39072220345ac8b3123ea08944f88dd111a601e4838809f16d2459c013445788ae250c5b6871308ae204c5b08819168a256c5a084bf16aa00bc0188b2d0d36424c52689b3115e1cf23b9c81916891c4e0ff871288af115c3b1c81316c11cf640d8b3088af203422b44bf901a2d644b18959097d1c4e4698b388dc31db46b345e1878e2d2a2bbc94d0fed13560058b64897f2da442f8b6089731d8c3aa887901b62d5222bcb6910be2d621dbcc6b0e0a31fa1d9c49f1ffa3f720aec2a5053a059c0ae858b00d10a9e4af88f3102a221c3f18847102e01344098bed109231941d9895f1a7630246c98c7708862bcc22a8457171e162c2c385b11182202418c84d509b601742ac82a700222f3c36680fd027d0ece4af8d3b102632ac47888f315e6208c2da905c875b324c4098c9487434b9c42f857686db217c84643658db615e430a435580ce2e3a15fc6791af90a4e01d801d005e267201dc00b175200ec4eb41a79146263a0bec6470ca214bc2948dc51c6d04be4a88c2d1f22225439e412582c201a2088c84711e6026e69793ce8127026c06c408f905e08b40b8406f866a4e4a036c32d08a64322035c04d0d7e1474088895b1bad014e06386951c6101463c18bba809f1484324403b94360144037805300da013c035803b162a204c5d28851156d02367ff81be8077099c01d808d01262ea4047802912b21df45c2917f2aca41545bc4093811a00ec1c7817d0fc6099c1d983b707420eb45c28b7116fa2de42298e29065a0d847cc8683034e0a4c3ff8848811f023401d805100a601ac036806f009e05f4b2387e304ce204c40c8ba5171201340478b7901aa04940978b7d065a232404992c70c220afc52a8e4a81272e640498b950d262e141d88b710a3a07fc5c693a7172104be1cc8693170904965cc891912520f4c5d8408f90322e244098ba51732023401d805100a601ac036806f009e05f4b23809307260eac1d28b7d16e22e140ff8e89283a256c5c88b8d172a0f4c9d3892910f102365d68a1b00a2014c035806d00de013c0be964710262bd201dc05100a601ac036806f009e05f4b23826700162ea44098819174a2e24026808d007612fc33b824b0efa2e64346869b171a14745b8403b811a099c0058ba910322e244098ba500a2014c035806d00de013c0be96470fc62de401d89f11bf23744554885f175a023c014812f170a049406d892b10f104968f98873109257dc048c2c91611023e1338b990d1a1a6c3408b8d16e22e4474481ff170a1e248388b80811b002c5d488191712204c5d2805100a601ac036806f009e05f4b2382670122023c0468b79007627c44fb8da91bf237445258a85145a2aa49108519171a217c5d68e89170a41c45c08a3f0c4224644a18354811b002c5d488191712204c5d2805100a601ac036806f009e05f4b238091011a0494123827313ee36a46fc8a4b150a28b455492210a322e3425f8091011e3a249d48b851232250c4ac8355898247cc848890310f104960058ba910322e244098ba500a2014c035806d00de013c0be96470fc60234049812513ee37e45258aa92442159428c853b171a202443991f310be24649d48bac824b002c5d4881900a2014c035806d00de013c0be9647012202341399119024a0d5410a86e106cd0d5640c8813174a231c847871314922a0c42f8bad025e2e6447989191286237c8488879085a2b12097c95911e5049640c8b89042a04bc5be8813174a1f8c046809308360494463832f211e0d545c083652442159428585190a762cac5c688090a12194432786b71086237c9d48d3286cb106c52689910bc20244047846b0971049640c8b89042a04bc5be8813174a0244046808f0dc20d941e783d511c22e145b88773149a26cc4c8812506da12e23b9cb89244214645c693a9097d1b865c486e10e271fbc91046e1817602340478a45149a35744d9812716e2037c7598b8c825f0244046808f01260cb475a8ea9077e34fc20d8469038a0d9407682930a76159452689b31322049425c8b71170a04bc7d18d4a8d8b041c95b45e1970a114c25fc85f175911be290864e885b1f8c2aa88090cda35a433842dd8fde18c2160c2a70b0e212a149c7e310124adc1c441a78fc62004130826301a200442c8884682fb203450d4071865a) (q (ReplayFast.packedGroup 6 0x30623f9c15701b608a464b878192861fcc85043b582ae08a464b8943076a1e0457987f39a5e18523c0c1570452362c64b43b5901a323c40983b4875b29044a783cf28fa359424a87c91a81055e3c087f3004e055c646887911a2234c63e8c190d562adc5ff8a6d192e129c1d6841d188d2ade43c88d118fa234c60c81ff178a055c64686ab156e1fcc013881b17c64ae46eb8eb51032311c4ac821518b636e464b4ab7956e2b140ab802919192b16575841b156e0eb63f988791a46311c0138157191a206c5f1880d191e235c1d69039061624ac5e283b1097628ac50690710efa2ffa3f9c8130fe502361e28dbd090a02343dd47f3958a1fca575ce2f10f12ba63f180be95970eac7824ac582ae1884646415782ae1e064098c9282af203464781571ded1abe43d87fe82af04746368e89023a31b43c88c47152630643c08157186a1aba10dc30b0f22435410d89788f03206c5f183b1074a2f145ff86bf21361e0403541579526306443c8d23004e206c5f18c47061624a44068c8f02ae55bc5ff4157823a31b43c8881b17c6203464781f5178a20647298c5b145e055c86a46af901a1aba08ec8791c5e047455bc8130fe5295640981f3800651ba08eca550f2221e455b80d503e6517408e41f391ae0eb43c88ac503e6311a562cbc510362f8c4068c8f158a1a46348851919c12ade52a8bff156e2b1640c8c5a956f206c5f1880d191e1e740ff8bc49543250c549c8d310f12a364a1827694db20347e24a6b80f641d252bd1bd0f55295663e827791a221e208dcc47083a25045f1811b04ed138e47888f3033a3e8422e90a1059253442714a53900a0cf2528c08701061e1a525cde526fe55e44894a3b9dbe3594abc87c98bb6185219cd3cb067239a23e3c5b5267d058e04388a502c51bb63e387c90dd922be5c788011095003e579800e8b83076c1d888af276a049a13ec8d518b107ce40983bf00da256c0f9827d0b81246e4068e948c37186c5e8405580aa28ea26ac33709a91796140890912161792065c6bf07aa032a3c0c03512350f4606f8b0d11de0f421afc78106bd28ce30791ae9437183c76a49ff80ce3b0a4f9ca83129b3dbc58244d198be312c4a092bb13e62c12198d2bd0e861932181c331060508b611684d091eb0cb461743d187a2355a100c07d0c99032e06f80cb040205c2438c2c315f205c2413cbc7177a250454347b98b0a306a321ce4301b64d62168c8f705a22c32199c333190917fe5e18c451d8231622d5c94124e1161660e8c1118422ee45eb80f921aa304a094c787025200422a4c7e50a91141e3a1852b0bfd023e463808e89bf15545c944898cde398c90e437181b20dec05c434b8c1e037c1de86a711e90b6e55090ce8503128414040e181c225343dc4119918604640b841eb83d6353a120c1c71c99082602a887082bf074c4ce41358d7a194a072c52b236501fe07a807e810b0cd409a801080af021430880570e6258948b64057810a005c0af80e500122a3c02b8bbb2c350396041816b02be03941048009010a1844380850727c908263088acb04824ef2072c08502d6020c30880e515961c04283898d0b55057e04286110b2a1fa426f916c826b12649644099826a04b4327408582d602149d98009067a495c24c923b02d602149d98009067a026492b4085810a0cf430881c9038e38240af916c810b0cf40b580850c222c3c0e4841920ca1bca072c00926e901fe03f8cb280af1844072805705b612220afc16b0826495c2c6820902be01a216dc2db19ee0d2c14e939885b714a43ef801701ca015c0b5808325920cbc408837081cb05ac04186112c7a03949cc93b322da072416d8651091216242ca80690552066496d4489ac7a2ba437942db8c2214a457482da81cb05ac30880e50a520cf45748d8724ad0396308963d02d6039492b88c5065e209c1b840e58012026624c84a91f75015e30881c902d64ecc04c80ef1022193c24c84891ca2015c0e281bb0b0a0394407949114d903966c08abb0aaa0cf204cc16b093212240e48e512766015c321880f0132204402683e12a990266308816b1ca2190c39980991f0a2ba407240578e5e2afc11d805710223c5a4f2cafd02da1bfa4f0cca1190e3dac3aa80091929275e8398bed2b02308a1e6c2350799113e227884893a7162c42349cf88624a8a0f5c74303d5208e411860287b31dcc301403b80760f62278c03b20f900be017803b09e1118e017803b08c526e601d802f22990dd6017803b06e9107e01d841e935700ec0179138934f00bc01d8b768f3f00ec017879e934700bc01d9296933f00bc01d8cf4932b00ec4ca499d805e00ec69b4987805e00ec52b4985805e00ec5b74983805e00ec989498180764e12012c02f007600924bfc03b217d25f601d90ea926300ec8c548e5807600bc88b48a1807600bc84f489780764542436c02f1c71210e0178982905f00ec01790ac904700bc67c47ff805e00ec672478d805e00ec4d54773807600bc4d34763805e00ec4c34075805e00ec03a473d80762612389c03b1345015601d80548d6300ec4cf4699807625f2301c03b1cfd0a2e017803b051516a642c8cad18f235e43f8456391823d4c19144d587122a4c1c2446191123b9423085a8897f4d7c93244a39eae3172085cd3f1d52128c08544b9983630444a0846f9026) (ReplayFast.packedGroup 6 0x4744cd811b000620346eb88d91af625c43d08fb708d224144568184823b256419488790eb204744cdcd251a4125664748959159a297c4cd880d2509266e3e481ff0c4620641948717101a475a4cccbf9018e2efa4acc7c9065221e448f8717103218b44068bbb0fc626345b580268f9320343e4492b98263e3460e48d98e2e2b6c56e8a5f150a03dc781919490eb217c543415b82b627443ff47c990f2536443c885f11a611ba3bec00904ed1d2e51b88788c4320346ef406f8b8a253c1e2821100de36f42f18ee68c3b21e44698c1b03fe28da29ac867134d146ea0188d88a2311ac382839b08360e4e4698d8b10f10dce30a8bba853330046038bb717f22fec601870522fa3e320d7c0ef1032146c14c861d01b621e43be880d1efe206c4ac86ab11ce06bc0028c03096214446198851180a34143f1853506e60e4a2e4cf7f10f1039e43c88d101cd16a660f885115e10f2606d8a928533203428d85c901de206430e8e0b01b621e4013841d096206bc4ac8791053231c4af98dd1145246245f388790b52565a14cc0db10f2009c0d7829910362344500429981b621e4495841d068211c44ac86ab11ce0e3c14c8fdb07924e74acd8bde8533256435588e7071e06bc14c881b04f50a664ac86ab11ce06bc06d8879142237446b78a2911a6462431083c905322ee2310caef17b9187606d861b902606122e4c62101dd16a61e488e711a238fa28dc0ef0c42146a046cdcf0886023228dc0ef103200a428d456581b6421228dc77d035e204c6278c410a36313442890e08a372fdc5de895911e63e847058eef1886312c02e881b17b506be06d881310e903be40c80ee82a3059c20941178a364752077c7c9148203bc406811710364d4a08bcc6701de31e45e8869502a2045c3e4880d1af232b41df8813103606bc2b282150b5230fc30d82ad13e116a62b287c9065a206c40683bf18ce03bc63c8bd10d2a32b457c8b3b06ba37c22b2c7c9065a206c5f7880d1026054465680ef18ce045c0d783bf18f22f446bc8cc31d6a4bc466892e301760664a838263133214ec51885c8822f1f240a880ef18f220346568cc30aca302c40d8bef0e96045c65a85a9152a284c2e481ff15962f4208bc80d195a0544077881b17de15943a581b7004e302c63c8d7919861f8c30e8c532006107488e8a1d14560fcc8c48287022e32ea30ec61d12ce203407787c910361594ab293528c3b03bc0a8880d0f92206c2b28cc327ea07fc2e44565902605444068cc316f634942e441af99764ba463c8ca3127606bc4cd43a9853a05b442586970b260042138ce5b1715086e4c1860281df204c40d856502a203bc40c961b18a632ec4068bef0d4a2b145e88cad02a2319c0c48ca312e2086c6eb874a81df15943e483c501de1554126880301b20e12077c151101a2b142b287c915f61a946a58bd11032319c0c48ca30d3633ec3078cad1cea19c40e38af5075204143f282710f1603bc30e42718fca2fbc020904920a6091c2858d4704e12bd62468c2915ea1e6a57dc60f05852bd644d941a8213183c73a8671038e0422575c30300f92b9e0e48a5c958b1f24520c81303fe20340a88c3d1985266e6518c7912763adc78149998d2a3e4c31847c982a2586a2b2c1511335158642484c985e22b9a115c1711a09054640c881302a10426084940317150546406856516f615843818151099220346568cbb01b600243f1881b1132405411591f9160d15964a78999196a22642b24561901a15845bd44e5a42a13922b2d0b11222243c24886791d0d15860a884c9101a2f4463380db0ac22a0c6ca894f07a5158640d8bef008232ec65680db19461a6c67d8da91492159429d8ba7048e09c41d68cd518a509c65f78c0b0e960eac138415198ce132440680db19462f4434d8cfb001224ec63c81511af2298452490f70ac1132665d84c918a6253c4068cad10a232d45208d650f92551a264ccbb0992203435f8cad10a232d43f18899045618544248aeb23f22b12575c8990fc6036c00485b50e9a3a8c80c8809041605c2562c7e30c92194c0b8861301ba082c14d80691012161c2ac44c98992158640d8bee8993319c06d8ca318f21a34004893b1976250467d811b04ce2b1497b87a119121d4c0ff880d195a05446bc8a611ede29244288b050ac232d4439853b0fc62e9c7ee84c910dd2b165408a5f101a054255bc0170aa62b02528ca51122d29b6041849f2591208e40f8bba858f219434c418d831a0b1a3aec41b08460b1c013818d893637a40c68dac8eab11a41f945c181820324411445f8fb62eea1b6c75d0eaa21e4004811a86670db422f887910260ccc42f880d1e71117e3a98a6d103e117a0f8c0410f1e07c42e04a6d86da0024199885f101a42321b6c36d102620348d58f8286db0024409880d06da327a3f9c2b924750cc63078b5b1d121a9c3f9833124760ae4512d23b0aaa33722a8c5511f910cc63ee87e90fd6034c19884b4937f1d0c95e47f39d122d6c3078dff24751e3648c88f282eb1d0c5868731279e05d451243b58e862c34398829b073d0ade48c88f3126508a6461864c83e326fc3c64157856e046e4068c8f1026324c0f888131926206c5f183b5188e0c2c0ab80db191a25041148c971286203464787f3275228fc4798bff004e106c11283a502364f0c5e2846b2136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31da1d7c4650d0e04e44998c2326e60ebc33c8dd888cb04e415a8687001231dc5398139126624646508f4f111e366440b828117da175440a8c6513523024184856288bf36642348f4f0ea6002492d8c951966328458e8c3b101632ac40a8c651f1a297c75e843b883620ba1d4c919275100865fd865d18d5007600e802104e90e862f68799083e12f2023c047073f17848124397877218042fd879b03d90d964ab864d0c9e16ec3a681911a2104c619a80570c2245d4445817b20760ea49cc408b854a3f64045839e8007000c06d88790262247430d43298fce1f940688ab8826304c43f18bbb0fb604c6406832906ca04c400192b90ac90d96001813106524ae440980db10f2217cad14329826220341b28329023634945dd43299032204c0018365026e20341cb8acd14be37e41d08bc9103632a46258c5f0e1e0ca45f383b10082384477481fb0a690e8640c88130e1e23a4b2a857b1f4d0e5e38781311032204c0018365026e20349978bbb2a96106c7b48503072e40921b2c80d10260d921b9c84922ba2302098c81306e6203440c800301b621e43c888e9074230f435581310eca430c2aa843b17750e8640688192c9a117c40688190c460e84912869510e90e8608d870f1036117c1b9880d1032000c06d8b83258a0e8442f8c3f21090e8631192c50742217c5668bc914be39b222fc81900060dccab28963026e203406d87c910f10dce409880d0006036c0c288e90f9e000a1b2c8e90006036c46c43298046007c3194221ab662c9a10cc9391b5506364e686dc828b3e4483086791591000e001880d103605143118221031a23a4409881924fa444c46a84d8800708840a280030c4608644b8947c8433203440d81450442063419488e9102620642c2821924f9088640d880d000601446908365000606340a288191026117c4748b290012046c47d83291132238440690a306e608846f580f686e720d44748b291392188c8598717214613641108acd159e2b445698a5f1ede2a144c8862b06e61fec393879f060a076c70e436591d2000c0c681451032204c59489c900120ca438b95db1e5e3e5c2e3893e828b05144098278828b0ca449a88a9028a000c004811b0e2e11944a7880d1036238469090a311321f8c7ee82210ea60d92232c1450aa5113e4a58d98828b20640a2420d841a21ba10cc8d508c905160018219129609e44858909129e24640c6800902360ca438b880d1036238446f90a3009a553469087e304422b345698a5f132224ac0a28027084625dc46e8f8d17cd051637b80110fc618544248591054a051405f42218e2e4cbcaa5822108360cbc227437390be317c5828be68433000c10c8edf1a41086600181c9031a086491c880d0252177c2ed855f177508660e4818d0006086424e8011101a176c1b942198392505c3c381fdabb634820c6c00304320634485880d07a62eea0c6c18d0006154c4a58219067e0f2c0fe8335107e1ba41c382610bb64f1c40687e51d4d07f60c688190006154c4a7894b123207fc199800902360ca438b85e503fa0d9656389cd06c917960c681ff0006252c13c894f12320ccc19487171f2e2b445428f032b21154e0018d651a410cfe0ff83cb20f620044424219831a07fc19983cb0006002408d83290e2e188c7d88219111e2264451827905021ba40088935065a0cd40cf88851032562448987b528c2009c12d940b159a2b1c31a8f2d141a273457f8c4117ba31845fc81d90db6377452189b88433000c10c82811b66000c10c8491268a06340ff83330012046c19487171232252c40d81fd159a2b1c5688a5f139a2a1436d857908be24640c68003129609e419481ff06661c5c7818281092211a41e580090c462064a05804d18822f7431787a50f421da405d81cd0bce2fe409f85e5065a232467485530165086648b8002831b000c0c680bd014608644d3894f122902f605e86788433188c001818d0512206c32a836b0012046c19480a3268a009c40c90b30431028e45188a505660a040088faf1dea409405187bd0ce90a2619f867905120a0445189a685130efc196881b1b5a3aa41448f72934f0a044bdd0e90aae409461486748c4b22646828fdd21d240920fec80d2a950636001800902360ca438b862312f618940fe932f0836204c4d3833f1d6a06341938f97135722647e349a78006188c4bd862503fa204c004811b265e23a4576885f101a453a0fec97b03f91896311800312f623a431288130c851896311800312f62034312497b93da25c640c86ca8c4b0ca438b833315a22a14312881306e91896194871715a22a143118edb06661e843d285f3233e076c31249598e2e24d47958f028c6b000c004811b06521c5c48c894b265e57ec13c4375950e3c2462742d790be05ba110c8e9165223b47ca8f5b229d086631188e922fe0b5c49c86231cce37ec47482d728c21c5ca5e8acd15a22b4c52f89c7150a264410c86350c56285c39387570a1a07c45db8af722663ac44d542198e2e08644bd8f2c84331c5c31189a108663ca47c08acd158e06f45da8bbf0182297c4e682210432285c1ba862a925b1f8c4c640039026000a48fc3ab1259236661e8878800721e440680030f91117e3f1845e8f93234474e411d9ab22412001c7c912b20efc196832910f2247c47486230e2e206c0ff88191246) (ReplayFast.packedGroup 6 0x377a359c813232102364ad808c8d5723a40d78919011a0c1a182c99d0722130c182842f07b11a560138c3a8c2711ac7469163285902be05787ff10ba1a62057c46d051e0c0405783f6809f2c3402742238f42088c30946458ca214bca7443718d324b420b3c335131a34143f387e50de604149dd838c827b03fc09d90251f5e04f4764413b81fe0cd486586750aaa04f485d838d1f5e04ec1b8816719fd18d61de832d1b8a1f4c83c461b84c22cec8128d9701a1184e2d786028c0b1a8c8d045ed8efe1bdc8f390250aaa197ca4744659112251423289108bcb122c7ee45dfa1f619e22eac94921f636cc87645c78fc6096c6ba879b1cde366c06c8107256e0b9a2d4c8550c0516161978e0e83cb1fac3f488450bb617640f2900c8af71fa44234577824a211a018c953006224f433c403192a64424018456587720cb41c241758e8a05d22b1c3b5046a53a429790f88abf2264a7d44e3838629b2210c491129236140e3850284d30cb43f18421204a09841528d7504d113863df92c0873f345c33640d7873e359a027c171009e035a26ec0d300fa0f9a26dc171009e080212ac8c302e2184c12a880920922ad225cc2252021072617d81c90bc6004224ac9691ff6003a237c96908de2bcc39f86010faa136c460446f82ba18044b4800f117e520a0aec96908dd0496151829d02ba00442c3926b0249121e2438b7e88df46e447c43f190d21a621f6cec9185228c20ebc95503ae20c4aab8ece87bb362422381bf19dd06e61dc832d0f36138470c81b90e190b7e0b88d9f040106b60268efa82b710dc4ba40a1883a28ac5148a0d13aa0d241f9942d05be06b4050817902b50f6e42189da879f00240ab429fa04a19d206bc1710c92193429580d700d108060b88200823738d40be86450aed03e684788b08197206c5eb80cb1772046c1e78c111032304c4098c21101a307407c8c15000630940d783f1183503e64068c1d1032304c40d8bd7102630841e78c11023603e40658bb90d4a183c254818918360a7c3a390d5184a28bc74a87531686394c3f18fdd0aaa523c6dd43cf9032204c578811b18420f6c1e78c1500061a4c61243db81f2046c1ed8c1b1826206c5eb80cb17722fcc3ce8c151842217c25c43db8d56259c40c88131f7d046e271881b019611bc454811b103220343dc424b9ca60fb485a411b9032092c2378fbb07b6304c406811b18390f6e454894f01f212546b28e892235092e2378c1b1252309c07c83db12324fbc44c85a881f3204c61080f912320f740d7824b183624a461381291b66176c30a891a87bb247449a8c2701b6306a125c0f907b6204c6108c25035e443460d8929184d03e64098c2101962ee426e83dd182a000c61281af283a306c60c80f9103244346098c2719e2078457840f987ba305400181af184a137406580f917e62064365824a81f3305c1ee8c15000606bc07c80cb1772306c26e8c25283a2b0c4098c212452357453f8f030af50f7626e83dd09733a2461243cf879e1a9425c44dd902613740d78003182a2064271880d0311138e60b80db1f71137640c84dd182a204c610881b17ae203460e8c1b1822032c5dc8c130f724354352860f0ea619bc74a8e4d1a0913764068c1d10260a7c6128c1b1822308440d8bd701962ee440c8c130f720fc64288691183e270c61343dd90260a7e68f8c2081970fc40658bf307ba30444b28c21053e238435f84b99ada34c2065c29f09ba0a7c0658c1d01be0fc435f882d0dca30840b8929b07a227d21eec81b101a30741ee8c2510be11ba1eecbd707e224644098c1d16ae0d0482a84b118420c2c4a182250aca309c14f878907b90fc62af829f21161afc70984b9184a204c74f8c21101a30744288c1f147e1f8c27142b18e062c3415889b9107a0fc436f455f835e12e64098d1f04f10f6e60884b9035e036c4908c26853f30540018c25035e204c60d8c2107b6203460e855f11ce19dc36386b31826206c5eb811b125212e4613941d1a7a2b0c7c58bf2823730540018813184206bc60d85f3182e4e9c14f811a8abf30540018c251286309c48c880d102630840d78c1b1032304c2f9868d0abe2b0c67887a11c0224aa2afcc15000620646098c2512b630444a1880d183a06dc02c8c0f1f76206c6928bd717e641547aa43dd91a2305a1edcaf1182a000c61283dd1286158c1ed81af07aa44ec60a8003184a0f742b18c19035e0f6c25c88131842306c40c8c130be64e9c8b38c1687bb30540018c2507ba06bc1ed84b9071e0f542b18c2719e2157c2bdc819182515966088bf313ce303a2b1c3db18223054001881318420f745eb830b035e12e41ea8bf3071e00242b1455f9822204c6108bd706162fcc47481af0c46157c5618563836e20346078dbb2ade30722afc55b1026308447481af18363c0c5408a5f101a24aa2a9c32d1a0914d629786368a074144715445f856e124c48c8a4b056e12446f342b7923224cc09c8687028a0adc1d7c8f11b322c3416693a9075e3e8422f828109b33f8468c445fa82e117c00881c91e9d117e7a988150c090ebe9df8ebe828b1a1c09c891908be051482083ae88cb127c24e8011112a34642ed884b07fe23ca04dc09b108d117e34381391266246423283af282e379c22f8009111224349fd80110fd239148ec445f923224cc09c868708be)) (q (ReplayFast.packedGroup 6 0x6bc8b3901d00ae204c06a81b702ae0014065880d11e6113407e82791032187c791870511aa2ff464089a917c10236382862f1aba29fc781808d10a23f7a07ed26f07be043c07588e7103228d205fc00501962a4c00280cb017e03bc8b38fe8817f015c27140a990a603ba02bc0a900ae00140658a931132171202bc05700de03f43f1889908ad015e02b80bf01de000caee8c43036e24ec00280cb17f610cc1c881bd10364e7434440fd817e03bc0018057000a3fa406540bf81fa01bc4a187d9017e3bcc489412d804221e2086cc430e0a312207ec057036e1e0409b40bf913e04c2056c4c910de1052040c8d50195015e02b8899010102a600283c901950206040813681332b44542885f011b312c64092f718bd020602b8081000a183c8ba808d0132058405640998c1e1a9480c806300ca1fa4290852909f213dc45e94db0ce219b434e80dd0b4629ec07e85e30f150236307917500ae020404680690116026405480ad867a3c4c05f40a98c1e0234034808b00ae0014065903b0fd214942c5832f14a61544a6d8f85002203f46968ef325050266054903b0fd2162c7f6408d8c1e45d43528081053a02643248f41011a231419e84f927d10266040860f0d4a027c225829d00ce00140569257118a0cf49f48cf705de13fc3a686710cda056404c87b111cd02b6040860f0d4a027c202903b0b49027e14e8411082a231419e93e919ee13fc04f4057a9f605c47e3829d015a231419e80570d4a211c66f858b203201a202bcfc7015a103c19e88c5010253ec02b82a3053a05c4002884719be162c2c88069001a406435b86bf021a53b43c281cb032e064c32840cf8c9240842da8846815b53ec115405785460a7402b93df273200442ed902b13ca103c963408da07602a420c40818102102c1158081081640ec20691750fd6184417481c0810300140409175054a183c80491e91f7502265fb8bf9160a2f52040c089010200140b880ad019e40ec3f4840902f61a94254808d109e13e427f859123f2406432793bd0ce21f5c098878b0f6204b4473417b819e40ec20487e9109a033c2c88131026f00147dd4131893e127400640cf82e22ba2056c0050196122c549408b8d4a372a044c32f2076022421e88b9164e02b432d4089800a0224461860f09d6023424f8fba81130cbc81d800522ea3da42c2865b01720714045808d10960a741ff8088811b1964990408b908a403492785b50b661942040c00900df21e4002802191a6032a002c335000a0084004861100ae21e4037903b02f645dc7078731026205b434b80111b4630f2037c0210102008400283350c222aea010c021000a0234002813702e2022c010849b00de036c19a89ff042206740678ea91b5a06fc20c82f11a0a4b22108c49b066a2e6c6f48191037e0e341788d050551033e0ce84668117008424d806f066a033c10882fd29f60a9432c892f1b5a022a17ec005066a08ac108c0210936036c0028335026e340c10882fd020a13f48fc42fd82e20bf4a798b7309fa17ba17ec41924ae4b247d48a508423008400283351a0605c4067849b00de036c6d683870796255c1b28f410ca2238c27e821112221bcc83d41378042036c24d8005066a3ebc3f38261253a282c41f93b11082238410840cf800a02364a18a3e8043204c09b8005186a02340108005066a033c68187e5186a05c40d786a5020a34b43388a8f22f104de0028335019e1f6c68140e797c231645828c84819f20340028813186a4a74307808d81ce0612010c80d000a30d45dd4005811a03bc0018021210e15c404680ef000606dc19a80cf188612149a486ab07ba001468240cf8ae202340778003066a0bf440980cf077e206409b8fcb0fba29aa067c1ff1032033c68242fd89620234077802106fe21e440d800317be06dc49d844f17f60e945d98ad313220bf43a3939d18ea207c638444f811a03bc010837f103606dc52a41f383e603ba010c08d01de000c0db881b01b601bc24d893b188657742278c750dee2b4c4c886e50caa1d1c5fd80210eba15ca3a3c0032bba310c637843303fe5392372c1b7011a03bc06d893b000601bc62195dd0dca1bde0018f7711da1d745fd46e5811a03bc06d800318d606dc2278c7500de310c637893b02ae2b4454292f70d67206462b444f8936113a2b8c08d0ae203ba355c0ef000620944158fca8ae3000c271cc73104649421bfc8790006248499d8c3f18850236046881306fe2034786437f811a1aac47481af036e0cd42b8837f1286126c48886b309c641ea1bfc37f10f11ace4a182108ae306dc7a44111980231bc5f28c5d00ba2f1a04dcc8518fe320463583b70ae23162046c80d0d560cd468287e3011a1acc1e5809b0932125c008889b0221026e3f18335070a23cc400809a8d671aac40683351a0a023440c80d51036444c3598d6504ed1b1e280880301660e32359c49b04ed023640d8819009a06dc7ac88e9035e023406a83351286238446f88790d660e1c24c919322291ace3f180b30a0a445407d92b7108d1aae40688190d66204c0db86aa8d670354316892c8d57459c43c8f0d06ff2064311800301de203440986ab011a03540d78157236e1acc40d81ff05324b14768837f0eb236bc6e3902911050dfe0018813258a06bc8db862306fe27ac428962c86ff000c40981af06fe) (ReplayFast.packedGroup 6 0x206418182c301aa2d0c2aa807c811b006c40d805781c6204c65480e704f220646318c750a322a1c035869b1632313c046806f000a009c02b8beb01fa055c38280f7015e298452f8919060e292414495db21ee23cc9298cb10f2e10ea07ecd2500b102be543804100d61a6c58c8c4f000a009c5308a651aba29244d9899114fe43dc0e8878f06ea17a43ff81f108d60e8200dc0e701c6006c01ecf1103fe03f200dc10901ce038c409806b00de001401388d7103205ec02c81571036064c00d88ab05123c6c47980cb08d2106c6e285a1038246dc0e580af03c200f402c8157000a009c2888ed083c32f041cd8c56815f055c3ad87570e0a1c2c4f586d70f2a2c0c5ef80af18e5072e0e090b31d161c140df41c1928246da0dfc159155602fa00dc0e7103201ac47d801a832701640ab881300d601bc00280271232250c8db887908e21d644828ad502b105ee40d80e701c62064084806b216600140138d2502ae058448c894310f21d647458705017e29f46ac8e57177a31040f08c4a82c3039c6928157103201acaed88790037006c3ac8e8a821719b412086708213039c07180050d4a183c07488190212042c2a988031685042600280e30212250c43c891901ce206c40980e91032183c035806f00b2055c3ac8159154a35641618ccc82b300f42f988b30cca4922084c0e7000a03a440c860f0d4a363c6eb816081cf235c07388ab011a01bc071894310260f4c6418c8510a2203464040e7811a206c5f08c4500d6038c4098c85128201bc002802711f611c46fe83bf065a039c5e18af902f6394c0ab906f144e28bc6ac8a851cae03d43f18d0318d60edc78440e7901a01ac04680e3188a206c6fe80e7154e2064037800501d2502c6358c59077e320428c82ac81cf204c40c800501d2039c43980f50fc6203442485530d06064c75a8ce915363712071c08d00d601bc002802701de000c40c80e318b231ac622833301d2204c49c84231786321434d85ff1512264485a881b17c1038e40c806f1036203402680e31e2a042457d82888213204c40d806f01c6190c077899b03e5038e096881910360134406881301de000c03780e30a3a3f0413c40e381de038c47081fc81c7002440d89c901c6183c352880d0c960422071c0ef000601bc00280271fca22da046c06b00de001401381590efa055c04680ef1276000c4098c4318ea4d8c10c8ad1150a4c0c359408d8caa0564035806f102602340718919060e0f4c40c86cb101a375c8db85ab0195038e406815910261df40ab806b06da038c63a870506ea2a0452f881901ed038e40c865502b201bc0468edb10260014013877d02ae01ac1b6881b1d161c1405f8a8114fe2a2452f89dd132218bc31586dd017606fc071851917ba092c62041bf80de57f4685816e811b204c32a81590efa055c035836d00de235c1ea881904f2234446a88ab0196250c196881b101a0f4c6748b3b01ea02ec04681bf236d0236a0584a3011a4d8a0dfca79036f00f40d9c7050be633249d38be6832f231419441939036230c19683d5000a203459d80d10a0a412cade84591d6905ee35c855300b1056646a80cb101a0014074865515f205c440d82c281d307d431e406b81d201ac1df806f02b251e2035c06f02b231fc13b806f1892206c0358813193e2f941d8817b101a00140138c01083a0c2c64d822510a2217c9e18c9d01de11a44a18d6482f701bc48c817b07a632720bdc81300de327c42882bc82b3206c0ac806f18022f946248813193e0014013817b10f246245158a0d20e20af20bdc0e9103601ac089815907be204c03780bd0146269c7ee862082b303a4035811302b22064406860f077e058606a835104a223220acc06f11ae0584455881318de000c0ac80ee82c303a41df80208217183c35287e3085a3c9a074c06f021621e451b880d00de326c00280271892042c43c8471060e01ac40d8be5076203a4600841d044a4f0c185882081d3042c43c802100de204c64f806b0226326c40d832d02c2214464e87e30aa6409471981b30d0635d47548d3f01d221220b0c81b15f5042e03781610216363c4a589430a29042e0b0806b00de312440d8be50762044c63f88131032327c62e80410216091c77489f11ba251444068be5000a009c64d907110e23002085c06f103231744098c9f18fe206c5f2806b02263124002802711aa032c4068c9b02163004838822515790586037806b022631bc00180ef1286239c4b8806f18de000c077894310262034aed8dde821734fc0858270826f217c077406b903604dc035816102f604c6004813082f701bc30e8bc682c301bc5e38819009a058443c817b1e2a00820bdc06f0e9605860378137102605664a183d30c4101ae09b806f178e056440c806a82b300140378bc7026e0564065852d00de2f944098a87057a01bc6248c01074a0014013841d0616235c112885108ee4f0c64e88ab12320f4a0acc1ff21362a3463f413780de03bc409880d23562a1a098c94300de001489d406f80de043e0d780030bf101be409880d103206bc06d887903121f2202bca8707622faa002c80d00de015c00280cb17760e4c077406f80ae20345dd80ef00de4f3c3a188f1000a03f655080ca81ab1a94307808b0c9e14cc27b88bc817f1e843d285f3105101be40d806f017e000c07789431aee))) (q (q (ReplayFast.packedGroup 6 0x1a9402880ef094e032c549806b8bbe1752028c80d001a014440680030ab6204c0c48185235621e44068005004e000c40988e91036234c06581ff250a000452281850be646a442f8bc90d36183c352800300822a7202cc9291e05000e40c805917f201ac62b8003035e3174077808b10f20034a0e815712b6206c5ee88d118b220348778c5f123e2efa02cc00d00d6206462b800300b1022e006806b1032315c00180ef1a7a003440c806b18ae000c0d7809912462efc04580ef283a055c62e870512b62fe44cc83951dc502660458819001a48e413e408b80d6206462b800301de00340d780cb0922340468e833f001a01ac40c8c57000603bc06584a70922256c0d78f1b0d95022646a8f0080df03bc0018fca80d72064409800d00d63164037878318c2318c5ad80a880df21e4006806f12b62594077919718c501be0358c590d4a00346a5802080d70034744808101de09dc006894f092220346b289b480b31a4c077400d9036003200dc8630e0d003602c800d1f7620344098059001a49f400d8c4b10be21440778c4d1286145a00dc81300360164006927d00d6300c42f80ef1286145c6c1406b902601640028027001a49f403589410196107403792bb00b22f84006808080df0014013881300b2003493e806b145228bc0008a8501de250c28b88191e0223c41b687031dfe187a02cc059101a206c045800902ae01bcaed894301de000c0448c4280df00240458813003601bc0028ea516f5022e0458813189e026406680ee813301640458813189e250c40695db1175022e40680af1036006c601881917f2204c603806f2b5e00340658005004e183c5ea885f01de026495d841b017e1f8c46494d1011623dc1da80aa817f006c2004099801a032c409806b11ae28b47b78b0511a60262045c60f0d4a2064006801b000a16b4045864f0a66005caef8d02815f02bc05f881b17ce003406588d711a6217c45580ef1286576c8fb40bf9026134a057c819001a032c409801b00d600140138267015e09e454383df01aa076c6c780bb12322f32057c00d01960014013841d08d62064409806b11ae25048538a2b14522834000907101de234c26880999156270c07a4089801a032c002802708d6204c00d806b00061c2463a8bfb0ed22f7a02cc12d001b022400686231032206c0ff8813003601ac03788d7101a571402c8bf717f22f546018bb705321a440ab80091155016600280270036003404481ff10362064406917f00b22ef45e48bb51eaa2efa02cc005004e022400d800d0c46206431681ff103645fc03590b3000603bc063805902ae1c146b0841d21c231048838bda80b3358c02c400d8112204c00d806b00de0014013800d01322fec9b18c43083a07fc40d8819178242cc8bf94e517be315c1888a2b1bf22834523827b0fb6050a04cc0890132028e05e80a3134e245a04cc00d00de0c1c044881300360014013881b03fe02640779461101a2d9c0008a2905ad0266044881303fe206c40c806f060e21e4352806b000a009c04c80af01ea20340ab875902b22a946ac8e57117502be30786a50fc6341415c8555085a0e0433840998036001402c8b63264a05a48e2400d902631d40c280891026001400480bd01464ef46968d450aae155408380ef001a036413587cc811301ac044809918d60db440c881300de4d8c63a8311281602fc06780af101a31c442883d318e5033e04490870133022440c80bf1026033c13c80e301ce206c43c801b000a009c468880d0131039e4098279000603bc035806f0012055c4a183d31036203407a8f01036e46da071c81304f201bca05806b060e128c40d89410012055c08690e11f162f6a067c8190112204c00d806b00de206c0678919060e20341e981c10485033e037800301de204c00d806b000a009c067800902ae250c1e9870505a6203407a8f0114c606cc8db40cf9026006c0378005004e21e4155911111a256b205fc08900362fec00180ef0262006c2e4408990360222057c005004e00240ab8943233a03ba046c9850dc502264068005004e022443c88130036023413c88d101332ff46228be11902578c8c4408d800a006c43c806b004e09dc5fe8bc3188a2f846ea8c808113206400280270012055c409801b00d62034044909b04f224644a180ef0e1202645b54089901a006c03780891186231c0b887fd09aa23841e9924511e24584586949304250226406800900de02243f188991a0a0f4c7a6894311be4714067408980d602340048157102649144a188f10e063c041b6808913c64382046c08d015e2f0a046c6810119022640980f5003601ac0378005004e022407181bf017e2facaf18ca881c70014013841d102601ac03784a3104e250458c8cb117d632a48388225141e28346d4882f096625e205fc005004e107440980f500d601bc0b781bf150e2fac0ed90712c661e92044cbd517f22edc60387c5011102be34d8c58811b1a145df4057a11e3f5c2a382411a8500f60ec815e8037038c073803d01c6039c00d881b102603d440680af00ae05844a180e301ce006c439881301ea1f8c40c880d015e206c02b816111c203f40ab806b216601bc43c83070eb23a2c38280bf150229fc52f89dd0c5e1b6c46980bb0af2032c97885c3109d006e40680e701c6204c00d8279011a02be30786a51036) (ReplayFast.packedGroup 6 0x124487243958c8e19121c9c0bd0c490e460438ab68717007c2e0438182e212d21bfc6190859008e01189a2866f019c55f40cd866e033212ac60f04a90dd63f48550857b186415e436d8f1a06fa173c7e505cd0d9630784ce86a30ee4386433f8fb617f219dc7e10df90ce6462906c86671f8c6ba43298e0a3e320e4c3c703910c463078604824b0a9409240e58e8603920bac33b02e90c1e4a384cc85fb19fc0b842fb8fc2236a178c00b02a1085e4a28216837706ec26342ef8016056a0e4c0ff0bc240940e442d7a7122b9c16b41c984b64fb41c588c501b2155417381c90ce90ba6380815683ab03fc2f090251ace02d45fa825703aa0b5c17982fb118a036427f884e85af03fc1e3838885a723143f382630fca04141c640038006117a0a2c00302890ade00182b68587000c26e42bd8006289215cc0030add0ad600189d6855b000c3f942ab8006278214cc00314dd0a260018a3a84fb000c559403b800600ea13dc003095d09e60018d0884ef000c29b40a580060292138c0030d1d017e001805e84d7000c2b54139800604e2132c00329d5092e001954e8487000cabc42418006484a115c0032941087e00192748433000c7bd421180061a1a106c003245d082e001923a83ff000c2fb41fd8006338a0fbc00326e907d6001909483e7000ca1c41f180064fca0f5c00326650786001833883a3000c6f341cb800633ca0e0c0031f5506fe0018e0c836f000c66541b380063cfa0d7c0031545064e0019364831f000c82f41898006474a0c2c003206d05ee001909c82df000c364416980060f920b0c00307cd057e001896c82b7000c5f64159800632820a8c0031639050e0018c50826f000c4b94131800632ca096c00307c104a60018c228223000c65c410f800625aa086c00312dd04260018cbe81fb000c4ba40f78006319207ac0030da103be0018c8681d3000c36940e7800631da071c0031811036e0018bce819f000c65540bf800620ca057c003194231dc057868d102a3192057c003015e328465f8009212a02fa066c1071c3d02fe0018c770e2e205463280bf11da2b3452f8ed7056902fe0018009247612c420d94a1084609a434a40af800600249ba403182e201f410083e30c9d002644480cf29f601840048d130cf250449a289fd174d00260018889019e53ec3f1808100c218542bc80cd015e00c42588933001220548fe8817174e09946f4841b001632fc83580bf03ee23b2067c6150af222243f18849019a02bc0188009019e2e3c178820b00ce4c9c40b826501aa002c00184b11266002465f8c3b20d602fc0fb8daa81ab19e4812934f122d033e00186150fc603340578031096224cc4058009102a2e9c40b84ff0bb215640058ca1197e32ac61d906b18ca2fb46d58acd14be28347c6907118ee30248478a0a8063000c0058c51006222249958de6819b2224232894511e23af406684550f8e2bca066c94511e2033423288890012067422e82cd0592136442487e91c8a212a066c94508ca222418488f311e21f1c6e240af800602ba065c0030746308c2c78c50815f25444448b1f015e379a05fc0030012055c4f08cbf20d61b6a057c95108c1026e001892481331f7c27d87f68117000c7b24089867a0542040c577109101be245836b066a4d149bc8b1b1b863a047354051a8222b02013c0031222056c48b4021800635940ad8fdc801b000c8974005888a0a54806400391ae0034001802700de00141d688aa800b0084013806f0fc6000c00280e900a22be41968d0280df01bc406881316f6000c69d800c80df2034409903d0019014601380030d4a0034406947d10362bec096402790260034001869300dd000e013810f1026009c001855b001a014443c8081283a256c40d815701125174491809b1872234c06583c5101a022c2f98759015e2fec5ef8c7117824e741d5804101322a0483f87a0813337e45068275068e0bfc20d8098815f1d642ad870500b22a0452f8f8d23ae300a04dc0030ab6009c040800d0112517440d805110f2204c0c7880d2b8a24a4045c11119350226040881b00a221e440980270006156ca05880d0112026c93e90871252022a04dc089001a020440d88130006156c013880d00a2502c25386cb04f2421c066808b99362f94600800d12b6000c11288f10e063e22044c00d0102009c001855b101a5074028906f02ae204c13b809a8103204c013806e80a3204c013805100df2034037405180a2032c006881300d62034044800d0baa01ac028881b129e002401387e311323594486820d209204a2028c00d129e0f14248880d1aca2884077806b0115009e409800d004e014405780db035e0f5c04095f4815f2034006802700a202bc1e280cf017e32a4ac280ef0116061205fc02700a2033405f40cf9232003474487b725d1033600683c511ae24d449480ef011622aa057c00d1d12032c013805101de235410f40279036204c406800d11ae009c61c88ab129e07ac46b8005187222ac06d8c9f0012055c13c80ef0e12512a054c4e509d1022e057800c804f01444068003000a009c46b808b0cee1adc05480ef187a0ccc455800902ae46ac2f9870923322daa05fc80d1e4502be24885d51a3a2004210405580aa3fc2054ce89001902660c588f881170034744813700a220340068e8911b227b48094051801a)) (q (ReplayFast.packedGroup 6 0x264423187a7029a01d43b18a0714b217d42ad855d030a1fc410a81a901c610c411295d0829b05644558759029a1b72090c0f30eb2050c0a887130d32281c3ff847b03a6241456d8add15be2624542899108c6261c3d3869b0aba036c3f88215024206a6224832f144504860a180e3033e089418640f38eb2050c0a887030e1623dc960869908361ffc23d81d3120a067c75c409d8fda18fc073808d0d2a056400188ab0eb204c40e5885d10b621fc4408837024206a437181590eb20adc0a1815114ea27744c88a7f11a2234c07781290c1e26343f287e7020a02746a480f705b21cf434c89c10ffe074c0da80f30d36118c38188f72582106c0cf84bc85b304146a4860f02ee1c2c2318677030a0724069804d15c506a648088aa82f3183c66e80ff19b62632090c131106e000c455888110fe1fb431f80e7011a1a540ac8759056e050c0e5885d10b621440a8814b024211a423d8dbf1306038c0cf8a030c061c2c0ec843102f21b6c5388a75141a264477882d882430484073419f81c6049e0c480d48243052c0ac88ab0eb20adc0a181f70416183c19a898d0fca1f9c0828d49017202ec12880d301c6036c0c283a7024237444ee834923961b6a090c1db074e27145148121024e273c0d48292811b056400188ab0eb20adc0a1813110ba216c0a88471011a2b64482887f110220e441b836107e60fec20f8354811b000c455814308e205643f6863f0262072c42e885b02a227541ab808d1076067c1f9841b075d067e38186d911ee106c1fb408d800622ac0a1847102b21d6415b81510262216c42e8357120a2b6c54b89dd13aa0fa43f6863f039620f436d828f05221c0c385808d0dc623dc34c84ed02aa0fbc3ff819f064e16fc6e280f708be141a1abc9dd0eb221fc440883706ee1c2c1ab43af856e05644558759028611c44ea88d30252241456e8a8507e6107440a80e311ea036c0c28f0686ef21fc44088370dbe05540a983d886c3287c4d7917306af1b8c34c835582aa1ffa193c85b10ba1a641f983f510760a3c1488155130a1ffc287853d09e9067e45581430d2a0adc42e885b02b2054407188d101de0a2c3858603033e374483880d4833f22ac0a1869508e20adc0ac8a2915b23544106890501b643344c18f19033e155c24e428b88e20a2c56c8905107220dc1f98df70db50a2e4ea89dd05160fca191c8d30251000e3f681cb0c7e251400180e716020c261d788f280071fb40e5815900060a86346824b902a03da001c7ed0c7e072c447894500061d4c4874003928a0564488890f00060a840e8824b00410a861e78705128a19e47a988150bce03dc74d87a0849705641e78705102a03dc7c580d5902e056a04dc00d0136002c067409b90be129a04cc281114602f44bd4021873a008404d80990016124414084a1049604c406a81108497205c4a283b506120c8a06ac49102860a04451898f02b2000c1e78851019e3d0c40887db101e38d40ad80d501ee039c07782ab0e0a3c0c74c8cc88133026c01080991f7a002c0e5c13102222144067416f928e37ca04cc39d065a09140e7809b079e3d0c7fa8e3508ee092c48c89451292072c31a83bd080e0e1c3a886c3278e245c407850501324134026816f245a052438180bb00160ff408880ef01ce056407b8fcd2605072e407809b073a092c4a4894512320cb41228ff51e8638d41e78477039e0a84363891703961d4c3338247070e0e3c005814302b6044406d80e702b203dc020870521be3c7c77442a1873a026c7a1832d048a0f3c71a8477049625244a28ff5039e21cc45288a3002220041c2838d007202641ab88f70e06002c0a1815b022203bc0ac8cc901ed092e7a1832d048a244c4888801295102ce26a80b30711035625082810aae43a406a8808832f1f9c3f2832d077a4f1c9f68196848b02f491e8917261e0914008409b813600861ce832d0fc622644248021094245a415086c71a09008630a88990fc60024010831b26f2126c0408dbf04950c6e3f1889910921854004832d079e0f4c12588c9072614141938281063611841aa94a8864f1f8c44c88490c2a0cb42ed856d0b0e39dc99c94e91162018c391424b81fa092c6f686791cd500863f1889910921854004832d03ae128c28f8437004200449a285d91cee4ce4193880905920ddc1b044a780160442251c899128e545a08fc70f023d0e7600580e287330e74094839902b5065e3ed819685ef09fc17b865c81af2fd406b40578d46015a040d4fb01010e5671a83948723228c1c8417d9c6a05f215ec2bd03ed0d963b68364893f1b543a6449d8daa1e2a245c6d50e91004e36a8012802b1b5400a44778daa3d62233c6d50b39119636a859a88c31b542cb445f8daa167a0b9c6d502e5055e37f8156889f1be40ab44458df6055a0b6c16d02ad10ee3738156885b1cbc0ab440f8e66055a206c73702ad102e377815682cb05940ab416b82d6055a204c6f102ad1016375815688031cc40ab43ff8b12055a1f3c73502ad0f963bd815687c71dac0ab43e18ece055a1efc76502ad0f76396815687af1cac0ab43d58e52055a1e5c59302ad0f263bb8156878f16540ab43c58b1a055a1dfcafd02ad0ede30b8156805f18440ab401f803e00ba00ec01d132902c646380b080af00d402b43b5928a13621d6c4910a050e8e303860c8743) (q (ReplayFast.packedGroup 6 0x23ec4548137147e1a546a88a2f150a38f40f8c80f01ed074e0cd810911f61c0c0c681a1826e23c20cdc08b031b000c0c5c80b019d053620d843311ee04220a5d18d0db5051611c8e350c8e537c08d8f5d1b8902ce0b893d3002e080c1178161016504ee1e7849b0fb623240b893d302ea080c10288f7071a106422680fb0025047629a8634812f28fc042c80b026d01d61db8aba8077215c2d44005831a296a001c7ed0c7e00ec03a81310006072c0ac80050542056438288ab0eb21a54311885d02a2021452d8d5d1ab2273453f86db0dba082c41b857d02962b840a28143120a11e423140858652092a002c00303ee1fb431f803b0d2a01d431180030396001404b8469076e021416c8240800b0edc960832f0606232420683e70fca01a40b68337000a03446e681cf04f9025e3f681cb00ea0edc31f803b0d2a188c001815901c605345158a8105b205140a180970e06047406d8ecd202d047610583b70276073c24b8084812f05640a780db1e121d4c86d80970239053e1a6820a829b053452f8a0d029e036c18080c7074e0b74782414f9312205407b820b039239f40ad414d8542056208ec62302b2036c13e80ed16a500ee3f680750262000c45581cb0c7e217442d8159023a1d4c15587590ec21d7c1db814d01c60c3c01d898914be2834128820a8077038c1db813102a2287454c803b07e6062c213821a8077038c1db83e90c4605640988151051e0a443ff897d0d3205dc064842703e6052c0a7844505d200ec1f384ed00d21664ab985d10aae470c13c819f1ac1062e1fd883d029615e4174414d915605643ac862304160cb40a6411d8262216c42e87ed0c7e072c00180750c46082c0c580e303ee066c40b81430c46051445581a1065a0fa40ac815102b606d413b80db076204741db88c906061f94082827d039e098c1c481d30e0623dc20d83591cb202e4514814b228d074e7848a8114fe29f452f89d51ab2241441c862f07f602ec252411d8e0a3c2453f8a7d06ae04720e7c3e5079200420dac32d077a197417b827f01fe3e7c30d419b92be114c0368e2903a6205c47c819b0916019c11f86cf04fe541a0d0c32d08d211c40e7865d02860ee46c48f730ac9062e10588ab031606d40fb885d10b621440ac81f103420c9c4af881702b608941908a8b1a6a092a190c99307e6395420d80db11f21c0c1a641a1910221fc0a88a091422264c54283f307f623f420d841d084e050c34c895f102e1ffc47c815b03421c0c3d389a906e106d60c5820b115607dc0f88321076e22ac0da870306aa2a2c52d8a0904a30ddc1288dff1a6a03da1bbc7ed0c46036c13880c70c6239541358361903a056a1aacd59132624141f98919225506d60ac834d01b6436c52d8d591326241448c81b486430564382834d01b612dc5328a131caa03520f8c85d02b2054423f8481061e1c141a680db03e212dc4dc907683e31c140f88a7122e50c3e238830182860b664af81d391e623c41f38af2831722ac0c584710286257c1f58291051e20ec105815903ee09440e9907f0699074e238814306d62174428815902a2036cb248a0f05b236a4382897d03a627a4502815b049e0c3c1d5826e83170a4441c883b0416217442d815903ee0c0420d841d0286257c12888f90e060b641a680db1caa3c140ad838f0642062a1a6c1c902b626a4125430187d20c040a581f3143a26245068251226a0d3406080230fe10c060fb88ab060209441a39649069a0e3c06d80bb071603fc27680d90712098481280b8864f188c0ac814502864494838830d81b607240ad430182b228246ac890512320adc16c87030e0a23e41db8af302ae11142ed85b107ca224c7a5801085b328446b78a09139a1b6c86d83b701b607246ff815b05a726a407b4251844a03520f8c0c914be283431987ef226907661d580da83a7257c23e83e711e106d670b83f28353246469d82b6829b1d4c15583b711920c0c3f28197020a09f203ac7ed039601d40738b010c7d02364ee89d507f220ec37140758fda18fc0738003039601d404688ab080223dc01787ed029a06640bc81670c9206a42228f67013a1a9c33a91650aaa2baa0d4c8ab0bb606a4449878700221a9c330865f041a2f641319169102e0df41c4825102c106a61f281f682f3113ca51815682cf43cc74894f70889053645581430d2a11c420088f7083600bc328864d029a055c0a581f70d4e036c0f888170762056a0a6c5752389023620088f708364b049e7808d01b607dc200802f0d4e28cc324852501a604863f3948e811b0adc0a188ab011a11a4120802f010a027646880ee810b26340b387e705a61f941e4816d010902360718159202e28ac5068b3301a901d615b81430fda039c00188ab039605643ac808d0d2a027403a8479120a2b7c4c888ab08f207dc10581210aae205c78c815b01b60c048e4407581ce023434a800300ea16fc090c1f70416183c4c682650fca1f9c16986f3002101d604e807501cd03ce0ec81d307b101d63f6863f011a1a540ac800311561d6415b81430262072c42e885b10a20544079812100ea11a41208335029a118c53f89dd03ee1b74307814b131a106492b87e705a60aa20a6c67703ee183c0a6898d0a9a06120a6c33502f101d60a1815903b222ac3ac82b702a2241456d8ad915ba2b7c4c489dd150a) (ReplayFast.packedGroup 6 0xc2fd88912372044a059c003005a202c31f821703ee25a45fa848d063202cc3d988f881672bcc30091b080770c6417c88c0805b00ec00180b3021200b410540b38166082a079c0db01ce03dc05288ea8167022c01d812f000500fe33b8f37014900ee059800301e600fc0e5808b0212082c4a38d7f101e1f6c4798067059e4c4401d8530807f00fc089c80b0c7d00fe001820b007e0742079c00301e618fcaec81ca81e7202c001808b02123fd410540b38166202c001808b011a0422059c0030c7e02366d3820a810b1ea436b83f480b305640a182b71e11007e4a283088007000c067880b010a038c00180cf0fb6016445583cf0262022c088810910ae215400f881102b6058c3fb880f011a0cd406c82070d2a025411e8063059e367447b836d02860624381848b1486107405984df013248f423240b38616056407b85f302a203bc0db8cc914ae21dc079408d8fb61fdc40883cf119206840468477012a08f403182cf091623da046c1a105561f6c464880f0fee20440ad836b079e2d6c0b881f928da2c3447b808d027602ca046c41b02860c2c0718189056e188c10a885510ae054434a845d1e4a290c0bb82990c061ac408989df136e093c13789f11ba20234908834482c720440ad81110fb60f3c0ac8131101e1fd407b85f3031a0364464819104c2084c0d0847702c618ec9e991fb11ed068604c824483231f6c46480f70a160f3c0ac902d02e203bc1fe80e71c821c146a7862b0286357453f92f6831b142c1e781591362149c073807f0e0a18ac5308d5d1ede29fc0c688f111e60674245418d879e054448c8949119e1fec3d580f30285007e00180cf1022007a0bac1db22f60e6c3098a2f0dae18a20a3c5311c823cea01dc4fb1e15007e00180cf101e021415a815b02520164455808b021204440718003019e1f6c09883cf02b203dc00f8b5b02860adc0a38695007623dc9e7844b0a5e1fdc04a85cb002e05d445188090bb2174c2de41758c16117c35d403b947e0f3c3a281750e8623bc0b88a19072226c42948f1d08ca2c8420a8d07002a070c48b401f82b6044407187db079e039c03f801f1a9e36740358af30b761fdc04a820708ee346a00fc1590e0a17cc42a885702a2050c15b830b028e007c23a8473007621dc4f987fa8077215442b80f30ee6295c218803a803f0c2c38285f3003e2c14467887701e60cac3d5401f86161c145548aa7155e2ac452f89dd150a264475891330c5618bc39387fb0976180c00f83430ee6092414689a4828f0c2c235841d214e2cbc51688391299021600180cf0fb6016445583cf02620d0440880210252202c0458111010a042442b8855118e423c69e839102860e640a387f706a623dc0c085550a1216d4232418191aa03ba0a3c81102b60c2c0d481590a1614a4293852301ce01fca74848b01ee1c140bb85f30c5629845328d5d1ede29244c88a7f119e159c74987fb0525021602c88ab068200840948003019e1f6c1e7808b0222042469e88c9028638d4042846908d61a549608dbf24f2064424580670b760c5c2f682a8810b05643ed88c91c6a039c382807f10220e64042902d03a10216073881102b6005c18b850b0c56203c5308a6501ee39047b78991028d016600180cf11f6021402c80e3031a060400b8317046a202c045880f02123904106806d0341063602c80e3065a08320c0c003019e40b40e9417f94fe3c0c0f8407f81ce056434681f080b3086c042813111f6000c067817f0d2a0634045811100fe042442b81b300b207dc3ed83b703e5016638188fb0302056c073815902a21d6440780f70d1a17cc02c8a8114fe2a0c53e8a5f13ba3dbc6ac8eb10dba1b6c4678905035626e20c0c91903ea368415b417f8006033c47d817f101607820bfc3410436000c06787db010a039c47d8159026205440fb820b047205fc38187170b5e1c1438c8109076e082447b88f11152452c156813715e6149c04a417f8262000c0678085043623ec0fb820b04720d040ad87db01ce05640a88203076e202c407808b022201fc00680f710aa452c1568abb0aaa05fc2859311100a08f416788f7087619b433a80ff01d105fe2f9868d0c5629846ae8f6f149229fc58288b321ee159c78187ab04da1d84278817f03023582101c1310006033c11c822f10aa080a11cc857040508be0ac8759010a039c0988003019e0544405880f022201fc07b868d00b22a0453f8a7d14be27746ac8eb10db624142be88a0833723c447983e7279d0216042819b0211074e47d81f6810b021400180cf03a6110c47b817502e223ec3ed81f3931a082a0e9c0850006074c0f9421b8006204406741f3819e23ec3ed88f708a61154579852f0fee204411e801703e6081630781f683e723ec15641d38d2a021400180cf03a6036c0ac84010eb22c3422a864701c61c0c09881511016203c408811106da01fc07b815b21be17cc1d58a8114fe2a0c53e8a0d13ba2a5c7b78d59119e241474784810561074e47d817d841607dc1e18f19219a093414140978c1e4312042c1d301b6066c0848003019e23ec098809702fa038c15b814302b2054434a841d010a1c0c20087590515021647d808511e105f606f86370fea05f20e9c19b0212000c06788fb03a6038c04293a883a7000c067819b0212074c0f98203901604420f9c14302b2))))) (q (q (q (ReplayFast.packedGroup 6 0x80418380f482e7183c0b8808f025f094c26a40b98f5a099c05f404b81960cb41c7812f01de183c05c88c9067e100430780cb065a0e3c6e4804b11ee11246e281730ca208b48e28525020a113c1c48257039d05ce1968f2502f205cc1ff807c8173032c0a180b901be036c02583b102b608e458683bb045d08e622c955c845f23dc0a180cb0172037c06d83b102b60e3c7928de102b60cb4083822f035e0e12117c38328aa12aa0b9c2530e360e2414281c505da12aa05cc60f065a0e3c9788363059e11246e2845b161a28cc326865101b614941d8815b045a1de4082863902e602e2065c0cb043637240e8421b8732333c0a1421784c213520ccc069161a19340cc88f684131b84132853e840f21440984203840607440be83c30742124468084211292231446380d91222201c84042038e8607ee4b088f083e714842a441eb8e4a1cf453b41e78796113a0e9c8c50fd61fa437a41cb838653ec0b641a9854e00b2059c2b90352002c10580090165070e1e3857a83770a749f4848708164f5a0d4c20b03520ae44a4800b0512003a0d8c9fb0a6106ae15181b08353002c0d481ab019d06ce08480e30d2a10a41e781eb1aa617340ac41ab90220ad20d4c00b0212069e42f81108323536c5d58011077e0f8c22741238796595c5d58122831b21f4357415d8fc6226c0ae4177908e0f14034416f97ea1d3a0aec3cb108d054e03481650889048e09d83bf07960f8422740dd8f82037425f40f3887e11043e040ed878a113a02dc16502ad00fe20d81bc805b002c007c003005a00fc0e5808b0212003c0738da70e7623dc0fb860f10221f6c5af8f43229643c44d8400f80b600fc0458109005a000c007828102dd016e01f808b0212000c0d3800f801e07da002c71102a60014315400f807e072c408803f0396203c0ad8131000600b401f81cb0116042407985570eda021c311811110aa03dc007805b0246142c0ae80e3031a03b407f80db008205dc06380a51e1d06363b680b482bb0bac0ae80b482ef0ec41d581430eea038a0aec15b01ee03fc06d80410c460294076850b065a1dd4960814307621fd4971837b02ba0d9c05d8f0e82bb0cb46e291fb0a4e084c082412381ee056c3119311042a02d407680ff01b60104052812301c60cb411a902c816b3ebc14f405b81ee056c3b686231612016c988946d042a08ec81280e3016a19d406d80a501da0104091c3ab018e44f202dc73f16121c0c07b876d05d616fc32a862302a2142c298805b09da02d44c680db014a44fc34a862b14c229945248a1322e2151451e893101c60cb411d93e0801f00fc0e5800301e61db4016855705d6003c00b90251ee219d2007c15b007e03dc0e5800301e600b404581090aae188c06c8099031a17742eb880102ba03b407f8379020a036c052807b0082038c1d580c7024627146ae9307001e142c787400fac5216f40078fea82bb1db433983890d5a00a47f5816109c244b2079c131007e044442a88570396022c084802d000605dc0ae854f0a761fb408888110aaa200c0ad80d9071a0e1429f866b0cc60414079814302c20c2c18b850b035103ce06d838f0c4625841dc85b901c6073426b80c711f21c0c0794163a9fe06420aec03f000600b4045810902ba22ac0e581111022056c014814302c6231c1968335016a038c34a80db231210746b88a2a82c7000c016803f0396022c084817702ba00a429f902d04c23b241c288a705ea058a0c8d639070d05de01f8003005a022c084815d0262072c8448177031b1f6c4048c291d9245a451841778222215442b854f02ba1e6c13d814304ca1a542348623022203dc3ed88110aaa056c06c830b02ee041c07f838306f2041400880db00f60bcc1d880e30426107410a818c82ef188c234879b04ca1a540ae827b022214ec408855502ee056c0a1830b01b21fb40c8850b10060e240d4827f028d06a61c7815b01ee050c311815101b602940b0804122e20d0452689b313f226ec4bc82730d6207ec91a419181ee04440ad830b0aaa0364988821510060e241c78ecd031b12ec5158df9141a25e41a380db04fe038a0bbc1110286056c1858b091c824c4410a823b01c610740c493c282bb0a049d6411382da111201fc03f022504be46888aa81ab00444499168807f00fc6d88002807f00b4001803f0bf60354089895d0e760f5c584873f0e82224440588151182033c07b831d059a0b2c0ad81f701ce021c5fa8ff70aae39dc233902505ce1b8433a80db24d20dec02e836901c5035600180d5005900fe001803f0f5e1ec40978bf50ee2044c584831511262302097c02d000607dc06ac217022500fe001803f11560574016403f813a04bc0168003101618fc1eb873f08ca039c584895d0e06205407b805f0a7205dc06c80d51ace00fc06d80a50022224c315831514c2230452485e7102e43dc0ad40d5918640944798261059e52b201fc107102a03dc07387031ace19d401f80db0a7618ac5308a4922e203520bbc0170fca1554812850882c70bec19d8160825f04bc001415d8502272a097c73b022502ce059800312d204bc47c8112825f02cc0018113025e079c3e1889302b904be001811316120c7c01680b312d2139c097879a82770f541ee8068816702cc0019141022502ce40580b3000618fc24a81e703de06ec449846e825f) (ReplayFast.packedGroup 6 0x1f8c197844901563da422b9025054a37ba05ed08f062e40b2025c3d700960f14a7440ab889209a204cc89d1136058c008853f02c2041c7414093a05a20441a9823c80af1f7409183d700ae06441e293ce80af0f5c47b4047a05a204413080471f5d012e1ef83d7076e113a023c38501fe058201ac3bf0225007e00f802d006a00246d38138806b007c13d8a910421007e023880f0016012c0238093003e04440a18035005a01441e786950fba038c44c80971092183c02b8abb041e04a4a68809901561a9c51982bf052e2c32028c7dd0356226404b8d1329f6183c02b8050813311ac20e815901ee17cc06d818502e9024e025802d008e2d3c0498136812f1f7444c88490c2a47f44088ba7164213244d880d90ff9024e4058046809f0554aba4047806a011c1ce800b0286013c34a841d0096025c1c780b3074a02640ad81af01de0aac40e81b7001e22643f180bd174e287429d809314d2195c4638906812f011c0058097013f002400740978096002c01a8047073a050c0278695013e28a453f89f1083a033c08880970132034c5048993001e22643f180f5017a056c853901108d2091c7ee8ba72092210404988c7071902f63f188990132096c05e8ba7103a2b5c8fe884e81eb1a5410a822502b606bc05e40d382861a5420e811101ea026415581592202033c0a89071068e056c0d7822701a6003c44c87e3174e024c40e8501036e156411185bf0ee503d6236920e81a704442f9881d01ed025e025800b02b200d4023839d0286013c34a809f14521074094846b2576405c00788990fc6534404b842b1411025e06d815b069202ec0e8881d012d027e01a8047073a002c0a1804f0d2a10740678dd113aa41c41a3815b042a027c0d7800f017b22643f18ba70126231c0b8825504263f741438754813f275401a8047073a002c0a1804f0d2a1074094846b07e60a1c4d5800e8133183c02b4097a72e2cdc5194057834202f404c80d9122e15541598674809f011c02781710abe00b2027c04700ae034c07286a306be025c9e78f1d22ea013c031809e81a7011c02b802d278a023c6828899067a344c17380bf04b2146c35382bf114a09641738121291e034c1c089bf0451025e07293cf06be1a8c1e7819908ca03d419e85210a8e294a047c3350341015e023800b278a044406781d1125a081a023c8cb040a025c047804b006a002c0a180e3019e1a540ac847103ee015c3ac811b15b62b7c506899120e235440ad80db008e082a08dc20d120a21cc08e4057811e07dc35180970802015c08d820c823b35244c5854f1bfe041c764881d093a041402482e28237341406c83c703e5025e047804b147e205409b408f840a232c08e81f7011e002c067803500960564105869501c6050c04b8adb15be28344c890711aa20c3204bc0350096050c34a815904161d6423880e3120a21cc0078695012e1f8c0ad8dd501263c6406d409784b604ba049c0931191023e08e81f7006a012c31188e90802023c3a98097030a002c06d81510286038c067869502b20e9c0ed841d1aa228ac5178a0d150a3a3c1a38227023504be3f182e716bd025e2008a33012e47140bc411d805a24b4105411b8f4a169c0f5408f811e111422786a722ca471414c40df8fd2274a065c3c502ae02360e5816b1115012e39d8da51522023439d81f70c1e2e7c3508c330c92012c66e86e109ee004406c80d304ba1a2c17980cb01ba1f6c1198212819702340fb804b0e761a84307864919ba13dc06c86e121960b5c6ff80be809707dc39d86a10c1e0234025854b01b22aea025c1f7173e0234350860f18664bcc01a873b0c9202ec065804b01be15a4336404b806a02340fb8b9f0d42183c61992f301961cec32480bb00961f4406fc7530016050c455811101c6036c34a83a7083a11c41a48a091ba235645148db51209032e5cf873b0d42183c3248c33066a032c4c6804b257a1f440328bf5243a1f5c24b871481971cec35a86490a564f4205cc7db1319023e01791c7089d02167be8460806b0ea401a4057805e1934017817902ce192201ac00b0069012e2db83a2806b00d4007804b0892015c70d8085069e0c6a042c32d0725015e0fb860f0aa5012e01a800f11ee0bf42a94035a75200d44a3820a806b046c00793a90196012c02b82fd07a202fc01a8d0480af037c47b8dc508b202e402b86510672341202bc08f017d012e08d800f275204dc0ac81290286012c0428703161a0bf447788d501de047402b8a0b025e074c11b8168823b04a406d811111aa03bc08e869508d6076c07b8e3d1512264472984c102b60bfc11b82d1052e19e4097908f1fba2b942aa8aac825f40ec32d8366823b0cbc1d982af053a3da432c801103ca212a042c11b001e4ea409b81290286012c96080850302183c351903f09b502161e78695025211ac0ac80db03b6044407b81850be623dc20d84bd073628a451789d5150a021208dc7ad041503d615782e48197191c00788f7072a158c2248dc51e4a046c16f40b98a5604d2025c00b0196050c025811d01b60ec40a2815a8097050c065804b0172056c1d880db0afe037c47a86bd059e371458688cc81732074025c0cb065a0e3c02580b902b605cc46481970196012c19681a1019602e40ad81af071e032c097832d02e6232411c8b0d07120e140e293190ff2)) (q (ReplayFast.packedGroup 6 0x624177881d0086003a001c00700ee002c00f804b073a006c003800b001201dc001401b879e056407382b7019e050c01189f11452291453f801b014603bc155901f02b2044438282b70ff6050c393815101de0aac98192b121721e9407b85f1007a20740ad822504ea007413780450ee64c244cb842f0d31006e1e7815901ce1c1415b8143003603242188d60803704a40ac8111079e039c38287fb0e4e033c0e8800f113221840a88305003603dc07a881d048e12e40ad401b8a323e2c2f9801a804704441e781590e0a0adc067814302a235746e880eb022e12dc19491330c5603dc012851300460dac40e815b20e20c2c4c08695132e26f451e808f008a03bc155827513de27dc5338a850e4e1fec07885410cad008e06780251ba204a40328023001e22643f18849050e26b4124836080ef001c251802c80cb089c21780768097019400f800b01ce001c048804b04e20ff40ac80ff0cba0bdc34682810cf210d407b40918016019400f80e7000e00b47fa81590d1a03dc1fe88990fc620740494065800e0194048832d034102460488007003e016c0164091800e0d04010800b000e007c073804b02b20adc0328143005a002444c87e3012202fc049c56101e90246133881d0087002408883cf0e0a033c07b826b0085019600383410042074202dc7dd11321854408884909922e9c40784ff287602f48fe404b9fea001e00f804b0422001c02d80650016050c073818b01c622ac0ac87590e0a3ca406d814f03ed0196003804b003e002c0ac80e70542001c405805b0016082c04881f680b70284003805b041601940fb83b71c1d01963ee80d903860f1c446884d162622d4479405b8142001c00f800b0286039c067820b00ca038c093805b0d2a107412588171dfa056a032c0070142082c44387e30aa6211c204840529d2019401588c30125016e046805b07ce0f140658bab077d016e34b8335279e2c9c2098417077e126414e801100d20f2c206805a8143012c00580028123012c0ac88ab0eb2001c108801f0122036c0cb81c904fe06d41309098812305640738705028635ac40a805e80b303a4336402b87ce03b2003c0a1001604440258159028600b409b88cb0422007c015800700fe038c407881101ee056c2f98b05155e2ac454289910122462434a402b805602ac56c89dd15b6283452f800b00b2038c067801f01ce012c0ac8143005a232c0898705065212dc36d81f701ee036c2bc881d02b6234c83881290d2a2eac47f411381562b6c506800b00b2033c00f80e7009604dc0fb819b01c6050c465869508e20c9c10540a1805a012c09b8873023a0282055c00b00b2038c05080cf0222050c02581371196084400f802b120a395c23482410d2a039c0ac81f703361c1479480db039203fc0ad8faf135223fc07b402b80b2002c067804b028604dc4658211003e00ac025800b02b2232c3ac8143026e11c40cd8694805705643ac82ab076e039c106819b01c61a5489280db039237fc01580f680b3028400580cf003e039c0258159005a04dc46588f102261c0c3ac812115b62b7452f8a850652016407b80db03ee02ac40e81b504190486025800b02b2232c09b802d02261d64088814311a2395c07780ab0d29028600580cf024202840718143016606241d3815b01b607240fb40a18096232c09b800b01c6050c10880a100160444465887b10e6240400581430096084446588d30252007c073815903ee048c3828f2901b607240ad82d3025f153c76488fe8247007c00580e70222012c0ac814302a204dc108819b076e1a54892832701b628346ff899f01ed0286071811110f605643ac890303361a5420e80a11b690486016800b119621cc46981290aa607dc81282611d9203d43348de1017d047647888f3033a1f744248847059234bc034411b9092211c590943b21f1044e47883e71b8a23ca048c8f103361c0c0ca404b809602440164103866a0822075c7112949024644387e310922574478809111e5012e025802d03ee082c06fc0df01d622745fa40f58a9e401a075c0df0d8a1aa206fc7e30a9e3b248b4902517ea33b204cc5611011024eae68176810b06241b04057876e33b2025c02d010a007c00580e7022222ac0a1827b03ee015c34a881108e2056c185804b01c610748c483a514564f0c5068215234a43e406d81470d5a0af2025c81102b61f7400380932876026447b87bf00950266a6d88471136004442682870d2a11c420d8459165e4d3409480cd071e497c25d4093a1f20c5c6a68093161223da02bc01f01560264a1d805708d20904023c335008d02663ee884d2cae2eac584902d080623da02bc057225a1f7487c8811006e2c847be88491002026439f87bf06fe118204cd0f91022038c0a1815b074a0c2c10a814d278502160fb800b019e007c073826b01ee050c01680990d2a037c071841d0056021405281d5041500ae34a80e3083a00ac0ad408581c6082c0ea80db018e0e9c92c404b80961f8c47988f716121cfc3d880eb1192409400b810305360212075c8c7073d037e0fb801f005a082c2a9902504c209fc06f845b2a0e08b405f40dfa04a23dc5848741046239ea04cc02d03ee002c055820b0fc6007c19a80d301320184a7d808117ea4094209813d279e113407580df030d034e24b82651136155c1f683328157) (ReplayFast.packedGroup 6 0x56c3f6815902a2188c0be880f01b6061407b806b0be60104433886500a9022604482a305890166320841b00b102b6046808380f2022a009c6ad03de203c1b2860f01ba03cc026848702de018c14a8083082a004c00a94f302810286408880f0359023e21f81bb1fb200d203cc3350c1e383a034c3b701d90126a3381d901c500a603480290016067a014c00b013e202c0058069102e0bbc07183ab01b605f4014403380660122034c80b0016023c00580cf01c6054404680610f2200a431181f7041622ac30786a106ca205461980f71126004413182e701b201a40a1822b014201e434a800108e228a425e81cd102e056c11290710d3e06f45078a09003221a438181831a1a264c8038927112e1fc4947942d0cd6142c4c283890ca607e4161406983ee002c03488aa811f002400c4079866a183c1b2810304ca4d6c0b14069805201841b286a10c1e002c067808d10b204c419187e318661e6c06a80110aaa33fc18c80d9071a1f2c08240618016033c04681a70016027c01fc00b017a00fc048800b102e015c046403f83ee002c04680cf007e069a02cc485066a4d243dd84111fa201e4273403f8016003c0058029016a038c02c806902b2023438488870fc6033c40b94fb00c202040ad8225007e02263f187bb015a202419982e72822121c0444059902a002c04680e30d2a00044f880f70052033c45484b1016a0564435881702b608940be80db011e0162001c00303650326001849e815f000c05740278006009a061c003043d0036001800c817f000c0ff40bd800607f205ac00303e902ae00181c08153000c0df40a18006063a04dc00302bd0256001810e8123000c086408d80060422036c00301f901a63078069011a121c1e4806c811f000c08480e30d2a0544035807790d60fc2035c4290e3a030c739406980d602340d293d708260a7419e8069078e103c0ab406d87960ba2035c42d0195017600180090b9a087a02cc0410121015e5dd87e3110e2124423881522b6543c1b94029800600a404d404b834e033a014c0290016039c40a805f019e000c0ac80f70d1a042438b80e3102e4a1c0ad404992d207bc77d84ef01ae0132022c4390e420324739402b81fe2e8c06b40298016027c00580e701c6033c01481f7102a00ac1054043848e0cca015c0030d5a04240e480ff02b601340158efb0e1e063c0808142806f05740e1855901b23b241df8d0480570f7c1db866e8053002c07380db102a03dc07180cf102e01740ad401b87be015a00cc63f0007000c00580190092082c0fb832d00da006c11a90251c1e003a00dc04b00b20064024820b0086000c0368453008a00b200cc0190035007e3828f3c80330064001802900d6023c0e8401b801601640fb802b0016006401b80028033002c001801901b6006c0be8d9d00d6080c579401b8016006406d80590086000c00d8949005201ac87d81d1078612441d681e30151006e00580cf00b204440fb80770416002c00c80db03ee010c0018efb21ba013447f8fc30d990066005801901ce007c0fb8059003600aa00fc00b000625240bd40198016038c021815b019e0894007804b0016038c021815b075601640ac8019079e007c0fb409381be07da02cc00b00b1024650291dc811f000c6a78d9d15e616ec6808949092224442f1804310821f6c7d7809480ef007c10340438006010c0e881f703ae024202cc1a90005012669e80028087002c001806b0416171c0074037a3be003a015c00f003f078400581590006024c01587dd041600dc00f83c30086046c44d88010f36120a00fc02b0fba082c0f0800b0126056401b80e71156036c02483b7055a15541e3801f29b6148c0e780588093002c07181110eb21c1440784b701ee357453f90de806f002c45587dd011e0444001860f066201dc01b914b1c1e036c11e95bd0eb2036403184550af23e1447b83110e0603dc0a590de8057024c00580e304160124005815b019e1954001802b078602fc021c8ff008604ba015c00b01ce089441a81e111560564088815101b609c406383ab0f3a006478290e710c2218c0158a0f14122844509871912fa180c34a8d0d1ede35646b78a85147a293c3f885130a86160c05087610ebe1e4c8af88e48143028448288a10bd6173a050c8ad1d960632024c20b0126000c307833100921f8c5af80bf0aaa1a8c07282e30c12391a049c0030b8e082a048c00307823404035825b0841012e0148002808b0ee41968045009500de2008003102223dc579852f078a00da047c003088612147ec9098810b1e6c0b14077800643e44d8852f01b22bcc68282fd11ed011602280658f361ba2025c3b9065a01143cd81b929fe04aa022c7e30d063df2021c0cd1ab500f640380b48057000c221848515c20cd47ec8ff920660a8c092816b02ca05b41df801100d21fa442385e30055008e1db81cf004500961e382e88047079c222816b0021007e1db83c70aaa142200ec7e30b4a23242aa810a8037000c39d81fa800f0d94350860f13161222001c02d00061f6c0258007003e226440788110235000e003804b003e01dc00580e702b2000c34680f7102a056407383fd073a044434680f7019e050c042881d0a9e056c112830b003627c41378247174e003a00dc2250c4d000e003801f0016039c03b8159056e050c025839d0006))) (q (q (ReplayFast.packedGroup 6 0x183c042808e814301443f1889929f6023a000c3170001025e08c8000811f22c4000408d8aca0002045c3cd00010216181800081070b6c000407180e2000203eca1b000101ee1a5800080f31e8c000406f867e0002036d08f000101ae32e800080d309dc0004065aa2a0002031c2190001018603d800080bb4b8c000405b888e000202ccf43000101561dc800080a70cb40004051865e0002027c43d0001012e1de8000804b0004196802480930d940224047810e226c1604033800207bc97d4025a1760bdc13f8feb1f3e098481280ff1b2e0092009c001065a00cc0098817008a22442ab876d10163b2481280a700710116000832d0109010e000963906a100be0178020802f00041968021004600dc1df8d5b1002005c18b83e3203606c201fc05b000100ee00083170fee04646a6935f0ca2192403e80e106b60d742c586ed245900ae30a8899109200ac26491fd174d00e600083b9065a0e246c48675091e33fa018c0010c1e221c3f186a106ca30cc06a8555295e00c201ac0bf00ba064a015c0010c1e1f8c1818553109203e426482e6804b000432e827f04c22974068946a802300041dc832d0022057403240218aa60002001c0030041004600083b9065a05743cd83510aca53fc0b18b7304c200441df8039038e0092011c3b70fba008a00ec0010a5e14a43fa801c80530004265802b0359009e00083b9065a018c228921b2b820c92011ced500010076847807d2305004e4b480010c1e1a8433e8c3300261e6c246876d1c4e508436087390462433a009c001072e0ee430786a10cfa15940f680670d8200ec5fa400386820006005800301c600040c48022800f20440344001803a0744009800b0002039c07180290006030c00e8129011a050c00388ab079e1c3ca9f80c701b602ec115932f15a626440258111101e1ab4408815b025a01341858a390291000600580071156012c3ed8001004e056401a880f011a00a404b808a806b183c350876f291e155433640278016012c40780f7000e22ac00087db003a04a41e780290222000c0a180e3011a030c38485f31eee54fc56880bb150a04cc98180db01de183c35393970a52523a000c00b0d2a000c0a180e3011a000451480290222030c00e812908d6429c011c15b1022012a00ec00b000e22ac025801d0096002c00388ab079e00a4088808d000608ac0a180e302a2030c34a80011452008c073932f0e1e01145668ac705c228344c980c7009e20440ad830b084a130c009879103be0b1c4ec40238016023401480071156028c045804b101e002c00380971155004e005800711560234001802900da0f4c045400791f607dc10680290016044404680030286038c025881102b60c2c0118695000e28a498e84690025008e014800b0222000c0a180e3011a00048c340138006011a003c3350006002c0a180e3011a00a40618d9100263ddc07380070e2e056200ec49b005a2264001802900375964013400781ce0234001814301c600a40618f771342022c38183df076e001c1e3844e8027038c04680290002020c34a40078fba0f7c02a8023006a068c119905a8007004c0eb81f70026000c059800b0096028440880068027000c059800b01c600a402587db0036004c00e82ab02b202341e787090152044407b81b70be6022c8cd861511320d3c34a808100dd0076407804a803707dc00588ab0096056401480a9000602cc08880e3011a12c4408815b00920eac407934902fa03dc34a80e70be61a34000867b0e2e29fc5538acd23361eac8af8a5f0ec21d7c758886c8027000c05180b2800f01240ad40038016023401480070006173404540038052002c046808b00c21f6c00383cf001602340ac8709005202a408888990026039c00185e50ea6047c0bf40038016023401480a901c6004c0738045000e01841e781590e1204440a884b10d2a000c000842915ee0b845668a7f0c82030452f81f10e1217cc3468f03142e1eac315875b09e20774286821d07b5004e0038061101e0144005815900520444030880f01ee17cc00383cf011a1c2405480e30d2a00041708a1514fe02ec98180ef014604a4a68801301b6061486f87ab0ea604547ee84690486010c1b740138fb6282c307880f079e1a9c9cb8a33057e14bc4088493261e0324058804d03d25862003c00b01c6023401480bf007e07dc105804b000e022c24283351022016406f80131ab6041c3b8801c800f002c01f81f70416012c05080db1022056c3c88029017e04440718151011a12c434a8001138a001c0738045018e0b84387871f10ce006c34c80f7014a276402084c500a5001e01f81f70416012c05087db0052002c046808b06ca183c3508c330022098c3cd80291ab60dfc8b480d9071a041433587cb000e0c4c25f403d80d2023200ec03d0575004e046801301ce1c3c3ed80a101b60294a7d80c70c5e297c0408acd1eea0222009c0790d42183c009801c8097002c0468029009501a642f80ce80b30f7c3ee805500ce595c1e383cb090e023a02ac3b707be04ec0348152807f00a405f800b0222038c0468159007e02540fb820b1022015434a934901b601ac02c80e680d700a4056405583ee082c4088159011a00042148a7f00aa039c38b864105c2036c05d83c301fe203c07b804d0be61a347f9813e80ab02340008a451022) (ReplayFast.packedGroup 4 0x3dc0ac8019004e004438487590002039c03f801f12b22a0420d8a5f1a2a01c2000c0190106019c02a852f0002025c01880450f36018c04685b5115d00c60338046804b203c00c40078012003400580068043001400580090286030c74b40198012002c01e400f820a010c81283748013129c002c80b0016001400c8009041500160058005028600c400c8003102e02bc0ad881501ee017c007801303ed003e005800d05e2033c0188019015e1e4443480e7001e1c3c45480db00d20ec4020862b018a298403b8a491dd9004e005804b00d6034c01240058016015400188ab000a02ac00981f6800b000c0fb800b001a0bc40188019102a017c07b881702b6000c4558887019e21a4435885900aa12c4073800f0e1e22a40478045010205642df869506521d643468a5b14c2357452f800512fe35644e68a4914fe01dc4508a4f153e241436d87a513b201cc2c081dd09e645c2007c02103a2002c0078021102a221c01b40218016008440b800f076e1f8c02b855500da2322010c00b076e00840074057910e1f8c04c40319016002c04f800b115608340fb800b00ae2054018800e80af003440b806f0122015a037c20b102e07dc02a806f00f9006e44c80090035016602c83bf04c20192040c7e3009e0204a7d8088811f015400940858fc6)) (q (ReplayFast.packedGroup 3 0x648168abb010a01e4045822080030064000880f000e1f8c001802b007d000610580050012003400588ab0d2a001c0ad80010126003c0a1809b08e2108c008801701ce24dc569899111a20084077801301b5005e00588ab0fc6234403e80ee802300640178016801f001c0008093009a00440fb805500a60064014804500c2021c3b690250072003c3fa805c8023001402a8019000e1f8c0198049042e007401d4001800a002c006800911561a5400c8159012a009407b80010286108c00880e703ee008c3ac89588023002c45581f7001600340ac802f0e120064003815b00f6036c1d88cc480030014005800d0012) (q (ReplayFast.packedGroup 2 0x640008003014200fc00180010032126c007801a800707dc002800900160034003815b1156000c0a1830b0002014400c803500ea40b40428065054a039c130825f095a090410d82d48007002c001809c801f000c000804f0032016405c805500b612143dd8dbd1fb202dc00a80fb16e5000e000804f00a2) (ReplayFast.packedGroup 0 0x5a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h54 h59 h115 h116 h122 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u116 (R u115 Z2627 115) 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z814 u25 25) u49 49),Z3540,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1457,Z4055,Z1457,Z1457⟩,Z2051⟩,⟨⟨(R u71 Z310 71),Z2821,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u116 Z993 116),Z3760,(R u116 Z993 116),(R u116 Z993 116)⟩,⟨Z1550,Z4125,Z1550,Z1550⟩,Z2228⟩,⟨⟨Z512,(R u59 Z3229 59),Z512,Z512⟩,⟨Z1168,Z3916,Z1168,Z1168⟩,(R u65 Z1681 65),(R Z2328 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3322,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1362,Z3987,Z1362,Z1362⟩,(R Z1875 u5 5),Z2425⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u116 Z2685 116),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3602,Z856,Z856⟩,⟨Z1484,Z4073,Z1484,Z1484⟩,Z2112⟩,⟨⟨(R u1 Z373 1),Z2847,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z3823,Z1043,Z1043⟩,⟨Z1578,Z4144,Z1578,Z1578⟩,Z2250⟩,⟨⟨Z550,Z3268,Z550,Z550⟩,⟨Z1207,Z3936,Z1207,Z1207⟩,Z1721,Z2348⟩,⟨⟨(R u7 Z688 7),Z3376,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1384,Z4005,Z1384,Z1384⟩,Z1905,Z2456⟩⟩,⟨⟨⟨Z161,Z2739,Z161,Z161⟩,⟨Z895,Z3651,Z895,Z895⟩,⟨Z1510,Z4090,Z1510,Z1510⟩,Z2154⟩,⟨⟨Z431,(R Z2909 u118 118),Z431,Z431⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3864,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,⟨Z1612,Z4166,Z1612,Z1612⟩,Z2266⟩,⟨⟨Z575,Z3284,Z575,Z575⟩,⟨Z1269,Z3953,Z1269,Z1269⟩,(R Z1769 u51 51),Z2371⟩,⟨⟨(R u71 Z726 71),Z3427,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1406,Z4021,Z1406,Z1406⟩,(R u7 Z1962 7),Z2475⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u54 Z2765 54),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u115 Z939 115),Z3712,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1530,Z4108,Z1530,Z1530⟩,Z2203⟩,⟨⟨Z466,(R u116 Z3096 116),Z466,Z466⟩,⟨(R u7 Z1127 7),Z3896,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1634,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z612,Z3306,Z612,Z612⟩,⟨(R Z1317 u122 122),Z3971,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1820 u52 52),Z2392⟩,⟨⟨Z763,Z3485,Z763,Z763⟩,⟨Z1423,Z4038,Z1423,Z1423⟩,(R u71 Z2003 71),(R u121 Z2523 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u115 Z2646 115) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3563,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1465,Z4060,Z1465,Z1465⟩,Z2061⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2834,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1011,Z3764,Z1011,Z1011⟩,⟨Z1563,Z4130,Z1563,Z1563⟩,Z2232⟩,⟨⟨Z521,Z3246,Z521,Z521⟩,⟨Z1178,Z3920,Z1178,Z1178⟩,Z1687,Z2332⟩,⟨⟨(R u6 Z653 6),Z3331,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1372 u123 123),Z3991,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1883,Z2431⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u116 Z2689 116),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3615,Z868,Z868⟩,⟨Z1488,Z4077,Z1488,Z1488⟩,Z2135⟩,⟨⟨(R u65 Z399 65),Z2859,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3828,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1583,Z4149,Z1583,Z1583⟩,Z2254⟩,⟨⟨Z554,Z3272,Z554,Z554⟩,⟨Z1214,Z3941,Z1214,Z1214⟩,Z1727,Z2357⟩,⟨⟨(R u7 Z697 7),Z3384,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1388,Z4009,Z1388,Z1388⟩,(R u54 (R u6 Z1921 6) 54),Z2460⟩⟩,⟨⟨⟨Z188,(R (R Z2748 u118 118) u125 125),Z188,Z188⟩,⟨Z900,Z3656,Z900,Z900⟩,⟨Z1514,Z4094,Z1514,Z1514⟩,(R Z2164 u122 122)⟩,⟨⟨Z440,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z440,Z440⟩,⟨(R u70 Z1091 70),Z3874,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1617,Z2270⟩,⟨⟨Z579,Z3294,Z579,Z579⟩,⟨(R (R Z1292 u25 25) u58 58),Z3957,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u115 Z1775 115),Z2377⟩,⟨⟨(R u71 Z732 71),Z3436,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,Z4025,Z1410,Z1410⟩,(R u7 Z1976 7),Z2479⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u54 Z2770 54),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3719,Z952,Z952⟩,⟨Z1534,Z4112,Z1534,Z1534⟩,Z2211⟩,⟨⟨Z472,Z3158,Z472,Z472⟩,⟨(R u71 Z1139 71),Z3901,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1638,Z2306⟩,⟨⟨Z619,Z3310,Z619,Z619⟩,⟨(R Z1321 u122 122),Z3975,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1826,Z2411⟩,⟨⟨Z777,Z3500,Z777,Z777⟩,⟨Z1428,Z4043,Z1428,Z1428⟩,Z2016,(R u121 Z2531 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u116 (R u115 Z2677 115) 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3569,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1476 u125 125),Z4064,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2096 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u115 Z2838 115),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3780,Z1022,Z1022⟩,⟨Z1567,Z4135,Z1567,Z1567⟩,Z2236⟩,⟨⟨Z526,(R (R Z3259 u123 123) u125 125),Z526,Z526⟩,⟨Z1190,Z3925,Z1190,Z1190⟩,Z1698,Z2336⟩,⟨⟨(R u70 Z668 70),Z3339,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1376,Z3995,Z1376,Z1376⟩,Z1890,Z2435⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u116 Z2693 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z3619,Z876,Z876⟩,⟨Z1493,Z4081,Z1493,Z1493⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u65 Z408 65),(R u54 Z2875 54),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3832,Z1057,Z1057⟩,⟨Z1587,Z4158,Z1587,Z1587⟩,Z2258⟩,⟨⟨Z559,Z3276,Z559,Z559⟩,⟨(R u121 Z1251 121),Z3945,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1741,Z2361⟩,⟨⟨(R u7 Z704 7),Z3390,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1392,Z4013,Z1392,Z1392⟩,(R u70 Z1935 70),Z2464⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u54 Z2754 54),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3663,Z925,Z925⟩,⟨Z1519,Z4099,Z1519,Z1519⟩,(R Z2168 u122 122)⟩,⟨⟨Z450,(R u59 (R u57 Z3011 57) 59),Z450,Z450⟩,⟨(R Z1105 u118 118),Z3878,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1622,Z2274⟩,⟨⟨Z587,Z3298,Z587,Z587⟩,⟨Z1298,Z3961,Z1298,Z1298⟩,Z1783,Z2381⟩,⟨⟨Z746,Z3443,Z746,Z746⟩,⟨Z1415,Z4030,Z1415,Z1415⟩,(R u71 Z1988 71),Z2483⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u54 Z2779 54),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z975 u52 52),Z3737,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1538,Z4116,Z1538,Z1538⟩,(R Z2220 u123 123)⟩,⟨⟨Z495,(R (R (R Z3205 u118 118) u122 122) u125 125),Z495,Z495⟩,⟨(R u71 Z1148 71),Z3907,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1647 1),Z2313⟩,⟨⟨(R Z628 u69 69),Z3314,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1349,Z3979,Z1349,Z1349⟩,(R u116 Z1835 116),Z2415⟩,⟨⟨Z786,Z3509,Z786,Z786⟩,⟨Z1442,Z4047,Z1442,Z1442⟩,Z2025,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u116 (R u115 Z2681 115) 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3589,Z847,Z847⟩,⟨(R Z1480 u125 125),Z4068,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u115 Z2843 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z3805,Z1035,Z1035⟩,⟨Z1572,Z4139,Z1572,Z1572⟩,Z2240⟩,⟨⟨Z540,Z3264,Z540,Z540⟩,⟨Z1198,Z3931,Z1198,Z1198⟩,Z1707,Z2342⟩,⟨⟨(R u70 Z676 70),Z3353,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1380,Z3999,Z1380,Z1380⟩,(R Z1901 u69 69),Z2444⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z2704 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z3635,Z886,Z886⟩,⟨Z1500,Z4086,Z1500,Z1500⟩,Z2145⟩,⟨⟨Z417,(R u116 Z2892 116),Z417,Z417⟩,⟨(R u6 Z1069 6),Z3860,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1608,Z4162,Z1608,Z1608⟩,Z2262⟩,⟨⟨Z566,Z3280,Z566,Z566⟩,⟨(R u121 Z1258 121),Z3949,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1745,Z2366⟩,⟨⟨(R u71 Z717 71),Z3417,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1402,Z4017,Z1402,Z1402⟩,(R u70 Z1946 70),Z2468⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u54 Z2758 54),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u115 Z931 115),Z3696,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1525,Z4103,Z1525,Z1525⟩,Z2197⟩,⟨⟨Z457,(R u59 Z3058 59),Z457,Z457⟩,⟨(R u7 Z1118 7),Z3882,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1626,Z2285⟩,⟨⟨(R Z601 u5 5),Z3302,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1307,Z3965,Z1307,Z1307⟩,Z1794,Z2385⟩,⟨⟨Z755,Z3470,Z755,Z755⟩,⟨Z1419,Z4034,Z1419,Z1419⟩,(R u71 Z1997 71),Z2487⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2810,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u116 Z986 116),Z3749,(R u116 Z986 116),(R u116 Z986 116)⟩,⟨Z1543,Z4121,Z1543,Z1543⟩,Z2224⟩,⟨⟨Z504,(R (R Z3210 u118 118) u122 122),Z504,Z504⟩,⟨(R u71 Z1155 71),Z3911,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1673 65),(R Z2323 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3318,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1354,Z3983,Z1354,Z1354⟩,Z1852,Z2420⟩,⟨⟨Z792,Z3515,Z792,Z792⟩,⟨(R (R Z1453 u25 25) u61 61),Z4051,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2042,(R u116 (R u115 Z2621 115) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u116 (R u115 Z2630 115) 116),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3545,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1459,Z4056,Z1459,Z1459⟩,Z2054⟩,⟨⟨(R u71 Z311 71),(R Z2829 u51 51),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u116 Z995 116),Z3761,(R u116 Z995 116),(R u116 Z995 116)⟩,⟨Z1560,Z4127,Z1560,Z1560⟩,Z2229⟩,⟨⟨Z513,Z3231,Z513,Z513⟩,⟨Z1170,Z3917,Z1170,Z1170⟩,(R u65 Z1682 65),Z2329⟩,⟨⟨(R u6 Z648 6),Z3323,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1365,Z3988,Z1365,Z1365⟩,(R Z1877 u5 5),Z2427⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u116 Z2686 116),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3609,Z858,Z858⟩,⟨Z1485,Z4074,Z1485,Z1485⟩,Z2117⟩,⟨⟨(R u1 Z379 1),(R u115 Z2849 115),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3825,Z1045,Z1045⟩,⟨Z1579,Z4145,Z1579,Z1579⟩,Z2251⟩,⟨⟨Z551,Z3269,Z551,Z551⟩,⟨Z1210,Z3937,Z1210,Z1210⟩,Z1722,Z2351⟩,⟨⟨(R u7 Z691 7),Z3378,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1385,Z4006,Z1385,Z1385⟩,(R u6 Z1909 6),Z2457⟩⟩,⟨⟨⟨Z162,Z2742,Z162,Z162⟩,⟨Z896,Z3652,Z896,Z896⟩,⟨Z1511,Z4091,Z1511,Z1511⟩,Z2156⟩,⟨⟨Z433,(R u121 Z2942 121),Z433,Z433⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3866,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,⟨Z1613,Z4167,Z1613,Z1613⟩,Z2267⟩,⟨⟨Z576,Z3291,Z576,Z576⟩,⟨Z1286,Z3954,Z1286,Z1286⟩,(R Z1770 u51 51),Z2372⟩,⟨⟨(R u71 Z727 71),Z3430,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1407,Z4022,Z1407,Z1407⟩,(R u7 Z1965 7),Z2476⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u54 Z2766 54),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u115 Z942 115),Z3713,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1531,Z4109,Z1531,Z1531⟩,Z2205⟩,⟨⟨Z468,Z3097,Z468,Z468⟩,⟨(R u7 Z1129 7),Z3897,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1635,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z613,Z3307,Z613,Z613⟩,⟨(R Z1318 u122 122),Z3972,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1823 u52 52),Z2394⟩,⟨⟨Z771,Z3491,Z771,Z771⟩,⟨Z1425,Z4039,Z1425,Z1425⟩,(R u71 Z2004 71),(R u121 (R u115 Z2525 115) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u116 (R u115 Z2674 115) 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3564,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1466,Z4061,Z1466,Z1466⟩,Z2062⟩,⟨⟨Z315,Z2835,Z315,Z315⟩,⟨Z1013,Z3775,Z1013,Z1013⟩,⟨Z1564,Z4131,Z1564,Z1564⟩,Z2233⟩,⟨⟨Z522,Z3247,Z522,Z522⟩,⟨Z1181,Z3921,Z1181,Z1181⟩,Z1693,Z2333⟩,⟨⟨(R u70 Z661 70),Z3333,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1373 u123 123),Z3992,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1884,Z2432⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u116 Z2690 116),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z870,Z3616,Z870,Z870⟩,⟨Z1490,Z4078,Z1490,Z1490⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u65 Z402 65),(R u54 Z2861 54),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1054 u69 69),Z3829,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1584,Z4150,Z1584,Z1584⟩,Z2255⟩,⟨⟨Z555,Z3273,Z555,Z555⟩,⟨Z1215,Z3942,Z1215,Z1215⟩,Z1730,Z2358⟩,⟨⟨(R u7 Z700 7),Z3385,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1389,Z4010,Z1389,Z1389⟩,(R u6 Z1923 6),Z2461⟩⟩,⟨⟨⟨Z189,(R (R Z2750 u118 118) u125 125),Z189,Z189⟩,⟨Z919,Z3658,Z919,Z919⟩,⟨Z1516,Z4095,Z1516,Z1516⟩,Z2165⟩,⟨⟨Z442,(R u59 (R u57 Z3000 57) 59),Z442,Z442⟩,⟨(R u70 Z1095 70),Z3875,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1618,Z2271⟩,⟨⟨Z580,Z3295,Z580,Z580⟩,⟨(R (R Z1293 u25 25) u58 58),Z3958,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1777,Z2378⟩,⟨⟨Z735,Z3437,Z735,Z735⟩,⟨Z1411,Z4027,Z1411,Z1411⟩,(R u7 Z1977 7),Z2480⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u54 Z2771 54),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3721,Z963,Z963⟩,⟨Z1535,Z4113,Z1535,Z1535⟩,Z2214⟩,⟨⟨Z473,(R u54 Z3178 54),Z473,Z473⟩,⟨(R u71 Z1142 71),Z3902,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1639,Z2307⟩,⟨⟨Z622,Z3311,Z622,Z622⟩,⟨Z1322,Z3976,Z1322,Z1322⟩,(R u116 Z1828 116),Z2412⟩,⟨⟨Z778,Z3501,Z778,Z778⟩,⟨Z1430,Z4044,Z1430,Z1430⟩,Z2019,(R u121 Z2532 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u116 (R u115 Z2678 115) 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3570,Z840,Z840⟩,⟨(R Z1477 u125 125),Z4065,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2098 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u115 Z2839 115),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z3782,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1569,Z4136,Z1569,Z1569⟩,Z2237⟩,⟨⟨Z527,(R (R Z3260 u123 123) u125 125),Z527,Z527⟩,⟨Z1191,Z3926,Z1191,Z1191⟩,Z1701,Z2339⟩,⟨⟨(R u70 Z670 70),Z3341,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1377,Z3996,Z1377,Z1377⟩,Z1892,Z2437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u116 Z2699 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z3620,Z878,Z878⟩,⟨Z1494,Z4082,Z1494,Z1494⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u65 Z409 65),(R Z2884 u52 52),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z3854,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1596,Z4159,Z1596,Z1596⟩,Z2259⟩,⟨⟨Z560,Z3277,Z560,Z560⟩,⟨(R u121 Z1252 121),Z3946,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1742,Z2362⟩,⟨⟨(R u7 Z706 7),Z3403,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,Z4014,Z1393,Z1393⟩,(R u70 Z1938 70),Z2465⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u54 Z2755 54),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3670,Z926,Z926⟩,⟨Z1520,Z4100,Z1520,Z1520⟩,(R Z2169 u122 122)⟩,⟨⟨Z451,(R u59 (R u57 Z3012 57) 59),Z451,Z451⟩,⟨Z1110,Z3879,Z1110,Z1110⟩,Z1623,Z2275⟩,⟨⟨Z590,Z3299,Z590,Z590⟩,⟨Z1300,Z3962,Z1300,Z1300⟩,(R u115 Z1784 115),Z2382⟩,⟨⟨Z749,Z3446,Z749,Z749⟩,⟨Z1416,Z4031,Z1416,Z1416⟩,(R u71 Z1991 71),Z2484⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2806,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z976 u52 52),Z3739,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1539,Z4118,Z1539,Z1539⟩,(R Z2221 u123 123)⟩,⟨⟨Z498,(R (R (R Z3206 u118 118) u122 122) u125 125),Z498,Z498⟩,⟨(R u71 Z1150 71),Z3908,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1653 1),Z2315⟩,⟨⟨(R Z630 u69 69),Z3315,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1350,Z3980,Z1350,Z1350⟩,(R u116 Z1837 116),Z2416⟩,⟨⟨Z787,Z3510,Z787,Z787⟩,⟨(R (R Z1450 u25 25) u61 61),Z4048,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2028,(R u116 Z2570 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u116 (R u115 Z2682 115) 116),Z35,Z35⟩,⟨Z849,Z3591,Z849,Z849⟩,⟨Z1481,Z4069,Z1481,Z1481⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u115 Z2844 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z3816,Z1037,Z1037⟩,⟨Z1573,Z4140,Z1573,Z1573⟩,Z2241⟩,⟨⟨Z542,Z3265,Z542,Z542⟩,⟨Z1200,Z3932,Z1200,Z1200⟩,Z1710,Z2343⟩,⟨⟨(R u70 Z677 70),Z3372,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1381,Z4000,Z1381,Z1381⟩,(R Z1902 u69 69),Z2448⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u54 Z2710 54),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3641,Z889,Z889⟩,⟨Z1506,Z4087,Z1506,Z1506⟩,Z2148⟩,⟨⟨Z421,(R u116 Z2902 116),Z421,Z421⟩,⟨(R u6 Z1071 6),Z3861,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1609,Z4163,Z1609,Z1609⟩,Z2263⟩,⟨⟨Z569,Z3281,Z569,Z569⟩,⟨(R u121 Z1260 121),Z3950,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1746,Z2367⟩,⟨⟨(R u71 Z720 71),Z3422,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1403,Z4018,Z1403,Z1403⟩,(R u70 Z1949 70),Z2470⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u54 Z2759 54),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u115 Z933 115),Z3707,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1526,Z4104,Z1526,Z1526⟩,Z2198⟩,⟨⟨Z459,(R u59 Z3059 59),Z459,Z459⟩,⟨(R u7 Z1120 7),Z3883,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1627,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R Z602 u5 5),Z3303,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1309,Z3966,Z1309,Z1309⟩,Z1799,Z2386⟩,⟨⟨Z758,Z3472,Z758,Z758⟩,⟨Z1420,Z4035,Z1420,Z1420⟩,(R u71 Z1999 71),(R u121 (R u115 Z2516 115) 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2814,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u116 Z987 116),Z3756,(R u116 Z987 116),(R u116 Z987 116)⟩,⟨Z1544,Z4122,Z1544,Z1544⟩,Z2225⟩,⟨⟨Z506,Z3211,Z506,Z506⟩,⟨(R u71 Z1156 71),Z3912,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1675 65),(R Z2325 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3319,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1356,Z3984,Z1356,Z1356⟩,Z1860,Z2421⟩,⟨⟨(R u1 Z795 1),Z3517,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4052,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2045,(R u116 (R u115 Z2623 115) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u115 Z2636 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3546,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1460,Z4058,Z1460,Z1460⟩,Z2059⟩,⟨⟨(R u71 Z312 71),(R Z2832 u51 51),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3762,Z998,Z998⟩,⟨Z1561,Z4128,Z1561,Z1561⟩,Z2230⟩,⟨⟨Z516,(R Z3235 u61 61),Z516,Z516⟩,⟨Z1172,Z3918,Z1172,Z1172⟩,(R u65 Z1684 65),Z2330⟩,⟨⟨(R u6 Z650 6),Z3327,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1370 u123 123),Z3989,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1880,Z2429⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u116 Z2687 116),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z3613,Z860,Z860⟩,⟨Z1486,Z4075,Z1486,Z1486⟩,Z2128⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u115 Z2850 115),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1048,Z3826,Z1048,Z1048⟩,⟨Z1581,Z4146,Z1581,Z1581⟩,Z2252⟩,⟨⟨Z552,Z3270,Z552,Z552⟩,⟨Z1212,Z3938,Z1212,Z1212⟩,Z1724,Z2354⟩,⟨⟨(R u7 Z694 7),Z3380,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1386,Z4007,Z1386,Z1386⟩,(R u6 Z1918 6),Z2458⟩⟩,⟨⟨⟨Z163,Z2745,Z163,Z163⟩,⟨Z897,Z3653,Z897,Z897⟩,⟨Z1512,Z4092,Z1512,Z1512⟩,Z2158⟩,⟨⟨Z434,(R u121 Z2943 121),Z434,Z434⟩,⟨(R u70 Z1086 70),Z3868,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1614,Z2268⟩,⟨⟨Z577,Z3292,Z577,Z577⟩,⟨(R Z1290 u25 25),Z3955,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R Z1772 u51 51),Z2374⟩,⟨⟨(R u71 Z729 71),Z3433,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1408,Z4023,Z1408,Z1408⟩,(R u7 Z1967 7),Z2477⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u54 Z2767 54),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z945,Z3715,Z945,Z945⟩,⟨Z1532,Z4110,Z1532,Z1532⟩,Z2207⟩,⟨⟨Z469,(R u116 Z3098 116),Z469,Z469⟩,⟨(R u7 Z1130 7),Z3898,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1636,Z2303⟩,⟨⟨Z616,Z3308,Z616,Z616⟩,⟨(R Z1319 u122 122),Z3973,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1824 u52 52),Z2409⟩,⟨⟨Z772,Z3495,Z772,Z772⟩,⟨Z1426,Z4040,Z1426,Z1426⟩,Z2005,(R u121 (R u115 Z2528 115) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u116 (R u115 Z2675 115) 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3566,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1468,Z4062,Z1468,Z1468⟩,Z2063⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2836,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1017,Z3776,Z1017,Z1017⟩,⟨Z1565,Z4132,Z1565,Z1565⟩,Z2234⟩,⟨⟨Z524,Z3257,Z524,Z524⟩,⟨Z1186,Z3922,Z1186,Z1186⟩,Z1695,Z2334⟩,⟨⟨(R u70 Z664 70),Z3335,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1374 u123 123),Z3993,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1886,Z2433⟩⟩,⟨⟨⟨Z88,(R u116 Z2691 116),Z88,Z88⟩,⟨Z873,Z3617,Z873,Z873⟩,⟨Z1491,Z4079,Z1491,Z1491⟩,(R Z2139 u41 41)⟩,⟨⟨(R u65 Z403 65),(R u54 Z2862 54),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1055 u69 69),Z3830,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1585,Z4151,Z1585,Z1585⟩,Z2256⟩,⟨⟨Z556,Z3274,Z556,Z556⟩,⟨(R u121 Z1246 121),Z3943,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1733,Z2359⟩,⟨⟨(R u7 Z701 7),Z3386,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1390,Z4011,Z1390,Z1390⟩,(R u54 (R u6 Z1924 6) 54),Z2462⟩⟩,⟨⟨⟨Z190,(R (R Z2751 u118 118) u125 125),Z190,Z190⟩,⟨(R Z923 u51 51),Z3660,(R Z923 u51 51),(R Z923 u51 51)⟩,⟨Z1517,Z4097,Z1517,Z1517⟩,(R Z2166 u122 122)⟩,⟨⟨Z443,(R u59 (R u57 Z3002 57) 59),Z443,Z443⟩,⟨(R u70 Z1097 70),Z3876,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1619,Z2272⟩,⟨⟨Z584,Z3296,Z584,Z584⟩,⟨(R (R Z1294 u25 25) u58 58),Z3959,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u115 Z1778 115),Z2379⟩,⟨⟨Z739,Z3439,Z739,Z739⟩,⟨Z1413,Z4028,Z1413,Z1413⟩,(R u7 Z1978 7),Z2481⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u54 Z2776 54),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z968,Z3733,Z968,Z968⟩,⟨Z1536,Z4114,Z1536,Z1536⟩,(R Z2217 u123 123)⟩,⟨⟨Z474,(R (R Z3181 u58 58) u61 61),Z474,Z474⟩,⟨(R u71 Z1144 71),Z3904,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1640,Z2309⟩,⟨⟨Z625,Z3312,Z625,Z625⟩,⟨Z1339,Z3977,Z1339,Z1339⟩,(R u116 Z1831 116),Z2413⟩,⟨⟨Z781,Z3505,Z781,Z781⟩,⟨Z1431,Z4045,Z1431,Z1431⟩,Z2022,Z2541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u116 (R u115 Z2679 115) 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3574,Z845,Z845⟩,⟨(R Z1478 u125 125),Z4066,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2840,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z3783,Z1032,Z1032⟩,⟨Z1570,Z4137,Z1570,Z1570⟩,Z2238⟩,⟨⟨Z528,(R Z3262 u123 123),Z528,Z528⟩,⟨Z1193,Z3929,Z1193,Z1193⟩,Z1704,Z2340⟩,⟨⟨(R u70 Z673 70),Z3351,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1378,Z3997,Z1378,Z1378⟩,Z1895,Z2439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2700,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,Z3625,Z880,Z880⟩,⟨Z1496,Z4083,Z1496,Z1496⟩,(R Z2143 u58 58)⟩,⟨⟨(R u65 Z411 65),(R u116 Z2890 116),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z3858,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1603,Z4160,Z1603,Z1603⟩,Z2260⟩,⟨⟨Z563,Z3278,Z563,Z563⟩,⟨(R u121 Z1255 121),Z3947,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1743,Z2363⟩,⟨⟨Z709,Z3412,Z709,Z709⟩,⟨Z1394,Z4015,Z1394,Z1394⟩,(R u70 Z1940 70),Z2466⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u54 Z2756 54),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u115 Z928 115),Z3688,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1522,Z4101,Z1522,Z1522⟩,Z2170⟩,⟨⟨Z453,(R u59 (R u57 Z3015 57) 59),Z453,Z453⟩,⟨(R u7 Z1113 7),Z3880,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1624,Z2276⟩,⟨⟨Z596,Z3300,Z596,Z596⟩,⟨Z1301,Z3963,Z1301,Z1301⟩,(R u115 Z1786 115),Z2383⟩,⟨⟨Z751,Z3467,Z751,Z751⟩,⟨Z1417,Z4032,Z1417,Z1417⟩,(R u71 Z1993 71),Z2485⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2808,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z977 u52 52),Z3741,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1540,Z4119,Z1540,Z1540⟩,(R Z2222 u123 123)⟩,⟨⟨Z500,(R (R Z3207 u122 122) u125 125),Z500,Z500⟩,⟨(R u71 Z1152 71),Z3909,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1661 u41 41) u49 49),Z2317⟩,⟨⟨(R Z631 u69 69),Z3316,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1351,Z3981,Z1351,Z1351⟩,(R u116 Z1839 116),Z2418⟩,⟨⟨Z789,Z3512,Z789,Z789⟩,⟨(R (R Z1451 u25 25) u61 61),Z4049,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2034,(R u116 Z2583 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u116 (R u115 Z2683 115) 116),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z850,Z3593,Z850,Z850⟩,⟨Z1482,Z4070,Z1482,Z1482⟩,(R u121 Z2107 121)⟩,⟨⟨Z368,(R u115 Z2845 115),Z368,Z368⟩,⟨Z1039,Z3817,Z1039,Z1039⟩,⟨Z1575,Z4142,Z1575,Z1575⟩,Z2242⟩,⟨⟨Z544,Z3266,Z544,Z544⟩,⟨Z1202,Z3933,Z1202,Z1202⟩,Z1716,Z2345⟩,⟨⟨(R u70 Z679 70),Z3373,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1382,Z4001,Z1382,Z1382⟩,(R Z1903 u69 69),Z2450⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2726 u49 49) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z3644,Z892,Z892⟩,⟨Z1508,Z4088,Z1508,Z1508⟩,Z2150⟩,⟨⟨Z424,(R u116 Z2903 116),Z424,Z424⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3862,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,⟨Z1610,Z4164,Z1610,Z1610⟩,Z2264⟩,⟨⟨Z573,Z3282,Z573,Z573⟩,⟨(R u121 Z1261 121),Z3951,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1747,Z2368⟩,⟨⟨(R u71 Z721 71),Z3424,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1404,Z4019,Z1404,Z1404⟩,(R Z1952 u118 118),Z2471⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u54 Z2760 54),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z935,Z3708,Z935,Z935⟩,⟨Z1528,Z4105,Z1528,Z1528⟩,Z2200⟩,⟨⟨Z460,(R (R Z3078 u52 52) u58 58),Z460,Z460⟩,⟨(R u7 Z1124 7),Z3885,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1629,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z609,Z3304,Z609,Z609⟩,⟨Z1312,Z3969,Z1312,Z1312⟩,Z1810,Z2388⟩,⟨⟨Z760,Z3479,Z760,Z760⟩,⟨Z1421,Z4036,Z1421,Z1421⟩,(R u71 Z2000 71),(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2815,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u116 Z990 116),Z3758,(R u116 Z990 116),(R u116 Z990 116)⟩,⟨Z1547,Z4123,Z1547,Z1547⟩,Z2226⟩,⟨⟨Z507,(R u59 Z3216 59),Z507,Z507⟩,⟨Z1158,Z3914,Z1158,Z1158⟩,(R u65 Z1676 65),(R Z2326 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3320,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1359,Z3985,Z1359,Z1359⟩,Z1866,Z2422⟩,⟨⟨(R u1 Z798 1),Z3519,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1455,Z4053,Z1455,Z1455⟩,Z2048,(R u116 (R u115 Z2624 115) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u115 Z2639 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3550,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1462,Z4059,Z1462,Z1462⟩,Z2060⟩,⟨⟨(R u71 Z313 71),(R u115 Z2833 115),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3763,Z1004,Z1004⟩,⟨Z1562,Z4129,Z1562,Z1562⟩,Z2231⟩,⟨⟨Z519,Z3245,Z519,Z519⟩,⟨Z1174,Z3919,Z1174,Z1174⟩,(R u65 Z1685 65),Z2331⟩,⟨⟨(R u6 Z651 6),Z3328,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1371 u123 123),Z3990,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1881,Z2430⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u116 Z2688 116),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z3614,Z863,Z863⟩,⟨Z1487,Z4076,Z1487,Z1487⟩,Z2132⟩,⟨⟨(R u65 Z396 65),Z2856,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3827,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1582,Z4148,Z1582,Z1582⟩,Z2253⟩,⟨⟨Z553,Z3271,Z553,Z553⟩,⟨Z1213,Z3940,Z1213,Z1213⟩,Z1725,Z2356⟩,⟨⟨(R u7 Z695 7),Z3382,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1387,Z4008,Z1387,Z1387⟩,(R u6 Z1920 6),Z2459⟩⟩,⟨⟨⟨Z187,(R (R Z2747 u118 118) u125 125),Z187,Z187⟩,⟨Z898,Z3654,Z898,Z898⟩,⟨Z1513,Z4093,Z1513,Z1513⟩,Z2161⟩,⟨⟨Z437,(R u121 Z2944 121),Z437,Z437⟩,⟨(R u70 Z1089 70),Z3873,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1616,Z2269⟩,⟨⟨Z578,Z3293,Z578,Z578⟩,⟨(R (R Z1291 u25 25) u58 58),Z3956,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1774,Z2376⟩,⟨⟨(R u71 Z730 71),Z3434,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1409,Z4024,Z1409,Z1409⟩,(R u7 Z1971 7),Z2478⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u54 Z2768 54),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3716,Z951,Z951⟩,⟨Z1533,Z4111,Z1533,Z1533⟩,Z2209⟩,⟨⟨Z471,(R (R Z3101 u122 122) u123 123),Z471,Z471⟩,⟨Z1132,Z3900,Z1132,Z1132⟩,Z1637,Z2304⟩,⟨⟨Z618,Z3309,Z618,Z618⟩,⟨(R Z1320 u122 122),Z3974,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1825 u52 52),Z2410⟩,⟨⟨Z775,Z3498,Z775,Z775⟩,⟨Z1427,Z4041,Z1427,Z1427⟩,Z2011,(R u121 (R u115 Z2529 115) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u116 (R u115 Z2676 115) 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3568,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1471,Z4063,Z1471,Z1471⟩,(R u121 Z2093 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u115 Z2837 115),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z3778,Z1019,Z1019⟩,⟨Z1566,Z4133,Z1566,Z1566⟩,Z2235⟩,⟨⟨Z525,(R (R Z3258 u123 123) u125 125),Z525,Z525⟩,⟨Z1187,Z3924,Z1187,Z1187⟩,Z1696,Z2335⟩,⟨⟨(R u70 Z667 70),Z3337,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z3994,Z1375,Z1375⟩,Z1889,Z2434⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u116 Z2692 116),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z3618,Z875,Z875⟩,⟨Z1492,Z4080,Z1492,Z1492⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u65 Z405 65),(R u54 Z2863 54),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3831,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1586,Z4152,Z1586,Z1586⟩,Z2257⟩,⟨⟨Z557,Z3275,Z557,Z557⟩,⟨(R u121 Z1249 121),Z3944,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1736,Z2360⟩,⟨⟨(R u7 Z703 7),Z3388,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1391,Z4012,Z1391,Z1391⟩,(R u54 (R u6 Z1925 6) 54),Z2463⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2752 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z924 u51 51),Z3661,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨Z1518,Z4098,Z1518,Z1518⟩,(R Z2167 u122 122)⟩,⟨⟨Z446,(R u59 (R u57 Z3003 57) 59),Z446,Z446⟩,⟨(R u70 Z1100 70),Z3877,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1620,Z2273⟩,⟨⟨Z586,Z3297,Z586,Z586⟩,⟨Z1296,Z3960,Z1296,Z1296⟩,(R u115 Z1780 115),Z2380⟩,⟨⟨Z745,Z3441,Z745,Z745⟩,⟨Z1414,Z4029,Z1414,Z1414⟩,Z1979,Z2482⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u54 Z2778 54),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z973 u52 52),Z3735,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1537,Z4115,Z1537,Z1537⟩,(R Z2219 u123 123)⟩,⟨⟨Z484,Z3200,Z484,Z484⟩,⟨(R u71 Z1146 71),Z3906,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1644 1),Z2311⟩,⟨⟨(R Z627 u69 69),Z3313,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1343 u25 25),Z3978,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u116 Z1833 116),Z2414⟩,⟨⟨Z784,Z3508,Z784,Z784⟩,⟨Z1436,Z4046,Z1436,Z1436⟩,Z2023,(R u54 Z2560 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u116 (R u115 Z2680 115) 116),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z846,Z3575,Z846,Z846⟩,⟨(R Z1479 u125 125),Z4067,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2841,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z3803,Z1034,Z1034⟩,⟨Z1571,Z4138,Z1571,Z1571⟩,Z2239⟩,⟨⟨Z538,(R (R Z3263 u123 123) u125 125),Z538,Z538⟩,⟨Z1194,Z3930,Z1194,Z1194⟩,Z1705,Z2341⟩,⟨⟨(R u70 Z674 70),Z3352,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1379,Z3998,Z1379,Z1379⟩,(R Z1900 u69 69),Z2443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u54 Z2703 54),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z3632,Z882,Z882⟩,⟨Z1497,Z4085,Z1497,Z1497⟩,Z2144⟩,⟨⟨(R u65 Z412 65),(R u116 Z2891 116),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3859,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,⟨Z1607,Z4161,Z1607,Z1607⟩,Z2261⟩,⟨⟨Z565,Z3279,Z565,Z565⟩,⟨(R u121 Z1257 121),Z3948,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1744,Z2365⟩,⟨⟨(R u71 Z714 71),Z3415,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4016,Z1395,Z1395⟩,(R u70 Z1944 70),Z2467⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u54 Z2757 54),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z929,Z3690,Z929,Z929⟩,⟨Z1523,Z4102,Z1523,Z1523⟩,(R Z2192 u41 41)⟩,⟨⟨Z454,Z3052,Z454,Z454⟩,⟨(R u7 Z1116 7),Z3881,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1625,Z2280⟩,⟨⟨Z599,Z3301,Z599,Z599⟩,⟨Z1306,Z3964,Z1306,Z1306⟩,(R u115 Z1789 115),Z2384⟩,⟨⟨Z752,Z3469,Z752,Z752⟩,⟨Z1418,Z4033,Z1418,Z1418⟩,(R u71 Z1994 71),Z2486⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2809,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u116 Z981 116),Z3746,(R u116 Z981 116),(R u116 Z981 116)⟩,⟨Z1541,Z4120,Z1541,Z1541⟩,Z2223⟩,⟨⟨Z503,(R (R (R Z3209 u118 118) u122 122) u125 125),Z503,Z503⟩,⟨(R u71 Z1153 71),Z3910,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1670 65),Z2320⟩,⟨⟨Z633,Z3317,Z633,Z633⟩,⟨Z1353,Z3982,Z1353,Z1353⟩,Z1847,Z2419⟩,⟨⟨Z790,Z3514,Z790,Z790⟩,⟨(R Z1452 u61 61),Z4050,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2035,(R (R Z2592 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u116 Z2684 116),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,Z3595,Z854,Z854⟩,⟨Z1483,Z4072,Z1483,Z1483⟩,(R u121 Z2109 121)⟩,⟨⟨(R u1 Z370 1),Z2846,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z3818,Z1041,Z1041⟩,⟨Z1576,Z4143,Z1576,Z1576⟩,Z2243⟩,⟨⟨Z549,Z3267,Z549,Z549⟩,⟨Z1204,Z3934,Z1204,Z1204⟩,Z1718,Z2346⟩,⟨⟨Z686,Z3375,Z686,Z686⟩,⟨Z1383,Z4002,Z1383,Z1383⟩,(R Z1904 u69 69),Z2455⟩⟩,⟨⟨⟨Z141,Z2738,Z141,Z141⟩,⟨Z894,Z3645,Z894,Z894⟩,⟨Z1509,Z4089,Z1509,Z1509⟩,Z2152⟩,⟨⟨Z425,(R u116 Z2904 116),Z425,Z425⟩,⟨(R u6 Z1074 6),Z3863,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1611,Z4165,Z1611,Z1611⟩,Z2265⟩,⟨⟨Z574,Z3283,Z574,Z574⟩,⟨Z1263,Z3952,Z1263,Z1263⟩,Z1748,Z2369⟩,⟨⟨(R u71 Z723 71),Z3425,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,Z4020,Z1405,Z1405⟩,Z1958,Z2473⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u54 Z2764 54),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u115 Z937 115),Z3710,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1529,Z4106,Z1529,Z1529⟩,Z2201⟩,⟨⟨Z463,(R u116 Z3095 116),Z463,Z463⟩,⟨(R u7 Z1126 7),Z3886,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1633,(R Z2300 u61 61)⟩,⟨⟨Z610,Z3305,Z610,Z610⟩,⟨Z1316,Z3970,Z1316,Z1316⟩,Z1812,Z2390⟩,⟨⟨Z761,Z3481,Z761,Z761⟩,⟨Z1422,Z4037,Z1422,Z1422⟩,(R u71 Z2002 71),(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2820,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u116 Z992 116),Z3759,(R u116 Z992 116),(R u116 Z992 116)⟩,⟨Z1549,Z4124,Z1549,Z1549⟩,Z2227⟩,⟨⟨Z510,(R u59 Z3228 59),Z510,Z510⟩,⟨Z1163,Z3915,Z1163,Z1163⟩,(R u65 Z1679 65),(R Z2327 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3321,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1360,Z3986,Z1360,Z1360⟩,Z1869,Z2424⟩,⟨⟨(R u1 Z804 1),Z3524,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1456,Z4054,Z1456,Z1456⟩,Z2049,(R u116 (R u115 Z2626 115) 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
