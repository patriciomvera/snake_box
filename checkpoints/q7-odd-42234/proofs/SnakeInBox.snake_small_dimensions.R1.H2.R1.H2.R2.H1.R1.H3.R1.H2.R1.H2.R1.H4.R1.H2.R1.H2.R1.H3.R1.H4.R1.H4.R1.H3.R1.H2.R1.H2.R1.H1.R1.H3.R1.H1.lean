import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 131407411962027) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 3178821) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311917) (lf 117660227125306) (lf 68723839311917) (lf 68723839311917)) (lf 121510330671253)) (node (node (lf 1433759) (lf 140203773485263) (lf 1433759) (lf 1433759)) (node (lf 58826892337187) (lf 3375473) (lf 58826892337187) (lf 58826892337187)) (node (lf 96716463925156082222497824) (lf 136354475212896) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8265118743802991411352)) (node (node (lf 1253401) (lf 210015244632126) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 15704563818) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 69825364451407)) (node (node (lf 14832345237) (lf 3227925) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552530070) (lf 15033171985) (lf 855785096552530070) (lf 855785096552530070)) (lf 7315529805) (lf 128108608643271))) (node (node (node (lf 303109) (lf 62129722662989) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 3457357) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472861) (lf 126456722931776) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881943)) (node (node (lf 1234000593027235859) (lf 62129454063665) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 837765199746654370) (lf 3187075) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1597507) (lf 138554169589866) (lf 1597507) (lf 1597507)) (lf 122610245001371)) (node (node (lf 119309428007063) (lf 17114800321) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 12214255623) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527527676485877768) (lf 140202699612367)) (node (node (lf 12819112095) (lf 3359007) (lf 12819112095) (lf 12819112095)) (node (lf 12953526455) (lf 92369177608216) (lf 12953526455) (lf 12953526455)) (lf 5436465227) (lf 66527500755045))) (node (node (node (lf 40134926082057) (lf 1135037413930401964) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 3178845) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216705567) (lf 139651399532616) (lf 69823216705567) (lf 69823216705567)) (lf 53332287348761)) (node (node (lf 10537345173) (lf 16174948529) (lf 10537345173) (lf 10537345173)) (node (lf 90673421238059478307651620) (lf 57349) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97926090784102505085681668) (lf 68725987057741)) (node (node (lf 102815008792731) (lf 1135043461647171776) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388627) (lf 819207) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769480) (lf 12986944728738600517664)) (node (node (lf 53330676293657) (lf 3309867) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 100066832859176) (lf 136902151184553) (lf 136902151184553)) (lf 16040714443) (lf 66528037642281))) (node (node (node (lf 1417361) (lf 69826438291535) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 3359079) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551866527) (lf 131955757547606) (lf 140200551866527) (lf 140200551866527)) (lf 119311441764505)) (node (node (lf 84023517546408279781031942) (lf 16712016057) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449485359) (lf 12885991488) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 139103053717661)) (node (node (lf 4093878299) (lf 3227913) (lf 4093878299) (lf 4093878299)) (node (lf 103366442385556) (lf 11274616849) (lf 103366442385556) (lf 103366442385556)) (lf 120410416439491) (lf 15772442819)) (node (node (lf 1306066984232058915) (lf 3391803) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 103916399648939) (lf 105565330604086) (lf 103916399648939) (lf 103916399648939)) (lf 132505178595533) (lf 1117020816129196200)))) (node (node (node (node (lf 1335429) (lf 1071986469458493610) (lf 1335429) (lf 1335429)) (node (lf 774711505958748292) (lf 3227975) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115557187757) (lf 126456320278586) (lf 106115557187757) (lf 106115557187757)) (lf 118761551593620)) (node (node (lf 1187857) (lf 9372026984762366017742) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 3482023) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 11806208975238511067168) (lf 15704342628) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 52233044189259)) (node (node (lf 84626873552489231146975240) (lf 1720444884026638398) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62125695688745) (lf 16644087928) (lf 62125695688745) (lf 62125695688745)) (lf 8486466154191170060422) (lf 105784551419033653416149022)) (node (node (lf 2214846491) (lf 3277079) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 15435874321) (lf 1515577) (lf 1515577)) (lf 14027432139) (lf 128108608413863))) (node (node (node (lf 1351813) (lf 110016824868412175078228012) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 3391829) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564735) (lf 138551351017536) (lf 1564735) (lf 1564735)) (lf 999917878962077846)) (node (node (lf 10403111059) (lf 13577312605488510795824) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 3416479) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1450199766641705027) (lf 139654083887216) (lf 1450199766641705027) (lf 1450199766641705027)) (lf 999920078253801626)) (node (node (lf 7969822186296669536392) (lf 16980582625) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 12885426183) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 9371954918371161194702)) (node (node (lf 14966579355) (lf 3457315) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 109961363914776) (lf 106115288719529) (lf 106115288719529)) (lf 5302214727) (lf 62129454243913))) (node (node (node (lf 110512261243017) (lf 69826572574827) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128457) (lf 3342687) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691405487) (lf 14227898452) (lf 106115691405487) (lf 106115691405487)) (lf 53332287332425)) (node (node (lf 7822122132367603810436) (lf 1024121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218155) (lf 1187845) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 123709890977997)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416606357) (lf 15704342535) (lf 12416606357) (lf 12416606357)) (lf 58829979639883) (lf 15101321437)) (node (node (lf 123705863954585) (lf 3178801) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 116559507521576) (lf 1531963) (lf 1531963)) (lf 8781650092566125297862) (lf 132506789404873))) (node (node (node (lf 1679533) (lf 132507192090855) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 3506535) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371810785588751548590) (lf 123159932829786) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 119311441666201)) (node (node (lf 100615985504407) (lf 2072701) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 14228168788) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 1826911)) (node (node (lf 4093878293) (lf 3244301) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 12482723857) (lf 34638307581975) (lf 34638307581975)) (lf 981897982156300482) (lf 7315693605)) (node (node (lf 15235063971) (lf 3522875) (lf 15235063971) (lf 15235063971)) (node (lf 105015911276699) (lf 119858981978166) (lf 105015911276699) (lf 105015911276699)) (lf 132505178579145) (lf 59930564976683)))) (node (node (node (node (lf 1597575) (lf 62129722712165) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 3424585) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685107357) (lf 138550948364346) (lf 12685107357) (lf 12685107357)) (lf 52232775720983)) (node (node (lf 663569) (lf 9372026984762097385646) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (node (lf 12953575601) (lf 17046683748) (lf 12953575601) (lf 12953575601)) (lf 1558297154291458122)) (node (node (lf 84628054252200188107210760) (lf 140203773386943) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62126769446957) (lf 17046741118) (lf 62126769446957) (lf 62126769446957)) (lf 40136939708425) (lf 140202833862875)) (node (node (lf 2080595991) (lf 3473689) (lf 2080595991) (lf 2080595991)) (node (lf 31339772715033) (lf 16107044881) (lf 31339772715033) (lf 31339772715033)) (lf 14027432133) (lf 131407143297191))) (node (node (node (lf 188423) (lf 132507057873069) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 3424599) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823350956091) (lf 119860189937736) (lf 69823350956091) (lf 69823350956091)) (lf 122060220711062)) (node (node (lf 1220629) (lf 16175194345) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 3539325) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 53332555817045)) (node (node (lf 32437673631771) (lf 16980385985) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497287824) (lf 14227767303) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147913) (lf 9371954918370892693662)) (node (node (lf 8191210140627843104918) (lf 3227943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297241) (lf 123155503644696) (lf 136901614297241) (lf 136901614297241)) (lf 7449731143) (lf 57731273269289))) (node (node (node (lf 237585) (lf 62129856897103) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 3473761) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691372703) (lf 136353669906516) (lf 106115691372703) (lf 106115691372703)) (lf 66526426865689)) (node (node (lf 30238650343447) (lf 1024085) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992677) (lf 10201636888) (lf 12684992677) (lf 12684992677)) (lf 954873085387358340) (lf 139103053766869)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685090981) (lf 16643981319) (lf 12685090981) (lf 12685090981)) (lf 12175328519692063703115) (lf 15101305049)) (node (node (lf 7084274890716363292816) (lf 3359031) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834534455803985946) (lf 11275108392) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53331750395977) (lf 128108608430249))) (node (node (node (lf 647185) (lf 140203907735783) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 3441003) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9371806279240076607646) (lf 131956025983066) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123709622493337)) (node (node (lf 118208171532435) (lf 1711436585126035516) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 14630821978) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 10805813403) (lf 3162383) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 13422362641) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1053962173398212802) (lf 1892455)) (node (node (lf 12013887651) (lf 3375425) (lf 12013887651) (lf 12013887651)) (node (lf 855787295844221082) (lf 128655075131446) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855446076609906933904) (lf 1630363545428901930)))) (node (node (node (node (lf 873787397950718084) (lf 68726792478821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 3162443) (lf 56628003266595) (lf 56628003266595)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (lf 1540279456911376406)) (node (node (lf 1712273) (lf 62129856913489) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 3449251) (lf 102816082649251) (lf 102816082649251)) (node (lf 12953559201) (lf 138553901154406) (lf 12953559201) (lf 12953559201)) (lf 1558297154224209946)) (node (node (lf 101715094462613) (lf 17114833121) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645491191824) (lf 10200743943) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 57729259986953) (lf 123710025162911)) (node (node (lf 6375858207) (lf 3195163) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 16912449553) (lf 66524816023593) (lf 66524816023593)) (lf 15906480325) (lf 1071984270166769830))) (node (node (node (lf 1237127) (lf 139104396091565) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 3359067) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956079) (lf 128656283091016) (lf 69823350956079) (lf 69823350956079)) (lf 66526426882133)) (node (node (lf 117108257235091) (lf 16175177937) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315267629) (lf 3441023) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 68725718605909)) (node (node (lf 50031738740763) (lf 1144052860462170336) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466531) (lf 14630469639) (lf 1466531) (lf 1466531)) (lf 8560262142083443769540) (lf 53332689952801)) (node (node (lf 53330676293663) (lf 3506473) (lf 53330676293663) (lf 53330676293663)) (node (lf 12416524441) (lf 131951596797976) (lf 12416524441) (lf 12416524441)) (lf 14966989007) (lf 66527500738633))) (node (node (node (lf 368669) (lf 69826438324327) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 3375461) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309487) (lf 123159664394326) (lf 105015911309487) (lf 105015911309487)) (lf 66526426767385)) (node (node (lf 47830836371475) (lf 8121032793) (lf 47830836371475) (lf 47830836371475)) (node (lf 1433647) (lf 12214902838) (lf 1433647) (lf 1433647)) (lf 43435608825923) (lf 123709890928845)) (node (node (lf 981886983818403986) (lf 3514795) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366442500260) (lf 17046683655) (lf 103366442500260) (lf 103366442500260)) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 8265006124671490523280) (lf 3506487) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1414163272302936090) (lf 136350717116456) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553310987325458780586000) (lf 136904835670185))) (node (node (node (lf 1695889) (lf 140203907735727) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 3342701) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738222010417) (lf 15033204832) (lf 35738222010417) (lf 35738222010417)) (lf 136904298930377)) (node (node (lf 7895918115861830975622) (lf 139104060407996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452267) (lf 1089636) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 69825498701903)) (node (node (lf 10805813397) (lf 3293455) (lf 10805813397) (lf 10805813397)) (node (lf 101717107859607) (lf 14362001425) (lf 101717107859607) (lf 101717107859607)) (lf 6241755211) (lf 1612345848116068390)) (node (node (lf 24741763391523) (lf 3506497) (lf 24741763391523) (lf 24741763391523)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (lf 12544200349672429617172) (lf 130307900334283))))) (node (node (node (node (node (lf 548899) (lf 129207851638955) (lf 548899) (lf 548899)) (node (lf 11342749859) (lf 3342661) (lf 11342749859) (lf 11342749859)) (node (lf 11658900734477227884572) (lf 119859250413626) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 120960776315076)) (node (node (lf 1695903) (lf 140203773485231) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 3408241) (lf 58827831877675) (lf 58827831877675)) (node (lf 11806208975238779568176) (lf 138553498501216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9150593986187843141784)) (node (node (lf 31338296188951) (lf 210015244501054) (lf 31338296188951) (lf 31338296188951)) (node (lf 1450033) (lf 16107044869) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 69825364451359)) (node (node (lf 14832607389) (lf 3277077) (lf 14832607389) (lf 14832607389)) (node (lf 828762948696850582) (lf 15033573472) (lf 828762948696850582) (lf 828762948696850582)) (lf 7315497029) (lf 128108608643239))) (node (node (node (lf 565253) (lf 62129722662957) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 3178833) (lf 100616656707747) (lf 100616656707747)) (node (lf 16980091053) (lf 128655746220096) (lf 16980091053) (lf 16980091053)) (lf 119311441649815)) (node (node (lf 10134659219) (lf 13577312605488510992464) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 3219847) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 4765294659) (lf 139653681234026) (lf 4765294659) (lf 4765294659)) (lf 122060556427466)) (node (node (lf 6789122479188201341064) (lf 17114734817) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 12214919222) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485861384) (lf 140202699612319)) (node (node (lf 14966595743) (lf 3490079) (lf 14966595743) (lf 14966595743)) (node (lf 12416639145) (lf 100065759117336) (lf 12416639145) (lf 12416639145)) (lf 5436465223) (lf 57731273498697))) (node (node (node (lf 79790579942186610048679940) (lf 1135039063399170220) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 3342685) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216672815) (lf 117661971955796) (lf 69823216672815) (lf 69823216672815)) (lf 66526426882121)) (node (node (lf 117108525703317) (lf 8892402629997261095088) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686315) (lf 1105925) (lf 11879686315) (lf 11879686315)) (lf 97926681115943859833552900) (lf 68725987057693)) (node (node (lf 120407194837147) (lf 3162371) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 1106020) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443753096) (lf 12986944728738600452128)) (node (node (lf 87045020344130017658339344) (lf 3326251) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184537) (lf 102265856147496) (lf 136902151184537) (lf 136902151184537)) (lf 14966972615) (lf 62129453998121))) (node (node (node (lf 1679505) (lf 69826438291503) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 3408231) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551833775) (lf 136353804124246) (lf 140200551833775) (lf 140200551833775)) (lf 123709622509769)) (node (node (lf 87421443301523) (lf 16711884985) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 13422362629) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 8265136760400524181660)) (node (node (lf 6241361947) (lf 3326217) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 11275477032) (lf 1499191) (lf 1499191)) (lf 129206509461699) (lf 15772442787)) (node (node (lf 11208532131) (lf 3440955) (lf 11208532131) (lf 11208532131)) (node (lf 103916399648923) (lf 109963377180726) (lf 103916399648923) (lf 103916399648923)) (lf 123709085573321) (lf 1117024664621220008)))) (node (node (node (node (lf 1597573) (lf 1062978719843958954) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 3342663) (lf 1368103) (lf 1368103)) (node (lf 106115557187741) (lf 128655343566906) (lf 106115557187741) (lf 106115557187741)) (lf 120960574849172)) (node (node (lf 139273) (lf 9372026984762366017710) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 3506545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 11806208974138999439392) (lf 16107044964) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 52233044189211)) (node (node (lf 84628054144109948558278664) (lf 17114718431) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 62126769446959) (lf 16912449541) (lf 62126769446959) (lf 62126769446959)) (lf 8486466157489772093574) (lf 105785658223678075989245982)) (node (node (lf 2214846487) (lf 3375385) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558569) (lf 15436226662) (lf 35737953558569) (lf 35737953558569)) (lf 13758980293) (lf 131407143526599))) (node (node (node (lf 1613957) (lf 110016824881924623227781164) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 3424597) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 139650862661696) (lf 35738356244535) (lf 35738356244535)) (lf 122060287959190)) (node (node (lf 12013723795) (lf 13577312605488242360368) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 3441021) (lf 1417261) (lf 1417261)) (node (lf 13356277955) (lf 138555109113976) (lf 13356277955) (lf 13356277955)) (lf 120960977551514)) (node (node (lf 7969822190145161576584) (lf 16980582593) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 12886007872) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 8265145767599913156766)) (node (node (lf 12819095703) (lf 3522851) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184567) (lf 116558433779736) (lf 136902151184567) (lf 136902151184567)) (lf 6375989323) (lf 62129454243881))) (node (node (node (lf 6198790635083801870468) (lf 62129856929871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582308) (lf 3375457) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691405471) (lf 126458065109076) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769429)) (node (node (lf 1237015) (lf 991333) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 1089553) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 102815008776339) (lf 3227907) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685041829) (lf 15704580202) (lf 12685041829) (lf 12685041829)) (lf 58829979607107) (lf 15101321433)) (node (node (lf 106113677893785) (lf 3211569) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638710399019) (lf 117659019165736) (lf 34638710399019) (lf 34638710399019)) (lf 1712209) (lf 132506789404841))) (node (node (node (lf 918828892453732484) (lf 140203907735787) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 3539303) (lf 101716705222793) (lf 101716705222793)) (node (lf 9371810785588751548574) (lf 14630551642) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 136903762043033)) (node (node (lf 118208171548823) (lf 8389501021) (lf 118208171548823) (lf 118208171548823)) (node (lf 91277957943850287122169894) (lf 14362001413) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 98530627489893313900199942) (lf 53332690034775)) (node (node (lf 6241361941) (lf 3260685) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973103861798) (lf 12483436602) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1053955576194228418) (lf 59930162274341)) (node (node (lf 11476983971) (lf 3277117) (lf 11476983971) (lf 11476983971)) (node (lf 105015911211163) (lf 123157516910646) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353737) (lf 61030076604459)))) (node (node (node (node (lf 1335443) (lf 68727060930667) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 3457353) (lf 56628003282983) (lf 56628003282983)) (node (lf 16980091067) (lf 139650460008506) (lf 16980091067) (lf 16980091067)) (lf 1540282755513507910)) (node (node (lf 1187977) (lf 9372022478413690945710) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 3375481) (lf 102815948431523) (lf 102815948431523)) (node (lf 12953575585) (lf 128658296356966) (lf 12953575585) (lf 12953575585)) (lf 1558297154291458074)) (node (node (lf 84628054252200188107194376) (lf 140203706269886) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446953) (lf 1187847) (lf 62126769446953) (lf 62126769446953)) (lf 48933703852103) (lf 123710025195679)) (node (node (lf 4228112411) (lf 3490073) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136297) (lf 16107315312) (lf 66524279136297) (lf 66524279136297)) (lf 14832771277) (lf 1071984270166999238))) (node (node (node (lf 319495) (lf 139104127639757) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 3473751) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211759) (lf 123158724870216) (lf 35738356211759) (lf 35738356211759)) (lf 1777753)) (node (node (lf 10182981046450943836164) (lf 16175194321) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7315234859) (lf 3359103) (lf 7315234859) (lf 7315234859)) (lf 15235342531) (lf 53332555817037)) (node (node (lf 50029859676187) (lf 16712081633) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827363070096) (lf 14228185172) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107132035269) (lf 1843297)) (node (node (lf 1318945) (lf 3375401) (lf 1318945) (lf 1318945)) (node (lf 12953526441) (lf 10201366552) (lf 12953526441) (lf 12953526441)) (lf 7449862223) (lf 66528037642341))) (node (node (node (lf 368657) (lf 62129856897071) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 3490145) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200686117047) (lf 138552693194836) (lf 140200686117047) (lf 140200686117047)) (lf 66526963769417)) (node (node (lf 47830836387863) (lf 827477) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 11274616837) (lf 15906218149) (lf 15906218149)) (lf 954875284410613892) (lf 121510733455517)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685090965) (lf 16644104312) (lf 12685090965) (lf 12685090965)) (lf 12175328519692063694914) (lf 15101304993)) (node (node (lf 8264866511433774596240) (lf 3408183) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414164371881812010) (lf 126455112319016) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62127843418185) (lf 136905372803273))) (node (node (node (lf 9961593105864873607174) (lf 132507192058063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 3457387) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1581121) (lf 136354072559706) (lf 1581121) (lf 1581121)) (lf 136903762026697)) (node (node (lf 118209782145171) (lf 16980484317) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 15033171973) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 53332690001999)) (node (node (lf 10537361557) (lf 3211535) (lf 10537361557) (lf 10537361557)) (node (lf 1396149973036613654) (lf 13422960712) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1679437) (lf 61029808136231)) (node (node (lf 15235113123) (lf 3408193) (lf 15235113123) (lf 15235113123)) (node (lf 855787295844155546) (lf 131953610063926) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609772716176) (lf 131407546245347)))) (node (node (node (node (lf 1089541) (lf 59930565189709) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 3195211) (lf 56628540137507) (lf 56628540137507)) (node (lf 12953559197) (lf 119859653066816) (lf 12953559197) (lf 12953559197)) (lf 12617996333166656798742)) (node (node (lf 1204243) (lf 62129856716849) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 3473785) (lf 129204361715875) (lf 129204361715875)) (node (lf 12953526433) (lf 139653412798566) (lf 12953526433) (lf 12953526433)) (lf 122610379350219)) (node (node (lf 119307280507029) (lf 17114833089) (lf 119307280507029) (lf 119307280507029)) (node (lf 91882494649641645356941328) (lf 10201653272) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 99135754527527676485877828) (lf 122610245099727)) (node (node (lf 86441664369572614550798358) (lf 3244315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 16912621692) (lf 66524816023577) (lf 66524816023577)) (lf 15906611405) (lf 1071983720075411622))) (node (node (node (lf 1368199) (lf 1135039063399416012) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 3391835) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823350956063) (lf 131954818023496) (lf 69823350956063) (lf 69823350956063)) (lf 48934106603545)) (node (node (lf 10537312403) (lf 16175177905) (lf 10537312403) (lf 10537312403)) (node (lf 4094009381) (lf 3473791) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 53332555767885)) (node (node (lf 50031738707987) (lf 1144052860462039232) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466515) (lf 14630838362) (lf 1466515) (lf 1466515)) (lf 7969930299079227113608) (lf 53332555800657)) (node (node (lf 35736342732825) (lf 3522857) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711622825) (lf 136349643374616) (lf 16711622825) (lf 16711622825)) (lf 16040730831) (lf 66527500738601))) (node (node (node (lf 630829) (lf 61030076833871) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 3391845) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015911309471) (lf 14362116182) (lf 105015911309471) (lf 105015911309471)) (lf 123709622509781)) (node (node (lf 47832446984211) (lf 8120901689) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 12482723845) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 139103322218709)) (node (node (lf 981886983952621714) (lf 3547567) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366442500244) (lf 17046757502) (lf 103366442500244) (lf 103366442500244)) (lf 120410282221763) (lf 15772475619)) (node (node (lf 1335331) (lf 3522871) (lf 1335331) (lf 1335331)) (node (lf 1414164371814563866) (lf 138549740404776) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 101553901283135817486237712) (lf 1117024664621465800))) (node (node (node (lf 1302663) (lf 140203773485287) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 3285391) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738222010401) (lf 126458870415456) (lf 35738222010401) (lf 35738222010401)) (lf 123709622395033)) (node (node (lf 7896026202252887867526) (lf 2089087) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226791) (lf 15435874309) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 69825498701855)) (node (node (lf 12684894365) (lf 3326223) (lf 12684894365) (lf 12684894365)) (node (lf 105015642841239) (lf 14362484822) (lf 105015642841239) (lf 105015642841239)) (lf 7315497035) (lf 13208364209916567142438)) (node (node (lf 55528088969251) (lf 3522881) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026797) (lf 105565599039546) (lf 35738222026797) (lf 35738222026797)) (lf 121510599237829) (lf 130307900334251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1071986469458690250) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611185315) (lf 3162439) (lf 11611185315) (lf 11611185315)) (node (lf 11658900736126696652828) (lf 123157785346106) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 990910679573102740)) (node (node (lf 1695919) (lf 140203773452495) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3441009) (lf 58827831894059) (lf 58827831894059)) (node (lf 11806208975238779568160) (lf 139653010145376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9150593986187708924056)) (node (node (lf 48930482233367) (lf 1720444884026638398) (lf 48930482233367) (lf 48930482233367)) (node (lf 62125695688749) (lf 16107217008) (lf 62125695688749) (lf 62125695688749)) (lf 7896134315035445444742) (lf 69825364418639)) (node (node (lf 8117414157133615939732) (lf 3162391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552431766) (lf 819217) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315628109) (lf 131407277777095))) (node (node (node (lf 1122437) (lf 68727060930637) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 3211601) (lf 127004935774371) (lf 127004935774371)) (node (lf 16980091037) (lf 131954281152576) (lf 16980091037) (lf 16980091037)) (lf 122609976533143)) (node (node (lf 10403094675) (lf 13577312605488510992432) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 3375485) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5033730115) (lf 136355548954736) (lf 5033730115) (lf 5033730115)) (lf 999920078253801626)) (node (node (lf 7969714099905612644488) (lf 17114603713) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849705) (lf 12482723847) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 140202699579599)) (node (node (lf 10671579287) (lf 3522847) (lf 10671579287) (lf 10671579287)) (node (lf 12416639129) (lf 102264782405656) (lf 12416639129) (lf 12416639129)) (lf 6376005711) (lf 57731273498665))) (node (node (node (lf 79791760533807327459983364) (lf 1957999) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 3277151) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672799) (lf 119860995244116) (lf 69823216672799) (lf 69823216672799)) (lf 48934106505241)) (node (node (lf 14295441557) (lf 1859763) (lf 14295441557) (lf 14295441557)) (node (lf 11611234469) (lf 1089543) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 105181121517887267174711324)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 15435874311) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 12986944728738332016672)) (node (node (lf 106113677910173) (lf 3457325) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614182553) (lf 105564391079976) (lf 136901614182553) (lf 136901614182553)) (lf 16040714439) (lf 66527500509225))) (node (node (node (lf 1417373) (lf 110620845065368920025317422) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 3424615) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551833759) (lf 138552827412566) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930391)) (node (node (lf 100615582834835) (lf 136904835801273) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 13422862408) (lf 4228243495) (lf 4228243495)) (lf 47834057990211) (lf 9298167940976811278492)) (node (node (lf 4093911069) (lf 3178765) (lf 4093911069) (lf 4093911069)) (node (lf 34638441930775) (lf 12214255633) (lf 34638441930775) (lf 34638441930775)) (lf 129207314800843) (lf 1053968771877191842)) (node (node (lf 11476967587) (lf 3473723) (lf 11476967587) (lf 11476967587)) (node (lf 103916399583387) (lf 116560447045686) (lf 103916399583387) (lf 103916399583387)) (lf 132505178595529) (lf 1925227)))) (node (node (node (node (lf 1204359) (lf 1071985919098699946) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 3375433) (lf 30239321546787) (lf 30239321546787)) (node (lf 139101174472891) (lf 131953878499386) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740)) (node (node (lf 270353) (lf 8855513644349823500462) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 3539313) (lf 96218878664867) (lf 96218878664867)) (node (lf 12953575613) (lf 16643981412) (lf 12953575613) (lf 12953575613)) (lf 51133398212635)) (node (node (lf 84628054252200188107210772) (lf 17114718399) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737416605737) (lf 16912523388) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489704943750) (lf 123710025195735)) (node (node (lf 4228128799) (lf 3408153) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558553) (lf 15704342545) (lf 35737953558553) (lf 35737953558553)) (lf 14832738507) (lf 131407143526567))) (node (node (node (lf 1105927) (lf 139104396091627) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 3359063) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356244527) (lf 116561655005256) (lf 35738356244527) (lf 35738356244527)) (lf 118761685827734)) (node (node (lf 12013756563) (lf 13577312604388730732592) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 3473789) (lf 3288703019) (lf 3288703019)) (node (lf 13624713411) (lf 139654620758136) (lf 13624713411) (lf 13624713411)) (lf 122060489179290)) (node (node (lf 7969822190145161560200) (lf 16980517089) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855234388183685070992) (lf 13422362631) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 9371954918371161194654)) (node (node (lf 14966579351) (lf 3227941) (lf 14966579351) (lf 14966579351)) (node (lf 101717107875993) (lf 117657945423896) (lf 101717107875993) (lf 101717107875993)) (lf 7449731147) (lf 66527500755017))) (node (node (node (lf 7379382255801213173892) (lf 62129856929839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347790445215167578120) (lf 3408225) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200686117051) (lf 128657088397396) (lf 140200686117051) (lf 140200686117051)) (lf 53332287332377)) (node (node (lf 30238247673875) (lf 991317) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 1187973) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 123709890977949)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685041813) (lf 16107044871) (lf 12685041813) (lf 12685041813)) (lf 12175256455500821782594) (lf 15101321425)) (node (node (lf 123705863938201) (lf 3244337) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638710399003) (lf 119858042454056) (lf 34638710399003) (lf 34638710399003)) (lf 53331750412361) (lf 136904835915977))) (node (node (node (lf 253969) (lf 132507192090831) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 3359083) (lf 128105521225897) (lf 128105521225897)) (node (lf 9371810785588751483038) (lf 126458467762266) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709622493385)) (node (node (lf 118209782161559) (lf 8389500989) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 14362386518) (lf 11879702699) (lf 11879702699)) (lf 98531217785703672605851654) (lf 53332690034767)) (node (node (lf 6241624093) (lf 3293453) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973103861782) (lf 12885426193) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1053962173398221003) (lf 6778560549)) (node (node (lf 12013854883) (lf 3309885) (lf 12013854883) (lf 12013854883)) (node (lf 102816351084699) (lf 12214632502) (lf 102816351084699) (lf 102816351084699)) (lf 8855378520966094717072) (lf 1630363545496281162)))) (node (node (node (node (lf 1597587) (lf 62129722712141) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 3490121) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021037) (lf 109964048269376) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656798742)) (node (node (lf 1319057) (lf 1974385) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 3408249) (lf 129204227498147) (lf 129204227498147)) (node (lf 12953559225) (lf 131956831289446) (lf 12953559225) (lf 12953559225)) (lf 12765570287955624935450)) (node (node (lf 88520954929301) (lf 17114833145) (lf 88520954929301) (lf 88520954929301)) (node (lf 91880723694654925561987088) (lf 1105937) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57729796874311) (lf 123710025162959)) (node (node (lf 4228112407) (lf 3522841) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136281) (lf 16643981329) (lf 66524279136281) (lf 66524279136281)) (lf 15906513101) (lf 1071984270166999206))) (node (node (node (lf 581639) (lf 139104127639725) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 3490135) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356211743) (lf 13422592072) (lf 35738356211743) (lf 35738356211743)) (lf 53332287348821)) (node (node (lf 10182981046451145187332) (lf 16175194289) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3288703013) (lf 3383707) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 68725987057755)) (node (node (lf 50031738724379) (lf 16712081601) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499315) (lf 14362001415) (lf 1499315) (lf 1499315)) (lf 128107668906181) (lf 53332690051161)) (node (node (lf 35736342749209) (lf 3424553) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526425) (lf 126454038577176) (lf 12953526425) (lf 12953526425)) (lf 14027448523) (lf 62129454227529))) (node (node (node (lf 630801) (lf 69826572574799) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 3514795) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117039) (lf 139652204838996) (lf 140200686117039) (lf 140200686117039)) (lf 53332287234073)) (node (node (lf 47832447000599) (lf 1675407239156629588) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 11275378728) (lf 15906349229) (lf 15906349229)) (lf 954875284611965060) (lf 139103053766861)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416491669) (lf 16912449543) (lf 12416491669) (lf 12416491669)) (lf 113813212455107) (lf 15101272273)) (node (node (lf 8265006124671624773776) (lf 3424567) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1414164371881811994) (lf 128654135607336) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62128917192781) (lf 136905372803241))) (node (node (node (lf 1302673) (lf 132507192058031) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 3506539) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356228129) (lf 138553095848026) (lf 35738356228129) (lf 35738356228129)) (lf 119311307448473)) (node (node (lf 118209782210711) (lf 16980484285) (lf 118209782210711) (lf 118209782210711)) (node (lf 11745452199) (lf 15033475168) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 69825498701911)) (node (node (lf 12684861595) (lf 3244303) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091751) (lf 14227767313) (lf 105015777091751) (lf 105015777091751)) (lf 5436448843) (lf 1612349146718330950)) (node (node (lf 8338730055520019054755) (lf 3440961) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 846779546229620890) (lf 136351656640566) (lf 846779546229620890) (lf 846779546229620890)) (lf 1744981) (lf 131407546245323)))) (node (node (node (node (lf 73733) (lf 59930565189677) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 3293515) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980123837) (lf 123158187999296) (lf 16980123837) (lf 16980123837)) (lf 1540282755446259734)) (node (node (lf 1543675923) (lf 62129722695729) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 3506553) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953460897) (lf 131957099724906) (lf 12953460897) (lf 12953460897)) (lf 122610379350171)) (node (node (lf 101715094462601) (lf 17114800369) (lf 101715094462601) (lf 101715094462601)) (node (lf 97318524526761) (lf 11274616839) (lf 97318524526761) (lf 97318524526761)) (lf 99135164195684672269221896) (lf 140202699612375)) (node (node (lf 10805829787) (lf 3277083) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 17046683665) (lf 66524279021593) (lf 66524279021593)) (lf 8707854109071898132676) (lf 1908841))) (node (node (node (lf 1630343) (lf 1135039063399415980) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 3440987) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 136352864600136) (lf 69823216705591) (lf 69823216705591)) (lf 53332287348809)) (node (node (lf 117108525670547) (lf 16175145169) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315234853) (lf 3506559) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 68725987057749)) (node (node (lf 10404224882845128286226) (lf 1144052859925168320) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550856883) (lf 15033171975) (lf 12550856883) (lf 12550856883)) (lf 8560226109437932765320) (lf 53332555735073)) (node (node (lf 53328528777241) (lf 3195179) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622809) (lf 138548666662936) (lf 16711622809) (lf 16711622809)) (lf 13893198023) (lf 57731139051561))) (node (node (node (lf 9887797121271134814212) (lf 69826438324303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 3424613) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551866551) (lf 126458199326806) (lf 140200551866551) (lf 140200551866551)) (lf 119311441764553)) (node (node (lf 47832447049751) (lf 1693419987324829752) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 12483338298) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 123709890928797)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 101167016476820) (lf 10200743953) (lf 101167016476820) (lf 101167016476820)) (lf 129206375243971) (lf 15504007363)) (node (node (lf 2885984291) (lf 3178809) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559979) (lf 139649252048936) (lf 105016045559979) (lf 105016045559979)) (lf 101553901350691461298487312) (lf 1117024664621465768))) (node (node (node (lf 1433735) (lf 131407411994831) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 3309935) (lf 1400875) (lf 1400875)) (node (lf 35738221944865) (lf 128657893703776) (lf 35738221944865) (lf 35738221944865)) (lf 136904298930329)) (node (node (lf 7896026205551489900678) (lf 69826438225983) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452263) (lf 15436128358) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 69825364451415)) (node (node (lf 14832378013) (lf 3424531) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 14630469649) (lf 105015642742935) (lf 105015642742935)) (lf 5436448837) (lf 1612349146650951718)) (node (node (lf 55528357437477) (lf 3547567) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026781) (lf 109963645616186) (lf 35738222026781) (lf 35738222026781)) (lf 121510599237781) (lf 130307900137643))))) (node (node (node (node (node (lf 1204357) (lf 1071986469458690218) (lf 1204357) (lf 1204357)) (node (lf 11611218085) (lf 3211591) (lf 11611218085) (lf 11611218085)) (node (lf 12953559227) (lf 12483067962) (lf 12953559227) (lf 12953559227)) (lf 120960776315028)) (node (node (lf 927837191354318982) (lf 140203773452463) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 3457393) (lf 58827831861283) (lf 58827831861283)) (node (lf 11806208975238779502624) (lf 15435874404) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1794139)) (node (node (lf 48932092846103) (lf 1720444884026638398) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737416622121) (lf 16643981317) (lf 35737416622121) (lf 35737416622121)) (lf 8486430125394151096454) (lf 69825364418591)) (node (node (lf 1302559) (lf 3227927) (lf 1302559) (lf 1302559)) (node (lf 855784546461073558) (lf 1187940) (lf 855784546461073558) (lf 855784546461073558)) (lf 100344827939109294114947140) (lf 131407277777063))) (node (node (node (lf 1220741) (lf 68727060930605) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 3342673) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298023808194401632412) (lf 136352327729216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122060287959238)) (node (node (lf 12013707411) (lf 111225344864161882050265136) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 3391869) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5033746499) (lf 138554572243056) (lf 5033746499) (lf 5033746499)) (lf 122060556427418)) (node (node (lf 7969822190145161576596) (lf 16980582641) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751766697) (lf 12483354682) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125765) (lf 140202699579551)) (node (node (lf 12819095707) (lf 3277089) (lf 12819095707) (lf 12819095707)) (node (lf 16711622839) (lf 105563317338136) (lf 16711622839) (lf 16711622839)) (lf 7449747535) (lf 66528037642343))) (node (node (node (lf 79791760605864921497911300) (lf 62129856929895) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 3318163) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691405495) (lf 123159530176596) (lf 106115691405495) (lf 106115691405495)) (lf 66526426882073)) (node (node (lf 14295474325) (lf 1851570) (lf 14295474325) (lf 14295474325)) (node (lf 12684992683) (lf 139269) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 123709890978005)) (node (node (lf 120407060603027) (lf 3195139) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416606373) (lf 15436144742) (lf 12416606373) (lf 12416606373)) (lf 58829979623499) (lf 12986944727638820388896)) (node (node (lf 106113677910169) (lf 3522863) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405433495704) (lf 109962437656616) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16040845519) (lf 136905372803303))) (node (node (node (lf 1679517) (lf 110621361574202983892762670) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 3457383) (lf 128105521160357) (lf 128105521160357)) (node (lf 7084410014100092207262) (lf 139652339056726) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136903762043081)) (node (node (lf 118207768879251) (lf 136904768684216) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 14227767301) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 9298167940976408625308)) (node (node (lf 6241394717) (lf 3195149) (lf 6241394717) (lf 6241394717)) (node (lf 31339772698647) (lf 12215001142) (lf 31339772698647) (lf 31339772698647)) (lf 129207314768067) (lf 7315726437)) (node (node (lf 12013838499) (lf 3506491) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276715) (lf 117659958689846) (lf 105015911276715) (lf 105015911276715)) (lf 123709085556937) (lf 61030211084363)))) (node (node (node (node (lf 1335431) (lf 1941613) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 3408201) (lf 56627600613411) (lf 56627600613411)) (node (lf 12685107373) (lf 136351925076026) (lf 12685107373) (lf 12685107373)) (lf 1761367)) (node (node (lf 401425) (lf 9372026984762365821102) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 3228021) (lf 102816082665643) (lf 102816082665643)) (node (lf 12953575609) (lf 16912449636) (lf 12953575609) (lf 12953575609)) (lf 52232909840411)) (node (node (lf 84628054252196339615170568) (lf 17114587327) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695672361) (lf 17046683653) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 123710025195727)) (node (node (lf 6375612447) (lf 3424537) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023607) (lf 15704662122) (lf 66524816023607) (lf 66524816023607)) (lf 15906480331) (lf 127008828350631))) (node (node (node (lf 73735) (lf 132507057873101) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 3408215) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356244511) (lf 117661166649416) (lf 35738356244511) (lf 35738356244511)) (lf 999917878962077846)) (node (node (lf 801725406134829203) (lf 16175194349) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3020251173) (lf 3506557) (lf 3020251173) (lf 3020251173)) (node (lf 15235326147) (lf 139654889193596) (lf 15235326147) (lf 15235326147)) (lf 1810525)) (node (node (lf 1269787) (lf 16980517057) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 13422878792) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125705) (lf 9371954918371161129118)) (node (node (lf 14966841503) (lf 3162407) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 119856968712216) (lf 136901614297257) (lf 136901614297257)) (lf 6375989319) (lf 66527500754985))) (node (node (node (lf 7379454313395251101828) (lf 69826572574823) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826474012186542088) (lf 3440993) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691372719) (lf 131955623329876) (lf 106115691372719) (lf 106115691372719)) (lf 48933972287513)) (node (node (lf 47830433718291) (lf 1024101) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 10200743941) (lf 15906250925) (lf 15906250925)) (lf 918844288368394372) (lf 121510733455565)) (node (node (lf 120409073901723) (lf 3326211) (lf 120409073901723) (lf 120409073901723)) (node (lf 12013838485) (lf 16107233392) (lf 12013838485) (lf 12013838485)) (lf 12175328513094859710530) (lf 15101321377)) (node (node (lf 123708011454617) (lf 3309873) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064422427) (lf 123156577386536) (lf 33539064422427) (lf 33539064422427)) (lf 62128917192783) (lf 136904835915945))) (node (node (node (lf 385041) (lf 132507192090799) (lf 385041) (lf 385041)) (node (lf 128105521160329) (lf 3391851) (lf 128105521160329) (lf 128105521160329)) (node (lf 9371810785588483047582) (lf 128657491050586) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136904298930389)) (node (node (lf 100615985488019) (lf 68726792364093) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 14630469637) (lf 11879702695) (lf 11879702695)) (lf 98531217821735768159698950) (lf 69825498701915)) (node (node (lf 85837127663781805736280084) (lf 3326221) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1396146674501730326) (lf 12886089792) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1053962173263995074) (lf 13134568226422339960868)) (node (node (lf 15235080355) (lf 3350935) (lf 15235080355) (lf 15235080355)) (node (lf 855787295844221098) (lf 126456051843126) (lf 855787295844221098) (lf 855787295844221098)) (lf 8855446076609906966672) (lf 1630363545496281130)))) (node (node (node (node (lf 1597603) (lf 62129722712109) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 3539273) (lf 30239724199971) (lf 30239724199971)) (node (lf 139100906021021) (lf 116561118134336) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755513507862)) (node (node (lf 1450129) (lf 62129856946225) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 3424633) (lf 129205167038635) (lf 129205167038635)) (node (lf 12953559217) (lf 136354877866086) (lf 12953559217) (lf 12953559217)) (lf 1558296054712582170)) (node (node (lf 84122774184073) (lf 17114833137) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494582086001678942224) (lf 1187975) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120453641) (lf 140202833862871)) (node (node (lf 6375596055) (lf 3162395) (lf 6375596055) (lf 6375596055)) (node (lf 35737953443865) (lf 16644186232) (lf 35737953443865) (lf 35737953443865)) (lf 14832738501) (lf 1044962122311188646))) (node (node (node (lf 1122439) (lf 139104396091597) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 3539287) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956087) (lf 126457259802696) (lf 69823350956087) (lf 69823350956087)) (lf 48934106603593)) (node (node (lf 10268876947) (lf 16175177961) (lf 10268876947) (lf 10268876947)) (node (lf 4094042157) (lf 3408255) (lf 4094042157) (lf 4094042157)) (lf 1017924579749298371) (lf 53332555816989)) (node (node (lf 50029859659795) (lf 16711950529) (lf 50029859659795) (lf 50029859659795)) (node (lf 1532083) (lf 14362402902) (lf 1532083) (lf 1532083)) (lf 128106595131529) (lf 53332690051105)) (node (node (lf 53328528793625) (lf 3457321) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711688377) (lf 128653061865496) (lf 16711688377) (lf 16711688377)) (lf 14027448519) (lf 62129454227497))) (node (node (node (lf 630789) (lf 69826572574767) (lf 630789) (lf 630789)) (node (lf 101716168335525) (lf 3539297) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200686117023) (lf 119861129461846) (lf 140200686117023) (lf 140200686117023)) (lf 66526963769369)) (node (node (lf 30238650327059) (lf 2039929) (lf 30238650327059) (lf 30238650327059)) (node (lf 8707709976289488486564) (lf 12214255621) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 139103053766813)) (node (node (lf 981886983952629915) (lf 3482023) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684927125) (lf 16912539772) (lf 12684927125) (lf 12684927125)) (lf 120410416455883) (lf 15101272225)) (node (node (lf 8265006124671624741008) (lf 3473719) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11584834534455803985946) (lf 131952670539816) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192777) (lf 132506789159081))) (node (node (node (lf 1433745) (lf 140203907735759) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 3539307) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356162593) (lf 139652607492186) (lf 35738356162593) (lf 35738356162593)) (lf 136903762026649)) (node (node (lf 6715326495144419672198) (lf 16980353213) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226795) (lf 819205) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 53332690001951)) (node (node (lf 14832345243) (lf 3260687) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091735) (lf 14228267092) (lf 105015777091735) (lf 105015777091735)) (lf 5167996997) (lf 1612349146718330918)) (node (node (lf 1351717) (lf 3473729) (lf 1351717) (lf 1351717)) (node (lf 855786745484361882) (lf 138550679928886) (lf 855786745484361882) (lf 855786745484361882)) (lf 51132995510293) (lf 131407546245291)))) (node (node (node (node (lf 172037) (lf 68727060930661) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 3342667) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139101174472877) (lf 12885721152) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881991)) (node (node (lf 1812127763) (lf 62129722499121) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 3539321) (lf 129205167022243) (lf 129205167022243)) (node (lf 7121298999747529801888) (lf 136355146301546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 121510733373595)) (node (node (lf 119307280507017) (lf 17114800353) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751783085) (lf 11275395112) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527523827993837576) (lf 122610245099679)) (node (node (lf 10805829783) (lf 3490077) (lf 10805829783) (lf 10805829783)) (node (lf 11511308765289750265880) (lf 17046839422) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1695823) (lf 62129454243941))) (node (node (node (lf 1122313) (lf 1080994218401956012) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3490139) (lf 1384489) (lf 1384489)) (node (lf 69823216705583) (lf 138551887888456) (lf 69823216705583) (lf 69823216705583)) (lf 66526963769431)) (node (node (lf 14295408787) (lf 16175145137) (lf 14295408787) (lf 14295408787)) (node (lf 7315365933) (lf 3539327) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 53332555767837)) (node (node (lf 10404368998033204142098) (lf 1144050660901912768) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282388643) (lf 15033491552) (lf 12282388643) (lf 12282388643)) (lf 8560262138234951729288) (lf 12986944728738600517712)) (node (node (lf 53330676293661) (lf 3260715) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288604825) (lf 139648178307096) (lf 106115288604825) (lf 106115288604825)) (lf 14966972619) (lf 66528037642313))) (node (node (node (lf 1286289) (lf 69826438324271) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 3539301) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551866543) (lf 128657222615126) (lf 140200551866543) (lf 140200551866543)) (lf 136903762043093)) (node (node (lf 84022336846697872777953286) (lf 16712016089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 12885426181) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 139103053717709)) (node (node (lf 2214830107) (lf 3178761) (lf 2214830107) (lf 2214830107)) (node (lf 103366039732372) (lf 10201735192) (lf 103366039732372) (lf 103366039732372)) (lf 129207314784459) (lf 15504007331)) (node (node (lf 2886000675) (lf 3359035) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 102266795671606) (lf 105016045559963) (lf 105016045559963)) (lf 114912858317001) (lf 1080992019110232232))) (node (node (node (lf 1695879) (lf 131407411994799) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 3342703) (lf 32438613270563) (lf 32438613270563)) (node (lf 35737953509409) (lf 131956428636256) (lf 35737953509409) (lf 35737953509409)) (lf 136903761928345)) (node (node (lf 7896026205551422750854) (lf 210015244632158) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040583343) (lf 15704342533) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 52232909938719)) (node (node (lf 12684861589) (lf 3490067) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552530086) (lf 14630920282) (lf 855785096552530086) (lf 855785096552530086)) (lf 6241787981) (lf 131407277777123)) (node (node (lf 10773096719422698307588) (lf 3424579) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 68723839311931) (lf 116560715481146) (lf 68723839311931) (lf 68723839311931)) (lf 119311307415701) (lf 131407411962059))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x256c4dd400195d6041c065800115be18cc49b8921126a36cc6d58af3161e2c0c5718ae71a9634e427b8d2b15f6135c3748d0f909e23fc5598ab912ba25544d98a65158e2b5c6dc877b1b3e1eac47383c115a52b1e1d58d4d11ce082c6cf4a599b720daa4daca99136928264818d5f14b100060008ad715d6041c0658de7141236f45874ac1835e0bec2364a099a6e0e9c31988e70f3a082c010801d1ada2b4c12789b3129b25745598d7f120500060688aeb020e041431980cb158e00045608d8506d210dc2198b0f1b6235ec48f891d00e62bec5798b0312ea19544a68ae3141213ac6db8021003a360c189824d1a1e1de26c2c6331b0a2c3c6bd891f123a2bec5798b030caa2b8c6db8021003a360c10a8d9c9b0b18cc010801d1ada2b4c6c28afb1a962bcc4998b03062612244f889f512ba255455989b51ba6094c3e18ae29b0b35b456982151b9a36144998ab31606257418989f1091135b63198db515c62bdc32a8d6c9bb320dc6ec4d479bee138c6a38a689bf3213c3ba4df78f3a082c11587d915f62b8c6fac4e30ef1368e6d18ade9be7213c3cf87769be3138c3094def888e36926f6c22b0f2937ae19e845d07e136fe37a89028c23035456b80cb0c66191c32086450c22041c5838af315c6379c49b8933123e2b7c5818b0f12062acc4ae89f11b7e12226f4c4fb0f25379e2148d9a9bcb23fc6f1cd5f1495378617d80869bbf28ac6eec7471bb725545274dbd9b7a366a6e8c6f90e8a169e2d388fe9b3f008400e879d0fb2367a6e1c70d0c5535ee3198dd10c6635ec3168af309f6370a52dcaa914b5376641c806a9baf33844d94db99a7213ec57d821515a636e41e088e6932729544c94dab8ca219346d54db38caa19646d5cdab15e536c66d98b071b62247448f8b0b16062bcc32a864d0b9e2b8c5738d391a56135c27d86e90e3a2bec57788510d6a1d0c3be8dd59a66292a6e8cae70c9a193c5798ae30e2e37426cec24f062626dc6ce84889a9719543268d4a9ba736144818afb0dd2374627d862e9b9f21643be4dcd95e619345738d2b0dd2240c6e5cab912aa27541b54dc98996180a6e3c9d11b8b2ad44f84dc38caa2b8a6dccd351b7137064aa8a969b7f0c4c6db49979542265a6dec633121e18aa6ddca97153227d26dccafb0fb208545694db795a636d63ec8d669b67194432b8ae71af62bca6d8c919122a2bcc32b8b068b67240c2d989009b5f10dc1b54999954626626aacd55160d36b619e840d07e1368e4958da29b5724dc5834da98c2616c447f4da788260fc26d2c33d0701368e5858da1919e2bda6cfc24f15a536764ab89f69b370cd41d383809b33255c4db4d978e3615943564d958992180a6c9c95d156623fa553caa9154d364657388d315ed363e4688ae69b1b07046a8caf31aa22bda6c5c65f11cd353e1d78d4e9b130eac56183351a6e35f417d823703c6361e24683589a1b34345594d4f84561f3c1c18d4f0a0233126c2c9331202213c5814d838f5624745814d818dde240a6bfc6e90c5535f619a83a1070135ee32d87170c5535166a2824e9af31c7c3184d77908a1e526bac20b1ae7032c6b74d718d8e1a9a20fc41f00d535be19a83a3070535b65798d51919e35426b5c4d70c5935a642785231202357c5064d678776239a6b2c4d70c61358e42788dd120235865498d5f956a2aca6aeca971ab72a645424d598e3a18c26abc4e10ee935564658af69aa7082c69b4d5192522c2a6a7cac300360d0419f801893632a444d849df92ba277a6a6cac915860eac1c28451089e021a6a5cae715c6352627d8d389a8b35144db4d478a3e28564ac8a149a8b255c54d88dc9a8713a430985b30ee935065188a99157134fe27d87969a7b2a445044d3b90b2240269cc65d0c5934de19a83a7070534d627d86670c5926fe4ce8a7b137d34ce55a8a609a6303141de892b125223dc37086df06b60d84035833b0672081c3048019098e013c094812d033e0752697c0bf0c0d34b620c806a9a57197c3154d2985b60a22693ca191542280268cc5c51a31349644385c5010d348e14f880c9a4320443f74d1f844a1f3c3cb4d1d90d2203268dc8190fd929b655a8a6c9a330bfc0434d178ebe006268ac58f059201aa689c58f0d5534461258d0f94c2343655a89b29a170f8c3534d09851e0fca683c81118f1341606e80db199d340e4eb8a679512299a680c4610e4e244a67fc3f1035e1a9a67ec1510d4d33ee26b85c899f303541b64cf7842a0daa67ac75b118d33ce36a806a99e30d0c1a2801899df201c40682d50b1e01aa4b9c97312cf01744a4c94912cd33b6114830099d7211c3bb494392860012674c7610ace202a673c00500ba250c550896499cb0dac671ca9319c32ad44e84cdf94c21dd266ec835106601aa66dc56519b31c843514cd7866e101c1f84cc5918a331266ac43d1201334e27d862699a3158425b4ccf84360874666c00500e6251c5518972999725cc0394cc9895e12b44024cc781da18b2662c22b0f2d330e3c78386998323cc3054cbf818a182265ecbe119770e645e04cb9997231643298c2e997318fc3218c32996f0e241ac4cb59966323464b879f194932ce6598c870f4e322a659c7a10f663252325cc5b0c7e31e231cccb30c72310c31f8c468c73192c31c8c58996731446318635190132c646588cd1891) (ReplayFast.packedGroup 6 0x1841a688f9124e20fa718c36106ba1074209833516de2dac5b38397038210ac06a836d022227464e88ab5131538be4938b929c5b104c2364d5b9ab6263a70dc1f7012e024c70d8b8b11962e5c3e788e304f538ae4228792928f2a8c4a34e298382122a713c1bf12e725cc0394e2589ae1862711c0d50c31386e5c78e1b1726211c3cf81f70c66025c04988cb11a61db45cb8b77077619cc32f866f04e22dcc5bd8b830416138c2eb87771a9e146a710c4e30bae228c5408cdf956a337a70dc1f71c35387e3f887ef0af6153270ec1b9086a122270dc0970126232c5cb87d5077609ea70cc917172529f63e8879292cb259402e49458dd21bbc3518b7e928725144a1486580e621944bc8a4714f9385e14182870d261a4409a813b0a96151c6734e158862241250ccaa11431384e256858b09a538460f1837906b9383e05580f69c1b08ac13c441f8842107a705c22f0f2d382643a822f0f29381e1d4837e9c0b323444a87b5196a13ec61e44cd8b2e1332701c0170a021e4c3cb8875046938062cb84d29bbf377c6ff8bc70f6e30d26ffc7c30f6a2f426fecc410f7a32426efcddf191537ee57287bd15f137de02081129bcf319c32f8c549bbf30ec3de8bd69ba7374c61b87bd17a5374e3d187a5178d33ce36b8cf29b9b10741ad4dbd89f21e4a6dcc6610c5936de21584849b6718042a14db1864e09ea6d5c22104ed369645787929b472a245094da1887a36fa6cfc75b0f25367610583829b23257451686129b1f357c5524ac995922c1a6c6c80f1151362637a8d85886e240a6c1c4e30dea36fc6b4cd410c2534c654c8a30959300045678ac90cee3642564cd9100022b3c5648ac30036031457b8607119e34c45854d65956a28b26aac31304a5343e21284231a1d354627187748b4f02fc0a880ae8b4b16942d34d0f906e01aa524c323093d2536011801d0f7e2532507c337080e0d62000c0011aa925ee1b4848892a32924082c07312a225ea000c10501aa2b5c00080cb1a1e040c5074d478bae1d12507cd471b3634dc2148a0f15be24dc4958921126a2bcc5858b0f16061bd46df8ab312ba292c3a287410bae1af4571867315cd283e1cb8ad304562bec6a884291b422c2c493891516062c3c5078ae30ce636426a3c38911ce1e745618023003a366c69b833508520bec6a38ad3072e2b7c49b8921126a12345798b0f16060d646df81e3156608dc4ae87cd141a36126a3c79d004600746da87cf15c6351c57d4d4f94c22ad45064d0f820a035400080cb1a1d353637586929a1f354456b8d0f0382368a687c01f003a044c4c5895d1566343c56f8921161e379c6df4d0f803a007c089898f12aa27d44c5895d1566366c21484851b7e2c3c48a845d16160ffc56d4a29918a201a4a9c1510d59041657580010196041408189530cca197c3338af315ce2b8c6878adf071a28a46f38ad69a1f008c00f892b126a343a514c9530cca2bcc32f8ae70cce2b8c6a68b0f071a0e5c56b8ad31a9e28a457d4d4d8046007c48a891d1a1f2c2c58186bd0bae2b1e6ef85f89453283c58189271b05283e011801d0bae1ea46b449538046007c5078adf126e24ac49a8af316162c0c5638ae70d7a17e45148953149a35fc3a04ac7941e2b7c1c48023003a34ac31686e911ce135c3ce8ac715c6175c28f87451bb62842563c7cd0fb22b4c1c88d8915ad283e5648ac3071a0e5c56b8ad31b3634dc113862d0c56170c0d780868a3b12ac283410595d600040658023003e0074082851d0cca197c33388e315e62b9c5718ac715be24ac49a8b0b141e2c0a563c4290046007c00e81c1022626344a98a290bf21af45858915161e10c421b8adb1b4a2b5a28ec10515d600040658ac715be24ac5858d8f126a2c0c4908b0f12562c2c49b8af315922b0c011801d1a5618b437484d70b86343c57185d70a3a2834508895d12aa2acc527873f0d5e1ad43018aef09561c7c28380871aca2b5c1198d4c9acb2b0c00d843d11fe2b6c4248cf119ea2bfa687cd2b0c5a170c26b86e909f6343c57d4ac795d600040658023003e00745638b0f123e24545798b0b0382044c4c6898f12a625545148a4f1aca34ac57386bd0bf13596374871d0e821ad45774ac7820a10a406584371b362b5a317c86111fd041657580010196008c00f801d020a2b7c49b892b124224d45798b0b161e2c0c317865f0cce2b9c5718a0f8d7a175c2fc8a2912a6283c526851d1aca1cfa52cc6e90c6118be011801f003a296457185d7158e2b9c35e85f91452254c5078a4d0a3a1cfc26b86e90c5d2b1e2eb8023003a34ac31686e909ae14743088a0c94b3363c6958d390dd2170c4818ab3157225744aa89b313aa2b1c52c8ad6820b2bac00080cb0046007c00e81050cca197c3338af315ce2b8c0e08113131a263c4c8895312aa255c5148a4f142617e435e8b0b124e2c0c2eb87450a3a35963748d64820b0004011801f003a0414587891f123a2bcc58181c10226263c4c8895512ae27d4509848906262b4c6b38db50f3a3616571894d8bae148a082caeb0002032c0828ae7129a2bcc4948d8391a22c2a6bdc3a711cd253600f801d0382044c4a6898a820b2bac00080cb020a34aa6b6c98b0c2325745598902820b1ba400f801d12062acc4ae898b1b1a044a000c1050c2200026a5c15107ed00060008d549377)) (q (ReplayFast.packedGroup 6 0x10a403a805f086e10c45b38b6b067a0fc40aa80a90c553a7e4248ecd1cc93a6e26b86129d2f2aec4558e5595122a1a70cc7a91bbb18f427185d70a351d4619d88c681131d440444cf188622402589c84f09c62a5e6b488fe931303541c68e6d086e25d673c836c8a2b0db4682836a88eb25d403940898c662dfc04a809300be018c3578b830dc61b9472a8ddd19e2048c33086750cee0e245bd8b73172e1bac0448b9f1c32237454b8a99149e3b7a044c677172e19845bd86eb0cea2dcc08086330d5e11d40448b930f7e3aac75940898d5e18cc37585151b7e065447f82e9108a2c4c0448e9f0f3a237454a8a9315522ad451d8a2d0d221a4c30985a9013e01cc4bb8a7b125e26245b78d8501bd145655c8ab315322ad45188a971496184c46e85150e7d33c65c186330d5e2d7c7578b970ce6197c5b98b7b122a249c5cf86eb00ee01845668b171726175c39f8a4f149a294c54c8aa914aa28c451d8abd1cda184c34888ff1cca2d9c2718545108a2e3c5c5875b1d36231c4068cf11d2d3b9e3e288dc9bbb032c6ee8b9f1dce11d637786331626022435781010cc219d433b8b7b16e62e5c30b8a2f145a28d45548ab514aa28ec5258a93157a1a4c75987410e7e36fc47f8b9302be06242d2884505d23a7c039879d12ee237453d8475134e070a773cddd173e1bbc065863300ea2c5c3578b5f1dce2dec07e8617145a28d455a8a5514962af404b80951b7e1d0421481c116de10741d0849e9dcf197c771ceaf172d39ee6f187409bbb18cc3578ee30cba198432f8b7316be2e5c73d8e19122e246c46e8b9316de2a5c2eb81c11bb93b960e087411d57376c46e4e7b9d5639ea70cc7bf1c313b8e5bd86eb12362dbc5bd80cb0c66185c5168ab5149618cc48b873f0e822e4c0e085d716be19d45b94edf9d66386276cca5514a53b4e03a8b17018a02fc07b4ec1802a05447194eb7866e231a72dc56719d20fb4356495d8d5e1ba474e8e5b16f63adc7608b931da62e5c76c8b6f12ba2d9c7708b5f0e92243c5c18d9b0c823b7c735c0cb1cd6292a4aeced91d3a3b4c5cb8ec11726396c5bd86e90d5e1d245c1895d0c823b845af495d96de3b7c525895d145a3b847368b5e9dc3025404983bd0cee3b0a76fc09501261cfc3a085d703822dcc5af8673077a3b0a76ec1c11cda3b6e76a87409db33adc7698921172d3b4e7698ec49daf032c30b4ec19da62e6c75b891d1d813b566b28a4a9da7396c74e807900ea1b4436d872a9da3213c47f4ecf80ea2c5c08c80a301ed3b364518ecb95663b2655a8a809d8f0cdc1f84ec591922e6a761c0c502593b064648b969cb7396c75bceb71d7f2e6c4678b869d7b39944278b8f19ea2e2a75dc8e7075624f275cc3b102553ade74e807900ea1b4436d872e9d6b211c3ba4eb38bae194c39f4eb1819635aa72dc05f00c61c5c38e86e51d5e396a4acc95914a53abe4658b869d5b02fc1af4eab812a024c1c4838f07362d9c5af80ed0cc204aa6dcc0ed1b713aa606283c69d4f07045af4ea59cee231a751c80107ed3a865b58b67067a0fc274fc099012e23cc4614e9d9d322dda4aaca6512aa2ae447f4e9b80ee018400b8761101a231c19e82a09d33234c5c34e97867e0a8274ac09901263a4e27d87cd0cce1502748c66711cd3a3e3268e8d83821d02745c2150eed3a263248e878bae1cfa742c4371b963612741cab913ab2a644ea4e81957239fe54c8a649cfb1d6c4024e7b92362dba4acce4312b22a2a73cca3514aa276273bc013002a1d9273ac4b3095e14f2739c099012601e458b8063159a1434269853c9a2f2c5c566875d1a2d376e6ed8a969ce30c4c1284e6f877a04b2736c0d50c2d39ae4ae8a2d0c2d39a618988a49ccf07a44634e65909223fa731c6d10d45398621489029cbf0ebc1c1476d8eda2d7c71786771c7939761fc88f88edb39343b688cb1cb724545cb4e5984621e6a72bc2310f2d3956031805f1cb139260e08d468edb1db4031806100be395472b8e49107e23e472cc5fd0dc5395e03180610ea2395a72ac76d00c6018472a86cb1caf24b441f88f89cab2e3c5cf876d020218cc03c807700c6018402f8acd1706232c5cb892712562e4c41f8b6f109223e40e086af0bfa0324009801506760294151856b07ea1ab45b586e90e82378c70a4e49924e38f2719c56b0d5927ee2188d808edb38f43b68e32936f1d94463476d8eda2e0c3378e2e8edb0404726860f016201d458b805f11a62ddc1ab8353017e104c20e85fd02a603e43b68b6e92b72afc242895792b627ea3b6c1c111a62ddc3398b730eda18cc4db8b6312ae1ba437586a716fd26de04b80931c91255e3de8041072e044c4c5899112ba255c51689b70c2e093c06a820b1a6e2d9a729c4e31ca321643ba4e4f8dea23fa726c8cf1735392e0e08041072e044a724c8df04f5391e1d3833506b139162eb88a29c87175c4564e4190b21dda71fc39d11b91db63b68e3d91962e5a71dc6e90d4538e606a8e3788560db271ac095012601d458b80c506ba048c19d833501fd386e35784b90c15338e10a87789427338c1b6476d9c362d8c0fb876d11c6284c719cb7b1c63197c717c8d316ed284e31988d316ee19cc337867716e62e0c5af87bd0082233c5cd8e31016217f47198359083a2dbc1cb81c1022626444ab8a130a46175c7174e3380c6) (ReplayFast.packedGroup 6 0x2a3c46a45879442161a254c9ff09510bae4e382ea8583271416041e1935207824bec9ab03c1066e4d2819a92f3268c0cd49779342066a0b7c99f02dd02864be80a092df25fc050407392f201ca4b5c97700e501764b7805c92d325a402e494f92d60172002c94f0009252e4a580049a471d8c6914e038022380a682c0311a09333e0198cce9e4700f47914ea5815a3a92757c0111d5d384619f8e109e630cfc7984f5f878a3d7a6d3c3371b4d38263af8e089c171d7c705494d8ca62532692c03d1a490c6604783189a3b1d6c68e4317811e0c5a18dc08f0635070e04681c28167007c0594315811e0c520ffc02103fd038601880e081bf00c406f421f8066087a275c03509d513be01a84ee89db00d427644c1804613022ecc0910bb1347e3af8d1e808b00740224043803a010a05ac01f0169177604885dc8bb702442ed4047803a011a7ccc3b7141d3e4e04b8f928a3b00f428e44cd80561332700c02b1c01383e01c8e0e8be302642f8450d807a1432282c03d0a09142601e85088a1700f42854507807a141a268c02b09a1013e01b804e8be702642f945ef813217ba2f6c0990bd9032601380c8865b025c1964331812e0cc2199c0970665074604a81d083af02540eb404b806e012a0ecc09503b1013601b804c9a530ab469441d3812a074a68cc03d1a3103de01c80f681f300e407c40fd807203f207dc03901f508ee01d823a846b00ec11a40ff807203fa197c097065d075604a81d4847300ec11c423d807608f211bc03b046d134e01584d2899f00ac26744d580561352104c02904113d2604a8f489e0b162c7824e138056384a7cbc203040e0a8a7cac6471cd93e4e161832e9f230cf479d4f8f8aca202a7c6c5030f353e2e76589009f1315943ad887d10093e1e2b285c89f0b378c3a24a73951229ca7c1c04902593e063fe86aa9eff2a54537caa914dd3df60d483f09ef720bc418806a9ef30a5c1f7497192e201ca7bbc2c90545130e29085230946130a7bac2e905ce0daa7b9c6fb120525b602e8a4712d93dc637e86129edf1ad46224f6d8bae3b347274f6b8e8a2a1e5438a8914a1251e4a3800492930c5402e8949139528a651483ee9ed30b7c16e836a9ecf20446264f658b96135c2a04f6383da07ac1f74f619d9622927afc0490cfe04aa7aec6af0e813d6e06a8baa9eb335047364f578cfe239a7aac2c507dd086e10d87769ea7216447f4f51853e0fba7a7c4f30c4d3d3638e89129e97262c0884f4789ae3d1a7a4c19d02e2074a7a3c5cb0a7528c654c8a310c2d3b264518a619d9229827a2c7d91d21299655c884f0f3e29927a1c7d911cd3d062b184b69e7f2a9c5414f3d87ee0fbc0ba8cee907b01cc4b8895e907720ec034883c940b2a845024f3b84560dfa532ca9914ca1dda79cc7b71cd13cde21e83d49e6b33544808f3388622f82798c231070d37160338065107d25d606a89751e5511ae0d581af1a5511a6235808108d128b61c681c11cda12146e28a2c9e5f1c1c4814f2d9d9a335272bc75f1cad3cae06a86450c313ca677b89009e4f299454c8ab912013c96087810d03822f3c0208c329e4714142db85c511853c8617c82a29e3f1b8436f806a9e3b1bcc3a285a30c253c6e24a848d06fd3c660d7846c9e2f175c42387a91026228a78ac35d06b205fc0644f1387163c46215836a9e1f0e2c77dc2151df61dd26f0c03b1bc13c36013802b0c113c2e32f86069e132d4c0434f07835618c24b8caa112e13c16256856a9e0731cc3398c309e03009c0bf8dd89a1f2be46874eff922611344a04efd88ba0e1a77dcd0306d53afe18988ac94572a645154e9d867a231a52eca9914b902260448ebf0da23a7202fc33700bd3be655c898f9532263a77bceef15753bd640186ac94232a645084ef38cba334a778c0bf06b5276e4fe89da9ddf299c3ba4eed89ae032c3184ecf90060fda02fc07500be3af605681529d5f005428080f70c613a9e19a88c69d43345c6fc8b8a81132e1c7178b87011238f274ac6130eea38d65338a329b67358447f4b6b9caa27da529cb630fb21502044cebf0db62e0c5c3808916fe2574566806311ee23cc48a892712562e7c5c98b6f0dde294c5bd8d2b1d5e3bb431384d715662e2c74a8501099e18241d38ece95671e7c6fc8e811205294e71a8ebf0db62e0c5bf8915173e1bbc4958b6f124e2e4c47b80890132025404986af14a62dac55c8ab715662a645548ab5146228ec4f88693025e3a847438b731d4e135c30e8613019619045af812b024a23846d94ea781320254049853b0a8218043ec8b6306261224470812d1d4d3a1e31e8e8696d72dfc3778dbf1b1223fc2188b6716d60cf475e4a538dde294a71acebf0db62e0c5bf8915173e1bbc4958b6f124e2e4c47988f7170e02244ae86af07123bb45bd8e351dde2dcc31e85d70e7e294e5268a531552295451d8abd0d2636fc0978ea09ddf0e2404c8095012614ec2a086010fb204b45b1839716bd38d65c384d71c6a2e2c3cf884f12aa37e271ac38900c22b3458b807911ce1f343e7850516c6005c1cb82091c6a2d7a776ceaf0c4e239c3ce84d716fe1bbc03c806312062ae455d8a99151229945438df917163a5428087850f021f3c5b98569100a2d8c5c783131022390a775cdc111b93ba642288049dbf196446e4ea1885210dc2188ea09d5f))) (q (q (ReplayFast.packedGroup 6 0x185a841c85918f9420663f884918f9372e6e58900a0ff07ac1504d7f93a62adc1b68903019635fa83ecc2b08562fe283dd077046218c438d905ea0f319a427d862ca0ef08c4281905ea0eb022c0478252a0e737044f150718b4a1cfa837c75b100d41b64278c20937f04fc4df828aa0d7322c4248c88a0d3308c4248c24a0cf199c2a15065914a228c1848feaa0c71d8c14a8806a0c303545d0505f8022003401d505d8082148a82dc8210baa228a82cc05d14861b1282bc5bf1e09415682783d4a0a721a43c9505190923352827c9a1157d413663d884f18fd412e35d902ea0933a245dc50478bae195439f50458dd2032c695504380ba29e2277c4a309dd3a7e40885d71d3d41062eb8849114540fe5c48b4512e540f63e28c34a07701040e08110a073198481bc0ed0c5540d6109820f199940ce4b290318d6640be2e8873ea05b0c4c241502b81da0e02814c3131585409e10a8e40a04b32742eb8c38a0473b6439f502193c628f470b83d2a03f213c6f28e88a03b3b54743501ba036311c31b8c32a03718d431e8c2ca033350447f501792ae2afa80ac4e31d29404e21e836ca0232adc47f500f8b8a1412806c3131c85402e220843f12e540264628380858307f41fd830d05060b02673c13b19cd401e2eb8520a00b02440468744a00731e462d86eb18d52dfe5bf8011001a003c4f44ab586262ad27fecffd02790b0640e82c0a003070c4a789a69fff00d42d484ed000b00145054ffd9332332a7fccff91ff631a437e8c589ff71bbc37a8c569ff3321463386eb18ed3fde14888089feb1824255862c9fe71c9439380109fe316e42e185409fdf3f3c259862c9fdb2f143db8c249e7b0a7c79e4feb8baa173c4b94fe9818e106c1ad4fe781aa186a7f2cfe517820e745d14fe5872a0e4c5d04fe397e220645f64fe1990a1ad463b4fdf8346074a7eec2f905fa07d27edc22f0f353f667bd88049faf02142df8fd5901a2b141504fd38f763b927e8c5c30b7e12da7e7c03d007218b27e6cbb9176a3c5c5d44fcb835a03f27e4c5b90be13f1e3228e6c9f8b07043a14fc38b8614327dbcf331f6d3f06218843d17c13cce4818fb51e653efe651881919213ef67da8bf31cca2fc27ddc8470fd93ee60d481528edb1db45c34fb797f636145ef4b5796ae327440c8c8a9f6b10f44814fb38bae01042904ce397ba326c6718bf89f631ca42e3872f010206b444887850c593ebe2e388911f5b02043984fab8052009c1ae4fa98ec61cb619c88c68e531cb404187289f4f01fc03d87309f4b22c445b88049f471d844634fa1835a03e27cfce7906dd3e767ce8f9f0ca619645d84f9f9866195c5d44f9d99022eec32a8c3c9f37132c29d4b3f898e14ea595cb3f16553e4e0d680fe9c071d743c94df98f6e1f046464db78672231c0f483589b5b0d6c1b083390411013e049804e83f708340fd828706de07844eb4d6396b62f041c68ba096b70e5c1c58ba296af204c40f8c8896a731e432b8bb2969f31e435a8c6a96972ebc06a8be8967f2cfc62c864717612d1e58a86e50c052c5630481810c0525764ae86cf16292d0e0798380967f18fc32b8bac824f03140934b3b947e18fc5474b3793d21ad451f4b33895a132458f4b0d80260cec5864b2f8f2a1e6c29687e296573204631864117752c9e0338152964700f401d879a963f2014562884296370e241de83a717722fcc0e08db6962f1e7c5e94b158d361b4c562806a961b02fc580c35d06b62bc6168820895bb159c2af869b099e180a56ac67315a31f344734acd88560e2c2414acb8ace12da562c80505922032561c1c1072e122a55ac42b071608541b58dc709052aa63208e6c95471d0c54388ac95431d747014a998f4e358a548c79f1bf100665828018951f2bb45484a8995d22a3a53dcae11511295656c8a7a948f2c3452a4a3f95ea291a51dcb09147d28e65888a3a946b2c0451c4a2195ca28d250ecad11441286e57e8a1c93ff2be450d49fd95aa27fa4f7cadd13f927a657889ee93c3111c6d649c7959a27a2176cacb13c100de0128036805b2b14016401b8036271a043c2ed1f25013e012804e80970094025404d804a0132022c08b0089010e0458042808f022c0234045805e0112021c02f0085011e017804680230044043400f801e021a006c00d010d00665a7801895232cdc00c4a8f96660062544cb2b003129ee591801894ab2d5c00c4a47967e006251fcb53003128ee5ad801894732d2c00c4a35965e0062510cb1b003128765a3801894372d0c00c49ff963e00624fecb27003127be59d801893d32c5c00c49e1962a006203ec07d003101ee03d8018807b00f400c403b8076006201bc037003100b60168018938f2b0c00c407f80fe006201cc039003101764f7805c800b27bc00249c393de270a4b1c9ef12c501ce5238072938b291c50e496b94f625aa4a7ca7b129d235654888d492972a444a549ad952226b24c3ca91130d2606548898092c32a444b049bd9546286a4d7caa3137926ae55089ae930b2a844c244a9953212a2050ca99014126a65548a3a934b2aa44f04977956a25da4d1cab514710bae4fe82ea92fb27f44be419b93fa066a4d0c9fd13d126564fe899492f329544bc416f94aa05ba4b7ca5512dd267e52a8a3e92ff295451a45879512161a160ca890581078654481e091ab) (ReplayFast.packedGroup 6 0x3c348ca4025804a00ac1c48faa804b46d4570802b004e002c0048007005200944ea89f50bee2c12012c00b0012001c0128a3b0bef002c0048007119a4792012c02515b20dac1b680cb236a2b84015802700160024003802906ba0eec1de89fd143a085406a8afd151e34d47868ae51bf62ba42fb8929230517de020864f13f23b644fa8a11131e002c004800715ea070408988d1148e249c00c85d720ba17dc3a34025a36a2b840158027001600240038029004a2c165848b0506ba0d7c57a83bd07f2428c50e402595b20db406591b515c200ac013802500160024003802906be0fe424281b3024a28740e08af50016002400388c9119a443a582d1b515c200ac013800b0012001c014835d06be0eec1fc89fd09060c4c58251eb862647a62eb88aaa3cf0ad424151e59e1a2a228f1c6610c11478614e83f6a3bf43c402151dd8f02231a8edc2f5100d476617f846ea3af0a7422f83f6a3ab36ec24247058e0a137c30951d3909224028e8c19f01fd473e3e788e6a39b1bcc84a51cb9252291a8e4c10f13a20dba8e3cce11495471611a879aa38721744b84445888a03441b651c18da2182a8dfc6ef12061a4c214812f07e127ae4a789eaa37b12942a651bb93b60dba8dcc0dd0c2d46de670836ea36b00ac013802906ba12541af51b38c6219742834f2b89c63caa887d10f148d46c64658a3aa35f10741af51ad880e0fba8d5c6a3166d46a624481650905469e334862a9cbb203c72e43e187c20a828d2c30b1eea22928cfd19f14752a5e3828a96a3471bac743402b80160024003802b1476232c57c51a19572240a8cfc8c9148d46764668a3aa3372954218833d13dd46360d781a907e545e63c9879710ea08d2015c02b22f246328ccc0eb03a9465e189824aa32339547214b0592662c128c5c8df0eb100ae0158009000e002c8c58a47232246564688ae8a3270c4c56651918cde3c328c5c9290055461e2718eb495db18ec4c4402b8056009c5768609231946160968129033e0752576caed23193a266f88ed51d112bb6319867715d92c46416880495db2bb4003800b00124614523918b1622287457a9187066a002c004800715b226248c7c92b14f546368c68ae88b6f14fc2db8542a31b234c57c518b800e002400591852313245452351878dea24545885185919e2be28c1c8d1148d46060d98740a2ff21f47ea517d8b7e1aaa8bdc33713dd45e632f8f0ca2ef43bc2425175834607528b9c6f51f6d45c632d8606a2df0ef48b6c0c506b545ae0338065108145a630c91679c6a1de26a7cd4f0a41459610a80d509c61ec40208f2b146628dc6cc899513b60944088847706e1458e211842500d545860a486aa8bd717ac2a0515f895614328aec0d5177d456e1f882c707ed45661ff8ab485130b8c0ef8288a2af3b1c1fa82f71eed10d618987c111550b961b682e5086a25c28aace151d963ce28a9c3a71a6e0dfc051845b01f1454622e83ee898315dc260514f9706003c0068a3ea29b119407c50538eb6414a8a5c3a706fd16be01a85aea293197c31345af92ce16ba8a3ca611149451639288851225450e0d280f6a2831d743af8a348b5f16bc0cc8cca85cb0db4172836ea27f08ac1d782769a5b3fa46964fd5918a3f5289ec4cb21d144ee0078011007118be380862ea27321a43ca51378c5a170c28e51358cb2191463151338122022c2918b70a2631c0447f42af8dfa316a145c6db0d8e31d20eec1dd055e0a2a54bc85509be2a5a897c7b317a144b6088912b932a28da894c81f1159449e49b8b6ca24b14a4891c4ab099d254636386068e1325443845121896216f4282511f9cfe354288ec8ff1cca213c649511b9a6239b288cca230bb1445e72a88a2a22b024404788aaa22710fc888c8571201443e013802b15d21b6c306510d8db6181a885cc211de63062884c7c711cd441e1cb90a689df195427750b1867e42c2882c5d70caa411c81787450d864332881c30f115944063578e5ca1ff0e5c0e08488a1fb19a481b50fb9046229287cc20f0eed43de25690f58b16133a879c431214543c64b08968a1df255c52b50eda1b2146a2c1c5d50b06228a26dc4db0c2543ae0df816b0e8143a632e8602a1cf198430350e58da2181a871c58b0d5543862eb8bc69def21842708ef70c5d437e3ce88e6a1bb02447f550db8c3643666b28a0ca1af1f346f44ad18cfe2b4275cc0ed0cd63ae286ac80511e61a8a669c66719a5434e4d18a4aa1a310c448150cf8e8a40c4866c1b712e516de2db85eea1973ee435549a7934e1a8a864c341118d42fe35b90bea18f18f42eb8e8702ce1d12862c5d3102a228a861c33f21831d8c46350bf826a1a4a85ec6930af21a6285dc0410a3d269e0d486aa8387070c4b589a6a1731d142bf8740a16f08cc3cd50b589724172859c0cb021d42c6116837ea15f0f54856c9a513e513be020852109de148a803c035005e401c59650ab80861482220c441087e332a854c5cd09be1482853c431214b0ffc851c1c109093dbe35e8f6ea14305f4096509f8322027c09f509d801e27f284dc00f147540be360902ea133027430b509790b2325a84ac5cd0e89424e0588f0aa123197c33b8bac803f007c00e8001021d423e4628794a11b027c30b508b8cd640da6d4c7051b5142263828d690c5d41c637c9070a10f1f246f450858dea)) (q (ReplayFast.packedGroup 6 0x335a929c3a106b549462108cdca49f104c926c33707dd492e40887eca1eb332487a524997be304c8138c0aa48f2afc4ab8482a48b0e0c56c8380899b060426690ad802a0322566c42b159a42b41e95243853e202a91ec35d06b205fc91e5241866e0d6491fc40f082201aa91ec2d500d529fe0828a7ea4770d0c1a28a54a2230b7c88852398f9e359a91bc3bb077a012a91ac99f157948ce3229014a4631c7c0a686a6a45f197c301522d8b36060c035522b866e45b2914c4fb1a92421c3cc8e0301ce1d7c01d4ffd8d321a440c981631ff9489e40a85470fd948961148794a4472d9c007800d00222952910cef31a92487e0d680f6a43b0ce419d918ea43724042d9818f05c2332a90ccc2918223c445fb521586761d6c19c8b23066a0cdc7ea858f09621e4c3cd823500471f2c4214021804600843b75213817e031c0aa517da2fa1a9a907cb5f001e00440068a1ca3ef175435d91f0a36306fc35f8740a33706ac07c517ba2c60dac1b6821501aa2ed28b1ccf718b934b61888972800f001c6965155800e458a89dc007227541de0039076a0bf001c82f507b800e41ea79ec0071e7901f6003807c9f4f001c7d34fd9800e3f624aec00712b901ee003807a8073001c01c407f800e01fa01dc00700753f3e0038fce807b001c01e4b23800e2c8a7f7c0071fdd3c7e0038f1e9ef7001c7bd4f15800e3c526ecc0071bb1107e003841e99e7001c6794d15800e3452035c00700d533be0038cee99bb001c66e4feb830605dc1f947a793fe1e9c7f5867323613fae003803b007a23147f5879714361e9c31989ff144247d451d918f0cee19bc493892b122a2a3c50e8a3f003229ec51c84e30bae070437a8a911baa1d127f5c7a711be4802482c599099d1e9e00389ff120a1e9c407803d006e271c3018599099e466c6ec80191fd615048d880071f9e2a3c462892b122a24a43ec8a7b147228fc4fe91ff0dea45548bd519b920a444e06386069fd7001c4ff87a700fe22e42f789292361342e42390149677031c30549e98dfa23fa482c8f30f4f001c01c803d241e006448286af0db628fc6858a3b0f4e2cec8fb8a9d1db227a454786311a721ba47598a2093d3001c6858a3b241e00643d389050db628fc59d91f7153a3b645498d651abe01fc36f85ef0da227a44e38f1f05561abc01c803d006e00b4176801b0dd63eac75987410e7e28840d9818b241a466c50e81c1037a39b453d8feb14aa0cf448d89ef222628e28cdc6750249342e8c78d0b151d463e00392129a17001c48286e100f61b6c36f892b03aa29ec51f807f241e17bc36889e90d5e006401c803d006e1bac6858a21241a19cc2a087d913fa0c4c0928a1d038219043a08a5712ae43fc8cd89151471342e00389050da227a436d8a3f0dd61abc9078019118a00ec01e863d0bae3a1c5278a511a6239546f88a1b0f2e1e6c3ce87cf108a22ac4fe8313231d2416003920f0032231401c803d11f2107453d8d0b13d2480448a89291472485451f91ff233618c43778905151e2ae455e8d311db2486c510863d2432184a90dc673069a181a90cc007118a00ec01c803d006e138c2eb8a1b0e8a1e5c0d981c111be23840958a1ca413162c2b443e1858e0f82865c2cd065d1e9e00388c5007600f43ce87a72411342e003807b11f2342c4e3834d0c1648648b184250b16432a90cc007082a0f8c20b86ab0b1601aa90bc30304e94856003807b00fe24fc39892138cbe3f3a685c6a71a1648460ba8152a33710dc8cd520f93fe249c8d851f791ba232452391f7066a29ec1c78a549677001c59d520d83021b8c30085fd0a75482e16282a0a3ff001c8ff52098f2e286a903c17d03a548160bb8154a4071d6c3cd5191a32248068fa8a3aa3ff21144278b231435464648a9190a3f30d6c1af83bb041146460038039007634dc52a89c719ba10944168019106620d4407807b00fa00dc51c91f708de29ec197843723f246441ad835902e608246d38279125227bc3ce87cf0fb228fc50d8a21109e47f62eb8f2ca323001c212801913fe00f401b807f077a0eec50e89fd04120c4c3db835f018e134c49488e3147e17bc29d90ff144246444fb51f9800e47dc53d8a39007200ec69b8a5523f20d241de8a1d000e23cc49488e3147e3f3c3038a8f151247ee37a8635131147e6003882d106a01f4239832f138e337421289ff11e647ec06391f8a3f7001c01d89ff006e36b413c88df0c0e47e64698a88a3ef47d44958a3aa3eb232c4ff4b3b8c663f3c59d51f3874608228f8c6f50e7d47be2f3859ca3db0ea42238f90a3cb0ea41c251db81aa04328dac1a501f12be637e8e648dff1f2c6f6402b8dd6184a005c0d30015009609c842f0335002e37f861680130c340fe824a800f001c005800900562be401283a72361465607a8386a30708dc17e91da9b3b032c6ce5169841609da89fc6fd0c2d443e37e89029f571bac30b4f0d919e291a6fdc4e322d100ae0158faa9a6b1f3c89f4b098d462c162e3880495fb22043908912831f06340c7890295eb1e443184ae986fa18c2572c2f1065d2b86458891295b30bec11b49cd91c20dfa014caa713e5009657c800b0012001c01291b0804f26c44e64025804a00ac013802911c60d722fbc41306bd00968da8ae115b200ac013800b0012001c0148025085627bc1af8413148e) (q (ReplayFast.packedGroup 6 0x19148c38e350c354c162de84b10ad14c0e00b856305454c063e787949a7f1f4469f52ff81e60e1a97ec01501f14bee4438912a5a3069496852f982f2074297bc14907e94bd627b8626a5e7378c6df52f18ba612f428d52ef81e201ea135c05f04d6012a976c43d06e54bae071807aa5d3089c70352e783724372972c27d0fdd4b8e1128276a5c3199431352df8b8637824d1c85900e921966af89a3120623fc34882e90b5a219296ec58d0ad54b6e31a86eb0e7d4b660d58466a5af1ab4351817702a54b5603286e6a5a7303440f8c06a5a302a40a952cf871a10ac85252cd8f461e7c61d52cb80be003489d4f6f8eea1e943cf8bd68d733dbc62386b918d116d6105830304e516262da85890bdd4b26113837ea58f3d7c02481d502f204a2962c3af07ee07ac11b52c38c6a1e7c27184bf0bae43b46f852c180be003c008800d148d4afe29f85410b22134a95ec2f104f14aee0d58d18a573012413d52b7809209e295ac2fd20bd4ace07a862aa0bf017c82f51658c8a45928b9c47322e53f4e1cc8fd29c630e347184ee58cae3b925a1c3411685222e02f817300d522264448085111528b63208a2ca2cb0e2c8b24fd38cae3f4a81ac0332069490e4239262a2a70cf48a941c3811a070a599c4af166540fe57d903e9dcb0e6c77251cd8c7a4732825c649209542a631e90a89fff129c7ff4fd78b8e3f5a8c3c7a9230d3f6e3af8fdaa4071d8c921515190f6480a260c65b2219129625284c0a0ff0cf48a84e2f85ea41fa1f0c5bd1c5d07c60f883e0a417079490551438152450a8a0c75b22814ac602f800f001a004450d52af80be003c006801114f536f66de92aca36b02a48da52ad80be0034008800f16454aae5ec822b192d378602f8de0a0bf003c82f52a998a632bc03c8c64a54f0e84229837ea54b10f41b552a381620d6a5c3c4d70ef1017e02f8b86a543263c4da81111b3a093a23fc47f0e89389e0dc8e26a53f1bbc35a873e9abb357446e4ec98bae1ea44238ec9230d4a7637a8e64a5370cf422e837ea53318f46f852978dea4a5630d92939a8236fa948c33501da0e941c1528f866a3c545c5801324894a3600a8152a0831f0c820528b87fe464a944c0c524db0ee41ae51bb87660d6285ac0f91a6d42560f682349aef082c6bb5085a37629aa770ca11216a48ba71ec63f1f552e7e0f2820893d7104c47c440393d6100a41ec83d00852e6e33a8606972f03141af4b6f84460dfa53fc3b90cea03147c148678fb2150a04aca7f10cd017e02f8b9f119602545cb405f9c7a017c5b788cf17353b167408906973724ac5cd4e4d8f7a01041cb81c10626175c3a28a4f14a226d45088e5504a641743b58e4297270e9c56a4b838cee44225bbc7d31af50afe15c82bf091516162c285810e8d2d9e37c909496c708241ac4b5f8dde23fa044c335229501e631a908480c3078c104405f80be0cd403088c680ef208c4b2407587161e9410a877714d6276c6d7406394622ae202fce4d16ce018c5b184371d8a2e0c02f8abf12ae232c5cb892717260c4c87f8b5f11a63b845bb405f96ce022403a807700f23b145c1925f16fe3614374805e9f1721247c58f38a4bf1bbc6c24e2f8962141a031ce3d00c649b25bdc8fb16e7235c49f4063912a3b1423988fb127e38bc5b38ec51706495c5b985d700c62dec31e928916be19dc1e2925ea5131bd421b81c10c223b4e525874480c70224031922f0cbe3b4c78552578ce636d2771cce119f13b167629257172d3b4e76991230c593b167718ec4a50f1bf46f852858026054a941c0411ce14a060ca86169a5b0c2c696527f89c63644506527d9a6e11ba383c0d30e0e185a93dc3a91e7536a66b28d5f1b5149e621d819aa4af495c5c352778f86355602083971aa9017e03086a700be231a200c401090549d619b835ea4e721246784ee392523b8a938c5670d453a86150880c9d330c4c2454e738f361e4c12f87e29c6310dc67c4d17887210ec8e14b8f88fe390a5c5c35d01463c52529c1b70e81271e2598506912f12cc2864841901e225c47c83f9090501860308ee28edb05441fa409981721a0a04bca250bb5024e4ab902880c32e1c030808900c6210404b809324ca234c5bb860b0eda02fc3b18761138d024e03080990126018c339894514a639cc259853c94a7237c030409780c20224031875b0eda025c71748419c62018204bc67324ca182a030c0891d322ddc303809701123a645bb8603095e181c0308763017e271a030cb8717162e3c73b8061173e025648a8e4c80c301845c98847170e20443cf806301123a645bb8603095e133c04c8093012a233c7328b9b15722aec4958e7f1caa2dbc7508f3909ae294a030c0891d322ddc3038061012f02fc68b406180c6022474c8b770c0612bc26787d3123a249c3038099012e01dc0308079017e271c3b188411126230a937c72f0c5549b65c989271c9949ae0e08e7aa4af24a47264945895e134a04ac099012a01dc03a807900c61ba492b875916f62e0c313862b0dde25142598b7f0ad61a9c3b180a9138d49a63d48e44a4cf05443555265895e133a931c7a9246549862578904815702ac463525f812a024c03a92588887110c42b8906a4bb3594382525b84161e5a92cc12d0256028c07f52578132025437486f50eb22e0a92ac0c50c0d494e223925302e6) (ReplayFast.packedGroup 6 0x31e44658c80a8a3318ca27c8cb18b5513646788d11891512ea25944d17561904623544d8c6a18ec5d8544b98b2310c3268baca8930f7c47c54478fb651163af88c6a887232c6475441991a50fe4678caaa87b105c03551ffa3fe213c4249141143550ee464909aa8730044a1bd2c1286b233c4ff5433866e201c4178f7b25ef48fc97b5431834a02a407f542f8da63c2aa16ca6f14c5065e0db8741032e04429f2c00f27c917de19b85f6a85745f478286aaa85321b443792caa5c7080c97154278b2e4e72a12c6eb0c7e184aa11c87b122550864638339067600f2a0fc8c506b9507607886309abb1efc1cc83131ab9506e19d833927f550663309254a82f1984a0980c50c0e165c78f9155282b081c1b051df837e07048ef5413818a478a973d2e7091135763298d5d1c85339e09a8ce6a05b0e6481654119de635243938725259548a63e49228a81f1d7c3ae8a54a81b0d0419f87a6a81706a419e83f71efa0b1c15153b197b63ece5de8ca71f66320a97fc7270e4a4bfc11993b1118a0cfc9fd879aa76308cc1c393b10c4a3f6a97fc341001a08cc97f52f58cba4bd2a04cdc11dbd501e231846500215016305811b0c0550063a59400a8071f4427a8cc4a8031d2430153ff83e63dda9fec01109fa4eba9b3c88526cd4fee280803ca76346541c392ff27624ef49f98038a32b11948ca53e7838232129f1d3e327cd4fe63af879b10e621d400753dd8a06114422793dca7ef232c64853f59db21d129f9c5010f354fc61d493a0a7df111c1f853ed9a924fae07993bca7d34aec93d416b985618cc5ee8c910f3a1ba45ce8b0f177e235c62080411dbe2a6c54e8a9f0582264c76c89570e96321439786850382429477286870bea044c85c816b20b14f9e0d785c705fe4f96006801114714f8e2e381af05fe003a8f3d1e7061a094a9f0c0f30c614f7e2288de1066a0e8422792cb07054f7600793d2a7b721fc43e92caa7b321cc43a92ca935b26b44b44af58e4e03d457a53d78ace4c42972d2e507dd4f5619a83a31e754f4e2808503001a00f29e8c011001a003c54753cf866a4f361d193a0a7974d8c95687810c61038604e80e0a7930ff486e45558aaa17242c884b6a78f257c02353ab8cae1f049d5938890ef21e443b913aa78b4b2c079822d1e9e00e29e1c27904ee0b2c19753c19102244a9dfc33507464b229dec75f0eba00e278acf152777032403282089a8b0e740208d44a7732414305432d85960cb29dbc671264a181a9dac2332767118c1bf53b1910a221c96553af9fe618c29d6c4f70c514eae6dd88dca753117448953a790de0c9446153a59bca1d0a9d1c809100a07cc15051c390be470a9d0c22b07054e7e45f88b705ad4e7620d841900d54e6e785922f02fe166403553998d4e1a8c0a493978abe01aa7bcc4151ef14e563ec8673075e239a9c9c3a3066a48f29c8d391174e0e3c5d1539187360e545f0538f976e0e6c611538d98c62eec6398c27181e2fd4640842b0dd628b2152c2c705494e2e23192fa92ab21644aa8e40a7130c4c87f538784060d629c2c8cf18b5403e3ca900f0f2d4e0e21583d285370a6c007538187ea4dfe0d381548817102c204806aa6fb105c9bdc41500d54de62a38972a6ef0d64754835ea6eb111c1bf51e78576479a9b9c38b041a36ba9b8cab7134a3cda9b7c15500d6069c20a936d85260fba928c86d10de00325cdc0b917351ebe9288bd10f5e321a928c7a10f762f4a02fc05f24a148b602f922ca46f017c91b523d80be48f2920c05f2481001e02f8006a2ab017c8aa513b80be44ea83bc05f20ed41ee02f907a9e7b017c79e4fd980be3f62007c05f001d003602f800c8023017c0084ff380be3fca78fc05f1e3d3dee02f8f7a9a1f017c6874f0180be3c026ecc05f1bb1107e02f841e99e7017c6794d2580be349268ac05f1a29012e02f804a809b017c0264d1980be3462035c05f00d533be02f8cee99bb017c66e536b87ea0fbc902c1a724094da649a8c28a6cf13e43cc536598ea443c657536380be417c0068011001e00f43cc5361905a20229afc05f0da61b3c035535d8dd637c29adc0c526b305f430353578736191c46e53558ebe1d7451d535385a60d7a84dc05f0022426a784c05f0e421c8c78453518b32166c305534f995210dc612534d8c4a3f2a9a5cbeb042a31ea9a4c31304a226d44fa928aa68f10dc1b64f29909e1ea479453459d6a340c1b6523f80be48fa9a1c2d12683060c213533f85aa0b4c1b0533d81820ed46d6533b8eba1d7c4fe533980be3374403533780be01ac679855b0d45427602f801121394aee02f83830f2e4aec3ca4f3f9e7e228a99ac17725a14cce3159331814603da7bec1af1ef94cbe21b843d18523e64608532d918a1e5c701932b85fa08d2994d0ed0c314c9e303860b0cda133a992c05f0db21b740355321862643fc5de83bd0f6e120c1fc8b9916aa2c2c10a9321182248ac991c8d318a54c8670e848323520dac1fd89d71caa299c3bc87770b62214c86e8ccb115a20844b3531f8682004c69b83a701462c0298ec90726373a043bb4ec5909e3b146f953198d9e1aaa98bc437120d4c5662d86eb1dc94c4e02f800d00224642988c80b100a0be4150530f900a20243b1930d85ee0a82985ca6912fe18f437a8df0a6131bd45895307842a1ec43bc4e3589c6))))) (q (q (q (ReplayFast.packedGroup 6 0x31046548c671a16326aa84c4e32175540e19a8b8b070554066568c9f187a318c64b8d3b09c653f67408e50803f007c56753b1a76230faa77cca3102632a2a66cc19182a30848c38c24a33b4674544544d824a0ddc096543991a231528d0cc231a763082226c08508cd05ae35494bf02d650ac0a883df07d223e449d86a3234211242269439288224dca778fa6a8731c6ca1c51a1a89a05ac354942b02a224ec35183df11f20fa4a5f91a1299a11bc03e94ef895e231aa66c45f19b250e28d0c45908ba46843879438a343510446384af231e3e9a49dcf05095a01fa0b5d44d297e10a43ce893b11f250ac1fc94b102ea1234872815325a218cc29a88df015a43dc35186e9121e1d2c2368469010a0bec39886611ade0e0c1c4816b12062ae455f8dc112ae23746138c8121462eea0b5cc13194605ac656493ba89a52fc35494ef1276540c8d0847105f60bc4a7e94cd126e54043f183b30e964954303804d017e031c138807d040e132403554cda97e468423880850e6224e4a898f0aa34352fc227950f234224dca6651a1aa1e1ba4a5f842909721e74a8495150a6a17fca2083ab2a221f3ca3891a129055446a63949712062ae455d8a5d1caa5444a8cc1f72a2f0cd41ae5515a97e181ca89d4b1285554463b78c3519122f4463c90411915542622795092a0953d632d94f4aa1f52fca8894410756544c29a950eaa2754343038f05095a43dc03f87d90682028c9225511a8821f34a87d0f70d45543635294b10c0d542e1d08b00aa07540c49d5509889e1c6c32f9507801a50eea1d92c0aa0b1c6c008800d1f9d540e49a9440a9eb18ac31392cb01e613f401e493ba9de5134a5f86a908da11a417f82fb29fa24ec49e870d29ea19bc3038d3724aa02fc07c54f5810a3be4a7a87db2a0314d42638607017e01f2a7ac79b0eba50ac03e94b1015225449e785350fc53be629494fa92775134a5f94ef08da53f40428469085224ec499944092771ba439894f512763c2c3e987d50f8e02c428e862d019603b4a808ca1185232bc64c8bdb19062ef461f8d3b072e195477c8f24aa03233ca7fcc07183e32445e88c791766535ea6b90d0a9fb021478286a2a9f712ac28254f9815203e2a7bcca110b23262a7ac8df127553be48794ee9c6b30d45f68c89190e316c71a8bb2a9e7301c4658c0ea9e30ee41ad54efa89a50ac0d394b10d46162c25694ab099d533638794cca38b1f3c8e254ed801a0062a75c64918b15336008800d23ea426aa5bc21519d55136a268e13295a533499194b708da53a64959454a9cf0cd46e654b79c2652b466c94b7164f00440068b2709a5533670986ab26460204a6694550f9a3a94a72d21111f15156a2a94e391a6233464654b1814a52c2a70c62d0e61533626884d5002a2c9aa54c06700d2109aa48c52909561342354c6a9297e003ca6694a928560f7ca4894df91c236daa48d4a9292250aaa54c6a9297e52a400754dd987e328464c8c65194e2ef45fb8e3581aa38d2a6dc61f0a0952fe0d794bea9535334a5454d58626307aa69c44f127952a6a54808129a614d400994d4a9a7020400b8013099e019ca6954d99a76535e80b9106a9ab181ca58942aa9a7054ca1554c796ae531c64754d194121dbc6038c8b17da322463c8c35109247f2a67c8cf195d53363b194baa9970a640fa54c988be118400754a9a89a52a2a63cca11022329aa62cbd1190e32245f68d3b29873a0481354c1989a2f9460b8c49189e312c5e4884900e952fe0d386a6a97b240c4809477109e51e2a5dc2ff05ee201aa54c01709a6384ca568067295152e64949322a96f243c35254b5a7122e8aa56c1af034e1a92a54c01302a61aaaa49c46508c6003a354d4930d5252a4a5685350996020c042847108da181ca59c33f293e031c102806aa96305cc0a94cb9997230f4631863d190152be6af8d3aa95b020ca4980170026133c033815322f937d66338c9b1bea3102a54c6a92926020c00987210d4645f42ab815302e652a4a55c5350c0d52a600b84cea94f1e6c0f688c6a94b455447c534ba6962f3aa51c4531281528620f88f8a93f4e74a4ec3a106b1526e29a94998a52189aa2bccaf1942255464c46a9a926021404180170026134c709806702a61aa42369457292b24ac9915457a92602140418e130026005c269806702a61aa42369457091a23e2354c7210d51524e1a194931cce52528d0d1a11cfe233c7295497a90632baa4ad17d07be0d0c47083589ca7322462d8c871ca630d2a49d17d29230f7c47c9441a882510e4649442a91f0ed48b65097a12e327aa46cc8910b2321aa45d3f71959522610a8954a90f0eec9c35471987e51c4653548587760d62a41c8cf192152064678c8aa8ff085498e547d995e319437a8c82a8f7233ca2dd45b18b551e663d86f518b951de6548c610dea31faa32d46518cd51d664d8c2118f631745e98c93176a4a74a39d017271151c66578c651942320c64c946fa616461aa36cc611952325464e946728d7216474a5469995232544aa8c9c9f9b3f345db5467992a138c61d5465988232a46518c9b24862efaa26ce130d560f7c47c9323a89a4c8c6475463990a315431a8c66a8c3318c37a8c80a8bf192c646545d91f2103449f545b8dea31e2a2bd44d28ad516664588cb1949515ea218caaa8ab31244658c50a8a7) (ReplayFast.packedGroup 6 0xc02aadc2a7060254fe3c188c6aa7710ac60f4f8f9f1e213c4248c929f1f325442c8c9c86f70edc1ad416b86f605ac4a9c4af1d6d05aeab9816b0b2e55b4ab8837b224a134c26786d126be14cc3e682971f1e556c462876312a61a7ca9f495390120bfca9d85c712a601fa7c7c45f08c23e1c7c75563a292558c316557382d6165cab6837b09a6133c300935f0f9a0cdc20b8205136d55c63e984ceaadf0bdc17882d6aadb05acab5d44d28a955a614b880aaacf1f5c267553598be1bd463e4f8f9f1e54d2ab2cef31a92558e38d92caa1eb11bc0d790f4aac3231c1a283431f9d557e03e846e9f0f1c844408f86aabb1c743134417866e105aaadd4bb052e201c4058565112155660d592caaaaf2fc44098bf2aaab1a6c40295538b8e2242aa8ce4f1801553e6e39388aa9b0d641b0833b0191552e4638fa9067601ea8cec0150ace4672366c6cd00d5552619c833b1f9d54de626953718a955161788270aa6f34ec62555298302060c1af519f8106467aa85c3a32a2d527e60080d517494f8e6508c3f18ca32648c38ca6a7573af43564939866a527a488c33506bd24261cd93aa90d70e94a8b437b82d60dec43581af0d36438c4848cc90b8e0042484c37b02d621ac34d90e3035e24449af8f8f0d8e24242cb89390e6211b47d385c71012482ca9449398da206bc39095349223165c7008945002e3f5c008486b92120dec0b58597224a54dc29a85370a66244436386d30c021b449af84c710d6551449c944d27c6020c04081ab034e54ec831807b067602ba9f1c46926be11c417f90632a160f0c24992589273552449c87d90f9a552c17f953b08da3e3c2b293e307562b6435692d10705552e7c394d327be11b2aa4d0c328753e3e14a800f0ec63e3aaa2c6d10fa65102a85d54508e1524619a950aa87706ac0d3807b068202ba435c16b06f654dc48884c726be1b4430085330a6e14d44848597224a21aca48845708aa50ec4409531801e54d2a48d35f0da25244a9887d9121a4d7c36986c720c62384aa48b0d00f555260ea8467025a5516a5d90e300fa03f4462869f015d54c636886c712815246232846328762204a499534a8773e1c83195349223384ca1d8e0090d705ac1bd859710d6332426986d1123a5102484c37b02d6165c8928909035e1a6c38d90e300224b2c2698d39099d24260b58597224a242429a86269213165c26a85fb0c4d0dee0b5859712121b1c30089112a6206bca48837b0e620214236847107561234aa284c727c60d6aaa2d2651d4d0deea489531035e05ac488890926be1b442fd86010d8e165c892871b1bc218b496582ff06f6534c2349545098e48741db9547a73a0d6aaa2d12524ca1e6c3ef83c12a87081c9ce836086f705ac2cb9125121217eca48862d12221f4c49a9265118e0dec2345531922205ac484935f0da21804363859708521e74a489543098e1f4c3ec87cd127a0edc9ce8b0d06c20d6c10283352a61550e0b595378b2e43dca1d84cea92305ac484944d8da25102a1dc0152339467e04284709223243c48850b598222fdc6148c99194e2ad45ed491182d6244400a84ad2339244648490f502d61b442fd86010da61b1c2cb84cf0a6e14a43138911233e51043e6892108ce0754a2693e3118e1d9473b81ef21694f8e19f834100fd467e87a8f05001a467635486aca1eb020c0d38f050d5924460b589090da21b4c36380850102115478286ad02a63a943e687c9128124260b585971c265244700894509aa005429a86a926461b2c35681af121e51544848731010a24ac23649098c5a231c1bd892b08d11aa60bb81a702a5105e91f835e82d743d420b9543122252fc87a919d287654b40b586a90f3a24242638f0d9e1a27fa484d4bf2a5a1ba421490f72a6e1aac42285c727c60fac008880b1442467c3ad92b112122ae473f8d51231e4f42aa1c90f233950ee87a816b0d520bfc17b94bb287654dc46281510abe54fe91f83f4a33b52fc87a816b0d5249c467e86a700fa27fc03f83df11f2233c9604911a1ea05ac3548e13295a499c351943b2a6e24442e3801109a201fc8ce953b8fa61f34448553790120fac355543b85fe332403e519f801a467a6ddcdbb205943d60b586a92a6e52fca9d90f511f254f4246890f08d943d6a9d86a902d654dca5f953d28760054006917d0b8e52c4a5590f4a87754ec354816b2a6e52fca9f846d2a8614d4263950500fe3e9c49b943aaa8743dc355815300ce0194aa0d265262154fea9d86a902d652fc66d80112a6b0034a1b50f5a1ea54d4267553d8d461a9c87b94b1295554ee354816b2a6e0bfc8718cc921ea01f429a8d2eaa732fb41ca8bb2aa6f384ca5690e32a661a8c7eb85c7128a54d6034930eaa67384c59386aaa1c70bfc7fb930e882f23e41ef8415082e438c035553194aa28e451a801913fa286ca5b952f9d0234eaa96c00d0b7e499aa95ccfd12761a8aa94d39d1d5b0cec7564007866a0e840038358aa1330e45ea8c9318be54245db552799422fdc64c902717b5549631886270cd6450a924cc0924922f0a6c3c3ab066a361aa91c5f30b91548644792acaa23544462a551f9812213c606551da9621a928b1cbe722c62f2aa8dcc7f18f631f45f594b7179d54569ce835eaa270f546075511988218dc633550f98aa30b46278c431896138c7944d0b9946)) (q (ReplayFast.packedGroup 6 0x54cc4fe807d00f629ec50d80191b3645649115611984210ac5f7560f980e53ae4698bfea037406c61794eb188526b64d68c64ac1b0d7c1ac83bd0191582e35589a71d79350e1898215071610ac78989d713b227546cc8a6712fe27d41288e1d21fe01146a1877712be214c4b852f3990232e463192f323e158266408c3d195a32e463194611b7e35046f85607909e33c2789c2151e255576aae8f4d0b8a141ab02c0e92595580e80b8cf0ac031c34351540da81a231aac5d0d120da23faa93d5271d02562aabfcc7b180a55fc60e55ff9816328463e8c2317aa441c5db558fab1e44d43238c2eabfb2ff42188c14abf719c492a55f9920657d6afa957cabef417c9658384abeb2164af655b3902622928ddd39d23753ef67de95b318153bae7758ab8abe702a401c55ef942a2a2a83ed07d1825540660795ef2a0157c66088c050d7a2ffaaf7c431184d57b66048431184157960d695e4abd710dc5fd5461a8c232b2af4c1a50c61579e7278c04abcb069435255e3abaa23faad9ce6518195546ad98cf12aa23012584c56516110c7e148831f05ad2c162b28b04abc310c4aefcc050dea3002836d06d1849575e19a83a306b1571eae787132b8e1a9aae7c5650e1e1a8aae0c6a70d561c8478250ed8bae138c8769298ab7b31ec6a88c32ab5b31747368bb487a3301460e8beb08560f4215cc8ab0572228aad2cbcb18c23a6460c559798022f9c60c842b22c556465f18df117dd53e66258c43188e4a6461654e398fa33ac63d54d5a00a2e024d6cc590d7a310a0ffc9ad03fd4dc6612842b17e54946ac88be4964f53545e84a2da9c631423a7d4412af61d3c4d380831e0a157ca52474fa88255ec5938a2d0e9e23e4a9e874b12a256bc2af9154a277565c9fb4aed8ec654ca3a7cb27145a575ca20957b24a205ac26984d11c2653e403385350a6e1a8c35595af0fba3af496886e90e1e1c34498913b0e9e0494ad68cad18c631445fa8c2715da2eea516cb27288255ec928816b26e21f6c29a85370a5228b4add88f8aa67028c01c4a2daaf6134c70980670d461aacad78ebd25a21ba4ae787210e3a54cc44195a511f2246c1fc81d5024a56b46078c8118c62fd46138bbb085628b2ad6d4e311963122ac8c42b182d4dc659394412af649440b58f8929f257043f1953d0a6a14a4ad695bd0e612c9ea20957b02d65624593870f1e0a1aacad795df09a656440339370abbf1d2cacd559189a6134403385350a6e1f4475e815325a2004cac889310e9e0494aeec3c716012c9ea20957b2b12494459387db0a6a566c2698e1300ce1aac9b8cea502a52c9ea20957b2b121ba4928816b164e515447c94e128560fe40ba8535025e24fc75e87e324f6522caad94f326e23ef2aadcbed288f232c5fa4b27a88255ecac4925102d61c8438e8f050d5656bc59388f921ca05d429a868312163af4abc84cf0fc6511c463822900d20a9c1dc830104ca507a593cef909a61344593806700d21f4448d88871d7a0ccc7ed955aabb7201417c880aabb3301c66a8becabaf55dc38895830d461a9c29a85331c261d640ce953cabab574c4278bf31f6a3032ae9cc091f6a2fbaae8c00f2869573e70084d31c26019c03486ab134e4b447dc80130c5a3ebc39888092b9b021415055cb91063fdaae4c20103e9571e04088912b4d56a635185650c0e54f4ad495c581022242ae1c14d00f557063e88f890eb653e487b84cf2b06201498c806710fe06a4abc55bdab7a508aadfd06300d556f63ad8f890e46242c8a8880705ea4ab2ad6c75b1f12189c6a4871f25964f6c403879b052238baa7cc75b1f1238042698e1300d2202c4d3829b262144ee89d822706fe0e1c1d694f8ab2b221c114879aab27081c1ac55758e1a189aab3c8cf17d9099e1ad826706bd5386aba942b2b32181a928c16b2b2a5104abd891729c2559c3eb80670b16560c35595af134e23e449786e9025e3ee40548ebd07f24944ac9880904fa522ca7983d79f823ccc82783d6a9c35654ad685290a6a5104abd891711f222c449694e12b77132c8aa55b997f610dc5ef54e1aaf6134c709806700d21a8c35589a727463ee4054808529c156de82783d2ab6b18b40518fceab4f050c0a695a700d556ce6158c191c9e3072ad8c62d118e03cc3b18038ab5f1a8cacc86aaab5b43dc3f088691cf956ae7178386ab531a9ca9e888b014a569e831807aab4b384ca9988090d560bd49688386ab47317c63e957d1b7d56861c0837f007208b4965559f887a2f92acad4412af65624aca85352b36134c70986ab00ce3ee43e48ea4ab3b405c879559ba8564394accc1a92961565e4659584ab2b5104abd95890dd255b40b5879d21ee133c26886ab00ce23e4497812f1f724b441fc80a5015a439431995932b2a1f2c7525595961a0e24a458fb715722adc6e089a511ba303c79b8bf4ab2756443f083a32a16096c1c25591918e1e0c1c3558f975a190c5d4513b801a44ec82f8386ab1b304421e8bf6a3a304b458691d10251562e6088c9919422fdc42c8cd4ab131a8caba8e12ab0f1a943ac819d2a19370e32d8dc2ab0b301c2188c1eab0743dc26785970d4556066088431185155fe42c8cf0aafb302c2188c22aaf71b447005579801a054aabbc6c71c0155d6351953d2ae7020c782556d922e510245fc76503e6003c0f78879117e) (ReplayFast.packedGroup 6 0x2c1645f8d0907c61a74374859702d61e745828cf30dae1b2c3688e6f1f5a005c25784d50a1e14d429b87d90f9a55546d382a9125645d4198915511c2231c16b834f066a04b4a2594752c9e58dc6548b9d16b2319c6158bdd1826350c5fc4b05a6463fd47d683e30b2e449445f8d090c024d7c7378017095e55c43e78b052cc2585c8e24b059fea0f8c9af8e6f1a1212bc45f816b19d22c1416382c30e62068cb40d67d127959fe31e8e4cacfb238424f55719fea0f8c9af8e6f098e22fc3ce8faf2ae259eea389679919e594c6434e6f87c61a740b58e6eaae30f8c34d8cc910120a5c2684ff587c61b1c9914e6f89a253948ad83451f4d22fe68483e30b2e1f4c3ea957109aa013c00a85fb0da61804363891d117e1c7c7fa9617126a03dc8ba8e6e917f0f8c68485970fa6135436386d126be1804ab880150faa1f1c34e816b0f3a22fcb3b96171f26492649a9248acef0cdc8ad567597fa2f1c61b8be31e263052b39c2f905ea1e6a684d67128a9105620a8d08ace351341f1566f9db23a1a45fc8bf07c61a6c2578fa4a9cb0d0c14983f687c722fc00a84ad095e0f8ca72566d8fbe366c8e2566b8cee4952b34c1532962484403291f8ac7719bcb1d43e391f21aac4d388c707c64842b33c3b706b1599638d871f0021598e38f95638cbe558ab30c5c7111d5336a668c22a9cb4c8ca7288df2cc14926a4b8d9b2491598645f84ad095e2c24a70895392a622fab1dc8bd0eb1539645f84ad002a58eca2086ab134e5392a9dd53b180d57e6afc88feacbf138c31b8e94a6f723e4264937aacbb56543f1565ba47e0fbab2cc9032a2239949a7565797ea10dc6135655983e36145f64cbd997a0e3c1c98bc4aa23308c6c28bf09613269c58495db0021342ea888d0a9d2f3a5c47f565398b630d46488e53261631e2b28d30b1aa1593e63e8c8526962552b26cfcf1f4d592e1f6880a9d9f23143508ece9ea30d0c7a84e0186863802110c221060159267c788feac8f1a8c353858b029201aab22cbf1086e308ab21c14f07ed58f61a288c69ec339944248f60ac03170c2e3879a91cb0d0c3af88e5045e003aa90c41511f154261a194dca8eb326c64a936d28e94c2661c8c9d261231f2a6ec07d00fe01eca9054cb994e2124657534fa69e2fca9b6cc21086e2fba7aaca6f0fdd3a6664e8c231d322f52700c29f07ed22fe268816b066e380445f85970c024d7c91f8f55082d22feb1e88df09a238044f583370c0e02fcb008e010c0e02fc92a94dd09a258f44f5833702d64db487b84cf2b064c6445f94cb2a123e9aa65c71b0a0e532c8a1862caa1358f425c84d11c0227aca6e925502d6181c9b695830dd243dc45f92032c861f5405f879d2a4e366ca4b8eb703d23e64a6296132a12233c5ed8c9929122fdaa84cc3918fa2edc32a8c39192649fca8454c597da307c21b94c4ac871f7c1dd8203141e24f245fc6e9134e181c05f925513d60cdcaae8721118e532c78689eb240622fc71a536d817e031c9b654dd89a23804b1e89eb066e19bc4a880bf29ba5806a228f0ca9bb3804b1e866f12a202fc063816b2bf613444f5936d21ee560cb0086e92a4e366c78689eb240624cc71ad4dd1c6a52029b6c337099648fc035936d1e19590619b8407291d58fe60f8819184558f6268963b93d65102700ce0109a227ac991563983ee1dbab09cc5d1796306462f89a317cd57966258bc9182e31344d18be4aaf7175c2719328a997366c1d395e52b412396a65800e8e9f2014aed889089a31d3c472957b11be23e48aa858b09a256bc87244d191ca55ec3a788f9084a45542c5960b11c213443ec88c72b5e584ca0f5637a982234cb1ad585298958ce648961b91a63152472c74f264623943e6961aac6341046445527abca03e2472c74f26462394a934fad810a3eb2472c7d32ae21f5449a859700d243dca54962d0bfe23946d65249a4925544ad18fb710b251e2a93c74f2646549cb0d562f85422022b0dd0f72c36133ab16d5af0c0d38d64678e34ab53233c63c5527aa4e4c8c265874f0fb20edc9ce8b0d2b5218049af8361040a3c32ad4d3230a6a181cad49624aa4f14cca93893cac4332646478ca717b630a45fb95cf909e01d2ad4d323099614d430380c700d602fc29495270a6656a4ae78fa92b69573e7d38faf20c555deb108caeaa4f1d3c99195772a4e1f3487b95ceac5708cc1bf55cf8cde56bc4a855278e9e24cc3a793230cde2544abb95272b8f43dcad755278e9e4c8c3378951017e55dc26585332b8e5892924cab92a4e39fc92488cf2c55571eae395cf1f5201f4a98562b97da10f4a625629a8ce3182b13cc13193632a45ee8c2b156a2fe2b12d5af28563c14b11c083296117b62f680830b725432b10cc13193632a45ee8c2b22b22fe2299c74f2c4214cc3e690f7099e1344b0dc5972c35588648a874e8a671d3c4908532ac3756bc46f86068a6705ac3a79323123a14cc87b84cf0fbe019c2cb94a90776582cad7835a8a67247c29a87d90a6630446478c831932329c5ed8c292c361804b0b8bf71e26587e215838b13aa27d4990561ba9c2181c7d480bf148d14ce3ec8f870a661804b0b961b2c3b233c643561ba902233cb0ccbd1183e45645f65617866a0e9ca8b9615918e584e0f48b009f0f233c60345338fb214cc294853529c2181c7c38fa9017e))) (q (q (ReplayFast.packedGroup 6 0x159c56252f78abe480a516c33725ee01aa3f0c40f06520a5c10382d68bd322dc2f48bd9192e1f8409394412d9e327c42c96e3181e28b447f8abf12ae5154368892f11f2180c613963707f219d46408bbb072e43ca516ca2d0da258dc8749460adc75104a2a96d98da227aab5fca252d7d5b3ea2081270fc25b3cb6c94548d9305441a286c91b2e0fdc38f829d00193cf63b183431e795b861a286c8adbf21842748774adbb405c86856db88b6116484d56bf9996176c0dc87428bd35afc2f4882d288117a63f096bf28aa17a4a2096d98da25292b6bd35f273159b63b085672cd952ae9af85dd018e52aab6ac337247e5b122f4c82f0abe17a426586cf0b395b4e046808f09114276006909cada3168c3ba56cf905a157c2f486d50b395b362f4859ca87b5b147bc943cad97288c2ed56c587e20fbc0a496c4a1fb1ba460e8be1174e1bd487e8c18ad93032c08655a187420cd427b84f327be2d0cad04acb8ec22b2ab63c21310c61ddab62c29700d55b0e01a80330ef15b062af859c88030c3420056378cda58da5cfc2c5173d5afe3f0944328aa232c497892d0da252345e88c1f18f222dc1cc812711f227acb4b83f9180e2eccace8cf0ad7b06740b881d0ad7722dc26856b98cb6180ab5bc0cb02215ad607984f300795ace64a8e4119395ac69ef8380ad5f0e641cd8ba0ad5b216461156ab9812216460556a9817e182ab53ca9515365a965378e550fda5a8e64e8c7d204a228ab50d34911455a7e7408e8aa05b2fcc5e0902d17c15a766068cd517e55a6e5398abaad3357e4678957f0dea3062b4bc675197d5a560728038ad2718cc31c8cbf16555a4606083608a5b18c4296862aace305dc35650ab92c242aa50dc7511435177606396708afb0414513851f0a4215f42ee568f8d8e57ea88bc5d7222d5a3648188ff269e213c9b6568b9f1e2402b44c40905920fba9f7c33d27dd595eb2b8cacad0f4d7c3535685842a0dc2ab8d57119b15a0e61f84e318c95a061f485610d5959fe22d8459001d54d66af861128f234eca9a567b86860fdc180814f001d1db61a2876cacef10a4480474f8ace12dc40285c50e9d59c69af860a92a70cdc0a8895319f959b627984b6acc71a9c35181490ab601aa91dcca11d6a329a364c15119fa456c1f886ad26be1b240c1858d0dcd426e006909a8d9b0cf491d46c98d921b32b2dc3e10c61593e2b2886d100958de3638602ac63180c30580c50d0557968ad935e863325c44e48318aae3158403f52d58ac20042684c06925a9254e356858d247e251676383f505ee0a8a1f1cc971ca2327a0b5c3b71601049e1f1859709a234243e684cf002a449409388bf22921b1c36886010da617ec3e7804f21ee1f1c0b584b90f3a1ab44a992d102a6067409289452846244ca6388e1124221143c383851cde55c46418bdb191e30fc6328bbd185218f42eb8f392bde4172ab8c8cf17a230d46038c79183e2fb42eb928b16d63afa4a2c4d11a121f341f18597117e1b4c87b81270d5a254c96884cf002a054c0ce80810106499400b91250d8e1b449af87c702d6251467482c705865a02aaad45b192125163e387cf0f9a223cb3645298da2515226ac011029e1ab2269cc41190a47a465444d1aaaa55c448a95552ae224ac09384d107c6165c26a84d30fb214a470986ad0dae00544a2816b0f3a58c4968815301061d3c6cd963511a6579462a5635ac6a3242b18c4d107c6165c4a28eb6aae31344a2a555589a24c8aaa1cfc120f953965e58c5d1d162f9a9a4cc470bae30b2570d23f066e5832299cbc9042a2f92268c12707c605ac369860126be59c42688ae1122623849a48533002a12b43568153010602044468ce9058e0b141b05249840e0d72268d671024e0f8c2cb912522921b1c92486d10da61e749a484d1002a12b425784c70d5a054c041874f2cf54d261f1859726be18040b594d0a49359c409383e30b2e44948a487d30faa43dc36386d126be1804369816b0f3a1ab49a494d125a24922a68c417066e0b14b2d5349ace21f4c87b83e30b2e49947d24d439a8625027fac819183d282601e80390c5122fe3e684d48a531f4c26a4415858e202a093cd0907c61a7434d86e90b2e05ac3ce88bf024e1c7438d871f14123fd429a85290fb21f34316894525961d3c20a93231256231c19a8b052c6e3e4a20ad323082a33ca7faca0907c6165c26a4f9399362f746518c2b17f2304ca5b8d031e252c165eb8c9517e60854a344a09824e1c7438683e30d3a05ac2fd935f1412131c268915b29ca0d14b264a0987c61b449af86011a12049c38e870d117e1a7434d86e90b2e05ac25c879d224a4994b3195db298e2c143e7967311c224f46a19617273a0d840fb8f93119e1dbc657958d14113e4e6488c0717da10f4a684e6fa902329a71acbd1186a58c463c4d4388160fca582c7df11c2550c49e41279a122c1448a9323160a1c8477c87231a12247c45f83e30dd2165c3ce85fb0da6180409387cd0f9e133c932804f002a0044463888712421e6c85b917504163e4c09283371a86233c6418c3f17b631946538c292cfe2ef26a1cc0717a2323c61a8c8b183e2fb45d98b5b00824d22093c8bf160a0f8c9af86010da617ec68487230e4205ac48f869d0d361ba4b3b8533002a131c00887df2b960eec103950b12423e4c8ba81271c69) (ReplayFast.packedGroup 6 0x14544d0c91b2881145601392011426303c3ce8ca52b4e309ca2089192f0232046468c9f1022325c42387db172a2d44583956b0d4e1a8c09785451f7629c453b8a6f13aa39fc4d08a83114622942e794992eca318c5fa8eb509ce0f5423c8514af0310a44894a6d94da2a02ad3d4412b4e5152bbfc9df07a95df66048c0d1816211cbbd4a13a882009c48c8a12aef730345e18e6917f55de62e0856aaeef3254bbacc2517e63c4c5eb57739926308c5f88f1317a95dc65f8976f98be33e45db576d98fa07045db576b8da25cda509d201137e284cbb0d7532ad654f4a2a4a13a4021f6c4df9441004e1e74a2a88cb0da254f4b7f8c071766246ca4c976116a64e4460f8c5b17da237406a842b14255da662d8c6124965d9e62e884718c15cb6624966d18955266353852d29324b44b969762aecb5d84752921102a65d8e6e288f8889b020c2265499a9323d32bb0c46512255d7e04180150ac2054c356566d908e492a4dfd44128aa1b44a9e86a724e2053416dcfa900f503c6296966d01e24b2a0c4c483090a0b6c0c489beacdb59b401c852caebb157c402575b99e623dcbacc2072bad569e36886a72a7a49c435181430abe3374ad35757a95215aabaac5c50b8212dc03f57538106020444657518aca2b12a51d4a312255d3e2738d04ae9b301c1ff8c1eae9733bc1638426ae9306840d5812aae8f0ecc1018360aa8f0eccaa35745911a244aba1c327093d54f6a9e97368c0b52c430257418ef229a44bf8df0ae6b5cd464b573f88c25b8403d573d833a52c2b9dc58d0d595ce6353860b034e52c2b9bc6a72962182ab38c5652c9e59c466d570b8aca5c2a9cfc40f273d593e7bd964eae6b3c4c5fa5733801e00444ff5713ae2630d2af2c69d2bc9254e67e8d0912a55cc63058b0106ba08149af5589983e31e462d8bed2b122ecab97cc2919062fdc632958917795c4e6438df118b5596e6258c431aa230b2719d579002238caa4cc71d0356069ca4c86acab1307048ed54998a5a596a9c9c45f1e7a01f2584c7610ace2c2277ac1511dea1db2900d56d004d177603285dca3770d247d14651877204b413483608a5331646328c01214a3062268c0e700710f8e5338e5510a61ddc16e88a4804f522ca2085290fba08fc3ed879d28aa1b441f18c8b190e323442796ff176613445a99393127e3224239841d11f2203c6e2865115722adc55d8e7f1b8229bc72a8ceb11ba1fbc452839505b6077c1568315004e087a328cc890da23d4c69d86e92b12516a268c3e328aa14a43ed94410da23234b7f8bb3190e322c3ee866d12a258dc328893129c202fc2688599098e307c900883f29320e6c1498c5b249e191c2148a9887c75104a2a86d10a521f7411f87db0f3a1a1c4658c97194a213c8dd8c812726327c408893f08e6107447c8dc52e262ae455b8abb1cfe29bc72a83e32496348482d88a51146168425382db055a0c544e2c9c50a995c4e64f86d11ea634ec37494612b1310a435190e91a2a493cac456c1ab5e182a9c9c6d1127e107447c8cdd106a52aa8ddc8cb28aa14a43ed94410da25bfc5dd8c970fba19b44a89637018e13442cc96c1107e327ca708931040e46eca4c8c27272634ec6318bf526272ae44ea8e308ca35b0449880652e264c4c60f94ab176656141cd8651189127164e289ce92b7256c69d572d8d4e14b40549210ae5716242f785bb10095ca614b876cae4f0bd40f5823cae4b09f4690572382a201fab90ca6f1a415c7e2b3807cae3b0b441668270ae371bd498b5719906a021c18e933910165c5e2e08890aa9b29bc9254f8189721dba516c1491f0228b29ccc3b3083a1b4467986d7040e5532989c6cb00ce52940328337287a28b49cc82f7053e1c3c3899312ae2b23d42ce56c18d96337409396c111f15c4e33d83b9018207347c156c18d96455447a85e72d815c4647c94f101823372b87c5ef0a755c3619a9037252240ac38d871f1bc15266331870d293258dab85cac52dad5c2699f935eae0f5b9c9af54278cd2504ca1384c72a91509ea0996ff284e523ab03cca71852581c608570582f205ec1ad4f4f9e9e5522328c65115315c0e4678c52ae03233c63256ff8cea495297bc82f25ed14a6294948aadfb22dc47c539f852608149cf56fb86860fd2b7cc2f707e15bbe14783eea29f00448a756bb9ef621bc7fb5501802603222f4c3b3040e09c2294c79d0bd21f5ca2096ef0a52325c61e8c9f10b25154368892f184e54043748f5312aa2ae455e898f1cfe3b641f18d5118c65aec3868c8104161ba4301860b0c66188433080b1177607043a285171ade044c085836717e95b6673b963caa035104a2a892f0da25bbc29485e90fae1e7435386a321ee0f8445b860b02e65b64a8096f7a5a218c2294d6ef288217a43eb879d0a521ba44658c87186a32247a98ab91cfe37047298cb10e1a1b444978c79183e194c46e839b2deb50645d94529adde510429488cb291a5bd4603892f0d4e307cac2812f19e222dc55b88f9134a0fe41ea56f5916e27aab79cb75097e44cab78c92d19015bbea20882d024e14a445e96edad825292b75c091011a1d1a5b7c33f16dd5b1619e844708165b12b74c22720bd46ee19b8069081e081c8dd95d72cad1f8641887e0adcf103c103833706b15b9603f856aa7af005c3b093d6adc7010c29156cf8ec2)) (q (ReplayFast.packedGroup 6 0xcd428a83a7000e249c3ef88c72f0614b44df81e9096a08e208bc9272f2e24ac3ef879d2f3e5e440808a312c66249c3ef867f066a0e9c3ce8cf115722adc55d8d311cfe29bc72a87750eee135c1058d37019643f408b8bc9179e01e45e5411781961e741898e691156203c2e581270a76045c1ad88f722aa16742a288112e5a5da403c8c78a1fb313462f807918f928c61b18c2b1832305c60e8c2321fa5a6431a978f1572032c5185791af225e7e6008c13180e2f0c6028c0b17f61bd4bcec31310223d82bc8d7992f225e74648958518f22ecca398cf0af3b586c218979d18fa3e2e4088f8aaf3b10c46788abb157e39544ab8e6927125e6e4088bb6af33307cbafc8d3182d5ace28a8007125603c449387df0f3a30346548c4f184a32747c78cf1157234c473f96b31ca2082c26b8d372ebe199c313575f8196318403c892918fd03c628a8007124e03c449589292b8a5e047e0cfc11826301c5e18bdf2b9e2fea7e0d70f0f3a3f04baf97919792234c5e8575fa8fe234c62a95cf17c95c3e63c8c85179e2facae78c1ca8ff3244a2d8bed042a0e2c7424fc1985630645f08bc520da3f0437a947eab8b313cac3c8d3191517b62f69586800f001ca7e5163a9ca340c8b15525801a27faa4cc6a70d460f84a92514ba4e21a8c46383e10ec618c49f08038a16b329c4278cae9e1f322c4278c908fff1ab456280ad02a61d3e04195c48d53166c4214007a6461454a4c86a90fb20eec85a914b29324c8c00386a91e1e14543ec83bb216a1d3ca638efb0bba1ffc3ce86cf26be248446f8cbf009a537cb1a975f0a165c3c46284b70a8a5e444678ca719424f8ca168fbaaf23322c61a8bed18b62ecc60f8c892a76138c06a977d871a4d12b87d4df118e564c25a971d0d5a08f40408152ac6b01ec03f807d1c65537e19c8db7118e07bcb8e52498bfa0d823a7c5151f520eec3ff87d90bba3bec3a78f0c9e1f145435487d9264652643ce8f0f1076049cbca97892ca6233ca384f0f8a2a0eec3ec94991e1e42d687b9583024e1a8c26488430c024cfa787c5150fb25e241dd85dd0e9e5e4477dd6a9067602fc924935e8e9f2b2cbaf850a8d53001c991851529321e743ef86730e9e1ffc77d883b024e1774bca96970c06182402586af0d9e02fc4908f0f07f21aa4a6f91468d535d7c2f7853b112e12c446386ad0d523af4ba989129e1f531c85a88f115562ab44ea8e552efa5864bba4efb8f3a3ea477d81270996131c42182d505a63ab47864efb9f5219ccbca96970c06182402586cf017e451c8ce8acb1226135c42289211e1e58646088bdb177a30a45fb839108563beab0cc8cf2c32301a787cc0d17ae2fcc61293711e1d451e01e807f2e1d1d3e99185152932001c3ce874f2c6a0edc8a35793abb23242b1ad4972c6a233cb105147a6461454a4c87df0ce61d3c41d81270c1202fc30186cf2d2e012cbca85dd298e001c3ce893d273a36dc786975f0bde14ec26b84f309621ab47a486a92cfa0c0cbc99797228e1dd2bcbcf8f108e328abc9d47716091d3ea4c87df0e9e049c26584c710860b541698ead2f233ea4786474fa93214543ef86732d2e182405f860326be5e547d48f0d0ec23e8c8ce85670e9e0d241a686ad059e3d2424f893ca297237c3014007866a14541d393232932001c3ff88c72f2220ec73b81270bba501c3b281ef03d234dc8a5951708ca031407c5407866a231cbaf84b5280e26fc6cd5791866a3ea4bc08fa30fb2560c46f8609017e54cc01d8d36800f0cd41d397911076049cbca80070ce64e54b4b86030c122c34367893d29664914bc980f92b424522bc9c3350102114411b914a800f5e4441d81272f2a1e743ef9793000e51c2bcac6c70cde180abc9d793000f48bc367935f127a081c0035793919e594abc8c335074e3ea4bc08fa30fb2560c78696a9017e4d7c1039516a9db003ca76569d97ca4d2479654c3993a2f5c5f994c32d39353e6a78774af1f34dc6cd820b085254bc675578b81fa02babc2ce7f1aa2310abc1c3a72f051ffe28a87ff2eaf1f6446f97648fff1454a4c87df0cce14b43138f4f137e13dc27988c71242238411c87632eae537a11cd533160103c63ef85150cce189c27984f71e9e14b4a4d97811f52231c4df80f1047254cc3ff880302d611a418083332e670b2c166835eac770034b9954ff83ee02c4a8b5499a9fa145448e9497293214543ea87d329fe304461f93232c765e2463284e319062f6cbc0978517ed53fea4c8515123a1f4c3ea804f264658ecbc4978b119e516ca7f978123a15e366e38f12a3a303141de867723a15e2e49a8514af13197cbb2578789c61bd47f357859b423a049835765aeca18aabc0c3a71f520cd4b0b88c7248a1d84a995499a93253f664388cf1931526628a893511be52643e9879d29fa30446578ca1187e53dc6148cf1157239fc7288d5109ae189c63254fd8a2a24d4a4c87d30f3a4c8ca419781119e30d4a7e84e318b55e068a484d7119e53f664494fd2f01579e6a88a671576579abc1d08b251d5e0664495851a755cf600a80f6ac771b1c6b8866f2c765cf4303559fab3e2ffabb2c62707c226fabb0cc3910b23102ad3d48d192155ae626885918a9526648e8514a66b34143bc52018d8e1a8a4dfc6a3266a1ab228ad201137e5d8428a4a13a4e2570c3534515804e) (q (ReplayFast.packedGroup 6 0x704563d2a3158d5d3e003884f2fbd56b66258c47182e2eac9a4884f03821d1c6f18cf0a7af5f3cae2514b866a5e04bad914aa613199c31588e7137e48dc2c48e130a851ffe3b092710ace4f5c46386d70ffd2beeb4c97cf2646139449597cb146256b457d80072e9e4c24bab97cd066a5e04b8891550abe1a8ababc92b15f65d3ca6187a91f81530e61a92cd29854c26be7932312565f2c51895ad15f6235c984946eae9f2ffc6028c0117fa5d5c6034afba0362bec64a55ad800e56b41de8f56ab5b4c8c51897cb12565f3c46b944b2b8a4c24a378c09180a30045fd8ba517be213c37a8f59262d51bea25954323ee52f4a3c8bef157234c4ad65309a64613941d383352f025d6c35386a32ed2157c8aa835aa3ef213ca258f3515722754beb97dd109e3cd455e8ed9157234c44ea91f7174e5f9c5f051f793aa5eb46988e7f13aa213c37a8079200a184c56484e92e9e38e4685c8d317d928c6be5963289cb001cbc184e5107b0ef4bea44e5af060404991892912565f3cbe5800709ca0ec447386330cfe134c41e96989347234c625483d95f6268cb2d97dd15f620f47c78cf1157239fc9849187186a1e7c5184afb98fe30346308c252f7630ea4d1cc051802302ca378bfc907b307460c94cd26163052269cc6719362d645ce8ca3185632146548c41108e1ea427191870bae342c6a78e7f0de61bdc54284d306260c2c41e44e5af96268c991892912565f3cb198f8f2f3e302457d8b451712312c63d8c2118ba3254af6947919262fbc79a863515722adc55e8d31134a3b6403c861323ee46c406e80db0d4e04bc1ea83db07f60a141438969207e13944a5579f800e4c8cbe797cb12525e0cae289a32f3e19fc35185892f493e4e64d8f930f562f72bf3ce3901aa01e460e578393465f9c35386a32ed25e0c1d383352c2e545c4638203096a1d92bc1d78329315f9e4d197e7074e0cd435386a3118e5da425a876503d20d72bf3d32312525f2c49597cf2c663e3cbf38f3515722754beb88d3183e2fb45d98e3918b55f9ea258c05180230345d28bdf18161bd47ac929cafcb56b45f757d79886305c5d58e3917c945a62c7883e93474c8c494892b2f9e5f2c0038cf313460ef4be697d522d2583abe6c3bd11ee33ccbad833511ce0d641ad8205023649128b4c3bd2c6657147c78f35157239fc8b495e7077a57147ab979ea8ff234ca3f579f9f821e7cbcf516998963124b2d94c11be6081c024916893474c8c47b8cf30d5e24a449597cf2f96001cbe689a32fae583abedc8d3180d5f5eb198f8f2a863cd455c89d51cfe5714beb95e72fc25f94324864d2fb62ecabf2d7e12fbf5f7cbf1c8d3183d5f7e79a8abf12ae2af476c8ab91cfe2754bef97d8afc3234c63c57df83824e243a385d72fb62f4461a86671acd5f6e6f98a910416135c31388e30cce0134b3a820704ed5f664698bb2afaf3e3c6258c4d189253043cf88111ace199cb4e57cd91ee1b5c35789291256235cb1997df2f9a3e3ca2597d72fb65f62befc3a7066a231c1ad8e7701915f6ebed97dd91a6316abedcf35157a3b6455c8e7f1a622754bed8c1d2f5b5eb45f557db8dea01e48f890050e82184c56485cf2e9e07047368be0ae9f2ed45d18bb30f3e5d3c3bb57d9a896311c6218c171756313437a926b25395f5e63f8c25177251dc9358cf0ad6b199c31596b50c4d5f5633588e6afa7234c648565b98963154ab58c49259a596a87ecca921fa3252a3fcc1f28fe2f42be8d4c118a95f3e4939322af9b2ffc6028c0117f6304c5d291fb17bd5f2e48a9322932f265c09f4f5b9eb6310abe4ce83202542966158c85177e41f45fc8bdd2f1a4292be3c49704f55f16be287b10f522f5abe2cc3b0f562f1abe1cbf71e262f6abe0cbeb1e262f3abdfc7ab1d155ef66a08da0af0b213c3d49784a2c731746308bcb0f56458abddc4311b055ee675f831123bd5edeaed920b10155ed680b8dbeaf6715042a1915f0b8a5ec62268912af5f2e9c2158ba2af5b38e45d857aba4a22f9460b8bab071a311c6218c1717ca2eacbd4d0a52f4f371c71cc38d1c715e967098539096216f428657a3833e0742bd0c8cf18915e7e3d48c34af2356a46415703ae063122bc1c667228618aabb4c0a502e603224d1c3a711ce199c4d1572d878a239a9f0cbdd20262f024d1c33506b60604064801527c203cc5a185071a6e0bec041846c8a2b31e46428bcf183a31f44d18bea81e31ec45e840078a2a001c07886d111be181c353860302e6049c66e962481e31454003891501e15ace0799244acb730b46218c472616596a078c0f12d33312caf3c8d3190d3f067e0892b1252406caf38c351922516c5898c5aabcf586c42794c31802579c5fe54c3909e5a6479a4fc1924e5712518d7972ca6586ca6196b32ed103c651880f11f821454003892b0fb224a480d972d186a3244ac28c791b06316ab96c0070a2a24a43ec879d2c365cb4bb4cc0117fe2ff460297578dea4b0ab96c9291256213ca6196b399e25a6655c8e7f11a6596aa61c84f182a3064b288c1c9463145400389271462322a7e0d7570a2928c628a8007124e14b64698c4e81e3145400389270f3a1f7c0788a31298624ac4948fc10a5a199c4df8627096216f42b580670daa4b4435354c3995243f67c794c2946303c428a8007125228c408b96b29463) (ReplayFast.packedGroup 6 0x1e42098337077652141ad820719e62514b3197690dd23eb40d181011f2e406c269924f1f1e10a44838ab91a625c4c469965aafa35f44c16c8d3303d609e63d970f18fd607e6438c8b19222f443d594c4a8673e3c4834ae1866e25141fa806900ca2e7c57052f7866e1d8c14f9827286621b4007814f07ea4bdc91f4ef582a23bd4c0f86acb057116c0778d9ab05332646148c8f195e2f6c03a8bf6ae535f3cb94582790de0a74a195825985607045df5729af965ca2c11c3bb0fb24f0ab94c8d700f260843b08763145a24f293ecb9f04120b443b64a2d866e104c51697291ef200ec03e807b007249f2c10c8d71d6e01e2c0fc55f247d344e42186a91a2528b667989eb106628b2c0ec7232e7d47a642391e8b037329c61f8ec9194160667648c14b02f48fc0358149128960562719306a3d31eaca5b8efd94c239a26c6c7a923d11cf6357848309120fe439e8d8d11f11b3682f80112596488c3668efca157368c8558474b027475c57e97f1255d60468ad82a2b01f10cc1858488b01b23fc65758098bae6022c05c33d06fd602669688aa89cf139c3ba53c7a78e0442c03c6f70e8960164528b6b0915227e16f889f199606343a2580381b2252a0dec1bd0e815ff655c8a85149e5ff43a2580183721d12bffc3111046390abfec90708ee22aabfdc33d1cbd5fe675f88a3108e2f52bfbc30b11495fd696097f388c25fc29c9d5252fe258ec8ebd393068a05448eb57f1829e3804bf7552588be532423080112a495fbe04087232fd65cfabf6c45f08c24abab96c7d92e595fae2b384d4a727220c14e93930ec25fa62b3880ca58b0cf41c092c5070d5e9648188ff0852211479e4f578fa63d5aae8c00d00225742bd0d56717ed51fe1c58daea8df24a4949cf8718213f06b808c5a9beb233c60f49d184f609dc177823c80f301e4a2a411b83820e3471c89d123b501e6a4a969900f2583a08bc8112fcd01e627286e928de4a4cbe58fad1e323f0403c8c67183231840448d9b21a2213c1058ab91cfe1ddc3d487ab185e2f2ca3f893c80f31394be58fad1e324a4c7d780791bea0e9c0448d9b046e004c0f781eb1c223e84060811b11ce24f499c81169beb4a4cbe584e51f5a3c6403c86e90112366c1058df5190a307421894c39d8a31e26fac0cb0dd218d430b8a331a62299c55c958b11a232bca3f8c410f5237d2a3fc1ad1f5a4b2c2df81a32eb646d43554079984a31fc6548d9b086236fc0658ab91a6201e28fbcbc5296e2f827e0cfc128de5f2ca3f4fc189ca51bc94997cb2f42561c8fb8fc10f52530c62051f7834647dcbe957a1a5265f2c49e558197662fb4954ce6d1cf238e2949c4e5123a249c7d68f192f42366c06588d118ca320c657958125264aa2bd0c6e92f425e940d188d1195e30a45fb8bdb1e663a0c78957a5a9b623446328c83195e360c61f57a1a89623446328caf18522fdc4c48bbca8df1394bd09703124e31247d68f19189e305c62a84310dd23b14a37978584160222a37cc1718aa10c462786e91d8a434455c9785185a51bc0d18532af435e84bd257e78f3e3ce45308e8aafbf19fc6da57cd828e0612bddc7a91aa15e7e00680112f3d3d7e48a8c10834719fc02487d91fe21cc40d681a31ebd5ee648a8c64af5b0034008800f14415e9648a8c52af3f003c5445797908e3132bc1c5950bdd5d9648c8cacaeaf248c652574f925e3292990c38b2641534e23194d2a97b23eca5e53c581ea4f129b7c01326dd393632a8e4cad67004cb595509868a5422acdc6d12b35541638f9504a3bf02348ef52ff88c64bfa6a2c7c51a89502e0d7940aa67b106c99e570d8f463542a5bc7ab296d505e1dc9416aa872254aa1539ba45a4e6a929c41124a55b1e00e97b8a0cb445483254e1a9c2180a516ca2d00d5596647d9658aaa323ecaa8521b811e486a6c1c63d1b05451e01b9146a6df4dbc0ac56bb86725112744c6491d1142262749088ad670d04b5943e38f3e0f8a18cc08f063154264629508928b0cdc4a2559bab364f5aa98c0112a61477e00e91dea5ff221c97f54a78ebe529a6a2c6591a894f2e96593caa8170204a05533d80ca4cf28abc33722ad59c63909670ac4b1e94b6354d180d25342ad6c6012c494bc63da92f0a65b005c99652db8d624b6a8b9c3c922e541ee119907aab1f0e94b86557580ca5aea9c9c883272517a619385e8aa871dc4bcb54ab80ca52aaa96c65b2ae9539ea968cfca33b467493854878672521a9cdc2d5273539663af8e58a6bb18f49ae5253866a494a83bc23320ed536e1e49542a7af1b4430153098742539a981c8d72b1d4ae62e194daa37b021498145778aee46f2266c601099948262569208a45b0b549164a1b92ce25946658a1b12854a8e48d8caca2970efc95c4afb811a023c2454ac796de088c23193c294631bdc0dc87409437214c10c877693df08743bb47ff8dea3d4a272c00726465f2cbe784e5125624a457d8fa926125d94319866b11c6452ca4c86af19e623dc47987ff27ae4a8c50d8bff17f62e945fe8c0713de070425f85d706762b1a50dd3232f96139449580072f9e24a457d8fa926125d94471914b293233cc47b88f30ffe4f5c95186af146219ac3199543143656b2951cc7b2e1e28fc103833b06b1286ea4c86af2eca238c33586332e9e308461b8c8714362ed425f85d7118a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f2821d08b184511fe825811708fe13946a786e92c66410c60b8c4f17562f949a48c2d17fe07047da86551f09410e8218c212ba6325461b8bb503822af432485d727e9410eac3884f2fb219344698c1f186a57640e085d71f0911fe08b84e51a9e1ba40d1866b078a5f543ce90432c666104a9b8f8f15725a6473f967b09ae18b4065928f08fe5f82947cc49189e31345ff88112d3911febf195871f1e610455c8abd1db22aec72a89d52fb6404c4698c350c92175c23f8d8ca08723a411f8fa92c66410c825d7e1188d410ebcc879d2086312c64395d3192a30dc55c8abb157a192425f85d71422395476c87450a46412cbff91dea0871e74821959f1892313c5f2934917fe213c796880f1566049c26b862d1596039c5445043ab0e1f943ce884f2fb63ccc55d8abd1caa3b64469911515ee2fb461a86490bae412c8d88f2d0572410c4144d4f927a068c6a7952f2cca0cd41d3928f118e5accb0b81e9277559a621d90dcaccb199cac7552f8346045c272871f0e3654bc31094c1a98234daa97cd4f074e1f7c473550397fa47ac5e14d4f8346045c272871f0e36353c3108d6f298337846cd5499a0be4f0a6a7c3af022e353c0d184e50e3e1ba4a9788e7044e58cc3ce8f8f2d32592455c8e7f0eea135c31680f301da5d6c19a9503118e080c3b29669096a1aaa96ec3af1e85353ebc081a3022e139438f871b075e353c31096e907060e14462833f068211b417b82ff2fd201f26a7c3af0346045c272952f044e3ea419a8d6f1f4603ccc174117822e24f24d1d7c5192a2f4c3e18c368d93450c311c6ad25ba1a9a08bc6c92db2045cb1986230346199cb4c866b0c66268c3749841157a3b64a4c46238d92068cb6c81170cce58ccb4c866b0c66222419e8e9d0c46377ca608d4f2fc61ba438d86211baa55ac4aa820b070e59fc22c96650ec9353e0d18f8f2d32234c6a754c1867a518c21484132c2e5da41f84d4f9bbe307c63c8c8b17a22ecc61a804103820e5c2eb91eb1a9e2a1426b898f2d6e18c2a4ccdd52ebe422c4698c47189e2eac9a481c13085422e63e976d204a1d126eacc1f18f2322c6448bb3186a07042eb98429347068c333866b0c665b64a4c86af0dae33cc4d180c909ae422a4d1d5371f1e4b1cbaf89a3259a1dd46ea94c1086e4cdaa9bcd0b17c9530663e976d204a1d1a963cf8f190e307c6458bed186a10dc3d492c6a11719ac31880f703565342311ce9d075e4b24311908b0e361c7c310905f2ff5188e3338623138e12ccbfd822300fd422e1d792c91d3a19ac333804d0c6203d4965908b096a01fc1119832a1171a8c2e486d50be5045e36481a321165304a9b86e90e3e03dc31684d73016607c08b98179f1e610455c8abb1cfe39547b78c212d4a324ac05d6331f1e610455c8e7f1ace59ee3ce87752d3154de315983d228603dc35686a701064b72a60c6c91112068ca6095372a5e0e9cb3d56a18a7e12bc95f567b88b2602c17a924ea5cb203c47a92e4aad731f464e8c39176e39345ea55379d3a0cf431384b31f9e07bc0f9953709ee59fcb3d83ef059a0ccaa9bc62b067a1f7cc1d88e711ee0ddc1f754c183463a7436483af11ce1e74964952f0c4e135c2598fcf16de10a4a608c4b18aa4cdc62654c1a9825f4aa97c71b0e3e003ca8252c9867a116496454c19f1e189c26b84b31f9e2dbc21488d3258d4cdea978e50a58f321c6448f271ca1422e36481a3266e312c60b8c49189e3154626956b10221e7c8458be5298210dc1e295372faa2aec3ec8e552d41422ec1a908b01da60a41d8871f258d4cde36481a3266e605a08bcc9b185632a45fc8bdd1946550c08b5817b06a60b2b52cc9517a652164088f38a66f1b241e481a30d0e0f14bea879d0fb260a4be98f8f2fc60cdc2098db729e2231ca428fcf1fde030410384a1019633ccc0b933713d615cc374880f30825a9455c8ab7157627545378e552d461fbc68584372b0e229445183110b42153450f89c305120dcac23cbed17e220445f9584588de0fbab52cf8f30822adcb528abab0871d146f18f52b08350cc9b694331ea65912a44cc21178a5224611583f9caa275ac1ec6270c5612c4689d1430d591b260d183371f52231c7d18a2d1e1a1b240a88ef51b2e1c7cc1e800d23b20a743b6923f081e157c6898808b07b116422d9530b077189c1f086a2b07323a449e583785e609e2c1ac33d211603b41d8902b0e3659fc922583391be4f0ac18cde1070560be01c803b070560a6335908b01da3a7438d89c70c5960865cf83ee9f2f3e5c5cf41a3a92a068abeecc911e1e393a0d1c1a32fa35f746215729995e53dcc1441a3af9e068ab89c8cf194d55566148ca117ee2f6c42397e69d33308cbb68e9895c311745b741a3af96068a51accfd2cc628d20d1c1a31279134eaa197e68347068c46b80790826521c26997292fa1134e0d188d700f2104c1d38db6834724f4b9488d700f20cdc20998211cee068c57081492c1a2e7c927842928c660b4b9481a311ae01e419b98211cee104c57081492c1a2e7c927842928c6082416989eb0d3a1abc0a78765096612d444483a7248a116406592cb0b92172c2695463982e31246278c55189a3e2c5e444d3a8c6134c4699554a8c718d4a318c1d2cb731e463f8c7d1f162f3a269c6171a62293c39f97e083475ca4c10876511ae) (ReplayFast.packedGroup 6 0x39345de4fdb802e003c28288871fb5615e1de8ad08a5f0eec29756438ebe0d0c00794c9110e590ac25c90b26c560a6443807d09ea380abcfd70503a95e76684979ea63f117c97d4d4baf960f9a684c8d32c751e2e2c985ee8edb619c24a985b25f6004224ac88509fe1e4a1f3d7d507ce3adc3ae875f0eb612540a781af30f91256be78494823b13ec33396a10c5a239c08e804a892b1e2cbea8eb70ebe12543e7984b24fa3e6224ac78b2faa3adc3ad875f0eba23141f3876d0e36352c01e861f27a6054424a88e68edb4c7c3c597d51d6e1d6c3af875d118a0f9c7d68fa702a2539cc08892b091a34243b6531f926e1e2e3c5979d1d6e5f5498f984aaf3b5f5475b984b02a21d6c3af88c52f3a60a4aa7579d88de6042709c75f0eba450499d8019147227fcbce8a7a8f175f5475b875f0eba23141f38e1330ae1e2c2e1803d26c61cc40a886250c3e553c057835311cd615e70997d51d6e1d6c3af875d118a0f9c6a580850b8e01fc3cc815129ce6044237822b24fa24f447b98729c275f5475b875b0ebe1d741f3870d0e1e384c2828d4b9a963784c2b87989a9762049b1879900fa0bd46a55881acc20be46a5807c9c275f541f38eb70e9a1d243ad875f0eba19e44738e13007a499c82b987fa46e150a709c5410a7200dc7099266b0fb020403d834530213826704800eb0f730a421b8bf6b0f3170c2e38792917f166445f5811b0220fdac3bc2f305de1e52c3ac2f505f21e523b6c2a30ed90f9ea5c83e6b0ab6154627563d995e58f45fb584f9876212461c56e1a0d63242b1ecc29086e605258fc5250eb1254e5918567163d0f9ebea83e7124e3adc3af875b12a661b2760c1511d8233f2373cc1f309e31e21f3d7d507ce0214b1e875d0ebe1d6c03f815119fa1ab42c696e11a121b9c15181830ed95b861f3963d2faa1d7c3ae807f02a21ab42de85c119fa1634462808501065b84679937d0eda0b14495846f30e64c7e3e78783263d61ce3cc837506b161c61e18ad0b0df2124b4d563dac7a0d0c463573b8b8216f472c568185260fd2b1ed6e107ce58f4463968100fd3b06b9d8ec087cf0f9c991585bb066378468c879487cf5f54c2d96e12faa618c1f3585785fe223ac26c84910225a6e3f6969b12010f9eb1e984d118e3a741f486a70d5a1b5c1f394dd0962615c17f8e5b85f61e6a1f3c3e71256396c99c807b23b16136c3388c730ca0fa436b86ad1cb612c4c2f56e1b09a249cb70586d8eba61ae3af8f0cb0d303ec0ec81b0b0cf00ec01e8796b0cb1a8c353814f306612c401e584db09a24acb70d6e130ca3ada668c4ff19a16196c2597d4b0c70d0ca2258618eba1d7cbbb584dafaa613475b88c50eba1d7c03f81512dc233f48ad8cf2b09b613449e585f8f2e1e4c17e888eb0bb2344960585b8eb6616c36a8ec13095616ebea8cfd3095616627a932cb0af223c8e2585590923132840d0811909614e21b8dcaac871e5411781eb2c864d8ac28ccfd0d4654ac01e80370b1214f2c27cc5b19222fb4b8dc6f52e3514be473852f04f13e461d78f90b09b5f5475b875b30963b0436a8cfcb0971d7c3ae8a8911a627fab8dcd692e35396e66e8e5ab0671e5c95a87929a3f1f3c2828d1f3065612600b92712a5560f62e085bd0f2560d63ca85c50f2d60ce282803b0f2d4ade3ec83c5256d5f8e96492cb2fc54b261d792c8a85350a47bd8808b0635da41fa582dafb62ef2c14c4132645609e3d58e68b02b32bc6478ca718522f6c7c58ca0b017156c2ce4d4b868a352a6e9c215109e372a078cdd301e230d2bffcc5b186a321c5f6981517a103c60788c869feb3f8cb2284371fe95fee5378a2eafe333f414c828f2cc601f2bf4c8cf18215f8e19e83af2ff637841c057e1809a09eaa16d42d0fd95f6e4678bb2afab52e408b516598ca326461f8bbd17b645945fb529b8102020cbf550678cce5d8496e929b0096238483357c58106340423097f12ea5045ebe5811726455f0e03380651085515e17e880c969332645ed8bf7042a515a24ac4952a9d2bfe57f8b49171a25cabe0caf716822e144b95777807a00e431841179256045abb0c0ed076260c4815575b864a5be61138278add332bcaec96d99d063eda852d0a518255ade60297c11839576660897c318514d3619b88c7218200f40a88ef50e3e4d3400680af06a6553eb7c83f480eb01d461a536da4d6240a03acc372ec22f1c03a8be2a1830d0c8604117af9e045a6a7c47f26da240a689c1f704e91b26313862b307a13dc36445338a6630b43268ba88a67192432a8baa89cb189c31583e11a2511fe7a99510834722d413c4117822e353c23f81a3304e1394609907d193630ac6548bf917ba2efcaa78f1289cb11fc6a781a3022e1394374952f15722afc4ea89572d3a14ccaec56b38e8a2284244567b8a8214fc2c885eeabb331ec61095ed17a64e245da41a3ac6657640d1866b08fe353c08b84e50dd254bc55c89d5077a239cb3d969daeee3032b3dd52f157e255c55c89d52cf614ce42795eb0a66234cb324533ab3e31242998ec4acf73084af68bd317de30241c583132026122406581b30c5a14c40955665983e2fb47898bd0abd72fec5e18c0700ea2f7aaecc47f034657563ef883c88ff068c23f86671b69574e1b690132bd554beaea8f332b72241a9ddc7d9251f0f14bea447f88fe)) (q (ReplayFast.packedGroup 6 0xcdc3ae91412676503cb988a3f003228845478a1d14f627fc189838b0162175c02080d5102222b46ad810ea4b31d7403f476d88ce4c7c48f89210f9e245448e93c3044a496401d876d0eba12543699864a4b300541a281512e7e03f467e85fd015d1db601d875d0eda11840a79868a3d3119c8e793d71d6e2c34c36508fa10a496251ac467272628d43ad887b21923a745918567158a24749af891516665b0251ac3a714693366471962c946b119c65f8a35211e43dcad691e90bf650ac35189a719b246d446f94fb3066243c80451e9a212239c8729894a11f119c65f8a35009a47a496087210e46237c487890b2bee08cc847962aa78b393400c52c188ce4e4c490938b11be247499083350bba2c34a03982ea3d3119c4738609258247a439087231f4253029c9c33f28894c8611593c2a583119c4738b150c1247a419a9407288a60ba8f4c3412192028c3c18382946b117474e833d0ebe0e049da91b530211b365e78bcb1d0e2f1a233c4670d9a1c7432f8d2b146a4bd4b5a9493278a022251ac6cd0e3a452432f84672f12117474e84b32ab91b3623386cd272a5e0451a515f83822e9277dd15f2cf5371e8da838695bb0cf4af246cd8d9a0e9c23346cd946a2b7423386cd1b8e5e02366c467146a1b34bc04afd88c6244a366c91d08ce24543668add15fa239c8f490c3066a3bec7d1982ea3d3560c2fd927095fb1f7c6e3800695bb245423386cd123a19dc1d888e70fbe001c3908723121e242c56e95f72c5a089cb84935e8d9b0d8c22e91d721822bf43664e77a8565aa251accbf1469371e3908723121e57dc113838506fe0d047d04a3588ce0cd41d388c71cee28d40f7803b096a371c11384af0bba4534a0397070d45453639087230021371e11b82fd15b249147d08912946b0e9c19a8d37229a0dfa233c91d122a247c4908467146a320c6e391e90e3a197c8a484d725821b24b96989ea583329c64c8ca1108e30fc3d485d71d6a39fc54294c7114547a648a8467146a371c48e892123d2495cc4f4dc7a3ae43046e39359258147a648a891f146a320c48e8c9918ca531cc0d4a3588ce247448a8a350e3a197c69597c523d24c8465f86c8a64328d438e865f197e13928f4d1d721824d649654ef58956560a51ac9211bea2454233891d146a47a48608337118e3e8c77a88cf272547a6a6392571cde5874ab388cf191247a45e84a3588ce247448a891f124228d4c5990c13026243c48693212fd94d66390888126431594b8586ad0ec25c8a51accbf146942160ea817926b1371e04197ee946b119c48e8921009a371c51a91d7218208f484246cdafde1b32842c33731420eec463935f2786237cc4b8602946b587448f891d210a371c23394812b5228d4845c8cf186928d648a891d298e4e147648bb70caa1ea4c50935f123a247c2718ec91c42211484586e9146a5a1c48983df290d422e8458ed51fcd42165f58be32aae2f9a6e3c04d08ce245419b88c71b8e475c8608fa3303a3bd484292b09deb1c8477a807ea10b1b349e898a52f59371e48e8dc71346358c48a891f298e42145da8bd318f6317461b8bef03821914189804101aa390c6ad8110a10b531c6e39085108e6272842cbb717e2317c61c989317a9371e64a8bb917e63184c4d8c3a88cf32fcc5a8007123a245448f892108ce197c69591492f12239c06584d70712371c6088c99194e30a46418bf7177a323c21581c10f3e0db44eb89d514ce27d43bc93890912082c5ed83030a5d371e6fa92571b8e5864b0e4467b16a247448a891f124242146088c99194e30a46418bf7177a319421581c1071a190471c80d513b227544c989f5191e0444990803f08ce2f6a842d83724ae19ccc5a8007123a245448f892100964214bd985890d461b3c2f7844d15f960de4908df5123e247402698b5124262b4233c4671226001c1dd983701025d4c9e18fa9047960de4898007257a2bf42e086ad1d4a4b5a95ed499256a60da233c0070776119c04081a727865a1ca6f823c88cf11342338de1257962d665f98b4ae130a4418e8300997f19dc92a80c5077a5c2433b83bd197e049c473555797e6555c7648bf0b16b1c743748915123e2484c5a58b989c625d2c5ad8b5316f37d461458b5b16a30446418bf7177a319432092a8b16b3e1cad497db2ace4b3c4fa89d51c724e12c59cc251846204cc0c58b197722fcc63f8c61181a62bebd392cea10b627cc568c21184a2e9c6118c19178a2f8406a839123ee0854842589fa98e627c64c58ad9b8e58645da8bd318ba30245f797a72515371e5dc8bf318fe3034b4e8dc7259d62ae76a8744b15318f408d58a7a1ee628c40458a5a13a4744c49920eb14743dc930880cb1430eecb73589f994e5554647589d934662749c25819984a6064611589db13e56a47108bb9313a3272c4fcc3b17c630d4bf38bc6b13b3b245f9989bb1262f5a530ca6123d5626663c8bb317da301c08d8c5aae9b23c4467974cb12f498409355c1ab82182ac0ccc21183a606460c58959076049ac49c4e3042a0e4406a9085260d489643f9224b1231414c19588f84560ebc95d8f3ab11b2ff460687c31785622ec1e84b1306522febea88bf024d3c5678a8b00b11321fc4065887807a00ec03e98670f321d6c447588586d62fcac41c33730216206ab58c22b0e730a45ed8c3f1906) (ReplayFast.packedGroup 6 0x1d74c4b94e100fa0264305540788ce501c0a687210fc620ecaca81270a0a12c4b60540788ce0534acd965d147f4ae425584b12b5e4702233ca3f08cd4f16390872325594b5e05f8a20a58358ec465909aa3d31d7466880109a87625cb18446788ce135648b86cc88cf13542338d43024e43dc731883a9a8705346a1944d029a135423386a30d4e33f4a208ef99c12231c3af877f2dca244c2c794489c130d0c3d34d4389aa4c7c00b875d19a20044230814f310513563908467029a1f8c26a8ef9024e625c4829595229913560a687230e4213547848aaf919658ea26ac14d0e22117cb18935f0d9e1b4434e828f1a85119e23390f709aa1c843918aaf1c1253ec438983326c6380c932807d02a24c6226ad31f2b0643dc26a4aaf955e119a842c6a319fa421224ac75d0929119e23391c5829a451e48c944088cf053423386cca10b60f43af957099b3327c6468819195528d63dc87bb178d1b360a6944088cf1b44b18425d9196307a0f6cd5d17a9053623386cd029a1c74779414d8d9a119c3e6814d0eb621ec67a87930f2a13d40f687510075053612e84670d9a2b543e6892119b2053444292c126ce0dd4489414d99b21b3423386730f9a245448e94c704ba247c56a8921146a131cad68623137e181c09786af228e05340069085110e4e2c97d84291bc21e6429581251556495cc5b91c52e9a3e1c55283ff2efd47166418bf718ca2f6c60894071779451e33987cd2d763bd2786d7af1749336636684670f9a247412e891f15aa1c84391890b26c628d42638cd900fa1d7ca2281ed0f29336633987cd15aa28d4ad686070d3a35ec3a888c5015e615c7e54a358ce6180c36785ef30fd0976366867308ce1f3448f891d15aa618c66c8a35263e3c34041888509f24d9c6de93a91c0608d4462985100fe5cb412e815101fa14fc30080ae9e1b3b0477acef5098e00dc01e967a9deb180c36791470bde13d429c4a3599b2119cc3186cd0ce61f343908723121e242c9b19829068a0544af2942b0c051b3623386cd0e3a197c69591490a06140451a89bf2a9233d24dfc9bf0ad6188c03392d0946b119c38e91490a02140c32f986319b23b047e746cd88ce248451a86cd0eb621ec66c8f0d0e421c8c77a92ad29f659ccc5188069e1b21ec3ad94232582467428291510f26529c17d91c49deb1b3466c846719ea21ec3ad87210e4625747ed92ad0c1656bc053971e99b3119c51fccf510f61d6c86091d7068a4d64591914d2fd51db6390872331211b3648e86cd0eda28d423388e1147e3bd4ac1875d118e0eec9964a3f8eda1b3478690f708ce1c8439194fb147e3362786c91d0d9a43dc3b6846711c23c3498f958309ab1d7424a84d49e1b1db436688e108ce2abec3190f70e421c8ca7d8a3f24ce60cc485875d00761e6251fc6cf0da2499441d812730651b3648e8cbf147e180c3678609162a2abc3b684670d9a0d2405f88c7288a1d74b1a46cd947e180c35793d7155e5e543b68a3512421ba41dd86cc9cb708a43cc46cd9556531c6ef86cc955f28fc30493d708ce618c75b80bf0eba3c3251fc8e30ed9288619b8417081e0b141fa476d8eda119c48e892121ee28fc33b85fb0bfe269c351872129f601345108fdb11be60cc4628b00947f239c48a98948edb1db4233891d123e28d44908cbf147e4b0472d87cf239e18cc8f48915298e2aac96b8845278a2abc357860b016257da9e2cc2919062fdc6328c3f191e30445de85d70f6a38e4c1f88a2955f5d345568aaf1562395476c8957278a307460f8c150f6a39129e2d5a9278a175c45187470f6a58660e08bb2a78b2f8c5d492cf17f94b5e48981a70c461ab4870c4b11c05396e48e8a3f197e1db448f8a3512424f1447393d70c062c5430494c715561abc36780b1316e396c6418bf718ca30fc60898a91779396e490974d155a3954233891d1bbe248451a92c1123e56a45868e5b21c2020448981a70c461ab400b875d0962471272dcfdb1c664b5cb1a888725f61d742588e5aa78b32fc3b6891f146a248431993c50c1602c448a95f71852320c5fb8c651822046c5de55f79bea233cc4c53c58eda119c48e8a3f23d202044908a35197e247c35786d10bfa62dc46f8aab278a55766418bf718ca2f6c6088bbd2aaf10aca03d7a727114f1655594c71bbe5d34ad48aad1caa5cc446290950f2a438642288a31cd2438299dc5050f2547a64908467146a4b04b9b86d30d9e47a2960c8852f6147a6719888725f60bec46f879930b61d742824a3f9242119c65f804d0e421c8c51086e90eda247c51a8ddf147e4f5c30194c70d5e1b34555cca731623092366d2c12e9a1b345578c1d183259bc60a46cdae9a56a45568aaf1562395476c89570d9a0c4c7218be325162ff251fc92108ce32fc02687210e4628847ed86e90eda247c2ee8b0d1f7228fc03e891508ce0b643198a351242237c3ae988b0d561abc9af82ab316e531c6ef91e91ac62aac960d873191d2aaeba695a915562abc4c78a111db2007c80387410e7e06e40df90dca3d362c4653476d923a32fc3b6892108ce013439087231442618c48f8eb7161a1d7403e8a3f8e461c84374914d2c76483c957914f213a4f14bd64a218f9e473c48e890b293208a498087990eba4ae23b6c91d146a32fc02691e90eda18cc2339863123e24846ef8eb7161a))) (q (q (ReplayFast.packedGroup 6 0x50fc19b814d1e12117c38e8c63249e246c13e82f5184e0e1c0e08bf5071a476c7aa898c965f02c44438ea526aa2cbc4638de105de08cc19b8349069a2fd4607849f0236309a51dcc8d0e461c849338a3b0c0a4df4a1f4577894a349c2bb4aaf88c64efca4889408533119c3918721155e02640a6829906765aa405f84cb2856051c03594411f4b52948aa935285330a643664ef983e6231a14cc2990e460264acd8ef9098e50ac29a852700fa382c22b4ef9829a02647d2890f2dfe0a6448d871d1f42182cad78ef9066a0e1c463822d096a00ea7d2c79d196a60a4692872c9df35bfc9c880b116560782760c4b11f853a963e8822930521d7c3ca4d5989ea12da29ec7dd009614f214cc7230e420a645574d258eba1d7c03e4299829a51044f5845f0e3a02640a6883b1b8a5bfc19b891b249e369c59591b5051e0a6417a815100d60e1c03e88c727221d749a88cb50e2302c40f0c8dd153a264c4659588813305348a3814d289a02640a68d2501061c440f092711ab23b02692c14d1df23234752871103c23494a1f4ea59df21c440f0814d2dae475c7528d792fe6426a7a6cbfd180e5c346004ef98e2207844648f4d1f523be4a214f4d8e220784b6b91d71d4a35e4bfa4ef98da2284c6924ec1ab0658c2752c8810aca348c9ac4d59a4e21a9c28381a51ab1370e62c970d18f135e636888352a413496368976b24e2560a388c14d13420534ab6814d0e3a1c4465c80990e42142c37481e11a4a30f47848c81192e318c65291d71106138c3d485d724fe146c25c89410da247049eb8acb2b5e1a0c2af80b9018601f466e95be9a4b053438889410da21c440a6871d197202643749631097232d449288cb191630d463c90ed18b528fe1d28380924b232c64349239216243c368872323ae539c860914d0f4e231ca1e8ecf1066202435583e511f10af6103827483c3078404c82bd0d8e1a8c1f0952d057a24940f082bd0d8e1a8c2a28919013205344918c3d193e325c6558c632eae211c409942d230d115622a8c928f5b321c61a8c5b0f5a3542491c2bd12320264491968f1192326461f8c2918ca4f8c5de87ad14ce2a6c9ab495d8da21a8c353814910f211749274953897258c243bc7730a350ca6194820704f50af60a6944d0579115662f8c392e1a322215ec1e101321a8c35383e108aa0af4c1d86310cc202a40d2914310ee4ea487b9736929b013c09147a18f421eb461a445588aa02640f086a307c21a9c0a682bd307618c433081a52596450c2e094a3275243dcbb542bd829a078415e487987ca345447c44558132078435183e10d4e02140408f0510f211544a9983b0c6219847a69143256a0be4b9b833d1e3641fa43cc09903c21a8c1f086a7129a21e44a9983b0c6219847a684632285254e0a681e10d4602147829630929b05344a0808503c21a8c78280812e6e117cbf8924e8edb06e469644d5818a0d820f0c4d503c118161a1800f053253241f741e1829a51340f0872301320534302942b2882115e75292112ec63ee20f0c14d289a0534a20814d0132078475b84570c0a12bc3b28299249d18160a687110e3a58c222bc7230e424534007876483c31c8422f952511963c2204cc4d503c2026438e94230eda4674ac184570d8e370c6b8865b035618123b6c87b0eb61c7498f970b1a024f2a0f0c4d503c2119e36886cc83c3026438e86a703c21a8c87b9737034a48c46bc8501007a618439641e18132119c0f0871d029a1db44428ec130c251343539865029e590a3b6c71d263e05346808eff26c61b4484244678e3a370c6b8952d0152069428185011a4a00f44df94c91e9907860a6944d01321c7435186a721ee078423387852bd254f2233c71d1299078638e86a70d46053498f8cfd029e4b54bbb8ef9001e221477f40998132078436387111ae2336c9389423034e14146f0915083c3026443d875b08ce0784a11919d2b06115cb38850522a21e4c6f082fb0f9622dc0d38465100e5a1c14a823488af508cb9c887b28461d6c0a6935f0da25d446a1894108ae4ab20f0c09910f61d6c0a68721278a25744a98a3f03c21db251fc87b0eb628fc2b3850522a20bd445b8806947f1d6c7d249538e421c8c7ed80990eb621ec4ae93c508ce0534aa48505147e00542b389530d56019c7dc5549acba60ca51fc505095628fc9eb54fb8f7e30d2a70c7b5191951263ae875f00f502660a6944d0131350e97d8455128102660a691470131290e6538ca12496323a4a6d739122502660a68099057b1a8c87b96308133135404c41e19c0612acb184099829a513404c814d057a0784a2042bd8e461c84c2541e1829a1c44233959b0d0623a43908d430eba141404c87231fb61ba42fa8687110e01f448d8799013602e4105822904664704ae0804f1bbe50c425c84cf120a051c2b988f922ea0fe4091838929e6078461e8c9f190232946468bd917ea309c2eb88111d7e2dac8c941e1a9e6377c65c88dd15362a4c54e8a9f19c2359476c895728a2501c0f09371310907866d191331caa401ca248eb30bae253426d90c70d8a290452194e11286017413f82bd03c1538645688cb164d512660a8be323262f1aa03cbeb1e2230726a1c0990e461c84233876d3066622c25596c081330534a26814d0e2202644858d432789026639087231fb61c44233814d280e) (ReplayFast.packedGroup 6 0x4884631942d1cd90a26a2087b30c86515438986d1196a1ba404c8289119632245f68e65157234c46e094a728322d4c5d9839511b9529e6438bed2946594a3d9c9310261190ea2a87130da21ba404c86430f3a3fb43d98c9119122fb47328ab91a62528c38f84fb0cba55948748e0b21ca131cada54a38c96316c736944ca8b32fb41ca944dadfe2eca321d55b0dd204c414486430da251341ca88cb2de9513632186d10132232ca0c96e116a61532321c643287f232c5f646438da20264321839511965b8463c8bb3083a5904b7f88f9180e30d440791fca85b18cc4e1d2551655190e04c88cb2dc2192c2a6ceeb11fd0a2604c948a8263190c37480990d0e32d4a168b0716a22e5464f8cad17ea3294b2b8c27191a325c423881130824cdc98e8f6130de2adc55d821d062216a425389a514de395469088a30aea153450f89c3020a0174144813107fa3cdaa16c6432882515404c942d0e1a1b2c65a86e929161d2cc2088cb24aa2ae460f8c5b176637049ab543d807e148a321d4550c86510404c959b0e9624fa321c64328b11c4e4658c8a8c8750b4a2087130e1e1c3436386e9013250043a5905728562544933948b2ab650f47f69659157227546e09451287e323460f8c35071e190c46e543f9196309c718968f177550f626384cb2a124df444588f905920b4c1f788e52abd50b604c893ea8430e345dd53e3802253b257ec88315f940d62739034a7972f141ce8ba6a78b314c5ff8be5189e2f24014c3ff251600a447853b581f661a40d8817d0d4d273611889cd1cad4d66a94960ca6ab12c4282531f8a02508257acaf5232929865308e8a8c47053c31152e7984230dc8f58bd2a42f082c90b8488a34f03ac8d352d5ad6e31ea956c775189548c65f5908506d9484642989eea3eb07ac11a51d78ebe2c028e2d1a925cd46e648b8ca4a33b0c4440b88a4a30f204442682851cd229b46904a3f866a28fa8a6c0d9014128fe0748a3ea25f54ec5f650ed83822ea23ddd0c5194a1eec64550c59bf244bc5ec509b9fda329464587b918753fb67f694e1187942166028beb085630727f6c7b329f53f6e1c78c1e9f871bdc8dc4cbb871e32ea7dcd0c530113d56b698d2d12ce0fec2414f0987f6259a760c921255d3a963ad87cf24491e863d08c370f72321a714cbff2f56314a6bccfed183d32de62d89152e01026665b80992f95350e48a8bf699b70e9c19a93b4996f0264a2a4b9b8bae137c721876d0e892abea038c0494271f4472d49bfa692313a391c22b26cd1c8665b86ac8e3b0a8c83f414d8a4a230a04cc14d2ada0262350c2f507dd0a66231822d0601054e231822d067e0e1a04cd1c5053202640a6815309961a844df944100261b445098cda8d4302640a984cb0532053438e87210e4626fc009833b017e00344418cdb155e350c5cd8fcb015e1a840a3806b1fee0b541698eac9a874d7c34d84671fed336e05f80990da2246ca5291551736075cbe68cdc937f02640a984cb098e0a640a694410da252947d491909247599464347bb8f762f5a388cc8b18f22ecc5e88b271586307a366cc05174a38a45fd4467a45a4d4a0a9c46702a50b6e3ba8c9882a71b3414c8cdb24e21a8c353855f0bba5aa403581530e220b6cb9b4711853205340a78d792a0d054e04091d702a51b3636682990da2470449195af0abe177466e94a48533471404c814d05321c4475289bf099632346a1943e937f05343888299137e513478449bf8bba3a943888299029a3b0419a88c726aa26fc36896a89d83053404c82991de65a4c7528c632d2e2eec3888c0f19022fd4a20814d1236470461380b102353a960a680991d820a6438884cb2882350ead686d10d4e1a8cab98ea4937f0534a518d43110a1d743c68623137e0e1c0d395789e131a9c4ae97369d83053476094409dff32846538fbb19313b0638882990da21a9cbb5895d0da24704058814d013243a4b4996a92ed6246cb4b9449118e0cd44658d27b132307a65bc5bd0962188a4aed753034e244a388c299029a1c4465b94410132132c91f814d19020cdc368891b13d61a8cb7f9647184e0b24169923d1e0a2eec4ae8fa507de0e2497a8bf5016210a46318b2b131a3b8c4c54cb7829a1c4414c9441029a0264b4b8bbb19020cdc368891b082627ac87491c112ba1a8c61391690592318cb4980b117ea0e344c683ef131610a477147118532026438884c7099632dc693935f0c02288420b8151040a47d2693c0990996131c0a686a30ad6170477f4cb781321c44265923f098e0cdc14c814d0da2246c4f586a32dfe54acb2382d30ad617042de895d1f4a32dc97a94a701622cac65a81e09477117cb774711a886053414c8a3b196a0264b4b86d1123643a48e0895d27225a4c3884a3b866e053498f88c70ebe1d7451d8eff303a2214a984a3b8da227ac35196a90b1e5b924c6c1c1071a476a14cc14d05323234693898d20ae026426584c7029a0a64391942b147656b4a208ea5a94a371441f8ebd1f4926360a68299191a2634693c6d1287d2cbe0db90dc931b1c8c2ee80992d2e074c14c814d17761c74b498f0918c6320439096a90c06182c0588b2f131a56bc2c48ec10a7a51040a68c0f0e3a318c784891b121e309c9df811b17e926360a68c9f194a325c423860b01621c7404c96972d523e845dd8c8d1022)) (q (ReplayFast.packedGroup 6 0x4eb2296c335076245bc06286772512239c12d826906fe3c6c6d5812c83375c4c0cd8c9d066a0ec43758d1719d624544958ca9184a2d8c55c8d311f0614b495fd16f018a23dc8aa9221899618325b1c90321a223fc2148c0d108a3cf47bc841316c5345e6758d16a2971d6c3e7988e9a2f5f7c61d83b111ce473c3ce8915192a519c65492211466360c53384292f0a1de20cdc3b10dd6183c3f28ceb11ce1e744678ca7122a066c5eb97df239e30ec31e946c83374afc67583350762296c473879d119e329c8a5819b0ede234c25c8c4f22de031447b860c83374afc67583350762239c3ce88cf194e245449589a90fca345c0fb81fd06b2066c2b99154a57f4afc65489152e254afe55b8a2f0fca1bac48196490852615c6cd8c3b019618f430b5221866a0ec4bef8c3b26ba18f464a8fab01964e8268bc6b70dd6345a8a5c3a7066a1f94a63881b103a1bac4d48ceb125624540cd86b71a2f42fc3498c0d025e104caa783f51f2e0d620cdcca9184a0e9c19a86eb16062d345c8823f0fca25944b4819b30ae3e0c6988ab91206345c47f419b99521bac5818b4d172259247c79469192a2ae455f820b041e084c73f837f07065b7c2738429019625c44a581b9026e066a7c1c3a7066a1ccc0278c3b0c7a3eac0658d9b025636aeba4979e99d719dc296472b8f3a377c33f8d7a89f35b84bc944c5b07a15aa1dfce2f28ad039646284b681c753b40718049077e04a406280e52645071e39580990e61039602483bf01c604a406294e881c7038c3ec80e5284e515208ad4e318fd03fe6528c9719d6327a072c0ff066a0394a7680c50c12551c2cb96fe81ff53b40728a7f018a071c30496ff01fe165ca7040278132009a072c0e30fb25152071c0e329da071c53f8db528a9038e07194ed077e012408a8f832946131496584f709e2516400980e5047a127413c44c5a9da528c07183bf00920c8c8a582790406089c91080e709e61894bbb411581c653b41df8049018a02dc060811509f254cc262853f09e213cc96580ff06465be227cc017040636ac007945909ee4afa262d533098a4e7403583272991038ea7683bf00921f44a8380e3259613e4a518541018a02dc2dd96a11bda37a407f40e38fa20efc02492e329da038c0d581c700f63e0c27a80c10a8214fc2c8939d2e8601aaa83c229064609e2a7dcc6b18f23eac62d54ed8cfe19d4a2a54e18676551aa64d4a704f2127c1be823ca94f0214040832304f2378424f54a3877e01247c185410a7e072c2c894a1a73a50540355221847a02140409220a8b300e407f935b8406088c13b52218a1a44ae00a80fe9fb70c1c21690fe9dff0314b194e89818e019c8aa88e306b534461db8fe88def031c1de867726b604b2379c38b042a344474545198e66319c7fc8e888a232fe46158bbf071a070406a87330c1e2e745ac8b0f124e32a477f8fdb182638e408d92a913a627644ea80b10de61bdc52d899312fe3b644fa81110c32603c9c4848508ea332c5ee83f902d225841dd8f55008e0d842c285190a2207dc3b78c909fb7249c6548bbf0382104c1f386d111f23f6c82c83bb11c62f748729389016227d44c7810ca0b30cdc1ad9241018e0b4c0354fdb87ce104c36888f9124e2efc307858f0b3220cc35186030c161ba43398e0928c93bfe493842920fa0cdc9278da708260f9c0a486d110f223e43518cdd05923eb441f8f970b320d6447186029deb1ccc3078c771ff21ad476e4e0b8d623b72704c0b1147204348958faa947331dc1f380bf1d6e618c3ae8a38938b22bc47c47b38132300a321c90b121a06c22bbc6d10db6300c3778c0482cf059ca2042898aee3bfa0b3c71302620a240b3943e85131b4435186a7051218cc9eb90e521ee162c26395ad2c8e0294a508e0905a65a24247924082cf059c0c6c8cb1911059e0c681310da21a9c35182891262232c0b38cb51fda3bcca2d8e65157234c4a5141678da21a8c465893102ce190ca2d90e925ea3c12321c84912621b44351854521ee4f5c465945b186a19845d9841d072a3b7c47c880f2d4d059e42485f50d0e399455c8abb157a370472a8ed91196237488a8af718f251640b38c348513026449f87b321ee4f5c338865b27220a2461d8bb9195230945f98c8b18c21ee476f8a9319c238c2144d0f727ae19c49c886330a8a02647f688dd152a29bc1448bf917e2611c42487ec851343dc9eb86330ce24e4446e8a9319c2196c2a280990512328cb2286428f671b4404c866d2c6e4394782858b098e56b40b980a5010602149be8e0910f26112321d0f727ae19c4bb7428985122a4c6af8a9514de06344248901249610dc60f428991963f6c46e418d81324fda0c5c18d03160db20b3c6530bae3acc451874502ce205440b9058826304c41448cab1262327c04c8cad0dd22fd4239868719021ecc32194548f6732944248c8d1cca2adc5378d2124962aec72a8ab91cfe204465a8c971ec2416c45183e3152252dc15683150b9e129c4e24643991a327c04c8cad194a21243748e65156e29bc92585450da2269c55c8d3117ea1a1c3218fed0f66318ca1696ff1cda2eea3d9cca51fda1e7438d8e050cba3524ab28e0b21ca028c77a46438bea32044248e65156e29bc9258abb1caa2ae46988a5d10222fd445185cf0bae30f42bb876f03ee1074b7f8ead1776) (q (ReplayFast.packedGroup 6 0x1af45de8c2928fa4aa20d1c7c71ace18cc1dd8927123a24d492b804d0346169c6578c67177e3826c578c128b4f60b42d38d6d980229ee9898d888b4f3f04294cd891d0638e20d1cba7185630645fd86f501aa368455c89d51a62068c97643738f8e24d4499834b123a0eec49397911ace18cc3748fcb0a5230a45d38c2b18321af406a8c1724ae013497185a720fa3edc55c89d51a620dcc0d1cfe70416135c0d187988a533f2c3e3893512660d2c48e83bb124e5e442948caf18ce2efc35e838d18aa495c02692e30b4e41f4bd48c128a531ba46c28933123a3eb43948927126a14a4c1645a78e520cdc463875d0b4e3e9a294cabf12ae2ae44ea84370d5e0e340e08e31090a14a41fc8337290e3df446381c729ce496249dd3131b090d2e48e834a8c232ef45ed8c8318522fdc63a8c3f18ca07049d6804101aa44b21a5c6af2f9e249c49987c7126a0d2c8848389077a54f449d8bbd17b630a45fb8a7b195e070421b947d18ca184432080d51b7e27c44c58ab9091204444ea824506e124ee1a5953d22120ef449a89330d6a35b449d8ff918ee2fa462b8baf183655e4989890292771abcbe7834b2a7a1b0c36086b51ada382488489330c0e180c05f8349098e58d4a22893b2c9a01eca95950c9c1354f488483bd07121f1c49a89330bea382430386032d7602fc79196352c9a54acad64f238eba590a704cc7717d2315c5d78c1b0c8210026b6c6af2f9e0d2c3e38a7b9542487478580bf288a3f3a251c8cf18d50d2e49a89332f9e249c31986770cbe19cc1a58d6d1e465e4433986770c6617d42518c2b17f22f746f38bbf188245346b181c1008204444c58ce11c72304c704927489473ab432f867709462e9c5f08bc518320e4406a86f509de3edcbe48bfa89df0cdc46394450eba29ea251cead0cbe19dc6b184a317ce2f045d1940f0dea535c75b8bde89471b0436186730cbe19dc31985f508024e12002c0410382263c4ea8a1102224dcc290905d09de03342518004880310dc6c486f515722af455f898f13aa34c476c8957003e40147188ba116322ea49b9840109b625a44c0894b016a036c84680a09e472ef45ed8c8318522fdc657947d18ca30fc99781c1071a010406a86111e9535b6be7865f0ce61f1c49986af124e35b400b875d22f212ac305834f118d35b63578d6d0eb61d7c1048069099e182c05f8a471f4e5b948d54d6da01e01840f182cb05a63c8c8bc434baf9e19cc32f87c711c635b41ab834b05a22c048eb8061002e403a6b6d7cf11c62c3432f86770c661f1c49a89330d5e249cb2980b11ada59bc3ae875f286959be3e386af2f9e238c5869653069a231ab2ecbbf0236304ab1dcc7717d22ebc60d9579071a58ea6b6cbbd18522fdc657838d1ad9594e1ae941f0672182c8bc84ab30cd590e2559178ac7718cc7818c7718ae2ebc60d8bcd1696010430881c11e9558de73d925eac6b1f1c829875b1f521d4401e55f79cda34c455c910eabd30fd41f781a723b156e621483ef20fb41f4a6d95b8ab83275455c94a29fc73f8c5fb4fbf9f7e32baadfcc6b18ea2064637559b9696315aabccbe9086e306a6b6cbf7265e51f46b6972eaae7184cab8cbad18b23a3460c5565a9b60daaaafccaf185632145fc8c671dea2efaaadc3ff11e155262ff943aaa7b24cca96c9272f2154963ea8d668a3b44dc28e80832661548665790b511fd280e5008a0312e201742d882b882f705ec0ce81d4aa132fac3778be88aef197c2bb8d66a9c727c46af89f513aa3edc82295d2a8af18b431381ad28ad5386a2c9330a9bf30346038a911811528e79a95b9120115dea0b8576a58f1abc9174fb19f1e4b1ca5188ff12023ec460e86ef1835528e55c8abb1cfe39543ba8c9518f630dc64985d71022228a7d8c437269e59145f48be3308e2fac37785d71ec211dc9d24ab386865a02551c4b3118d15de3e788e10fb21e74494892b122a249c32f804d294648bc9eb86af1e3e23dc47998a129be081cac995d7118a15dc695862d0dd2170c7d884d707c21cbc402808105520b5c1818ab329c232a46158c851922310465181c10bae204455154e19f1e538a559cbbf176a2ecc5dc8ba529b62aca2bbd4a3245e3c7c3e7865f0fb2238447b9593118a081caeb804d29be62849eb8b150f3a24a44958915124e032c7078081035a08f48a4827109ae5c642bb8bbf176a2e945db94db266d15de35794e11f1e538c2bb8f35157239fc3ba8c6d0dde31eaa71cfb715722af473f8ed90eea325463d9047186d53866548c2b1936328c83e977d17f1528e3e788e10fb244dca51833529c23c7c47b9592a9c3197c48a892b0fb223843e7913701e603d4a708627066a24a478580c729c64554a76d59300d5538e19a85990992049c4f5982f0e5e2dbc0428f18a9c34494255851d007a1b7c2cc808516de27ac23654c992aa55f498e51378cbe44dc69554a38cbe515ca2cc083035a14748a45457a66203dc30380150dbe133a9d6c0d50c823eaa03bc82100ed3cae6988f2aa2bb4aa45fc4d3f845634fa8a6c5f50cee45746f341bd8d6e06f27c1c5d70b461cec69886b70d6634847dd81df055a129c346896712d24374503894b09d642648a64dab98fe31ec7688c849a2f312463586b118f11ae635c8c7519061ac4629464f8a6630cc3278bb08a6314c40274b638e2a) (ReplayFast.packedGroup 6 0x138c9858a90a893239c3ea893c9c13170c27b84e4970f189c316871f0e36450c9658e0f2a9d291e64194491932197c6479729170e0cdc8608fa31c12291c05f94ff8c1253ee2cb8f0a970f2f6c3d28bf7042a5ba4aec86e913ae45245338b869c13197c91f90c11c12291a45acc832892197c4738bbd0d5e32bc6148bf7077652b40258aa10c12165c2678ef31d261ba42e588b51f89539e4998c82a95b02fca56875d0ebe291aa56c349118d512639985a78b4e3192a1acd2f01f1503e6ec80c709814ffe4f88d5f1206522a9ecc625035a60ca9dad879306606b4316434b866a0edc0448d7d04620d2a8ccc4292f0904b632f83bd0dee03148298129025a24ac8cc41a1877a0cd475c902b03425e7a9d5c5d70f6e393482e8a171422255c542938911fa47aa9b1c7cf066a4f3c9f5988ea677249c997c8cf18e94cae9958796a627231491f841711160fd4aa787fb27fd49f62cb835f2a5218043714415a45a060c3b08597095a1054035527587665b9a92ccb7d01322e7290ec6f50dd62fe404c8be8a35706fc0b0848aa2f332ec32988dca047408c55e4b5f909e2d7a8a6c3130f52175c02081c10e8e293c52889b51422395473885210ee63632896c84f220f1ea4b2850538cee1bdc65f941324aa40162cb86e49fc319bc4a84f099f7e0264adf4e09866e004c05f8e090c12181c8fc85971c6701943724b23920623fc7db95110852211419b875b1e7a3e8c3a88b229c534eb45d94e09a4fa3ab20afc92702be4c8a5c1c3fd1e1128763e38a1c8d7b32bc3778c7486e75db46114235a60a20120afc92712665e4411a8b8315aa01343e3815f0652442432f8927123a24cc49a83731ff251f4343935f270a1ba437a8c2b17f22efc35e8e0886e708d4884865f170618cc493891d007624cc49a8e290b4e0dcca4145a78b4e2ef21b9c7c7126a24cc01d891d124e44243198b830cbe08d47148ad5009a057c1948e330e820dcc78acab91cef34c451cc8cf0c2e2ecc06a8bec86e73edc6df8a392af24d7c1b984371d6e13bc3ad81511ced28e6c5b925f147138ce49a8a4b1abe233cb2a4e2998ce30645f39571116b378c6c2423582be2e0c56a804d2212197c3e38633124e2474499833527aa623c11593a108521d6c3ae8279019646d445a879909ae4ae43908ff91c5208d4a4192951f8108d66428c5918d23c54887415f924e24ccbc888d70f8e24d4499803b221224744938b8315aa197c586823502be0cd47fc86331fc2316c60c8bcb212230bcab88397008207043de8e329fc324d449398b711ae1f1c49a89330076442448e892717062b5432f8b0d046a057c7fc8633200a3f843a081c130593f8619a8a4f1496263c6988d5f120610a40448d9b0462032c580913f01623f82802c33517ba37f45df8c41072e0704725c0410e8238ce527898f25421006a7f811282bf18ccaaf97911ff217d4319963b02be30645f395711bc6497a0afcff9316e358c3088e331a62184c26b8e4b156e2af44d48ed90d221a4c3a0873f0aea057c0e084011745392e47f8d89108a503c3c94e33949e2ae43a08d89147307045d1469b983a2fac5d88e39180908d6884865f17061f1c3198927123a24cc49a869b046a211451c875d118e0cdc19a932d20fa135c68d8901157227546988fc11c6630745f58e31176138ce37a86128b4f30a42d38bf69a3741f46428c2b17f232bc6338bbf1826358cbd44a39961a61ac5868a38846b2c3411a869f14735aecc3342358cbe005c3ae8e030f2a12ac27f85dd046a071c4638337275508d6586865f010208d419a81a30bfa5cc234dcb0d2212197c56a87c70d36438434f983d26751a7e3af94491a4a01fc9b1469b95aa43dc2ee8545161a442432f8b83124e24744998935108a21cc43a88691c9628e42348d1b0162182c34f86cf0d364ed47194a3995aa43dc2a28b0d066e5cc42fe8a389a37197c3198d1b190a30ac5fc965d18cd28e6343833706e613bc51c94451d6e10dc3ae91412d36291c40c89fe9c97211456a90f70a8a197c19a97310162392c8a9878d1d6d392ea4b8d1b8cbe18ccaa88ab9156e2afc4c78a6f12ae57fc7258d1b18f2307c5d98bd11e47441c6034e4b977a2f6c6418c291c9630fa0d1d527295a366a01dc1a3074e5f3c7918b0d007651247534fcb983a2f3c7e58bb09fc32ebc60d8bcd1f970e5c7924fa79fc232ba7a5cc5918ca1ad462b403b83460e9cbe78f23161a1f1c6bd865f17060cd407c94c1070621cc118803b09fe380a791c1a3074e5f3c5c18ad5009a1f1c6bd865f124e247431983350d5e24cc49a93d5311e08ac9d0975b085206ac9de80cb08da4f64a7387991ff2135c7148f1512063f8278acab91a62233ca7d4e2998ca4d946a0861a951f06ac044434b9602028c78a41a38f8e0d2c6b389270346197c9914a1da0a61404b1a41a38696249c3e38d67034619dc99141a3924e068cbd049ad919e2fda1b9c337118e503cb5490f724cd068e3e3893512660d2c48e89272f220dcc0d189ad1a961ae24d6c3bb0d5e495cc50804d25c62a3c50e89ad18521ad460d8cfd09dd28763578bbd0d6a2ebcb318cfd14392a3e3578c650d6a315cb318cfd151d26b635785a70d6a29ec35eca3918ee591c30545a7995e51f449d41a38f8e24d4499834b123a249cbc88d670c66068c4d68e292be2))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac4948a550d5e1ac44f5880f19ba61546268b0d13fe27a47b08abb062639545e488a32fbe26fa586cd4b0d620cdc20983bd06b6030435789eb19ba31344939855016e13bc48a892b24be10dc55b946314de521c972937f22ad2956377833708260ef41ad80b701820d646a584ef125624a44338d8514aa443c21491bf249e369c4d48b9f02aa2934bef8a3f1d0e2f8a52ac9ff14aa14c4be84a558dde234cb2a49ff98862f94298c66b107a068407682690a6218b2433cabd1db22adc4d4833708260ef41ad80c106b2249c48a892b12521a4c09783f52a9e3b1c5cf81e5058a0a8cb88806b0b2e164c4ff873f0bae295433f886694ab26fc4698c3493ff0ef43198867203620f412d826925225d2423748678092219a277c92b0826307c27783bd24565d7a277c92b124e24546158929183a2e9cbcc84ef18361bbc52a86af13d627fc6bc8b0d074e238c5f08d1f1a5e342268fc06700ca3714063841704123c2cbd28c191572190488d4d09925624546158929183a1bbc493833719ba522470988c6961b0cdc209835906b62c345cf80c716ff4e0492749ff866e104c1dd94872b260d6c82c80bf018e20cc8ab81550102069c151924e89df104c4958929124e5e6419b86d113d6203c4ff83bb0aee0d6c82c80bf1066166427786030ce660624ffc92b1252307448a8c2b124e5e6436889eb101e0cdc6bc8b7f18321bd44ff88e31d1219cc5868cdd09de60624ffc6d113d624ac48a8c2b082643949eb80bf018e16642778cdd20b252244ff4b7f80961b444f5892b122a30ac4938929066e104c32f88c7245e3c2c9308599018e2cdc82c8cdd074e2f8436486e929112956209892b1252307448a8c2b124e30945d39799066e1bbc5bf9047182a295455b89a90d2634240978c1907ea553c7638577173e11ac1ac83a708dd342655c8d310ce6342496e93ad17c1295649589151856249c19b8a55118d342632086ef066e2ae455b8d3113524eb489f869317c2032c09783a71a6e366c1fa8ad503d62b625bfc337149a292c4d48d5f237d2cde32f84fb0f9a3bcc544cff12cf529566128e6511fe308c3ad906c93ff0e9c5f049fd838219543a34261907a19ac0d0929101da09842988628913f1d8c14d88068bd730d44088c388afb3d9c624432f808215f2176c847304d073e167832e82571bf47fe8613094e153a01ec8332eb90066161827480230034960400f99ba23e2006c00f001a004400c914f2ba2472a01bc2151b9500b689f86fd2031006e37e8b1280330064007800d00222454a1b4019805a5eb4007800d002217ac00c93e505da4ac44278fcf0e664f94006800f002217ac01697ad05da4ac49e886f5025600f401b801b11fe1e7455c967b1a6219fc0e7920f1cda488a176c7cd310d006e7e793d127ca1bd447f8ab91cfe3f3c9e884e70dea003c006801102560bb400d92cb20be23fc8448ab91a62185c3bb8d0514a900b67e793d1001e003400885eb003200b495887a9113e4f944279650913f003c00680110bd6006401692b10bae3f3c39993d1025602645bf86eb26ba34c4527873f166e4622016c00f001a00442f580190bae143c7e793d1007a00dc82f89ff0f6a00b44fe87cf1a3e621c3cc914101322114490881116fe228ca4c8a85075e0f146989223275a483a016c00f001a00442f5801913fe3f3c9e88a89005a4f9404c8b7f0dd63934760402d95120104007800d002217ac00c89ff0f6a175c7e793d102560bb400d802d0dea47fc684889f20ba12f47278abb157a395476c82b91156431c3a283092199227e37a87b50bae28346d18a111abe29445428907218e0ae482d88ab1146259c44f4d09a4ba28348544a89801e00440068d091512483c11f8fcf0022003c00693e29f9f00340078011231e5e722f5c00d001e00442f5918f27a23f3c907891d27ca24d495781cf244629eca564fcf8bd624d40e78011001e003401b86771f9e24cca8683c5211d5436006800f002217ac33b8fcf27c7073c01b91d0a13b1bac76e45eb801e00440068a89124e61720e7d2cb20be34da095d2c10256483c1de81cf025704ac9f1800d001e004431992c11f9e4f4401e80370c8a1904bd685eb229d04ae006800f002218cc7e793d102565eb484e8645039f483c0e786330022003c006803725960314094509d82565eb43198011001e00347e793d10c8a483c1de92c0825722549608633001e0044006803d006e04ac470967b125254c2095d2c102564abc495953082570044007800d25824b2c82f812b14ab34dc52a412b8022003c00692c1039e27fc56a92b10c66239c3ec909d07160c4c10a812b241e5434ae793e4aa1b073c960800f0022003401e92cb123e34e48a7864127a104ae23992c10c660044007800d006e4b2c0958129036605e40ea891f27ca36bc21b863b93aa27d424441cfa58218cc0078011001a00f401b92cb20be2a24a8693d10c6a18dc31d914f2f5a483c2f580192a2204ac0d981cf2982608cc2b92af24465f5448f909d06262dfc9f2838b0dfa10dc6c2901709115446007800d00224b04544950d27a218ec1de920e8bd71f4c2f5550d802218cc006800f1f9d073606181cd024952b6499914e9d2f1bf44278e96a2130eec0af48b5916a291ebe7893c916b5434523893d0f8e442445a94ad0c0d5436a92893ca617) (ReplayFast.packedGroup 6 0x4f43b884d30192004c4938915125624a4298833708263b04bb480bb01460fd4aa78eff0dc601ac66e89eb0d5e16342c988c710021cc42fc846f01063df4a0e877d8c56199c4e345f9882614c44948915124e0324269813d09de07942148ec10162028c00997691dfe02ec66e89eb0d5e0cdc1fa86e300d616342c98771118e2004398860f074e34dcbc083590416096c6b38f450c66412c2fc8c9111a6379a2fcc5f90dde2c322fcc90315722af45158ed90bf2530c63f45f98e7e1d044df81c10bf22ecc25f8ba88e630cdc3b88ff90e52512cbe88731305634dca60820b0b92135c6858613145e28cc69889a914ce2ae43be87791b56226458691bf19513bfe19b841307ea251403286e2827b04f419b80c9118e134c00989290a62104c0548ec12ed202ec1fa86e3128a1d6cb4c46e380d20b2437189ea9d83134c064801312520cdc20991f900d201943718fa48153079406484d3122a24ac4948337082602fc756865f0aee11acb0b8b9f08de0fd404280a924dd04f60648927122a24ac19b8413027a318460c8c6718ba079462d84292fa202fc3a8835b0eb60eec516cc5f1f162f2a4ffc3a706b504f6494891509a63fe40648927125614c419b841309de0794214813d190a2efc648961b0c8202fc1ad83a711c62fe430386af1db9134e06480150026245449583e713fe33f493396a9145a415a0f2c0c900260cdc2098da7014a53448fc413d9ff2026c19b83c909a604f41d3835b22a6082c0f2413da89604f46348bb12bee2faa09ec13d175e31148fd8be889a700540098337017e3ab41ad91f907760e9c471806905a60b1451086072bd204bc0a586af08de02142b488092cb6219c7608bb909a62fca760d29d156e2afc4d489571d121a4c5e64e899f16382e9c48bb290cf2edc5f884d38c823b720f2c337289607946348bb118fe31e463d910f157226d469886171cda032c5f583a7279e0d645e781f706261edc1cb824a83cb0cdc1e4813d175e311463691fb17d20e9c1be93cf06b20d6c5cf9830827b443c55c8ab7157a2afc69889a91db2255c3098617019604f45d58c4f1eb6312c9c48be5279e2f2209ed1b10d624b6c51886930d221d042d1813d094e07044cd8bb91a7a468c27640c9924e14c419b841310ce27ac0f284d306b60324bb48dc507ea1fec4634d0b9ff2342cb198e8918e231fc6278e0b221d3a264278ec5120e312463c8c6b1c172af476c92da9a1731846338ec518b51cc63988ff928963b046858bf918aa31dc7058bbe9a17342c7444ec197622fac7ac8daa9d1331146278be51eb6213c0164d0b9a1647ecbec4731976a1cc464d44d383ca352c43389eb124e2454495833708260eec1d384d32c1a019c0329313118d1cc662e8c4b17de47ec63d44d3866e104c1698b9f0412493c1fa95e916fe005c0f481a700ce3714237880d010a15a20f2c4d310ce27ac39881e513d6249c697883f1bab16643014d2fa2263372675c0c719b90796493892b010e14c419b841311c6237c339835920b201340f28b9f10660a8c17a82788e6313bc269886713d6203c4938915125624a429883370826493c1fa8429034e33ac1ad9059242620cc2c785990d4648bc9eb86e91f5a1cc431988df0ce611bcb3085c31b6e60bc8a98e03041634bc6428ca91946326c6338ec9188134be7c794332a6a2ae45258e7f1c2634bc6ea4e13976a325463d8e49186d34be966877699d70cdc1fa88e31413180c30385991115134e43389eb101e249c48a892b125214c419b841300d2019441a82c93142416492783f516fe13bc02583a711c2238c0a7914327ae11bc4639265010a349477d967b303e34ac26b86e9302e2fe46548bdd09a6326a433c927122a24ac4948531066e104c35789ff26d6219c78f86e131421b7c14b82c50526012c1ac927d1a120e9c4718d1f118e020c7be84ef09661d742f791490a76607c7fc94752ad614545048ca918ce31044088ec89413607c0788fb12c26138c03a4867a6b207941628867019247e24ffc6d107cd219e032818123f114c619b8413077a0d6c05b83592456352c0608b7f03ca3424162806b125224ac48a853113fe28247fc8d1f01020a8c66e855d0ec2201442288ff08260ef4915892920960cdc20983bd06b603049158d4b016e2dfc1ac81e5058a24ac48a85311a3e02041518cdd1a121d8403589eb0106249c2ae8805112234bc357892914123fe4586886719d6322a697d1cf173d347e19b81552a9e11bc7634d0980fe01f403d800c94130cdc1de835b016e03049158d4b0cd6342403f807b0e5e2822684c337118e3fbc3b080eb02aa25125bfc33708262dfa4ffc915066e104c1de8eff06b514c648a8413077a48acb19833708260ef41ad80c106b248ac6a580b71a120b1403581e5305e24a448a892b0a623fe44ff8b9f25920a8c3b08cdd2e22157440288451a3e3b1c21489069a3f481451f81549a130cdc209924f07ea116c0aa49ff92520ef4209922b2096104c494892b066e0ef41ac8531124e48ac6a589ff18e231840cd8c8a93ff0ef4209922b1a9624a4495833706b214c448a8ff913fe219c586cc4514ab234c63549ff9252104c1de922b1a96345c4ff88d3188927fe49483bd082648ac6a58d17124e27fc358872b0f6a5f7c61649ff8dde0cdc20983bd06b603041ac84ef124e)) (q (ReplayFast.packedGroup 6 0x80400c95c8a4cf067c0c2522389ea4856263853885370044117829b10fe0c027eec75f045e3f743ca520f8eba14043138715240b18b49ec8626a3ff4c0c6318bbb0c8a30f28fec0110e3218ac0cf87588dbb031c36e8606a3973f74b30888f0b8a189a8d8cbbf10922eda8c7c1ab122546261698208a2ff61e4c1947318eb621ec39891509d431d6c042887d1d4145ae9fd85030022101c225814b1d8d11c63ad858f260a11c28a9ca871151453e61986ef188145066488c790dde31aa010c02115ed44e64df873ea23708940fa50cd88960fba854c79304b61e6a7acc44b00213c1e0408f969bc31e4cbaa985e9b634fec3cd832b1bc136966568c63005a31ca3fbc795306a223a3d3cbe90d622faa3c3c6310c5613ec342432b835e3c1a194c75b0022622c8bf4323804653a203ec8c506720ceca6e40238766008c02f85990b1e166cb54807d083a0d64101807b0eba356425b93fb126224acb184265909232920e2c8cb18d501f6011805f0b32166cb5483b300fa0894101875f03ea071441d87f7260251020e2c7cb065609ca03ec07d0046017c2cc858f00f61d746ac8265018a0d5c026944107661f3cbe34171a7be4f5203ec02307660d6c1ac80bf040605c403dc07b00f905c6011875d118d01fe4678a3917da5ef4603405f87663fa49ce94ec80470ecc46283390676008cc33817100be01fc2cc916b294203141a781c480ff017c011817106760ce44629867076620ec195807f0b1e166c6ac860b018a0d3cbf0407f80be008c0b8883b22d60cec19c88c530ce0ecca50806b018a0ca402684f51b49017e011817106760ce44629867076624bc495805f1b8a0c8c41f94a105a6031403f4323918a163c2cd8d590f4d01fe41f832704f609cc026822909ea35643c9983d111e02642b6405f876616646e2883f29420b4c06281c480470cd419b83b3101e1e743e587d10f9e01fc2cc91250046017c6e294a12b5a031426685ff1236515c498942d0926232ca4596e1186a322c63c8bed23fa301a02fcceb00bd008e3e88599099e1f2c41d80231666017c3c380c5009a17a203fc7cf0fa21f2c19d8339118a36c4034858f0b36182c062834f009a1e9c41d832301ca552c03ec07f00fa0042191c7cb10760ecc3c4878504e20c8c90a47a786760ce446287a7096e24c49fd96309b631f3c3e887cb06760cd419b833907664e746d8883b1b8a20fc47487a729420c9c062804d0bd21e24072891b1eb215b44988131273258c4b7b86a69eb3020c8cf849f1262074a6d8c7cf00be031c66e9440892732b45dd8c7317ea303c63186fd1eb23ed20b8c05f069e0ce40638cdd018a02fc3ad83b330ce07140b8806b064e09ec02684f51ab211c63fa8792838b1664263806b009a36c20b8c75b244a01a42c79215096e35643c8804d04ed017e3ad8171244a017c9a881c484cb0ecc1ad9547245a42a20e2c3b3267e551c42188692429017e0b883b3267e1d6c66e805f10663c7c6e683612e8e416419d87a72416182c26384ab31461e5c43e8255256a07140c281a7093d05c61d9933f092605c489c891b19ba017c4198f1f26120d840c2905904ca127c0d3847089271f2c1d9933f10fe08a488d933f0eb620cc78f879b224a182a0b8c7cb219a0ecc008887d2272337402f84931b9a05c4ba38ec706761e9c2b18fd4a2731f2c1d9933f22371aa48548842a19b0ecc99f81c519ba528435490a98b32182a847c1430d55417e11587cb20bd21d643a88730021422637e8c748f171f743c585429b2f365c2b2871b0d4605dc43e875b1f122b14b278cdd0d51417e3ad9138a09730246108bef1c722ed280ccbb30f6e2e827fecc790f6e2f3a7f7cc6b0f6e2f327e7cc8f0f6e2f6a509c7250e4e13ec50980109f634c3c4894f93a45e3c2c46390f71ecf0cdcad74f5b874a40aa77fc6030c0e132c760c0c700d536ae0628d0b8ce24432684d10f1a8244fa586c6fd1ad2443a551c3a32dce3c7c4f54a2b83be3482400cc2b0132306a391c46308ca1c8c00847319c5e2032371d35f2d8117e647f82e91205145631f87408a1b1bf4a3544ef97f227a45f3433197e62fb43cf8bee83cb1194008413daf2e313a064cc5b183e560460340a9922a45bc3b880a30152031c064808303a652c409e40c98ee202a406381e500d202fc8b785ef06623424064959300962a8c59f40c98ee202a405f80c703ca01a42f783311a122a8c0644331a2de005ca4382050a1a012c1ac88e10a8104f63b880a9018e079405f916f0146021409e8d09290e012c1028359076e0cc428a86d10c023fe42778ef905ad13be3b8880f106a607c27898171e8e13ba28ac77111f245f4470880f106a3fe4c0f84f1302e3d9427744f19f2632a2277c7712a5e3e3c55c8abb2bd6275472a97750f3e228a0f2cf1f00d6375447c413d8146467c042877122de131c27893d70c063fe43578f1f01920d64ac9832d0096127c29f8b3f0f3a172c7d190fd303e1454aa18f9329464e9455c8abb06e639fc72a88112ff247da064c4c7246e238429f40a9a2de028c1ad835f21ca181c30492371e3e1b84263820511c2342477d808302ae5e2a051c413066e24a44958915124e03240098015027a1dc40f280a3017e02a41ad91f9074e48dc47088e300d2182496b84cf02963bec05dc08508dd028e0f2842909de) (ReplayFast.packedGroup 6 0x35c422884f18961d6c3e690d70f26135c6238c430dea028cc2b8bff289635a486840d78eda24a4623892b182e249c627891518aa2b9c5ba8b3101ae203c66e815d1892028c5ff8cf115722aec55f89d51cfe39544ab901b1e725f546258bc9188a37cc3cf8f8d077650cc10588a520b63d141818d2d18864adc0dc802501a62eaa06bc92b182e245462a80d71fee0f9c5ff8d5319e13fde06b891518aa3114a1988ff1aa72afc4ab8ab913aa1db44948c47124e313c49589150146406c624879f1895035e3b68929188e24ac60b8927189e245462a80d715ce2dd45988d530b9e175405194a517fe1abc6788ab9156e2aec55f89d51cfe26a472a89571892406cbea8c4b255a3114a1990bf0d263fdc09d8139094e34b487d8a1aa037315460b8bff0862615c5d5938917920eec2978f452fad3fdea1986909aa71db44958c17124e313c48a8c551252035c62380a3294a2ffc3578cf115762af472a8ed911560c4c5e483bb1e8a310c8f886331b691db64948c471256305c4938c4f122a315406b8c2d137e354c62487b501462ffc3b68c451fee52948bb90630a66406c4228d751f322f227fbc76d188a245462a892b182e035c4948d5301462ffc8aa8927189e30b462487b50eb626fc40788f31d9a21148c88bc91d7e2a046af90d10dd249c4396c72d1fed464641a80a30eb61f3c91294870f260a84406875109624642766cecd19e145de0518bff1252311c4958c17124e313c48a8c55294a1abc831884519e23e6455e8bc91db21f3c4fe91f11ace2eac3358c42a0c733cc3ad96cf20c63fda7ccd1eb1d9633c23b6c0d71f3250cc4938929137e30b4623892b182e313c48a8c5518921ed4051915517fe434455d8abd1caa3b6489c86af11f2203c72188a310aa1db27ccd43301ae354c4938929137e311c4958c17189e245462a8ae716ea2cc4299901b1aea2f2402783131892028c0d08bff2b3e3edc5f28ab715762afc1c58e85135239544ab8211217e38746ef88ab115a21544108f55199535d63e7928e9aa7249c49489bf185a313c48a8c552faa312c622884f0f5250cc47f8abb1caa228c40793e529491db64df8c2d188e313c5738b75166244e43a290310d6e1db206bcd75185a4c8c7cc97d5188a312c2b98ae716ea2cc4051892b12522ffc60b8c471aa62f94928891518aa1bbc7db8ab9156e2aec55f8e7f1352395485f8927189e26fc3d4884f1e5222ac15c8ef70436137469689650372009406b8942a01f45dc9ac4d53866a231c9918929188e24ac60b80a317fe35d47cc87610ec6312403d8927122a313cbea8c451896315437784312a1e3b140798d529aeb4c8c7cc97d5188a312c62480a312562ffc60b900f2f020e9c49392dd1e8a313c319891528665f4462a8431109e3b146ba802ca01f4c8c4948c471256305c0518bff1f325f546228c4b17ca403c5f28c171e262f241dd8f452fbe5f5a807c9d51572497c48a8c549aa3354474089e89f333e649914ff78ea201ea7ccc8330eb6019c051892b17fe305c7cc858d0aba15642af88f9188a24541fc943318aa43442188ab7134a0f4c13e933910fe552c0084f99906624ac60b80a317fe1d6c034806726225edc405880500260ce4b06827d108a21ec1fc8c55086256dc4804ef587aa1a644cf89e6868b0d1403d4ac1802e1d7c807486f91ce1f4c49e40b38c823bd204ec11102260274059486d90da21bc0084261866a0ec48159291158209827c6c79f10a25b4445140bb810602ea704c33707e9347e6818e8a8efb201c2e0880a88df21f47c6445f866e117c67a846e88bf365c19b8085053a553c1f7845905fe450c22f835f06b64304463877d041246243b0865f00d23fdc6a585688efb021419b90c1118e18b410491890ec24d3403485691fed117e19b954f053a0fbc22c914308be020405281732ed2347c32f8fa31a561c34860964c88df0cdc237835906b62e7c1f783f5034e3824008446f9b2e0cdc1d394e9173e0a7c1af88c70ec201eca9980a507e211bc00881af0efa0caa237c0831f3211baa74c3ef07ea4f8c0d3914300223e6639288e30c55382605281732ed2055432f871b2f024cca6cbc3371f32101c1db8b9f06b60fbc86683f5088e112400880a502e65da48a181550cbe18b46cb8e089697184c30c86eb1695537691f83530c0e530e2cb8608a3c311648f054c18186060c30354ad86261edc1255499a6be48baa44d1eb185551ae041808508d91466bea85190d6231da80ed01d26b9518e4958c2a97175f4c92b8c548a5f057cc2b87d9066a4f3c9ea822b171606ac103846d15ca0bfc2978798998b33149d05437abce3244645901f18694f96bea86af16622dd45738c45189e30b46248c4b2e06028c494892b122a50cc5ff8c47137e305c62a884f1dee562c55d93a51caa06e40df93e4a86724a448a8c470dde315289cd139188d50b60658d36a83b422c61f53e5a0b660229f1c3f507de069c23753d1909e27a29cccab924bd4e06230845f00214dfe3938010a6d72a1c39f51c7a6b2471c1b653598bae27f2989c6d32fa902f605e807aa60710341f74cfda4e233f403d5301aa42326296bcc9b18562fe45ee8f1318254b2e19a83a7248a02040d5823701114b06b8281d2a56b0a7cb7d52b197d63ed460252af984230aca118c22a4df4f0c04092bc8033))) (q (q (ReplayFast.packedGroup 6 0x43dc35189291e16269c0e3892b013251ac374942b0cee46d447188df025e12e492885f5124e61e44629261070223e41fc941f03ee543c6518c7d1816317c5db852917e1543e04c907d0c66543c8ae8de6aa1f596455b89a50192543c6068f3717e5543e55b89a515722974408876f0f6a0f545fe525189a624a449586d1124e02646128c2318563074834950f2b5a439478586731832305494e85d71576395460f881124a1543e269892b124e02646159069125230746118c250da248bc8e08c192b5e4a742a28ab714de492c60f511f993a328c62f8c93187240947c786f50f52447cbfe4de180f61d7404c91c11bc212c47b3550d8e8a3b54736423b85f608eaa76c84f30a553a621b8036a993581c64c54b9994e30a45de8c8326b230faa4ac88111060042a2acc7918fa204463f501f8d62407a90fc33b243d50de3778f52a86724545c553c9922a328a9bcc57704314d3619a833b27f626729a4c54926f14cae6308bad18b239345e553238a0a12c400b8fd51f454b6e5d2865518094ab627197409f430e041bf8fa1002608da913c6270c5a515c0d693310c1148165e38bcb1be22f4a8aecc13177e457461551fb887a33e2077cc1b0862300a057c0af00f500e60778038a3372fc46118c7d24be31ba86ac3bb06b50abe1578c6a99a7199c3e684fb19a6171c90250359706332a807c92918093fde19b84130bee0fd4052817316fd3d965ea881917a13d16044919b1a6d3a2660284312cb5397637e90d0849307044cd89fb04924d226a9c42d085e0fec9e44c518626070442382ed300a2a0c5468a6f12ae1fbc1e59388965f0cd4a4e499da6561e4a4cdc43113f6256680b90fe919b25649ac489d83820e34807473d9db24d62395c3391aa51afe1dc96908c6f468c54391ea85d70e4401b427f8e822cbc39f4219a8aa4c8c4948c5111a6525460f827f186a4c8c0518c0718f2086464397d518d6345c48a8c91228227ec55c8abd13aa34c476c82eb176619fc31b96650fb24eec02497d10c6a3dc47b292da8c6f314446993230146525463c82192faa345c466827f186a2454648914105d62ecc6358c07183e27ec55b89a90d2604ec09c8ab91cfe321c44a8f0f170a2bdc13097df0e565f445e887772dbe40d2175c8d30c9a4ab210ccc5111a64c8c31b8c5111a609fc61a985704321d6ca4a8c1f119a22547538bb30f9a31e45f691fb18b6199c27d8db500964f1210ccc5111a6525460f827f186a4c8c0518c07119a225464497cb19225b84ac28cf1157e255c4948c790432615c5d98e890c9a2f441dd8f450a5e516c064421998a2234c63c88cd112a5f2cb7093230146301c6449495183e32446788ab714de46444d48ab91cfe2afcac28b8516822bdc64397d518d6450468b9227269a42fc70b869312ca152c2a48ff70fde04e46738971113a086417546bba006032213fcc512646234c13f8637922a324213fd323125209fa23dcb271ec109fe9918c5111a6435405194952b0a307c4668e5d2fa218dc54b8c07170a2d0457b8c7928b6175c6df902315722adc55d8abd157e1aec35f8d31134a395476c895709b61d140dc8d2d027e0fec23d97c110ae1cf209fc3d507a6423409f899b133a252c13f894ea1ab3144469932301465254ac288cd1cba5f44343910f157a3b64a5c8c791a2e468a72ed3231256314446993231cba24a463c4e5d919a314446997cb1922307c99180a32b0a143c60388950e66175c3249433286e31aca6486af0d761afc72e90d115762af455f8e551db2255c3a281c1176620f41308d750f3a2fb45e88b271c860e2c42091ea9cbb4c8c4668c5111a6307c0519585180e2e145a08af7112a1ba437c86fb21aa1a9c6968901025e2adc55d89a51caa0f5472e88a8a993314446993230146301cbe58c91183e23342eb8649286e31ac44a850f2866561481186e921aa240455d8abd1caa3b648f5935917a235d45d950d5908a41ac3ad8fa90ea243542b3807aa047408c868543793f61bbc3589022a8671cccbea91411a2e50da9f2c0d5072239b473c9012a143030485053c59512189a91ad2350d253e663e18f98a6db4b54681951aa03f1bbc80f534d8d621bbcafc92350d2143b68768c14919b31444669586a6932ae44c78112a56f24ac935cc2524d64342466cc5111a62334be78c8ca55b307cac2936ca52b0ce419d807aa323205c14187ee9fef489c3ba86930d22385c09c813b0b52152c7fb51778852369a6ddcdbb11b9406e06083a506b53fde3f788171435314665880d6827b1f148bc40d7a64631447fb80d718aa5f2c62840d7a646464455f89571576395455c89d522ee314406b8c4d109223ec09e8929188e31242be80a3203630b49a492518f6a228a8f5c7c323d546468bb8c1718a2035c626884919e239945ff8d4b188a1bbca5c8c46a0834a747659040a2ef5254628413d827a314287dc5c7038d04f6991892702793e0e9ac81c10d121d12766cecb1cc904f66258c49189e1e7c06b857d027a4c8c0518bff2faa31146268ae716ea2cc448a892b125250cc62a8c172b16311ca648f6108623b3455c8ab706164cdc4d48a6f1a423e0c70b50638dde610a7fbc927189d035e06b93229ad31bd406592949aa70cdc19d9311095a01ea3b6d3c5182d0f9e37592a881af2454493892b125231546278c170eda) (ReplayFast.packedGroup 6 0x32546aa8c20a32f0e5c8cb514d872e4532ae8cecb1c8957261d9841aab8b31d464186eb18c949a69348c76a6031af4980526998e231b46348c31109e49a2adbc6eb0bae468c3a286b52b0156b66388c7718da30c48968c56ab47329c6578c9918ea30fc5de8c650037191400d551f91fe562ca8f559f993231d485a8c3f1aa23192a87c0e7177141265d48bb12a1e41226e9cbcd1ba631b2ac8d87b195d561e5f78bd31842464c604464f8a66193c6234ff39fe6189aac0cc83185207045de555f9c8a39a460a40ab815603ea8b2d165185155466198c3117522f8c60a954b8d6a4276320909caa8f5f94ac886171be203545d4553daa6a275469895971be2412aa9acd63174e2f141c88be0a2b345645f35531980a2fac60e8bb1255231628accc6518ba30045e5915918313b766198c2f1752305476e8be2aa5f19cc10c47518ea23e8c03d55278dfa2f9c21b8c18969734c45a55521992a30246368bd3176a308463d8313133554763778c6caa232f3c3778bccaa1f2ec43778baea99332bc6088bf718ca2f6c9f28bbca5b73264aec8e8329914ad6b399888a1934324861807a9d4315947505225a44a2d8a883d2db17f92d0e5a18b6f00f543d64278c8318ca441c61f4147828e01ea6dec0992a9e4ad487a434586860d125b1c01110fa36f2331c66316c52dfe0c08f1f0da202fc1628b7e84c3183c39986eb04c251daa4cc75b158a1cc2a38c8c5070607bc92240e781ce0862a32c0c30da6181a130c09918e1039e33b80c50c12098407393bd018a0ef433b92551ace165ca32836111ee39baa32c20704d250ae37b806aa77b013c81b91d090d7031443540e781ce098433b83b111ce1f7c73789290a594eee0769136a69f43dc5998905100909861308531925639ba130d481184a039c65393bd18c24eec5eb883d0a6224544948261195231fc5f9838b269e1ba4377800718e14fee55b8902a69f32a464a8bf3269e5a347418cf6a77b329c971c60f184a19fc2988c0d122a24a4654947721a22ae44ea92e3257e5712971c0e7192a0cd4bef977481cf039c88ec9291cdd039e63f80e70431066e2128dac81cf615c0738c61269a32fc0278c711916066c8e850938cee01d436890e50186003a073d0930f9a41e466980e72779424e3359239009e086481bc3bd0cd6495409687538ea63b0a447c88f0f02039c3164db18d5e424a68cc3b10cd640dc66385031b6206bc68c88c52ec136c65a1911c9a3319ac6638503206e06bcbb08d19067e0d046d8441b8836127a88ed3fb0c4a3cc2854c5770b69420e03f87de9f934d7c30186072856132c4454ef1818a4612756c67310dd37be03a94968fef1fdc63d4cd1926601fa3fbd08319091a960df87448be353dc262c8cf2b4d125e32f952480ff01f410c80750132531c41d807f0f3a1f6409397952f2239bc1dd94971f1e50747228a811abe131488e8fc10dd248bcb83800688af3d4c24b8e508347531c0d18f8f283a59447b68c9480ff0eec03f4289a25a1ed464341a39946115c654407f8512521c04c807504321fdc2da883b00fa24f46b39257197e01fc7238335040e0d6c02f935f0bfe02fc03d855b3016549c0d18fc91bde547203fc04d10762744103935f00fe5aa430585dd00f601ac2ad980b1f9217c4b3196230d4901fe04c94710c663f04bc885ff21ee0d6c35183370dd201fca3247f7843219bc473428980ea20ec10c82892f2a049c3378d668b6b197c19dc8e7078224f2144c28900ea026403e97911076086419d8fc1119e322c6488c87225a495c61a44c58dea5922144c075013201f441d94c7043232bc6508c8f194e32643cf828903ee0eec19d947128fa1f644aa85b51ec10a2603a807d013220ec10c85f50d0e0cec14444978dd2135c8a44289994e323c64c879f194232bcbc894c728e23f04287929d15722adc52e8e7f14de1dbcb6f828886770eec04c865f1ace51240938419293101f610c807501321f3c9a692390c66197c339866f009a44241dd92e3298e20ec49e9507092201f413d833b080e525c24b8ca1191e329c6418c3f17ee304442485d70f6a3cb224bc8cf18f2316ca2d807e8677125c19d8ef0892f51d4103935f013201ec26284970c1612ac35196612151125e9af80c70bfe01ac66885f1301501f604c8327092e4d7ca3a87f704aa0d64756836100fa13147b35475918a3bc444744919c1a12449ea541f8eba1a8c4d392b926db21d43cc521d97d648745f3534d8cee0f148e74cd399a637a2928c075223f026449e44c58132156c26250e1918a403619c934c9e8b18ac8ba81249d1330ac6428bdd201a31026f0d1d32b4534961d791ce911f1d743af807a8d3f019c6e294a489a73f24351407580ea0862262c4d321c21a7c26244f18a02380a269c5c1111e5de40408d253115115e6208ec9193501d6493845727ae19cc33b804d09a6237c368807511f24704ad7858f107e0b4c47182cf04f6377c40785450c6648bc928892912560264b54923d1b6e391c6f0907d09e24db487e986f223d01d622b93d70cee19cc02686d109a64704ad788e311be48bc92889291256249c04c88f506ae5aa4a52834d0ab6231c03d81ef288a09dc7a28ddf09e251d4744981f21fa01d4985961288af134cad690e50ce61b44a15892721ee269c35184570da2134cad690e50ce6)) (q (ReplayFast.packedGroup 6 0x571c3014737ac9e2ffc60483b715a90da65d2964f17fe301435a8c031ada2f0c44a86af18122b6c5b48b2517fa623488380411f122f7c1c883691802527c82088ef181621143ad87370c1602c4ad791c90ace159410585050f351cdeb278bff18121d6c463884511d22254599929486d30e4402085d70d5e3c2c91780b1097241745068a171b46357c4ca89bb14a2044c0878737088623fc481885506d2441418782509f132ff4b278bff180a1ad460186af1f123c2cae3922e9f13301435a8c030d5e3024600904118161d6c86490c324e2159c7eb8f88a083204c8204f89934e071a6b6c4c317f63014b278bff18120f043e7934d15aa24ac0268c110d6a300c2488c090f9e0f0456a934d009a541c47d8895215230048838c0517be527c01188ef108a2124605875b1f124c8c3c948ef8dea018c72744c391f62254602964f17fe30242618bfd0f9a23bc5d28a0317864e548548d6d17bd280e6028ba5112a302456a823f00962cdc6008a7b074e2f7a477d8571811130e602964f17fe175c7699643098623bc92e960e91df2b6c5b48b252bd6301a261c50f180a2254604964f17fe130c9a6988d2c86175c5e18ebf101e0c4c769847311f61abc56d8b69164a295c4ab893d180e57ac47c843b03720fe424344c3ac86593c5ff8ed3180a175c287847311f622546048ba5009a441c0e084c30f9e42a460086f514f61d145ef8a4b075e357c990929d1d4a302a261c5d70a1e225456d8b69164a2f0cc4695031d7e010442b88ef14ae285cb0785212bd6280c26148ef872e0c4c0e0895715860afc4778402ac87593c5ff8c050bae143c44a86af18122a145458a111db24974b218ba503821d1437486f51802197c9179149097248e426b988d0a35590e2878c052c9e2ffc604934d0cee013cb2983b12c861d140d98ec2aca73024b278bff262f4d349de525d8a1e3014b278bff1812441c31e934d1802013c81b4ed3980a3b4c6038bc310aa1be42878c090f6a540c7268a81174a357c98b8bdf1a32300431e925c9da7301437c85d70a1e23ec44a8c090f9e4d348548ba5220e30040e0925d1da5583e37d9800abd71ed42eb8d2d301222b442b897100ed334e3e68cd2a29705648a54e7b8dde39ecb3754df81e644da7afc6b51ebd36767a98ab91a6239fc30d8d9d1b9d3e1e35a8eda9e9b3b549ae4edb8dd63b6c9ae4c09980e598c6044db9875e5122604cc071812249cbf44c099826583c6048c0d1f0e213c6088db918063d34a6f8c010aee596aa6fcc09109e3d34b078929180a301c9858bfd272a596a7a6d60f125230144958bfb18122f7caf596710aee3bee6b68ba49b733e1c608892b182630247c38c111e9a24a460286ef0d0e30344278c070f3e583c56d8b69164a2fecb378ab9156e2aec73f89a91caa537c82d84d72ca63bec5e195eb2ef60c4cb128db9104620444558c010b9e1cec27386910d26153c50f805d02660412b29cc13180a18cc7c38c11181a213c603879f174a441c3208c010aee452469c95eb2ef6012c07a88110e5e302c2dc900f967e55927a6cf871822403c7c38c111256304c3778c09181a213c47f8ab91cfe27547c38c112c1e301c5fd968f174a594c2bb8c011e9a38c49ca8bdead1f301c6068c091f0e304460986ef109e23fc55c8e7f1576395455e8ed92d1e1adc5fd94df09ae1e7c82d8d312c1e2b6c5b48b251df62f0caf5977b0626589487c8db9104622ac60090dd12d23eac2739802ad1f2fec6048c13109e1e7c82d8adb16d22c943a0873f038206fc0dc85cf174a34b477d88a51786208cb1290dcad0324ac60854eb8cee239a77dcc09182659c4601946f180a249cb378ab91cfe30344278c0729be37cc26b820b1df615dca754efba8de0f146048f4d009219fc3ec853f1df602149e156738f523542b38ccbf2fa959be377951e8f671ecc60944d3a94a5bb42af84d2acd34a541af5663922a5fa2b2ec6671b6a012c74987cd09f64f143a692e0acb75e0403a5653981a213c5e187b7062611cc56d8b2511fe2ae455d8abd157e39fc72a8ed912ae5894bbd88ab037a4e244119668ac9f17d410c564d914a22a43df85d89e5f10ec797564790ae10e448056438dd21bd481c8c0094a71bec529563b8f6e0c4c70e91a9238a25c403b8ebeac6b1d743af9532ac371e044e353b5a76a189ab09c07b015d58360d693da9d9b204c42486ef1d9a3912b03c4d70dd2189aafbc65f038d57c664185d7194d286eb618a1aa4ff18f493f5067867a419aa71c36329c51846a9a8610a1eb43d4657452fa72a14baad8c8fb2d1935564d18d54aa8f183caa3550d8c825432194c017065138863d48e20aacb02fcad840b394f602caa4cc3632ac925760d4895c939b0cfc4e651878f6e461a11cd2950471420e43d9498804f420c013413d847e04f2a01c6531a8d2636320898ca423052cc3e411b8c82046a80dc335203547863cf92109eb70cf48f04e7d866a3d6a1a0c87b1cf90566a0180bf867e056203dc0bf00f505160a2807a8297052c03d40f381e601ea05cc0b900f502de05b807a82a3054403d40ad815a01ea053c0a700f50296052807a82b30d0403d409b813601ea00ac01502b1055600a815482b700540ad40fb802a03ea009c01302b1579e0098154abb3004c0ad40f7802603da07cc01301f135565e98bb5186e) (q (ReplayFast.packedGroup 6 0x58fc4388b57066a0e9ca92891d12663d94769804f01e23efc88281a10dde1ad476181c10caa392a1b8c02b2192540cb1f887116ae23a404c97d51f7e197c499910506e2125c91786091eca3b4c357935f01623ac4784958f1d86070432a80410226263c4fa8a4f214e1d0400286e91d3a4e7c8a484b300f53c2632f8d7a9d6321c4bea802b2192143c5ab849701e2540c47480991f7e233ca62437196ae00ac8648871126623a404c8fbf2a060dc47588ff50be22402758c8712faa197c40781271af53346093979486e32ae41b8898f0056432443897d50cbe026428795032c7e23a48828db91eca3b4c66893bb226e3b0c32a903a99a323a4a81802b2192026443897d50cbe2ae41b88db91da63d94882898f2c7e1824058958f1d86070432a8df686e321c4bea802b21922d5c24b950311d202647df8ff51fc639fc4ea90a30056432443897d50cbe3d947698215260e3ac41b8402baa0658fc85188e909c63d7c7f1802b2b7e02647df8ff51e122ae473f93071eca33448828a7b220f47247614f0991d202647df9107120500ae5ab964311d23d7c7f190a309c6540cb1f8b570c7a3c240158d311572361492e4f5fa146143ca81963f16ae23a4a4f83a72bee4414b2f95bf1f0e07044688ec321263d7c296804eacbf23a4afb91051e120e9c19a949f2146138c04c8fbf1b3a59464678c889e131bd43758f08abef24cc5ab510796ae23a448e8933220e3efaa4fcb570c7a590aa37c4d70c4d4dfe392937ea147527c438c8e916ae232466c946f2ca221144748b5710e23efc4648cd92bee3f8c21b8901157e255c0af893307120ef488288ed21463b0ab28c8e911923364afb8fe316ae59447df8935126658fc7fa91052cbe3b0c0e0838d2cc656fc92f8abf12ae23b4242566396ae23a44648cd90f8e08644999105126a58fcb288fbf2bee3f8cb2f8ec314f64324278838d03823fd494a88ed090a27d4a7189d5268e618c065807b02a202bab2fc8e91192336410c8b570f8e594e1de94eaaca32d5c47488c9123a3362b21c9332209583e72c80f306fa1d743cd503b819603b481d8ec2abef23a45ab88c9281a3362a81c8e916ae24d44648cd8a9f71c7c38d8010a93f321c40c8c92a8df24d4b1f540d874e057a991ce831b414b4e422802ca393235c4748cd9077a4722949d4c524bb24747df51c991d2336410c8b5729d63d5c49a91858faa013c7af5105a20a31e2883c60f0dea516c882c81918f9432662f881918b5424e62688191891410661c881918693b4e76994c7126a510c66c4f89866a5ac2769ced30712531c7c48bdb18520e641c58cd91fc6057c7ab8c99009e30fc0788f5f18a65f5448e89331f7e320c0d094f71ff6597c6324f899da60e24a638f65119e307c1cc838b19b23f8c0af8f57009e03c461a8c87298e24744998fbf2b4e31e40d0965118b53d7e06286770dee24cc8c24ed39da63d9476183972c7e3b4c7618f65073a336449a94c69da7531c5ed8bbd072e0e74614893519b13b0e5db88191765069676181a52bcd3b0eaf981a502a9393e102835e9c4f1cfc3a085811c4d38ae2cb84ce98131c0c21d890298070ec45684af18cce13ec49b93c500960f048e74005800a086224cc75b219100166048499000a25ee9a687b3b0ae4ef2002d293125200121b4d3250c19001600283b717f60eec91b838909322f7c1b48c0d124e4a4a1b4cba5180a07045e183691812225418987b318022cdc5fe988d220e01049ac8a4f14ae263c4da8957022225ec73847b394f642743d9400598122b545fe815f181a51bc60285d7220e2e9424c8bdf06d200145e187cf2472197c6008af1182647c437a8a4f149634c46af8fe71f7a393c26b875b1c552bc61b480991242300c84e8bfa800b302456a946f220e30145fe815f181a2e941b487c3000a24544908c1117f60c4c96988cc800b12646048ad517fa057c606800512564a4a002cc1317be0e443e18c050bae30243b88adb164a2fec83e8a7b27123b4c00289f4893330247508c09074e2b54074804d1ebe057c19a835b2a2e0b4424c865f17fe2bc43e793d51c1a12445724499874e545c19a835b05a22b5491c8209002e2ffca7d84ce81d30e9c56a8335269a19dc062886b22de013c09482d10dee3b0c074806b0932075449494a89ebf30247af8f891d42182a7c9c3a7066a0dfc69b81ab25f92ffe1d3833504622ffa7c4cc09074e2b545fe815f181a19bc60285d70cbe3004319833506d217f41ad951707f20b449af8f1f18063044375873f149a2a9c96988f09ebf302475086089df70e5c7384ea1866a4e4c6b6c8c718171d7403d4bff86fe34dc501c1ab01f123be499965c86d351bc1b447379f5201ea1b4c369181a00ec6044369980a593c5ff86af18121cdc60988ef06d21b043598c11180601d43ad8d6d106a280c5ef90c3281a3a8493885672c5a269cafb4a03980a1cdc60988ef06d21acc601964f17fe1b046088d6d11ea424c5d2807518121d6c4958bfb112a1abc6058a7b178630045018f929adb301439b8c1311de0da43608c110ae61abca524c0b9826301460487cf269a42a477d48ef8d5e30240ae86c30d6e304460180750eb633744638b0925291cde60280991ebe300a261c7c31d7d0da62618bfb2d02130c5fd8c052c9e2ffc35786b518061cdc1b486770c0e) (ReplayFast.packedGroup 6 0x7f403a8c770f3a42042eb88d318aa44c45df8655219e319c4958c2b1d120c4c4668a850d5e3b82867c6eb219d44c649586f6a19f32a45ee8e4d28c53bc6408865f1882175c5ee804f206e2efc91380410caa135c2908a11150a24ac74441fd83fa0264b708ef1119e532a778c1fd01323bc20fec1fd18a542ce322913e83fb07f485989212995431e32a86eb218e433a859c1fd124244c20fec1fd123e42cca6581fd123e44c646796e0a167247c778d6e1119e32820fec1fd18a7594465041fd9cde44c485987cf0f3a2134bc881fd0e6b2f6c2d7c8cf17a107f6a63804f1de22c2c5cc8c75191e30fc61488d30bae130c6298a8515162a3437b89b514223b644ab9873177a49dca5c93890e6a07f435b86b30b5e4ec2778cef121171ad42514ef19bea0c4c77897db119a422a778c04f04321bde1de86770dee3bc28fec655229946deaa18c9aa26339bc85191312c3a428a8c5d61d2263211cb2850b5986e211c61c50b39cde1f3485196510f9a428c423961ca1473264653884719413eb63378cd111cd3b3e75096168ff3430c3fc833d19fa3e8c9af8151052e103c1fa47f98ff21b4473747f9a1861fe47d1876124e2159cb058fd7134e3d9ca178fe1038d1fe605f88c71d9e1fe4b1695af0ce64ee2767d11d0932430c737965b00f6495c8e08dbd8932430c04c90f7099e560ca6f80691f5e3eb4b174cfd867a3e8c67e4d71a16a326267ece9d218633f40a88f5b0d5645f400894bf1d9d33fe5f58c85210233525c3c5d7253d22fe3ad88c7252a40342b38501117e0392554caa92a9e1a9c35585bf00212aa60a78cfe94cb212492548b3981225c48e191309003377c0d146d38dd61bd4400437994ca4f42166cd4909f615041bc88b30f3109cebea867304e62f8496e965b316d09cebea8673184202646158363059a2ae44ea8e7f04e6306465f92572a6a2f1410a9499000a1b4c3e988e729ba2e1c26b8dcf08be308a369cc21184a41b4bdf42cd813230acbea90b3214509ce04c8c2b2faa34c41399795183a1bd4166969715522e9a139d7d504e61b44c5b42cd984230548b79671174d09ce610809918565f54b3582730dea307449498b684e734c43698e7f13aa0d8c04c8c2b174e03548b78c15099619cc263806b0c0e4a5403d8dbd040a2fec6b891fb25da0d6491e953504160b340938272a2df138c3228fe68da7026461580c70da6181c7f086330cee19cc60e8ba72f0e30526dec33706c60264615918b247e45bc0a48dbd07e1462e2cc858b2316480cb56516f866e0d8c91f806b22de521c1498ba7178a54d4adc80d52d09462e2658c152e1a307a584d6d525ee2c22859cd4f1f6e240cbd284292daa2c262af882f0d9e1aac5848150a14756c46154d7187120ef48fd8ba69a970cdc6a58fe10d8e5e546b89445309202924ffc33513fd3f7605890b29e532f045f191eb17c1340e2eb950c912339c48db89b28e2b340c67b4019844a006236cd3312e7a133c30445078cca1b7490a804d0a0e4b8431687150e321d24a00801122e24cc41d383351af61b643ef82332c5658d417f879a8db3089c9df82f104e2081c101806b099203ca283c9290cca24dc90a891f09ae141c6bd88e71ace0e244488fdd0db23ca4851923f08bd428e48f86651af624a46b389372146233cb1e4f29af42001483e957725b662dca0e8e6f07fe538c79495869fbb48bc28e91709123199428388e7241e140c94a8891245e45c4267835500f616447ee91fc9123199490792950db2133c304944500f5141e3329215009a23848c594010c12180c99285071d86224475087de91230cd4ac9971d044e088ca7a4507af2a1b6498286651a56032c9928929123e238449b804d2666020c040961b263e1f7cc1685073142081c00b8005047a09c492e8891039e021c404525daf42525c7c798b7071a5704809518ba42a449425586d90b224a548c587152c36231a8c5c6650dba24dc69597a323154856332883d04324954a0987490db244948a451c982e606928b1cc5f2ece458a8d3cc2917ee32645ed8d1f1e250bfe17f9558a30b2f4460f8b2725162dac45251078f9e37b2882c75b1d3943267348ecb9d9627a2851c9331ace35ecc0f5093983e0014ac283ff2d3633c455b8aa7134a556c820c68d07a93fd63ae80f29fc712e49634fbfaace19dc1d8893511ce3d5c8c24b5791d2232466c910716ae23a44648cd924ba23a44648cd92a0658fc5ab8fbf1fc63fd41c68933220a070447695032c7e428c4ad96509f7f00ac8208b5711d2232466c87d31f7e18cc6bd4fbf805641045ab88e9119233643e988d1212619cc6bd88e9119233645ab802b20822344849891d1f7e24cc88281012a0658fc0e090c9234e1bbcadf86e90ce61b228d3c02b208223a44648cd90ce62d5c882891d1f7e469c4758740a34f540c015904116ae23a44648cd90fa621c45258d5f1af6353a864c8e9119233645ab802b20822344849891d12664414a81963f1f7e432453d8fe30fa6429e3398d7aa0774dfc97a91a700213dce1dc8ef09ecb10ec7b94f5f89e64852769c71525e93b0e38c92b2805723a401594409c97165c9324819874a45b2015c02b21923ac45ab95252ca221c428780f111d2392ca818b5710324a4a725ce4b00564324758c65f0431392e47483712b7e00ac864850f2a06))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc690924b000a2efc14182850a92433c8638c669e7701d472f892b185632146548f3b171642a49a68c41009a319c7fc8bbf0bae0704a868bf9075e428e69a8e0d05e64c8279dcc8519522f7479d92e1177e428c8538c40a147428c61550cf985632146548b371882428e3e194892103386c5454f3b97ba30ac6428ca91e76362c051883d246e41f45df8b372712310470d89f89e7732146338ff901461ecc5f84e5f83f2047448f9483057707e408e891f125232ba08ec11d03f20aec6338e5f2f7139de1fc90289cbf04749c282bb85760eec8518e771cbd1c8e39183af02b23cea601d25704310aee15d8c0303f24202845c92118454206a418f81924237d2601cc031cbe615c8514c0398063e0404c82bb2102422c4678c6b176642745f65081ab520aea7c0c2bb08e660e2601c2bb08e623a449e8e5f214607f4601846308ca00449b383751cef2b5410c4c03a146397c42281fd1806012c4898e771f0258d4b0b4f81918a0e1c804878f11c62a2273bc8450f2613d405f88c68577397c85181f91cee0aec5c982189de31c8c9ea4e77813201d465742bb8576245472f811d214607e48408ff91256615c0518bf1977e19048ae42bb97e23284425811d2b8a31d40fc8caf03fa428c72f94c71cee24845fb8c2915aa0e243398c8f17322d545858c8330ae495c91b8bbd2b022f6c7e793ad213a54341898a2f146e1adc35985cb14b6276c4ab92f70a86122c15d8f809cef31d45fb8c830d72615c4908bbd213a30a272fc11d219e24547e090a31cbe39dc98b82189cef2fc477890cf0132397c08e89151cee340e6418c3f17ee57145de95811a0539de867809909462fc477890cf1cbe245404c95512b5218f437592dd1cee293a97bc0d5071a0b944b252dd8c7a56da95bd4751d6d46de3198f03175e392460d4e5fa36e0862340cd25220e08ac69a8681118a047c72f51b79de221140fe90a325c2013469a8ece9c370e5c02087c3038219542eb8993142a3b64089905d26b202c470d50cf9de204740fc81fd1882420463391b725ba4adc9708bbf127a01d463b90cf19214b861d894eaa56f07e462092dd17ba013c8db8ef118562fe495b86f7177d4ade1c58bf10f860c4c840811d03f2319c31e85d70382010406a92b7022201d44c88caf1caa53bc72152dda36e07e46209081023a2fc42eb8ef11856428c0fe8845269a01345df81c11a6a2fe403f92b798ce3fe4a864d359a6a441c11583af1c1a23141bf82cb15c946de0fc9632a36301ec1ad43c3878653aa778c1f91de1466e462875f0eba01ec8eb518b92423242778c9211bff24aca4b411d83fa04748cd82188453308c61c8c7d26b22eda08ec1fd1b62086408e83bd214607f442284f11bfe1d7c114879909f6392e03d8e2b8cbe3c2c725860884531d7c32f891f0f1e189cada937f1e161824114859700962cdc2674dff83fa428c4228de989e21cb2629ce2b0c11047608e90a303fa211449e82190a0e37a46a48ef32c6a0a063a49170823b0ef462990a317e207e40fe8845125204741d383bb122a42046208dff2dc23bc4b19411d925250cc6f482810239314e62981f92791428e5f881f9236e462c48a90a2a317462c5f85035877636c25f8c1f919522454737497d933e2762459c0cb025e02ba0fcc8fb17e2543c8d88ca703f22fcc4be8c611252420453d88b292fb23ec5f891b1194e24a48408075258e40d4c2a86b10dde25f495b80a318194ade95b950ea06b2fc48d88ca700ea4b1c47d81fd1f1e24a484086ef12fa07e45f98c9d10ba217ca8780e717222c0c5a68d8b215224ac1c4804b20d2596459b80a315722af455f984f000a275476c895720622c6c222903492fb2fc48d88ca72a1e039c7c788fb03fa24a4840864d0caa1904c2a8c3b18c242a4140c04b166d07e65f891b1194e01d496388fb1f1e07f496e892921021bbc4959069193a217442f950f17222c0c5a680a31af60014319865f0ce610c44fd926b18c2613c55c8abf0d6e1acc6848d310e0e032c06784db12e2332c9e78d37128e25945eb820b050207e44be52dd83fa2fc48d88ca7125601d496388fb2a1e61540518d7b000a24a431990810d621bbc93552db80f62c028d8cbf12901466e1db8d8a9a833b8446347079e5e35043834bf190922fc465088cf20d5375e6eb8e709dc31d743af807a9b63362c10c4bf190923e3c47d81fd108a01d44959069043224a48408db123622fc477083af272a441c115804d118a09dc13c837f040e2b92770c1fd109201d44959069043224a447d90811b6246c45f892c70dde429c42490692ad641aa5f8c8fb23362fc4b228abf14f6255c62f938921522f526d8c1fd2ca608620fecee103fa36c445950338c8a4f926d8c1fd12523b847c787cf206621245eb950f072e1f34c27804111f6039c239821903fa01d496396e121021bbc32a81c125b659645f98ab9157a29ec4c78ed92656044c6d88740861b293c55c830ca5b73b847c787cf25673b3c10c503383fa4acc7708f8f0f9e11cc10c81fd00ea1f3447d96e1009e1ccc37b9292916724ac834430d8dde195418688b3037a40ca963cc71109231ba959c92918f94a4e63786ef31013b86770891503f949760698024a42b4fd44fc5203990e32244238c8a9dc307f44948ca3195246dcb7088110f9a31043e78bdd009e) (ReplayFast.packedGroup 6 0x135c5ba879b277a21145ae88a71ab6044a7d7c0b10116023450b899502262d7406282189bcf023c045808d01220cd47238089074e34dc1fc84290356379c26b8521142e255c2408f1b16d93cee029805500da01bc038805111965f0276ac4c70c1137fe3ad85010f36189cb06862c9bfb232c5ca4de78eb61e6c9ed83829b7b444418a4c7798e23dc46304c5598ea3dc46324b8b995e53dc16d4a61ad2a02ba507d29500bd14461d98a0e865301ac9928dc88153324479d80a9065248e46488de7193608642888a6119520ca4054823f0f3e533c5c5892b188231dc9bd93d721ee1a8c355962d1f5e05246918c5502a131de63384e3195232142eb863d18562d645ce8c771ff236f49ae8e9503720704519885310a242aa6f3c219015215dca4b4bf1878a03148b69255197e1824a6090048a2302a4a9283299bfe02a428887cf043219cc33b804d0cbe0eec8848a61127a3a943ad80a32642231c5f8929526f60ca2288cdff0a2136f66de8c848a23321410c8677177e30ac0e08c9b0ce631042fa8de70cbe18cca4b89270a2236f663b8ff926ba3b546fe45118432525c4938a610ce6028c33b85f51bce18cc642937b1f52144419a8fa300f627fc30588f51b790ca62b389a7065150e62b38344a86712e4306542fabe618c29fac0f3015d33365a88b07199940ae37a8b7895b30cd49488ad920554dee04c937b04314f269af95e522b6450c69553bb840e0cd41ae93b19f4601ea9bdcc910da2533a9b3c15107e94caea9590570d554c5e2e786ed0e7d286e0de80cf1435059e474841d165e003c0b353079de635240d680f69b0f1974a0990e90c122c54025807b00d613cc6c3530589a202ba971c9a7038e1a8a20ac6070c121054267508f830605fc8478567015d4576b159605070108d600b87630469448e36888f8a14b23fc68d89009e4f589443184391e4d41b67e082af0dfa4cba81bd7912282233c35e434ba7be0d2a784cc710dde31fa6f7cbb9184a2fcc71c8c609a37549cabc4037978a2f84610906d006d14ae295812494172f5c5dc8bf327ca318229fc4d70a7d134e1a288c68153134c0548d1b1bfe282a68dd857260a5972505c0a9141650347448a609417134c054985722ba2fc46f784d30f9a33d44b1c33530b24a52054cc9109a645746428bdd173a2c3c5ac8c9b0f4a37fc61580a9066a0cdc5fc92d720fa08541c589d713aa39546cc8a6713ea00243bc8e8b0b62258c6338a0b177e4c1c68d4a0b871619fc1de886f1eae4b8c8f0963a92c7135c19a8bf907164a54250850f0c1e199c7a7862d09d606b45058e0f12c604041de80451eae39c465440a99bfe30ac64d84d322ba32145ee8f0917f20e2c0549037177e448c96b90a520fa275465789f5260f249c9c48ca8a247028ca4b5081a9ba117a81bc667077a21bc95f82188153525c10c84d30ce63c246ff8c9b22ba249c05180a907f2589a5f8cbbf18ce2fe46158c851ff202cc5f880a3195d3c266ff84d322ba0e9c7848caf1d5a50e2784c9272f0229826c3c5930a7514760f18d868a3303e411c44d39bfe525c6158f09177e45746428c410a3a319c31e8bdd124e32a45308c911c9a3fe426985190a223a263ad8ea689a731045ee8c85195230ac6488e4d0dd21f0c3688e890d46203c87b84d29d1331046428bdd185642047444fa7a77a086262accdd26f5146662a851919353c2610c804f22ba37fc37b451d809e1474b27903718a9147610c8bdd18822efc020915d190a195432f851d0c5a452406586e91bfe30ac0e08ce3131e293c9828dfd990a351c6544d338fbe362a671c1c1072e044228ec51d19c6140405f8d3319ea2982699d40d0a39338e28e8f09260a1f7a28ec65f19c614748a4862d035a4cc4a7f451d99c62f746fe8bbf17f20e44620804122ba1474699922f0dbe525a699c4d70cbe32146208bbf0caa12e42cb851f1e16285c6d180b1132a29440878113019607043158c2b0dd224d48238ca88a3b135c32f8c8518822efc32a86af245e3c2c25c90f70a3a12ac058851f142e265408981c1185624d4530875b2ac256bc4958fa699c71b6467186af224648ba36cc65f229218b40d686d899c72f746fe8bbf17f20e4432f8c4100824574642865509ae4c1465485d70a42283450b8da31a6626545288ce30a02133c30480b1021e032c31586e9208d4c164939496a4c702e43035175858e202211dc3371f4645d43a8829f1e7a08ec0fa5175866e1d8ca6e807b06bd45766488f3b9252533a11ac807101617042b441f9908a07e411a87929d973b2c4554eb987de116c22c801094c3525c494964f292e321462a8ca91cbe01d479d8c9b22ba29845ee8b8b0aee31046338ff90f5245d2530cca3193601d46428ca91cbe1eac5308c671ff23ae4620917589c618f474a4eb99946397c4958ca91856324433b8eb894c319dc64d8ca9125630ac5308c911d732044bf38bf9066a4afa530cc2b19361eac11f8677190a31040278a6117f24eec81c8eb9162a45d28aecc551e76326c72f8ca900ea2efc8ae8c9b19522f743d58c851946028c495800518560e5c648881118a145765c585771882319c7fc92629e7731544958f3aa19f034c0678ccc9e7732146548f3b0f9a31042eb8c910f9e013c5ee879d00ea31dc5ce8b0f16b2328c72f948915062a2c5378ed90146)) (q (ReplayFast.packedGroup 6 0x15692b941c803b014400e90f1008d014e028801d005e25ca028cde7011a3cec5ca808f16fa0144b388b5c80a319245bc8f3b172a023c10c892917022e244958b6d24b2249c5c8806d00de014c038805100aa023481f834b16c2190453d94d516ca294404593950f522dc2047cf3b172a249c5c8806d00de014c038805100aa023481f8091173a023c3cf8b8481233cec48a8b94811f19245bc806d00de014c038805100aa023481f808f01223a5a324cf3b172a0d2c5b0807100de01b402a805100a608642bb8d5a811b2bfc47d834b16c23cec5ca87cf0cca2de46b391090c662e443248b81200a2e240468a4b0852357c9ea8e6516ca2e3421e875b1d6e2da2324cf3b172a0d2c5b0910917221f3c6b38ded1732023c038806f00da0154028809100a619e45b897c1103e1ed432495ef1159199679d8b9506962d843e78dfd170219946b34dfd9bda2e641a58b611e762e543e78dfd16da0f046c58fae9bfb37b41a58b611e762e543e78d6708e61ccc57f88fb1e762e5432f8a469bdb2bfc1a58b611e762e546f689291256473c5c08b6d0c66028c5b48431011a4de45bc408d811a02445c48f851b7d2bfe79d8b95173a2bfc48a8b9895ff2e7479d8b951bda247457f4ded9e762e541a583bb16c12bfe5c892591e762e545ce891f17021ad457f82191bda2db45ce8f3b172a247c5c0925906962d843e7934d15aa362c5ae804d16f2427469a8b6495ff3cec5ca891f17020d2c5b0808f00e201bc036805500a20244029884510f62bfc40988a915163b64b758633239d37b65ce8f3b12422e526bbc14500d52e2637586f524b1022e72a8da3222a21141a58b6101160244424884f171a2e24115875b0f3637b426b87d10a422dc25bac0c52512081c9db4afb867a4dd2568c335083a5272084c0cb02111dae19a92a686972e141a58dfc8903013c898434b9aee2e6457d8b8500da01bc029807100a201541a5903f1aee2e644938b91109e1eac88a8a811abe2a1473f8df31d16082c5b2967701110d2e1a5823f066a120479d8b9530ae3e9a240c48106960cdc5b48b5d1aee2e643b5808f00ea24ac48a892916fa2db45ce899b1701229e263860286970d2c3b5cf3b17290d2e240805300aa01b4037807100a25f043b581f70696229c3db90aa914f014c038805500de01440368aff011e024483a89b5150a233c5cc89271722397c40888a68697014c038805500de0144036848115fe5f041a5879d0f8e2e4440888cf173201d45be808f122a24a45ce8b810cfb1bbc7b0434b8712014c02a806d00de01c402897c10902239c33e863317020d2c4dc8ed929aa233c5cc8075122a2df43778b9c86970e24029805500da01bc03880512f820d2c3db815f17210d2e1c4876b03ee08fc047808b049a082c1a5875f0eba2c0411c80b71a6e2d741c88b6486970e24473863300a60154036806f00e20144be0823f011602443cb8795306a135c4228b750a422dc456a8ad116ba0e441cb8b6506962db25bac08f0122284454288cf11562e644938b908cfb19f48934afb922a2e723b5cf3b172a2bec1ae83bd0ed52bee5ba876b96ba379c79d8b950902249c051912917222da45b6902b072e2a344ab96d315f61daa894c41d2ccd42ae5c889271bcd40ae029807100aa01bc028806d15fe225472f808f012222a44088b8496eb03145ba88d317092bee1fc841d15f62db2802c63317022e74a6a86f51d622de2240c4811bcd3ebe4688b749aef01c4037806d00aa014402988cf2f8119f61c4839711ce19f45ae467f8eb621a44034481970a120411f88cb172a24ac5b68d7707120e5c49488e716ba19fc7d74d7791962e544958b6d200a2e443db808f011a028c4948b69170235dc2448afb08620fe481592589aef12043ad808f011627d44fb89b51caa09446bb9114a057028c5b4808f011a0244815880f115a2a1454689b512ae41d424481f70ed710ac3b5502b81462da4046809111f21abc48a80a90dde10c43a190ef2da540164938dfc8903379c79d8b951252379c240805300aa01b4037807100a25f0411f87cd1f5f013c4958b6d072e2d7437b88d316e9379e029805500da01bc03880511ab74014be0464996e218cc33796f28903014c02a806d00de01c402897c1047e3cec5ca87cd16e2013c240864920091dae7238b648c9324ac4948b810c9219545ba86f716b9120679d8b950f8e2e44029805500da01bc03880512f821e74047808b012212041058251137236644da8ed913ee2a143b5912917311dae047808d12562db448a892909124454a6a88fd0151120679d8b950f9a2dc43e38b910f3a1d6c0458091090226e44da8a15150a148426b879b108a4452240cf3b172a1f345b887c71722014c02a806d00de01c402897c10f3a08fc83a81f71bce2d94240876b03ee356c1af476b8f9a1f1c5c8879d252a1dac6d18a1114a22a147d78b9912522e0448a88df29aa02a46ff902a9f5f023c04891288ed70cdc5b48b710eb6022c04891330a421dac26b879b22a202a44228f2c89031e743e68b7103ee379c5b28faf066e0d345b48481226612e425f8b7511be1822240c3f9142e255c2408b6d083a40164678b988903023c046842b09013ebe3ce87cd03ee1f1c5c88d5b11c20d726adcb7103ee379c3ad808f0116023404880b11f5e44cc29084bf0ed6) (ReplayFast.packedGroup 6 0xc32669c02f00a2431a667c051005e4d22665c02f00a257aa5cec051005e58ea5c1c05117052e6e0178d5280ef014403b427f805e09fa09fc02f00a204fa04ac051005e0252095c051005e04aa5ccc05126690cbe0178051065d07fe02881fe972b00bc7aa4b93805e47125c8c051005e2e6a5c6c02f00a23ee25c4c0512d8d2e160178051301125260288948970300bc0288d2c863300bc18c4b7d805e0144b5f470980a200bc3844b79805e01446734b71805e01448e14865805e0144432440380a2100a5b4c02f24350b96028802f05c92d960179064888300bc028844096c30144017900a838700bc0e14b5d805e43724a3c02f128d2d66028802f2041252e017894a928700bc4a14b55805e01446654475805e014423a497180a200bc4b84105805e0144082496b805e01444b54073805e0144039494f80a2253a4b6c05112d90176028805c92d301444b4496780a2259a4b2c05112c92d4601780511c2d2d360288d049697014466742738da609ca59ed791316e2cf47e04b458da252945a0cceb21c92cf653d982c96730e442d746d3983a1b4c60c4b35898e01ea598d6a319261ea461c4b2d9d025c32594cc1514f62ea2592ce7f1a6245bcb868bb296431b1cbea49c38c66270c31c4a35946a40f45e8450583d2078c00b838306fe06aca35985b27f21f242824b1d834e5762501c38314060dfa58cd3251d824c9a1f3d50f18c20f9c63f425fa9260dfa12dd295066a1e6c278909504be096c1b045398fae14e2523cd5f19c23edc96b4a17a9e632d44d988dd1526357caf1948a936732d46528c9717b232b45fa884f042a10f498e48d38fa21d6c91248919f7a1bbc9634679834a18b228fc219018a19d428f939d0996182231ac41d267a003a30ac6750a3d14be1e983db02c2427a28fc24d291d072694a86750391093694a81c9818a3b5201ac7bf1c8900ce19e8413103100be01781c8806313ec3e883a91a7e331472b8ff4805f00bc6b28891166a00c401a803316b2026459c8b690c3900ce5ae8b3d005e35944488b65166900be0178b29164a2d141268b2d076e2b54598802f11a62ca2017c98b049a2cb44488b35164a2d1428f8b2100662cf40179857163100be017803103820e3432081108067147c4d98b25168a09345968033005e19e4c2b89331b6a358c5a68b1d1ce21edc5a0451f964a2d141268b2d0f9a147c33c8d7a8a3f147c598847313162c945a2824d165a1f344488b35005e00c459e863530ae0e9c58c8ce3163a1c8c52380a30a5d147e5928b45049a2e4c596424d91222cd45928b45006600bc10c8b4b0a3e18f43228b3d163224dc5a8934d16522c741898615136639c4126838b03ee21ac590461591222cd428f86451632086430a8b59142e1bf465f8b38942f35944488b611669147e4488b350c2a2d645a582190a1e2c945a28031006a147c58c934d163a1f0c5ae8b3d0dea436c803451f8c2a2d6410c8891166a00bc01a8b550dfa1bd459c8b3d2f2a12e45a8851f142e26ec5b84b51843219bc5a587c316a22c725aac891166a2d2c2878031006a186c5198d991b462dc45aa8b3c96e32d2c10c8b25168a00cc01789370cde2ca491c8b1d072e1f0c73846159696143c4488b35006200d404c891f16722cf45b4863d0c2a28cc6d18b55a00e1ed45a04b4b969a249c5a548d3925623445aa489196822c945a28033005e00c45a5892712562d3459488d3167201d43ad8cd3165a1ed45b88d191aea2c8458e838b11212dc65a58927169a2d045928b4511a62ce403a875b19a62cb43da892b16522d7459e802f00622c6432a81c1200e285c4ca8ce302222c741c693631641234e5a58927164a2d144698b2d2cba234c5968b2530ae2d12469cb4b12562ca448a8b59124e2d345ae8b3d16822c945a28033005e1ed44698b191a3235d45908b1d0716497c6868e7091a72d2c48a8b5916ba2cf4377892b1652249c5a68b411c9a234c58e857716612bc63e6987115e12d764948b4b96962d525a8cb2524722d125a5c8cf16812c9659281c983922d42592cb4116ba2d2c5ac8b410066233c4278df316aa299c49580a315762ca46788b2496972d0448a8b4a96db33bc14f974a96d31bf437580a9123e2cf25b2c6f516c300c401a861c96bb2d344938b4b919e2d520e4c8cb168104a60628a7f16ea01241dc81c9252a0cd4895812895ff0cd411593d507464f3c95d963506b525ce62d8bb31c462fb20a0c46107e20fbc0a08cdd052e23e478f82188ccb0a7c14b814b0282157403546498102020c75c93e2869731c44938c7281234224632408f99aa487447f408d943e153a037c06f01174d3410c406f8f9e1d6c43d89151d4a24848838795044a01bc48f8099011602346328c83185257145fb86412552023a046c08b123e1f3c43d89210eb6441c3ca8ea5044a01bc04c808d183631a462b8be9315e023e75b8004811b022c48f87cf10f624843ad91070f26135c3ca8ea5044a01bc04c808d243a2f845f58be70d6a070432087411696293a046c9211bea022c1c6808d00da1f3c752887b0eb61e54112806f123e316404580d50f26135c1058f9f0c31023604587cf10f61d6c3ca8ea5044a01bc48a86b5213a3f02045c915305901c66418c7518522fdc5de909d18c901be3ad887b0f264dfc9e9942308d60862036c6332471))) (q (q (ReplayFast.packedGroup 6 0x6cc42b83050a2a593205ac8fb1196301c62d80ad15ee059c2a585490a8e02d46878dd9125e24b40ae8c1f2b0a1f1463c864b13f60fec3738d0915722adc4b28bb313aa269480d80d917da04e45bc838f2932085c4b840b582ce151c2a4854b0fca23ec4658c0718b602b44078af7043217d464596e11cca2ae455b89a5135229bc8c887ef16a20a14143868d1b7604042ea896512d203644a18981016a02822eac6b702da31e449885d49b77316c57b8bb30c8e00bc01649ed91f6232c62d880f15ee059c10c80c5018e2ecc3238cdd1bb2322464596e10a961524732802d156e29bc3f78285050e00ba4e5c219018a5bfc305835f29e224141698017041103664b28b6107b60a14143897101b2250a0b2c8cb1922059c64485470a922bdc64596e11cca175c55b8abb157a26945378e551db2464401a91f128061fa434681648f8b232c6038c1f21a22adc4d489a52b0a2bdc0b385d507a61a345a846e782ce151c2a488cb180e2bdc60f9585073607044fd8ab9156e2af455f8dc1134a3b644ab88dd0e821d1424284890d1a0fec5c188a107b6272c5128285062e1f142ed40ad93d6059c34388cb11ae086447c94a507f2107460f80ad0d121a3c1599419227a2ecc61a865907361b9c63c9141122e322c84d8eab26b11b9e4658c0711ae24644968c912136561437342b3855e400c48c948a815b232c10c88f9083a307ca5289eb180e235c056912f2b0a522c48c89170f5a0aca3f5c6750c1911de46b8d311b823eac46e80cb07b332d49e790c48567232c62d8c79085215cc1fc88d70a8a086475389c305665bfc2658bb30c1616740e083530b961d1473590088567235c4e188cb18b6322c63c842f085a10a40b38219186a426cb1885d709721fac4f18a3d149e2a1485f91a30e8a1a3423b83d91c8622ac15985ad2f811fae5088dc11bba2374643838927aa466a3d6cc8b18f2235ca0c8bb316a607041cd913d186a426c7559402815b059c34380ad1196086447c841d183e10941fc94a513d6301c57b88d70a8a27b464890d10baa2ae455b868d1cfe26944d483d304fa2d44644880b10121d6c4b688c50ec2211403d80af0fd6182ca1484cb127e45c43d649ed82ce1a1c05688cb11f2107460f83f9294a27ac6038919122e27b463c4a6191ae2f448628dba93db232c64588d70a8a08644f684c909964a5461a909b0ca63be45d980c51e7623741c48399071e0d745e88bed0406298279dc167152a2a744d28ed907aa1a347594ef983820e6c8ea8ede93db232c10c86030c16167431980c50b962ecc0e0839b242a12124b6c76310151fae94a821900f6181c057863325de00e497580c8815b232c10c88f9083a307c21283f9294a27ac60388d7025e055c0098015034a02040d481a7015a01ec303860b0c66132c2ea948b122e426c0e28bed225e0e3c373c3d520e623720e2cea72012244c1c383a30f1a08da0b3c8cb0a8a0864a218167038a026436891230d461aac1fc86e9025e32444f5841d0bab301c60f958507aa413c8684405886241520b3d443119631ac10c85450da21aac09786a30dd2269c04c88cb15ee324447a8167107220dc4978dd9125a20b44e288bb1412222c60f85dd029231e46448633180e56148688ab9156e27546988dc1134a0f6c13e87eb050a0a1c2028bed08d20e3c6d7934704160c04a7d801118b61b9c2cf8fc301b6129c6f644058c660cd41af835b07120e8c46e9189146a1ebc2938e5882cf086446580991922151436886a30dd2232446b8c8b02ce01a4419859902623224b7086e328020cd4732893f156e111c53792e482cf232c645821911ea02646488af70a8a1b44355812f0d461ba446488d71df231e449f847302ce0b4c0358a09111605740a486332612301c5f6843d1f6a2adc55e89a51db20f6c1ea82b1080a27b44b685d50af21cfa0b3c6e90da2026446b8ad102ce04c406385dd02922d148d783610c664a541c483b3142e12ac26387e326593be610c88f50da2269c35586a31192235c387874b002258b45048b45051e0cdc75c81309dab0cdc19a958c9d83450432d8c5a8bdb1b1c2f64e9782a24caa700c84520de099672f8264949302141d493df14911ab610185108c8f2ecc3238c5a8d3b4d7c367869d081e2884559807a88971e7415e8a3485ab0cdc223840707422cbc926837f05ea3e5a0a7c081029e112c00b82d5066e60440d786ad0e4312d44634623a9f61c848a442d588964a6c2b38761134e4d7c14b956905aa463208cc12102321822225c14f01320d143118e012d0e456c14b844b081e1922700c623068a06bc0d695e51c02269a311c345029e020c31181af07ee3be4908426584ca327a700c14f07e2456c2af8e01211e01aa18cc3830702082c18c4e8182a21aaa738cc8118c65184375809918e505961ec83db02ca2d82713cc63160e2eec595802f1b49265e0df81b9132e2592711cc1f14f631e2059cc690166306a70bc84f1bca411a6fec9352b59023602e808c9bdb252c23a4de78d3631626bad04b18b9358e1ab835304f5356e9ac8bac96532ca4617431988524c7215ac2b50631354e11e93c29a7f250c4b24d2d9916249c6474d0d92e22592666d31b11fd01460288ccc9437014450d4d0580a24002017c02f00a2433a675c02f00a2389a673c051005e4bda186c051005e) (ReplayFast.packedGroup 6 0x10f460383371b4e493cb448f491412197461a909b0bae237454d8a931caa357c01a88ad108a3c3c8358303190e3374bd287fb053a106c8b58e728143232c10c80b528322ecc056880f02ce307c050824717da0f240e68479123231e45a980d1085254ec92783370592231c3fd883e81a307044658c8b07362bdc46b821912122f4423d8ee511ba1adc54d8a93153a2a7c72a8ce11db2255c1b691a50e8a121424480d1056e2d7223dc79d213632d4a0884fb110e396a23cc8cb183e0f24645824717da028410c80b528322ecc1cd80ad101e2bdc0b38c91086e36147428ab9156e2af455f89d51b8229bc76c895706da111406684790cb61b7466e8c892dc2152c2a487ef05c6077c6f6447997660e6c63c8b5303825acc46e43c99196091c5f680a1043202d4a0c8bb3183e0e6c0568af702ce232446b8dd9105a503c48b815d191231e45a98c910a8e0704373843707924ffc242848905670adc20142478142232c60f8219016a50645d980ad048e32441598dd9105a503c0638c8918f22d4c303860b0dce19749308e9c8567232c60f8247066a0864a0c88d7118e0acc49f91710cb6180c761862724c24be458f42b39196307c0e691551916091c64883350432203c46b88c7127e45c432d94010dba12bc66e806b00f63224169875f2bae32cc23d4247866a0864a0c880f1196235c46389171916091c38b937f0e4a243c63c93bf25fe5e0c5e8804b0fba357461a865d1ebe181c544807b0c4a054a123c8cb043250645d9839b11ae322c48c8c7916a60704159865d186a426c76f8ddb2805073646582190b325ae43d640a19196307c10c80b5283202b40b386870dd21a240508335039a231c465821928322ecc1cd88d7123231e45a989170382322c159865d186a426c1238ede8567232c10c94191766181c313862b0162031c26b80cb2c6a33740868c871966480c7778990839b1ba410c860f22823b048b886031d86189c97c84ab0eb2149448240a182ce1a3c4658c1f016a02b40e681670d0e232c0508917125a4502050c8cb17da059c34786890b561ba410c80b528322ecc1cd80ad15ee1a1c64582b308f243a432e8ef3098e181c7a78c87196601ec05880c726de33740358c891566152c39e88dd16a6246464884f90e0653b455c8b4b019a028239eca9b14ce51bc75a44799196322c10c941917660e6c46b8c3521363b7c5498a9d1abe3b649ac8c7922e224640638c9119ba10dc83589008567232c645821928322ecc1cd88d70b3244f43018c352136196c76f8c79048f1cf454e41cd91960864a0c8bb3183e0e6c46b83f91a1e104c8aa8c07225e44f41ea8c35213650244f140b582ce1a1c46588d70566232c62d80ad02ce1a1c46b8219016a0cdc20981cd126224bc48d948f18f2192c6458c911766091c5f6839501aa4eb4016897f1e1e2a74643844191ba0f6619190c4848f104c929930927de111c5978cdd24263c1c92741cd816a104c19b88cb18b602b4407816711ae151460f844119160f64a45891918f2192c0e684791766091c5f6907f1bd611748da8381070e0e8c7b182f51eee33d411b424783820e3c06a93ad2a1a28dc4bf85d7132a276c54e811105ca0dbc9ab895f048e011a23cc413066e272a1ecc4411196307c20983371396232c6458c5b11ae2ecc323898917da11e447f802d1572032c6e083d926ad11e647d8f0f20d64414643444188260cdc4658c5b0d0e086441c88371bb2245c41689c5125a22dc45c9059018e3244644864b0e52105c4e58bb31c462fb41d19189173e01840f48eb90b9260d426b8c870f5e143205ac8cb11ae02d4a45891b183e301c62d80ad101e2bdc0b3821911ea246448b8c790c96322c0e688d913ea28f45278a71150a110485f88a10162031406385750bae2ecc66e839b038222a46448a3712fe265454e811308f24d5c8c887c1003923664658c8b183e316c10c8d311b823eac065889b2dfe2ecc064839b08ed226e64588d7186a426c6f88d5d11ba321c5e8838f279e2fb2220c8cb18b6322c0e68c1f180e2bdc0b388d7043227d451e8a4f150a42fc45085750bae30d444d844115263594a2688a980160e6c0e08b8111b1226e46585d7186a307c57b889b11522ecc1cd81c111b312245cd848a91535bfc10c48a199162bdc39f87450d6606cc0e081b917662e04456909b14fe431223cc5d7113230d49ab944c8883232c6038167147a42fc5428a4f13c6316c64581cd183e2bdc46b8219006a30d4220857508f222943ce8cb5218a2bfc06485d5839253c223cc8a117022374217813908f20f52220c73f0e8a22a435982b183722e020e6c8cb183e08642d685a90b42184c5198d311caa293c01a88a90e8a30d459381b3038229fc5d940b59196301c62d80ad101e2bdc4f680b5191220b466e88f519160c1455c8abb136a34c472a8441039a0ac42d685a90b42184c46c88a2839b232c62d82190942129c94a86130c3a0d7c1ad863311b623643258647019607dc1dc81cd12622f44593803f04a5110646580ad180e27b405a8c89060a2af476c8ab7135223d466e8c5b02ce08642bc90bd025e06140d9851518f21d5c36e4305980e240c7da958526122fb2158c15d02ce153c50f8a19137a01745118441221e2adc55d8abd134a395476c830507b60ac41ea4305825e04e43468185020a)) (q (ReplayFast.packedGroup 6 0x13ec6a493070dd206b47f895b529ae1cbc785869d00090dc64678219076e0ef45d9803b1266307c63c882b18b6247464883890cbe10dc6bf8aa7038230d432a888706e231ac8a0963686e300ec60f8a1d06e23adcaad8c06910f1d7c725482b98f2307c711909d0152026463548298f3a0864473867301e2057c6ef47c5a8821e7410c83a71af6362c3398fc10f8a03c4a068dde8f8b233c10c879d1af619cc61a92e1009a2ecc3378633074e362c3d68c8b0f52321c24890a28f5b233c63c8335074e08648848935123a321c60f8c9109c60704a2d8d831b3a3e1c214958519122c2463540dd949e293469889a90c2e22cc349405186d60db4106821101b60374028473daa521b92381c1c11f8a1d042ba85a10caa259c5be46e7985e1f0c630468f8c961f0caa88c2e8c972ee46308c712a962fca292c525186516b660a87c3184916ae6198bcf0f8631fa292c7b118f511ee92f8e831b5d11e60508cab08f2326410c8c8f0f3e1e8c3d28e6f187e2f6c339952488f302846558219191e11e43398c3f0f7a1ed45ed91091cdd11e63ce92391af6239c7e783bd076e39bc23bc933123a22d2182c60f1a0509fe1128ac08143232446580a1191d085e7ba89ee83cb26044b441cd88c607920c8d6af11ba3b9c3df8bd680bb175c3df8abb157a395476c88a305723acc81888290d6e017453c41698d0e1bbc44888fe82cf2f744fd8bc281b3151c8c88b510d1a03620b2c5ad0b523a5209eca85149e1efca0182b11c8502d606181848143059c34388cb11ae086457b80a10d5e1b7c78f86db22aa0aac63c813d18b6400c3258165183e05a406280b51916064451e8a4f0d263a1c28a8a310e7e04bc61a81b3037e2d740e48a7f10322f448628cbb14422fb410888dd225e33920c8c8cb016a322c0b4821901421b6c63c8165183e04f432581670d0e400c62d86df22aa1abc46b8dc1032226a45268e870a2a30d40d981c914fe20648628cbb11b906460e688cb027a316c10c80a10db6192c0b38687200634c430b80cb0c26129c2d48dc113aa02d40b480c5020231e40b28c1f1e3e0aac36f91550dc21abc2a28693025e42345108c07217e06442bd8547113632240e48cdd068253c440c89228323064457b8b792f8225944c280df071e085c78841cd8432028436d80b502ca2dca05ac21902d2031446580a10db631e40b28c1f027a192c0b386872006316c78f82ab0dbe45543578af7112a245c64880b519120734603830520462ae455b85750b4234c44d48613217e129c04641699196086405086db18f2059460f813d0c96059c343900318b61b7c8aa86af176603441cd909d149e29345258bed1352357c19a8169122e32448df89fb180d05a623b8c8a82cb086405086db119604f432581670d0e400c62d8c791e3e0aac36f86af15ee235c4978c8b02ca2ecc48d8c9104fe05a423d8bec82d303549d68395005a34c446e8899149e47c20b2c92f0432028436d88cb027a192c0b386872006316c63c86df22aa3c7c2a29641018a523c1da8c07118a072499f8361186a5edc48d8164827b232c10c80a10db631e478f82ab0dbe1abc0b3868711ae04f464581690882246c6488479018a509ca0b9309186a426c5e88bed0726091a23cc8cb18f2322c57b88d704322ecc5a9827f08f211ee19a805f17a2431471f44799766322c46b8bed072a237484d8cb5218a3bcc6a4921f00bd09fe5498a9d1abe3b642fc81bd04fd110636d891b228105a6465813d1916086405086db18f23c7c15586df22aa1b8435781670d0e235c60f83c90dd216ac8a086f1083611040b480c523c61984313862b0956134494a8e4e82d3232c60f8bd10732322c593821911ae106c63c8af711922ecc5a981c1121223742148a9b153a2a7c4898e5513263b6470d8957108a22943a38c350e2215ec32e8b9b080605a4b64862a8883232c63c8219047e505c1038bb316a6575c1cd81c111ba2fb454e8a9f13263b644ab9359301e30d44b8865d1e9e257c315835f008e3f721e4c8cb183e322c63c868711ae08645bd948b07922ecc772841b88f643121e4c2191196235c06291e3282e2f448628399048e30d481d81c9098e020451d88c706be055c0f49304848f3acc3298eaa827b232c10c80a10db631e436f91551e3e1abc0b386870a8a225448b8c91228224bc60f80b51912073460390d115722af44ea8dc11db203443308247282e0cd41268bd1027a30d2123c219018a301caba82471cfa53c41af9665058a347464340d181a231e2123c21908da11a4a358f1901ea33d43158631118e19744e341cd866e07347308f78816b232c60f8c790556059c10c85490a8e02d419b81cd2caa17e48df8c09103226a4be08bb316a629340de41cd919631e410c8ab7157a26a476c8693025e288406280d197662d4c74640b582ce151c4658c1f15ee232460387c521a20ff455b896500ba26a45378a790d262d4441580ad82722dc43f740a182ce1a1c05680b5014224bc465891b043250640e680d112622d4a0e6c9312281034649888cb12363244645841d101e086463c80d117da4c2459780c705a633740358c892dc244f47328c351576395401a40d19196246c6488c8b043250645d988d7072a03444818a991572321c6e0844081a3232c10c941917660e5463c891b1922322c40788d70852) (q (ReplayFast.packedGroup 6 0x28410c8331191a0acc63180ad195a026448b8c73194a426c65a8df9218a1ed448d813f1de22fd4b7f8919049302846318bbb01aa309c1c68c811ce22cac0e093ad2a1a28dc2d0899513b60b949e3413f984e086435786df0db645546408aff08362fd484e8bba815b110c19880a10566318c6468b070f3a151410c83d9184e04fc5ec90c50f4a1ef46528c97187a258c0b182490d5e1b443708f1f0db631cc1558c811ce202b42f38c0f21a22adc55e8abf13523b644ab90bf0ece5a5c5dd47679fb61c0a2f3c0a118e645542a282190bce04bc9b7869313522adc6c48dbf17ea10a474e8c0b29a1179e10c8ab3144201ec2eac75d1ab102b615980a108860cc410c82490db639c41ec8c811e3e0aac09f90c5194a1b846ec86d118e61abc2a28c8d17b21ef461e816322aa1e743d28c9712c6309c6318767160e180493e8b9f0cfe327c2a380ad181e493c5108429025e48d46df40ada1a22adc4d48a6f217e1a4c5a880ad12c9092622182190a8a0284198813f218a32946468bd90f7a30f40b191550f4a325c1ec8c2705661e7412488f912c6086441c8dd9018e0d7c10480610ebe3bfc293879684930cc46468bd90f7a30f48628ca50432092459d8dd884930864891892d13d631cc6408c0f2dfe182c4e18bbb01620e5c12441638dbe20dc26596cc827f0284221833107b20acc2a282190baa0fe42099155181e15cc36f88b3027e058c84d84cb0bce5c520b1c92d088504fe0508bbb184e10c46318b07190239c459581c11b7e1c1c55c8ab7157a34c44d28ed90c260f543a084a70d1a058c09f48b38432031461384310dbe318c6d589c30c16320473884c91b7e4a5455c8ab7251234c44d282030c2e22a645983d48bab0284221833107b2309c1598c63191a1e7410c85d5115203141dc841b29e20d8461e88c5252a24b410387a31e3e325cb1889c509561e4a454c0a118c6110c3ce8bbb114230f43d18c9715fe2fd453d96f0914302842a28219114219b46408a7b17ea0cd41d1959306b63c7c06385ff1bb25b3403548a1843224b46408a7b17ea0cd41d195931e3e3bfa2eac331184e23ec3ce8219194a426c65a8aff17ea595c20d8bbb14f638c464089d50db619b455c88f923a6443c64f8b4118e5106e10c80c50ba90f66221833101420acc631879d0a8a107416683d918e6106c4978931194a32d48628aff0eb6038c1918bf517762cac40280d525a50f6620e83310432448c4978ca507b232d220dc3310d0e106c862974e88370cc4166841d11f6318c3ce80e3177624bc4988cb504ca2cac57f8da501aa2fd2166c92f21350ace05084430662323420d8ca5122e522c1668c3d0f7a1e8c5ec82b3192d226e1c68431038227ec55c8abf13aa255c24484851ed211e65c18b548567110c10c9417009a02845dd8c3d122e2c1c474879d0a8a24b44978c8111323e7461381c108f22fd4b2b838d1b0a2ae455e8abf13aa3b644ab844506d61d045b390b90912121416e816d16aa2e0c1594479a7aa4f3c57f80f507465d6c71642cd88860cc410c80a10836329448b948b191a1e7432e847917b21e9464b8ef309f635240d6887522fe48a48cd804b125e0b341e3447988860284652879d08f2325c49680a10432151464081611133320437486ef1cc631ca0b0c0a1194a086432e8891018e37640b0913d294905860508219282e2eec652892f184e070448b8b070d5e1b4478f88f718e60aac10395d717ea595c1c68d7f1b0a11ec4d48abd157e08743498ed912ae1c0c0b084849123086430386091e3e23dc26382072cd111e610c865d1de613ec6a481ad22fe58d446290e5221a181c3048f1f11ee081c93e441b84320cc43ce8895218a381420d8fed196a19747798d49035a45fcb1a88c5221a181c36f805f127d0cc6474879d0432249c05189291256001423c85770cbe362c41e89151bbe35e46bd838901525974218833129c61f146968c791c162f423e2c7c50f6e2c5a3e2cbd70f4a325223cc79d12560864494892708f21f143398677259a377c02683bb122a02a444388910f6a31fc6128c61192a29ec8518bf2912330cc60a8c2f186e29ec8518be2910f2ea43da950e8f8b11e405180050f3a24ac4948927122a239c6b38d7b01520ef46bc88870f8a4064a87488797961edc63047c58f8a31fc130864114151f163db8ffd14f62f0223cc79d125624a44748d2d18b611e448a88e71ace35ec64883bd203215467118bec88f324ac60f8219125231e44748d2d0146001431986730cee30d45d985d70382245464886f51f0a4342221c79d043211e446794410f8a2fb41b883bb24ae359c6c594eb186a18cc3378fc1176606dc49a891d1c4632420dbc8cf18f2510464585d71052462c37a8a971cda543469881b7149e2ae4817929f253a110c2a889bd16a920a6415893d01322d3a1b8c8cf0f8a2fb4a208bd110520edc1de8bb306e2322c6ef87ab190e59747e0869d0132247c5a7882a8d3b3f044678c8b183e2fb4a208c91127a38c44ea89f515724a2cb2a80050dd2352c1574371919e510441483bd17660edc60f838917a21f145f6879d043200ec64380f1042a19cc499891d18f2324471184371b5e372c62d89d50be227d48408f228077233c1de8bb3076e307c91b8bd117da086401d893318f220ac62d865f1542247464883711de6) (ReplayFast.packedGroup 6 0x18cc1dd85771256028c4c08929124e02b42a289e51ff2278c7db80c924de2ae43c6879114ba231c94a80e5097213242ff85fb22aa52941b0880f2c71279636892e293c741f40548633000a028410c8ff91f6e54c40648ab9156e2af44ea8d31134a26a45378ed91bde46dc85f899f1a12184c56484d70b52129c3c9875b1cbe410c06c8d20933f2eb460c8e49185d260608d892704324b8449580a31d9e495c9ea93cf009a2454a3582ff1a6925f6a9a8c7f1866501c5d88c1d179e01046eb492386960f9c61248db97da2f845f98ba3178248747268be291b347ec1b58acf174e2ebc5d0820b0422464c189879507f621145c98eca8f1f31ac7148bec86eb3954519411b81420864a20811b118a1d7c3ae875b00f60dd4631878f261222cc464478f86ea028408d875b193e1d7c10c875d00f62314a208c8d184e0144090878f11532f6406e86df26a222a44f58c0e81bb2eec631821900f645541af820923123e9489186af0db631cc6408e7116560372454c2190dbe182c30384cb0d0624b448c8ca5195a10c47c5478f84321514a20811b024202841ba8c630ebe1d7403d950b15fe4f549e7820722aa10a406591b51e3e4c64305860718e6132c319868303f73424bb241218eba1d7c46283a52d2a4e848cd40518142309c631875b193e1d7c10c875d00f623145fa878f1b5639c40908c0f082648ac2fb94f107122f641048b9f231253441fa936711f210a409780508243028410c8dab1ce22fd4631875b193e1d7c3ae807b118a10ac090812f03f651d41af94f107122f648c488f9224601463578c730a961524349897d00a107ee0508bf5085608646d58e711902318c6468b07015a0fe48aa83d50ae61b7c4f189e513ce26944e196ff1a6239544cf8ed9156e184c61e9173195a026448b8c73194a42fc4088b90824310ac05082191b5639c4631875b193e1d7c3ae807b118a151458380af019604841fc91550dbe4c644e18c730c2e28bc69889a520822d62090c0cb01421d6c64f875f04321d7403d88c5191a2c1ca3a835f29e20e240908bd9041238dc30390e503f60aac4e986af18e626a42a5854716f21a4a3c7c0a1184e1d6c3af82190eba01ec46288a9015e03f40d592110f1e303a454c0a1184e1d7c10c875d00f61e3c6078413028a17dca3a83c7040e3c7c035935111f11e3e0508bbb17ea318c71c89d912fe22cc7388b2b1cd90dd608d875f04321d7403d875b118a1514a2080a1098232044648c2706ea182c30386610cba2eec26792610382019c47c89eb07f2303c3c78bf508560e3424289f513e627544d288a91c6d1e3e3ae875f118a03cc057878f02ae026483d941f127d0dd610c875f0eba01ec26088c50dbe1b443708f1f22aa51d41af82c5040e23641e380f3015e1e3c0ab924f1d7241fc1ba850326da24fa3c7c75f0eba03cc46281a703520e1c3c7863091b31d743af821923c6134483c9264919302846408c9f0a8a32345838219083a24bc8d793091b9a32941d98209173e46240348fa52246246c357848f18e632b4927816904ca22646078ab7135229bc398cb511a41046ea2080a10a8a08644638337252a1e5c08d8347069e2324631900d0982081c78f94a506461cc2464d441118e1e5c08d833911b22324a52832323112326a20821911b224bc46383350f2e22cc307811b069e0d1c94a80a10a8a1b8478f94a1058a0b4c4b1932d1016246c26b84ab195a099446448d98c1e0284a2088c7066a1e5c4598e7102360d3c1a38bf5252a128419b8c0f0a8a0864613842b0e621b4478f8c73058a0b4c103880b17b2258c9968c9f071632e426b85490c2639e40284731a2aa086430594a509564cfc3c9806b138a1a7c398893e9167028445982188f2f0cd494a80a10a8a086436f84c90c16180c0728d59018a14045dd86831246318a08dc8c7066a4a54a2080a10432046c3ca8797108a135c25584f50a02318c45988c98142318c61e833517ea08646408e712c6232e430986af1a62293c4648c27125e3a1c65248c98c2634c4527971b1d0e46e4656411ba882455405088c7066a2fd419b8c0f252a151405682190416046c1b083891192318c2788501201a130442280e507660ee464084c7184e30f49138f110bf6275ca5289c51caa203c7228ca49193231c19a94410142086446488b38db657ec48c89311165232610588d9184e0ed41d988c891b3183c7388c8107120cd45fa8337181e4a5410c8f1113b227544bf8ab922e632b404c8c73275a2eec0e483b919723a6c996411b8142231c19a8bf5066e303c94a85452882086405880c51776236c63189811902236408d8c2693030cd410c86db1247246449887bc91b7086428080e5098e17fc91348d98432031c03588c70692031494a9441014215144648323064e529413d86011ab20132464cbbb066a2fd419b8c0f17b2258c80691ff18c639c448d93e5195916b61c580a1187a318c6408e7125e636242d08ab913aa34c42d648b397761ef60508bf5195a151461396571c62275455c8d85221e1ba43518c728ecf086478f88f71c9d179e5fa8cad11f227ac20e8fb7184e595c55c838b13aa34c438285ad89b60142233c21908ce3c7a221cd8f2ab5037606e8e8c87b355bcb774331a2a61d12159c5ad178904fe63c8c1f1c460704054950d0132400a056c4430f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x6dea20813f811e151410c87cd0f9e1f1c1ba813f036e3b3c9de41b78432466c0db8ecf118e4a5428080e509921b620dbc21923363f04767857b123e24dc05481b72b2254d45de8bf7185230fc4638eb712ea0354322929509ae34244c480e518ea1ba426485ec8af708647678e6f233615ec35d8eb72aba30a22bdc2191d9e466c4908eb7066302a47e080050662233c5de8c3f28fa1914a64433197662f445f68c3528b640ca09fc08f0f9a1f3c027821906ea24a449586f72336184476785450f22028c48a907d0f8e07e4a9a80a91ff23edc55c89d506da566c0508ac9000a52641058def157a3b6455b89a9027e15ec40788e90bea231c94a83310f0a03942649155294a1abc78f86010d260aac1b0813512d25edc46a88112edd0cc640782190f36201425589230bd6180c34d86af234504fe0548ff9009e086449586f7014600142a2953506623edc55c8abb13aa39546f7813f108a2b144028f1f1a5d04fe0fc80ad027e228c5d885d71751184610c8ecf118e506c913437591c2023a198c1f91cbe02b409f8bb317622b3c5d397af2a1e2ebc5d08ba9175a2edc31e85d71c8a1bac31b83130a8e15248c38a8d06621adc4ab81b9172a2d5209fc13f18fe31841308c25187618f4954413f827e30bc6188c35178e305461993ad06ea3ce209fc0ad023604fc62c8c5718322f2c7268689143d07e646d8bea827f191406a813f183a306c72283751f5504fe71c89d71caa39147348bce82372fb462d8c790bae04fa047c0ad023607e404788e71af648e41c483b7246e0ef43088e6f0e622ef4476965d12c61a7446380990eb658f2476cbdb18522fdc6478e6f043230fc476891f0a0e5644b1e8fc112ea1d6c7d484d7133923b610c8c832be2386c54589b91d7e1da493b47319cde08644678bb317a2307c35d965d0a0e30d463c8e1b0bae2a2c4fc8ebf11da1c4235dc8cf17da2ecc7e081b7123e20a234ecfc1191e2ef45fb8c2917b61a7448f80a9012224ea34ecbbd17ee03546148c75161602b464180712b8a560432093ad0d6e54345178a370b96168452d899513b6150c671836f05ca12e412180770edd18461de83b7247235ec01d8476836f233c5d9869d17a1023e08d81f90c22057c10c86730cee013432f8fc10cde18cc2a2808f0bf617fc35d893d0e6206dc5de8bf713c651f473692e30d4634c4c3c8ab90eb627ba4f1c0a91f8208647fc89e3233628b675b94c8836f233c61a8bb3036e2fb24f1cbbd17ee31d406a8d092b1a3b5420390d48e634e4c24894908d7718440af8e6f043219cc33b804d013224843098cdb26423b3a308c2190cee197c33786730c660edc1d383bb03e200ec2d380990c2107c61d383b7043219bc737911f0c25023e10c811b0ce619dc02681f902be39bc04781f1013224843098cdb2641184e10c865f1f8219dc3378673060a233c5a78bb310562fb20f8c11b02be086433781f9127a07c419cc407256d07c608d82190cde197c2a2808f0ce609fc33b804d02be07e449e9507004607c47fc8491015239bc7e08633015a001419c875d0eb601ec72f94c71f7a182c55c8ab715761abc52e8d31135229bc72a80210c2e28e4b51959b0e62323a19cc0a9118e4a5407284d70c2634c455c8fbd1dd226020f8c15f043201fc2ee875b10163adc3a8960b241607c4924408f83f2046c0af8e6f0432197c7e086770cde19cc31980a10a8a3b3c8cd89e3118e3adc19c8005133a135c35d80a9127a28b437192e3083217f41b0933f173e38040478ab91a6225cc30988cf28f928b67e08ff90c26532469888cf169e293c63c8e8718691aee10c865f1f8219dc33786730c6602644908305119e1aea505c87d101927be72f898093db2474054498191fe02a23c6ce2317650b5e47c82d71e3d07e608d82192ca6046c05180051256260410c8929124e02b42a2878d009607e4339965d12c624543c888c7288a02a483e8ff913da1d743ad96592cf601ec55c8abd09ae18243038a5d13aa34c476c84b90d5e23dc6f7835f03ee55cc491869b0f1e1904bcd876e9247316c5168c1883f31e3408d89ef118e403408d878d13de231c94a89810672267425580a3000a24ac10c8929124e02b42a2879103f2180c3058633018e0d3447c800f122a203c72f80a91ff23cd4a9888db14322ca20fcc11b0f1a27bc463821903f20d242fe88e683f3086436f91550d5e151408d89290f221e344f788c7252a260419c899d0956028c002892b124e02b405086090c66245447188f301523fe41b081f92a62282c06489232f6e20449494a1f86262332130c26118c1248e00289272a623b7446d8923143b175c9b58e4494332ae455d89d51caa39146f749ef84321d7c3ae919b00f627bc36f84cf11c618224f7c21911c6181a4f6c219010603f44f188c50ebe1d743ad807b015e055c370869e93c70214463909530691e4605182190da201d435189e50eb63ea47eb478d8236028c4938545043215dc92b827f0f221e34368807f0d461d6c7eb478d82360eec493821924ae01344958791010a4f0c2cf80a31302245483e80a91ace18cc2bb8005125202b40508ff913c63edca9880c9108a21f43c68ab9156e2af44638a5d13aa26944d48a6f1db24a546f791b7208612844cf90bf10223484684802101b11e4608d89150152086492b804d1ace) (ReplayFast.packedGroup 6 0x284351845b0e96303c64686e90d5604bc04c8cad00a2325c58380ad101e23d4047882d001e329449f815d109e4c2447f8bf513662ae455b8abb087a3cb411f8a5d1cfe269472a83d50aea1dbc10d88a5056e07fa047c219014223d440786d10a8a56bc30584b90d46116c3a58c0f191a1ba44748099195a014464b80ad193e255442c8f5304162ae455b8a5d14de1dbc3f781f704fa0d7c94a8335098e2fd4098843d125e271445d960908d20c04a7d4051811e037446f805101ba023c05680a10a8a08645dd81110cb619741218c81187a07944628337252a0cd460780e517ea51042fd85ff09924554a5296fd101e32943f18323184e24fc1c6959504b64ebc42280cb1c8a60fc71b41e584320444b5d80a101ba197461e865b1902023c121805117762c1c31980ad0bea231ca20875d0eb61e0c3bf8ee11192309c0e082a9049a263c4da826701e607ec9e7838707062af455f8bd908520e2476c89570082044c87590b923ce079404e426799022eec61381c117ea57741c687cb194a175c3a28a5712ae099c1fc8413090a10ac60742a98142320410c85450dd222643188cad019603cc04c891712262fd46398ca508520e3434491c6849b2ae45278c811776309c0e08219118e3b84b5d8c3d03f657743e58d47194907ee46387830eba5104b5d80f3279e0e1c3f18429122e240c65641b78406542a088d4410142318c02880dd0a8a086408885ff1dc2231c94a83351ab206da088c0a128823234028821902220cd49848cf5118e309c64f875f0eba22a408894410142318c02880dd0c66023c2a282190fa24f549e786830852032c8da86db0d5607ec6394111a8820284631805101ba023c08887d1036f22cc3414111a882014406e808f02221a0c49687e282230284631805117762fd4a2080dd0c66023c10c85350cda182c8e08c810d5e3c7c34e88f718e6427419b94d106b6123c613405181ba086433b944101ba086433880a10cee198473886750c66023c08881b700a2048620e832311f1014604780a101ba18cc10c86770cc219d43388e710a8a04440db87cb018a24fc02888c7066e4a543cb860b09564554a52908305ee20fa028c21901ba198433b812100a106de61e8c6304322f643f18917125e5bf445b85e70846104c1d2833510d6141410441118432031405086af0dbe3c7c8aa82f717b21f8c48b892f195a309c0888bf5027f0cd440c4111886e16b206ec08f0142086409f81b701ba03148728c7302222fd468592550c12320436f8f1f22aa449415488c5049a0bdc5ec87e3122e24bc4588cad184e1e6c1c5820b08f50bde1dc9414855306dc10c80dd24aa1b7c8aa808f027e0444a4788c7111e0142088c21902423a9a06ec13f011e028406e8c63048618b4088833527d6231a088c08f027e028406e8c630432090c0db8111244d090e3c0931e822308640db808f027e028406e8c6302221b6c9838ef31a921f440d693311c1e2c0446383c70eb62322088c1110432181c30188f90b324494b5d8b3528ad044610c91550dbe44f43039227069a477206ec13f0c1e03745958111027e22cc0db4111814204fc047860f01ba47fc3e88bd9036e086459586db1262309c4968ca5015a151419a861105ee27ac6398919101e32b4864884504ca1d6c691875081bb0aa430781b7027e023c05080dd066e104c088953f05ee31cc12196fd05ca32b46d28d0904ca10a43ad8f510ea10b9622e8dc71bd5090e20983370c1e086435786df1e3e1b6c6408e711f5628bc4d48693025e0fd41ba8a20822306dc06e8413066e183c050813f177608645fa81110d5e1b7c3688f1f0db631cc6408e71275a28bc4d48693025e2acc6b68a208223028409f8bf5036e037420983370552183c5dd8c8d011e27acb7e880f194a044448d8931064632b46408e7117b239b41c88a371a62276c55c8cf9253a10a464f924f19ae5a244198b9f11165452088c0a117ea2eec3de80a11776309c1c68ca50c1e02b410c85f5013224646398c811ce24eb40e08a2f146e543452d899513b616842eb811105ca0dbc1248243140212943b740dd8c1e028409f8bbb0a8a06dc607845b18e603745fa8493184e4aa473886fd2ec91a760508bf5181e183c5dd82190db639c49548c270927246c24940dd814204fc2a281b708b631cc154860f1776023c10c83352a7e184435786df1e3e1b6c8aa8c811ce23eac6988a4f2eb203741bf83a11d1a309a308c69d27aa4f3c0d586108d3b0cd4047953f01ba0e1c10c88c72c6a181a308d435043115ee03d860681bb028409f81b70a8a116c19a808f043254fc06e857b06ee466c463457b866a15ea06ec335236a4f3c1c3838301ba0e84613445b84321b44b1642a98c1e028409f8bbb036e023c10c80cb01aa2fd419a953f279e0e1c1c183a1184e0aa422d857b034e0374a5890e48af70864463875f0eba584a06ec1a7163a055c0ad806701b9116e21480a1027e2f6419a8545036e323404784132db6382422e845b195a0bdc2bd8ca51f16327c2f6c75b141515ee10c92132dfa1b7c370876702aa037217bc2190da24f5c74e8cf50ebe1d7474b42a9814204fc1d08c2708522f640db8c8d011e08645cf82f70552104c2fb845d018e32b41ba8f1f2dfa003c6528f8b193d0dd610c829300f61d7474e42a9866a33d4463875f0551)) (q (ReplayFast.packedGroup 6 0xd5c6b1827705de432a0ffc59922aa01ac1039759059e2fd413a838d041653b20fdc0a1288207944988c2704321b6c3998051192e32b44278111191a023c6398b07015a151461e866d2dfe2eec0ff880f04ce455416984c703f6318c2608b1900f60aac1039759106a0b240ed8bf52cae327c7fb8901266e152c2a48547181e2adc2758b79134a281c5c18f3683f7213c37e89e915722aec55e8e7f03f62a42169c6030431099e10c86db0cda37520ffc6db294a132c8f741fb894e16a472a884f114a0f8c45183110aea17645118a25140a25c44b384eb026606d421d80d312f1079644a893f014232046568111191a51040288c97043210740f2841b282e30f49858c6283cb510420e80a100a2325c6568c8d109e023c6398c810dde23fc55c8e7f1522129c2d484d71be62aec72a8ab714de0444056854504322eec0fd88f9101e39141f18c3d03ca20cc89e8c9f1456389a0f2ca0f03ca017a0fdc0a10a8a086435786df1c2e283c02f8c3d03cb131c0724131909e4322088c0a117b2510410c8111083a24c409886af1e3e0aac95180a11902510410c892f194a32340478c7300a2325c58380ad0a8a213c44c88ff15722adc55d8e7f135239547458a9121f21a4c82d8bf5094e04bc5bc93ef181d04c60509441022224bc652841d02622f6448d88f9195a07945fa8ad103d24622088c13101422f646469441011e31cc0288c97015a08646138267022232b40fd88f9101e07fc652893f109e609c8648a851502318c73f8d5f0cb62a44b0388fe83ff0864a2081fb11f223140ff8dd9018e182c303865d24c107ee0508cad184e2314a20808f18e6014464b8b070a8a08641fc8413181e10c40fd8c81113227ec55c8ab713aa26944d4973507aa0f4c097868d16a2327c8618761127e01ec9fa81fe83f7309c6568413181e10c41fc8219125a36ac6528bbb109e0c4c6788397248d0446a20891901420864a208917194a099c6138131118a2f646468051192e02b4640811103f6327c408884705da2a145418a8d14ba29bc4ab8d2104fa0b4c0628bbb072e40a462883f920fe303a169c0ad0142086430584b90ede07dc435835f1cee2eea0fdc8c517b2510410c90c30ec201ec3058b01074a2eec0fd83f922aa40a426589f91c3630f20fdc8f923120d7a088c2670142309c09888c517b2014464b821917ea07ec10a88470222327c1e387630ec24b6a133c0a1184e04c44628bd92882014464b80ad0a8a086436f8f1f22aa099c48b8ca506260dd45fa937703ee2e7c16986f3108a211c4048c9e86eb028410c9441122e329436d8c810dbe45543578131118a2f640478c7300a2325c2a28819177607048fe8c3d08ce0dd47388741149a295c4d489570d2640a49c4812f079a37ac6074375a882086436f9155118a206402589170db619741ba4467a882086436f9155118a206402589170db618cc595837586ea18043c584058e4a4bd21bac2190dbe455478f88c506be119c3048205173e131c07987650c56242c404426781420864a2086db19023c7c15586df22aa1abc6138131118a2f640478c7300a2325c58380ad0a8a32b444c826706ea2eec02581c1072e3f143a085cb0aea18cc5958f9d05522fd42028c9f0a962164a1b895515722adc1078e7f13521dd434984d7025e2de49068a21181d1016462821921861d8403d80f32aca02bc31584f703521cba1bac219103245b45fa83890553085423d41319d4e04c2133ca4d149626a46af91bf21a2303a0ffc0a1184e32b40478c7318c61bf4646944100a2325c056892d1386059479381ff041e093447a882d1396327c2a588591c4d0936a20892d014232b40288c970a8a0864a5289eb02c6303c218960883ff02840478c730dfa51040288c97015a151410c92ad12aa30f464f8163105a5292098c0a117b251040478c7300a2325c10c8bf5042a04c478f81ff194a245c496892f195a32040888c272a6a11ea0ffc219288204c478f80a100a2325c5ec8bf5042a15140f28cad1236309c0fd8845108e327c402891911ea337408880c7078e36b20fdc31301422fd46468051192e02b474586f31cfe1da4542982683cb02840288c97042a32344278df314d6299c4ed8abb03ca51fc61341e5a88202842a282191262226447f413181422fd45ec8c8d2882023c6398051192e0794640813103fe309c4978ca503f6299c55d891b16be32b20ffc0a100a2325ca208c8d17ea07946408215011e31cc1c5847b195a245c65281fb14d626ec4ed94ad2e6a07dc2fb8c0e83f702840288c97042a02b42a281fe826302840288c97288232345ec8bf503ca32040348215015a151410c80c517760e440988cad122e32944d08c27078e07ec53581ff9d1603fc4228ac483f7325c5fa82151376276c8cb973503ee490460741318142014464b8215011e31cc05685450dde04c423d8a67184e2aec4978ed11949079649689311232329461395cf195904c67459027108a2b1464f4111815a028410c96ff24aa30f4319866118c639c495640dd80d238ca047d44101420264656821900a2151447486d10d461ba4047833713d6458466e8dd9193e3e3c0989649156e29bc97284472db61c3c49f408f843202842a286d10d461ba4355812f013232b4607808f11f20fe420e8c27080a4342047c2190da21514ad7860b0972) (ReplayFast.packedGroup 6 0x7942404109808e249c494821901b224ac05180050aee02a403a8e5f00a202b40509521043631fca878c9d184a0d2c87e8f0917ae07044cd839712aa33c41d383352c2e091455c83190162263c084421b800a02a472f821b14ce2aec47f890119e203bc3778c1c843702a4a9080050432197c72f87750eee135c10586270c5a1ba40d680cb2b161cbc55c946b13aa0224bb9907d2a6a53148fb8f8b27c1036602380a900ea249c72f8051015a028410c8ff901b224acb248ab914ba275473f80a324ae00140f295210eea1ddc2d484a7043631fca878c61184a0d2cb4e8bd70382266c32083a7066a0e5c12082452541086e00280a9043631bc6118bb717aa0c4c4cd8c7c8437082c00280a90436531483e953523ee20447c5802127c2565c5a68bc084370e9cbc7821781123e4c0d5851883cb19cc0e492be81b3011c495804700ea3fe405489271cbe01440569649157239fc72994cd02de0794051800501b2204422a40d9815a3fe4b248ab91cfe394c0b78abb1caa416c55b8a6f135226946988a5d157a49a4b518021114a3914451854b0a9242fc8ce87ef12ca2e045a88c2f050e250c09c873b01b242644b741e5aa1e30ec32a946c8017002c50d416fab7a31620b0c1bf03722e32088c2dd1291023eae89436808f02840478c7300a2325c2a28219288204440238ca5122e24b44978cad1902309c377816f02c6455420d8bbb11420584631416f8142023c63982192882011c6528917195a24b464086ef125e309c088816f07f2104c47b88f5181e093421890d1282e2adc55e8bbb1f3a269476c81c107aa1a343a0416fa88208640508047194a24bc49689170222014464b816f018a505ca789609066a595a0b7c0ad0142023c6399441008e329448b8cad125a32043778051192e30f477b892f184e04445dd8f9d02de085c5fa81e52731085e10c83a32eb20d6c78f80c703f7376447c41e59cfe27540508c27038232b43778b07015a2fd4b2b925f071a085c55e8abf088a3b644ab8b55217206f42428489056e259a0b7cc27038231cc3778b07066e0cd46078fb717ea2ae455e838d13aa3b6422290b91135011e08894410142023c63980510a8a086444a81e503f63204023891b184e05bc5dd81c104361abc78f88f7040e5d645fa838d213a318c1248c3d0fb601347ce9359149e295c4c789d512ae099c19b8c0f0856485c788426784320d7c46380b10bfa043491380cb138e1c94315424984323c7c10388f70dbe197420288910bde18041249593118e099c03d81f305ae09b4135854284cf19742598f5f04de2cfa124d29509e6039210dc0a128820794023891b184e07ec640816f17760704088808f18e6151410c88f9294a27ac1fc821b187a132c89e859d18c639c4595938d0b96177c19a83a3039a1d141c08a4f019634c47d5421b808e510447c80a102de2eec0f2891b184e07ec64088950222023c6398051192e02b428786550fb601340ff8a4f14a239fc72a821b0eee3634105830304ea0d4413c421b814207940478c7303f632040288c972882011c48d8c2702de2eec32a81ff149a26944f58c0f11f2108c1fc81110a8a21144238c9f2746202498793bf04fa4e0c5fa416f8432510405081fb190204440478c7300a2325c056941718c60594b7f8c3d26ba28cc6d189531bb905960628f1f11ee0bda023c1e52882246c40780a103f632040888c8d2882023c6398051192e02b410c8c27008e03141dc9417267e318c7388f1f2dfe30f465c85d709c64d745198d3124fe3954527852125e2390c5c48744808f028461381fb190204446469441011e31cc0288c97160e02b410c8bbb0382099c28780470d5e1b8478f922d19ba0aac10397590592327c5fa8ff70a9615242a38847071a4274607842b02ca092410d82872e42298a0b2c3fd026a42bc24240478142309c133850f03f632045dd81c102223234a20808f18e6014464b8b07015a08640b284c709964a548aa80470c1e197446386070162031c03d8cdd00d6076c0f481f31b6e327c15597591fee0e242a585490a8e2fd4607842b16f2092435b83fd02de279c1ea424992ce25a4503894b09d603349a2404781422eec6138c81047e318c7388b2b04922fd41d1804706b5059628780a11776309c640823f043243a46318e711656092430580478142325c0568165101e08fc10c80b1018e337413b804712be0b4c0de8a4f14a234c41f1800b12e10b4e023895f0142325c64f88470a8e2254056801d05a646745198a851506002c73f8a6f12e203fc1718d2084ef028464b8c9f108e151c2a58bf5015a05940e08895047e2c1c13b81bd05a62644519810b0016032c5c08d6f114a082c5428e7f01fd0b4e0508c97193e211c44a8b07015a39545338a7307c6467407f8d2112ca077c4d5821e84ef028464b8c9f108e225458380ad149e2934528898f1cfe29bc1f1810b01fe34840ef802e84cf02845dd880f03f6320444a8111191a51040478c7300a2325c0568219187a1f6c0268f9d0bae07fc5278a5114ba39544518e43108a211c1818c9f19ba20d40638cc1101e12e493098a70ede3adc7178d1283ff175c7c141fba28e079644a8111288202840478c7300a2325c0568219195a213c0f286db1262309c0fd850f1aa21f6c63184c10cb6505c30186dd177601340ff88f906a6))) (q (q (ReplayFast.packedGroup 6 0x24840548f0f0476139437488ff1c2e2aec47591168477233c63c9141169e385a0cacc351912009c7668c6a8213011c49a8217004a011c08483631f8224cc48e80a90b4e233c3c641098052009402382190cbe549439a4029804a011c014810926d2233c49a8c1e821300a410b823f004a011c02880ad021206545de8c2919320e4410a823b18ca03541b789d714ce3a2c4908d7084770d8c49080a91ae2372c6cb958c832b00a44678c1f119e042411f8217004a011c0288195124202a4a7e821517663c3c1c88dcb087a365c0024195804a0144a7e8025008e02b449b8921119e5e447e08f0f2d3e5f72084c0251cde02b40238e5f02123a2c73f8a8514ce2aec53589db14c62a9c52d82150052085c0128219298e00844528303061e08ec4678bb3183e0e4449b83b719ee0dbc63c84290196065406a8b650d863f040ae88f11a56362c7ef83f92cf908ee10c8bbd18520e441b780cb01aa319469589210dd22602084c02500a253f2014c025008e014405680290212397c0f8ce6f29fa531c77e8e8a821300a410b836316b600940238051015a2474a7e8215015217c468f8dae805300a410b836316b608fc012804700a202b42a2821929fa085408489d313ae26945338e8b0ef2211426b81f1106220bc7bd80c7123a08ec002847306c60864054843704ce231494a880d01ca09f426383d30db20ffc8b24267847608647d18267245a4e6c99386070ce60cc2133d1f906be07a45cf880c84770cdc691923f23f107c61b18219100a202446287610ec609f45cf807b06be2c041fc891d015210dc1e9800511c608ea084c2151b5e27b2014c21706c62d6c2398025008e01440568545043239bc189810929fa0854a7680a90132247c3098029101625b440488c50ec201ec42286070c121bcc2cb81f70e7900a61b1847316b60854a7680a90132184c48f823f0432203c0148c8f2fce211440688c50ec21d8c03d918906be48b43034029901e11cc11f8219119e2d3c5d98029105600147e0939b08bd04260128e6f0626011c239823f06c6085c028821904fa07c475b8109000a0b2442182670d521664b10922f0152247caae41f1847e2e7c13e8e6f0626086446287610ec601ec1af8b0107f22b3400281f129b90426012804708e608fc1b18051015a15144028eb7108a00148d3827d08e608fc1b18eb7000a0424189826787fe2b3210bc025008e0144056802a82df085495640d9839a243448785c88057086433b83bd018a53ac06c86070c12165c015939d02de5282015c219018a036433b972d0c0e18242cb9265118e0cdc00283350d5e0ef4a7587d5197e085c48f93250a0e02a402a82f720da567cb4698b7082a00ac221421781ba1b949a0816f82fa194206cc3bd043203647378933126a3d5c09dc04f0ded036610c83bd29d6031444a87df039258541ae40a1877a53ac265853728550096023802500af086433b81e5125212040b29254804b011c06c892b124e0144056892900ae31fc6128c950146001448a80a90862009409d8bd70142275c5338779042a5e045f9413b924e08642bb925718c2360c61d40a1af025a72012c047043203644938057122a02a40288c95004a24ac61280a3000a10c4494950f09ae1dcc0468bd7072e016c8688ab913aa5e04c42405b8dd24524a3b4025808e086406c892700ae245405480a3000a014464a892b184a543c581892918fe1f9405680a119e22ae455b8abd157e39fc4d48ed90eee1dd410585a9094e02345eb810904261fe469b834b01963c240e0802500b50236493857724ae58a202dcb55137a154c2a790bf00b615e43814057808e24a406c805100ae10a410c892b0146001448a80a929b657b4ac28431109e02241058df314ce2aec47f86d30aee5e0202bc219008e24a406c892b00a202b42a280a3122a02a409d884f12022ae44ea8e7f0eee082c02b808d0aee5e04b87408d843231640b7869b24ae0e9c10b8d3680af011c06c891501521514028892b0276213c0568901157239fc3ba84d70eee082c55f8957157a3b6469889d504ce023402b8c1b18322e9c32093ad005a50b45f0408d8146086449486d108b6279435186330ce651ac374899f0112551a02bc051008e036448a80a90a8a24ac09d884f12022ae44ea8abf12ae02b473f877509ae099c25385a91576395455b89a90146001449487e51ff209ac5d78bb3159e015c85f905b07f60232135c219008e24a406c891500a202a42a2892b0276213c4808ab913aa2afc4ab80ad1cfe1dd426b82671ff21ddc1058abd1db234c405180050fca09ac92b82b71b0619041368c311ae600b215bcc2f04ef19544cf426d8c82551a135c84f12022afc4ab9389038202b455c8e7f0eea129c2d48abd1db22aec72a8bd115a62f345e5905b00ae190492e83fb143600b2133c219122a02a405180051256249c2bb865f0c5a5e040659535006e574ca5a93e08277028c00282191252249c6108c7b027652f44fd865f08b631b209dcbb518f6249c55e8abf1db2255c9c48bd30aee495c62e94790c82384a02bc0ad15722adc73f89a50eee1dd41e983d50b52129c17181df027604e45aa89bd128e015c2a7424da2ea4c3a06cc047122a0362124c715296d09165438e448483204460f4109992a2fcc5eb8d1f2ee903660238929043203642bb81090437) (ReplayFast.packedGroup 6 0x175c40f8a4f150a47347219807170102ce30787331bfa02ca294c8d7069624542e180a889472fa41dd85ad0f9e362c62b84a318ea028c48a892b000a02a42948c1a8b8716b4635930b186216849ca83c117d229ec60d45ad8aa631aa2d4c3c529d5168646b8c311e063d0a2bcc65f245e2c54372454f94aa3114635854f0aeb15dc997454f98d64cec635854f18e2315c52a8c4524ae30c4634863d0bae128c63a80a3122a24ac00280a91ff2408c60d455398d2153e494932e8a3324a4634450d97d255e46e945059cfe5eea275c5d7094b62ac94c4493866e46b2240c0850102071a23dc181084a0d6a10fc4751362087a233c84f2ce5116e1c88cf688af0e448fd8e8320a1115685f90d30379110e8438ef31a921f2443993d88837138c28640e183820e5c67180e102250fee09a813907c70a141418cce879b531c73797a1313e233c8c24375919e307c7e0982d2f421cd441486bb123e53f40548f0f29d10dbe4678b4f183e31ac0e08eda860b204c50e42e397c62ea46178c33315e305216dc75324a90ade730808884db27548fd423b81aa27546988e31182a42cc60d421797d6065649497a0823709b4aa3863d1751043ea709136815b34f423a40518caa41745068da31abe294494f9300808f12e43578602805318ac69b8d9b0c5a06bc96f4025815a08640288047004a085c014811b29fa5e841d38335032a2ef461f83051906195411d82db126a125c463891d18521cd4bc0961728e202a40208397194202c406582b7021d0b6e61f8bbd19061954a7e8fc1123a02a4a3e82e28477009408d8195187e085c5de83051906195401497a1066a011c1d3805129fa02b4737836f013231d416d8fc104764d741058d310ed6293c96e42db804a06540568051008e046c01497a1074e0cd410b8bbd060a0dbc04c8c751cde30fc64186550432197c46389211c5630a40ff8a4f14a239fc72a82db0662047216dce6f066a0b6c72284d7298e3e8cab2436f987e57c47378c83191e2c2ca7e8219015235c487a865f1b16231c3ef893d047e11cc02f857306de40dc63a93011c2e2ae455d86b7022339fc72a8df3057204446c6436f8432625c3678602860b00940ca8c8f023630fc01497a100a253f402380ad0a8a086448f866f126602a46b88d7b0a0e5c046a887df2b3e0a2c03f895119fa56ba0cac02500525e8419a8047074e0144a7e811b042e02b42a28219119e2ecc61a8305032a31e448f850701523c3c7e08d51246631ac3749200832b39bc4678c3529fa1ccc0ca809918d62d3c19f8fc106a33d348d1433f8e66233c04c8b4f186a086446389211c56307c9ac8a511caa3c5c1988c88832b39bc4678c3529fa0864054912d1f82231c6c58e2b032a0cc67d493b0860b233c5d98335074e53f410c891d015224cc63c8655060a3f0449a84972f02231cb0b8c1f0e6a3224a3880b103820104065810b056f26444c58a67056d0c1637a82e39b06466495642d3950a2a0473f82b79abe115a12fc33f140508ee64c8c3f18ca571495641fd817e03cc922411b808e0864014802503fa2fdc9ca821700a20e9c19a825f118e491458082392f0208ec25796b52802046a12fc047005200940fe8bf7043219cc6bd87d3066a0e9c9ca821700a20adc0448d37085206ac07c97811b6e3c6cc0a840504bd0ade012802903fa2fdc19a81ef118d07f610c80470052085c0128051119e2fb492b81fd04770cd41d38219118e585ca38823b04cf01ec96592fc847703e40f78a8e83fb08643398d7b0fa60cd41d39257119e5e044639617191207f441d94c728e2031c11d84c70996526c093876500d631ac6db94b303de103c0449093121e02a211dc0f5043219cc6bd87d3298e20ec46781fd1912495cb0b83a7245e046c48f893719a21d2476980a918d65ad4008909308b242c208dc219245e03d40638335118e495c0258673074e4b0408d86e501ba164c6c3853b1b6e07bcad084f72682419c437411b843219cc6bd87d301323f24367893d083252cc49c96b52a0a0b2ca69967c8213516489b4029808e0424012823b00520d8c10b8051043239bca7e87350776495c13388cf183e2ecc61a838d0236197c6c58507289231e404c81c10caa31ac0ff8a4f14a2295c4c78e5512ae09ac78b92cf056e322400286091f520cdc9d8411b983e0e341b1811b1f82247cc5c84370151099e0238219004a00a439a925707760144a7e823b02120d8c10b8bbd185230fc1c68267123e141cac898b91f81099e0128c29042e2ef41c68c3f00521cd402894fd021239bc0238363015a151410c8c832b021954133809918ea184c18281ff11ce3194527898f1cfe09ac06e86a9056e1824058810d019618b469584d70b86271c9bf95db24750ade2cb91250db109ae785922f01625b2489b42678432512432f90f4847704240148363042e00940238051015a086423989371cde53f439a925704762ef46418c3f04ce02a487a865f04d6139438f86e91c2e1abc785922f266244da135c051021200946b88047015239bc64185d7191e085c5de8b0b29fa00a40568c75206e4c0470b8ab9157615e435b8e7f1caa47846c682b91291099e4908046847753f47378937119e2ecc63c8c350caa08ec7e084e3225a25cc0548d310132293c8018b4f208d08ee4678c35043224dc63c8bb30cbe)) (q (ReplayFast.packedGroup 6 0xe2c3e98ca706261f3464c82150f3a247c64195810afe21142088c2917ee001490c842b0c75104622f83371a020fe4208848b0a3227d45808e7f266235ac3bc457f977a2f6c6148bf719323a2c8d38a6b1822255c73b845e80e33194ae28bdb17ee30a41c5821519062c2c004cbbd2b0201c49d6950d0d6e15fc5198a370b9e36644ed800919cd08e649082388af3078c11b42398472011c3e98c290f9a326465387d917b63284a6382ed150629bc294c0251f7508e602387cd0fb25e02023c91d008d04ee0208ce281ef03dcb9e8238808f248409d891f190630fc0238bbd0caa57c404c95810d02026448f804704325604614813b0ee2329c61f8c8f0f6a320c5de86552be2153c08e83e111462a0c5458a6f1db24d643a281ff0d5e1ba4521810f245e452486184ab29bd0f8648f8099101e531c2948881110600449bf8109229248bc1f089c701ba3ea475b93108a53531c407891f013214a42bc865f0d39047648f811d108a026432f852901ba1aa4346869d8b2e163430488051f521d8403d468d923e047442280990af315e4932934e8d03320cae284a518c904ee6538c3f008e323c3da891f19062ef432a95f10132153c4908c290276328472f94c711462a0c5458a6f1db207fc925413b82761abc64c8219008e323c653891f01321d6c037887b30e64d3c91795c4827732646538c3f191e1ed448f8c830276397ca639117123e011c340413b808e2ef461f891f02761a065288921297104ee0378bdb0082329c64787b5123e320c32a95f11b32368c29084d722a2082c4908efb1851011e3288219027632640238c3f194e1ea448f95f11cbe329ca6388a3150629bc0128a42808f04ec02380b98d0238ac3b0876301711a06340934f02125252340c91f013215e491780690b1a1aa440295db11024dfc00880eb1a55011e33b8c3f194e04ec64c87a9123e320c04c854f18ca4d745198d311b46293c6ee8047234504ee48f847304324d3409d4651924230a231ac481122515d66ad8c2e84c3098463f44d582ea069224ec3f907fe27fc002845d1bd647246cd43bf877e233c801411f8f9e24741d7938b045634943919321009a19dc08f8681121a0e1224dd40d127911063e39109007700ec0af43bf813251ec054434798f609e462e42f3979e09e45e542cd804a5a6a13cc6f50dd602a404c854e81c301047ed857501c1098e79f955a8397557c7228bc6816b30941c78bf280bb24bc495893112361074338805d11e633744198835018e4c2413c86350d7e0ed4a0b81cb016a283ca18860b024612b413195c9233e069c4f2815a84f3031c3ed804d059a182c93084cf095612b400b91890c0e0ecc02f868305e6127413c83bf04790bce0c294a722863f54aa98630859b3e74063951506c2182c303929507120ecc24d84ab0d06061450b914314b10176338841d059a246c498892b125e1f9489188f9052a3c7c17982c505222b4411e831f1f3a01342f4948b00ba578c55c8dc10d823f9446e405d8ca2017218fc3b509a90bce20e88f91e3e1abc891891b125624c44978441118a4a54403880b108a1d3c25685c1002252ec18f82f3069e0d1c304849f0c6606cc90386611ff21a3447f948a8d1b2ae455e8e7f1db21d04344cc331b8631ea220c41d11f21b7c78f86e1123619c48918295059a24c4495892f0fca523c02f8f9d0d121a34a8a93091b9a07dc1c484410d3a1944af18ab91b822374360c9b3181d194682686511e111a766568c4119362efc5ee8bf9042a3512220d48b00bb514c7ce86af00ba329461e8c97177631cc3778e1680bb23a44658c8b088231ac57b8c3500ba5e4a346c07b0ec2201c405874f0b82074c008831f05e60d5424f4689883a23e414a891b125e123c6e6807b0ec2201c40594bb2e2d19c620e891b126224ac49783370ce21a24a2e8f1f052e3de47fb848f16fe3732344c33719ba20cc7f480c700be123c2fb8b9f249d19c6368800f02924584a1c8aa8859b24ac1664651909e547227ec4fd1e8118fe1d4815904564fa2308c8cb0c8d17c605894328bcf1b846ec45c38dbe3c7c368937d26de2aca14ac6df1e3e1b4414a8234875b0eb4b4a83828b5b513c31f85a1919631e2024c049077242847b94575930e11d22a7c54f069514663b18b6c8a1b5e34967434b98d64cbc28c80b398d6235c059834b265d02ce63580b3265d03be07493bc816724ac52a8c450e66306c05980a301dd02ce0598bcd072e086c5d740ef815203bc002850d17d202cc5e68c1b06263fbc6358aef0aea31b44278f2719e22aec55f8e5512ae609c4558823172515d652a8c4501663b3a286cc1b0152295462280b3179a0d8c1c584370a1a028c3d98005175e555c9c494e318ad154e4b880771d7d12fe7b290171c390f1632684bf275502ce10c8c6b0aa602cc5d785a90faa31c49a68c6d078a1684635854f01524c2c4678c570aee31d22a7cc6b122a4cba294d22f1e1644dc9a78b3315d9010e2eb863d09c61d1493f85210372010c251c96108e902ce08083bb24ae013405984a322121f3c9ea84911c1a0bc499044a398d631b42518c570a524cba251c57518d502ce92b81010a9e1abc25180b318ae043e917810f1e1502ce63583bb0b42128c63687a317d216b432a92570a9e2bbc2948c750d821b0c0598921123a306c63881c11e56) (q (ReplayFast.packedGroup 6 0xb2c227960f27be21f4b3042cb8cbe03d41458627066a34441d58d8b2c56273400880f31fa2132449c939d00d60b2cb3e428ba7ba41dc044423980a2011c038865f076e362c07bc2430c4e18b40d680f6821324dc59b405180a224dc08480471d9e04240288009008e58f43ad8c651d6e1f94004959117ee30a46578071177a001471c89d51572443c591936505161ba47f09271041f5aec03d410980a219bc91c804680a331940238071177a320c320805117b604241e08093009a074c5fb80d50672083a109d475118d083e5fb87cf001232bc002958d1b42342494b8ab918ea135c4ea807f25da1d6c92d41d387821f3c2484109801224f2028c009127a08fc004947d190631940238071177a32bc46b8051108a09943ad81091d9e2fdc1c880d5022230440a784d30ace2ccc406829d23d1044699190128213011c46b8009195e3194a3e805104ca1d6c653885510ae211411f8071177a320c3208c8f16160d2c394810917ee0eac56a8c3f2be2044462a8fab09ae032c72c94911f1201ec2b185552a4504463db8a331a6239545278cd31046440a084cc6500121d6c11f8071177a320c320947d06c628b2028c071177a01445fb80d5190619040318009301901466538c8f0f6e01c45de8c830c820024657804716160eac56a8c3f2be2014447f95f1194e323c3db8c83177a2ae455d8a111caa41747d98e450972135ca638acb09310146320834b13d23b2c54b8abd061e0c2476c8cd2808f329c0388bbd191e00246578b0b193235c43cf8051069604245ed8111008e31949e883791572084c1078e7f2dbe139c49b802f190619040164047822224dc0048caf008e5074339811100e204240258bdb00a2323c6538c990f3e35c46419301157239fc7b78e8b1be6135c5fb820b1a72189c07a872f066a16e478d8b3f1f3627fca5980f2808f04245ed800900a232646538071177a32bc28795a30a0e320caf89037008d044602880710012044428795a3026f141c49e411182122f6c0048c8f195e32640288c291e4e329c189834b0f3e35c40388bbd1616074c7b790f90222319483693d11d9604c4b6f84e7157e1604017802d0c8217645118971128604dc0da927883a732bc64c8f27194e0c4c3cf8d7114ce39fc55d8a85260218bc6048f39115625c4410911882230024657941d0ce601c40848bdb1852329c18996210096323c64c879f1ae2135c31386e911fe2aec72a8f391156531c2e5900e8213495c084805100e20024ad1865f0a0e36e445a4109847e0024028834b191e329c64c879f1ae201c45de8caf161611cc1e08093187e568c2838c832be240dc9808e1715722aec35b86b30221024e3398f4280a30024028941d0ce6024c08487d9067505ae0f786a1046d04265ed8093001232bc028941d0ce6323c6538c990f3e35c40388bbd02125e047d48bf7116a0e4410a8e8b14d6276c9528c11066e3e8c03d816a8213024c0048caf00a250743398c8f194e32643cf8071194204245a486e90d9251f2084c83b0ce60e9c6bd978f127a049ca5582d50c06182400392d126be1b3ca598fdf083224e413386230596534c24f4093801232bc028941d24ae024c41d8fad126e0e9cb10409380a25074bca84c70e6e3f82028cc8f194e32643cf80091ae201c45de850f00a25e442838b212f2a319487b86451c764052028c50f193201c4004873300a2197c04980b30fbe3aea059c65f00fe42a46dc90c30166537c0938109099244949cd97c303a62924ab140b3a45e1b3c19a805e812700242878c990e66014432f8071177a195465385d7191e32bc08786af0d9e1b6426b8a9114d23b6439f86e909c901c6038934d0afe16a2048d261118d01c60598c990012024c03883b10cee32bc65f8335018a21ac580820503c64a4469b808918ca0244065842926ca2ae4698861d2d063ab405083688167024c03883b125c219dc00487cd0f8e013c16d893c812701c497080930f9a5904077409380e224dc641893525c21e741d88009195e32646b88cbf066a03148b686bd16023c6c708831880e32f6c6478009195e2fdc3d98c99042a01c449b8c83126a329c6f98a67157632fc98040718f66594c0048caf277a1f4cb104051a1ea329a023c0b30f8601447f18e1680132474004402b8ad22022004c047001200ac85382188057011c48f809917ee00ac5de80710cce19cc11c8c6480e300246b3841100122484614802b177a32645fb8c8f194e1e7c3288047123e320c04c854f17b6012c0388215278a146426b845f0ef20fe40498a6a8057323c2088c99194e1e7c01542398d7208e2328c0472a5e002447383bb08220024490891d298e329c6478c991af6555231dc2f523e910460239857124230a448e8ca70012011c48f8c830132153c5de95812cba571463282190c82495c3398ad517b6012c4b18d7b07122fdcaae93ad2a1a28dc2e5899512ae150c8ed93892052132c058842907f2608420b4239923e320c04c854f213a1942004c0470fa60024a6387cd1932323c3ec8ca704722484aaa4009808e1f645ed87cd193208e45fb82150fa6329c647879d123e320c04c854f16162484614838b082257146328009008e1f342bfc79d0055104602387cd0f3a00ac208451997ee30a41c58215000a587c90c4411808e199c47087d917b608e45fb89211852) (ReplayFast.packedGroup 6 0x1b0e60b8bc9189e311c616914d17550fd63b087fb028a0fd235fc005181d1af60548cac8a8f152c2a38d3e8d43059c5e240bd9e3e02f234ec84d2fed025e4b380968d1b2e04452468184164542332c3351032086223ec43116d211f44b382ad07a5195e2158a9515262a7c4d28ce112ae38dc1e983d5090a120c156809f132d19463e082528c9b0314a78462f8626195c0e0890920520fe45cd88ad0e8e203c35788f88c3b23cc30e462391f2187651482971e3d11be3ad822b08de4f7c93d91e5017e03d49ed93f2862b0ae418a45f1880e0cdc1af835b076608222ecc7630ec2200c2df85bd285e3822276c84f1b6502b605684ec893f0cd41d08e7d1afa127c07a92c08ba3140cb0745c387420cd41bf45b581963cc22d4c6e10b85169e5cd902888d711ac63545a58cb237da05ec8a701791606453857a8aab359426d84e319be186c4288b988a9f0e946d397690bed03368098445019a2d2a28cc29d052e19940088559237a35da28ac4491eb11276223849c89d73bcc6a491710e324cc224ecd7d24a6069466b419f87420cd49ef849f2582067c7c444719b2a15ea024c0e30cea0124b7f446b8a9e232c63943c59936026463640bd8c06181c26580bd00d50a6e4268b54842f4a543a841f997da511c0cad7a108e2559c5fb892717e60adc5f588fb032a542428c85a6832b559c5fb82170da201d40ca867327ae132c5a24195aace2fdc4938bf3056e085c0ca8515021e07e210bc19517ca23445fb89270a2a2e8c15b8beb0c9a5f543d38be9042e11cc0e080a31cf611c210bcbe511a213ac5fb4195842e2f0428a8ba30a322f842c08be30aaa2fcc5f6819517ca23445fb82b7078a2faa0cacbed0b022f8c10b8bc10aaa2fcc3e1851917c2065414d85151746197c235850717d6559c70d849d1c9a2fdc4fc98470dd2489c9c4875b28461404ab0907c8b03085c3e685a5124e16022d2c5152cba06560ca85a52ace350a2d3c0a317c22fe410b8bc10a2a2e8c5ef907d28e63cca2d2d56717ee2fe42d2921d17d6085c5e085151746028c4958be120fa51cc7db41f9912a085c28a892b03f1169610b8bf3124e1f1c2c0c03b17ed0a6e28c829a89233d9c248429b832a15545f9821717822f84189851500962e8c5f5956717ee0a6c5f28581047224545f38bf901462f7c83e895922e5160614d8be50aaa2fcc10b8bc117da1edc5f58be10a2a2e8c5f181f91c9a197c374849d0c56611c7078cf485372fb42aa956717ee2fac5f08bf3042e2f0428a8ba305362f8c1e2c3c508e324545fc429b8aaa1f342c0875b16c6021443f987730ea616cc1990d705364ce4406880709ea1204032847119e6051c353458197e6085c5e08bed0f6e2fac28a8ba300ea397cc2387a71cd22a2cb2e8ed9243a3a3a2aac92708822fda10bc2170aaa16046018be28b0316040ca921d0a2a2e8c5f58be70c82175cab38bf712562f840e087451496357c48a8bf922e6028c0024581a6f25e822aad10917e513ae4958be0842f085cbd08515174654dc2bb8be70c821ccc90e892717e62fbc4958be10382495c2758be28a3324acbd04515843214549de81e52f41145610c8bed0cee49540b289ac893b175c70d8a8b1d7d12462b3875b24e2182c7eb84ab256a004223bc0250d2110ceb5793ca843b0874219836a88bf174439c8b830909106601287ec88231bac28a43b180e6273a1bccfbf2fa909ae19e814f218221b467e8fa3262609ac9af4369b07a4d521a5c75f0eba02dc8eb433b8f1e316a187c7cd0cce13ec48e93c486134bfc9bf42db813212746fa42d581520844af142cba1a230720bcc17903b10ade49480088517308c6128be1184209245e2421195e224f2038c8451b3e0aea004c0090431014685689b6808f215c1088dca80130a2c038865f001201440238935126622d2145c051008e01c4004893508ee19bc2d34051808e539c0238071177a0144319865516ee30fa135cf7b052e05444048f5b0aca0042028c73300a232640238071177a323c00482cb18ca197c49a8c292b0236e45ed87a5072e0a2c61f826b0082082c15b8a6914d6264c4dd8113049e02c41d39518856f197c3998009008e24d46dc8bdb00a2326464787a5195e1ddcbc094f68517197c145426b8596319432f87330012011c49a8db917b630a40388bbd187e010413586e9229234ac0658ce31322299c26b80511932323c5ed87a500125e045c5426b80e22ef402382cb18ca197c49a8c290e6600246dc8bdb072e56040288caf056e2ae455e898f1db23d7413542cb80a232641658673001232bc307968305b6082c16a42db9a6e02242148d6885ab014464c8c8f059619cc61f87a3001232bc37a92ac8597002465786f50c1e014464c80470596292c6c88b772d050b2e0388bbd008e24d46148733001236e45ed839700a2326464787a52b0232bc37a860f0e821abc1458c3f2d0601046c8898b141a044c2f890ba85172ddc0234051808e0144a068bf6826f1694084c9712d9501461b18051008e24cc038800908ee197c2d34051926a011e0388009008e014432f81090f9e34942da920f0a0e4c1c7798d492a661d24303410980a2011c038804b021204dc11ccb371de61d347494137801204da084c00900e2011c028823900530eac02581090a0e197c19a919b005203d4960828b0c4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4042182c0a30012009c182844112790c1619c802704321ecc0518009066e0264235891d07d20fb41f286b5001a397c0138195077e0c1432583f51026219c62f43f58c961c645178a8307d61a3c0e54305856630546118c25174e195418243ed87d2028c48e800d1cbe02642358009004e0ce410c87b3032a59745ab83bf0e3228bc541833b07d60fb41f9cc19275a2e9a1f6cf390c950fae5d093ad17950fa6051891d001a397c0048027067208643d9833718fa31fc60e8bcf06260fa4b2e86ba87d31ecc5d88c7f032a16ac61995b3150a34c41ef83e5918e3b841ee43df877e3f1c62c43398432003401388d7269a028c91c925722120024319865f0cde01f41df83390d7a24846fa979108d61c6435a864b149a0b4a19cc219014648e43379109077623ec19c893c87bb197c0b58609099e12ac36c42d38e7e1d042eb90ec853b317c6308c5b185e267c40887b5048909ae48a8008818724ac004400d801a0862052c9150d7900ae46283f4801b003401590c104d60a74052814b292a21b406182d329a24c92169c0a329a217c449e40c3801a4304135829d0296525405480a50186009c0ca85090c16181c3378673099e01a405185f1167909ae006802b07b9060e303860909921b920a7c6432929030e006802b004e43040a781830186051416940c38cbe2c5403280670ec2131c25684ab0db2576c316862728ca030c9db8ff301d6171c3974183829e4304006802b030601ac0b5826b07bb0a74169c3451d46134a14ec3371f4509ae0528fa30ec21574b2541838056197c0a7840f052e0fbc1f988c5068a55a467484b10cf1053e00687f31d6d003619b800c8263166c6ea40fd8c062d1c2cd858d100900360158f3d1f4600342bd80a30ce619bc32f863300563cf47d1800d0a1209ac463875b0262053c0048cd706dd0036015826b07e23cf4463875b1f4604c40a7829d052e060c78f932500d600242cb80fd001a0cc4057816b0c124bac319867306de00ac66b40fd80563cf4098829704d60fc40c1806b1f46009c041873701fa02ba135c13100563cf47d18297014a0f948fc414f853a0a5c0a796d726be00442df917d1d020fb47d1413180563cf409883371f4602941fb413186f204c40a9c59b0b1a2022098c02b06f23fac01594d100d500ae013813107d20fac0d38fa321820544052814504d6054c1bc82d3122a337436f80bb00550b4e09883eb21820fa47d180a5004e069c135815306f205140a882d30176247c372855926a220221bcc6070c1619ccc5342d384d6009c09883eb07d23e8c8608151014a05140d3815307be0b4c404935126a601aa169c56924121634305426b82620fa48608fa3014a0f7c1bd41a58a8a1a420bac9372f2103f60b580fd0cee530c284416b8cbe53fa098c3371f4604c4203873706f504c619b8fa3004e430475b8737015e06ac098815302d60a5c1ee91f882d738244049351247d054ea4a91d88263200c704923f0b1a162c3054027867a08640988099004e3e8c67e84990da21b1c367826b2d8a24f2013c3a702a604c403a833d0432231c04c80270ce62b544738fc90fa601a441d8cd11d5a111c57d840b02d5009e0a9833d0262086446381751b16625c917935f034a12cc3c081fd273e009a0d2c2190262053cab1914908b22b720bac21902620cf446381750cde5e54c4b88e682eb054c10c8ecf026201d4004809902a603c4b3c415382a608649ca83af026205d46c588e70cde0264970844700ea24f40bbc633001260b47e087ad283905d63ea87cf004d054e96483af026201d4004833d0432231c0a783631f222dbc1c0981102a212cc03f956306f246d2098c33d026211740a983af25922b841c081773022069403281750e3905de0bb80090262248422e833d02a60ebc1c0821915c23e449ca891f1f460b4caf996952a6637ac31a84d50c0d18d60c186e50b2e182426ac63306df5e44c168fc129fa0dbca0e4177922a04c20a9c131122a13540a9813108ba247c19e80dd02ee060c0448d9b034a0fdc17a823719ea60420bbc45d067a41fc6f58177034a0e1c17a823719ea0a8a26ac13108ba0cf404484d51b35054e19e815319ea5e020a9c13108ba247c10c833d02a6231c39d863501e612bc91746358c6a57cc8da84af280918d61fb915b30223c8431a473b826211746cd41538262247422e833d30c61cec1c381531ec64b140ba895d2bcd1cee098845d067a022426ac1eb1ec613541fb413182621ce605180088a1319dc93144c5979630bc8f58c60893b002449387c51a5a321c3d58bd08263127409842d3867a3e8c86080f2826304c4474893d026202a4169846b0a1256a4377846b01521c6455b84c511fd1c664d486b508ed1c5631e86551759142609888e904320e9c75685091d39178691f90588a13086419e8fa305a604c43b187372f0238ac86a87290a1248fc38a80392fc621b42ac85e10b911c5619e8d9b07be02ba09dc65502750b4e09888e9281a127449e4131815211ac10c88d70cde24dc46781311a4a24cc60f871517a2322c1d38ad521be141c62d90c9220a0992098c219126e233c33788e9015211ac19e8c1f190e24cc6bd8f0f19161e7438c8bd10e7204c47348fc105a65e046444739af022d5a38cc9331916321c054939500aa2dd42838bb300363f0238ad10516ad) (ReplayFast.packedGroup 6 0x84e0068005014256a44678c1f17a22ecca6c8c88824f24740508127032904ee5e88bb3027630d2050c0a1043106062718b0c814324cc05040ef801a00140ca917b20264184acb40a1814203bc15b88e924ae141c7e040ef814219bc006925704a2003400282b711d2247c054866f014248e4c5b9257283a11ac07786452a1e233c2338c8681df10c48878ab91a6223a4a0e92872c39028615b8df5223a06040508ddf0a0e003400282b711d2247c0548431042609b423580ef074e0cd40748bff160201ec7c9820b270a443c55c8735283a60b44da928281df09b4235800d000a247c15b80a90302447410984310142141c4748195270a443c55c80ef047660b2136c00d014219bc128c9510d8e571cbca4181856e37d405082b711d21cd400682b70cde0e2447387df11d20e2c1cb819501d260b2050c66f056e23a40068181316e16bc1c58397032a60b419a886b103203149a182d101421832127d50f072e2f5a0c0c2b711d2247c054818115aa62dc00680051cde084e1ff84310b5e233c1898c8709063c3cb014181a23a247c00683a7032a0ef400282b711d202a41099385119e1cd40c08c1e8427003400283a7032a0adc474891f0152538cc5b928b0b5d0606467928b176609b44fa412786c6049c9de9534824f02a41b193bd124e0034a718363021e1abcc168895001a001421e8127183a30545e286550f62085422d80411b96275c4ec886310c2366476c824f04a2294c15a4127924e00240068005259e5e4205cc36318322eb41c6800d000a30641ff8c59077e43cc80b8f3280ab0d8c02a8cb70147247c04c800d123a028c2bb80b9021e03741ee86a903021b942c68fa90e6e1d8498840b98aee02e202ac055001a001404c846b123e049c48e8e5f04262f1c61c8ae3186630ec2bb80090d6a204c4908c1508560ffcaad8aad154a29cc4ef8fbb0fde0fec1ea42139242245448e891f013211ac0048df5042656a2139c4dd16f1084e00486b50012397c0068005298e556c1398ab10f52255c1094273801a0014aad8aad156239544ab8e4504274b3ca874127985e247448f8c5918be026400680051cbe31843d485d71242306448a80091e96204c13140559242049c02a86e9042a08fc48f8363001a001410989152292002426b891d1cbe268c3bd8a6b1cfe276c542977525aa59d478b9772842708fc1b1800d000a30641df842b071600244939162824f015411f891f06c6028c1df826a80ab08fc1b1800d00aa248448e80a318c224548ac40a3923a1f7c48a8d8b01720f748dd873680ab09ac11f891f06c6015405193bd1761028e48f8525042a08fc006800506c604047c08473123a25f202ac05501460264235891d2a1e1c6453194b72115028e006800507fe2ad448e950e80ab0034002850d1f01009e60c86d3184630846128ba724863052006c00d056e0cfc6fa8937001b028c49a80550146249c00483bf11a20cfc109800d004e065460c8c21182e049c04c8273015232fc60a847f174e2ae4698916e824f028c235892700120cfc60e821318420034611891d015221641f240a3867e0154109800d004e049c61286d31846308460e80a3001223444098c173032495c13991f707ee11aa093c92b1242003409383e900fe11aa093c219076e101c47380270426015400483bf001a24843ce8b051cbe02a4b248ab91cfe5394a8d84071576395469881952c82012c2048b5707d220ecc1688a308d6049c3208f471fcd102610987de880f0024468892100aa084c00697032f223f04339880087ef1c64531433f867e028c1f643f5814a002219fc213190e235c19f86bd123a11cc46b833f0d7a0264235891f043224540048055077e003472f8027032a322462d8b5718f22d3c64587191c4220ac5318c35176652dc339972d17a10dc6468826a867f1ce419f800d16ad0cfe0138195086e23ec109800d03e33224ad382cc80ab084c006802700aa07c4493891d001202a419f83f506e253121fac1f1124e0fb64678008867f24d40f8c739067e003472f80550426009c0ca88e9119e307c6458bd1190e1eac0f8433f9d6224ac00488d12e0624dc49083e908d659040068027066e0cfc3648fc90e3653ec204828f0a2a0fba19fc3370426009c08784e527921c6c28a4055843201542bb80092b5208642bb8213067e15fc947433f843215dc109805506ea003403f846b00120fa432f982d1cde53f419b8db5067d0fa60068e5f001202a41f2979086eb125c10c40558aee24cc283850f00a90ce632780090d7223443618c4a860b2adc157c9a908ed084e10c800d01460cdc00482130cde2d5c157846b1a822542157c305001a028c10989371266247c0548027032a0abcb2c8abb1caa00241f48ab913aa37d419c8e312a1d0ce601381950426247c054800d0672028c0048933126e397c1579659157639546fa8437060a377c73482cd17a90c160518219042624dc499802706721ecca9a800911de0dd2157c6870426247c0548219126e24cc01383390f661dc400686e90dfa0c1455d8e5507d223bc88582af1a36317c5e58f8b18c10fa610989371266003472f833907d230645e58c610dce39a21f4c219042624cc2834305804e084c48f80a9043224dc499800d1cbe0ce43d9804b214a08e4283421384320cdc1828407076e084a1f2c6ef0e32)) (q (ReplayFast.packedGroup 6 0x1aea08fc0a1127903a6038875b001a01dc307833517fe1d42038c00d00e201de074897a80e300f403886330c8248e45d38bb71742057ca87811f176501c603880cb00ee4f3c767407780e211ac01e82790c1e02840068005032a03545d38bb702be0f9c0648077023e2e820afc07902bd047e44a88111cbe3ce4045c17d150501de5db8ba7001a00140ca846b007a028446b92392212495c72f83e71752221c4088a190c2605a40524071801a11ac01e860f0142235c7d58d31157201c491c91091cbe27a435e811f122a184c55540719d9e11ac01e8fab146e276c5178a6f001a001446b81952a6a404c71b86bd184624746128e5f183e01b6012924a807b02840068005183a022c080806d179e01dc1318c7f044a31641d381950d3627544fa928b0012245403b83a7032a02841318c7f001a001460e806d179e022c080822518b21a6c4ea89f52516002455c89d912fe035484280a91f6a33546f094bd1ff221143ad803d11c623845a2807128963892112c00d000a01dc1d38195014201b45e78c1d04c631fc46b82390d7a089463d826d1569089646b82390d7a01dc050808b020201b40258225061e0e9c1ee83491a81089605088d70472089435e423980ee0e9c0ca80a100da2f3c60e826318fe022c1cb826b04720862135cc7b269653b211cc077074e0284006908504c631fc045810100da012c5e78c1d000a08e42d5897d0416099c63e8f8b18f1099e32f875b1bfe1cb2131c0a12a5901e64938009074e110203bc0a100ee54b463f4077814231e403c80a904c631640068005183a10c4045806d179e0e5c579889506263ff47c58c7d04ce591c2d98f2f297a2d544b8875b04d627d454291a9172a01dc75f85d318661f344b188c684d7098c0508079015200340028c1d08623164133806d179e31e47c58c7d112a52f43ad808b02022754753869a84cf01b40508ffd183a2f3c006800500f202a4189826318b210c4045839702022ae455f89b513aa255c34d848307f227fc72381f70496082c69b8f9304be54ca131c00d000a028460e8079015210c4045806d179e0e5c5798c7904c631ec3d28f2704ce31fc826831319e22ae455d8abf1cfe39544ab8a91304e22ac24491a900ee168c0da897084cf028449381270cce21ba131c0a118f200340028c1d00f202a4218806d179e022c080815f2cba31fc2d5826312fa3e2c1058c7d0432197c1ee8dff0e6d098e10c806d1d9d01e60508078849f0cd45808267248908961b88c4682fb0094aa6406d814205f4036421b814215dc32f944882fb08642bb979080db0284a9680a100da01e6ad4826a80db01b400680050152028460e8431297a2ae473f904d02fa235c10d846b00f24e54344421b80da003400280a90142307421894bd157239fc0be8c7f18f631640458101003630cc9ca944b1a12032c69b820b1be631e20bec06d014231640458101001a421434d89d5157205f4a5e80a882fb022c080800d0142316434d89d912fe065413588d107be311c92b8c3280db05f448a817d123a028400483bf02fa022c080800d023e01b4a98411f8f9e0284391804d023e242c69a417d814231640458101001a0014054817d00120efc1658ab913aa126c34d417d81423164054800d000a307421887cf011604044938c7f02fa01d46f0846b1572275434d83af1a4a18cc6848b0d0196135c662417d924e23a40508c59015200340028c1d08621f3c04581010eb6086c8a588d308d21a6c05589d51572443c67890d108d6211403886e90f2a13d411295c303621a9c0be81d884373a943ad89270142316405487cf0116040460e800d000a013413f824f0d36275455c8cf10436231a127c7cf075e4c8210dc75b124e23a4006884500e20da47ea408b81422ec410d808b0142098c1278bb104365f7c4938c1d001a001448a80a908624134a5e8ab91cfe1a22131c21b26f2093a10dc219049e028410d8bb0849f002405095a883433934643411d866a0e9c09389a3001a001408e8bd7184a093ca878c3b038219540208273015210c487983f91c8e07dc9508ab92f025a2a08ec3a7009e02840d08127023a098c60a816d024e02a46998c172faa407c235411d874e013c05081a102da0034002811d178e2e842eb8655038209cc054884f19e22af476c87450dd2544408b80071b1509ce02780a103420e9c0938263813224546998338823b013c05081a102da049c4d1800d000a235c1098ba9159e094435e8099122a002419c811d11ae003400282510d7a026423583131b1a2a145418e7f135243e400680050bae1ad41318025104a209c3ba82730d2d09b61ff826a84a3213c7cc42138626003400288d727122b0c21883ff07e905b6093804f014200340028c2118f62f4c64a8c370bae0c4c109826d034209445da8a4f150a0e5c9c481c10caa27f45618fdb098610bc21882bf0b0a384c0b683c50dda40fa136c9f504a326d44c78213186e2f4c0508c7b1842049c02781a1074e2ed46aa83970382195402084008427235c10986bd190e233c135421397a630840ca838b001a0014b088127192a0c4c0508c7b042643fcaea8bb4842700344f894e31abe5f5492f846a824f086449394fd124e247409380a9001a002410988cf2b09084e054804f0142414c0049781042508ee4678c1f18f22f445d9914129ad) (ReplayFast.packedGroup 6 0x28c06e8099023d028e006934123f100de0068195008e00e492b9535009619cc01d803d01421b4448a88e108d602a483e93c50dde548401b84d72a3e0aa455c8bd717a239fc5484039808e00ec0518927007215dc7d487df2f020f746c591bb00f500e600680a3122a02a44938047007600f4050807d066a3e8c0ee951f157a3b6401c8c21186e317431e8e12807300f401d80a302fa011c493891500fa003405483bb066a3e8c0ee951f157234c411a8abd1db2013442781a1175257f46178c350c823b14966831905a6082c357825f011215ec9dd807b007251ac98688df257a0de211ac9150152249ca87808d18c21fe43208c7683bb1ba47fd95830e6e47020d0c84f2a3e2ae455e85051db2068203ec00d000a02a401d803d0142065483e8b29297a2ae455d8abd157e275472a8ed912ae37bc6ba884f0f5201f459281a184ee2eb203ec03d0142003400282790df21bec369945b15d62eb482d807c82fb003400280a3122a02a44938047007600f40509781032a54d483e80ab165200dc179826104a20d1a060c03d18422f4c61b8c9503422ed205cc03d0d6a02841df80b918762ea460a8bc705a643bc10940b9807a1ad480e8f87184a0704a8740a38012011c01d80a1014624f406080b90436049a05cc0a30152002402380a102fa02e411a819482fb002405180a901420efc49e804702fa0304a24863303ba2ae46988a39046b002405180a1127a011c0be80c102ee51220eec03b001a00148688fb71206308460c8c15183e10a427187a31b360224065820b22ce186a0bec00901420efc01d80472f0202aa0bcc17d001102ae054800d20fa54d405540ef9d0603ba060c0a9001a00ec050838907760e9c093907d077e02aeb6c80ee81470024023803b007a02840068005013211ac48e80ab07760e9c05182e3155645641df92dd0c7a54f452740ab923a00ec05581790cbe03020bcc00d11ce1f7c103820301fa182430390f70b2e1aa4aa040fd869e4ec2060c099008e00ec319800901420dba055c0090132011c01d80a1015618cc32f836e8157247404c80470076028400680c102f2031c0ee8e4706b2028c4629295015600540a78b3301f907760638099001a52a41a684271f4648f4163823500f5011e050800d077a011c10c86f729d619dc062891500e2013c13480c186c252a420a4071818a19dc1de94eb01421bdc00681c90a6e45b41ae93430c19015e0df82b0808f0034054803b007a011cb38846b0dde01c47db8ab91a62015c060419b82ca59aa060c03d015200ecb38846b0dde5f7c1de80a100125124468866b0cee53e2038c0a10a5a0862023c03b2f020ef402b811f1eae3e9a01dc03d001a00ec493804700e2211472f875b04c61f3c11c83bd00ee346448a81dd20fa02a423586ef1f6e2adc4d2826726720194060819a84cf0034002827d0c762e7c1e993f307f24a541ac4239807608e40234263908a249c72f875b1bd108ee054815f807a11ac37785330142003400288ff157a3b640af86b120920b4c935415f82be313a038c0470076249c03880e70473086432f8577124e5974b5d8ecf07ba489c280807a844b5aec23841dd917e01d2038c0710431057e60b8c2d1f322f2203cc627243e18b2038c0470076249c00685770cbe01dcb2e807104ce1d6c74488c7244e1e248064071801a00ec48a80a9008e15dc49380772cba00f4050807508d61bbc0388a811abe3b3cb2c40719bbe072c2f585d711562c9c4089880808f00ec46b8047014901be3f783e30fd9011e03780791796306401e803b124e3184050800d000a23ec2188047066a057c5d6807127123fe44f88d5f1c2a33d472f415f801a057a023c00d00de00ec03c8bcb008e2eb40afc0770431011e60c803d124e31840068005032a0e2c2188047062612fc47d9389133627d44f989f108d626d44ea89a51abe01d4a4c901319aa474c2d9875b041621145aa8795133226bc3e6852f185e077493b407980f2086203ec38d0382603c23c90f280f300ec48a80a9247218cc3e7892700de00f4006807724ae09fc03c86e91ff601f4368875b0ea249c494a4079809a1f3c60c803d18c20034002899f1496357c7da8e15032a211469a403b80de00249c2815f0f9e4acc01d80a100f224f20bec0a9001a0014050823a80f301e40af87cf009e00ec00488d1007a0284006809908d61ad40be86f701ce312440f876c82fb057c3e7879d007605f20afc225206a057a112c3a71b61057e41e803b023e026423582191b16057c03c803b056605f6398800882bf54d410c8009007a1ad40ca800d000a0ffc012815f259e2e849458b1a82bf003400289f513e627544d48e37208a1a4201dc00922121f1ca06803a80f3615c3e6815f2cba01e4748415fb0ae0024468806f1886495c56a815f074e1aea037c06f043105a6462834a80e33a2403a406f82be01bc04c80a1001a01c43ad96bb118e4a5407486d1127903a62b389a7092101c6050925080df057c074819508d6003403b803d04f2183c002806f122a02a483e8da115722adc55d8abd13aa34c44d48e551db237bc19d93ad217e2e9c5678071165218f481887051f86332a038c46b01d2065401e800d000a368455c8d31275a2afc4ab89d500e21d6c03b92570f9a54d480c88d880df03a4038800d00ee183c004811f00de))) (q (q (ReplayFast.packedGroup 6 0x28405580e70112366c06e820b01ea56848a4805b28d21fe405240e7866a495c0139427009619cc9ef848d25ea13dc2dc837b1a723e6c59f94b32a650376013884f076e362c3ce80891b36082c07a95a122921ba466640ab804e24ac49a809329f9029639780850b7215e47cd89388143009c49a809312560024b0e80a9001a00140ca843d004e24aca13982d0012495c05085af109e0baa050c0a9001a00140ca843d004e24d41db8d8b0f3a24ac49b9427305a495c5eb821508b6275c4ea8a6715721de416a84d700b5024e013893712560842046cfc100fb24ac0134037806e01d6013892b02e900de30780270e6600dc1d58071126a2b544958921015201f4235808d00ea039a046c60f0e6601f423580270ce624ac1d5809315aa248419a80a9001224d4bed824f0c82097c0f181eb1272391c034848d0702032c07c802d0e9e397c0a98efe80fb009c33983ab001a024c56a833511ce32fc003824f09023e8428e825e80eb00241f2884f29f901c6013892b283900de3078027006e24aca0e8027078619dc3ec91d1018a14dc3044037832a009c01b892b004e06544908009001a0014054982d01aa2ce4088406392421af201bc00d000a09e401383c1012600dc5d480d500e211ac04c80a9087a018c4814071801a00147d58d31157201546d080a880ab2484013403d96f21a6201dc03701562eb201bc63d01b9009e01380370432079403840378432009c1de80a10dee53ac33b80c5197e013c134819b17e20d8494a94c10305009e01b803b007a02840068005014a01541dd802700ea397c03f846b00fa02342bb8d8b00120f843ce8df50d6a556c5568e5514e61064b51408d80aa00dc03a807f08d600ec72f80a5007a028400680052f32023437686f101de1ac468b86b7189630b46268ae7189e1e8c4088b8d14da01ba077c0a1007600dc0528075007a5e6472f80ef189630b44df8c4d1756312462789fd0f46204412240ef80aa0eec013837100f9023602a80a50776009c03a807d006e01fc01e8533122a0232060c5eb18750236235803d0142002435c88d10e32293489c407d8436086203ac02706ea0152013c055014a028403e8027124e05dca924027806e00ec013800d0152015403a95f9157a3b6455d8e55157239fc69880a5007a028472f94cd00fe11ac10c80c1186e2ea461d8c35185e50742f592cd1f1a190404640c18e2a0a749438e1280eb00f405083bf1ff601d40044027814a00dc01d803d01420264235891d004e245400483bf0d6a1c645268a831f9a07043a0864101571954617408d801a001413c8e95011a138c5d48ae3187230d40e08455004a492c53a8a7714de3b6492e8a8321721a3203ec0a501560024493891500f902ae4748fc1001a001401e803b032a02ac01b80a516ae028417184e30182308cc0c8c1f123a1e8c054907d266d030647498af305902e604c846a815730845da98af18b9015602a891d00760294078803b006e0294055800900aa049c050967880ab02ac050893d014a00ec050805502da0d1c06040558156002401e809908d61ad401d80a5043201541d380b9184a543c61d81c10caa3b6c6998c60817302ac004803d0d6a029401d89a3006e397c05080b901de04744fb89f91caa3b640e58813045103be0138c2f179647f45d640b98156002401e86b5014a183c13c80b9203a03763208ba880ab002401e809908d61ad4050800d000a065402a860f04f20b8c80e8aaa8157245400680dd032a54d401b807508d6029401d89271346397c01e80a1015241f487e86ef1b960a2c0af95210156291c10a810f14962e845e386af26b1037601b8075124e00ec050800d122a02a4a90803700ea11ac48a80dd014a00ec49389a301dd037601b89271cbe01d40528927122a08ea052c03b014a2ed4601803b190e53f401d8bd3006e324c610803d124e397c64a80dd2d49029608b80a508d5045e01b803b0142003404c811700ea02a492b80091d5a2d5c1c483a7032a41f408f94e32bfe216416640a5806e00f405080a5180608643398d7b0f3a1f4c07789150012531c35a82db11e22ac44ab88cf0e2103be01b8e5f074e1a1c01d803d0142003405486ef2a3e2ae473f87770eea082c26b8d37011251ac0d5872f229203e412740dd96d6084a052cc030d0e00ec01b80dd178a2f445ea80ef17ae1f140a68811006e397c0ca800d000a10ac46b82cd0149053601b8e5f007600341e6800481bb1a1c06e80ef924e24740bc40dd804a065401d80371cbe03bc06e8e8b0f5639ba077c037007600340028a6314d629bc4ed97732d3a59b4b3240dd91d2249c15d849d1d1500de01b8218808f586460f40399bc6240a01bc0dd007600e40239257006e047c023803924ae54d401b803b014200344938915015241f407794bc823f00f4050800d00120efc08f809908d6247435a8aab22b2053451e8476829b065401e800d000a27546988d7507d64eb47898ba6823f02841df80aa806f00e43399257008e00ec006800501ba028c01b8927123a002405481791f463ea42bd873726be18244189733029a2ae44ea811f29f905363e9800d000a3edc79a86e9108a05348a4411f919e599206ec03924ae00ecbc04037808e00e4339803701474a547a784f3243e34e201bc0390ce63ea42c0925701423e8c39b8b01006e) (ReplayFast.packedGroup 6 0x15ba1e6c6870ad90f1e343856887871a1c2b841578d0e055a1e0c6870e510efe355846a877b1a8c23543bb8d4e11aa1dbd5c308d505460a8846a828f051c23543af8ac211aa1d6c6d708d5050e0a1846a8293052423543ab8da211aa1d3c55b08d50e3636a846a86f71c7c23543798e1e11aa1bac70d08d50dc6365846a86df159423543698e3611aa1a5c55708d50d1e2b3846a8687157c235433f8eba005c280899c861b0e2c5ce4307860e0c3219dc75f2395023e423808e86732254598425b918a096a194c16d1c2507760ee9588861f05b482141ff8caa07fa179c63d0949034606880a884f31c4c08740c984f20322175c16d1f950b960ee8d268147072405142e3867a0b9216dd02d022d0b56336832885970e742d242c7817e0eb2123c7bf048d04a633d812885770e9456c402fa19a1922000c001005d0ade0128ef4856b01a451042b3889e4ba203ac72500e90ac63b084fc85531f44778429f8fa218fa14ec75d27e50a3e19e8eb8851719747af428987464d6a140c8c50e5503a61d994a080ff01fc074427f853e146213cc647015102d605a810e84ef1b7c89e4273868616a2136d38f023909ae5a980a8846723143af82330eba03cc1c34269818e018a002c005212d099e00287ba84c700147384251800a2262127c0052bb9091600286c0848700144e1423b800a1e1a11cc005213508d600291fe81ff001407f4229800a4ffa10dc0050a79084e0028cd884230014b9a41f1800a595a0f2c0052c610776002945e83a70014a8941a3800a522a0d0c00529e5066e0029376832b0014a284183800a32e20bec00528b905e600292aa82ef00147394175800a44d20b6c0051f3905ae0028b2a82bf00147544153800a0f1a0a6c00517b1052e0028c80825b00145834127800a309a08fc005127d04760028c9e822f00145fa410f800a329207cc005128103de0028c3c81e3001434140ef800a318a074c0050c71039e002868481bb00145dd40b3800a325a055c0050fb502a60028c8c814b00143f140a1800a1f7204cc005196902363ad89c681130014ab6407f800a2cac0248cb880ef01ec03b407d98f2011c3a3407798a615ea03ac4f70cd2189a038c3690f2501b69bf8ae91225018e303860b0cba241202dc5450d290156002939117ea5084613403b800a510201bc33d12ba2bd4680402988523c64ab7880f27ee232c0f84027800a18241ad835f095e07a410384d101e60f1a006c40f051e3822004c00504ba309a003ce9d067a001c05781510296004422c8387046600248d9862a80130a043974007867a07bcb3f8386800b235c013806300da0654013821912560024006805500ee00a40038937006e001421e8903157234c4046803b00da065403880271256001c0068005087a240c55e8ed9157234c4004805b08d600dc35a93ad1d0e543a01dc06d032a01c40138219125624dc003800d000a10f44818abd1db2002402d846b00aa01dc01480370a1e3164630803b170d01b603a806d00e2397c02d846b004e01f4004892107ca02a2036c027043224dc63e802918b2003402a8077176201c463f8e5f006e143c0268c7900da06540e9807e80db00dc322800700da5fec736407f84323b3c02a405b800e01c40138937013224ac054800900b631fc0448e5f11fe2aec72a88cf00fd022604c8219006e02a40148027126e016c62c800d00aa01dc5d886451256002400380751e2a4ac202dc05b00e214c4013405b80b60cd403a80a1118d016e02d80370bae0864006805500ee00a4287803b013202a40038005032a3ed455d8abd1caa3b6439f86af011201fe013892b001201c449b8099006e143c054805500fe21c471a40a180aa01c410c8027076e01fc8cd40898432003402a875b118e5aec074929480eb3a2402a405b804e24ac1f6405580aa01d4235405580aa00a462e8027126e31ec01b8071192a001c03e80090d6a016a03ac05500e20264013892b0012086401b850f015200a462e8c95126e31ec0068c870512207c0d18f6d108a3ea4044935f00ea43dcc5395cd25c5022610c8027076e01a4b678a0f252a4b6a03ac2190bba00349cb86e28053009c495800900aa587401382190cbe24841db8d8b00e2003403b9239005203da003c219004e0edc00686e900ea02246c59149124202a4377846b0486001a044c027126e029202ac027043224dc1db80370a1e022402a90911256239c7e0982d018a04b40b5804f04d24e7418f40558ee2022402a80a1015201c4a878027126e00dc4958b130c7a5e42044c027124202243b88071004e08641db80370a1e01f47e08d8b0fbe009c10c877101120404054807d1f8201c449b8009014200dc287979101ba02cc23586b501550376080877100e2086401b850f021e1abc055ce171cdd0286013892b0dd2009c10c8937076e003400483bf1b16001c81b4089804e24dc1db8037001a0014307864509c6015405480a1085210f40ca833501120e0410580cb0c3234c455c807d00120efc0388027126e02a401b8b1318fe02ac061c7a3255902ae03897dc814300dc322860f00e2009c49b80a118fe2c4c052c3bf018502866c1803680b71c6402d4093837a2d82046c3df176101c649a802680b729348d140378432009c01b8071126a19cc02a80a9011a024c92b8937076e509c6c5804b0f3a)) (q (ReplayFast.packedGroup 6 0x27606b803d0d7e052c04486bd0dde047440e881b102200143f3809d01ce1a640a586ef13524fea073c7e70d7a217c42e814b0dde049c0968429087607c45b8833d12ca1adc0df86951352293455b8ceb0e8618cc09b850f030605b4068ccc701da330c74e409d823a1f9c044821301ae00f435f812f22ee052c35e86ef101e240c55b89a913d61abc348403d8296022435e8127007a0272060c3d307b62e0c068403d804a022435e81270862052c377812d023a206c40e80e7120e2ae453789a9134a084c1f5880f0fe21a4414282870d5e1adc01e869911f2259c2508139079e2d54060859f22aa03dc1e1816281cf26a4377885d10be1f9c07386b712ce2d5409c869881cf217442f87e70d2a04e409a8d0c81a304e45aa40c1903620744b383d307aa1fa4142828702722de45aa84bb09b212a204ecab713f502261f589170425002e1f594251c7a1bac04c92031912321c5d984e7102e2054274800a80db02740448099101e0cd4036846305f64efc073891901f20fac060884505fa0be42e193b3249e0e243899455038a0fac465826b15ee2ecc6038bd111ba242454d8a9f1caa255c2d384348183203c07380f907d6246417d8463277e012c05082d901320cd448986e912360714b5780d1070e032c31086251512231c0b680c111ba2a6c54e8a6713263b6400f830f032e0ca402b8115095e49943b2806903e60ccc14c411582da180c30486af1e3e02c41558ceb05d5034637482fb0096028419a820b045a231c3b284b3096a12bc0688633151205b2068c3eb038a5abc04c880f11ba2a6c54e8a9f14ce3b644ab813b11f21abc06881eb0e82045209dc1c5101e0fe48aa88f704da1c442ce881103d6172c3a28c7e81f3118c9df8081010a0cd405c8883113e231c3b080f303fa0e1c17a924f10120f1c033858d02ae23e41a980ae81cf118c9df8081010a203ca63888315fa227c38b80f90ed60e848c1876103f901b6044809d00764dfc40783351236004c0e283eb00da22342e285bb0b82039c48c8219118e4bd4313863102da0304065813b1e3e529447c859d07f213242ff8765036e064454f8957046f232c388413b818205b41f581c5101e108c0288191153a264c465813b18f1065eb2783e881cf243473e406d901e004c1f5937f00da40e4658406da6fe244c0e68919101e004c48d8335032e0e8c028915511ee109486580e7118e4bd4055804d1ac64f0c144860b00da12ac3b240e7a6fe244c0e6833501ce54040db40e7a6fe231c3b284b3096a3fcc2e485df01cd01461d1833511f2575c1ad847b0406081c78f805083d70dcc4088bb9038231fa0cbc913039a167c9d4891b123210a41f581c50c1e0d8c05c819725ea08620cbc0c102da026440796af03222a6c54e8e551b46264c76c801f032e07ac9018c8700a631e20cbc191153e255c54e8ed913265abc6068bd7177231fc02080e11df244040cb41eb902231f45db890917a9071661282411845004e9bf83350172004c7d190c30e6e03cc05781c50c62069c0e6845d121a16f40ab80651f61004e48c891b066a02e41268881292a24348ca8a3f01ea0e041d18579046e153c00b876303d6202c1e3806703b2004c0a7424d92324dfc48981cd27520cd486188c70ec203cc318862b09ee16f4073824d1f620aec05b82f6831b1974303409d9d1200ec48b83ed0e263a2401d809d031a0fb2174c1cd110a0c24281960f0c610276744803b013a0fb422981cd110a246448b859f0172204417482a9279e08e406080cb183e2bdc63c865307ea174462d43f58bae1bac7d58a331a62395452783f485d32044744803b013a0fb422981cd110a24642148c1f17a231e41cc8909176605a417485ad14c20fe433243f58e8a06e40b043ed922e0faa04ec03b1d12245c48c809d07d70474087881101510276b5d809c857f0a940fa409d80763a2410c891b0bea0cd415785ad27aa245c13380b9118e1d740b4919b1dc20e2446e8a93153a35944c98ed9013a0fac1f6826711ba2a744c9801f153e255c76c8a931aca2a6c72a8a95135223a43758fab019602bc09783f506e62f546118bb704da42e415f862f037a100a1fac26711d2204440b88150d26307c5d98bd10e221adc3178402813b16b400f8c9d18c231fc6458c2504c22ee4a12881d103607040de894f0e8a3c744c180970a2e02721f6cd0718f90fae62f881118b50fa62be8c4e85d3118c0e6850300da1e6a0b4c75f0eba0cd41d29695274205a2157c309228a244c97d8af5002104f632985d70d4a04f214dc2af149904f609e884b0069091e35983e882c3205c40a81bf02c2259c14d40958ca61efc46e8a9d1db2500c0dc82470d5e175c35280b920622a7c4ab8a931aca2a6c72a88fb284a137c5c88b85012a0ba442043e7885e04e41ea405790b6355a029c5d70ca610d445188ab0616014c27083e70de211d44b083eb00ae07042c196e287d71d1c2c283e98d6e2e02029c5d711560c2c15c84350ca6148428d858323be500c3a386f10dda1adc02943e78bae1d148188056871732ec08b838b02990bee94882fb1cf90c6e6de831a86770cec44441dd80aa0772136c26d1d310f960b595708147197405143e380d23e92094c12900910f86343872e802b1a1c00a40138d0e004a1efc6872bcd0556343815482b71a1c0ad43dd8d0e) (q (ReplayFast.packedGroup 6 0x203c01e90f706810dce2eb8a151db2468c3a286af0366182c09184b928790ca6194800886e3098c369838f24390da647d838900aa0d2c1908dab282e04a40628009065202a408b814b04c603bc07b8d85156e269435f835322da0bdc46292951e3e182c47c811f116e22bc255882d0f2603421a9c3f922aa3cdc36f812f0c16132494a835d040602ba1a5c41324550ccea0b8129018a21a43ad8b1102ca0c22194c38f287d0c861c58cbd024d0c766d5811e8047107401188f88333066494041bb83762e0218dc6070c161d2c2c583bc862b0c5404c88dd152a29bc4658c8b1912321c2948919298d0c5605c85a106320c543894319919630d218ac92502da026446e8a9b1b462a744c9801f1db23954029826f9196480a110c14b024e043c08e803d0166037407b88471c8a2a0c5458a6f1db207fc7dd42018132237454d8a9d1caa368c4c98ed9003e00244658c8b18f2321c9018053186905fe00b834913a1057e32e82770146057c8aa820706be029e053806c82bf20fc0bf40a78e2e101413b85ef1236029c050815f051601ec8aa8db6814f09dc32e80a722aa081c051828b09e62cfc137835880db09dc48c89170cba3bcc315862709e654cc036820100924554aeb93332ea6463a036c65d0c56189c2799533122e3bcc04c891b123209dc202806d0296049c054810f023a00f4059814d108e39a418997e715062a3408b8a6f12ae03148aa80f51a420374302938915860f2c35f406d9de6245c32e862b0c4e13cca99809904ee246448d8f4f018a45541028db703360e2403680251196322c1358c89190e3eec7bf88dc814f242c9bf831d1426088414680a684434dfc487890b0442284c053c0a7136d05fe0358f1f0c0e05fc47c408f8f52023a187c10f0f6a043c74f826192361af2117c73311f6107408f41319b020eac1878131083e10342108903120236fc37483bd0776162c1a192d10c163e3c0e28260826304c44814143898e1752098cd81075623e437486f5077a0eec0a1822f04c20eac1dd83bd061e371487b8d150c06182c3308131249e4b440e2968a84c309848e98c5e845f0eac00781730611050e1d588f907760ef418a800f106a0dbc1a387f5028605cc0a38a090022182c03185270a6a52f41178798862b1514b458ef328b60984c268c5e861f23ec08f4131875610a447d813112061ba41de83bb034e52c4184d0f70c1504c61d5817d0a2a1124247830901e204c42f043098756039c1de834b0bc100e635783ab0dde00e482342fd8b1a0f7217dd295270e01ea17cc8c50ec61d848d842e9877e0ef40d48ebc8047008c0a683912d7603748c4831e85b31ba41de42bb8bae0c546c642af86f20ef214cc6fb0df223f445582b922220ec418d428986860ef2142c149077d09b632e90e9282613ec779804b0a76164c2dc85ee849b2adc5378418847718cc32d823a84831d7428084b68477106c077421f86f21d62109c37113d5083e161832127c500f601e8213125a0faa01ec03d015107f63a2868b07a907ce34890d30e8107ae17482ae83a710f435f41c781ee052c09680ef0306136c8188b78835f15141de41519c12553c7cb40b781023e5c017400396aa26f43f88e1f0006129c7288dcf0f4a087a006c9eb066e5aec46383ad071a1d740358151056a003405b963501ce08ea01ed64f0079039e1bd8369002100f61f58213125e00f2044c1a902ad00f610980d7023a022435e83eb101e049c01e83ab11f20fe407386bf086204dc0598d3b156e26940d7860b02660efc09781d2835f1af409386bf086204740598d3b157e255c55b89a5000a0fe40a581970322180c0d783bb0dd216fc0e386610cba188406e80f721e61e8c1c48055069a0c620e3c6e90c661af4218811d016634ec55f8957029603bc24080d1112603dc33a80dd038243cc2439843072e0c0c2e5814d0fae230a0d7c6bf07f204bc1ea41378d7a049c35f8431075623e41fc814b027605fc0cb81910c0606bc1dd812f25a2071407781371b7d07163188501041d06be35f83f9024e1af40a586e90b7e06bc43a81c70022198430f80dd038a3edc02a959c838b3b8485b41af8d7a049c35f843102960dec0d681af01de36fc55f8957018a0fe409380dd21e60e2402a834d0701065e1de9599077d064682b8f052c460eea09dc6bd024e0eac47c83f90c1604cc1d583bf025e094435f8431120604de55b89a503a504ce2c594a481cf0eac4f540d1823a02cc0028b2d0ffd027633a8dc8807b084c06b80890296203c01e809d01a21af437781270872241c55b89a901ce11da082ce9d0c5a03cc2578b3f0a72012a073c0e70d7d034604e821301ae00f435f814b01121af440780d101ce047437788ff156e26a42a4869081a3027406b803d0d7e052c04486bd0dde049c109811d103a206c408812d101e03440598f5315722adc55e8e7f13523b640738ceb026e4e9408280970bb6288c4b881330d2504de0df81b91a1904163d185130ee90346109803d0d7e052c04486bd0dde049c08e881d10362044096880f01ce04ec0df8137085210ec0f88105144e03446f28cea81a3052c319819101a23a749f6816c83231af4077863d0bb64e92068c33d01a104de0a586bd0dde04da09dc80f01ce1bbc093812d12ce2d5421d8137860a241a08ac413066e2e5a073c6af13d5) (ReplayFast.packedGroup 6 0x97c238416382e603b6078860680ab03b436f816300aa0cd41c4886b018a04fc0c082030c161324b4a80af02f6048c12c82c6830301fc004839911962f420bcc4cb0fd5058e6d5807f02c60e6c12e416381ea01fa081c25d073603d64658bb281db01fc02a83350712455409f835b06b2031c0358207086502d60638dd880ff015419a8389016a032c076886b027e0b4403f80df80c20e0a03fc0ed018a015409f886b05a23c7c87380ef084a45540198101016a032c19a8363047e5bfc101839f0c1627742648985013602bc06f818702ae02e403f40ed824e015419a838901ba0e5c0a682b101da455403580c706b503b61c48055024e03741cb814d05623c7c19a80f506b605cc30384130d7e03b405c8919042603c207ac0670712015409380dd072e05341588f1f016a032c19a80f506b20bec101847102060b5447c810b80ce163c6ec8595023e231c1c084b301b1040e02a812701ba0e5c0a682b11e3e003c08e80b501964f3c05980a9071203dc3d181031bb2042c08386bd023e08ec094410b80aa049c05a80cb01ba0e5c0a693cf016602a407b87a30d7e03b4083c0b912320882081c055024e0e5c0a682b11e3e23e207ac055024e03741cb814d05623c7c05a80cb066a0e2408180f50bfe11c411183828207104c35f835700ce0e2402a812701ba0e5c0a680b501964f3c1588f1f020e0cd44078f010b1e3374037819681ff10c4166406f823a02cc08788470132019c06e80cb025a0e041c18ae50416040c13b82d501de098c0a580d301fe11545318a6f00dd040e02680ab04f503d602a812701ba0e5c0a682b11e3e0e243018413016a032c9e780b30206041c19a80f520120e0c113822300f63e8c25984b5023a065c2ce85cb0eaa052c83186bd039a4ebc2ef81e481eb3a9c02a40ed824e0e5c0a680a90d7a10c407680ef01ea0c82076c6bd01ee015409380b501960e5c0a693cf0166041c0c0807e816b049c02a80ed016a05341cb80dd10d6031409f867505a2455478f9220816b0e2402a812701da007435e82b11e3e5bfc19a8173018e0b54035827701de097c0b5807b016a0e9c0b1811e803b0ac478f8335122e0aa404c8173018e01ac13b833505623c7c0b980b1055202cc48b810f01725bfc06e823f0a1e03bc12f89190296098c0b58fab038228cc51b8d311caa265452781bd217201ec0858fa3003a0474423919c82e70d6cadd860a81db015419a80f701da245c11c810f02e605341588f1f118e05e4062941716ea05a430580ef0296060c05984b92af505e602a80ed02e605341588f1f122e08e405c8127066a0e24026817903d6084c05580c7158e01ac03d84711f46196c110417980aa05cc0a68917047203dc07782350356082c6fd817883570e2402a825f066a0ac478f838306fe06ac97e857b123203c212fc22304bd05ce0938055066a08fc1cb80dd10d604fc1688e67041103b6054812700aa0cd41c4817301de03d44638321029a466ca38839701da0372190c3ab00aa0cd41c49417009a0c8420991550696182c0db90f7099203cc1de8383044e039a1a5c33506ae065c13883a700f50c8602a8335118e0e241ad82fb11f2031c2578dd90c06196c08f40f580aa03dc09383350712084c06380c501ba01341cb814d05623c7c07a8413154636dc1ac800f05f6455c17fc0b702a90ac6211975881eb049c35e86bf0862015410980c501ba0e5c0a680c7066a0e2407a8359001e5d6417d8203023a00f403584710cb6052c377832105620dfca3582ff053a0ca600282cc8563082c158817886430cd49e783830166082c158c7a312a903d609380550426031406e8397029a1af419a838922aa0d5c17886030cb6052c377827100f603d49e783830166082c3d189551f46047207ac14d0d7a0cd407a832106fe4efc105817900221e8c4aa82b102390c861be954508d909c6111827116dd0bc619a85ff099211c45a1822304e30e0c13881ab05e211b2109c3350712545c1ad82d1082645542128f1f21ce181c30580dd09920e5c0a681b7168603ccaa48157015d05ce35e812700aa0e24307807f016a060c6d58234816b183c19a802d1a1210a421886bf082600cc763924f06b60d648da8173173e2dfc9e7800f000901fe35e860f0152049c1c483ab00fe031c06280dd072e053405a892d021e04a435f819708621514c26811d001e0d0c8aa4129818e0eac20996e704260bec035858f099250041de40b5818a0eac07881e521ee065c1df96e7141227aa03fc3ab00aa0cd41c4835b0c0e182c209915521ee16641de874b027501561c48055018a0c84a0b81291b560d2c03f82f71e3e182c87b8329024e045c07786bf06ba10ac05a86bd06d23424a1883be816b0ca41ae80550642505c09480f701de36ac0a58127018a0bdc78f860b097201fc1b889170c2e02d411c8a331a6239546d18a4f1c320de4059435d80aa0c8406282f71e3e182c1b3915509924a54065838906ba080c057812f07f2505c6d5807f06e20d2c0948117029603bc07b86bf06ca0da435e80b9122e02d411c83d506e6279a1b3c0cb00aa0c84a0b8129018a0bdc78f860b21ee36ac03f837107120d2c8b688f9252a16642558369065201ac35e80a9022e03bc07b891706ce3714061908301650bde21182f686f303dc2eb80b923461d143578b8f0c16))))) (q (q (q (ReplayFast.packedGroup 6 0xaac0a68267062601c40e48675172e33d430481f7058a02cc26386f3042a21144298851049620246cc89b5078e27dc54285bf278210a41864071829a02e408780f7014a071407783510c6e02cc422875b00e20d020e2d4130cc243dc26784ab2b963fca0b7c0c50296043c87380ef02de455421188f502f203dc3058281038907fe1a0887b00e1071605c860b19ea12e4059935d21b238620b7d6ff11f2203c0078065018a439c07782630296043c08b812d01ee08e40c185d702de071494a860b094212e487b84ab210602cc71084e3255a21445a69328838b03143268b970412005c9dc416f81ee031487380ef066e045432680b302de053206dc05b008a047c05c814b022e049c02a80dd01b61abc78f88f711e6427407781c50146231c0e382f9040e054a0e2c11701720374087909d01de071435f842b038203dc026935914ae255c9c48489029a0c0c10382d705224dfc0e3929503fa508c7578501065507f6055972704e9071e7d1873706bd071619b814114760a5c75b94950022176440440db80b6011408f8117024e015404586bf01b6071432e8fa90b01071606e80ef02d6098c95441bd84d2028c7d140db81721afc08b842b029603740e0810f01ee05b42eb80db07f2121444e89f313f2269476c81fc81b7045c00788f9018e203c30584b924c2241487b84ab2106181c05980f1118e036c37486310313450c9338e0e81b7043c0a580f70bae05b411c87450476293c4ea8a1110ee0daa045c413066e27ac00788330bc2031c0a98417040600ac463405b808a1f9408b812700aa24b448b882d02961af40f8808b018a036c35783ab1e3e1b8447b816524be1bbc155814d15722adc55e89d51a6226944d48ed926e6016c35f82110eb621a499c880504fa0b141ed819b03121f244b14189a1ee504c0e3405b866e0a5c15a95e9025e016c9b040db818a052c08b89eb294a23e487386bf02f20fe4077826322e6044455c8ab7157a2afc06d89d51a62269476c895706d63cdc1e984850906077c0df82ad038e0622045c91703e21af4022892d029620b408b812700aa0374109808a82bf20b414a88f71e3e0cdc3f0819b16fe093a045c11713d6529447c86bf07f243cc4f989f1134a357c1ea925f025e0d0c1df4045837a1af448c81bd0d7a245c087803d023a02a408b812700aa052c04586af1e3e108c0af8101018a0bdc0a682670626071428781c90cea2e5c30481f709721dbc52f8a5b1376255c54182531c3a3afc34e80450b9e128a0e2c10f029a0c4c13380b9022e03dc0528e43150a2a2c73f8ed9296e468c05980ef2d76198419f807682bf022c78f84230d5e052c0de86bd122e043c05c811d022e049c02a80dd213a03bc0e280a3118e07fc35f842b004e02cc124815f0299009e32e80271a9107fe2028a3b27024dfca089744838b03740458f1f05561abc0a581bd0d7a245c087811d017200f40548117024e04b407b82390442175c9ac81ff119a2934528884d10960c4c4d4814d040e04d435f842b113a11dc1fe86f1199e2e0425e8586826b0cdc6a085f6811706f435e8917007a047409380550d3e0714062808b039205e41f1806a811702e4a0c80ef04c6052c48b810f0152045c09680f70472175c76480b301162114426884b04e20fe420991550d7e15cc21582b7027204d45aa8b81172a2dac4564271818a245c47c81778c1609742cc8905095601ac0bb933e822b50640628917066e045432683e300c2029456082088117022c72241c5837a1af448b869f0296043c05c8117024e03740e081c501de098c0b593ad2a1a28dc95485d7132a1afc07b898d066e02c41f1806b04bf132c30541c58296049c06e81c1037a1af448b810f0172045c02a81c504be0fe42099155090a1afc13b89f313f203dc0b689a51db2175c0fe889c84bf06f435e80dd0296245c087811d017200f4054812711f2089c07b8239044207fc422825d118e0cdc94a84f10a02097caca80a484bf4dfc9d792d9122509769308ee10c1507fe7228a83151629bc76c81ff2495089e32e8581044e054c6db423b8296043c07b823902da175c7b58e44844f245c32e85812d76057a0e2c1bd0d7a245c34f80b9022e049c214842b0d7e104c19b89eb07de231c164806b04ee4d4411c8ee1044106f601e811d022e049c21b81bd125a045c093814b038a084e35783ab24be1bbc18240279dc2009a0e2c127022e052c0e280ef14f6037410988b7115e5bfc07780a901ee0344111c0c50c1624142558e02842704740938117029607140778d89156e269455c8d3113aa29ec06e80c504c610dc47d80a9025a01544f594a511f21afc2b9817907f236bc07b81831e6e0f4c06884db03be0a0c5bc8136838b088c09380552832052c08b8437023a084c481925f1a7609441dd80b32286352487b81c50c15088e08b8127086e1ba4481814b11f602a402a821301de0f042408a7b01ba0314b7f860b01ee43dc06883bf0352004411188b724c261e2111c9eb0275084e55f8957007a0474a0c80dd038212141fc88f92dfa27146ec826909e20ca20dec265059906b61c092fd2ea606b448941b780ce0cd40db860b099203cc5a180af2876055a0d5c86d26c1040e19a835704e20bc403d84b50b3a22f44608d6280ff376408f405580fe01540814181886234220b9c6df01e2) (ReplayFast.packedGroup 6 0x14a0c816d00aa23e408f801b1bb220dc41c88b7115e43dc267801709e216849fb801d20fa01145498d5f2bf2360416c40458f42237200ec945050a04bc3778d4f156e26a401286988037182c30180c70cb601fa002c055024e011419a8005003a0fe4209915511ee23d400d84cb00873e8c39b860a806710c4ace8dbe803702a409680f7003602e448b8919021e08e40a585d7002603bc13181831d1202cc1a884e326ba030c17986b71d2a28cc69882e7038206e44288e55149e154c0214013866a33d4009401b8d7a00cc49680d12bf603bc08780f701ba3a24059801b0686065c18d40d1866a0cc426040338d7e1af4218814b006603bc07b8e891b0602ca019c14b0d7a0cd4a0c8fa30e6e182c06e90f721e60944b6e401d800a007401986db0cda1b740074033808a04fc06e8005066a049c0a581c101a202e406f86af11e633d400982630065004e07c801281bf0cd447c800f106a031c1af835b07463ea410440d1808a04fc06e81270296070400e80050d7a047c41688f9052a1abc1d586e10dde001c019c16b0065001e19a865d1f461cdcab280f309ee001c05780890c5500760228005066a049c02a801d01a21b6c47c800f106a20cc063835f06b60e8c10480d3802e4c9a068c10f01ee04fc06e8335024e052c7d1805b0d5e3c7cbac8cf5029a47f4059405b91f2003c4828b3a803b03dc09f80dd125a245c416814b02da1af447c81c10d5e0eac78f86ef2eb21d040a68a4f149601044c78d5f022627ec48180b10d7e10a4a684005808a0cd4093812d00aa047401e801d0d5e1b6c1d58f1f0dbe052c15584232eb204fc0a680dd0382001408782670626233407b805b118e02b4131816b0e8207cc5268a5114ae26a472a89570d261a749c481932356333a056c13f2eb2012c19a865d080a07ac2f780a10b6e39d43008e4f0ec9016e093803d003a1b6c0a580451e3e108c002810f2eb2099c0a683130756047433e86bc800b007436d814b024e011478f8423027e03740e0811d07561abc48b86bd0dde016c287800501de05ac383874103e6293c525854b0a9234c46af8f71286e17e4056400580aa011419a801d0d5e1b6c1d58f1f084602a409f9759029a052c09380dd0382245c35e86ef00b6225415580d10d7e00140138442800b1af421886ef0382047401e812d01660014a1b8f2712b65a6c55e83fd1db21c0a068c045066a007435786db07563c7c211813f0296049c06e81c1122e1af4377805b0cba3a7413980270eca001427993a50b96041202dc14b02da00ce14d8740803b049c022801d0066016c20986bf123200f408e81270d7a099407f40978406575a02dc9190d7a099401e811d00b602a448c86bd04ca0474087869f00e20534a428f8b150610a45379725249d01c648c833507460ac4aeb820306b60bec4a280b702aa04a202dc0ff0d7d00ce496801d807a047402283350296007443580c500660e9409f90e705a24554077817901ee060c02d810f1d9202cc037c169118d016e05486bf0296011419a8127122e20dc35e80d10276060406593cf01bd00760a5803d023a049c09680dd0382016c0878071012e0fe420991550d7e08bc13b86bd01de098c0b580b90152115400e814d04ce461c814813713ee27c40ae82c116ba04e40698976803b049c0a5805b012e104c11786bd008a02e4038915504ee05ac35f8423007a0cd41d182a902c600741ab806e812f01c402d810f0296049c06e81c1007a0474022812d00aa047c05c88f9015201b4077826302d6025c35f8455020e05341339187021602c409b815d271227d44fb898f058204340698b5c82bb10bc5cd8b5d20520b044fb41378e8a2a1c75f410b91f20cd41f1825f107d041e022805b00e2047c47c8335024e0e8c158835b003a0bec41f80cb0215025e171907f08ba3d8c17a8f7680db0cd413b8405118e197441f81cd0c0e160416482cf00da07bc485830126fd01c602d814b008a0cd40389155045e1af405c8239044207ac078822480e303dc02d810f01ba052c0228335024e01c40548239020e07ac1318e4d029a0e8ca3a8ea680e3047c02dc0dd0296049c02a89170d7a016c03883f90826455435f8277086243ccbda80ee80e3016c054850f122e1af444a814b024e03740e0811d008a0cd409688f91072376441b815d018e0d7c1ad83a3029a08245cf801700c603bc131816b012e1afc4e288b900e1025e8688ab915762af469882c11db242e43a28f1d012d01c61478e09249e052421483dd078233ec586405b823a245c35e814b024e03740e0805500b60fe420991550d7e20dc21890f312b627c40598d5f13f604da02dc16d01ee0374054805b01de03c403891131bb101c648b86bd0296034409381c1008a01544f581370d7e06044fd860701962ae405893cf131e37dc0a6405b808a0cd447c88391bb2031c134835f06b6005c8f9404580b636ac022805b0db601c4336858102ea07c6211842505a905d600b9295001e031c1af835b0406054a038c0dd008a016c48c81f10d7a1b6c08b80f700e2031c007841322aa036c077817501aa34240b7c343032d036e32d8fa908e101c607b89190d7a1b6c26080ef02ea0354684910d0c161d2c87b83bc80b7016c08780450152045c093812d00aa052c08f80b901b603140b786af1e3e1b7c47b88f302ca)) (q (ReplayFast.packedGroup 6 0x237454e8993003e0aac1d586af1d3a034c9fb80df153a3b645498d5f02da36043779071020e57f45d38bfb2062024a06fcc85020e3072069c01b0db6047a032c05502da001451a88dd1526359454d8a671d42034c032405b9196011a01bc01b0dbe016c01b85fb01fe133a01bc05b00361b6c36f8f1f0756001402a80370276045494a815b01bd04561af82050229056e12083cd010616fc757413b8dbe3c7c139811a806f0154002801b0db60eac08f805b1e3e17f401b80df0033013477092270a024a5403d820503361f2c00c40378036015400286db075605b408f85e7009a3c7c3578337041e2dfc01b82d7008a5c9c549844b1abe16840768d4f026f30ac7728bbe81db1bbc9fb405b80361b6c37081d90dbe3c7c1d586af000a01541e0811f01da016c30084cf002e03ec255811b08d200540d88875024e019c701879d01ea3b940044115822a0d7a093cc8501f2307208dc337082e0456103824e80b70154002801b0d5e1b6c1d580ed01e21824058803700b503b60b6804515362a4c54e8a671aca3b64032806702360f92033c6eb0dde319a032c7f70d11016e46582e4806f0cdc6a0401b803600dc033805b00ca1d847534067806e2464a0c81e5003623e44168239000a015401b89192832060c46e8a931aca02e403385a101a7232c61a8c5b26ba321a033c8f9120a12ac87b81152105019648c80b9001e031c02d808b01da182c3b084ab118e06249d7808103ae056c0c24037803623e4416800f018e019c08f8037066a0d7c1ad83a301a6462201bc01b11f220b408f8dab001e031c260806500ce001402a81750c0e182c99387570e96498487b8185077a3adc11c823511ba2a4c6af815b01020a84c53884511965e4a00dc00500aa006c48b891911f21a7c11c8127066a04fc0b688dd153a3b6409b88c70b424984305803702f202c44078239027e05b446e8a9b14ce0cd40f585a1118e183c54f8957153a264c72a836301721ba437886ed027605dc0b484d70c62058c6db918906b105de61c8c2303da32720b4c169184a3ad4610416982d2072c75a90b51aba2f4a0b4cbb9187630340708bd682c705b40658377122621140e58c251e4a2ee209dc0b111ba2a744c9813f07460bec25988cb0c622ecc02396c8806f07ac05c8deb20fe058c01b83df1eed04de19a88c724c20792093c01b11f2245c11c869f123202e40028055026e049ca0c816d11ba2a4c670813b120a0684255922703f217fc1008177121618c40658e37001104ee4078239283205b446e8a9319c22a6c72a860b02d202ac2d081810dd204ecb4e826f039504ee026813b118e4a541a7817e8277013409d80850102271c9988630830308e40b688dd0b422a7476c8179919630d46458047280505a605c96bb00f609042c783cd089a4512093c137003623e448b89190172001402a8127018a079411c818311ba2a4c6b28ce11536299c40792610b3224142d08195107e005c25586eb05ee02944ce94cd2cea5a746ae9204826f006c48b869f11f20cdc09b9419118e013412e92610156182c0b1813b02a6066c6db9188827704ec1aa82031aa5058e05c80850102553c302815d82aa1d9209dc1cf04ea07bc11e4137866e006c48b82391232001402a818311ba2a6c53381270c9a0454094c8cb2ffd049e11c818311ba2a744c980ed0162232c0ee41138dde57e2083ca9d13262a4c6af81072bf2240c21495fd27aa01fa083ca931abe302454e89931536368c44a816d0dd21bbc8a7870118fa2ec46028cf1108a1fdc42f86ff179e0bac776832e816b1d6437493f7012306840488ab91b82041a048d0d120d223fa03fc431180a2f0c5d281c1059501c611c801d91ba2a4c6af81a30226049a00dc01d066a23e40388091003501c647c801d027e01c407680b5023d01c60d1800500aa007409f8235125a08e446e8a931abe01fc03881279846306457c8c2480e3007403f800500aa04fc11a892d047223745498d5f1536395403881138226317c63092731801044e37e910f21a255f457c8c0c80e323e4496869f101e0cd40388113120a182c03d96bb1f1e27a462f8c6118ba0bb45e54113802e455c0aa80811eee00ba03fc00500aa04fc11a88f9125a08e446e8a931abe1a7c19a807f022624143059401032e01ec1dd858f250a020c2b541138e420ef41df81a9251901fe47c892d0d3e01c4052807f120a182ca00807b077a3454890924f1cae10a4b45407f91f224b434f801722ae01fc147887905920ef43a58a0880ff0ebc157401d803a01fc004800500aa23e4496869f1b56068c11c823511ba2a4c6af8ce1022659643748127077a3454094907d026e04e66f78c0c8253044c19b95b9025204de8e9977082532ee47188bf2824f1bf4b2c411398be2f9c630843723a5043646e8a931abe042e9fb81059b02443c62c401d800a00749fb40c39196531200ec07f11f2047c6ec80c701da22bc45b88390306001402a81e5044643dc48285a1008a005c00e8a931abe030c16c95f880ff041403f410791ba232c5d9865918690416a0c865b0c0623e448280ff8956489a07cc16d0b4241f46c086ef15722adc55e8229131e27544d48ed9003e232c23b8bb3186a2fb40238c070d662d9c7888445090a12245c182dd16a9037e0b680451526357c0d180c3a0fa36043fb94a280ff) (q (ReplayFast.packedGroup 6 0x19c1f24093818e006c043c1fb023d0216afc81052bc21b4a03ec01b00ef0014032c8cb03462ecc2a88c5a803b488c0a185e50799006e00c800500aa1b6c33685810036014c3088065125a025c133801c80d32a4c6af88cb09f1019600c86db0cda001400d805327ee065437e88cb0191005e00b92951dc2446a029c1970322180a00dc0190db619b42c08017252a031c00d82d5006f0a4c559802f051e5af41ef85e3043d006e02a80050db624b400c866d0b02031c16a8017252a01a41028293156600bc9f183df010a15ac47283bd01321ba430893f711ba3584c204019800a015400d86af0db60eac78f86df006e20d400c89170472014c062813f05ee0714052818311ba2a4c54e8ce11db20194462833700ee07fc08c4077955e4b54105887b0f29019600d8f1f00a6006401b8cf5000a015448b82390db620d436f81c50306237454d8a67018a0bdc09f812880a7006401b801b1e3e20d414a86db00a60cd40098fa301e201da029c06500aa006c36d816d000a006448b823911ba2a744c9801f1db22a4c6708a9b14ce368c6cc8e550dc2076402680371e3e20d414a83ab0d5e04ec08a88c5252a00540498087019a02ac0758081030e1c9c11e80ed057a054cb4e836103ee0b146aa8807108a59d479493170bae01f48f0897100a63a2c4e482ba81db2a4c67088fb0fca0c0c1618807108a24340a780cb03f20db478680ed182a38dc5fe40ed953639540768c251b1a4aba076ca9d1db22a4c6708e3726b23032075c8c51c1e52549fe82912671033694a88c510f6140499c829104b5021e55792310416032c0a79339053a021c16281fd25a9024e07880fb0c12053c6644065800a015400d8019122e08e436d816d11ba2a7476c8a9319c22a6c5338e55009a00dc78f8835052a1abc2fe807b0ec23a9c0328093118e03f4913834909ae12c42808805015621144e882792cea4b542eb92e71ede01f200cc01b1e3e00dc36f86e107561b6c0028055023e0064062813f05ee28d4027808d019a504c33084cf020e03ac7a240cda0fa060c08640bb9526357c08281a2811b0cdc7bc8297056a00bc05d8155078e06aa00cc03700361b6c08f8f1f106a0a5437083ab00320334076833506be1d447d182c501e602bc07f80838112055c3188083011903fe19a802f051e17640d540ed803600dc00c80cd0db61b840b6811f1e3e0eac357800500aa04ec08a907d252a041c04081870b4203b40228a93153a2a7c6af8ce113263b644ab8d81003e31046158c91177e2fe464d8c130f723b944fe821d0dda117c5aa40eda52a21a4280825a819b3c7c41a82950dbe1b6c078860900ee499487b810b2ad25edc4884019806e006c78f8835052a01ec3b08ea7003600dc07f8f1f106a0a5403d84a10bfa1b6c0b6811f07561abc002805502be006483e804515262a746af8ce113263b6400f80cd01da3604c128740819b41f46428bb117d630145578c7b0b66033207fcf1f0dc21b6c08f8835052a01ec08380830ec213340b688950fca0eac357800500aa03fc033810b066a33d4022850b152a12dc4d481a482171b6c1d583c11e3e1b8408f810703b2057c07d8469002a06c2083c76110da3f6499c85630522004207fc16d190a30cc60e8c59176231e43dc93570dfa1c1c5498d65250e219201bc01b0dbe1b8478f83ab0db61abc0028037122e03fc08394130cc2133c25586270dd20f22083c01b006e245c07f80c51e3e0bdc052813f0dbe1b6c2f982390dc20eac357800500aa060c46e8a9515362a4c54e89a91caa33846b28ed90b42041c08c96bb021623144ce84d7284a317c62d8c2f183231845e588111ab9042eb5d80c5122e042c8b64119ad3a565c8d196748217231c932875d023202bc097808902ae069c48988451a9a131460c4107856a53449c08461121a243c0aa82fd0b92135ca12944e81ff006c01b891704721b6c357800500aa05b446e8a9d1db2232c5d98c1f186a31e49ac8c8a81bf0c540044093800a015400d891704721b6c0b688dd153a3b645498ce1009a0eac35780650272379c16986eb0aea1b4a032c9170dc23c7c1d5833704e628ec5bf807b026a066c055823d04ea0b0c704924f08c2055201bc01b0dbe1b8478f83ab0db61abc0028055006e031409f82f7146a0194a0984cf0126168406f800922f20c6206fd07d1526357c6c081a281270cdc20b82ff0569019651a818311ba2a5454989a91abe019483e810a80cb0ad4a68812f0852041464280670d2500de00d8f1f0dbe0eac36d86af000a01540b6803706c65d6451a88dd153a3b6403292650b42024c2088e9d01bd024e02d85a080cb015400d86db02da001478f80372eb228d446e8a931abe0cd41b186e107561abc032860906be03c4102860f01be3a7415a80b70126057206fca9f12ae2a744c98a931abe28d40b685a10d42037c6208c2b177e304c77286f10dda038206fca9513521bbc23b4093866a0d7c1028e9d056a534405b875d2be610a422c93d30c621ba403f8d81026d01fe4818c8480cb001402a801b0db605b478f80372eb228d446e8a9d13262a4c6af83ab016201940498ee101a601fc08993f680ff32146198c1d0fee01fc48040d38bfa0cd437083ab04e62dfc03d83590966189c316940b06ee05547634093806e015400d86db02da001478f9759146a) (ReplayFast.packedGroup 6 0x2a6c6cc81411c120754a188125119600fc6458bd1164e1942009c00700320724326801b018a0d7c5cf8675027e001402a807700221b6c1d58f1f0dc21b7c479811f040a182404684c70cfe1ebc00984d1015e02240ab8629033a14aa009c5ad11ba2a4c6af8ce1020a4b5a008c0192dfe001e00d801900421b6c78f86df11e6004419a975919ea012c00389170026231c05081c7058a009c00a821b0bf6150200ac8970b7a0052013c5ef0b1200564408808800f015400280210db6006c008833519ea3c7cbac8037153a3b645498d5f152a26a447982950dc20eac3578019000e025c06686fd01261a44422854510120b140e340118036008447982950db61b840ec86df1e3e0eac3578019000a0154013811b022a231494a80a309420054085816b01f6245c0a781f92672201413e82c50522158c25883610022054c0c38a7d0132237454a8a93153a26946708d6513263b646f381391aea007c1f99317008e3c442158e371696027c1ed4047974a4eb460040278036008447982950db61b8436f8019000a015405885fd00f61d8401389172e56012402380a3118d01263b0887b09ea488c99c879b0fa218ea013c01b00420eac36d86af000a047c0af907d119631e464880ff1b01008600d800500aa23e4007880f105a031c013891900920cd41af835b1f460e8c0318267173e05ac46e907f152a2a6c54e8a9f14b6395476c89570042232c5d98c1f18f2322c5e8862f180d012601389190036003c06388f9105a00640028055011606f4121860b03f2131c94a8cf50132232c46e8bb318b644bc7718a92804f006c00780c711f220b40438018803b5cec2f6401b8032001402a801b0172245c48c801d018a04fc33a81c900922e5c0fb806d0d5e3c7c15582050c12131c04d80a7118e009c3b240a78b42099c2d688dd11962a5454d8a9f15ee307c6448c5b17da322c5e88b27135236644ab8d4d0dd6092c8d58691041a151a036c1c9018a027447c83e3107d007600d8919122e02e400c8005003a01b419a835b0746099c05386af1e3e1b7c46380ad11962ecc60f931518f1029e036801d066a0d6c1d1835f11f246240f48ea680fb38f42d0406d803a006c48c891701720064002805500da3c7c36f813b022a4a5426380a701ca175426b8099014605ac46e8a9b1526299c6708d651bce04e403e8d74814f02ac05c407da84a3ad462f406d91f2182c26584c7107e4a5408a401d8036245c00c806d1e3e1b7c30085fd018601f4053801c8187246448b83352eb2231c0258ee1020d007600d891902d601b436f80b1122e00640028055003a01f605c8ee12d76231c03d83370156050a036c01b122e006447c807d00da089a03ec01b11f2203c48c8917000a01540b5807d1d42026446e8a9b1caa030c4658c1f19162f449019827190d030e47c8ea1066a245c1d182b105f63a9c41f9169096606b42ca80d880fb006c48c816b0162245c002805500fa099c0f040ab879a16fc2e097b080fb006c48c8019000a245c05c805500fa1f446a09295028612542c783cc80fb02c4023c16b003b02640f0401b8032001400d80c5027e19d40e4801d0c9a2e5c5cf80470d5e0eac78f82050c12131c03b807d09a235240d187af018501f69fb80ff020901de214924f20f9011e00d96ff0031006e00c801b003a01f41d58f1f008e197430484c7252a0d7c08a820501e634e431580af09ee06a41f0404780fa3c7c1d586af0032006c00e800500ee5d64066816b004a232c63c945b008e07ca03ec01b0032063403e409393d223fc3778c5880fb006400d801d00fa021c002805511f22714b7e883901260cd41af835b0746462403081e90f2a00dc2d093f711962a4c033948d1b25024e303860b098e149c94a835f06b6054c10182570f3226da043c01d023d01f600c801b003a001402a88f9010e181c305811f116e22bc2638527252a0d7c0358149028e080c0f18799006e4fdc4658a9319125614a578c8680d70efc82b83ba803b1b6c336860680370154002801d0032031c00d827700d603acbac80930c02012c05580ed006e2a4c6af83350756231c069807c815719740558107814216da075c019003a006c04986af0756047c00280eb034603b401480ff956e26a446584770dde31e2076cee1088503ae2f380c704ee01ac32e833704e62dfc1ec819b00f61f5c279828b0bca00447be86268157197427d826d1dc21f449da4093803a031c043407d80524fda01bc7af11ba00be465826a8053044cabf8c7c803b031c00c801b04ee01ac32e80050db624b48748581098e081494a83590676007401780371d863b4c008822d051a07d401388f9059e0c041bb80290c5500de496800500321b6c9fb84eb20fa3e3c01288cb19125a6c40788f8805f0a4c559802f07bd007636d90e904ee01ac32e837500a600dc55983bd2286198c782401b8032001402a801b02d601f404986af07563c7c30085fd2eb2012c08f80cd003a02ac46e879d119600242a18c7928b6301c2e59022815705ac5498a9d1abe359476c8085012e1f2429f8f70803b001400d801901261abc1d5807d1e3e5d64066816b0dbe17f408f805504e601ec05588dd0f3a00743d740ab952a2a4c54e89a91abe3b640558096819b32146158c91177e2f740338fd28157041437e84290d2604bc763409798b2)))) (q (q (ReplayFast.packedGroup 6 0x3edc5878bf90cae304a008cdab0007001c8aa800500aa004419a80030172245c48c801304ee00fc0f5816d01bd004e004800700220cd48aa86df0026132c0218005000624642d0805b00aa00140039155000602e448b80111232004c00b816b11ba00542d08a9d1326007c2148a9f12ae3b645498d650a1e0cd42b983f90916006cad288c707460aa45b781ad0ec9006e16f81990dd6104478e8745048e042200bc2670552026200ac005000e0fe4001891900aa0082009c0070022000c48c816b122e45541fc800500aa08e446e8a9f12ae08dc1d18172800700540039155000609dc20983f9000a015400488cb03462ecc63c8c5b0066301a001c009000e004400d8003007e015400a816d000a014c54e8993003e2a7c4ab8a931abe2a6c5338da3152a26946e08017009a104c1fc8027085200a45df8c131882328c64283e7000a001c8aa86df19221ee42098c130c1e20dc19a8363118e004c64d805701c2059c1d18103036d004e1b193d500261a84305804101c212e42e68522805310a401495fd2afa10c49ea8c05174a1b3418386a0807f0cd4212841321863e8c39b88c701e6020c057402795262a7c6af8957090a009c02540038012001c20991550846004419a80170036019402a8005002a05b40298a9f12ae2a7476c89931526357c54d8a67152a29bc307889506c615cc1fc85f511d200fc2148069000632445df8c131882328c64283c50f720704217842d00ae122c4b8896b01c227245208a45062e1c2c02c86c51dc9000e0b6843b087210c4afe95852afa30145d286cd0f7207046e88073138257d4af68e410006077c6944069a2aa0cd446388370dbe004c119860b01ce04cc1de4065918e20dc36f83430ec63e8c1de80f306f6039c0d590e32b55014e19a88c7008a2374b5d875d146a03cc9e6403f952a2a4c54e8a9f134a357c4c98957003e120c242803f00974f9c5df403f920624042d9818f05c21c240e081bf08fa2e9200dc01502da004400391550dbe15cc20983f9000a0154078847103b601240298a931abe359403287e5003630546158ba7183a2fec60c86d3020a10fc71e8da909b6000200dca931aca357c54a89a902da012c01f8069012610c400d85b11ee23002032ca931aca357c0328c2b183a306408280851c7a10a42da4065952635946af81db02da012c01f806500d3304c6208c67190a10b437594251c7a136c26f800080cb10a40498085086223f47988ed71801014e02288dd04621e74560404b95262a7c6af8957007e04149f3848480931b7c00c816f0c0d005e08f8015800e109421182d5125a001c2098005002e44ec00a403f975a2e9472e8bbe803710ec21c843116aa30044de913f019e04aa00bc00722aa1b7c11c8011084a104c00280550cb603443018ec30b22074405a4015800e455411c857307f2001402a823511ba2a4c54e8a9f1abe264c4ab801f002a005c01f8049003630ac8878c188037120c00d8484809323745498d5f0b66068a01fcbad221e2efa00dc1b50375005e654910f18c100568aa86df0826005400d8197074e01ecb5d968b0345004600b8011122e001c8aa8413000a015401f8277017216844658c5b0dd6032201fc3f9006e00fa023d371181900fe004816d04722374010ca9f12ae00842d04037919644ba010c05b0909005e48c8011800e455400280170042005c0038413000a0154008803f0345009e6c085a08023005c0b68011023e001c8aa8833082641f436f842507f2001402a8343032e0ba41de83bf0c16181c37481a9025e1644078886d03564a140738fd904fa093c9d3875b0f3a011454a8a9f134a255c1e8802700120f5c8af8484802f001c212842305aa001c008801b125a455436f8573084a104c00280550472036c83e823511ba2a545498a9d134a357c67089930272007c00b910f153200dc3ad8c5c802f30ac5df801717f100de48085b3221e211442b8c19180233bc13e80c08037455436f84130686065c00a4011800e455400280110036008613b806480370044003841320fa0fe400280550042049c01b801b007f03e4004403782da237407a8a931abe36046208ef91855008602a8005000e104c8aa86df0022019408f883708d215cc212842307f20084b5d82a70026182c099806b09920ba41de83b7049e039c43a832519d900863d0816d008a2a744c9801f153e255c5498d5f152a269483e85a10042009e6208c2b1df22efa010c90123425aac2418485037e11f200dcc410f72324200cc0530c0d004600381f1125a004200bcc131c72319a008c007082641f48aa86df07f2001402a82390022005c32d86030b22068c048968b0dd22afc3ac8957036612140044017847208d403488dc8023001c00884c100270d346a04011800e455436f8239082641f41fc800500aa08d446e8a93153e33844ab8011002a014c0cb8357069a3b84009874b074e0b6c1dd807b06d652c41058081057d005636f831a8027455436f841306ae014c0cb874b074e0eec03d94b1002e02041524011846a01c2003c00500aa006400d8007018a04fc33a81c906be19340fb8b9f002602e448b891900221abc78f86e10dbe23cc102860919ea131c00a807520760f1cae5401584ce02e42d688dd152a2a4c4d48ce11aca005496a95971c7a032c057812f1a99005613385ad11ba) (ReplayFast.packedGroup 6 0x17c78f827700a230d44079169011e065a020d3d5279e05c411584512c6a54cc27f879b2c024bf42e08241043217fc313403f800e000c568841d002600fc465826b176601041338bd1005600d41ce8c8728b613b446e4041800e000c984841d2eb208640638f1f001d007600e93df22b900fe001841d000e04fc65840378006107406383ab001d00d610c802f80062b44984805d04ee52cc07e402b87420cd400e93df033e58ac196401d8eb62e7c3be801d2311008600184472605007e00183a9081a111c4f0833d1e924c0c524974316de0a8a004c3ab098e0d1c0cb860a800f1c4c00480070026000c4658c7917da007cb7084f915722aec6e08e55083a147c11c8c351962194c01a88dd101e0e4c47c816517a1007e00380030a3e086400dc003076a1074a4780c5063e0be402e800d252a36b45cf80a5265a20d440590e122410036001805d02ca0482004c003000e590465840078026001c1338fe500120034465826b1dd613e2006c7130012001c7f282670026232c63c8bed04d6301c46e843d15262a646af8c871f6a3604a2d875b118e4a5487083470a020294120853500f10026389943f066e006c0038fe504ce004c00188cb2dc2322463c826b17a2237454d8a9314ce357ca5b89011cca321c21486ef28b6124c0048b9f1a8246ba004c337000610340068dc52d7600248c491ae803708643388002802b0eac00a4007800e32c200ac003081a23e40078285068e0dbc3fe83450a2a4c0a003c013005e000c00d8007002a0eac01580190cba007c55b8a6f083a048447c8f8f101e009446587ed1911007e0098fbd0042487400f95de805700541d5803300350056003801b002600a40158713002a232c55c945b17da2ecc62d8d311f2900ae009802b00661abc07f4033800610741d982f9001e031c7d48217098e182a015c003083a0ecc17c80290026024c082884511fa578c3e883230242201437086df0b1203a450785fd244500a600182770146017a003c013000610341d9867124ea144435683371b9a3c7c0038151016e01ec7f4812102aa02647c783bd11961ba45f68bb3072a1532013c003081a188c79e861d001e00ac013930307e209fc0a18144804f0d1427a8a7c803f10f4098401b8006006c02e804d0472004c20e83b30ce2048435783ab1e3e1b8436f83270bd2081c074827b0bfa1e24913801f15262a746af8ed90126041421488fd2e864604958401b84721c4c00d801f919654e446e401b847208fc009800308e62a5454d8a9314de39546af801f1f7a13e401081310dde0a6481283ab0035008667f8c04803f2a4c6af8a9b1caa000c1d9841d24ea144435683371e3e054405b85f100f63fa40be812102aa203c7c78017067100567de86fd18be0054600401b9cca299437481ae802f39948e986e908520ef4b449168802b212482884ee802724c4001c00304310046374838d05110026a80976922ad001e8b4817c800b08e407b810f015204740a582631d3d000e02a8005000e455421184250dbe000c062809d2832002448b891900220cd443583a50026032ca278239030623745498d6500fa02e2009c3810706119403081d504b2048a008c00500aa001c8aa86df0006027400489170472506448c818311ba2a7476c8a931aca338454d8e55152a26a405c81010ae6104c0088adf17f6306460a8c25183a1b4c5f094250bae42fca01818b09be070c6828f75057100460028055000e455436f8003013a002448b8239283224640c188dd1536299c549841307f200443f28015210a011c0098be708563002009cd6501721bac009842b15ae2f8c9ae8094802b001400391550dbe000ca0c944f00aa001c1fc800522aa1b7c001809d0012245c11c94191232060c46e8a9f12ae1214241841300222a4c6b28ce1017215cc2d081bf0372509400a830b0622232cbe084df1869005626b98850d02519a009c0b90dd62b6c6068bdf17fa155404a4011806e5064a27809d047250640c188dd153e255c2428a9d1db22a4c6b28a9b1caa370405c85730b421baca1281b911962bdc61a8c8b1912137c0b0813c8013002400391550dbe00140019419013a0314211841307f201540088183002621ac1d2801b15262a7c6af8d6512ae005c419811f002a0084214801f00ce00a40658e3d004d00a680483092f6d00860c18105090a31046338c8503664d747d58c9b0196417c4a6401780aa001400391550dbe000c04e94190022060c009801b152635946af83a5066a104c00b80bb0852007c0338021004f319c8688c0080433eac0658380803f32142188c0480370cd40378044802f000c00983a510d6004400391550dbe506404e80c5084a104c18e860b106e04cc03583bd02f64b442408f1902460e1412c804e8027001c8aa86df0006027400294190022060c211841300aa41f4009811f002a02ec02288dd066628d200ac8330dbe0d0c1de83bf090206a443693a28027001c209907d22aa1b7c001809d000a50640088183018a015400981a3020a2ae455b8d311b82269446e8a3511960ee463c8c5b17da301c7d580cb06a5004e00391550dbe000c04e8005283200440c180c50ae6109420983f900aa0c74024860b106e04cc03584c90b220ba41de81a90dd24ae487d8013008a23743ce8a3511864db412a926c802741f45498d5f00fe)) (q (ReplayFast.packedGroup 5 0x213c000803501dd0006001841d029600140a6860f0dea23fc55c8d311cfe589487c84e72dbe0864a47803702d60374000913e800b000c4978007000609840098007000a02cc054800f01de043c001884f0432002408e802514ca107419a8ad12eb2017c5388a7304063c7c73f8abb08e25c3494e80f70cda052a004c219000e043c00280b3109e004c04c80a9001e000c006893104c6002c00a8009017e23fc55c8e7f0eee082c013883300bd009e00a8009017e0eac0018f1b11f1002e0078007000608644988263000a043c0598013075203bc9e88ab7135211dc20e83351fd2002a009c007002600ac35e4013800e043c016811d0152003c0778013004e052a016c0070006098400780070152001400680b3021e000c427821901c6003c0018931022e03bc0b580dd01aa00b41d58032801b001c05980ef021e000c07b805d01ae004c0a582632585001600380a9001e03bc096810f00061dc4009814b001a00ac11591ed0d7a1afc017803d023a0014132929d0a1e0a7c0ac8ab70ebe1d7470393f114de0b1c04d8429019629943f7816b252e0a1c7ff402f9d120036003800304c2001c0548013001a04740a5800f01de043c013d29d00472adc537802514c900360068007022e004c001802b0d7a0864071814b001e03bc001816b01ba035401383ab002a008c08886be804f003c077802d1a122114214843d004e1afa006c007001e004c131814b0152000c07b800d061e0472006c02f001a0862017c0130056001c35e80f7022e052c06e8219000e043c00181210ce2074c01c400f800624bc0074029925e000a007c003000e107448d80130d7a003c01e811d04ca08640178099006200a432e827726125d64a5980bc8063001c054814b021e03dc01f8e4504a22a0c2a28a6f14c900be10c8007001e0474009814b0006246c35e802f007e00c4014403f8152043c07b82391d3d00be0a580030dde0eac090400f80060864007802f00520172007d417000611bc00740078006246c003402b9236000a003c007034500761d08335003a00aa010c31f291e079c8c4400f800610741d994751f52048446382170dbe1b8428080e90bfa01e2005c6af001d001e3898003083a001c332803f000e000c1d08ad1066a1074009800b04ce232c1358bb319122f441ce88dd1526357c73291d328b610a424f837f003f0bbc196400b807e001c00183a115a24c2419a841d00265d6410188cb15ee31e413596e119120104010945b18b6399455c8ab7157a08640128d311cfe29bc76c805f05f63c7c3f6800b003e0e9c0cb4021990e32240018ad104061074bac9309066a0acc15180210432) (q (ReplayFast.packedGroup 3 0xeaca52834700c5002e001892f083a185400d4005843200ac0018009125e001c35e86710d7e000408b8fb5157227540028245087a05341c88cf9202603bc0658d4919ea02948704009843200ac001841d0002001400480290756001c087826711f2045c01e811d0d7a2124010803101ba002c19b824d002d002e08e8005029a0eac35f801908ae1974077400980120474054814b0d7a1bbc014810f00463992004c003125e001a000c003125e000c48d8007015200140a5810f00061af420e8ad10002099408e8023253a24040778429093e007c2e14001800e1af419a800500062b44984841d0152099c087801d0166) (ReplayFast.packedGroup 1 0xec00189310006000410c802b001224bc003814b0d7a002c06e800504c61bbc0088251006e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h58 h90 h105 h114 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z3632,Z872,Z872⟩,⟨Z1496,Z4080,Z1496,Z1496⟩,Z2161⟩,⟨⟨(R u71 Z311 71),Z2846,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1011,Z3826,Z1011,Z1011⟩,⟨Z1608,Z4144,Z1608,Z1608⟩,Z2271⟩,⟨⟨Z527,(R (R (R Z3233 u59 59) u61 61) u64 64),Z527,Z527⟩,⟨Z1158,Z3930,Z1158,Z1158⟩,Z1786,Z2396⟩,⟨⟨(R u70 Z677 70),Z3415,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1371 u123 123),Z3999,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1921 6),Z2623⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2765,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z3675,Z925,Z925⟩,⟨Z1523,Z4096,Z1523,Z1523⟩,Z2203⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2878,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1051 u69 69),Z3866,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1640,Z4160,Z1640,Z1640⟩,Z2317⟩,⟨⟨Z563,(R u128 Z3297 128),Z563,Z563⟩,⟨Z1193,Z3949,Z1193,Z1193⟩,Z1824,Z2422⟩,⟨⟨(R u71 Z720 71),Z3460,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1402 90),Z4015,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u7 Z1962 7),Z2649⟩⟩,⟨⟨⟨Z161,(R Z2804 u114 114),Z161,Z161⟩,⟨Z952,Z3742,Z952,Z952⟩,⟨Z1550,Z4112,Z1550,Z1550⟩,Z2230⟩,⟨⟨(R u90 Z459 90),(R u128 Z2905 128),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1079,Z3895,Z1079,Z1079⟩,Z1715,Z2343⟩,⟨⟨Z609,(R u128 Z3316 128),Z609,Z609⟩,⟨(R u121 Z1258 121),(R Z3965 u114 114),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1850,(R Z2458 u64 64)⟩,⟨⟨Z758,Z3524,Z758,Z758⟩,⟨Z1419,Z4033,Z1419,Z1419⟩,(R u71 Z2000 71),Z2665⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2823,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z3784,Z987,Z987⟩,⟨Z1576,Z4128,Z1576,Z1576⟩,Z2253⟩,⟨⟨Z500,(R u128 Z3096 128),Z500,Z500⟩,⟨(R u7 Z1120 7),Z3914,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2374⟩,⟨⟨(R u6 Z641 6),Z3353,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u90 Z1321 90) u122 122),Z3981,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1889,(R u121 Z2531 121)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3591,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1459,Z4064,Z1459,Z1459⟩,Z2040,(R Z2697 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2750 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z894 u114 114),Z3645,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1509,Z4084,Z1509,Z1509⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z315,Z2853,Z315,Z315⟩,⟨(R Z1025 u5 5),Z3830,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R Z1612 u64 64),(R Z4148 u114 114),(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2278⟩,⟨⟨Z548,(R (R Z3237 u59 59) u61 61),Z548,Z548⟩,⟨Z1170,Z3934,Z1170,Z1170⟩,Z1796,Z2404⟩,⟨⟨(R u7 Z688 7),Z3427,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z4003,Z1375,Z1375⟩,(R u70 Z1935 70),Z2630⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2778,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3708,Z931,Z931⟩,⟨Z1534,Z4100,Z1534,Z1534⟩,(R Z2218 u105 105)⟩,⟨⟨(R u65 Z405 65),(R Z2883 u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3875,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R (R Z1661 u41 41) u49 49),Z4164,(R (R Z1661 u41 41) u49 49),(R (R Z1661 u41 41) u49 49)⟩,(R Z2326 u125 125)⟩,⟨⟨Z577,(R u128 Z3302 128),Z577,Z577⟩,⟨Z1202,Z3953,Z1202,Z1202⟩,Z1828,Z2429⟩,⟨⟨(R u71 Z727 71),Z3483,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,Z4020,Z1406,Z1406⟩,(R u7 Z1971 7),Z2653⟩⟩,⟨⟨⟨Z187,Z2808,Z187,Z187⟩,⟨Z970,Z3757,Z970,Z970⟩,⟨Z1562,(R Z4116 u114 114),Z1562,Z1562⟩,Z2234⟩,⟨⟨Z469,(R u58 (R u57 Z2947 57) 58),Z469,Z469⟩,⟨(R u70 Z1093 70),Z3900,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2357⟩,⟨⟨Z616,Z3320,Z616,Z616⟩,⟨(R u90 Z1298 90),Z3969,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1866,(R u128 Z2464 128)⟩,⟨⟨Z772,Z3545,Z772,Z772⟩,⟨Z1428,Z4037,Z1428,Z1428⟩,Z2005,Z2679⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2833,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z3791,Z993,Z993⟩,⟨Z1582,Z4132,Z1582,Z1582⟩,Z2258⟩,⟨⟨Z506,Z3158,Z506,Z506⟩,⟨(R u7 Z1130 7),Z3918,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,Z2382⟩,⟨⟨(R u6 Z650 6),Z3375,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z3987,Z1339,Z1339⟩,(R Z1900 u69 69),(R u58 Z2559 58)⟩,⟨⟨(R u65 Z828 65),Z3596,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1466,Z4068,Z1466,Z1466⟩,Z2049,Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3654,Z903,Z903⟩,⟨(R u90 Z1513 90),Z4088,(R u90 Z1513 90),(R u90 Z1513 90)⟩,Z2177⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2857,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3854,Z1034,Z1034⟩,⟨(R u128 Z1622 128),(R Z4152 u114 114),(R u128 Z1622 128),(R u128 Z1622 128)⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z552,Z3257,Z552,Z552⟩,⟨Z1178,Z3938,Z1178,Z1178⟩,Z1803,Z2411⟩,⟨⟨(R u7 Z697 7),Z3436,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1383,Z4007,Z1383,Z1383⟩,(R u70 Z1944 70),Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z3719,Z939,Z939⟩,⟨Z1538,Z4104,Z1538,Z1538⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z421,(R u128 Z2890 128),Z421,Z421⟩,⟨(R u6 Z1065 6),Z3879,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),Z2330⟩,⟨⟨Z583,(R u128 Z3306 128),Z583,Z583⟩,⟨Z1214,Z3957,Z1214,Z1214⟩,Z1835,Z2433⟩,⟨⟨Z735,Z3501,Z735,Z735⟩,⟨Z1411,Z4024,Z1411,Z1411⟩,(R u7 Z1977 7),Z2657⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2812,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z3761,Z976,Z976⟩,⟨Z1566,Z4120,Z1566,Z1566⟩,Z2239⟩,⟨⟨Z480,(R u58 (R u57 Z2952 57) 58),Z480,Z480⟩,⟨(R u70 Z1100 70),Z3904,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1743 u114 114),Z2361⟩,⟨⟨Z625,Z3328,Z625,Z625⟩,⟨(R u90 Z1306 90),Z3973,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R Z1876 u5 5),(R u128 Z2473 128)⟩,⟨⟨Z786,Z3572,Z786,Z786⟩,⟨(R Z1449 u25 25),(R Z4041 u114 114),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2022,Z2683⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2837,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3805,Z998,Z998⟩,⟨Z1586,Z4136,Z1586,Z1586⟩,Z2262⟩,⟨⟨Z513,(R (R Z3182 u61 61) u64 64),Z513,Z513⟩,⟨(R u71 Z1144 71),Z3922,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2386⟩,⟨⟨(R u70 Z661 70),Z3382,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z3991,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1904 u69 69),Z2594⟩,⟨⟨(R u65 Z835 65),Z3614,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1477 u125 125),Z4072,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2062,(R (R Z2726 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3661,Z911,Z911⟩,⟨(R u90 Z1518 90),Z4092,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2865,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3861,Z1041,Z1041⟩,⟨(R u128 Z1629 128),Z4156,(R u128 Z1629 128),(R u128 Z1629 128)⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z556,(R u128 Z3293 128),Z556,Z556⟩,⟨Z1187,Z3943,Z1187,Z1187⟩,Z1809,Z2415⟩,⟨⟨(R u7 Z706 7),Z3443,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,Z4011,Z1393,Z1393⟩,(R u70 Z1950 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2794,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z3733,Z948,Z948⟩,⟨Z1543,Z4108,Z1543,Z1543⟩,Z2226⟩,⟨⟨Z451,(R u128 Z2899 128),Z451,Z451⟩,⟨(R u6 Z1073 6),Z3883,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,Z2335⟩,⟨⟨Z596,(R u128 Z3311 128),Z596,Z596⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3961,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1846,Z2444⟩,⟨⟨Z749,Z3514,Z749,Z749⟩,⟨(R u90 Z1415 90),Z4028,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u71 Z1993 71),Z2661⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2817,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3775,Z980,Z980⟩,⟨Z1571,Z4124,Z1571,Z1571⟩,Z2243⟩,⟨⟨Z487,(R u58 Z3066 58),Z487,Z487⟩,⟨Z1110,Z3910,Z1110,Z1110⟩,Z1747,Z2366⟩,⟨⟨(R Z631 u69 69),Z3337,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R u90 Z1317 90) u122 122),Z3977,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1881,Z2483⟩,⟨⟨Z791,Z3578,Z791,Z791⟩,⟨(R (R Z1453 u25 25) u61 61),Z4045,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2033,Z2693⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2841,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z3817,Z1002,Z1002⟩,⟨Z1598,(R Z4140 u114 114),Z1598,Z1598⟩,Z2266⟩,⟨⟨Z522,(R (R Z3209 u122 122) u125 125),Z522,Z522⟩,⟨(R u71 Z1152 71),(R Z3926 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,Z2390⟩,⟨⟨(R u70 Z670 70),Z3388,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1356,Z3995,Z1356,Z1356⟩,(R u6 Z1914 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z846,Z3618,Z846,Z846⟩,⟨Z1481,Z4076,Z1481,Z1481⟩,(R Z2139 u41 41),Z2732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2745,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z873 90),Z3641,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R Z1506 u26 26),Z4081,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z312 71),Z2847,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3827,Z1013,Z1013⟩,⟨(R Z1609 u64 64),Z4145,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2274⟩,⟨⟨Z533,(R (R (R Z3234 u59 59) u61 61) u64 64),Z533,Z533⟩,⟨Z1163,Z3931,Z1163,Z1163⟩,Z1789,Z2398⟩,⟨⟨(R u70 Z679 70),Z3417,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1372 u123 123),Z4000,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1924 6),Z2624⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2766,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z3689,Z926,Z926⟩,⟨(R u90 Z1525 90),Z4097,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2205⟩,⟨⟨(R u65 Z396 65),(R Z2880 u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3868,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u1 Z1644 1),Z4161,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z574,(R u128 Z3298 128),Z574,Z574⟩,⟨Z1194,Z3950,Z1194,Z1194⟩,Z1825,Z2424⟩,⟨⟨(R u71 Z721 71),Z3465,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1403 90),Z4017,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u7 Z1965 7),Z2650⟩⟩,⟨⟨⟨Z162,(R Z2805 u114 114),Z162,Z162⟩,⟨Z954,Z3749,Z954,Z954⟩,⟨Z1552,Z4113,Z1552,Z1552⟩,Z2231⟩,⟨⟨Z460,Z2908,Z460,Z460⟩,⟨(R u70 Z1086 70),Z3896,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1718,Z2345⟩,⟨⟨Z610,Z3317,Z610,Z610⟩,⟨(R u121 Z1260 121),(R Z3966 u114 114),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1851,(R Z2459 u64 64)⟩,⟨⟨Z760,Z3525,Z760,Z760⟩,⟨Z1420,Z4034,Z1420,Z1420⟩,(R u71 Z2002 71),Z2666⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2824,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z3786,Z989,Z989⟩,⟨Z1578,Z4129,Z1578,Z1578⟩,Z2254⟩,⟨⟨Z501,(R u128 Z3097 128),Z501,Z501⟩,⟨(R u7 Z1122 7),Z3915,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2377⟩,⟨⟨(R u6 Z642 6),Z3359,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z3982,Z1322,Z1322⟩,Z1890,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z821 65),Z3593,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1460,Z4065,Z1460,Z1460⟩,Z2042,(R Z2699 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2751 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3651,Z898,Z898⟩,⟨Z1510,Z4085,Z1510,Z1510⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2854,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3831,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R Z1613 u64 64),(R Z4149 u114 114),(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2280⟩,⟨⟨Z549,(R u128 Z3245 128),Z549,Z549⟩,⟨Z1172,Z3935,Z1172,Z1172⟩,Z1797,Z2408⟩,⟨⟨(R u7 Z691 7),Z3432,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1380,Z4004,Z1380,Z1380⟩,(R u70 Z1938 70),Z2632⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2779,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z3710,Z933,Z933⟩,⟨Z1535,Z4101,Z1535,Z1535⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u65 Z408 65),(R Z2884 u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3876,Z1057,Z1057⟩,⟨(R u65 Z1670 65),Z4165,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z578,(R u128 Z3303 128),Z578,Z578⟩,⟨Z1207,Z3954,Z1207,Z1207⟩,Z1829,Z2430⟩,⟨⟨(R u71 Z729 71),Z3486,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1408,Z4021,Z1408,Z1408⟩,(R u7 Z1973 7),Z2654⟩⟩,⟨⟨⟨Z188,Z2809,Z188,Z188⟩,⟨Z973,Z3758,Z973,Z973⟩,⟨Z1563,Z4117,Z1563,Z1563⟩,Z2235⟩,⟨⟨Z474,(R u58 (R u57 Z2948 57) 58),Z474,Z474⟩,⟨(R u70 Z1095 70),Z3901,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,Z2358⟩,⟨⟨Z618,Z3321,Z618,Z618⟩,⟨(R u90 Z1300 90),Z3970,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1869,(R u128 Z2467 128)⟩,⟨⟨Z777,Z3546,Z777,Z777⟩,⟨Z1430,Z4038,Z1430,Z1430⟩,Z2011,Z2680⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2834,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z3792,Z994,Z994⟩,⟨Z1583,(R Z4133 u114 114),Z1583,Z1583⟩,Z2259⟩,⟨⟨Z507,(R u58 Z3175 58),Z507,Z507⟩,⟨Z1132,Z3919,Z1132,Z1132⟩,Z1768,Z2383⟩,⟨⟨(R u6 Z651 6),Z3376,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3988,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1901 u69 69),Z2560⟩,⟨⟨(R u65 Z830 65),Z3602,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1468,Z4069,Z1468,Z1468⟩,Z2054,Z2716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2755,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3656,Z905,Z905⟩,⟨(R u90 Z1514 90),Z4089,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2858,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3858,Z1035,Z1035⟩,⟨(R u128 Z1623 128),Z4153,(R u128 Z1623 128),(R u128 Z1623 128)⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z553,(R (R Z3263 u123 123) u125 125),Z553,Z553⟩,⟨Z1181,Z3940,Z1181,Z1181⟩,Z1804,Z2412⟩,⟨⟨(R u7 Z700 7),Z3437,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1384,Z4008,Z1384,Z1384⟩,(R u70 Z1946 70),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z3721,Z942,Z942⟩,⟨Z1539,Z4105,Z1539,Z1539⟩,Z2223⟩,⟨⟨(R Z446 u26 26),(R u128 Z2893 128),(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u6 Z1067 6),Z3880,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1682 65),Z2331⟩,⟨⟨Z584,(R u128 Z3307 128),Z584,Z584⟩,⟨Z1215,Z3958,Z1215,Z1215⟩,Z1837,Z2435⟩,⟨⟨Z739,Z3508,Z739,Z739⟩,⟨(R u90 Z1412 90),(R Z4025 u114 114),(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u7 Z1978 7),Z2658⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2813,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z3762,Z977,Z977⟩,⟨Z1567,Z4121,Z1567,Z1567⟩,Z2240⟩,⟨⟨Z481,(R u58 (R u57 Z2954 57) 58),Z481,Z481⟩,⟨(R u70 Z1102 70),Z3905,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u114 114),Z2362⟩,⟨⟨(R Z627 u69 69),Z3331,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u90 Z1307 90),Z3974,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R Z1878 u5 5),(R u128 Z2477 128)⟩,⟨⟨Z787,Z3574,Z787,Z787⟩,⟨(R (R Z1450 u25 25) u61 61),Z4042,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2023,Z2690⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2838,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3806,Z999,Z999⟩,⟨Z1587,Z4137,Z1587,Z1587⟩,Z2263⟩,⟨⟨Z516,(R u128 Z3198 128),Z516,Z516⟩,⟨(R u71 Z1146 71),Z3923,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2387⟩,⟨⟨(R u70 Z664 70),Z3384,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1348 u25 25) u59 59),Z3992,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1905,Z2613⟩,⟨⟨(R u65 Z837 65),Z3615,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1478 u125 125),Z4073,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2063,Z2727⟩⟩⟩,⟨⟨⟨⟨Z35,Z2759,Z35,Z35⟩,⟨Z913,Z3663,Z913,Z913⟩,⟨(R u90 Z1519 90),Z4093,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R Z2195 u59 59)⟩,⟨⟨Z368,Z2869,Z368,Z368⟩,⟨Z1043,Z3862,Z1043,Z1043⟩,⟨(R u128 Z1632 128),Z4157,(R u128 Z1632 128),(R u128 Z1632 128)⟩,Z2304⟩,⟨⟨Z557,(R u128 Z3294 128),Z557,Z557⟩,⟨Z1189,Z3944,Z1189,Z1189⟩,Z1820,Z2419⟩,⟨⟨Z709,Z3445,Z709,Z709⟩,⟨Z1394,Z4012,Z1394,Z1394⟩,(R u70 Z1951 70),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2800 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z949,Z3735,Z949,Z949⟩,⟨Z1544,Z4109,Z1544,Z1544⟩,Z2227⟩,⟨⟨(R u90 Z453 90),(R u128 Z2900 128),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u6 Z1074 6),Z3884,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,Z2340⟩,⟨⟨Z599,(R u128 Z3313 128),Z599,Z599⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3962,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1847,Z2446⟩,⟨⟨Z751,Z3515,Z751,Z751⟩,⟨(R u90 Z1416 90),Z4029,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u71 Z1994 71),Z2662⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2818,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3776,Z981,Z981⟩,⟨Z1572,(R Z4125 u114 114),Z1572,Z1572⟩,Z2250⟩,⟨⟨Z490,(R u58 Z3068 58),Z490,Z490⟩,⟨(R u7 Z1113 7),Z3911,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,Z2367⟩,⟨⟨(R Z632 u69 69),Z3339,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R u90 Z1318 90) u122 122),Z3978,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1883,(R u121 Z2525 121)⟩,⟨⟨Z792,Z3579,Z792,Z792⟩,⟨(R (R Z1454 u25 25) u61 61),Z4046,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2034,(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2843,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3823,Z1003,Z1003⟩,⟨Z1599,Z4141,Z1599,Z1599⟩,Z2267⟩,⟨⟨Z524,Z3211,Z524,Z524⟩,⟨(R u71 Z1153 71),Z3927,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,Z2392⟩,⟨⟨(R u70 Z673 70),Z3390,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1360,Z3996,Z1360,Z1360⟩,(R u6 Z1915 6),(R Z2619 u59 59)⟩,⟨⟨Z849,Z3619,Z849,Z849⟩,⟨Z1483,Z4077,Z1483,Z1483⟩,Z2154,Z2733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2747 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z876 90),Z3642,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R Z1507 u26 26),Z4082,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R Z2165 u105 105)⟩,⟨⟨(R u71 Z313 71),Z2849,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3828,Z1019,Z1019⟩,⟨(R Z1610 u64 64),Z4146,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2275⟩,⟨⟨Z534,(R (R Z3235 u61 61) u64 64),Z534,Z534⟩,⟨Z1167,Z3932,Z1167,Z1167⟩,Z1794,Z2399⟩,⟨⟨Z682,Z3422,Z682,Z682⟩,⟨(R Z1373 u123 123),(R Z4001 u114 114),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1925 6),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2767,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3690,Z928,Z928⟩,⟨(R u90 Z1526 90),Z4098,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2214⟩,⟨⟨(R u65 Z399 65),(R Z2881 u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z3873,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R u1 Z1647 1),Z4162,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R Z2324 u105 105)⟩,⟨⟨Z575,(R u128 Z3300 128),Z575,Z575⟩,⟨Z1196,Z3951,Z1196,Z1196⟩,Z1826,Z2425⟩,⟨⟨(R u71 Z723 71),Z3467,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1404 90),Z4018,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u7 Z1967 7),Z2651⟩⟩,⟨⟨⟨Z163,Z2806,Z163,Z163⟩,⟨Z957,Z3754,Z957,Z957⟩,⟨Z1553,Z4114,Z1553,Z1553⟩,Z2232⟩,⟨⟨(R u90 Z463 90),(R u121 Z2943 121),(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u70 Z1089 70),Z3897,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,Z2354⟩,⟨⟨Z612,Z3318,Z612,Z612⟩,⟨(R u121 Z1261 121),Z3967,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,(R Z2460 u64 64)⟩,⟨⟨Z768,Z3531,Z768,Z768⟩,⟨Z1421,Z4035,Z1421,Z1421⟩,(R u71 Z2003 71),Z2667⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2829,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3787,Z990,Z990⟩,⟨Z1579,Z4130,Z1579,Z1579⟩,Z2255⟩,⟨⟨Z503,Z3098,Z503,Z503⟩,⟨(R u7 Z1127 7),Z3916,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1757,Z2379⟩,⟨⟨(R u6 Z647 6),Z3372,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1328,Z3985,Z1328,Z1328⟩,Z1892,(R Z2537 u114 114)⟩,⟨⟨(R u65 Z824 65),Z3594,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1462,Z4066,Z1462,Z1462⟩,Z2043,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2752 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3652,Z900,Z900⟩,⟨Z1511,Z4086,Z1511,Z1511⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2855,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z3832,Z1031,Z1031⟩,⟨(R u128 Z1617 128),(R Z4150 u114 114),(R u128 Z1617 128),(R u128 Z1617 128)⟩,Z2285⟩,⟨⟨Z550,(R u128 Z3246 128),Z550,Z550⟩,⟨Z1174,Z3936,Z1174,Z1174⟩,Z1798,Z2409⟩,⟨⟨(R u7 Z694 7),Z3433,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1381,Z4005,Z1381,Z1381⟩,(R u70 Z1940 70),Z2633⟩⟩,⟨⟨⟨Z88,Z2781,Z88,Z88⟩,⟨Z935,Z3716,Z935,Z935⟩,⟨Z1536,Z4102,Z1536,Z1536⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u65 Z411 65),(R Z2885 u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z3877,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨(R u65 Z1673 65),Z4166,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z579,(R u128 Z3304 128),Z579,Z579⟩,⟨Z1212,Z3955,Z1212,Z1212⟩,Z1833,Z2431⟩,⟨⟨(R u71 Z730 71),Z3491,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1409,Z4022,Z1409,Z1409⟩,(R u7 Z1974 7),Z2655⟩⟩,⟨⟨⟨Z189,Z2810,Z189,Z189⟩,⟨Z974,Z3759,Z974,Z974⟩,⟨Z1564,Z4118,Z1564,Z1564⟩,Z2236⟩,⟨⟨Z477,(R u58 (R u57 Z2949 57) 58),Z477,Z477⟩,⟨(R u70 Z1097 70),Z3902,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,Z2359⟩,⟨⟨Z619,Z3322,Z619,Z619⟩,⟨(R u90 Z1301 90),Z3971,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R Z1874 u5 5),(R u128 Z2469 128)⟩,⟨⟨Z778,Z3547,Z778,Z778⟩,⟨Z1431,Z4039,Z1431,Z1431⟩,Z2016,Z2681⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2835,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z3801,Z995,Z995⟩,⟨Z1584,Z4134,Z1584,Z1584⟩,Z2260⟩,⟨⟨Z510,(R u58 Z3176 58),Z510,Z510⟩,⟨(R u71 Z1139 71),Z3920,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1769,Z2384⟩,⟨⟨(R u6 Z653 6),Z3378,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3989,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R Z1902 u69 69),(R u58 Z2561 58)⟩,⟨⟨(R u65 Z832 65),Z3603,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1471,(R Z4070 u114 114),Z1471,Z1471⟩,Z2060,(R (R Z2721 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3658,Z907,Z907⟩,⟨Z1516,Z4090,Z1516,Z1516⟩,(R Z2192 u41 41)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2859,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3859,Z1037,Z1037⟩,⟨(R u128 Z1626 128),Z4154,(R u128 Z1626 128),(R u128 Z1626 128)⟩,(R Z2300 u61 61)⟩,⟨⟨Z554,(R u128 Z3291 128),Z554,Z554⟩,⟨Z1184,Z3941,Z1184,Z1184⟩,Z1805,Z2413⟩,⟨⟨(R u7 Z703 7),Z3439,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1385,Z4009,Z1385,Z1385⟩,(R u70 Z1947 70),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2788,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z3722,Z945,Z945⟩,⟨Z1540,(R Z4106 u114 114),Z1540,Z1540⟩,Z2224⟩,⟨⟨(R Z447 u26 26),(R u128 Z2894 128),(R Z447 u26 26),(R Z447 u26 26)⟩,⟨(R u6 Z1069 6),Z3881,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),Z2332⟩,⟨⟨Z590,(R u128 Z3308 128),Z590,Z590⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3959,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1839,Z2436⟩,⟨⟨Z745,Z3510,Z745,Z745⟩,⟨(R u90 Z1413 90),Z4026,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u71 Z1988 71),Z2659⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2814,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3763,Z978,Z978⟩,⟨Z1569,Z4122,Z1569,Z1569⟩,Z2241⟩,⟨⟨Z484,(R u58 (R Z2972 u26 26) 58),Z484,Z484⟩,⟨(R u70 Z1103 70),Z3906,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1745 u114 114),Z2363⟩,⟨⟨(R Z628 u69 69),Z3333,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u90 Z1309 90),Z3975,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1879,(R u128 Z2478 128)⟩,⟨⟨Z789,Z3575,Z789,Z789⟩,⟨(R (R Z1451 u25 25) u61 61),Z4043,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2025,Z2691⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2839,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3808,Z1000,Z1000⟩,⟨Z1593,Z4138,Z1593,Z1593⟩,Z2264⟩,⟨⟨Z519,(R u128 Z3199 128),Z519,Z519⟩,⟨(R u71 Z1148 71),Z3924,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,Z2388⟩,⟨⟨(R u70 Z667 70),Z3385,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1353,Z3993,Z1353,Z1353⟩,(R u6 Z1909 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z840,Z3616,Z840,Z840⟩,⟨(R Z1479 u125 125),Z4074,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2117,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2760,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z3668,Z916,Z916⟩,⟨(R u90 Z1520 90),Z4094,(R u90 Z1520 90),(R u90 Z1520 90)⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u1 Z370 1),Z2872,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3863,Z1045,Z1045⟩,⟨(R u128 Z1633 128),Z4158,(R u128 Z1633 128),(R u128 Z1633 128)⟩,Z2306⟩,⟨⟨Z561,(R u128 Z3295 128),Z561,Z561⟩,⟨Z1190,Z3945,Z1190,Z1190⟩,Z1821,Z2420⟩,⟨⟨(R u71 Z714 71),Z3446,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4013,Z1395,Z1395⟩,Z1952,Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2801 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z3737,Z950,Z950⟩,⟨Z1547,Z4110,Z1547,Z1547⟩,Z2228⟩,⟨⟨Z454,(R u128 Z2902 128),Z454,Z454⟩,⟨(R u6 Z1076 6),Z3885,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,Z2341⟩,⟨⟨(R Z601 u5 5),(R u128 Z3314 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1255 121),Z3963,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1848,Z2450⟩,⟨⟨Z752,Z3519,Z752,Z752⟩,⟨(R u90 Z1417 90),Z4030,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u71 Z1997 71),Z2663⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2820,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z3778,Z985,Z985⟩,⟨Z1573,Z4126,Z1573,Z1573⟩,Z2251⟩,⟨⟨Z493,(R (R Z3077 u59 59) u64 64),Z493,Z493⟩,⟨(R u7 Z1116 7),Z3912,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2368⟩,⟨⟨Z633,Z3341,Z633,Z633⟩,⟨(R (R u90 Z1319 90) u122 122),Z3979,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1884,(R u121 Z2528 121)⟩,⟨⟨(R u1 Z798 1),Z3581,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1456,Z4047,Z1456,Z1456⟩,Z2035,(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2844,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3824,Z1004,Z1004⟩,⟨Z1601,Z4142,Z1601,Z1601⟩,Z2268⟩,⟨⟨Z525,Z3231,Z525,Z525⟩,⟨(R u71 Z1155 71),Z3928,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,Z2394⟩,⟨⟨(R u70 Z674 70),Z3405,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z3997,Z1365,Z1365⟩,(R u6 Z1918 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z858,Z3620,Z858,Z858⟩,⟨Z1484,Z4078,Z1484,Z1484⟩,Z2156,Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2748 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z882 90),Z3644,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨(R u90 Z1508 90),(R Z4083 u114 114),(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2850,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3829,Z1022,Z1022⟩,⟨(R Z1611 u64 64),(R Z4147 u114 114),(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2276⟩,⟨⟨Z537,(R (R Z3236 u59 59) u64 64),Z537,Z537⟩,⟨Z1168,Z3933,Z1168,Z1168⟩,Z1795,Z2401⟩,⟨⟨Z686,Z3425,Z686,Z686⟩,⟨(R Z1374 u123 123),(R Z4002 u114 114),(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1926,Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2768,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3696,Z929,Z929⟩,⟨Z1531,Z4099,Z1531,Z1531⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u65 Z402 65),Z2882,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z3874,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R u1 Z1653 1),Z4163,(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z576,(R u128 Z3301 128),Z576,Z576⟩,⟨Z1200,Z3952,Z1200,Z1200⟩,Z1827,Z2427⟩,⟨⟨(R u71 Z726 71),Z3472,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u90 Z1405 90),Z4019,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u7 Z1968 7),Z2652⟩⟩,⟨⟨⟨Z164,Z2807,Z164,Z164⟩,⟨Z961,Z3756,Z961,Z961⟩,⟨Z1561,Z4115,Z1561,Z1561⟩,Z2233⟩,⟨⟨(R u90 Z466 90),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u70 Z1091 70),Z3899,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,Z2356⟩,⟨⟨Z613,Z3319,Z613,Z613⟩,⟨(R u90 Z1297 90),Z3968,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1860,(R Z2461 u64 64)⟩,⟨⟨Z771,Z3543,Z771,Z771⟩,⟨Z1426,Z4036,Z1426,Z1426⟩,(R u71 Z2004 71),Z2678⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2832,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3789,Z992,Z992⟩,⟨Z1581,Z4131,Z1581,Z1581⟩,Z2257⟩,⟨⟨Z504,(R (R Z3102 u122 122) u123 123),Z504,Z504⟩,⟨(R u7 Z1129 7),Z3917,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,Z2381⟩,⟨⟨(R u6 Z648 6),Z3373,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1330,Z3986,Z1330,Z1330⟩,Z1895,(R u58 Z2552 58)⟩,⟨⟨(R u65 Z826 65),Z3595,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1465,Z4067,Z1465,Z1465⟩,Z2048,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2753,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3653,Z902,Z902⟩,⟨(R u90 Z1512 90),Z4087,(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2856,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3845,Z1032,Z1032⟩,⟨(R u128 Z1620 128),(R Z4151 u114 114),(R u128 Z1620 128),(R u128 Z1620 128)⟩,Z2291⟩,⟨⟨Z551,(R u128 Z3247 128),Z551,Z551⟩,⟨Z1176,Z3937,Z1176,Z1176⟩,Z1799,Z2410⟩,⟨⟨(R u7 Z695 7),Z3434,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1382,Z4006,Z1382,Z1382⟩,(R u70 Z1941 70),Z2636⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2782,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3718,Z937,Z937⟩,⟨Z1537,Z4103,Z1537,Z1537⟩,(R Z2221 u123 123)⟩,⟨⟨(R Z417 u105 105),(R u128 Z2887 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1063 6),Z3878,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u65 Z1676 65),Z4167,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2329⟩,⟨⟨Z580,(R u128 Z3305 128),Z580,Z580⟩,⟨Z1213,Z3956,Z1213,Z1213⟩,Z1834,Z2432⟩,⟨⟨(R u71 Z732 71),Z3498,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,Z4023,Z1410,Z1410⟩,(R u7 Z1976 7),Z2656⟩⟩,⟨⟨⟨Z190,Z2811,Z190,Z190⟩,⟨Z975,Z3760,Z975,Z975⟩,⟨Z1565,Z4119,Z1565,Z1565⟩,Z2238⟩,⟨⟨Z478,(R u58 (R u57 Z2951 57) 58),Z478,Z478⟩,⟨(R u70 Z1099 70),Z3903,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1742 u114 114),Z2360⟩,⟨⟨Z622,Z3327,Z622,Z622⟩,⟨(R u90 Z1303 90),Z3972,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R Z1875 u5 5),(R u128 Z2471 128)⟩,⟨⟨Z784,Z3550,Z784,Z784⟩,⟨Z1436,Z4040,Z1436,Z1436⟩,Z2019,Z2682⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2836,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z997,Z3803,Z997,Z997⟩,⟨Z1585,Z4135,Z1585,Z1585⟩,Z2261⟩,⟨⟨Z512,Z3178,Z512,Z512⟩,⟨(R u71 Z1142 71),Z3921,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1772,Z2385⟩,⟨⟨Z656,Z3380,Z656,Z656⟩,⟨(R (R Z1346 u25 25) u59 59),Z3990,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1903 u69 69),(R Z2564 u49 49)⟩,⟨⟨(R u65 Z834 65),Z3613,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1476 u125 125),Z4071,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2061,(R (R Z2722 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z3660,Z909,Z909⟩,⟨Z1517,Z4091,Z1517,Z1517⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2863,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3860,Z1039,Z1039⟩,⟨(R u128 Z1628 128),Z4155,(R u128 Z1628 128),(R u128 Z1628 128)⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z555,(R u128 Z3292 128),Z555,Z555⟩,⟨Z1186,Z3942,Z1186,Z1186⟩,Z1806,Z2414⟩,⟨⟨(R u7 Z704 7),Z3441,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1392,Z4010,Z1392,Z1392⟩,(R u70 Z1949 70),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2793,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3724,Z947,Z947⟩,⟨Z1541,Z4107,Z1541,Z1541⟩,Z2225⟩,⟨⟨(R u90 Z450 90),(R u128 Z2896 128),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u6 Z1071 6),Z3882,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1687 u105 105),Z2333⟩,⟨⟨Z593,(R u128 Z3309 128),Z593,Z593⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3960,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1841,Z2439⟩,⟨⟨Z746,Z3512,Z746,Z746⟩,⟨(R u90 Z1414 90),Z4027,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u71 Z1991 71),Z2660⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2815,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z979,Z3764,Z979,Z979⟩,⟨Z1570,Z4123,Z1570,Z1570⟩,Z2242⟩,⟨⟨Z486,Z3052,Z486,Z486⟩,⟨Z1105,Z3909,Z1105,Z1105⟩,Z1746,Z2365⟩,⟨⟨(R Z630 u69 69),Z3335,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u90 Z1312 90),Z3976,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1880,(R u128 Z2480 128)⟩,⟨⟨Z790,Z3577,Z790,Z790⟩,⟨(R Z1452 u61 61),Z4044,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2028,Z2692⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2840,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z3809,Z1001,Z1001⟩,⟨Z1595,Z4139,Z1595,Z1595⟩,Z2265⟩,⟨⟨Z521,(R u128 Z3200 128),Z521,Z521⟩,⟨(R u71 Z1150 71),(R Z3925 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,Z2389⟩,⟨⟨(R u70 Z668 70),Z3386,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1354,Z3994,Z1354,Z1354⟩,(R u6 Z1912 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z845,Z3617,Z845,Z845⟩,⟨(R Z1480 u125 125),Z4075,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2135,Z2730⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2764,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,Z3670,Z919,Z919⟩,⟨Z1522,(R Z4095 u114 114),Z1522,Z1522⟩,Z2201⟩,⟨⟨(R u1 Z379 1),Z2875,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z3864,Z1048,Z1048⟩,⟨Z1634,Z4159,Z1634,Z1634⟩,Z2311⟩,⟨⟨Z562,(R u128 Z3296 128),Z562,Z562⟩,⟨Z1191,Z3946,Z1191,Z1191⟩,Z1823,Z2421⟩,⟨⟨(R u71 Z717 71),Z3456,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1399 u26 26),Z4014,(R Z1399 u26 26),(R Z1399 u26 26)⟩,Z1958,Z2648⟩⟩,⟨⟨⟨Z141,(R Z2802 u114 114),Z141,Z141⟩,⟨Z951,Z3739,Z951,Z951⟩,⟨Z1549,Z4111,Z1549,Z1549⟩,Z2229⟩,⟨⟨(R u90 Z457 90),(R u128 Z2903 128),(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u6 Z1077 6),Z3886,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2342⟩,⟨⟨(R Z602 u5 5),(R u128 Z3315 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1257 121),Z3964,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1849,(R Z2456 u64 64)⟩,⟨⟨Z755,Z3522,Z755,Z755⟩,⟨Z1418,Z4031,Z1418,Z1418⟩,(R u71 Z1999 71),Z2664⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2821,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3783,Z986,Z986⟩,⟨Z1575,Z4127,Z1575,Z1575⟩,Z2252⟩,⟨⟨Z495,(R u128 Z3095 128),Z495,Z495⟩,⟨(R u7 Z1118 7),Z3913,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2372⟩,⟨⟨(R u6 Z635 6),Z3351,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u90 Z1320 90) u122 122),Z3980,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1886,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z804 1),Z3589,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1457,Z4063,Z1457,Z1457⟩,Z2038,(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2845,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z3825,Z1009,Z1009⟩,⟨Z1604,Z4143,Z1604,Z1604⟩,Z2269⟩,⟨⟨Z526,(R (R (R Z3232 u59 59) u61 61) u64 64),Z526,Z526⟩,⟨(R u71 Z1156 71),Z3929,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,Z2395⟩,⟨⟨(R u70 Z676 70),Z3408,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1370 u123 123),Z3998,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1920 6),Z2621⟩,⟨⟨(R Z866 u26 26),Z3625,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨Z1485,Z4079,Z1485,Z1485⟩,Z2158,Z2738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
