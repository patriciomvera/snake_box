import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1864310 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 125908377247941) (lf 1603338648727093284)) (node (node (lf 46730922074131) (lf 3506559) (lf 46730922074131) (lf 46730922074131)) (lf 12282388643) (lf 14027448519) (lf 139104396091621)) (node (node (lf 837756402579759250) (lf 100066832859176) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 53332287348761) (lf 140754200232120)) (node (node (lf 11476983971) (lf 125357748158536) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 123709890928797) (lf 3219847))) (node (node (node (lf 1351813) (lf 3490133) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 99135164195684672269221896) (lf 15973761190)) (node (node (lf 6641530511650192507012) (lf 16107217008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973625493) (lf 101553310987325458780586000) (lf 62129856929839)) (node (node (lf 14832345237) (lf 105565196386356) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 1117015867454455960) (lf 1711436585126035516)) (node (node (lf 125905692565667) (lf 15033172054) (lf 125905692565667) (lf 125905692565667)) (lf 96718788228421268019740704) (lf 69825498701903) (lf 3211535))) (node (node (node (lf 1679517) (lf 3424613) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 1663051) (lf 131407546245323)) (node (node (lf 819742003734659206) (lf 15704580202) (lf 819742003734659206) (lf 819742003734659206)) (lf 855785096552431766) (lf 14295916691) (lf 111225898279995991999184944)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 9224371956933029675210) (lf 2105473)) (node (node (lf 100617059360931) (lf 136354475212896) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595480224) (lf 106390194929471084095537184) (lf 3244321))) (node (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (lf 132503030849709) (lf 7315529805) (lf 68726792478797)) (node (node (lf 7969822190145161576584) (lf 92369177608216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94300641436780481776779288) (lf 119311307415701) (lf 2056419)) (node (node (lf 123708011454623) (lf 138550948364346) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 53332555767837) (lf 70926084087873)) (node (node (lf 97318121824421) (lf 16644030584) (lf 97318121824421) (lf 97318121824421)) (lf 46734412128323) (lf 9445746397716005191840) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 8412670172895966150788) (lf 125909316706469)) (node (node (lf 46731190542357) (lf 11275378728) (lf 46731190542357) (lf 46731190542357)) (lf 6863008549520194945170) (lf 14966972619) (lf 139104396091565)) (node (node (lf 6241361947) (lf 116559507521576) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 53332287332377) (lf 16980599003)) (node (node (lf 8338730055520019054755) (lf 138551887888456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405495) (lf 139103053717661) (lf 3482023))) (node (node (node (lf 1237127) (lf 3391835) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 114912455614661) (lf 66528037642341)) (node (node (lf 7822230220957885309060) (lf 1089662) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 828761849185206420) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 2214846491) (lf 123157382692916) (lf 2214846491) (lf 2214846491)) (lf 9224227824150620029082) (lf 1558297154291458122) (lf 141304224653533)) (node (node (lf 125906229469349) (lf 16643981398) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744829) (lf 123710025195727) (lf 3227925))) (node (node (node (lf 9961593105864873607174) (lf 3359083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 12175256455500821782594) (lf 9224444023324234498250)) (node (node (lf 84628054252200188107210760) (lf 16912539772) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772813353) (lf 1744981) (lf 141303419363565)) (node (node (lf 35736342749209) (lf 136351656640566) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187765) (lf 9224362949183415074970) (lf 70927023841345)) (node (node (lf 6715398561535624495238) (lf 131956697071716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033730115) (lf 141302345490653) (lf 3408169))) (node (node (node (lf 1234000593027235859) (lf 3375485) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106114751766697) (lf 13758980293) (lf 68727060930605)) (node (node (lf 50031738740763) (lf 105563317338136) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297269) (lf 972894631594852500) (lf 1859763)) (node (node (lf 7084274890716363292816) (lf 12885606464) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 141304224686305)) (node (lf 101716168319113) (lf 55531042086981) (lf 15772459235) (lf 3391803)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 113812943986883) (lf 125909249589412)) (node (node (lf 117108257235091) (lf 12885991488) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674337476628) (lf 16040845519) (lf 9298240007368016167084)) (node (node (lf 10805813403) (lf 125355600674856) (lf 10805813403) (lf 10805813403)) (lf 9150449853405299277976) (lf 136904298930389) (lf 16846119099)) (node (node (lf 29140078370853) (lf 123159530176596) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372703) (lf 9298167940976408625308) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 114912455614601) (lf 57731139051561)) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 132506252353737) (lf 16040943823)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 122610379350171) (lf 1153060609606910172)) (node (node (lf 8412526040113556504708) (lf 125358956118106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744817) (lf 123160269275294) (lf 3490073))) (node (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 129207314784459) (lf 9224435015574619766954)) (node (node (lf 119307280507017) (lf 12080783412) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558553) (lf 1531274456545656852) (lf 141303419363505)) (node (node (lf 53328528777241) (lf 109963645616186) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665325) (lf 53332555817037) (lf 70927023743041)) (node (node (lf 26940786647049) (lf 131957099724906) (lf 26940786647049) (lf 26940786647049)) (lf 15235326147) (lf 141302345490641) (lf 3522857))) (node (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (lf 7084346957107568115856) (lf 14832771277) (lf 139104396091627)) (node (node (lf 120407194837147) (lf 119856968712216) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 12617996333166656798742) (lf 991319)) (node (node (lf 8265006124671490523280) (lf 128655746220096) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9298010295745849426076) (lf 123709890977949) (lf 141303956250817)) (node (lf 828755251310133384) (lf 117111478853827) (lf 1859779) (lf 3350935)))) (node (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (lf 3288703019) (lf 927851487757353094) (lf 16040878247)) (node (node (lf 99516339658901) (lf 1089622) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995733) (lf 62128917192783) (lf 9298240007367613317292)) (node (node (lf 10805813397) (lf 138549740404776) (lf 10805813397) (lf 10805813397)) (lf 1414164371881811994) (lf 136904298930377) (lf 1711438235534458972)) (node (node (lf 88255274378863047984037892) (lf 136353669906516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144030826654) (lf 53332690034719) (lf 3260685))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 936859236700815496) (lf 61030211084363)) (node (node (lf 100615985488019) (lf 704519) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 8855446076609906933904) (lf 62129856913489)) (node (node (lf 10671579287) (lf 105565330604086) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 138003542139035) (lf 1153060608667254972)) (node (node (lf 11342766243) (lf 14630764634) (lf 11342766243) (lf 11342766243)) (lf 141300197728417) (lf 53332690051105) (lf 3244315))) (node (node (node (lf 139273) (lf 3457393) (lf 139273) (lf 139273)) (lf 35737416605737) (lf 981897982156300482) (lf 68727060930667)) (node (node (lf 119309428007061) (lf 15033573472) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 121510330785941) (lf 1085498367919390896)) (node (node (lf 106113677910173) (lf 125356808634426) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021021) (lf 68725718605909) (lf 70926889525345)) (node (node (lf 89464347790445215167578120) (lf 136355548954736) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15235375299) (lf 141302345474257) (lf 3375413))) (node (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 15906611405) (lf 130307900350669)) (node (node (lf 102815008776339) (lf 136349643374616) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703129) (lf 66526426882133) (lf 2039929)) (node (node (lf 11208532131) (lf 116561655005256) (lf 11208532131) (lf 11208532131)) (lf 35738356244511) (lf 139103053766861) (lf 1157563658807279808)) (node (lf 58827831877675) (lf 125908377182403) (lf 1876069) (lf 3473729))))) (node (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 7822338331541218279556) (lf 1603340847750348836)) (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (lf 12282388627) (lf 14966989007) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 102265856147496) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 48934106505241) (lf 16711876792)) (node (node (lf 12013854883) (lf 128656283091016) (lf 12013854883) (lf 12013854883)) (lf 69823216705591) (lf 139103322218701) (lf 3227907))) (node (node (node (lf 1613957) (lf 3539285) (lf 1613957) (lf 1613957)) (lf 11879686315) (lf 99135754527523827993837576) (lf 15168225446)) (node (node (lf 7822122132367603810436) (lf 16644087928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 101553901350691461298487312) (lf 69826572574799)) (node (node (lf 14832607389) (lf 109963242962996) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 1794139) (lf 14020102025498287898684)) (node (node (lf 125906229436579) (lf 15301640278) (lf 125906229436579) (lf 125906229436579)) (lf 96718788228420168508112928) (lf 69825498701855) (lf 3260687))) (node (node (node (lf 1679533) (lf 3457381) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 58829979623499) (lf 131407546245291)) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 14698569923) (lf 111225898279995991998988336)) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 8191345281055680184474) (lf 70927023841401)) (node (node (lf 11745419427) (lf 138553498501216) (lf 11745419427) (lf 11745419427)) (lf 9445602264933327044768) (lf 106390194929471083827036192) (lf 3277089))) (node (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (lf 106114751783081) (lf 6241755205) (lf 68726792478765)) (node (node (lf 7969822190145161560200) (lf 98966247473176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719541) (lf 121510330671253) (lf 2056403)) (node (node (lf 106113677893785) (lf 12483280954) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472861) (lf 68725987057741) (lf 141304224751857)) (node (node (lf 101716168335525) (lf 16912466044) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 9445746397716005126304) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3490121) (lf 1597575) (lf 1597575)) (lf 102816082649251) (lf 8412670172896167501956) (lf 130307497435301)) (node (node (lf 46732801155093) (lf 12080021509) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 16040714443) (lf 139104127590605)) (node (node (lf 2214830101) (lf 11274993704) (lf 2214830101) (lf 2214830101)) (lf 7084382990303170461848) (lf 48933972287513) (lf 16980598971)) (node (node (lf 1351717) (lf 13422805064) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 9298167940976811344076) (lf 3514795))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 119310502125765) (lf 62129454227529)) (node (node (lf 1237015) (lf 10201653272) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 132506252353743) (lf 132507192090799)) (node (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (lf 9224227824150619963546) (lf 1558297154291458074) (lf 141304224653501)) (node (node (lf 125906229502117) (lf 16912449622) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 123710025195679) (lf 3277077))) (node (node (node (lf 1302663) (lf 3391851) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 120410416455883) (lf 9224444023324234498218)) (node (node (lf 84628054252200188107194376) (lf 1032199) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772813337) (lf 1531274456747122756) (lf 132507192107217)) (node (node (lf 53328528793625) (lf 138550679928886) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187757) (lf 9224371956382669815962) (lf 70927023808625)) (node (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 123710025179345) (lf 3424553))) (node (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 14832738507) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 109961363914776) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719529) (lf 990909030104334484) (lf 1728691)) (node (node (lf 8264866511433774596240) (lf 119859653066816) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401697964) (lf 123709890978005) (lf 141304224686273)) (node (lf 6789194545579406164104) (lf 97926090784102505085681668) (lf 15369789635) (lf 3440955)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 13490512067) (lf 1062975421309026468)) (node (node (lf 99516339626131) (lf 13422862408) (lf 99516339626131) (lf 99516339626131)) (lf 1387139475112755220) (lf 8781650092566125297862) (lf 8855504637150434525356)) (node (node (lf 10537361557) (lf 128654135607336) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 136903762026697) (lf 1135045110511911098)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 1826911) (lf 3178765))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218149) (lf 119310502125705) (lf 66528037642313)) (node (node (lf 87421443301523) (lf 12886007872) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091751) (lf 8265082710607389065360) (lf 16040943791)) (node (node (lf 10805829783) (lf 138550545711156) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 121510733439179) (lf 1153060609606910140)) (node (node (lf 8412526040113757855876) (lf 128657491050586) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557171377) (lf 122610177917086) (lf 3522841))) (node (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 120410416439491) (lf 9224444022773874507946)) (node (node (lf 88520954912905) (lf 12215001142) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136297) (lf 12544200349672429617172) (lf 141303419347153)) (node (node (lf 53330676293657) (lf 116560715481146) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 68725987057755) (lf 70927023611969)) (node (node (lf 57727649128485) (lf 136355146301546) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 141302345490593) (lf 3162411))) (node (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 15906513101) (lf 132507057873101)) (node (node (lf 102814874558611) (lf 123155503644696) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 1777753) (lf 1040471)) (node (node (lf 1335331) (lf 131954281152576) (lf 1335331) (lf 1335331)) (lf 9298023808193998979228) (lf 121510733455565) (lf 141303956119745)) (node (lf 828759099802173576) (lf 125907571876035) (lf 1859747) (lf 3375425)))) (node (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (lf 3020251173) (lf 1646665) (lf 15235342503)) (node (node (lf 117108525703317) (lf 15033475168) (lf 117108525703317) (lf 117108525703317)) (lf 99517816152213) (lf 53331750395977) (lf 1957999)) (node (node (lf 12684894365) (lf 11275321384) (lf 12684894365) (lf 12684894365)) (lf 1414163272302936090) (lf 136904298930329) (lf 1711438235534458940)) (node (node (lf 99517145063587) (lf 138552693194836) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 53332690001999) (lf 3293453))) (node (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243499) (lf 972888033719779464) (lf 1630363545496281162)) (node (node (lf 711652314142883974) (lf 1106006) (lf 711652314142883974) (lf 711652314142883974)) (lf 855785096552530086) (lf 8855446076609772716176) (lf 70926084202545)) (node (node (lf 12819095707) (lf 109963377180726) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 122610245066955) (lf 8658083935)) (node (node (lf 100617059377319) (lf 125359358771296) (lf 100617059377319) (lf 100617059377319)) (lf 7121298999747529801888) (lf 53332690018337) (lf 3490077))) (node (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (lf 62125695672361) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 6789122479188201341064) (lf 16643981329) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119913) (lf 117112149942421) (lf 9445818464107209818288)) (node (node (lf 123705863954589) (lf 128655343566906) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138605) (lf 51133398294557) (lf 70926889525313)) (node (node (lf 89464347826474012186542088) (lf 138554572243056) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8338874188302428700867) (lf 123709622460577) (lf 3391797))) (node (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184565) (lf 48934106603545) (lf 141303956054201)) (node (node (lf 11476967587) (lf 13422477384) (lf 11476967587) (lf 11476967587)) (lf 69823350956091) (lf 139103053766813) (lf 3162371)) (node (lf 58827831894059) (lf 117111747322053) (lf 59930162274341) (lf 3506497))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 8412634141899923931268) (lf 13134568226422339960868)) (node (node (lf 46732801122323) (lf 10201636888) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 16040730831) (lf 132507057823917)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 136902151184553) (lf 53332287332425) (lf 140754200232120)) (node (node (lf 15235080355) (lf 131954818023496) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 73735) (lf 3424599) (lf 73735) (lf 73735)) (lf 11611234469) (lf 99135754527527676485877768) (lf 15973531814)) (node (node (lf 7822230218758660702340) (lf 16912523388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846777897163571364) (lf 114912858317001) (lf 69826572574767)) (node (node (lf 8117414157133615939732) (lf 116560312827956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7010609527555859234970) (lf 52233044189211) (lf 141304224768237)) (node (node (lf 99517413531813) (lf 15704342614) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421881) (lf 69825364451415) (lf 3326223))) (node (node (node (lf 918828892453732484) (lf 3506533) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 58829979639883) (lf 130307900334251)) (node (node (lf 84628054252200188107210772) (lf 16643981319) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515577) (lf 14698569875) (lf 111225898279995991730552880)) (node (node (lf 8191210140627843104918) (lf 128655075131446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 9224371956933029675162) (lf 70927023841393)) (node (node (lf 12282290339) (lf 15033417824) (lf 12282290339) (lf 12282290339)) (lf 9445602263833815416992) (lf 106390194929469984315408416) (lf 3359011))) (node (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 7315628109) (lf 68727060930661)) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (lf 101717107974313) (lf 990910679573217476) (lf 2056371)) (node (node (lf 123705863938201) (lf 109964048269376) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 68725987057693) (lf 141304224751841)) (node (lf 101716705222823) (lf 46734412161093) (lf 9445746397715736690848) (lf 3227961)))) (node (node (node (node (lf 1335443) (lf 3539273) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 1630279) (lf 129757741859012)) (node (node (lf 83418980732527781374738436) (lf 12080685108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661720085) (lf 14966972615) (lf 139104127590573)) (node (node (lf 6241394717) (lf 119858042454056) (lf 6241394717) (lf 6241394717)) (lf 9150418326558640242840) (lf 53332287234073) (lf 16846250203)) (node (node (lf 29139809902627) (lf 14227783764) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 8265136760400524181660) (lf 3547567))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 110514274869385) (lf 62129454227497)) (node (node (lf 47830433718291) (lf 11275395112) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 123709085556937) (lf 16175194319)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (lf 9224218816401005428890) (lf 1558297154224209946) (lf 141304224522429)) (node (node (lf 6641602578041397330052) (lf 1032278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744825) (lf 123160269373646) (lf 3408153))) (node (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 120410282221763) (lf 8781713157805590528170)) (node (node (lf 101715094462613) (lf 1106046) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136309) (lf 1531274456747122708) (lf 132507192107185)) (node (node (lf 53330676293663) (lf 12214845494) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 1810525) (lf 70927023808609)) (node (node (lf 57727112241161) (lf 138553766936676) (lf 57727112241161) (lf 57727112241161)) (lf 13624713411) (lf 141302345490649) (lf 3457321))) (node (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 15906480331) (lf 110016382146554406048989228)) (node (node (lf 10404368998033204142098) (lf 116558433779736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719513) (lf 990910679573102740) (lf 137454121795762)) (node (node (lf 8265006124671624773776) (lf 123158187999296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401697948) (lf 123709890977997) (lf 141304224555201)) (node (lf 828759099802173604) (lf 97926681079912863791333380) (lf 15369789603) (lf 3522875)))) (node (node (node (node (lf 73733) (lf 3178833) (lf 73733) (lf 73733)) (lf 1053937981860438178) (lf 13893181639) (lf 129757741613220)) (node (node (lf 117108525670547) (lf 14228168788) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136010772) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 12684861595) (lf 131952670539816) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 119311307448473) (lf 2072701)) (node (node (lf 55528894308389) (lf 128657088397396) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 53332690034775) (lf 3195149))) (node (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 119311039013061) (lf 62129453998121)) (node (node (lf 100615582834835) (lf 13422878792) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091735) (lf 8855378520966094717072) (lf 1080995317913600174)) (node (node (lf 12819112095) (lf 12080627764) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 121510733439131) (lf 1153060609606779068)) (node (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 106115557171361) (lf 1843297) (lf 3162395))) (node (node (node (lf 1695919) (lf 3408241) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 129207314800843) (lf 1941613)) (node (node (lf 101715631349909) (lf 704529) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542185) (lf 119311307530437) (lf 1153054011731837136)) (node (node (lf 87045020344130017658339344) (lf 12482953274) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021045) (lf 53332555816989) (lf 70926889590897)) (node (node (lf 89462576903014139050622984) (lf 138554169589866) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161600707) (lf 123709890961617) (lf 3195179))) (node (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497320592) (lf 14832738501) (lf 132507057873069)) (node (node (lf 120407060603027) (lf 125354526933016) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297241) (lf 53332287348821) (lf 1040439)) (node (node (lf 2885984291) (lf 138551351017536) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 139103053766869) (lf 141303419248833)) (node (lf 828759099802157192) (lf 117111747289283) (lf 15772442819) (lf 3408193)))) (node (node (node (node (lf 1122437) (lf 3424597) (lf 1122437) (lf 1122437)) (lf 7315234859) (lf 57729259987013) (lf 16040648871)) (node (node (lf 117110136316053) (lf 15301910628) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 62128917192781) (lf 69826572574827)) (node (node (lf 14832378013) (lf 100067638165556) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 136903761928345) (lf 1711438235534327868)) (node (node (lf 125905424130211) (lf 14228111444) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268288241712) (lf 69825498701911) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3375461) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702699) (lf 972891882211819656) (lf 1630363545496281130)) (node (node (lf 819738705199775878) (lf 15033491552) (lf 819738705199775878) (lf 819738705199775878)) (lf 855785096552530070) (lf 14698586323) (lf 70926083956785)) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 122610245066907) (lf 8523735135)) (node (node (lf 11745435815) (lf 128657893703776) (lf 11745435815) (lf 11745435815)) (lf 9445602264933595545776) (lf 53332689952801) (lf 3408159))) (node (node (node (lf 663569) (lf 3506545) (lf 663569) (lf 663569)) (lf 62126769446957) (lf 5167996997) (lf 68726792478821)) (node (node (lf 7969714099905612644488) (lf 1032209) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 121510599237829) (lf 1153054011731607728)) (node (node (lf 106113677910169) (lf 131953878499386) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 53332555767885) (lf 70926889394241)) (node (node (lf 89464347826477860678582280) (lf 16107159664) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 9445746397716005191888) (lf 3424565))) (node (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 5436465223) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 10201579544) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 53332287348809) (lf 17181909208)) (node (node (lf 12013838499) (lf 119860189937736) (lf 12013838499) (lf 12013838499)) (lf 69823350956087) (lf 123709890928845) (lf 3187075)) (node (lf 58827831861283) (lf 125907840344261) (lf 1603340847951945796) (lf 3522881))))) (node (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 8412670170696942895236) (lf 130307497681093)) (node (node (lf 29139004497941) (lf 11274616837) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 13893198023) (lf 139104396091597)) (node (node (lf 1946378261) (lf 109962437656616) (lf 1946378261) (lf 1946378261)) (lf 136902151184537) (lf 66526963769429) (lf 16980599019)) (node (node (lf 15235113123) (lf 136352864600136) (lf 15235113123) (lf 15235113123)) (lf 96114251522628260181950494) (lf 139103053717709) (lf 3449251))) (node (node (node (lf 1122439) (lf 3359067) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 99135754527527676485861384) (lf 130857051930790)) (node (node (lf 7822230220957683957892) (lf 1032197) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163571348) (lf 123709085573321) (lf 16175194347)) (node (node (lf 1302559) (lf 12080300084) (lf 1302559) (lf 1302559)) (lf 9224227824150620029098) (lf 51133398212635) (lf 139105067180253)) (node (node (lf 125905692598437) (lf 16107044950) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421873) (lf 52232909938719) (lf 3490067))) (node (node (node (lf 385055) (lf 3539301) (lf 385055) (lf 385055)) (lf 12819226795) (lf 58829979607107) (lf 130307900137643)) (node (node (lf 84628054252196339615170568) (lf 16644104312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558581) (lf 981901281160872082) (lf 111225898279994892218925104)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 9224371956933029609626) (lf 70927023841377)) (node (node (lf 12282355879) (lf 128658162139236) (lf 12282355879) (lf 12282355879)) (lf 1597507) (lf 123710025212121) (lf 3309861))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 14027432139) (lf 68727060930637)) (node (node (lf 50031738724379) (lf 102264782405656) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 990910679573217428) (lf 1859795)) (node (node (lf 123708011454617) (lf 116561118134336) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971869) (lf 68725718556749) (lf 141304224751809)) (node (lf 101716705222821) (lf 55531042054213) (lf 1876195) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 47834058006599) (lf 129757741858980)) (node (node (lf 99516071190675) (lf 12214902838) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674337476644) (lf 16040714439) (lf 9298240007368016167116)) (node (node (lf 85837127663781805736280084) (lf 123156577386536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150449853405433495704) (lf 123709622493385) (lf 16846250171)) (node (node (lf 55528088969251) (lf 119860995244116) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 9298167940976811344028) (lf 3383707))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 119311039013063) (lf 66527500738633)) (node (node (lf 47830836387863) (lf 12080701492) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 132506252353741) (lf 16175194287)) (node (node (lf 86441664369572614550798358) (lf 131953475846196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9224227823600260169882) (lf 138003676373211) (lf 139104127525053)) (node (node (lf 8412490009117514285188) (lf 123159932829786) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691323553) (lf 123160269373598) (lf 3424537))) (node (node (node (lf 1695879) (lf 3309933) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 129206375243971) (lf 9224444023324234301610)) (node (node (lf 119307280507029) (lf 10201735192) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558569) (lf 1531272257522401300) (lf 141303419363537)) (node (node (lf 35736342732825) (lf 105565599039546) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 53332555817045) (lf 70927023743073)) (node (node (lf 31339370061861) (lf 15301853284) (lf 31339370061861) (lf 31339370061861)) (lf 14161584323) (lf 123710025179297) (lf 3506473))) (node (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 132504104607913) (lf 14027432133) (lf 132507057873125)) (node (node (lf 87421711769747) (lf 10201251864) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184567) (lf 6376054807) (lf 1040505)) (node (node (lf 8265006124671624741008) (lf 125357211287616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401632412) (lf 139103322218715) (lf 141303956250849)) (node (lf 792726454291169416) (lf 112713432342723) (lf 1925347) (lf 3277119)))) (node (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (lf 1417261) (lf 13893165251) (lf 16040878279)) (node (node (lf 117110136283283) (lf 704517) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608667668) (lf 53331750412361) (lf 9298226494919463764140)) (node (node (lf 14832345243) (lf 136350717116456) (lf 14832345243) (lf 14832345243)) (lf 1414164371881812010) (lf 136903762026649) (lf 68726792364093)) (node (node (lf 55528894341157) (lf 131955623329876) (lf 55528894341157) (lf 55528894341157)) (lf 864796144299262110) (lf 69825498701915) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719403) (lf 972891882211819716) (lf 1925227)) (node (node (lf 100615985504407) (lf 14228185172) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 121510733373595) (lf 1139548160517701820)) (node (node (lf 96218610196643) (lf 138553095848026) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728441) (lf 53332690051153) (lf 3195163))) (node (node (node (lf 927837191354318982) (lf 3441009) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446959) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 101715094446217) (lf 1187926) (lf 101715094446217) (lf 101715094446217)) (lf 35737953542169) (lf 119311307530389) (lf 1153054011731837104)) (node (node (lf 88521357631641) (lf 123157785346106) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021037) (lf 51133398294605) (lf 70926889590881)) (node (node (lf 89464347826477860678582308) (lf 15704506474) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161633475) (lf 141302345474265) (lf 3309867))) (node (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 15906480325) (lf 139104127639781)) (node (node (lf 120409073885339) (lf 131951596797976) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 48934106603593) (lf 712759)) (node (node (lf 1306066984232058915) (lf 12885934144) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356244535) (lf 121510733455517) (lf 1157563659344281824)) (node (lf 1400875) (lf 125907840311491) (lf 15772442787) (lf 3440961)))) (node (node (node (node (lf 1220741) (lf 3473749) (lf 1220741) (lf 1220741)) (lf 7315267629) (lf 99135754527527676485877828) (lf 15973761222)) (node (node (lf 117110136348821) (lf 15704563818) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 62128917192777) (lf 62129856929871)) (node (node (lf 12684861589) (lf 102266661453876) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 1008925627771322520) (lf 14020102025498287898684)) (node (node (lf 99517413499043) (lf 14630469718) (lf 99517413499043) (lf 99517413499043)) (lf 96718788228421268288241696) (lf 53332690001951) (lf 3162383))) (node (node (node (lf 1417373) (lf 3391845) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 972891882211803272) (lf 138004750246123)) (node (node (lf 819742003801809030) (lf 15301927012) (lf 819742003801809030) (lf 819742003801809030)) (lf 828762948696850582) (lf 14295916739) (lf 111225898279995991999184976)) (node (node (lf 12819095703) (lf 12214517814) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 120410684874907) (lf 14093889002892771967038)) (node (node (lf 12282306727) (lf 131956428636256) (lf 12282306727) (lf 12282306727)) (lf 9445602264933595545760) (lf 106390194929471084095537232) (lf 3178785))) (node (node (node (lf 1187977) (lf 3539313) (lf 1187977) (lf 1187977)) (lf 62126769446953) (lf 5436448837) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 1187966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 121510599237781) (lf 1153054011597390000)) (node (node (lf 123705863954585) (lf 136351925076026) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472885) (lf 68725987057749) (lf 70926621089889)) (node (node (lf 89464347826477860678565896) (lf 138555109113976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 46734143692867) (lf 8302034753247350751392) (lf 3473717))) (node (node (node (lf 29138736029715) (lf 3473791) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 14027448523) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 66526963769431) (lf 17181909176)) (node (node (lf 15235063971) (lf 123158724870216) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 139103322218709) (lf 3195139)) (node (lf 10994520702001000833058) (lf 125908377215173) (lf 1603340847951945764) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p1864310 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26b25c9c93f0de625325c8c1c505852e3e020803f0d252e3625e85750e6a2b342a08235022a28340224b8b8bce10543114afb8be62bea5c4c4190902123c36c4b878b12161c0224b858b0616140224b838082010c1b44b8182860e5a5bfc4f509952df615482a5023e028a5bdc391016e0af25bcc71112c52dde4ad833512e1287650e80230c212dd623984b296e71d745a14a7b805629ea5b8c50516152d2e007801116952dbe2a2854707ae116a5b6c1150a911e7e432879e96d70f3422d4b69803e008c2754b678996210c3004b658cba1c624f4c25f0d8d21062fe89e910812d8e150861096c319941f38b5f8e322d7654084ca903b218c40e486b8d7e21ac42a4b5b84fe1bb25acc7590c561c644f385fe96af218c42047af90c61eba5aac7710df9201e431880696a701dc0804b518bce09dc3764b4f86060eea435c86d10d52d36039832896970a243764b4995ae18f2588c4fd16212d1e2f4870f0dd92d1635a862090d721ac38c4b43867e1c7242cc85b10b12d062f3860c883f127c20f4b3f84f21bb259ec27d0dd9290e2f381a90c2120864108a4305212cee1ee84ca9673003400884c6906f20e441b4b378cb21c6259ac00f01fe1ff2599c6570bfd2cc650a863c86471bac22b89fb0646152a597c3f90c192cb632a860e96570ce438e4b298e3a0654593c8750fc60a3a592c27906512c8e04e80e28b93172437e4b218e3a2c7e5308830963b1bf438182ef0ef11e2e3c58836963706542ff4b198a122c5e0a985c0962b022c1494b138a0a2c4624f85be961f06541478a3d14411e2e577878b10b9077612f81dc961b097c3604b0b87ce132a584c7590e312c1e1798aca960b13140804b0385e60afa580c2ff0dfd2bfe0a585c295fb07143134afb838a188a57cc7090ade1cd254bc153152d1ff622d854a8f1b1e343fe4af78abe1334540872093cf279c4204af586622bce174827705492bc624f86be95df1d8424f86c695db15341ee84ea95d7197438d4ae98cbe0fa42fe4ae78ec61bfa46bc8d70de6237a3bfc8670efd1e563ca804895cb022c2674ae38a9e132a3c9c79300792b8638e878790de1e1c3ee829095bf022c2664add87ce17f256dc62b01161df652385fc8ef71df43bd4ad981160a4256bc1f903fa14ac29480e701d6111c22189f895ab06545678ad3947a17fa568c75106f61cfa567c08b032a0b64149436d879a11a4204436b86da00fc1b54acd897a1512531c76b159a293c3438a62959b1cd4399858914e52b2e0df81f2949f0d8c5274ac988e611bc3064ac78d5e070c3104ac585d60aea561c479008a161434b4ac188ea100a55fc97b0a32268255ec47508112ab65568abd120e18b44c04abd8c6a18ac4884abb8d5e1b7255cc98b0c62273a556caad13912ad6558868b0d1a2ad255bc5e70c212ad64ff804515670d8c39a4ab18e621ccc1b089fe955f0b6401880ca955b2614318891493ff15ec4ff4aab86be0a9a554c4150c3d2a9e37384e8949b29343f04aa584d207d2404c85b10112a8e32a860c954308c40224a9f86021bfa54ec1b5057d209643188249537097c0ef47ef8f4621443f747a584f20d24152478580921e143d24a9986720c6254bc49f0b8529e616286fe89a729e4269481b903621b44184a958e1a1bb2549c0ff065d2a463418044951f0d7c39a47d18f1a1f423e5c8630f952a3627986fc9517092c1cb4a8985d21c0a543ca830e392a161ff860c94e71a1c5394a8393ce1f72540c9e7103929be1c48a6e94ff06fc3104a7d8fb61eb253dc24b00ad29e640e85c50f0e20ca53bc7db0fe929d617d87008fb721b43ed483f90da20fa539c68900891ec641c87b08f6b21943da47b790ce1eda538c35f05c60efa537c27f057929b613b82e905791f3619a871c8f131e243e64a6b8d1a0112534c3050dfd299e0bd821494cb0bac1604a638b0e1cc2530c86d10d5297e3b986fc94bb0bec37f4a5b8e12151252cc27705c60af252bc69b0c41294e25e8a5294ab115c2a54a538ad615123f1c78d0fc52946182826f03e5293e1b08044949b133c525c78b104129263b38700948f133c421c84310b6207a522c2931042290e41c87e0948321b440d4a3f85fe1c0a51eca030fbd21de43c88769477154c38e4a398ece1f9e17786fe8f1f1e3c3f34a378032005c1494a3585de1c02519c7cf10171e2c4054a318cee1c1c3994a2f8a261bf2516c2fb14571dc437f4a2984ee0ba415f4a278ede1bf2512c339051d288e23a804494430f9c3004a0d88d628320ffc23703fd203e40788651001287e308860f08ee1a140224a1d8c22183c23b84029427123c5094a1b8cae18f250cc6a70ca5285e32e863a942b21a4424c8791091284e127805694230cfc3a4871a941f082c1974a0d88da1cc218ec6eb063a1512505c5ed0dd92826479808b1251281e03e84cc940b03fc2a24a038f12210a500c5ef0dd927fe2bc804493fb0d644fb47a18c96194c11a846d00891e563d08781807a1e043ca477b8ef600124fdc5f508ae19424fcc005007a1dec432879293ef19fc33e804493eb09e41a4832893e71ba428349f18cca27be19f871a882310444f6c45307b527ae3d0804893d31c644f3c78710dd27960dc86228a0f06fc31144ff83360aa227cc9e509f2263427f899089f3141c27c89a093cb26644d484f51381) (ReplayFast.packedGroup 6 0x2e345b6811f008a28342a4806d117d2db611a84bd0aea2da438484e709d6144c23b8405008a0f345b645618d4e187a2aec5610aba1e02522c08b148a308a613c6311441309624f850d0b7d308e2848ade9843022c4704c1f893e1a7435f45518aa2126e24d85be983b184430682330359306e56482729833097c1ce4c1784be21b260ac9d1093e260a609c81b099530461ee818b156d1636091858c981f0724606c01102f22872605cc0b132213dc4bf4c0b89ea13f44bc4c0984be0b541ce4c07891e1062602c5e70c3d300e12f8aee980312fc1fc83da97ff1c0417782f511d12ff628b8bfb85ea1c025fcc0ab05792fde07589f897eb145c5f848df9152237c4eb897717e71c1c16985890b0e27dc527873297e30c1c3804b498f4621245a44bef8de6249a5f6c99d17d71bcc4c64be98de6267a5f3c9cf17cb1bcc4d1490185ea1bfa169c7070e621cd41b189f6859b0b3416982db12390b3647f82cd12012f86199888e8b4b2f845f189af0b4a26825f1c5970b3a267a5f0c9c5135a16544dc4bdf9382154c4da4bdb8906123421e4bb786ee0cd41ce4b7b84222dea24ec49d09321e525d5c09f06ba0a9a5cfc9c50aa626e25c8c4010c252e26124824d03112bde0e18626958f08445e2864a93e32f1432448cd80aa1224464c65310f2084a463c4830969230e4de855313650e0e1bd8383127122f645e88c193ae19744e748bf827a040245ec5fd139d22b645689d10cba272245dc0510b6116be13d86ec8b5b16bc02985ac916f013c02585b0916b12fc2fa86ec9167050405d48b182820302457c5f10c3d017e13d86ed02fe0a9201cc05f007122b632c8665138d22ae274812109c9229613e84c10dd9228e111864a87eb0f341fa889a9127003413e889291432cac38c86651255227e19c8665112a2a0c38d489d805a00ac313489b8c9221e434c486782f6219a44ac1951449224e04b889185520a9c11881ae911f0b540ca828e911b0ddc167839c9113115c1ed48858a261c0a43cc6490452194a436c15305be0e8a433c2250359219627a8af690c31c4456348518eb627c2009c8a1002520e644c886690532254432482791222182408c88f10a11ffe45288388fe3226c41447ed9146209a3f4c8a910211f9644f87fe8fab224c3f84063911a1fb202cc8850fd1015e44e87e4804f22243ea401d803a009a01dc23d00c500e600e803a806f007401b4025803a00e200ac059004a0052005c00b00ad00260048056800f001c02b40139186004a433c8bb0025219645b801290c322cc00948519162004a41cc8c9002520a645e8012904f231c0094811919a004a3ffc8c100251fc645a80128fdb22bc00947e99156004a3f2c8bf00251f564568012809b0134009404b8096004a016c02d002500ae0158012804f009c009404f809e004a014c029002500f63f8803c80932144024478390a21e0a002c86100091f4e43087e48f5321843d447c590ce20423dec8670fa91eee43287d28f6721b441447a790da1fa20bbc87902ed1e8e43c88268f3b1ffc3f647998ffe1eca087c839021d01a641c806882ef1f140bb412f8f7a04ba087c7bb021d01a63d3806880931e8c024403d8f3a00f23cbc79700791e0e3cc803c800b1e0c0024b7b8e1e2e7a587c631161d2d663328b58965f17c45974b758be2183259ac02d17112b1e2628b3486471c341914ac185022e4255ec2ed16f528662f98ac693cb17bc50c415580b60552046c0170119066600c819887db006c1f643eb80360faa250c05d094100ce2f989e4802b005401944a380ba128a18ec6e50639284e3b38bb689770bec3d2406380c62f6a25cc2f7175501960328b748047008c56044b780462af225ac065097110660168418880f008c203403b804e00ea259c065097509ce03284b284e3019425b40a180ca12d200fc01f0141029600f80a48147007c051421980c609ca0b4c06304e10186030816882df01840b74037804e00da0b8c06102e100e6013803883ff08640ff416b80c205aa201c02d142502ee01480ba817f00a405f40bd805202f20e4c02b0391030601480c084eb008c20140a9803e02a20d9c06304e9008601081b282db01840b649fb8e1a27ea204c0230811101601184048817008c20541b1804206c20d7c021035d06b601081ac975301845d440a7803e029a5b5c46916d52f765bc89b886db008c1b64bdb844609d25ecc15305ae0e7a5ebc1230b222f56021837297a700d40704bd18dae121436f4bb78e162eda5e7c4550bde1ac4324485b8796188a426c85b10992f3601a80e2979706d420686229793069c0fa48638c8e15223eec8630fb9212e436884a822304441df4bc7827a0ca25e2c6730cea01125e1c209064d1e7e3cf8048978308a410a4bbf8aca0d1c38e482d82f60c9a3cdc03d105a1e6a5dec6590e352eee2a9898e8bb7176c36f4ba397461afa3f7c7ef00911dfe3bf8004977301f41484bb7869e1cca053c06d0226029a5dac18303020c9a5d9c5530e312ec649e86f513392ebe25685de975b08441934bab83521e925a6c28716992ea6098811102d52e9e13f8b9a974b1b045d1c71b14c221525d0c3fd0c192e7e1978327022a1e82548c6770c951a463428a908d1f1a3c0218690973b1c343254b9b837e0aea5ccc62d16192e5e1c1831897272e4c37a8b958dee)) (q (ReplayFast.packedGroup 6 0x33ba663c899198d29ae44c8a6a99eb226467a4b6991322da25f9c89917e5334e44c8cd2954322645504c4d91323132621c89918852ac644c8ab0985f22646174ac791322b1a5bdc89916f5013644c804c916f226445b49f1913227c2025c899009500a644c8028809f2264027402b913200aa016c8990059227644c889c970f22645c3469191321a425c2c89917092f1644c8bc496fb22645be4ac391322b0a539c89914e5298e44c8a62956b226455a4a4f9132293a4ffc89913fd287e44c8a1e808b226402247a191321e824fbc89913ed27f644c89fc87db20041f64d5b8246045c1954d59913200ac01686e90c45355e23b84049aab11a422c4d53822a04026a8c2250425353e37282a69a9b04641e04d4b823a05aa6a3c11702051fb66a387ec9a930a9c15582ff035d351e44c87e9005200ac51486f510210b4e44c82d28e470cfc39142d38eda0b4a4fcc193031e27e26a2c2eb07122e9a523c08b148d350e28c8d1a99831dcc6604c9b99362892684c70f0bde1acc68447ed8fda1bc441c4d41827202ea613c62d19b9291e1f38a47184d1fbe3b28caa870f1fbc1c34347868e021c14b4d3f8abe2d8254ec0ab153934f60a980c49a771d9437f4d398ece1bfa69bc5410922192269ac241036534ce02880ba9a63097c19f8ba49a5f0e7438d84a394c21fd223ec47d094534b61aa82aa9a57156438e4d298ab21332362c25f093e1b12693c75d0abe2caa692c20f065d348e3fa8a611685348612783989a3f0cfc3a4839c83230854196418d8322063261ec33f0116157c2848c3c98b7166c62d4adf84920cba410c08b09f6208456f4d1d8e161cd268dc7710e09309e0ca8c268f0f1e1c38d4ca7839218821a2c345194d34662ba8d17897a13aa68ac3e719cd331628d8cc49a270f242244d118116333a0a6c3790299343e2ca8b109a1b042c2664d0b8eda1cd2684c20f0c95341e0a1813d065534163b98a749a0707c40fa823f036534061848700911b097c4464cff87ce1df267ec4f519f7054c56f881b0b812d9e1f3819516cd22a61f483e313f1226644c86f3115133e635888c899ef12242a44cf58cf619e40224cf3860233c604e82a68d2f010401f869699df0d941b3804494471ccc398836506ce288a550c7330e62183c0918aa099db22fc2ba87350e620d5c1ac8477008933ae2a78c2299d313ec5724ce789f6022c41084ce99cb13ec56f4ce38652089c1974ce1964a0cb41238bc099bf06a43074cdd832a32ba66dcb9919b320fc42a4cd78686053c1d14cd585d228a415d806b072a02ea1f5c45d07d5334e0d4867b0cf20a94154811f0089236646c8009000e1fc22b0c5ef0ac1334617482ba999f0ce42ac8c3c8fcb17c42f987e4999b06fc17981f0999701fc1484cc98ee21f9a464c6e50dd22322663c009001600a2662c16701c5330e35386209983144451a4cbf88021832176c16705da038a65ec17504360802596c18b16592fd63b98bf499771dcc51a4cb990d21e8c294479d8f3a21d265bc2d715b132d63b286fc996708d41b44cb1897a15ac2734b338c5a06545994cab8a321bf2169c2d30b0a32aa535c68b14d532be5ab85fe995b215435f4cab85a62da41b08b8496d31c1c5b4452d8a5a14a407580e70aae27e2654c6550e6d199e16f8c6486770cec65487930ac6199c38c4ca98aca0cf438e4c8d893e1434612849b0b86159464646c784b61b1a19dc33b194f19a438d43a185be054c1d04c819902192a652c3cd08d21012651cc6b09d523461bd88d0954f144c1ff8aa70c2132861ee8ab6993f01f42754c9d897a15d42734c698e0e31a264dca831655326616c8ad8992f12f42d24c9584b619a4360449d96562c7c2df405d80ba1272620c2d71881324e28e8702904f0a0c140882699231e8c4174c8f86f630261998c088aa3170c2a88c8d82961e52645c48104e132262898c5698e331c42a04c878cde1832642c6131907219c3284c8190ce183a63fc4c505061bb263bc55518ed31f61bd833317b1043627e849f162204342e14c7b850231e62fb86ec98ef039c2954c75827a01ea639c5b118e304f42a44c6f82aa01243e14c6d838e189a635c11300da007a634c6770e6d319e3d78832892f07dc5ce421d86761c6c10e8316881f125c207842498cb0dec6304c6388ce09ca630c33511a3054c1cf406391a2001c005800900c52eee2af8bba97ff13cc5ff482b8bce2a12210c497081e10822b4c5690f0620aa013c009004d317e43988370b81126e2b1849a98bb279c38d4c5b892e170a62cc51711dd315e1ff84e4831b06344fc4c5587f21392629c08509990f863cf83e113d53146496869d125d313e04480ca989b1c2439a87330d1a27fa1f0c79307c21dfa625c9bf0d3a26f2624c3dd0c21311e2f4860e988b06041094c43956627dc5584c41866630c261fc97706ee253261ec821099930ee14082830fd10f861f084ca95631c245584c3989ea133261bc3e70c0930d64e4869d138d2ace384857b156530ce28e86fc9863022c5ec8a770521081e2fb820717390536199814d073d30be0058007005530b62f3866f0c1d30ae01884269853179c3074b8d832a18125b4c9f70e6522fe38485750e6a1cc411a84bd16d22e3445f86770d16011408a811f0a9213ac5b6c48916d522fe38485750e6a1cc411a84bd16d2) (ReplayFast.packedGroup 6 0x39c646b8c2f000e002c004802d0c4939be46b85770ae60112678c09d0236047467886eb09cd39b638489b89cd708c40d84e6991ae33bc39982330555399e38686489ccb235c5c386948bcb11dc23c84ea8bc3235c0d48cdf0c2211dc6be40a18bc2179423880a086a3235c1a84e6382460dba730c23504660ab272fcc651cbb128c6d94e5b8abe2d9272cc8d7087210dc28e80369ba71d1c6e9402791ae002c0134e1d91ae0afc3118e1d0c41395e08b8e2c9cab39543aa8757137d39564e0875913b12f1e0a18bc69ca71ba431188af1ca309340e44e4f91ae15f42c080449c9b0a0c0068a2905d201ac44842138ca2192412482129c9702f40a24d6d91ae35b43984c5791ae0ffc62b860d0c2222ac23c8233008939261828d1a98eb1ba4373814118e9391e24383d308b1391646b8451008a15c407885449c8706745c44e41801e02ea716c1391c5938fe0a1813b14b50d0607b832c84bb0d0412e839c98c7235c36b86d504da12bc5c28a4f0e711f1609f807a8f7b2a0438c477f88fe318a2dec4f716c1088e111816884371d143158840821f06e40f84083838e188202ec7590abe2d94438884d1436285c43487a310b221bc5ab88730cba210457485ff0d7e1b041f181750436126411b805d13d61ef43e2877f03fe1124075808318ee0cf42de810e9c7b1bcc49a4e3b88aa115c20c4e398b3a24d271bc46b08b538d627a85950b7d38ce2a58541022e0402718c03f0b2138be0458dee9c5b01cc080437785a20ddc630441f8c560f9c282841e998f235c0038cc697772eec4c88559135d38ae216843108f538a6713854b0a82045c23885909c4f11fc23382709c4b0db42a585411c47045c23a859099f7142467d4e2183760aea69ec08b05ae34f270fc11f06e51ffe46b80090016001c3ff4409887610f423784089c3b04fc2014e1b832a29126edc03503e936661268c2f91ae30ba584cbbb161133563ac8cd48b1f235c08980448b17162c020858e9b2718ac6cc433b8eb20cea698c6651af133563158dda93f300644fc4cbf8eb634c2637c27f19a9199e3a9866691a31d4c4684c658eba3192630c75d18c1016e02d8c6e87eb0f441fa488d8eb6223262dc4fd18b51a0e3418cbe98fb1d4c63e440f89fa103a210c4fd0841233624888cc9acf17bc6b34d898e922d0a57bc5f315ed360e3858d88979f17dc6c143eb8e1a2f3a1e4c3c907d530062f58c00988b091462246078c0e364a6a8c17b1aa11f962f787e49c3310ec240843e95532aa470b4d4180e635025a6c329058604e45a680ba9c2f235c003800b0012227270ac1bf122d29ee46b8a7a985f00246174e1393c6384637989aa9c1f097c3ed87f510d938363cc88229c170bd46494d1d869e3472704c55f1489381e3ed828e9c0b157c5bf4e03801a068c5be4a9d8f5e1f2c0648a9d03b5380619f82c7051d37fe0e4862290b7216c13a4dfd850a1bb26fdc6610f2937e618087029bef00c416f81de9beb003400f4df3801e040260fc635183d37c63a387189893062c62484ca9bdf0ce43c34ded81160b2c148488d866a2232593c33f164d37ae19c871a9bd3145c18487029bcf060c0e44de5860e1c0a6f1c17b035d37861aa87369bbf0cfc66e886f0e353776006817916f9376e1f3855f1081376627684e7097e10126ebc2fb0e053756007801e9ba7157c38c4dd18df60af22fdc63100620b7c0a9825f093e170c41988350f96201c42c81df185617ec57742218a2e1c0a10fc21f04420e8a3d6c7ad0195373e0108188987b0b5c61e4cd184ee33426e6c65d15d617fc198818b0549372e0bc81ae87eb0fe41fa4dc985ea1c0a511c70f1649095e12b8a229b8f01f406d4dc5815629b26e1ca290731370604582969b7f0bac5cd4dbd898a03fc3888544953718d401882df153536ee38786489b7321f443d881d14c2132c551c71907ba2a8a6dbca811a5136d60c581da9b670cd438d4db186820e726d7c4570a8136b61e786ec9b570b646734da9855201ac5be4da781fe0cb26d2c65d0bfd036606c80a8908319944204b5f8cb22d7a6d1c5590e31368628e85130151367e251839e9b3b157c59b4add8c562b726cdc0ff0a91366624f83e70d7e33642fe4d9790e21c626cac3d10809364e1e88d569b232ed40e44d8f867e1e1a533c0e301c201ac06049f587120b8c01f8d8f022604644fa832507761c3c11e8a670549363e17182a69b1b0d8c4fb4ad38c6206545698be09b170bcc37f4d8986aa09e41934d878cae18ea6c2c00f0145360e38782110ca135f615482a5023e35f26c0c279054a0d461a88353008935fe13d85ed05520a943078611023e11dc6bec235008935ee17f8301006d35e63ad8ba495bb195c56e4d7788f2048c0224d7584f233c26b9c759113d35c66b7870b0b0a2e1453983570e6535be38587350e620d645394d6d8e0e27dc1b387349ad71cd439c86e30dca13ac30582aa9ad306f431048d38826188a408c8d30012001c00588108ed71dac13786de919309f42f7827b113a09e446483d30c3d35963108d650c3d359e35385610c42359620981c50059358e04b809f020533de25e8cf71599233e03a88b280b3233c004800b000e01626b0c6eb05760afc09f80ba814b01c40524d5f823e007a6aec2a900e22df2511c25d0f29226644c8a2299db22646764cef9132))) (q (q (ReplayFast.packedGroup 6 0x26443b089669f070b9c7ab4f5384ee3d4a7c0c79d062d3dfe19c833512413df64ac87cd12dd3dee74c82a69ef33de44e1875312e93de63a4874712d93dd67ba854a9eef1d9c51a4f75822e04ec0804f7386a20aaa7b8c8390de61fa27b7c13b009613142a24eaf9d5e1fa27b6c711140a3d642a04f6b800e12246cdc711098a366a7b4c96313c624d47af8dea9ecf1ad470b474b9ec626723a1c74313c6277c3a589da98a3314449a4f6588d20f3413a4f179e2e3cc43ad89769ec7262c27b89ac9ec3024c03d4f5f93ae19644ee4f5d86660c62408cebd0dea20427adcebd1d5f1bcc7574f5996d60f340274f5784ee0aa24e3c981138e24444dd8c1f13913d5625e85430eae139a7a9c2e311213d46569891a9e9f0f2c20c4f079e0e25cc3ae89be85fb0bf41534f4d8a0a26827a5c5411e93130c262804e9e8f273c4ce898b13c6277466a89c49e8b1bbc7a289e08e871d0c4f0874513b11d5e03687569e8b1bcc4d44f4393b625d43b089c29e83130c262804c9e7f3c644f189db0e9e270a456c8ad0e353cf6020804306dd3cee25e8f39850a3c7279bc9e313b61d444ba475592de0cfc49547438e861d52797c8ad1e5e273279ac6f512853cce10581889e631d1478b4f2f93aa195c4ed4f2d828604ec2a1c5430dc6151a3abc11302011d363a689e10eae278a795c95d12e624bc4df8c4111ed3ca674c8f2785c60a923abc75713893c3e78789928e9b1d3479389de8e9b1d0c3a689c29e4f1d1c4e04f2585fe3a02791c2ff05493c864f189ab0b3a270a788cf1113453c7e4ee89a70b3a26fa78ec5f30dd93c6678c89dd0e8e26fa78cc7451e313c6e4e2899d09ea26b278cc75913893c5e4ee874912e53c4e78989ac9e2b12f43764f13938a38144ce4f118b3a26ea787c55f13753c364ee8f0b8de6269a784c1c517253c1e3ad875912d9395672a8f0711da14044c84f0789ea13ec4794e559342263428488ee8ebf39544ed89df0ebe270a782c6ef13bd3c0e37789490dee26a2780c35900893bfe21a846f04e93bf613c8c6a9df7011422889f086830d441a04ef9827e04e41974ef784960e62327c13900e60302326c64f0dc21932563c70f158d36be38684c31b5d28162628a04829706a417b82ac825b052c2e0812d01913af60048ebc9a5b09e46964ef5897a33dc5b585489de71bbc4f043ef87de10e423383da9d3b011474c8e9c821f066c0874ef18a1e3b82777c6e905513afe2f38ebe9ddb0f745214eeb834a0ab25fbc5e70c41039e0738bf69dd3092c0e44ee786da10e25aec3e716b93b962f38aa89dc70a0c1408d589dc3179c62b4cdb9666195c66d4edf827a09fc1978bc7044e085276ec4a318113b6e01582c29db30ce46f5879d06313b5e140804a9dab01f41488a7d01893b4e2a684e49da3104c4f941eb84c607aa767c18717811e1e32c87869b1f19646c74ecd816e0b02765c08b0f0d3b26045894f199e25d2296c3df0a590e7e19f839e9d8f36643114ec587ba3b12283c5e70a0d3b160c586109d870bac74d4ec187120ca275fc19d14391d563aa89dc9d7b001c00587e8989f100c310414f829e313a75dc2b91c393ae61c88a7b04ee0b8c1c78cc7057d3ade35686af198d3ad636e86d5045e05a2759c45704253ac613b82e5173535e612f8d789d5f002c003800910713ab613b82e51d353a0e19a8c611d061fd2755c121014511f6211847d084d06ce0f981f1045606ca754c04508021392753c5f30be200a2752cb7d01463a8e01f81ae843308ac10c4ea189021062378c16916691bbe37786f113593a7e48d89351486273a722c5ab1c892ea613e827b0fd11c9e11f8218847b11e43938767047a0f041de811d060e0114114832b064e2ea409882870ade040a11ec4790e4e08bc02281171ab60ca411e8285043219c410a4e9d81320a9a74dc1bf057d3a661ae835b00893a5674a85449d2f12f45668e958a8203dc22880449d271b8c373865310f23112748c39d14ee0a3a747c2f505e600da5e1c70f06ae2f0a746c5131d170bcc3814c138a9e0f9c6098e349d131c2c37643a18ec20e82743c19d0c212fce3b38bf29d0b19e460286211c8e06043294e8394c228ea1d0c25f07413a060cd82a48d0f1cd4398868719dd39f63108c070c4508361068008972339f41b28367172139f637586e3055639f426c8a6b0e6d39fe196813b020539f6375809f05550d361a6834b008939ee39b8e7986b20d5c0224a918dc61b9c5484d8d88861e525c8c6e7008a29ac5c84d718ed235c2598caeb0cba2cc246bc8d71b1935de46b8d769af7235c6bd4d7d91ae35f26c0c8d71b0135c646b8d709adf235c6b74d7f91ae35fa169c8d705a5226646b889899db235c6764cef91ae33ba535c8d714d533d646b8cf496d3235c5b44bf391ae2fca669c8d719a52a8646b8aa0989b235c62648bf91ae22fa621c8d718852ac646b8ab0958f235c5634b7b91ae2dea4f8c8d713e1002646b8008800f235c003400b91ae002a5c3c8d7170d1a4646b8690970b235c5c24bc591ae2f12561c8d7158529ce46b8a7294c7235c5314ab591ae2ad2527c8d7149d27fe46b89fe943f235c50f403791ae00da012c8d70049100e46b8402808b235c02247a191ae1e824fbc8d713ed27f646b89fc9cef0cb41938d478276351a73ac6ad082a1892739c6f313c5) (ReplayFast.packedGroup 6 0xb545874bfb8a362fea851c17900554286379890aa13f1a2c2bc8730a13b0b244984e578a82395c2a5509b8d1a068430950998916116a7c5c1a91f15114e5c787368203014c00784530202152a84bc231022a011284ad063212711443245091891e122c1ed804ea11f08944fd505188ae36bc8288eb290f3115443c508d88aa226a845c7a1044e0dba844c2f703360ab27bdc2f71ef5421e1758ed70575421613483baa107010423c8546a0cf1314833508188d6152a24bc33514c21e9c6d983170caa125a72dc98d1342396c4d550318012002c02b45318a6240c27f2c00f08b53e8668b88910552067c73749d59fca27523fecfa100161ff25bbcb771f923c3c7f2865d1b66259c72d896c9eff3dfc38d4ffb8bea115c7fd5039807e40e2444c4c3111141fe4d58fd712d21f344aa507d8aea12f438487350e620d54677847708da41ee7d48d16a0f327dc2bd870913fa1cd283bc2091b4d218e0a085b0868303fc02742fd81ee218c1a041eb8e6e0bf404c89f6836f06dc0f550758232046c1534ff3850a3fca839c28506592c1612383288a8f15045828546a0e33bd468b48d980162362837c4bd09c941b64bd859d12fd41ae1a690609f5f1c646f58fc89ccf17dc7338faf00113ace38680110bea3aca7d7c6ab1f5d3a5e2fa845710f128163868e968f8b0a1c50287c5000d0d0613c8341008941a616f88d096f717dc1428b7aa0cf0a1c5024e979cde3a5a832c27906a24182013c007004d3c068308bc31e01418e6778736a0c31c34194832701ee4182444c5f5111141861048044a0bf1c344ff8e94a0bb114423d4db184b236c26f1c2251bc541666e686eb0dca41626e6c83f14c2373282dc1951b4941664258a6116ca40a450b50579d720af282ac0971a2d305660a81ab13fe31a260ac2310cee17a40d18cef08a2084a4e8c9d1137a305435f505380a616ac5b750518a96045c67a4d79866a35e2827c0b50051413604c82ac9947410c7378ca2a097131459e5039897a027c81c504986720c5a823c34d1d8309fc76050459cde33da821ce6f1599410619084530a9540fe1ab89fea07b0e541c980089b4f0a1c6d3503b9bc206ac4ff50399cde13aa81bc4c30a8a150407b844d008940a62a684410a81281607f8a0519c60ca42a58e6f1f1e048c2358590882310440274e9d90ce40a40d642f985f23a7281ac6eb065d40ce6ad85909f1f15b47c74e6788aa1aa4733452189ca13ac04e8520a063338c737502f88a6002a718c0431c6140b6592832d048e0852815c23106e540a6118832aa04f17ac2f68028a04b0bec44849c790de21c45ab88590bfa271a811c4c3001603f42a550218b3a26321c1c383187d407e38886eb0a6a338a4bcc991093e25e280ec35104f23f4a80dc9a11252339c4795019869a0caa4cac909132a264c4b38cdb12492ac63b38ab0a02f3374437501585ea3f82809c1010eae354c01f8d489fff3cbc7ff89daa023124435a500f8b5216ac005500d9282157c49e4fff93aa26244cd89cd1ffe270a7f2cfe51379402e388900996b62e4a803c70d1ff540167bc89e3138a1d744bb50039302264c28588f4a003195c7ffc69d1b253ff649281951211251637a89449ff7130c6388d371f72002a7fcc1870dd92eb61428bac863f0c7c3284fe9850a3fa27fbc0fd065d3fd624684910c4d3cce14285f31e66070c0044ff3840a06227f8c6ed1fdf0a147f6c04d009e012c7b34fd59faa265a7f5c33f17793f9e37586e71fcd3fa6108832e9fcf00240db8f329fcb157c4ca4fe381fa16ac2a14f339e6600227f0cfc5017522ee02a88ba96a71b945a94fdf99822e4a7eec1c705753f6e6e58f3d05493f6625e8fa91dea2dac02987569e8709dc1748f570dda05fc4484f079e0e3d0a7a6cc0b12f63d344c64fd79f7e26aa7eac9db0abe26fa7e9c2ab054a0c040514b538dd615246388b52929f1c747bf8957123e2dcc4a74fc39efe3f0c48f4fd19dc61bb27e7c2bb019a0b0a7e6cc2f198e0b02360c6590d81070626281c09f9701cc0144c3f987e258a7e4c96112ae157c4a94fc582823f127e3c96313c625dc7af8db29f8b04e42a141318b56150c09885e29a6f1c3422a8d3686331c3422a85a90a8108ee6a9854883831bac1618c2f038200aa100c31b063208ec1004fc3867e253a088c1150221070637581c105853f063758b891e81353608f8d4c9f7f26842af898c95ef385c57b889c9f7b01ac0144fb38b563eca7ddc2f705513ee632482490ca13ede4ae8b2b125d3b5e1418ed69f6b19946f54fb38a8e177c09881009f630694152437d929e0df449b4faf8bee08345ce4fad81e203ec7d680449f5315047d485489f5b081c0254fab8de626927d4c13d0ead3e9e37a894a9f4b25841bd897492b7256c1bd89709f4715d425b4fa1800e04027bec00d035d2dde7be871d16ca2dda7cfc2fb054d06461c9827f03213e7610486509ee709e47b94f9b928a19644a34f998e1a00447ba88cd0286002a7cbc6f312a93e067bf8f8116553dd6261870d001e115c7ba4ab58ece2ad27cacf951f2e26fc3a8896c9f2f1d3c3a989729f2b27144ee876112ed3e4e48d8935193223f27c8c9c5133a24d44bb8cfb11f93e3e2b880449e6f3c5c79b4f8d8242048c1554f8b85ca3d5a7c4ce9902953e1e5a9854a9e5309dc7944f85932e)) (q (ReplayFast.packedGroup 6 0x39e42398a0d0bc617747f1851b00c13ede0299124914322847db516581160a5206cc711050e03fc003807b160a047c06c516388f21a528b0c3051455457e23c860ca0331c44029805101fa012c811821508d6406211ec767047a34720ddc265037607ca6fec5ed1bf92c16582832ca2bb11c48adc6df0daa090c0b451598ec640fc6b7857b14e5455e38e871b13aa19747874c79850a31e28aac7631b1543de4b18c3f133a43dc4e248d191a2238a4bfc9bb137e25fc56e89bc9c6f28a453d8a6c985f30bc0d944b38a9638dc2a244938a82124c2bc84b2932b26544cb50f988760f442044e2184fe0e4c7104d3d92e643e44b74a7d94fa34f28a9c60d0e6e0fdc73c51518af627fc53581a70c1d453e1188020a19f433c4bb514d848607ca8a5c23506e541e683c903ea29300a401582bea28f14dc7ce51459236386c47e5143860e147a8a0c307192544fe0d48f22a0ef0e5405c8a6c9b87023c059807a9787378c0d782311b4d0bf613c835505fa41dc5e1802b009a012c0148dc285fb27fc6f0867d05f944f6020913ca03b183c3088477203a44f601f8694a27700fc0d58a1ea2730bfc2f0513784f20d446c082a703560264022503b8e2217a433b903b0c1d14de29b832aa26b3d347058e548f0b166c2cf87851026344c31d51338de625da898cce30429433e86789e2a25f09fc15d512d8b3a25da391c98b1c1625322dbc33f0ec20e8c3fa87f914c2216439185b70d8505460a885c0a25709fc581503f8e221cc481f8732a253115c81151279c6242e25e3c287178e338c70f807a9c7b38f449351258e22014407e85450a9611ac5eb8e310b220cb409087c5224a116c0088214a24b115c108804aa24714643814aa38abe29045308aa31c09321e2f48c86a2431c342b787650cee1cc288fc3050e0939264e7867713ad176e18285db1c9144764bb8cb711f9446e4b78cb711e9019636e80650dad346e183851d1a35446667288fca22f1bdc4a65113800e002c8895115800e002c00487d4a2270024414511194ee2f82879d0f31359443e1998cb717c2238236dc22d0db542563b190e2982711cc13842fd8e1a0bf23e2c7110f8913d627a8c129f030a2c7c045fb8a1a17ea7f7c2871fdd3fae3ad8fea8e5f050c397423d847a284a647c751191d40de3889036a00f1c448334d6d88ae401a680c7071ad927d61a989f4991b147468049c7955a271a3bac7591919176e3ba85da85fb0bf402247c581fe1f127d9cfe31f653a0e3ae8e829d0b17cc7424c3185ae30c27e3cf371f8d397e3a38e5e8bf71d842fd50878a2232d20f5c70703d540b638390949fdf1ba47f74edf84f240b26c7c75b1b1d1cbe0288ede847b1cbc11e4c1f8e9e307a734c0431cd1338613c8ce08a630e44843452f8a5e14c260ac70d182910467a48410a0471c448114fd989c63f627b7c1431edd3e662fa8f988383130c0e04a478a16291a886c0111d7d3bee3868efa9d2b1c3c74a4e458e1a391212ec75b04b934f62848d3c9ca700447294e358a9e38d2631c77518c533b63848cec90f31c3443c50778e1e41da803c5f5200d3e763878f9c9ed73dac6de4f759eea36ba792c27b1e492bf62f98afc9ccb11e47324e438bda390a4fac27713e92b1e2fb8ac687070c4c1c1509b8bda426a837c57520dd427e384909e9b4f1c446d34ab58e122ad25d6c70f17593fa63878fe89f831b9c7e0510b891a10626f0c70b1bc1344e22e8d128d07179c3414d55879a35526bbc2351aed376e1818ddaa213308c2df85c50b3e0552883c677188d08060338200a20b17a433b90e58c1a439430751038e1217a433b8c150c1d440637384c3143943fe1bd90c6a1fb434c52d50fb88da1a4a87cc96d12e2364c4b24f2b86f63caa87bc8fd126a31044bb50b7a16e24d26c9c6571b2543d63a98cfa84e71b7c5e88272a1e725a43a989a0a18f431c4934c658f9a128c63250d1933a25dc49a90d113c543c63b98a5ca1df11b43064d7f834635fa876c1a90bc218441f98ba8a1d72cac5408ce4a1bb253486e88fca1d3146c6804ec5811613ec40e87dd15ca3b1414b4dc98a363722873cf65190543967b28fb99f72354432850e386121bfa870c3011925437e1848c9297e31dcc28d8bf0a1bb0ce41658ce6a1b70ba437f45db84de07cc0fa81791cd606c41e282330bb543662cf89eaa1af25dc8678934a12f434c15382a91e7a425a86ac2310089358613b84c5098635848518b7ca1a701b408980a2940f281c15350d1938a433e61e88fca19b0b6447e50cb88f211c436f40a7814e036a863c955131a26844b490c711dd43264d1892712d2242c66d89a49e573cac4cb50c78ec23102862c709189a427c677495992de256449589cf132626ec47a908386f63102269c49f0116054c2694c438ece310a5b3c93513162d9c48d41318e121d942b78af90e6233bc23684730262420a861c70920ba418a860cf2d0a8d42fe66c85fea17b271437a89409b8b0dd46e24a6785920b6447241678ee6146c0b383070142014c53350bb9cae0b027d2c9611336278c4e188fb12ea24cc7d28c40a17311e434c50b7933a26b441088fc8b5f17b42d750b59e6a273a859c4bd0ad614442724e0384f6380a858c0bf00f542be7de8890a15b0f9c4c550ab8eb636ca854c5191a0940c60039030a14f062c03e8f56a14b) (ReplayFast.packedGroup 6 0x36f4388854109263fc429ac3d30499124e0098dbd1b5e3a541a58bad082300ac016862283831d9c68e40138e22004c0e086e90be217cc02780ff20ce36f467189fe8383004c02a805303821c442498415155212146c88535200e10440088033096e3962208cf491c4a104229acd910026015481d87f121cd124e00981c10e2236444148493200e3d1c5f28627082e00b47f78f1d0a6a0ca41978bd7030233445c946278382124c4148f951e8e3ffc797854d0e3221c442c900700aa014c3888627098640bc71283da8c4f1c447f7804f0dda00cc29a8aad06520cbc19881f70302189c34d8b3113a1124e414805500a61c442bc89ff0816407c3768285050e3fbc8488417205e124a414c3eb1052449a6c8c0130e223644714c05500a6130c81785409b23004c6de804f1a7f3c2481d4a0f941e2e4a56fc99d131624d448d88fd148e273a507c1c515fa2b0415d848b20290c766de86b11b5e2dec027401383823e54388831d200e004c37385f10be6080e02b8e251c5200b400e843880270c7480381c10e22080c89380130ffe09342098fef1fda1bb4780853515be1ad23ffd00715f234240058009005a1ffa009c1c1063a080c89390070e22004c5078ec70831283e3888ec70e223fbc7f686ed1b2214d450786b48027401c0e08f9515f23424005801284070c7480387790e2234fc7a586ff049a104c7f78fed0dda3c0435a8fc1206a080c07b8327053a40aa126c6230c3e093435a4f4b8e223d2c20c83d3098615027a5c4b5063a070469f868f200e1c447298ec789864022729c7111fde3fb420386ed1b221ad481a82031f8203dc29f832708f6435269fd00715f236bc3ff802d11b32dec35980088fff3b1c57b40139e9a106457b86b30012444c88a88d90ffe40c469f8012863b07047ca87f1063a17c42f985ef1ca615e47d1827110c2015c0168e589ca717bc2f985f10dce1c446de85411eda015c0168e271cb1312e2098e52863b0c743888f4a863f312c4e2431d8fe207043888dbd063a0c7c37584c31fda3c0435a82031f820c9c1ab8d8300413c063888621038606047fb8e709a6735940e28d329b231c443138af703023fda699cac105761ad417a8d32974f1c446de85411eda00b400e8e27087120a62bc8e7913fe15ec38889f70412451a3f8c7d517251f96381843303e50c7e38886ed0a82296c6c88fee863b1c4418e86eb1e0219f42288737063e150a18ec7110dda417c18e867f0e6d1f561798ba680af17cc2f887e50fd2004c3f8882900ae40043ea4f4b93fe407c8044d3d9a7a259a721c9f7064536461e980fd1023188c6cc861e8a6f1064019917c8383179c29b8779200e1bfc0e0805300aa40ec8808811082a30cc8b88aa9006607140bc86b1203a0c2a408c6ff0dfa1c4428f90790602438c4808bd71b21070629b87790dfe401c2f387111e9630cc40881c1061609e437684c31fce419472183fd22bd3f9e2f3901d03463fb2721d06507fa19e4564905c8383401c2f381c11aca014457c86b4902314dc3bc8711200e3d2c2f38d8b1602390c7188bd71022458c307860d033a0fcc7f64811a00e2be45d68811009a3d9e20983f31111390e80385e70e22390c8c080fd10223f9c0de8dfd0a82188c1e9804c9c87401c57c8daf1022390c0264f4b8dfe1bf42f3851f0602438c4808ee50022130c60e86ed07ee4612772c5e70832460c50e45378bce1c4429b805300aa40ec8808f67082a3b942428f4b21ce39646de83fd22e239e45da4f4b8bce45440dc8f4a9ecf01542f38f6721ce41e2880c48b090e187a873c7110af227fc73c901f16b6364283cc7111b7a150426190a3220140ee310848f0c453d9e2f38711221a45447a48dbd14b6150407b84551eb2449229bc5e721ce3d9c83c903b0a6d41e62f3907913fe40fc80f83f31fde3a2283cc711230203dc535860d22a61cda29bc71120f219dc883917f0e5a219c29b86509ecf179c388915122fe460407e80f71ece29ac7f3860d1bfa3db28bfc67718d218348a9c3fd1cf1439e2f3871122fe461c8a9903b21cd461e2f387110af227fc80f8b5b1d1240fc8c2c2751e9e394a8a9c5e70e2236f48c080f714d6183c30691531e9e460e8518622a303150c5b7846921dd439e33b910721ce18328bfc5e70e2244348a88dbd22fa40dc3469152a2fb10640158622a2eb152c07f832122ea1bb28b3ce21198e459a8bdc76f21d138861798e20a2f3010c2b68e9495271c445494fe780a201547a0819d1fcd45de4b486f71271390e1428e4316f545d62f585ed009d45ce89e914aa2e310441f9804e96cf16ac57c4a93850e2a4a136c4ab0b521b7413683af1f1e178a2edc5a90b56009a031c76f0bb643a4012405996ce273a013c059004e40c488a9113148e018a8b7c233036145b67c79036a06b1c4410190350a8945ae02880550e2209246cc832f064e07bc07b902aa0a712bc2ea9052a25f004460e4fcda22e26b2101cdbd0416080c81b804c83831c448038edb017607022e7c77319760e2417785cf078644bc11f8fcca2d326143a88964a2cf09fc179912b14f60af2894c02503e9449681f860d08da0112813cf8f1d293b6e6fe827f16b617ac8138edaa07f1844119860c9fc70b1c5704af98bba03f48038fe90095177602880532251018638887650ade2be481f8d1d06b2)))) (q (q (q (ReplayFast.packedGroup 6 0x112e253882c88531c440108f4900aa40ec18e8b5b03910e964ee891b1732273a18ec1bf172509864ce911913590086009871100421dbc18e8261001a00441428a19001203f437f86fd0a32146c82985370832188c57d8181065a0cbc1d281350616178c2b6835084c3004c010831d0642029c208916d0c4e098481183d3085109863b78261076a2aea214c4290e22204407e83af00ae0ca2214c0210642004c18e80a70c4e10448b6876f045a35dc36f83b58baa1bf218ec76f0e221a9c2b081e922da0ed20f4c2090cea192a010c01300420c7400881e90ee609341dac6fd0a3210620f4c31d050a008438881e9076a3ccc02880fd0d6a0cb40c08620876b0a140bc817b0c42051419341e980260c740088021049a106428c8703001a018438883b503d20d441a9829d1af615b42568f331f662dac21f41e98022093420c800d03d2453c79980510d6a35945c941e9850a06e431086b504862e240a281e922d50ed60098519002200340308fe722e6183c30681a1205610a47c7811b0bbd0c76010831d20150ebe13f8b92874f071c5c94171986a273a010c013004201840b883a6875710a42ef43a795f223621a0c4c3098a3dc2010c01300c20c848bc902706822d9c1c6802086831c4413390070ffe104433d845700161acc44d40218026018419091790e222cfc813803f172609fc01082670ffe452c8304021872a2d9a009c7110042456400986e70be617bc03280ff1b7a029c2a58e3100aa112c32340a78e2203fc1da8dbc802700840098711068200340088285143214d402986ad20762aa430f81b9038a05e40c08ea100720e6406084bb0ee21b741d783ab074e1c1419680a70a3d1f160208bd48683008438883210a6a1ab4880861f0a96105c1a045358026099c02bc39517250086388802100aa015c37385f10be617bc02780ff1b7a152c23585351c62191e2c882150246369a29ac0210e22015c37385f30be2013c07f854b090e122c71385e71b7a12dc235854d0bde1ba402a8053002627fc73c8da717820894509839900b3189415c82b3037e01ec15287031cb22fb403e84f3155a01645f684cd103e1bcc5f38a03134e249c4858b331349015e009805707122e4a1a5c6f31fad080e437881d09960f9c24040578026015c010805500a60e640e2903a817b122c2438afc80af0084880801300423d2402b80bd0e2215042a58e3101ee03fc022804f0c8e0fdc20b83da817b1c4422a917507d61154893854080af3d2438880bd1d12410402740218e22008479f80570dce17bc101834b01fe0ed6840886080af004c0b8805686e725dc60c891a80af004c02b838d04cd0c7626184c51fd9015e010801304ce015c126831d0643130c2628410863b03f43888b3f1f6e152c1e98fee80af03f42ee804b098a015a133c81114f6313a02bc711167e15142a58bd708d6115c2c8841102420a1c58287c48043004c01085ef028a015c7ca838d071639c202bc0210bce17bc2f985f1069615e425b827110c20074016843900ad0086009802102e340f45c94145849e1ad2010c021017b13141438e8880431c4420884c31d12189c190857b0a96390c29a401380264564803806500421ab481d861f082e3c2402740658be217cc7b84021a2b2401c38880210ee201941428a19001203f419487e70dfe0c1c1da8e4a80cb1dc48ac9007063a104426186271c624064408800b0826099c3578064804345648038711004200441428a191e02002435380fd19c60ca4197817b0302188c20c80bd0082048c5b740bd86e633444148301017a05c40a2482999262df2010d159200e1c4418e84110986189c01083d32046152c35780f70c42164411f847908e21b62313c7110a82151407e881108f70f4c016431da00e1c4457c87ff0d4e2f1470b889d01ee3d0452a4021a2b238c438886230c3e00ac3578d990986085407e8b3f17ae0caa009c711002608f4803820300420c7423d88290c8e40ec00884b7047a2ed40dc834d08e2189c416c4151cb1189e79f86271e8d191e1018f491fda3894249c41713d911ee02a8e31207611ec8b1860f0c1a05e423a8215206511ee3588b7b180a105c44e42039e7e1b9c2f885f30bce080a18ec013047a401c18e847b050a004412689d1083111ee18e8013047a1c4480380211c62458c23d854d1fda4064261800b167e3cbc79f824d08263d1c7d58fff17ca2d94240886f16ae06c42498aad138e36941f38ffc89270c140de826303d911ee307860d049a0f2c23a8fef005a0d34416431d8042004c11e831d224e1ffa18ec23d0e221ffc33c8cf520d603dc6ad86eb0c8e152a11ec23d03831d9c534402180261c446de81c11e7e0d2c010831d1c523fb47f78493220211ec20a8a0e88f70704347840708f5189e7ff8be51e5e0cc48ab89c709020f9c5f544818de625ea23dd03b176a0d3423d84850902187a249c7111c5236f481d910121462ed483c861107fa0d321a5cdbd0dce17c42f985ef0bce2e9c02b4021802607046de871109261bac26186271fda2cc43478d1d049a3c0430e86b504863f041249035064e14fc1a4834d069638ac010830503e5347600981c10c4e2cc43478493098636f425a84191ca52cc624984c31b7a189c7f686eb1dca27466998b928fe337b447946278926004c0e08dbd15f2236426184108927) (ReplayFast.packedGroup 6 0x1bb461d828107f20f345a98c710a822e3c46685b094fb25dc47e8a7d2239348e13c82a71b02027c1198044873b0cfc12f875b1a460e72773c1830dca1bac374903b0c421acc3208c71001111ae2f48cf50c2606ac0d1821308d60112763c7091fb13ace8478eb29d6b179c3764eaf933a42b44e746338c662662752cdb31af221bc4898911120e2d5c56e4e95823e422a451c67511461b5a574c1ab0c1d27e632c8ae913f217f272bc5711f1e287e0d38a1e9ca7068c3074e4b8016120a721c4130be20ebc72c4e339f1a3f4a715c3d3083121e60458ae08f731e9c7ae477b81fa12ca19bce3121723aca18dc4550bde279443c8c450c4100163bd80050f261ee40fc833701da0c6a714c5f31121385e0d183209b4f089410a4b6784ee2d9a617c1bf17ed2d9e05b8c2e8c5f17cc0dc903a8c5318a44ec89c90c5e2612314c62916ce261a319c98707ce272a314c6290c6536467138ee69ad3130c1e98e328787179c40843718bde12da08dc3bd07860d3474c823502360dc24fcc3e30c5a27e46d2494f8abe253a66cccd915dd25e64bc8996974f1cd45d3873092ff25fc4c84b89899a26423fec00f17121ff26adc13b196732cc2a54d3385ae37ba68ec06f1ab1344e2f3903e9967121c1e984b297a70c0c5e94a15942a285a407c3c9101e344a22fc46308be16fa656c41307b5328e5c18736809b17c42f9804c989f24b44978bbd12652f166d785410a8a11440788bc51f5930d625e854518d6345a617c2e70579306608f8bc6979309a45e4426b84d606940fa4bd78072036a5eac5ed0342183a5e3ca6b008a1cdc5e1c2310c1d2ed613581f504661b625d3cb8f19652e2607d84b296df179c8808b6b0c1a44f489246338c6626025b3c62b13952d3e2f885f300952d162f8849300150a161428d589663179c1fc8dfd0dda0a1c2084af982ba2d3a51ecbe1147a2cca55dce5708b612cc0208e2c95270f4c4574a7b8832187a509c5f10dd9283e1408f1c93db06fc0d949d19a82112a4e3c2d511c1245625e8ca291b30a04505489d867e3f8a430c5e918ad20a626e903e8fff003c008828911691f966178d9922991d5625e87548f8b145c6fc47559f52139a396c513147d1b76652864d0c8f329430386528c4f33b483745e39cde345a2edc4bd0aea41f439a8ced1abe13aa2e7c83f093e32b225bc6b31ad1124638686b12119120e20c8810886f287460e81ad008609d21d7c1bf05e638745cd4249a2020f4c40840d9837e0bcc31084110642188c20183d317360b0437280611cad029e752889080c31bfc2e6870280b31acc329402185fe1f9200ed07502d9004e388801300c217c42f985ef003a03f40a185c8803b00845c98cc9003a2e4c010915900c217bc2f985f10dd2004c38885b1117622dc2468483092203fc7b58625089638c40df8169032235dc36c401d9726008403085e70be2004c2d4876f0b9e37248b390db003a176c20c86af038e1892010c0610bde17cc2f886e90e220164010838905de3f748a480ff08950086053805900c217bc2f985f10dd2004c38885b1117622dc246849101fe3dac312844b03920c145348d39075238c401040a780c2004c2d480590b9e1dcc2f785f30be21b9c5f880a70dfe1bf452e80bf01b200b20b3ca0d1b350166009816700b212342d8405982ce01842f385ef0be617c437486e700261c44053805509061244027862501fe3dac225854d096e0e640df82b317861bfc3bc872d00b1059e03085ef0be617c400985a9003a1064053c0a714f6051431240a7814e39c4312804d048a2a4a053d01104922a4c026401d802601840b380a70b52179c2f785f30be21ba438885190dfa1c0c3b2801d0c2e00b473880ff1b362c145b6845b087e35ec3e2401d887a10dc00e836d1b3501861d780610ba31dc42e5c7e717251726028804b050e112a2e3d1430dfd15b650c8008881711d4205453d9bc60cb21d7c01300c2009c1d78a190012050c0a0853795822e4a214c65518510ebe0098061004e45643888321167e14dc353856103d23bec07b84290b560eba214c267085239c229bc71100260184255802704ce14dc208800701522a4a29bc027001616c4357826d0ede059c36e420b93ba273c315898a80c30184009871120161bac29e8537041601440a1832f1fd206045a2420b8012082c133832e8a6f0c8480543af828614dc208845718e22f5c1d783288a6f05040a18bc68a6b1c74332875489571cbc5c9444ba2620cba214c7110d66083c3298a9308ae00b2136c243047e18820b3c5cb0ba21bf2054c24504921882053c5c70b9101860098027891a124430f4021842a369a009c01300c2008437385f10be617bc2f380a90ede1bf428c851b02ce4584516826d014e0134025802684db1c4402786ad04da419a0b3c76f0dfe17bc2f985f10dce059c3b780610e22014c02a804f0d5a12ac8338eb507320acc15a912a8153004c01085ef0bce17cc2f886e90dce10a43b98a690152059e053804d00963aba054c0610e22014c02780ff20ce36f45e183890ae212dc25d844b0072059c05490b0885300842f785f30be21b9c21480a7009a012c35a8e708853004c03080210be617c4373871100a6015402780ff20ce36f42a583990916121c31282b30dfe175c3814021885234fc01044a7939223dc48a8a471309)) (q (ReplayFast.packedGroup 6 0x104404980410dc61d8c13e91390c3a3d841748301039202fc02a80a900f603cc07a84590e2619bc3264f618c3a024c02086e30ec6179c13e9139227628b41538351022a398c03d8f6121c22aa405f824b1fb93d862f3841922160154880854302d21c4c3378b3486a70d4c19240ef84fa03bc7b04ca99c1a032a58ac5e70c1a1abc3568cdf22760f2c1f983f70016188c01c804503922a24174827720ea2c5405b8ca89fcf2cbc4e24e1f816e055c654c09901b52cbe37989a0962b2cbc571c3f30a3d03ee13b80b901f629b403d8f2d012611d40224a218de627124a8ca89172524de31086d904da072246fc9231bde25423c8cce31c3e0ca22aec9450dea251c49c89370d3a2b42186cfb10089065e47e82cb055e0a2c3ee8b5712360c2c186819507362c541478293133a0cc403e8b5513ba18b459989d7032e1d9c1d689e3112a19944b18b8d175a0f7467684e8832f2ccc316819511be278c33285fe805f2c7c58840159de6106c757899d139e20746548015005e27142ae8195032d157640e89cf133a106c7578ca9002a00bc4e28b5714422ae40cbc91b099e132c045855f11fa42544f1402f802a106c1458fef12ee018c5f88ade802b32a420d8eaf139e2d5c4ee820b002a271457189e30cca17f200acb57133a2b744eb8807093e109c510802f16ae062c0ca8197123633344a685fd0fba207446e88a70caa19944f184cb0e0e15342ae87370f220cc46f6801495c72d5c4ce89cf15ba275c3b282d312ee2b8c7f38ff78a361bf2654c41b0e952b8e4e7899d0dde278420d8eaf16ae0cc419f833313c6258c3858ae313ba082c56e89d7195214144e287651bb63fc639a867f170932a6198881d16ae133c265828d0a9a32a461b4ae38666258c19f89e308363abc4ce881d1fde45644e289b90a0a2b8a7f7cfe3083626744e7839b16ae3f9c8bd891b032a2ae45104fe78fba44727f1c33f0666278c6b889629f831c0c7dbc2f517253ece5ea80449ec73d8c30489ad0dca0ebc88b4f6387fe10047b18f4103593eb63718401008a3d8c49a818b07fe262c1fc85111c9e139c37e870300fa02543b9876f058a1fa44bb89dd033a0cfc48d82970c6a097c3ef8fa38f1237da7b1c6f11e9706ac0224f498dc21d8c60d82730e721bfc11581e7076605a27a0c6e100223bee0bc8e7c850b0a1c14246cf89d210fc37384c10d9e3592657c3ff0a26322427686e700fa18440c58296955f06543168665195d15563ee8cb71339021e5578259010e1e020a8c55502a12eee4c989b10a9e26ea4dbcbbb136e270c2a7899a998f1c2c6634ddb8e161d94663c7330e620d5c5c24c5f80fa22425e9c5ef075d2f3638181bf1d3603440d94ba187ce20fc5208c370fdb429c26744a5a202116a21cc4cf133910260f981f104d206c2201c5e714fe141c1c88402836f104c1f98438816701145358ba0805b00b428e80b31d5a3c0a0b1c08f0fd9057662f8bb2805b00b40b180b317a6057401a830301be02741e1826300161022016c0b3006a0c0c06f808f17a605740b181b7082600b20b1c163006a105421e84a5008a06941348dda836f066c0db800882c70c0c04c8163179903067a084cc81673d241818035021e098c0598cc7082a3bec21e843b013a023c7de848507e643e453f80c081670c0c01a810f1e9202cc09f815d00962f342098099087a10ec2378e99210a01127a4c51d1e89098e0de826303e53d065dd854f136d3bee1818035179a10f421d816308de3bae74c8eeb00890fbe20983ee9b8b1b943708b9b037e38726b5c5110dfa1d043b989ef12ed1df64e7899d1d5e3d8c3be46f1813e1bc428983ff154e22ac0d18ced897e13043f446f18de22a247e646f19e663d044bb8efb11fa262c04f804109e614444e2815319da2e544a68f8b05d2246c15386f105be00c46778351137216944f189630aa61704419883b0f5e1e340648dc518c133b604f803f00821d048028cef170e35aa378cf3319da14444e289ad1e823bec47e86ff0de21de2676d039013e01046768cef0df60a9a7a0c2fb17563cce13b8b9297530bec5d546f19316143404f85e71e66183430783f903462ea43f484c11726179c66f8a2d007e0ba4153811500f602e42418eb700aa1bc46024f33945a25dc0a985b5013e195434089e3200a3ccc3059039137216942a986f70b82253441882e904ee298415383310e3d3cce0208ab707f22ea46be8f0185d2445a77dcde9007233c604f83010a2e33c40714c1b9daa183402a824318361b5276ac60d17a21b7c60dc4351835360612f86350ec216d42f3860d0caa2bbc42e88370b4a2c4a633c7650e661cc42c18cee98631c0c466c2f31f990f363a086fc84770bfc87640c5818a02ac49a89631a7225dc19988fd0b6a267488e87db0fea2b9c7ca90f712ee0b5c0a985b513ba3e5461883a306ea097c16081bf1235031649a89631a7225dc19988fd05ae054c3848a7d133a22fc2ba84bd0e821d8c4ee823b1912262c286849f135a445c1e684eb186a01f42c980c518ce170a1e6c3f918763ad211dcd39135a24d44b18977066623f416b81530a023b544bb9117126a258c1998a7d133a12f42ba8709079a327468c8b830a2636546528c7f18e208ea1e6c93512c61c242da89770666445c53e899d117e15d425e8c9d1a321d8c39b85130c0e) (ReplayFast.packedGroup 6 0xa9c40e886f148220c44d180791cb6026404789a500ca07a2060ca2d000e03bc015870315ce1bfc3a0800b02ba26ac27989a308f609e400984cb01820f9c03e897b054e43841988b2100f111ee83f8873106e11bc870807882bb2b9c739815d21c2001c573800b0dfe1d0401580ef145a2884379899d1d5e0e9c5bf8013103220744dc87a310de14a438c84410caa220c1b741e98ac21a9c3878ac708f627c20aec0ef144228b48998b9300562b9c38184f30dfe1d0473980a70b82054c37988fc814f09dc07787030016147c00386ff0e8213cc01588331062207453087cd0de6273c4ce896316ca13344eb807d0bde1a9c6b3870f03d23d5c1d78f7c80172e4c0058221110a009438186ff0e8213cc573802b01de001c5168277075e06fc6e28e9b0dce17bc2f881f31a821b44312910b196616947098fe7014e1bcc03c89a51062298449b40a792ee23f44dc836f02a60572005c0ef1fce28b400380ef00561c0c37f8741044222140058b9304ee16942798619134625a44858c5912f601e416f803102a618c40534619945a44cc00380ef00561c0c37f8741044222140058b930b4a13cc379827712362ae447e898b05be054c01885c1014f20cc3d78a9d214e032a005c703044203bc00380a70c321ab435787ad0022002c7998892926f268c5b289aa9127224c44884df12962e4a3d6c8930f5a1ba42f9914917251eb6442889308223c2473e4619897a224c4428619009e188430f84112146442c20c827b1e3a0a9402982a90e22354c26f85428c3312f400885f1115e18841e58417207218642d887ad0dca09e47c347ad897a224c7d086ed09be1c4480985428c33224c02881c904ee252c26f8fa0814f001c4498885014e033e549804f220229ea027c5f3169e01340278e70814f001c38182210dfe1d0457380ef145a1a9c5c98885194a12f413b8fa100fa1eb43888c6f0c322cfa015c0ef000e28b42a68b9315120ba486d827715ce1d040538221110a033c449802b00a62d3c49b84bd0dda1c44386894b0f5a2dac64f47ad89e625844e289771236273c55c89e311fa262c4eb82df02a600c46e687ac92c32f9c37989a112d2242c62c89ab134a255416f865d1cbd252e7f08f2d14d924de5c982e915ce03bc2d686f310732e7c4f145ad934226ac2a9899e80572e4c1748007014e033c449822104ee02ec71b82bf0d5a07140158417115d033e5c982e9014e0884442802515ce09dc2a680ef145a3ac41d78e9b037609ac087813f1d4e0e5c7b585ad1c26033c3798b9e819f20e44d040a797260ba457382770a9a03bc0038a2d136e029c870856d019e0ebc74d886300e63a9a2b6c6e709860c840e28e7c819f26dc009827705d22a2449b80cf057e29b42b681c702760e5a49bd0e104ee0ba47a18f571e8222422b6cfd7136e004c86d874104ee0ba42a682bf14da071c0e28b81072e15142a18dc30e1a110401583d3115e1a6c73989d51e1e28545bb40a781de2e4c1748ae7136e004c13b854d000e28b484b8d6110c622cc077854d17260ba413b8ae7136e004c51690971ac2218c00385450a861b8438691010ada0afc0e280a7001e12940218fda8adb09dc1748007123215b40e2813f19a12466448806b014d22ce13b82e911762e046688a6d038a42bc00788b290c7371474d85450a92122443148c18dce130c2628411037239f245bd00d129520e62a689ab0aa6267c81b8dbd1071012e25e8f59116e012c7b68f54910717bc3538dba88df3d344d589a31f7e26344bd8b5d20fd0e9e8028eaf12ee258c7898a810f990e0e1968327027634821becc3f07060df21b7c8c113c505be69484cf01f726241f389cc81df1dbc00e4007800e0a746bf40078bce001c007801d0ede03bc5c98a8905d209dc1d780fb180a2fdc6b283cb082e071c28f80390c1a392c70f869081f700743b780070d922c52077c01d000e179c89d868307f212fc022860d1156027c37d84eb1aee02fe79982a680f323bc4d08b1712d1001e003801da1b62e4a003c5e7082209f489c913b145a1d8c3b780bf0dda22940388075000e1a44022860d07fa11bc00e89370d5a1abc20c8dfe803b09f454482e90a3e0a9c00e907706dd001e3b787630bce104405f88a504fa1bb426289b70b4a01d40388741227228b40208007180a188c7f38f610d361abc36481c90c1a0ba483b8a6d226a09d4153837521c20cc403c873f1102220c41b878d0b8203bc6dc896702a623b2077c8fb123225d4834896080f3278c4bb89b901f6246a003c76f0ec6179c20880bf114a09f437684c500f201d40389139145a03bc003861d003a05bc154829d85d22e4a00ec30121c200745eb416f8b16179c0b78125053a1c0c28f83a7155103be3b787630bce104405f827d0dda131403a91390bf228b4145805300a2106487080ef03922a2483b8a6d08560dd45a086551d061bcc4d588ef12d22684485895505be397a741c9e312ee27144dc8e9f01f723f44b182df1d0503be2f386210d9218342158950817f179c20886e3017e03ec07780b9172503ee05f805100a61b8c3b185e7082209f489c913b0d22011430683fd08d210642b08623039241dc07d8712817f179c208827d227244ec5168f61000e02fc34880450c1a0ff47a78b3500aa05a2003c62120761abc0034f61980a1ab41e140bf8bce))) (q (q (ReplayFast.packedGroup 6 0x17a0d7c2e9054d05fe227876502f6169401d874103d609e41aa8a450de627144dc88fd02a614040bf899d0a9e1bdc2e0894d10660ba440e8a0682ff025c78082a682f700ec007800d089e1d9c00984bd10fe36f46cd905505fa2db201dc44f0ec607ac13c83550e1608146f0803b02f605fc15380a321a62e3c19686450c8608447b886ed07aa22ba0bfc44f02f600ec00982051bc21d8c3b381eb04f20d5438582ff05d205fc1558fd321a6010401f8b8f065a2c141a886430422329a0bfc27906aa1c2c1198de3035e360c1968383055e00440bf813b00822e3c1cc865300aa11620bdc17b040a3784346867706aa09e401d801303d61c2c8698edf0022131c505417b86aa09e402fc29d054d00ee1028de1089e0d5401d8a6b0d16027c6918d2d0df6182c276403b844a08146f0844f0ec609e41aa805f007605ec114853d008a1a4c04f82111a9114f60f5847708e641bc53d86188453113c6f0876304521a4c23b84e50dce12fc73e422993ee19f404f8dd882f709e41aa824503022f046a4809f13ed00ee22787630ece00ec0f5827906aa1bec28982a51a4600940bd8de30cfa085412281f280bf113c11282051bc21d8c3b3876504f20d543858d83065a04ec11482a71a46358c33e846d097a150445d85b107324044246805f115e4522114c279065a04ec17486fb07063bdc11486e70c4108a627284e708ee163a112c2051bc2113c3b3827906aa1c2c021803f0452348c6c1832d055e0ba407e84bd073201347444205889e07ac13c83550e161ca443f8e770a7a2e1c112820505563dc426c85f11d1114f6719817b044a3dc440d853d0bd636b4306481b9ee2028c0228d4908ea2dd2227c3550e161cd440d844f10ff15d4009481b86aa1c2c399873508f2275413c800d0a7a2da40228ce100da39a229ec03f02423522227c3550e161ccc39a847913aa09e473b8229170e0114719812102f635220f5c27906aa1c2c1808d75054a0a9c0098099011e0abc112804503d61ccc23c873483d707ac5c942af84f20d543858a9c83d71d8c3b387650e8209e41aa8301054e023c04c8d7500260a94157887f02f608948a4804503d626b44ce89c5137225dc4ee854f089e378c48d83f71b021c8a227d13f21be273c4c5849f09e907ae13c835506020a9c04c82a51aea004c047887f044a01140bd91490eca16943a0870b0a7a206c6f18e21042a17d44fb81eb089e192434d8881164a0dd439f48819a8e2d9c081487f84f20d543858d83065a0e54081481b84f20d5418082a7011e026440d82a48a7b0c041aa8279054a0a9c04780990a7a206e89b81a314d645242f583f70c1914f643f885910fa2d5c3b2830106aa35d40098279054a0a9c2d287630e82026403e870b148a206c4df89bb0a7a15346f0865513ee0c7c4bf8b9921be243a29ec9a1002626bc43d87b310fa20745c4852b1816039486f853c90371d8c786887d103a0c041aa8d7500261d9413c82a70b4a01f440d8881131e30e44cf481b948a21fc42c887d16ae1d943a0827906aa0c0415380991aea004c2a68bbb1bc219544fb881b131e26cc56e869d12fa2e6486f890c90370c041aa8d751036153c5f5481b84f20d5418082a700fa1d943a086f30b2e26348708f4d12f6133440d8b1292f3279c5894881910220dc43d87b310fa207413c835506020a9c04c807d054a1d8c3b287410e1614ac072832d160a378c0bd8225042a07ac022847508e22b1c2df89790a3a2aea4bcc4cd12f12b1e2798f4d157700d421f4a9d9cfe360a53dc27906aa1c2c17f8f251f620a9c6918097013e19f4670810300a204ec10a8d82948b1d9c510c977142b1bcc4b449e790362dc24eac27906aa1c2c3998735146229ac34681171f1a068c76f49619cfa0f5431147b98eb219945d945a782a614342e243798cee17a464241498bce188a074c0e9198d04be383867d212503ae2a78a4481d327f47f8407f81d205241bc85a7015e1ee4097406981d602b403f8ccb00d21f824a5c51316a924de2bf84e686570bfc005432586561b94192457d8afa2eba363c99d0abe278a2f0c2770bc1196e32d86c6912709dc17d8cd114b2071448c48839cba2eda3e6c5e7180a1eb6728862286a31ba437083511ee6163c1968b050c8a3b3a30cc037087d11ee3b98519223d11be25f83f909d635dc30943a78b3a2532168c71913ce2e32060c5111961029e14e800a80571c3c59f400b81de03042d280ef001603047f3802b20422672015c47b15ce03bc0608f21145a001c015800b1fce1bfc3a080a721c20e9c2ce846e814f2b9c07780c11e4228b40158703001611ec7f386ff0e82147c168859d12ee258c3e6886f103a029a168c0ef0e06002c28f8ae701823c84516802b08f63f9c2c986ff0e8226b44b4895511de319416882df127e242c13b8d61075e06fc6e28e9b0bde17c473a8aba814f28b4077802b0e062b9c00580c108f63f9c2c986ff0e8213cc2ce8e05099a25dc47e83dd00fa054c37b894d04ee029c7ab8d61212e0a9c2e28f3d0462398c24a88630a861514721882d0e1a116a23dc0c1001603bc0aec0130b490306005815d131a057407780c1134107a600989b8818328b40778ae70dfe1d04005815d01822074437907f145a001c077802b0e062b9c37f8741001605744d5881d10de1c7419884f304f2) (ReplayFast.packedGroup 6 0x1cc258ac2f30dfe1c0c582c5190ef12b9637186e70c96122c3284ae3867e3702563c6fd0e060eb41db8bac95771c3c1c98d2483af097c31681d695572674552c5171bc92a764ce85171f811fa62728c55080233d47d987e894930c1c5244a8f8d6e16d44bb8f950d8929ee1748d6116a200ec7a188b321f9298e48d89350076258c47e84c90b6a3f341748277062a1c246b086ed16a23c747a185f10bde22cc48c90d3096629b4503c05300aa0e5a18ac97704be054c28486b70b6a3e544dc85a50b8220c441d87b30f1a14ac4368315074127ce2a789b8818b03144ce89399d1a2e4a062c8cd099224e43f789c513e6004c64980c493e71fbc2d289f31a7225da49cc2ff0dfe24e4396899c92730bfc2648767127127ce1cd84c90dfe324c3a08765138a24e47c8854f1372004c062493980763f34010c00b21c209dc7568eb1037e36a409f81a5072e34d412780210c491df64f98e9a8b1727744e789d70cae1df20aec0130b1605743a08a07007615342d289391f2229165f78bed0b4a2cbc3798969141733ec47749398026162c0ae8763140e2e4c13f8e2106122f320aec0130b1624e48aa90bd1416004c2a6858b0076281c0ae893922aa298c8bb8a450a9a004c2c5803b22ee1bdc49388ef21e633ea531c0130b16425449c4a45923a239487a894c9273291449c8d8b128124e65228a0b02ba281c009858b0076153449c86ff0dfa0c2428f4939991a362c47289471272247449f876119f9295659c8f1c948b004c2c586ff06120574503803b0a9a3e5437a8f9094171bfc1798bb08b4f1d8424f85a6940f004c0e0858a93e320dc61249e78a2218a42738c55139702547b849b38aaa21ba4d7cdb71b45235e13b88c98bce2adc30784771af905ae83a816a9023130c52a476d8e1e084483946978aa632e45d9468f973a391c326463f898212fc7b886e707fe3a1a128cf5b0386083435982508c53393c75443db8c1e18340d5840100890c36013881085ef23f40a5c6f311dd023e3758d5c805b00b40a58f25011e0bdc2f7846d1c8e232217bc02d02963c9404782f70e0613cc52e87410ee617bc1ed811b061a11dc31486eb04fa3dc4319ccad0a3d18a633c80431e4a17bc32a8d49075e01f45d889b7099a2074437897f0e323e9a186c02d02963c9452e877306e20f6c08d82f711ae0c341528cd304661a62186c70304fa3dc4051803f0d322b8c521408f86e217bc1ed811b00261c341908b3d0dda3dc414d845718e211e475588d6805b023c016814b94ba02fe1d48eb1172500b60478331023600b41ed814b19ea1d0c78286550c521c6c4378b570dde272c31985fc811f0bdc05f808f061a3dc413d8e808c3b18fc376430d8c3a17bc18686b10c3d191e1c68326817f0bdc05f414b808200fc1ae809902961a62208c62120761ad21edc5e51e890a6e2f78f5b049233e2135c6e904f609f47f6411b85ee046c135847708da11e4208829b06be0a940cd8f710be212fc1ed861d882e0c361868b928bcb1d9c52e429b823609ac23b84790822290c17b829b0372066c2f981890a421a3c32186208a4309bc0f64411812e1304275430d9d723ac214dcf71023617c47a283af172509ae17b8bab1d320c3208dc2f70dd209ec13e84110bca148408d83f908ee1a5c775809d0536191a08dc5210bca09f413d86e908221bac17b8a430d1e09bc08d846d08f232b4275809d053644a208dc5210bca290c347826f0d2e09f413d86e908221bac17b8e991dd6011404e826b004a104c656861f04921b2408d45218bca09f413d86e908221b9437582f714c634e430e8a43171e14843498eeb046602743b645218dd61ba42368479195a14823b6c69304d207d40f68025037a104c656861f22021ad230ec2f707f211dc5c786931dd608cc04e86468a431b943758a8f0eda148208dc3c5026a046a2f2c5e5053609ec375809f013a025c2f782f70822191c30e804504d207d40128413195a2326320861e8c8f11dc1f88045004a2a9230ec5ef096e1bac23688c907b632b430e802503e117962f789af096e191c2f288d6935f1bac26084bf1f76066c20848d785ee39847c48f7b0d321a9c464464785ee39842f787070cee27dc46b867d170e2aac15690891a461bac13e8d591aa213ac1f883cb0c8e188c35881e11b320564092813b077525fe38c89e28ce7391c2b044c78d4e010402186730db2119c263497d8e1a03c42a4485b8e1a2f12263c4c710b61932440c34d071a0f0242dcc450b09206e0df85848e530c1c37f46ad8a36289a322c5591371176635786ad1eb516162f78cc28a7b23bc485897b131a291c4d144c78bde1c3c4f844918e063a3c5ed444f8e1a32942a08c710b6234dc23b849088473ea477e8548853f0a7c39c43d58d02337a1dac17903910e66622865286b3150463885cd0b610d56737907a86a3127c3ac855310d50bf63858cc714d616141ac8734855f18d43c4880903ba2f2c21142ab910a0ffc5178d7b087e176464484ed0dce2d8a114c60f0c1a078c26e847510b508962f486770e0e1cc430684751541081628583e715c907ae38387350b0a2da20bfc28b06660a3c0bf910f1ff905fe88d899280bf1d941da403b82f600ec22787670eca1d040f5827906aa05fc102809700bd08164cf89a10b4a39544c6854f00f220cc40e84cd00fa)) (q (ReplayFast.packedGroup 6 0x183c385873917063d2413a805f079605260f1814886c31d8c35485c686af1d8c34087310e660d5c527836108ea11c430a860d0ed61c5e2f681ac86af1a043b187330e621c5c6b883571cf205748ae47178d021d8c398812317060da455082310bd6008c30a44af983608ac0b443d587aa1a0451687630dfa44ec2578ed5183605a2368c27b04fa3dc2173c09905cd12be3b48b8522b61ce42578cee85cf0b9c153446b93aa1c1c33b8d0114622264091846a8d8b1ccc39a868d1709024e0498f708d571a3457446a98bce1a0430787630fce28b48b08c6319561abc1da840480bf179c340860f0d5a1d8c65580ef15ce0c2c20281c5035a08c4115873900be1b7a33ec5e7183a1bfc1858c330f9a19a621b84171e9d191e59c8dfc8c5318d436245df8602162628d8702890b0f2c3e64431836e104c138848518090de638385e90cee28c4398812317860112175c2eb0bd21c1c0098e7908b231a4245815d10ce192a175c5e90e0e19447dc88671cf2057463442658e0e19f43988a0d08ea0de2109c01107ae084a0ddc2eb187616240dd82f31de506ee0df8b9b1d3604fc70e8eb71d4e17cc31280b503763a840128bb5036207c20ddc1bf0c4a39d47ad8265037607b4218916f0db11626172800b1de50bae0df85f105d60b9413b8e1d1d610bae7a281bf0be218842ec8623082600441758589072a258c49a898b103645546c582f30e06278c1b787410da23dfc565886f004a145c00a4589926a06fc2f886210bb2148447e8f45029a45546c5876f21a114861788ecc85d706fc13782eb08120e4429080251cd62be216ec0110be639f210fc511144d053616e80c322aa362c74682f313c61d043b8876f004a25dc4e2833f02a605344e7881b1596275c1298aeb09460e8a0a6cd8b0ede1dc44bb915505e61c0c4d684f301863a3401281bb0e820b7466689c502a6278c19f8e8d1316069c0ce821f0aca158c0a6421f938a1c7443788730fba20dc2e085a51cde16220a6cced138a054c4f1833f11ba232c453854d173e16243f087db0fba20dc3fa886f18b62f641d183750472177c4b1814d1bd61e7c10f87928bbf1c4413f8edb20ce2d1c3978f6a8b13062c25e8a25052e258c5bc807d16b6182427542dd85ba0b2c16b89e1129a25dc3b88d8a89b7278c4e289b910722ecc58f8d0e8227136c323898b12c617e431b84c90dfa1d042c4891b02261954724866f19ea19ec4f189dd11560ce46f5863507ba21bc3ee88070bbe139c72789c50ef2127c55588fd0a1a30aa2efc07d0136433414841138b1217a4145860d0802044c4f187070c5215d464e8c1918d1044e2f4860f0316162448d86fd0e82136c4b184c9022623f4555897705aa326c2a684e7013602443f4411392c60ce438a85e90c1e062c2c4891b0dfa1d0426d864713160b641478c9b0fbe1f742a6878910de139c38d8113007e1fa40378207152a20e2103c76f0ee6277454d8976822717a4307860d051606b40898fad040e18a22c4c6fd0e82136c4b185e909923a2c4a685df0c1a183c20083f90316069c0ce80451ee20254273854d0b12278c64d8a9d0cd1177e745894d0dfa1d0426d86471316258c2fc86370caa39243378cf513c6277419c8deb10de21cc3ee88370bbe15dc273807d01360a44334c2cb11f9191e28988608bbf233438186ff0a2226b43a089c51072169458844db8bd233b44d684db033a184426a8e8b222d136e4b184bd0dc617a4145891b0bbe278c19c86290caa19bc26d86110316191c43787dd051e0b1416c87030a2e23f2323c9e30e3635ac79f44db8cde277432a891b097a33b437183ff09aa262c37e870309b618d43b98977197e1a6c74246298bd218343078fb910ce17de6aa848b0c95177e37185e90cee441c3068fb910ce35542458a9087170a2c31b89cf119a15a425e8ced0bbe0d3472489e2869b0a2c2b484bd19da177c33c82110dd61c3c16285e906e60bbc1a68ac7175a191c26a838b1eb618441da903a8bbf08442f4860d15ca35545e7437392ee0cfc32a866f19ea277478b89ef10ea1e341b98375175a04547f445698e1e17a463c8b47183a0a1c1fc8f7089b71adc37e87150ef212c61778b92880b40ec3118e7d1e9e44ba1bbc6a90d563d6a103c6550022003426d84e10a9a148c1038377008600fc5ea8405003e273c33289dd1cce12c40af85ab0bbd0dde27084db0a461954103870d0a9a0ddc4e7866513ba399c7228c7086ef138426d85230caa081c38685b508ca00342a684c911ba229c20087e90b1e041452985690b5619a473389dc840f16d423286550e2a132446e88a713ae0dbc3318bd50ad2041431441138e2e19542a687151072044c370870d06de2f543078f631de5044e32a89c509b6138403e871516ce17dc1038b630226047c04d8b5d11fa0a443ed87f50dde27843768c7b02fa25343078377139e25dc3328b5513b9081e38a8b6709b613841628b690a92081c04d88fd05ba1c0c4f0420788a2195400684db09c21fa402289cf040e199435389dc96d31c545b38655001a136c27081130fd2273c33289dd1cce04f4353885a96cf19541b78ef508022f542c74b638caa003426d84e10fd2273c33289dd1cce31c422880450d4e081a5aec96316f21db477a4b258ece172a2e3c5c70df92c860068afb1aca123c35a4b178eca) (ReplayFast.packedGroup 6 0x122c35a909900a20134124401f8e12001425e8575003e22fc3b2804b20de346428b85131f5205ec39b818314d61a3404f8095122a22ec80880ce830715d425e801f0e12012c68c8fa902f61cdc236906f0a2e00141198c6b0306114a119c0050096007c2ba870902f61cdc25e8d191f5211b43498233050f2bcc5c9417b809641bc28b8575097a007c3848d191f5222fc3b380050e5605ec30a828720aa418c14c844d1e3a3dc2143c575097a1c247d48c6b08a62e0c0c1ccf71fc905ee08f823105460da2025c01f0aea1c247638ef5193a144c02585750e1212f400f8ec7193a144c6528541117e1d9463885b10ece281c2c98ef50a2e350437d80e507ba001401386e90c0e365415e873706622e0c777818b02f625144eb417b9f9a157443d87a7216a05ec4ae8b97128d05ee43e8b570cae180a025c575097a1c241fc84010bce39f45e386ed030603d46ac401f8e12059c3b2817b0aea12f4002804b0a2e0c3468c8c3518d622ec67b85b11c7e0a1c00f8d5f08a600fc1928dfd04290a1e2ba8709001a0a1a229c01f1abe114a186c70902ce012c28987650aea12f40028ef501ee03fc07e85db194a150445d85b12022123479c88af1ee1012e3848575097a139477a80fd02ce1d9407f8f391eda012c2f883cb0619176e2008a6b1cf50a1e25e80ff050e36f467b88bb0b6238fc225416790fe004c31387350a2e39e40b385da8bab18d412f865719b22cca17ec76505f9161e4ee89e31316273c2828b6085a318d41f382d089132144557886e85a3199416844639502308a075c9c5133a26e407588fc881f1fd464743e38dd61b9c1d743d587aa23a44e388e287ab0f5416c82d712090f5649082df11fd0d8e4b388e912423b244b5424793e62672102c5e90cee18348838707220a3d9401d8c82817325d44b3896d200a253a043c4451b1901fe2f7824718da38ac02c405f840a2382002c76307661d8c37f829d0ec61bfc2588763000a1bf405c85170a22144c279805f0e162f9c03f86f312aa2684477892712d20574485407f8e0e1c2c736898b114e232c46e8935138a26b44eb896311fa25dc48d863100fe00c40a98be115a606543ef87e10cbe1e2440487b11bee103c12a808713d502e63b186ff1f6e02e20aecbe114ee31f205cc0b90ec61bfc16286fd00be147c0ae8363126a26b447e899d1d5e2b7c6738a691fc625da1b1c7630766057405c805f039b1bcc0bbc53d124d05763b1801c8173029c002876319561bfc162870900be0ecc05c8e6d126a273c4e288fd123605dc4ce40b9858a0732002c76302ba29cc05c8d6f0d0e1cd41b186fd0912161c655851d000a2fb4379892712aa268447790f3210625a20e6cbe717de42845f686f3032a267c4d080eb11dd00161ea876301721a1c37f815d14e61cd41b186fd0b0e1474655848909e60b141988d6f020a19c432a805f000905de0ca80ea800b229c46588dd126a273c4e289ad13ae258c47e89771236267485b911d032a29f46d585550116054c231854f0fb21f8405680af07c61fac00287b115aa07f406581cd02ed161e3b183d502ba29cc05c873506c61a1c6b7865500be161c49a89cf12c625dc7a8898a8b0f1d8c37f8fb70ec61bfc05c873506621a1c1ea815d00be122453983631ade19545f382c50902161c2c18bef161e2b4c4a9458791c224244858d1511fd160e4748921148e259a244c7630dfa0f540ae8a7301721cd41b186871ade195402f851309120f543b180b90dfe0574539873506c61bf428982c50caa017c4e7891b0d0e24d439a83311ade06544b1828f0b061f7c4b28a030c6217fa2c1cad3131512268508bef17ca1bcc4aa896915a625ea238c929123e2344490407b80f63dc221ac5490a8a122422d85f116950f563b183b39b162e4a05cc7630dfe02e41798b9283cf23a44828a4712c9061e87980788173057433886891aee29cc08b87630dfe2e4c0c389010fce029c5c3805f15861534162819117cd00a605c802883233f9c5f6819103ce1bcc4938e1b11dd06468a28934830f09fc1948395065a064415985d9030e18820f3c90511fe240c470890906f61d4c62041e397ae147a0aec1e70ec61cc439981230dfe1bf40ae804519de293c73c822d0dbe1754139851d0a2610bc0f1862307660f54376832100662bec18543d58562060c14443b398fe2e4a0f3c7630e621ccc09186e70dfa05740228cef1cf208b436f86d717a2175413985131b4210bc0f185610bb21abc5a78c750ff905763b186ff0246010c86585830b0e11c41d9915b02ba2c041b4405f8ec61a0402f83d50dc21bfc3988733024608b41d9804508ea11c430a81e722b50f563b186fd07aa017c340860f0ec61bfc0f384b1095d0f5602f86810c1e08ac30687630a222e1439c83d50dfe079c1d981ad22b6004477f405f8bce1a043b186df0c1a0f5437e84351daa14442ea805e895f3b54257860e8fd3336c5f747ad84ee0af4538813302d51e2e53087b30e3a14ac19880e506491dae3d6861e8ed31e2c2d341eb9a0207ac6bb8c6686f338e4493426584ca0de2397cb01004a147c3b986c58bce0bfc0d48cdf03ea08bc0d48d028d533ee48808d548b1b179c0d48cdf14d61cac82643618eca319c362836714d50d5e383910483c71cc42c6873280bf0d5c1b087630dfe1bf434086e10c1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4761404b80262e4c0df80330612012c81d85b1037e371405f86231ad239f2025c05100a61ad453f8b928067012c8b0803280d7333407d8aca806700cc0358135804a2e4c17981bf199a2b2c16e80fb845606c2035c01f00d61d04655900480d7007c019806b0096004c07d810f8a32289a07dcfa502962fb437989a112d230f4493406b98621464868404b803e012c0358b15172501ae025806b003e3cbc019801301f638f45f38bed05ee043c04589731a662572087c08b021e04561f3850b15b5043e4b282d711bd03ee79789cd133623ec4ed89ab1266262407d84fb15b5012e02580d98ee629a2025c0d9060a012c262800d0066007c5c981bf05063b0c0f68d41036238c443140d9860a29a41d880d90dd22e6c5c940d980962e4c05fc283075d01ae00f874114d23cda025c04b002201ac5c980650026036453f805300a21ad2035c04b00ca01ac209851f01473a2c5c9406b863a188a025c0651ee218bc0dc86210d6a051402880bb0a6d00ce1958a3f05fe00cc03280bf0096009c126851f0866104c0878f70809700cc02582ff026a150c755817b098604542a5404b8656012c0358041014605ea09ac0330656434c0bd806b0066434c0bd84c3017e019451f801f026a14e4712863282f70cac135817b1ee104d617f84c30a8204566e28b92817f0bfc51f8b010656004c00f85cd0a32175c3b980251182043c7b8806b0a861504372909680d71134025403385fe28fc580832b0026007c00784c504fa00cc2e685190bae1dcc84b85430a8a1b848808419049900ce019800d04fa02fc6a4806b1d5a2e4a05fc01f06562c0405f877880ef26744e289ad10ca278a019c2ff147e2c041958013003e010c0d2803304fa3c8c74c822d0ef207d428c80248067069401f804316fa028c0258eeb16a6175c3bc401f803e00cc4ff811500ee06441b28135034a0bfc79182ad04fa3aaa09ac115006e007c01989ff00ee06441b2819f026a15bc00280130e123ccc376806517263d0c54488b31c9a434c28f861b1b22152a080ca63138901de01985790ade15ec4ff8005003e004c38485e70d1a18345ea809506421bb4119832100ee0f2c080824c80ef0c842528f7100ee152a119c8bb004e3d6c808824d0c420f2c76b81c8832304d408a80330ade153400f81910466001400981ef1f2a30c44ce8977138a23f4062898b126a3abc27984d28467007c0098f97032204d4019856f022a001400f801303de08cc37990c684673e541ba837d12b60dec1798b9b0d3a209c7688d3c83df3e544b989dd1e5625720c8c135006615bc08a80051f2a007c00989590a9a0f540c84135822a00cc2bc856f13fe2ac43b38a4f045e12c41e283bd026a352a08acb25022904c64bd89a3134204c44d2419f8dd6130c2628e33033e3dc208ac0330ade01342bd89ff0a9a001400f80130e122e4c08a85e70d1a18342b68023079609340138100822b3d3408a8bed1f563d3408a8f9517ce1bcc4bd89a1026340044d34115933a275c4ee898b139e2b744218b0a812b179c8a840738eca3fda019c073003e00cc0268b9305ea001400987090dce1bac26184c51ee2071415f82bb016e025405e8a071fea1d9c55990c0812b10640a28af680e72e4c019801f00261c2450780950dda09dc039409585ea1c2437485f100ca02d415e82bf1ede092c69c839680e72e4c384801f00660bd40098c7f1a721bfc38180730a82009c1ac4073800a04c4025404f92ee271448d8c03131501367db8c9280671c2400f8005009a2c940198765022a013c007826b17261314007800d00260ba404a891900e6218a04aca6d14523dbc545404f822a00cc3b28b25009a13140078005003e004c38481ef0a9231c42a0807700e603d45c98095080e060c2d8851f1d16013a04ac0950b622e046e8849083df2c940198765003e004c08a804d001e0014384836d1c4e04c484c845b090e013c18e8624809f20b4027413188da328a08ac04d098a007c00987090bce31fc59e86ed00ee152452d843516da43ba019cb25009a003c3848731022a179c862909f14d61bfc63f84a500660c2a08ac005003e013459280130e122e9c58084c50e621cd411a90fb1f523d0c5c9404f82ee1bcc56f404d964a007c032804d00261c24027811514d62d4c5e387370c1e1bb470b8b82822b013c032804d022a34fc026804f022a01943848fe10262460407882670a6d04c60268005003e01940278115002204c477288bb16422e4a098c76519563b9208ac0650e120452019c005003e1c240198115864215246388541022a009c62687650b6100ce0088ebf033a18bc0dc80331d0e188421686b504da07ba027c005003e01340098709009e2e9c3b28131171e1cdc08a85430a92233c26188bb1ee22e0429b4131803e004c3848005009e2e9c3b28065009a2d4c3768fe1012a130c7b88b9315823cb41cb404f809a001400f80130e1208cc0518b53009e05ec098423380822e3c83141319ee2130c509404f803e01340098fe1009e04c42d485ab1c6e2e4a027c01f0e12013a0c1c4b5118e014c2a3409580a222ec2a3404d800a007c0098709009a1cdc558804b008211345c180a31ee209ac04a817b85fe13fa04ac005003e012c384804d162e1cdc0098ab11706013e53d8b92809b0014236804b80962a4c02784a48097) (ReplayFast.packedGroup 6 0x10d654684f8886703e42e443fb8ec218a2173c27705cd0d4e13c8352879f130c5a243c58986124a1dfc4bd1ac10c8e1918284875709fc55d4399a242007a1c2ced11dc50e06621801e820712fc0814097812e3dc2079c0f31ee103e607c8f70812302447b840ff81fe3dc2038c0711ee1040e2608f7080db01b47b8407580ea3dc2007c00f0205003600681028177003405d43599b6e34aa1a6c8f711d2238460488e6864326e44a6899d12ee1564163826a8513249c4cf88ef011626ba133c74114d23c1a120c38b081106264ee8511135a3cfc26d4113819e26e433b89e30cde19540c488850a260d3408941899c1623f44f1899d0ab2062479b89770e320cfc4d941899c161f9c3a087bd04c1055e21b83cf183904de04d851701b904862c089e681e3229445a8f7081b70f1412083be819f0624017806f07f61c3433d8cf50cde17a4067904b02ae099c01682fb14ba1c0c6bf83211ee22d4422b8f6701e20d6428f8039116216c409b812101b5099e01781890cee19bc037877900390626017870d0bd23c0c13b8b51098a130c7b881a3038a06243218bf681eb1b1c4e240cf8e1a17a425e80cf114a0eaa078c70d09864142017c2670bd200bc25e867b07f6033c1288e6f00de1c3467a8c890dda055c773828901ea410c07885b084cf17a401784bd0cf60fec0678f0304a31c3463f8c7b1ee100be33b866f00de3cfc1fd86ef005e09444ef895f138224c44cc88f90abe43ac4d442518cee384c32a866f0cee0fec037802f1e7e09441338fc912a6247c47384630e31099e32a83fb0cee19bc0378f3f005e099c1708251070a0e0443743859bd6374c49243818caa0fec33b866f00de3cfc017826705c21bcc477865507f619dc337806f1e7e00bc13382e10de6249c40e866f00de19dc79f865507f600bc1288bed05e3157c61142e192c6267447e891b126a0b6471742678cee01bc337802f034a099c28f41a58e06069437e42678cde19dc2f4867b07f6055c1b88f5b1ece2e4c0df8531162909464ab8929138623cc4c88deb0672022c4378def0fba0b1416c82cb22ca1c0c48789410316141c66684330a3d00be33b866f00de06cc0178fe683673d1403bcc33006b45043bc402f805e1bbc33b866f00de3cfc1fd865500ee277c4ec89e112be24c44cc8917130e157c31a8505006901de01786770cde01bc1fd870d0cf633d432a85e900ee055c1338f5b015209b402c825108ae10da0abc70d08aa1ac41cc903a80ef3c3401c81571c2606cc4b1893517260ce417a80b71b8e01da0d9cf3f1c263d343798fd712aa249c485897b0c6a00d624f886b0e7a1272017c6ef0cee19bc0378655005e00d470940f199ea03c4386897d0a8a19048858c04806b19dc0e580c30cde01bc79f83fb0a4633d408286550bd23ebc4378873103a1f7441b8035119627744f08963138a1b1c4ce8c3121c6437c27989ad1e261de44c58c5307ba0e6c24f8b110c2244242e2859f0b36062c3df87c100b628943da87d305c203b41c08ed8806b01bc5978bed0caa19dc1fd806f0cde3cfc7d78873106e21a43c7887110b221bc40e81cb0186148c67a81050bd210d44ec88c511b6257c1c289871ece00d437a894905e2385425b83bd0a6206ca1c2c55f0a0a127c5898c530b8a168c2d084410d4a0e143618237209111064f5805b0f6e0dec0768f5c886b157c32a867707f601bc3378f3f1f5e3c3486f84810cf619dc4608873106e19bc0378f3f07f61c342f48b130b26414418e8e7c805f3cfc4978935126624c4494892521be374c2af892706f200bc49143ab8b5e3dc2067c4bd0e1a115c1fc835480df3d14004c67b1f1e0fec3868cf50cee17a4004800f098a03d42a283190b562cf424186ed195601bc3b985d306d60492004c67b1f1e1c342f480091ee236bc22b900f01520162004c0090cf63e3c1fd870d19ea17a40788ee70dda14fc22686b11d2640ea004c67b1f1e33d42f4844108a6150c22a8641019e188460284350a3205e40048ab702b60eaa229c70d0b5616a429d844d9eb6083402c44418cf63e3c3868549063239143208f5b086b070c5fb4409822624d21fdcf45002633d407b870d0cf612f4737854908ae0fd61428b46877b3d6c3588aa8876316d478f4241848208621d3c11b19bd0db604e8f8286d31c3c5ad42cf994a0fd46ab864885070b3c141430d90862e32184c90105331bf487185e71866145c54f867d181a1012141c33f165109f6543828e84d72c9c5a1424d8ef21bfa125c14304cd09262a98233867e2dcc541888e845b200440187bb0f3e00f40ff859918ed07b625e8e6f09ca139c77a83fb0b1d06f64258a610cba37345b2863b04f215342208b5283631d0479f8f370a22447a0d2c3050ef104d6019801f1bd2028c2898511004a04d41958b0105fe1de40c88b92833f3174302419195960ec4758417b85ba102209ac03301f737a40518513026902fe8b781b1008609ca035c2f300d502d64a083a7127d01964bb893506de27ba025c7110ef500ce01983091926012c01983090026019405f8b93016a29fc1cb86e9173502fe02a81bd0c4218942f8841880cb012c019801300ca1abc2ec8b93016b0c240df83e31b8a02dc290877d1702356a032c04b00660c2400f8b930dfe37243bc404b80664504019916117e22e4c02586e900ca)) (q (ReplayFast.packedGroup 6 0x268a2ccce8b14fe06fc258851f0dd2034458143ed8f3e27e41f6410d8cb22eca06dc2df006218d40a9850d093e1ec44058837019630ac2d3807d15d9016e02d86010722275c4bb8f9513160c7c4d6849f09fa043431c891b0c6a2e4c31488fd02a600c416f85d521b61de400f89b90b4a036c2e18599139d175630083911316246c31a89ad09fa127c4eb869b18a217544e785e7180a101420681b50da518e6086839100b61a6c6f480251f9a12c66668a7f037e0bcc56586e9057608ac69a410d8722262c18f89ad0c02127c02d8f950d3626740868639003e26e427a84b1139d18e6086805b07223d1c0d287790612147a086c31f0722262c02d8f9513ae180448d8639003e04347a346399316246c31a89ad137216941238d0f106220d43d988590a5218e4027410d935a13f44bb86c70ef2166c18488fc80b718041c8869b073604347a6868913ae232c18f899d123626b4350869f0e66262c24f8635164a179c60286c71e7e278c551840d166e2014418886f084a2c4c2e2881d0062167c686805a8e670e440868b251e8d1a260868391060a34e47a3869b096104361c8810d060a29a44c58d390e821a22398c5e719bd1a261c889e31ebe18044d6869b09b604d4258cc2f17250436258810c8cb718440bc8c1c821b1a6c5528689180a103430083911a721c0c5b78f3f13c613cc4eb88cb114e23744c5831f11fa246c4d68f5f0d421a7c24f8635006210944028809100e298441a88570cb604343ba89b90b26325c2cf879f0e320cec2a68bdd0a811a261c888fd0e620e44344891a8e630e444c54689955a18041c8869b00621a244e789d7063e24d424f850d0bca0bec79f89e30e56187c2068425100a3ccc6e6472b8dd217cc2f880971c511a261c889cf172628e418f8aad0c020e4446e89e3032a1d644eb88cb114e26b4350869f16661a245ac4717850a197236fc08b19fd1b4e2128a3303b91aee3bc86fc8c030e444ee45958e82297479843919e1a1a747d5425b8ee61bfa11ec3890479077e41f8a410fda180206dc59513ba127c48d86a10d3e237445388cb018600c42fd89770ece0bbc06d89351666065416c8845108e20dc3e881df0d76096c08640db84ee1eb406d839102d515462a98df10b2e27c4439410d8a1a165408685508d5f1444682469392d6154c4ba468d8d1a2b7c2c5827705d215ec62f468d998214442418a8918a11a262b18565093e211441f883710aa196c3c090d90ee916062c08f428d0f3c64660874281d31c1c3b280e88cfb196460f467180fa0cc40d7465f8d4e192a237c2f31b8a0f8c50786ff037e1de4131819100d6179c2a4841086bf1a746c340db86be036c15242ad98d61e42100c2a908de0ab2000c08d0002080232ec7111e2a004a111c0a904461b62324cc1d0c2218340bc86c90c4106be13b81ae88df1ba423786d089ff17b427f432f8e220cba321c9350907278c4bb89cf09062772296c7451391128e25189dc8a4f278c4e78eaf1372133e2ac88408947278c4bb89cf129a246c23584a31119120e244891a88d7199485543c38eb63b747f540718dda224404780711d46361213dc27b14a90c5e45c889711aa249c0458333196e1f643f0878f0f46292c7ae8317099a133c292852703f207f4296426588d609920e1c4050c86015402881c309060f0c1e58c1c8c87303c202464185b23442319c8f10116263a317cf0d098a384c5f38bef0cca37ac379886f184e242a113ccd115e6089c62240bd8bde09fc1b4870f1a12040c5e78211017a40f47ad8ef9158118a617a82208c4f260448389651bbe248a30dcd9f0e3917ae23d80628bc3145c37e448d8e2a1782243c48d090e150207cc0f9064917862f585e08c0f0ba4005460585de29ba2f5c6f306dd17864d2865d134509161c783911eb5060613b905682730d2413c89f505c60e2453782bb001e0c9412281811b4e1e92007c00f02720032007cfcb0272003a2edce1d0575174e2c288a3188915b62b685c9819e163c759860e8b8f0ebc29d8dc9050209dc012806a8b630c1438145af8ee2171a214c18b085116ae37e83ff10561b4c21f45a987fe32bc6898e4e8b37169c2ccc2af1069163e2f7825086db144c1ff843b087e105413842a1a02e1c620b6c07d04fa062c55340df8a220a840d5860b1c9e13b204ec2e9110a09dc6f4851717fa02741b68cf30072037c1188cf1164602dc02283b902da1d9479e413f85d209dc15d8a29027e39022bdc2e904ee07142bd458184ee283c37685f1012d15ee15d8a290af304fc05d456f8a060aba2aec5171ba9152638682511b5e115c0138c728a8b05e40d6453b870a2f4a29ccee317a50abe16f80310bce1e241578c11153502b605680810a6f133c70680c684e30ffc6098271150a185402187168a6317847c58d7f09ff17ac04b44f98a3a2922262c4c512a9060e383906321860104228818289a72e440d181028053071401444c58de6258a261c4031b7d13061f38ce8896b17c42f98fbc894b33d41ed44939bd61e748244491812e13aa1a8c6590d3a0d42240c1030dd9118e65484cc88b71d6c75240219d1a00820bfc39b02fd055e08181568537004414d431b8d4e0c6a229c74718c9113608189e686ab12f41aa439d85aa0e72133c2670ebd0486081812088471bac211402d865600b2220c2d715c5) (ReplayFast.packedGroup 6 0xaac121803c8237267406f90e111fa000c439883710de209440e811b135a13ec0de85e521e2278c41c89c51e7e1694789911707ba0fb20decb931512436c28c874102021de208dc9ad1e02179c2ea801f01be000c437881d22461bfc789877907ba2d0481f869508e6041e0148b9281bf037c51f8107003e000c43781bd0baa207408d8eed1e25041e06f8a3f037a2c043a08101020d06f628885190313146c397410793ae27744f186591372037c580800310d2237445388cb00b620e43bc84b9098a16945a440df826a016c4eb800310e221344ee89cf14360bfc43487a310de2d5c37f874101be278c3b281018202090a06fca3f13ba195c38a80df13162b740c4899c81bf28fc17f86ff135a26e446e88a711961cb428c80f50b4a1de456b91171a8a1312001c1dd020e267400185111a0a28fc0de89e312ee277406f89d71e2e273c32b81dd1f8e09e402d891b074a18b442a829d1b9907760de89e313ae2774083899d000624d47f58fdf12ed06f6083899d210e000a06fc107133a000c2888cb5020e2674001851113ae27744f180df126a3fac52f897681bf275c4ee89e30cb2041c4ce80030a22016c37882ab131634144bb8f17147e246c31a8b0d0bce1c0c2ef885710be0f6c54482c511fa1f2c3c680df129a00c44468ab703ba13141fc8401036a1a547b98ff3012d000e083899d138a090c79f825711fa000c01e81bd0236262c4ee891b0c6a127c018850d00b6275c4f1865915e2215c4038425081a109c1ee899d0bce2dbc55b8b41207e30040d191630206124208dc2ff0dfe1de408d8730837b041c4ce824304ae000c4eb89dd13c6196479f89c5126a3da46f5871917662f742a68839097a179c5b78b310dda108c275403d945e22143bc82fb060a00dc1b6400384ae23f44eb89dd020e090c4f186591e7e27144ce88dd114e016c4e787b916ca26e42a685650ac612f409a891b0c5a06f44c5851309ca0f742fe883d107e212442a8a171436325436086bf17321e6c01e849912ee1f5c4098449000607fc1898dd71ed106f631684bd0cb207a4578885710aa2d5c59985fd126a0f7417d90390379095e02d89dd020e090c4f189d70cb2095c48d82bd131618d418f8307060225dc65f8934863f041c110899c857b041c121899d145e2a943bc4257820e37a44ce4243933a275c02d8b2504ae03146f48025135a1bdc4a682f309622b2c12189ec84af3e544bb89c513ba246c7e68629006e095c37384bf020615ec0e289351cfa336c1b689ce84af18a447e897703d2262c2898ee11512273c66d893483d325dc31a8a8f0257036c42e412981b61fea083c9d702520af40f48101164a3e52080c4c9138a091c4eb89dd00b60c7c4e7810113162714282849f0992091c4dc88dd114e232c4d685a5164a343c4bb8833106220d440e88250f66216426584cd0a5214ac1ee83e5088a041c5a0865515e21b0c20e8257025613c22abc4cb08bf0f745a0410193ba13244e2824702022c9402683df938a091c2d28f90863f27146c9898b018a246c08089351666336c4228977149613e461188fc8203031414585e521c204020f4c9c513ba07a44f142bd825227144eb89dd003e17540f4cf3f1b3904a609485d500d2278a0ebc07311f905c628586de80d326e43f7817105fa131459287ef135a262c4bb876513ba1bfc03982c5172623f446e88a71196436c6c5893512360ccc41080691b56097c31a8f930ab6155c1ef87df031a3e8a0b8c9ad0eca1324105858b00e623f488b808b21b624d2094c12902ab3c5c3a085ca8253275c4ee86590e2a132438c85591372004c7e390f11ed1016e1c889ad0dee01241c8894d00b6030e177825a80b701241c8894d00b61c544eb86010d3625dc78b80c3126a372454488fd09e6144428c899d13160094258891b0c6a1a341578871166e3f1c2ac81e8818725dc4a687151fd60cfc43788710186106c58a84830e46170c2aa88fc818725dc4d6898b018614443148e8b11fa120c2b7891a8187262c3a58015185e372448d82af11f9016e1c880490d36278c0398765210e1fbc0128b2500b6253486d84b115be179c60284050cb60714334405b87222e52024c391135a1a6c02d81710e2a01245c98b15037e0e146df8625082a0912024c1710186012418f40c387223d7a024c3910c02016c0b881d7123618e44eb87590e2a1a6c350869f0d12232c46e897701ea25fc4ce8f1b10de21a44398b5f16ae207441287a3106e0f74266807d0252004c1f6859f00921f0c01484950b8a042c0aa80c305c209dc2bd8a89204a10bc602402985de39644168413048a3b8c7ee82bb057a00a47ad43ed85de16fc24a8e59105a1034209824509e23b8c5fc41298eb22d7c46e88cb0d3e1a8420d89b90b4a1a5c71a845f0a56170422386b900ce041c09483ec8d131c542898b1c8c730e4488b41d783ae2e4a2e1c5c317ed075e1cd81710e2a016c1c88779145e1bf486d851d21a105c61c885d51726016c300831f13c616940628a391c1625dc7ca88fd02e226741238cfd14c505c61c88a3912ee016c062891b1c1623f416f860104be00dc7ca831f13ae22141748c5106da05c45998195147a211c26287d10f1a1c2c13f81d710da0e840da833106ea2d322eac01f13c5170e2898ee107fe040c0bc8ab68b4f25ec4d5898d16c2))) (q (q (ReplayFast.packedGroup 6 0x26e209ec3dd0d6e000c00689cf0142278c089877312ee24d419f891b05aa04f44ce8ce7135904f635b8003001a10244e741138226144437e411380ea3fdc00689cf022625dc5c989ad1316267447e850b0d6e000c2f4891b21b6101415789350cb6207c1ee8ce882271f9c7e640a18eca0992006c6b7000601d44c5891b001a278c3b280e905a6044c2628977126a06545f087df0f122a6c0eb400d8d6e003478b86650bf201d44c5891b0c6a00e4050851b17ea0c1c757874b198a01f46828439061a24d2050c0750d6e003478b87150bf2028456f86871725028635b800d1e2e0bec4d68075131623f4281891b006218d433285f9000617bc35781bd133a2e4c13b857b00e22e8444889190e1a1f24402807d145226e46158d29036a156435e881d03b221bc0c58af50e41003603a86b7131619942fc8003001a02844ce89ad0b7a15644dc870d0bde04f41708b9300e30ba413b857b00e104f635b85f90e2a01d44c5891b0c6a199400680a1133a26b42de85591372000c2f7870d1d5e13145f889770906128c19a8d79126a067c34d818b15e63a547c140a18a22003426286b70e2a17e4050848309462a2449a40a18a220034262891b1a0a32ec5fa893514ce227a006c0750d6e262c332800302ca17bc4d6813d001a1acc050400d80061c3c38a85f92166058413c800d01e222d4020803f04221a6408d41618a221c542fc8003126a120c3b98cbb17ea1c044a6819710de1c6c38c83310a9a13b42728c6b0eda040a050c0750d6e262c00185ef0d623d6c4d680a1027b267400986450b79028634d81650d6e000c38780751316246c31a86650a22028449a82791a0a03c44bb821104be34c419881010705028628887150bf2000c03a84830ee632ec5fa838d02c21c044a680a1032e04f44378fe90e32040c769416580ea262c48d86350e2a17e40b2899d0026149a0b2c6b7000601d438a85f9027605940018211020601d438785ef059e2d6c35881c91e9e188a0b2c075000617e409d8ca50e1e1b742f786b10ca23d6c6ab84770d3208bc25f8b3f126a120c3b98161110104ee38785f9041e1acc36e400d84f203c45bd8165027600320b2c27901e208443d0876c82271c1c0f540758a32044c03a86fc8227043c28c8cb502262e4c65d84828227146408940758a3201d4089c951126901d63b98977021e000c2f78519196a278c03a8e0b022623f45a08a850c1e0f744ce818b08821f845258ce9135901d628c8cb513c61dcc4bb833f0e060b1448d810f13ba097c3a080030bde253403a84c506fa220c5968e9080eb043c00185ef0a3232d44f1891b129a0b241458cab0e821dcc4bb84830bf21c0c1c5830b133a004c4dc83210ab2062c44e860f0c2201f41b98cf507e61f340b283f5085a01d406e411b8c961944245845882030c9c1ca83931eb5039e02a80510b6501a6034854d107212f46444069867e0b1c0b6889c8007000c437881d01be24d4073801f137201a44c587ef138a090c0808ceb0e82046a034c0e7000621c442c89dd00b6063c48d863500d227145928a8e831f039c0e080e7003e01a47ca810080d3039c00f806903fd039e06f8935000621c442c886f103a275c4ee805b13c6196407389ad032626740e780150bce063c06c8977067e2334381851b11fa0b5c762418f8bce106c4d68935123610140c7865b17e20f7467488fc839f039c4c5812d032626b406f893513c6000c4378977067e155447e86f70e45064e07380df126a000c43787dd0a22064c4c580a313c6144452f8977067e246c24182d50b51064e073851114be27744eb800301ce14444f1865910e2216402d818f0146246a0c7c9dd0c6a0772096c7731955039e4eb89dd13c6196406f8935000621cc41b8871109a2164437881d00b6271479f80e71316127c361812d133a03d4589899d138a237446589ad1e26169471a80130f0a131411b8239092504b6073805b000621c442c89d713ba278c32c898b03d218d448d89c51e7e127c36182531bd200945838b9281cf039c48d893901ce246c06f8935000621bc40e80f521be0982073c0df126a275c4ee800310de20745ab8b33139e00d407a899d138a278c07389770ef230f408dcc3311f9039e8a08260806b28bc01a803c81bf000c439883710d21e8c438884d10b221bc3d78b5711ba229c46589d713ba016c06f891b0236273c32b8a1b1b0e18b407389e303ba369445e82fb0316063c0c9845d097613140fd81bd138a3cfc0f486c10d7e262c0e881cf093204b4264880f045a0f22096c9c513c6237445388cb133a03d402e870309e6147409688fc837b1abc68285191d5d039e4eb811b139e2774001886f16ae039c0de898b15ba07fe843899c837b1fbc073c8a70076131402d89d7000621c442689dd0236273c50d81f9003e26e46c384471196110c46e81fd01ce21a43d189c50486153c2d2852a8237037c48d800310e221644eb89dd00b6046c4c5863503fe06f44e285e5151d06f60de805b13ae000c438885901be246c08d898b03fe007c03441ff93ba18d44f1865903ba43c40f4c1e913b906f64ee80df1236046c4c58635000621c442c89d700b626740de89e30cb2077435781e9938a3cfc57841dd93ba25dc79b8b0c837b2674378824309a629ac28887650afe24dc14f87008237438408d84c90a26) (ReplayFast.packedGroup 6 0x1f3c3c48a610f6220dc3fc8b93199225dc8028153067e27bc03a8bbf18b60e7c43686610cc602bc11c87948163032c001800513c6275c48d812111fa0b64145898b006200344e289ad11ba229c46580b110ea20342f386831682101461483dd07f206d40bc818b084206b40ea8217045609cc59a87410ee23d845df8977024e27bc12a8dfa8163032c001800513c6246c09088fd131600344e289ad11ba232c3cc87e30f1a2e4c6648977200a036c16c8153073e0cfc4368239051600c427e85e71682063c1ee81d30842289405840db900a1f8c0658003000a278c48d812111fa0b64145800d0bce2d042028c2907f205e40c5886702ae06b4512822b098a2cd41428b311ec21f3432e8bdd072a169441c878a8197246c09088fd05b20a2c4c58031001a27144d684fd01b604ac4f1800517e619dc4ee89771f2a06340a9880d0f321f443c680cb15360a3460b412b81b617a448d812111fa0b64145898b006205b432a818d100a20343ed87d10256277431a818f880a183c0da8db4831b048447e800d138a262c4d684fd123606344ee8635093e117c615418d8bd2063a0b6c71501b617a4145891b1316048447e800d135a05b4405818d0cde063e6168c8710ce1004353868f0ac106364e284fd13ba3cfc31a849f09b630ac067845e82db1c5406d85e9051626b44c5800d138a246c42e87e10256277479f863509b62bc438680cf0d363202095c0db0bd2246c09088fd05b20a2c3378c2d190e062c43383f908022894262870f023612f41b48fcc81b7246c09088fd05b2262c01889ad001a273c55c819501b604ac0b687cf03b606d42c2416d931626b448d800d024223f44e78ab9032a036c095816d0062271427e880b084a12540c68655135a1bdc4a685ef0d4e33242b086d90106088c0b480430d1d06364c5891b1572048447e89ad001a273c0ca80db0256246c0ca812111fa0b644c580310b0a06d40ed87c9107e2c6a0b6c40d0ac104ae4f182d90062271427e89dd1e7e127c3328d7309b61314095880b084e10941ee840d0bde222438b412b8cca065442285fe809f262c4e2891b12ee04ac02740db938a00145f989dd12ee2a6c2fd87cf192e036a058c33f00ea2f6405780b1070d04860908b9282cb27144ce80f50ef20a642c34147933a26b44c589c513ba000c59289e301ea161c2f48aa310622c4c2d2813d80261c3406790e4824300343148121027a051c0a7c7710e51051e4ce89ad131627144ee80030bde2c944f180f50b0e2a8c4188b130b4a004c2b6413d82421d043944121801a0484089c1132009048600689c5131618a44bb812113ba127c00182f5135a13f448d813d13c61c1c10289cf028e1534123801302ca19547fd8407029d05964e78635133a27a442b8855002a2e8449a414f8e0e26744c5891b0e6e060c19890a51269051e31489770242000c48d800d138a262c4d682f5027a278c38385ef13ba127c31a899d139e3abc27a8b7f1372207c411801310b220243f184c5009e0fec20f8be10caa1a6c20689350c962bf4636902d04ee378c11388911f32058a09ec71504990486006800513c603d43038935067e0484437871c824324d44c5800d103a005478985e707ba196c2024113800a3e52071c67919ea3a640498f9e81bb131419c8ae08193097c31a89c50a1a278c07a87690cca166c4e740ad9a5619c46944091965624d203ac15305be0322006c00d13ba087c00689dd0ede1bf448d80751316146c47e8031135a13cc4ce800d13ba00144f188dd114e232c053893515be022c16c85e7080a038c32d8823103a0f743cc87e310de02b429b80b1129a33240e28977086e0cfc0a78441078e062c0c68c290ace1954390400d80ea262c48d86b7000600344e785e90142278c089877312ee024427985110a361bec2e685d7133a23f4157881f01c60374701860d07ba3d94265855913721c341a0854081c726b449a840519d20f7432d409182261dcc4bb86b7000600344e780a113c617a403a898b123618d4048801101c624d4090813d0caa19e413a865b14ae32fa09ec0e301221adc001800d139e17a403a860f02f21012090c6b7000600340718935139e090438140e381221adc001800d139e17a406e8e528123254404840dd82261dcc4bb87410d6e000c00689cf0142278c03a898b1236195467a806f0bbe1bc44dc88fd133a142c2ac82af1b2d024648d81130ee625dc12f87410d6e000c00689cf0142278c2f48075131618d449a833f0122195467a867b024210dc60e8ba507961a6c457409182261dcc4bb891b126a0b5412f86b7000600344e780a113c617a409e816502da03740c789b90026024406040dd8d6e000c00689cf0bd20284089891b0ee625dc12f893505aa04f40b6870f00ea278c19f87410072037403e8ae081231c3c009856b1ff6024206ec33f05aa097c3a0839d16860dd443a878d0746051c07180dd05ea193c74e860e82db278c3b98977126a0cfc3a0816d0c1d063e2a68559133a040c1fc809109cd05b60c58e911b920df20b2c00d1682273a09ec6b7000600344e780a113c6044c3b98977126a0cfc48d82d50bd201d44c588fd027a184c0c582071c0e1f2209ec8fd0d6e000c00689cf0142278c089877312ee24d419f874100ea262c09e816102060fe41fa4161933a004c045850b06b2)) (q (ReplayFast.packedGroup 6 0x350433c9046814b0134080804f001a02941ea86f31e1628845f689ab124e2694477808b1b1d048600684c51c263c34510837b0de6249c48583c3134902965c98101009a013c2f4812100261c3401785c906d6183c5a080a50682219c0d08fb907fa2bec5ce80450a7e14cc21586b3024a2c740ad83bc82430404027800d024213147098f0d14420dec3798bed124e267c48585590739048602785e91726013408083d51e6e00341b4827f0e1e2ce40328c1d0caa33d41f980f307560ef41ca832906621bcc5f689ab124e3b2c47740658bd2183c032860c823717a40678e530209040602780c981922e4a075c4ad07fa10fa064d0db160a2a22032c86707fa0fcc08d404f801a013c03287ef164a044c0268a45165e2fb42a78be8816717a4883867710ce18342fb86508113282c493406983de1bcc87f8a2080cb013c0068ab50732004c2628f0d14420dec3798b931c16431a027c5e70d5602cc1b382870d5602cc02090e1006e013c1f9860d00ca0d842184065a1c200dc3928cab0861013e35581a301660d9c04981af1725003648d800d138a013c032806913ba000c2f480db133a03ac3078101044a1d9c04490e10076305447e84c5048e0c52044c91b00d22774027806500060404112876712ee097c3a085e901d6183c0c5860d07e60ff400680db126a0bac04484c506663a441be8e0b01910406032804f00d2000c2f480eb0c1e062c30683f307fa003406d891b13c63cfc07a8101126a219c0d988fd05b2326c26280130e1e046a080c04f21c20402082c70d06821bb2080c00d009e0194034800301b626744e288fd0a1217a4075860d07e60ff430781ab008a068c04989e301ea3cfc1ee84cb103a21bc38e8331035e3f32075c00d009e0194034800301b626744ee89c50caa19dc067807713c63cfc07a88fd161214244378873135a169440e8825106e0bc47899117126a0f7486d83ed0ef1036e2f480350cee2a12034c06500d2001c49a406980d225dc058ccc91f9901a600289e300ca013c00689c5067e01a407a8b7310de155402688fc80d300144f189c50eba02c4034894c816322142898e8f0b55022616a82d912ee13e447e4081832a0b5413540659236273c0408935001a27140448977016200144f1806501ea08ca032c081126a02244bb80b1000a278c19f800d200a246c16a804f139e06542898885145e036c1b7806510de2d5c3ee86031c020a5c1ee894d00fa3a3c36740db801a02240588005200a278c4bb8081126a273c48d858501b612f40818839038a0a0c4a640db809e02c42b084130bde00340448005200a278c0408935123625dc16a89cf032a032c2628c9b1726163c41c40cb8e1e0a1437640b1809e000c2f780b10e0e032c44280db0dda2e4c7e882b111a5036e06580b1000617bc044800d1f2a27744bb804f010224d44e789c512361bac0818b931c16071447e903b01b613141998e0f17c1036e3838211017a27f408040cb81120034040891b009e0134064cf9513ba25dc49a89c511fa0f7c00984c5066615543fb8c168163022404086428113013c48d89cf010224d400680891a3613e455289dd13c63cfc07a862d0cca0a82044c91b139e020449a8195009e00344e288fd05b20224002894b13c638244ce40899236020449a88fd05b2273c0ca800d000602245f9838101d5022600189dd1236020449a82d9139e013c00689e31e7e227c26280890a26221451783ad076e2eb408180030e1e17bc027800d163a1dac376841305090226332862d15aa2672040c9cf009e00344e2891b11ba229c46590e111fa01d44d680b10a02179417d8a2d13c63cfc44289dd000619944ce80f50c5a17bc38c886f10e2207442c84cd1e2601f40448081204a05cc6ee88a90c421a6c64a40b1809e43840068fcd05d2181c86d888500061de42f7870700e101d613b8c4b0da1013e03a893512360034090804f01622ae417d800b0056147c0a3874114e900ae17d800b000617bc4e2898b13ba127c4e789ad17e6278c79f866509b612f438686ed00561b4422b80c9089e40e45a940c98e1a15342b9886b0d36226a058c2fb000e179c38180030196147a027c075126a048447e800d1316246c4bb80b1009e001c2f389dd00060324065c6f10949013e00680b1200a278c4bb8075126a048447e898b138a246c4e78ab90196029c4ee85fb0cca325c02740cb938a267407a80a70b0d02c64bb8075126a048447e800d138a262c48d80050076277400187070162273c2fd85a501962e4c2f780708197262c48d89c513ba25dc4e785fb0b261c1c31a8c970aea013c2a08655194a060a058c005000601d449a803b0bd219dc05786f107b502be0028357000501d648d898b024223f4018800d138a26b427e828b05b201d44ce8adf011602bc4bb815308c6091c07a801306ae007a057cb250b5e3cfc0a340759236048447e82d9131600344d680cb0006275c00289e3015e273c55c848d032a416c42387e3068e01d2057c0cb0006001409088fd131600344d680db01621954348810500eb17444f1891b05b200c44e284fd11ba229c4658977200a054c19f89ef10de21cc43a87af106e1e3403a8c5b073e21b4057823904b21e7c3c984ef0935036e0658003000a278c4eb891b024223f416c898b006200344e289ad09fa237445388cb0f92) (ReplayFast.packedGroup 6 0x25cc6f58bbd0caa25c45a0860f0e1a062c7dc828f1eca0b14891415b8ede1bfc35682c515b223a2021c043008f0064510404394c21c5402189b716561d1c59740438fb60ce43b9804717e2096c162830505de28940c581090086179c55b8cab02432874008848482130ce41488a25051622546108ffc81db1d147da404394c2264c69580430a59011e3b987db17e20ce43198a790521010e3ed8a410516010c4a182ef1a86260403189110072326447a851b05da268c03e84f71a51010e6f688f5060e346c8bd8039122233141648bb880331e9c5308a1106f6362432a904903ee006402385f900861232046c70309ce0b145dc404386f61d241cd87150bde1a9c2c285610c9a125c1e9868f2202010c2638467047e1b540b4876f03ca26dc442841880cf1c342f7865e808f006435b8a611b121e9c1bd8a990212284423286550e9208740c787db008e28dc512879b0316213c336863718521232023c01914c2284432a8d8907360a2c16282d5008e019c484822107a9019e5308d891422195400c804705ae0b1c162808d00ce088449e4067a1be08840338992811b23944768e8b0de63162023c2d7058e298438a84c91a4e011c04688e511e61dbc6c5408da2f626ec45b8e0b00cf141c6178b410796301a023c2d507360a2c1ea86ad121d00665308d890f4e0dec54c8109142211948248749043a063c3ed83390032005c033879b0f261f1c3eb87b5011a3c344288047051e0b5416b86f312163efc5c988ef0a363a2a023c17503323624084837b0e923c347f58c09197a1fcc02386a510ee03b42928ad0811b29845088d8908ca1e9c1bd8a9902121d2410e818f06721f6c8248019002e1e5c3d4879b0f8e019c32a839b0e2a0a2c18984c9011a0b5c512818b02ea056c0e58be10242311c5f3415b83321994786401985220a5416a801902ea3c343cd885102b5063e46e86f311a9063603e82950316183c30a86e10bd23f6204ad0e922f62fc43a08f0d0cca3dfa048c5ef0b8d002e0058b92807b0fc46ea84e88017003400581bb0016003409a803d0e1a0034179800b002630c42f784b7037e0f8c29d86ff0bae3f4420583cf1f32148428f403d801600344ee82f3139e15342ba8e6f0ad618a474689e3138a1bfc4c580250ef209a40fa818b16b1002e2a6800b007a06344f18ef3001a0bcc6c58e8b0bae024400185e9019e337c30684dd031d024604a8963001a362c3a082f313c6332400389350122326c0c9886f0316088440e8ca11e25064e47e800d051605348684095801a0bcc009827f097a18a42988b4711fa24d40a6800280df03fc196403d807a3c0c2f3800d012a3e3c72b81a7000601bc307409592ee00342f3915113c6025449a833f001615344e290050326065c0cf899d1862233486b827d0a3a063c0c58a1d0d922adc1e588ae833f39bc2bb8a1e832f025400685e722a2278c37e90e321ae26744148e6e8327271404a800d0bce45444f187790006069437f90e3019e08a486b85131339025600685e722a2025458080070ef100f62f3803d012a0634779800d047602c41d38267028d02562f38f8f0ae206ac30780cf0d22025201ec03d01623c0a01ec193032e067c2ba8e6f1de600f40068305004a2f220cfc935032623f40cb800b0a9a2674045819f07023bca0cfc9e31de63cfc00980dc832f1bbc4f080d90019064e0c9800d1e05064e0c98de91de5064e779830317e2450437f91610e82051a04ac0031de5002e0058935012a0b140c980cf0dde278400185e70dfe4584364897714fe0b1c4a64193801624d404a82c50a9a179c30781a713fe3e3c73789e31de6063e30680130dfe0f743a0809110de20747894095801a246c16d89e080170b1437789e1001a1bfc51f85d70016179c66f8095000600b43bc418d8bce45440068ef2830709dc17183bf140105ce13b8f2682db183481f869482b71f1c0cc412b90721c744f141238682048c08f897d08ae01ea048c09112c5049e118811f008904962f4870d0c1e3acc25e81079fa22e4a071c4bd0dda05f468e8c9d0d7503260648065a1520bec381851d00ca00a407186b11726091444940e38bde0bec381861f085610bc08340938dea02d2032c00d0052179417d914100ea297401b80650126164c37a80b50af6224c7a98919048a0ea48698a29082a0a946e58d911c62150a049c00d07223cfc049887b1c222984797834b0e31024e006873f17260dd44494065801a00a48a08e551e5e3cfc4db8e1117da1c64437881d099a01f45c9857b204900a605280e3009e01945c9807505f623240d58093168200a4239869481c7013c032804d014a00340718013025a131479f8e131e1a1bcc5f68927121623bc4d2833905b2022c3c340e397da013c032804d014a04b472a800d01c638443798f0b134a196414440e3809e1d046558f3e80cb01940278e1280cb029407185e9001a0194009802f228213143078b4103160f743798b9317da249c48588ef0fce0ce416c87731c12406a032c0a501c60192080c7451e19038e17d8d7f00ea1c0c08087cd082610ac0718b40820301d417d88c9035643c43818093168200a42178c130d623012049c2fb1afe0ff41f98e99008a024c0d74065814a00348a08b930fce0bbc3b98e5500ca13143798bed124e242c4778641133d01963878a6f00ca)))) (q (q (q (ReplayFast.packedGroup 6 0xed41a08094801b17bc33b860d0c4610ac202400b8e9e000e00580030a320052001c00b001a00ac02380630ede000c49a8189147d000e005800d119a000c2c488fc8007002c031877312ee011c00189e3067e00ac4d68741133a262c04582d702c2258c6f78ce7015f195422f406387660032001c00b0eca00141128002808f0034466800d00563abc4ce800b1a76278c02389dd0ede45ec58081bb11fa24d4031894d059625dc4d6833f19cd011e005800d0d6e000c0488b928057002c28880148013002c288802b139e011c00480ae808f0034005856b008e144462380af944e000a023c19d034e1132015c00b216612f42b58511001a17e409a8ca506321c343aa8c7102763d6a005c00b002b30c4006400b801a002c28b89ad11fa00ac49a8047001a2334006800306e2002c2898517002a00944f68b9280570054006800b0a26145c01282ff0656000c1b889ed1f990056006800b0a2602c400185ef005624d41d3801480570034182800b0a26145c012828b00560c740bd402b8056002c05880030bde0034534874113ba0c1469c8513131626b40578b410c1e0fe40f08e7c815f195406784da8057002c00683050a26145c0128acb17250056105802a80172714006899d001614740628015219e24d4016c0a70ef22c0200ac00b001a458400689ad000614ec88b400b802a002c0a7800d028e1d045344015801600340e08025001a002c4ce89e3002a02e48b08935000600b4398401593c6262c4e2800d139e005466a89dc802b0c143b8826f14a22c040fa8179017d002e28f800b025620cc40e800d126a0bfc089899d09e6271406f80a701da059412384cb21c61634757400b822625dc00a883310de002c4f180f51685002e4d68113131626744e2800d000a2774001849f0bde38d44dc800b118215245c940159316267427989c5001a207400a80b913c600140578003002619dc1238556825724d409580df84ee00340538bd301bd04ae49a81131316271428f89ad01da26e41238d0f014e3c32076c113001a002c00980a701be059446085ef0e0e12dc37686d108ae31c414d40b9817203b427989c50e2a267407a812b129a06344bb833f16e60b1c437827d0bce2074624418d8162051a095c715017203b41798d8b02561de42f385071b8a30bc1f181759fa2053636483cb16e904ae664814681db271438a85130a3a267407a89ad11fa43ac867826112c6206440e80130f4621bc4dc85a50a5625fc095911701ca0cc46648ec10e1e3d7a05cc741076502367a280018086023400c800114c20ce438a89cf01720f346f5812b0cca087c4ee4043811a00045308339008600344dc899d1a561d0446687048087023400c8001148213cc4dc899d008615644e28c23099623f428e8eae811b006400087db14c20ce40068135011a30c44ce814d0b0a03b40dc8340829b267400689cf13ba19946f58f190a32146c04889ad1d5e4372076c00d026a1c341b8800b03761a9c2b0894d090e37b475e88fd18e2216c28e845722150236000800b0fb60ce425e808d0173006400089cf14c21c5428880b913ba3cfc7da40b98a2e23f44d6800d008f053488b4019808e000400c80b9135a1f6c19c871501da14442898517004a23f488b800d0016053423740ed801a267407a851b01b2447205cc001008e003400580190fb6298419c871506261c8459586550e8202e44ce90e314d2447205cc7410a22144c25e818d03624014275826f080209ca023c01900020ce40234027804e092a023ca6114821c5400689b9008604ac78c91612009010e288851b133a156413040198fb6298437e87030e820b146f584291449000602180011fbe011a000c0010032174450a400194c200040768f0c8003298438a8f3f1bd6195419c871d00860064189800112da25cc4b78693177a04944b840958bd20942000ca6106721c5479f871d0a9a37ac32a8043012a28ec00089b1115a12f46b6858f1e69000638a8043006a2a940128f0d00860ce43ed85e714c21c5479f8deb0caa183c0c5828f058a1c0c14a8017006a1c742b283131476153423284c9031e1e9c5de834506761e0c3dd87ab00020b6416580b911863e6c237891281732d041fc85e71cfa13545c985e7037e1724486409594c237ac32a87db067226ec4df85e70c1e2d045de8aa503160fe44de88f3051e0b64165890f0a722502021c7db14c20ce438a828b0626010c04a80b917da05d40cb89bb0326179c4df8f3f177a37ac4de86550e1a2d04307818b1f720a547b291411411065e2af87471655064e3b88cc90dfe250418387f082eb02e404a8a6101da065c3b88a61017203b40cb85f9012a1f6c19c8715032617bc0ba874722ad065e38a8fd51e7e2caa0c9c7db008629842fc80b9012a056c3a381758dfe45841628895121d056e19c8715062637ac8ab86550d4e1c342e98b9c8173025414587730172056c4c9812d14d2179c3f381c282b702e404a87db14c20a2c2fc80ed132e2fc42f5812191da042416c8908817302543ed825b06720b14182830705de289414881090316022c47a85e7156e04b40904095808600643ed8a6114820ce438a828b062602e44b3815b01da25cc3b781690e0a0b1414888950116241404a88e882d3146428d896512d21304474415b92ce1f6c5308339062625bc2f3815b1e2e) (ReplayFast.packedGroup 6 0x7a42c98125026a029402e84c50e22004c25e806f01be2ccc41e8a03109221c41af90290e3101be17d872b167d01761898f1f0b4a04d4052862d00b60494332800103d21c542c986f31726225c4d082ef0c5e168c82c805d10aa2fb460f888520d9019600087150b2601bc0018f111e3e000417d81e90b26049409a805b00ca0294556906d20b2215460f8b2e80df029c00982fb0e1a17bc03386d1054a1bb4082819b02f201940504067866e36ba000c5a51726053c0018067098a0dec03787150ef207a42c98077014a0004092870d0c0e0c6c35385ef0b0a037c04181c51eb60d0442d86f30a9a26847c0823303ee0054788400180ee02940a7800300ce13141bd806f0e2a1de430380df010a000416a86290fea1bcc4d08c6111dd01de03787150ef20f8c0dd881b037e04d403b862102ea188a03bc5e70269019e03787150ef2004c02585d900de1c543bc814f0026019c5c98077097a1c445ad85930c5200dc0a386fb05d2042c0f6803f007a3ce40f280ff0965042e06f80a5000641b42f3810a828f004c5c9862900de1c543bc8067097a1c445ad8703029206140a3414984fe12f4388859301ba32cc566854b2086137c1ec8ce300f60ae431240dd8be203fa03bc0130e2209fc025859305e637a47469167004a01dc6a08e9a80ef12f42a5904308fe2ed2033c593140a19d4104806680df164c03b80dd024a16940a484c500261bf4289806e829303740928077029e2e4c001837b0b4a07a486d80df00021fd46c580a505aa1bcc1cf8d1f1342094c2dc823303b600bc78840dd8b4a01dc06e80a701bd037606e83b30516021437f85e1061503761d980a50c6e01dc0a790db01ba2ff437f86fd07aa144c06f85a5001241b4085814903ea31642f384af080a19541588e5f0cba13120a4cb2f0011042e0f48f11091a18c46ef40dda1b60ecc2d28085814a053c0f48013000613147e1837b0de62fb444b89a1124e3efc0cb85a30b42000416a80dd0c363e0443787f51b62042c04285bb03f607f440e817a814b243c0fa890a80ef053c0a484c5066a01dc0f48003014a1bfc1628db310ea1bcc5c9878d13420c2486d82f3034211c2052cf1f00061694052863700b607a409a86f31726436c86440a58b4a04940f581f5076205242628077029e07a400180a51e220dec19a86ff058a397c0ec88ef21c6242a052c0cf168230a437e80a50dfd052603b814f0b4a1c4400984bd029204942f790088293169400180130dfa1bfc1628f1f0d3a07ac0fa8c5902a61bd405a90db05e6249c485825f0b6d04964de81f5134901de2c9865500ee26fc32c8665137a26ec2f486ff0dfa183c30681f1014b17a42d2870d024a3ee47b280a50856052203bc655029e0ec432c866503ea26944d181f30bd21bfc307860d058a169426285e90e2a1c3409280031f723efc7b2807708a623ba0fac59d000507ce2c989a5134607c62d281ef802612f41918b4680df012c25e8711140a31e41bb867504123a5c191864d00de1dfc36d41eb839e26820f4c1e90e76000a0f4c7150e99079620a84a9087907860f8822b03e507760e886ef1369076e35386d680570bbc537838900563b020ecc66504be34ba0ebc5110e05075613f803b0e1617bc05e84810cfe07141088dce8383283c03541a985e60f8c6e28a0f035106b681f860d087e06b45648694835b183421f843b0cf2322a07cc6c502220092003c5e7008e06747e880071852219c00a87130382001c6148867035a08c411581d5072a03e20eacb351ec1074e2f38005075e29fc28381bf04fe123c1608357028907464cf81cf8de6000a0e5c6350cae173c59941c18bce3bec30741bd9bea13aa0a8cc7719220542043c1fb03f2021a0ddc2f31b89051e14081468373033c62341b58b0215ec08141b38d62194a0d8c7670615015602a86ed1bce40ea0d7c8ef12d22a5c4bd41a980d63a3401241a7833a3f420d2c5e7160e09b44f641a1898a0dec63e834c833f13b42748b872136040a0cec103038a02820ccc97b0c6a269a0c9c1b905b9063e77182b700f506362f3864881b7179c5428e4f01b639920a1c1a9147e0bfc52184e10401048e7a58f2881fb35dc275404b8e22012c008812309561c4407e804b097a152c1ec90088247012c25e87110bba115c2fa8c711cde08247ce82351a0d015e2468718809703f4025871120860a1402b8ce28097012c14284bd0e22050c0a0852f024631c2025c28501fa014c25e87110096050c1978ff90865048e38880fd0652338c2288fe9024601120c4c2cd122e42744a440f583462ada01ac0350051021e0c780f5010d01760c780f500b905ee07a818f07c105960c780f50f3d05860c78780829f25b48968968828f0afc2bc82ba82770d24511412b8da2058c153411186022a7c2ef80070b1a1de207ac8b90de6232a076c98d0a9e268203fca07072e093c03f40e384ee06fc75882e51d5a387425a82a681bf0de449440c58cca154205fc5350e3102e613f8bd28163195c0b840a18dce258204ac3850985018e17488d6808f28bc2e186c9105500ae088800e802b19bc64385ef0d4e2e7432684690ce5003633b91070e0e17bc00280a1002a02cc433800d13f6038c0528204802b17bc33b860d220e1c1c01d91030d51003633b91070e0e17bc05988670c9627ec359800d02f2)) (q (ReplayFast.packedGroup 6 0x2932014c4c9003601cc0098003009a3c342628fc300521fd4041c6f31442249c647890a809b132400d8073005a1c54460804316de0ecc5c98e8b0376175c2e6854080871dbc1d9402989921c545308043189d006e264802d0a32006c51380a30051006e00d8715099200b428c8083009a02440018f31014601b2048c715099200b428c8083009a000c23d810100db18bc001404d805a04b40168519014600b438a84c9021e1464041801303a21564026808f125e01b44b9408f8006021637989271346242c2448968810728fc064406d80063624437881d0fba01b4672844113460654485406d9e1a238455788f48037043c01640178036005c268402d805a020c03681eb0abe000c5c98cc90de61d1c26480151442249c4858d8919f608cc43788ef17ce20747058901031a3d3459d408383d6157c0018b93005a3324379874709923a2c6c584f3103600bc019805703a221bc4398597103a20dc5f380791616382c4bd406d9726181c01640538de604c2016c4c903d6157c001874717260054016806d0e2a014c3bc86fd120210d428f80291e1a02fc43988370de6061a029cb930e2a13240f580030e8e00b42af801500da0bbc38184f3010600a48a080530de6269c14486651345020e5c981eb002a0bbc38184f3010501b6001871505e61c0c0df86ff0ef2021456282c10dd20e1481d806d016e03441318f5a810b351426281bf06ea0914201903b114217bc434805b10ee1cfa016cb930e2a0214580802d1d620ea4071408589921c540648f4d002a07ac041cf0d00061d1c38a84c90abe1bcc2d3897b162620cc418881d14c2132c0578df080ef248c04588ea80e7179c09e406d8a3e3a2a033c85900b60fea02cc3e30376070202ace1300aa016402ecbef000501663b2801c80ab015402e8e1300b2019c001839917d213141458073210e0d5c65a84f306f61bcc5f689a512f60c5c47740679c260164033908700da01be5f2800280db01b400186f3131a01cc4bd862b134a25ec05888ee80db000c0398b9301221bcc29e405f80be241a033ce13000a3c3202ace1300b201cc00180050076376c17e90870caa015437a806680ab384c3b282fd01d200ec02e839b00b2000c2da800500de01dc036892f125a01546c588fe80ef421c5f5800280df001402d839b130a260c4c091690fd2241c17987010de62afa036ce1300b20bf4036807300062f946ed8655000605c40a5406d800a2ab41798d3a80d71c2c0b3834f0055019e4a3891d1286239449d81151279017602e8b9280cb03647ef81c280bb384c51087650fcd01663f78e1280ab1a7449589210ea21fa2029c01300820324317404180260bcc0198065037e1bfc40d8bd30bde02441b8806705361de40a0802714c900d6182819100d500be2f383af14fe141c0a68ee2804704b45aa85b10069005638a859300020054017805300aa169400985e716de016406f82fb14ba35fc381805d0052147c0118b410c2205b489e84790a8638b40368e2d078a37cc0c08051076a1042011c2fb0e06147c6bf8a5d00260104718802308ea0f2c74c804505ce1f32020c51f1afe0d042a185410dca23240d582f900820fdc716806d80da04ac1dc81e280bb2dbc2f380130e6244e4521913d0da20fdc2c88b5280b300bc2d2801300aa0054029871516de000c00085930dea02d41778059037606fc1f1840321750166001802f0b4a004c262808d10aa015400a812500a63c7c32c80a500521bcc8368c1f1341015602980550005014e2e88000805f000401782fb145600bc00a80010b2616940018c9700aa016402e80530dca1b441fc9039207e44941aa405380ba016417d87031afe050c3e28ba907b601bc26f84e1224a150c6a0875700a601440c081c9082101be17d8f9f055235dc3058d1680bb0bec37484ff1f3e3bbc1ad86090bc50166388827906922cfc27f8f9e80ab005402c402f8b4a000c01780550dea06ec05a4055800200bc182801522c204d43818003097a005438a859300ba2dbc2a0857309ba05b2017c02f098a000400a84bd0e22015202ec015000228ac2f3805980ba3c4202acb931e720bbc1c48b5b14de09fc7ee85f1209e2742017c0a50006037c00a81250002023442a86f3172626841778885145641b433e8f1e802b164c2d280030e1a005425e8055019e06e42f481ef1d66041a00ac0010b4a1c3400181e9002617bc262802f0ee2029c35385610b0a037c4518c45002a2794788815b08ae115443784190fba346c8b080a502421bcc56788ee805f00042d280130bde1c34001805900de00bc307860d1f723d940148095012501be2c9800303d2169400980590e2a019c317809300cb0f8c2c740599e3e164c00085a500261314001870d03d21c5417d80590da2046c788866500ca0cc41ae8e990e361144434878f00de151c2a180531f8a03940c08b97016901be2c980010b4a1c5402c86d102363c7c0018f110cca019474c84510bde041438686ed05f6004c89383eb1f721944047820d0dea2af405a40598bde004c3868067102236bc0678e230c1901562d2870d097a17bc3768f3303d200042d2870d00b212f402a87150c5e37a40d4809280ab17bc05391611296158466487ff00aa106202cc5a50b26004c50284bd04121c342f780cb08ae06cc02c902280bb3c7c33285a50002) (ReplayFast.packedGroup 6 0x47408b82a700f6188415b8ee90e4e0f04187403980363bc41ff85e7150a06dc656847f182500a61ff8ab70346006c68985e7150a399489e84eb224a32b404b40238bce006c62b851507fe344c55b8a850a8a30740be80231cca44f40de40238bce006c542861d0c41006e1ff8d130036008c014803909da036c7814039804600ae2898f028053008c0238f028047008c0238f4480471bac01882c50036179c31f83ff1a262adc01585451716219c25e81030dc6062c5428023006e00a4289850f0622091416180bb1df2014401c8677164100e63af8f050dde2f7c4988c9b12bd00a61ff8d130bce067c2768e4f0359008e3148f44803718fc1ff8d13156e00ac2a28bf717161bac2f38a8509ae008c00d802901363f3c67a814480531bac2f38a850c7e0ffc6898ab7005615145fb84d70046006c01884d900fa2e2c43381030dc600dc6fa8c6b087e047c19682710052421c685831080530b1432a8f451976000c7098f37098a37bc5f7402387fe1a44365809b0c31006e26b863f07fe00ac2f38a850046006c0148f028047135c03e863f07fe2adc01584bd0316179c5428023035a00dc06b8c93013633d401c402389ae00ac31f85e7150a3c0c011888500820c2c06b80d5019a04dc67a404189ae18fc1ff8d13156e00ac2a28bf7171612f408185e7150a1ad489e816d01ce37d407580d30af900e60c4875f1e0a1bbc4ec89b51382274c498810d15060a4a019cd7f012e00b2018c5e70bb60ffc6898ab70bce2a140df81c50a8a040c5a88c570a2a00dc016809f012e0fbc022402d81fa353a015c3ff01ea040a014c885036228ba00ec2771401006e535809b033d006600c840e802f00cc0168003002e1d24018801d005624844b78029003625942468905012621145258169144e3cc2019cb93018600b2018c003002e1d24510801b005a00c402640298992006c0148073005a000c00b87490e821c5437f86fd058a13cc28d8031009a0d8c7988033103645da019c5e90616101413f8b47038a055a018c017005a000c0778594805300b400180170e8a00a40778f0c805700b400b800301de3cc2014c029003a005c3a0801b005a000c26487050a360732014c029060e007400d800309920732014c01d005a000c00b874900361324798896512de241401482f50b0500a6356830a803b00b400180170e8229a40218f30802f00b400b851b1bf200a200bc04117ce006c00e801703a2132400984c50bde010409a8033000600c41c8848d005600e45ab85fd07ce261422d8964807321bc6d98a20802f010400e85ef091a00a400d802d0992368c437887110ea207442c878d007213cc8018d05002d00e600180410de6268c0018031003600e2019c003006200742f780410052006c2648aad147e00cc27981d100722f9a020c5e7003900e62ac82031b461994785401d803a00ae01490f10059005e2ac80310036005c4b2897300be2d8200bc01b006200a401680030ab228fc55680170b6a00ac4758985120e199412f82df173227a466b86a50d46133c1f484a1102a205c0b2816106fe0972015c55900620f9c01584cb0a1623da015c3e70ab2086c001401d803a00c4014801b17260ba40e789a712d2268c4bd802b0cca18ac1f381d11b4615644378b57103a30dc85384d080572e4c00e80310052006c016800309921c540098041098a00ac556848d0722116a015c03905d2018438680710a3600aa030c2770e1a01fc08281c519a100765c98029005a177c01482e904ee007438a801b099200c407c802d0b6a1c0c464806109e6175c0c5807703a201943e481cf134e25a455f88ef1536242a03bc2e91c0609dc0098105212e2dbc2a140658052290453080ac80bf23a42858964803b00740144031805203bc016402b82be02dc0704029803600b400184c90e2a00a45c9808f00ee1dbc6c5806503a21564048802b130223d480189110062022c16c8ccf02de1314411881d0f3221bc0638d89015618144b7402b812201940e8855900ee2e4c016876f1b16023c014801b099200ac437881d00be02044758ce502ed02065238b0b01022ffa015c1d10ab2006c00180571656362469584c506621c3c01581e6812301940e8855900ee2e4c016876f1b161adc0478029003616d4445892b1246238c47f83e70c62142c01884cb103e2074404886f1856015c6d18d2b08c219ac198847d102e058419e8343098a2484387802a80cb01dc5c9802d0ede362c04780290036132400986ff098a030c16280651f8612347bf886f16ae1f74048892b11fe248c049c3e70c6217f2048c4c90212446a03bc0290006132438a809100ee004c31740778052006c0488aad011e2e4c01681d10126261403b89810cca189c4d7877309e628d2049c1d10ab2024404780290036132404990030a16238c47082d11e19024e0e885590122023c014801b0126129c5b08be6812715644958b61125d024600d808f004a2e4c0148058811f2e4c016851b1d1600b45c98bfb0ede3c3428d8cbb0052023a032c70d0bde1a9c2c285611146311471d89e480532e4c01680c31b9200a4001805d00ca285416b814a80cb07442ac80030de62884477833f10f101362f380c300c900a65c9802d00061bcc02684c90bce004c00d8dc901863f0c0148a2709e6101449388ef1216196c0458c9907ba))) (q (q (ReplayFast.packedGroup 6 0x1c00084c506f62e4c1748277002223bc2bd803d074207742d287f30ff621dc41b8ad100b617bc3838481131a03b458c4011972600840e78041000a269c4b48037000e000426290e10f8a00444298877003a0d5c00f805b0b4a2b4200ec037039e01044b480211726004442a90e1000e1f147a6898d000a242c0cc897b05d2268c1f381de8023001448590e1033225ec00087c5134e097c0088aef0d36016c32a85ef0e0e0d5c325801d1bc600fc579827b025e33ba010c00105fe00ec0108b928077073c0228041147e25a401b8005134e1d84003851f0222011c02f803b03b9011e0018be30077230401d8b92808b01040018a3f09e600140e780370f8a1cb40a18193008a164c5f181350e1215d42f780f11b5e1b42022c02512d200dc4d38761000213140d7882f10ee2b445c9869b096101060e78037000e00042628e13002e01044bd898d12d200543e280a70eba0cd447789a70a1a06bc418883b14c21e342358c171346050c48540419c26005c0e78007131a28bc0538778807f0f8c37186e704ee43841808001040a224404c816313ee0f5c1098fb906ca2bca01ec3bf0077007c384801c80731bcc0184037800e07aa00cc5e71cfa04fc202400f8226001e02a8715002e001c0078f37043e259a003c007043e144405180030de600e4786890b0002131402a8a21000600dc00c8926807314444a8403794423c3401b8001098a0154001837b066a1bcc48581d9134500de51080032142000402a80030e2a0b7c5c9862f013a052a009c00100d9003e02a87490005001e0018055002e2faa000cb9304fe004c0008711097a001c45a858e800f0004388801304fe007c00782e905de0bd400382ad006e338c7379070806f000413f8711002612f4376800f05ea001c6a082c3030a0372003c00f05d2000400f8e13007200dc17a82ef000e09fc3888013097a1bb4001804b07263d6c01d80f718d603048028015007a01042438afb01fd00f625e854d0ae6015c6ca887309d220dc279804e8077007c709848d000633dc2a6856b200a015c43790a10de62f9c493897b0c62337201cc001002609fc38884bd1d6900de00080130e223cec00782e905ea004c2898001097a1c440f6803f007a3a3c13f804b01fe338c1c982b51eb601ec67b84e31c31003e009800104fe1c4425e86ed03ae179c000801f1c26001c13f8711002612f43768003009617cc2f8858101fe003c1c983891eb633dc2a690a10de628845f389a10466249a007c27f1fba112a003c7d500263a34179800104fe1c4402591670c52009474d82b91a82078482240018002384c009800f000d00a66f481a8801f0004709870b002609fc00785e709010046485897b07f6269a007c0011c261c2c0098011001e17b400d81a6801f004c0008e13000f08f401d800500aa00e47868005006d0006022871503ba000c009827f001e006c2f38629033a0ebc5a380471ef201243038001080a071432d83f9000e19543428691139603cc597818f00f6154c3818ebb09e600a4198871f10e620dc027c6f300f1012638a80030ef2012486d804e808f09fc009801b033a2d1c2f383af00060bbc51586f31342269c48589a512f606641a8400f808a004c023800f05de28ac4428f1903ba000c31486f305ee26844bd8551134d003e0ee8003008a003c009862903521bcc4d089691346249c124890a801f011438a800300260ba43038885001e1de45fe8b0100020bdc37989a112d2268c485897b0bf6269a022c003008a2f940098cc1043e1444745800300362a240ce856900b6013e78690a1009e1bcc0cc404fa142288402786591f55013e65f8bee808b004c022821f1e19011e0098655017a1232022c0130a223a2c00185f9002633042888a890109004e00980439c26005c5f640138086001438a8055009208f401d804f00263e1402289948027010c00980470005010e02880130e2a015411e803b03ba000c02185a500ca382c02940658e2a0154009800503ba010c030c5a50de6017e4d389a113462634076897912f5014e37989a112d22634076808880a31c2c01d804f002602ca022c0130089013e00980b900061bcc4c68047802e384c021823d007601540ee84c9008e382c2d286f305ee26844b4892701da33ea023c4c9002e384c0228043002e384c002805500a5011613f870b007600142f386ed075e013c323815680871c5402a874100d6044a020c011097e12041e884e50aba13aa01cc0b903a900de02d86f900623e5437990c91bd2016c7ca81a9219100c600189e0801f0e2452c89f50272003c09d402b85c609dc12283bb02d604cc0c0401b8bce006c62b85131e8900a601583248047179c00d8c570a263c0c2f383ff004609dc1408c1c8047179c54280230cde1a44340801b07fe344c01886ed0052307404f903909d61c4c08b802b06a60acc1ca85d917ed00ae05482148053179c54280230d22006c62b85150a260ffc55b81a3038a28641888bf71cea3d6c12281590d921b346a680fd0781008e2f3801b18ae145401b851307fe344c55b8a850072008c345867714d62e1c275809f1396049c08c817d005200c446c8b2106221c94136838f078100a62f3801b0056315a011c5e70036315c28a80370072144c77883ff1a262adc542802300ea068c01484a50c3a1ddc04f84eb1aee) (ReplayFast.packedGroup 5 0x3420d8009097a002c3e286af002e2e4c13b801900361bb40dd800717c9006e007800500160bec2f381350e55005e00b80191725005e00b800d001e106c7d580088033002c00787c5000a1c340c14017800a0e047098665001a18ac24f80110016003c3578f3f0836002434e8ba300322e4c198818b02e5002e0058015964a0012005c043001600462e8800480170044005815500a9002e7868011001607aa009c00517e63cfa008c01101f600142e88f0d0022000437c8015000a2fcc02d8017002614440f5805d002201bc0028bf3001a072c0e789a4803342fc57840138a2e14442798011001a106c5568005000213144438911121e0294470849f00260e045f981dd00b6244c32b815115e2215442e884b106e2bfc00e4017800a004c7bb8b928027004400940158c5e00c2008c0050006003420d804d165e00142f3800d0836013455280110e821d9c709800317260bbc38184f3033a00543b88025000213140e78927134e023424f8855093a15342d685c908de269433e90a08023172c002400d801a003e5c9800505de34e4021400d801a000c002894b0002006c51788850e821d9c18282fb0c5d00360e7897a800f15ec081800504ee0bbc5d58a2b0bce00640918b5100c60f6c0e38401043200b423680330546300420b802a800b2e4c0118bed0046001c00f80050022000400b8e1300420bd4786800f000600340df8e8b0b3200bc02c80d100520b0430b848f0832009c0a28f7500c20772017ce8b037e0bd400285e703a640ec06880b70fc900360018005002200dc00084c514421bcc041890b12f600bc3fc800d00cd008601180050022001c00084c500d2000a00fc0231c1600e40ee800317d6005c709801f0a76003401040398046001c37c803b007203b201dc0230df200ec01c898c8077382c0038523002200dc01d87410006169451086f3011100ee7058023000e00ec6c58113000e395451080370002131437c801107aa001401e87f7034200c201ec333103a1f74265817f18220a3a01dc01100b900a6179877c8047008c7468de9004a0bcc0028011034a00a2011c005002200dc00380010006044c0118629033a073c49388ef12f625a448589a702520682017c92712d2242c4d19111191d00860008011000600dc01084c48047000c00880370002131470580230043073c49388ef12d2242c0ae89a2800b0014709801717da000c5c98021000a384c00880370002131431486f31442249c48588ef011a1fd4333402180060014709801700221bcc5c98d8b131a00bc01440118df20044018401d8c7a021c31d4011839e00844858969006e010400289a70ec2)) (q (ReplayFast.packedGroup 2 0x1c0018015039e269c47780c513450056007800b000600143578b2e8003003420d800b001e1f140128005002a00045c940158016003c3e280050d5e003420d8143000e2e4a000c57b000200d453440018012002c00780010f8a005438981b48013002c00780050d5e003420d8009165e00447868005001e) (ReplayFast.packedGroup 1 0xf4517260014007800117e6384c00481dd00161f1400886af001a106c13b801317a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1864310 : (runProg 6 (evenMask 217) (s1864310,get4 s1864310 0) p1864310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  intro h58 h59 h107 h115 h116 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1864310 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),Z1736,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z425,Z3885,Z425,Z425⟩,(R u121 Z1257 121),(R u71 Z1991 71),Z2790⟩,⟨⟨(R Z627 u69 69),Z4033,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,Z2230,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z4106,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,Z2368,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3713,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),Z1821,(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨Z468,Z3932,Z468,Z468⟩,Z1309,Z2033,Z2810⟩,⟨⟨(R u70 Z677 70),Z4050,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,(R Z2274 u107 107),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z878,(R Z4124 u107 107),Z878,Z878⟩,Z1612,Z2390,Z3384⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3778,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z1852,Z2729⟩,⟨⟨(R Z526 u107 107),Z3970,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1373 u123 123),(R u121 Z2100 121),Z2881⟩,⟨⟨(R u71 Z730 71),Z4069,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,Z2323,Z3264⟩,⟨⟨Z935,Z4144,Z935,Z935⟩,Z1637,Z2458,Z3471⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3854,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1193,(R u6 Z1921 6),Z2761⟩,⟨⟨Z578,Z4015,Z578,Z578⟩,Z1400,Z2158,(R u121 Z2939 121)⟩,⟨⟨Z775,Z4088,Z775,Z775⟩,Z1522,Z2342,Z3284⟩,⟨⟨Z978,(R Z4166 u127 127),Z978,Z978⟩,Z1698,Z2484,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z1744,Z2577⟩,⟨⟨Z434,Z3906,Z434,Z434⟩,Z1263,(R u71 Z1999 71),Z2794⟩,⟨⟨(R u6 Z642 6),Z4037,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,Z2236,(R u121 Z3137 121)⟩,⟨⟨Z840,Z4111,Z840,Z840⟩,Z1561,Z2374,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3735,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),Z1826,Z2658⟩,⟨⟨Z473,(R Z3938 u127 127),Z473,Z473⟩,(R Z1319 u122 122),Z2043,Z2835⟩,⟨⟨(R u7 Z688 7),Z4055,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1477,(R (R Z2297 u41 41) u61 61),Z3198⟩,⟨⟨Z886,(R Z4129 u107 107),Z886,Z886⟩,Z1617,Z2410,Z3415⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3801,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),(R Z1874 u5 5),Z2747⟩,⟨⟨Z552,Z3976,Z552,Z552⟩,Z1377,Z2117,Z2887⟩,⟨⟨Z745,Z4074,Z745,Z745⟩,Z1508,Z2327,Z3268⟩,⟨⟨Z945,Z4149,Z945,Z945⟩,(R u1 Z1647 1),Z2464,Z3509⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3873,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1200,(R u70 Z1938 70),Z2768⟩,⟨⟨Z596,Z4019,Z596,Z596⟩,Z1405,(R Z2167 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z786,(R Z4092 u107 107),Z786,Z786⟩,Z1528,Z2351,Z3304⟩,⟨Z991,Z1710,(R u121 Z2519 121),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1773,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z451,Z3914,Z451,Z451⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2004 71),Z2801⟩,⟨⟨(R u70 Z661 70),Z4041,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1427,Z2261,(R u121 Z3150 121)⟩,⟨⟨Z856,Z4115,Z856,Z856⟩,Z1566,Z2381,Z3352⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,(R u70 Z1100 70),Z1832,Z2663⟩,⟨⟨Z484,Z3950,Z484,Z484⟩,Z1350,Z2054,(R u115 Z2844 115)⟩,⟨⟨(R u71 Z714 71),Z4060,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2306,(R Z3205 u122 122)⟩,⟨⟨Z896,Z4133,Z896,Z896⟩,Z1622,(R (R Z2433 u107 107) u127 127),Z3437⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3823,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,Z1886,Z2751⟩,⟨⟨Z562,Z3984,Z562,Z562⟩,Z1381,(R (R Z2142 u41 41) u58 58),Z2894⟩,⟨⟨Z752,Z4078,Z752,Z752⟩,Z1512,Z2331,Z3273⟩,⟨⟨Z963,Z4158,Z963,Z963⟩,(R u65 Z1676 65),Z2469,Z3515⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3877,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1210,(R u70 Z1946 70),Z2781⟩,⟨⟨Z610,Z4023,Z610,Z610⟩,Z1409,(R Z2192 u41 41),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z791,Z4097,Z791,Z791⟩,Z1532,Z2359,Z3308⟩,⟨(R Z1001 u116 116),Z1721,(R u121 (R u115 Z2528 115) 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1060 6),(R Z1794 u107 107),(R u115 Z2633 115)⟩,⟨⟨Z459,(R Z3920 u107 107),Z459,Z459⟩,Z1301,Z2019,Z2805⟩,⟨⟨(R u70 Z670 70),Z4046,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1451 u25 25) u61 61),Z2266,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z868,Z4120,Z868,Z868⟩,(R Z1585 u127 127),Z2386,Z3376⟩⟩,⟨⟨⟨Z189,Z3763,Z189,Z189⟩,(R u7 Z1118 7),(R Z1848 u116 116),Z2703⟩,⟨⟨Z512,(R Z3959 u107 107),Z512,Z512⟩,Z1365,Z2062,Z2865⟩,⟨⟨(R u71 Z723 71),Z4064,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2312,(R Z3210 u122 122)⟩,⟨⟨(R u115 Z928 115),(R Z4139 u127 127),(R u115 Z928 115),(R u115 Z928 115)⟩,Z1629,Z2439,Z3445⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3829,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1174,(R Z1900 u69 69),Z2755⟩,⟨⟨Z569,Z4000,Z569,Z569⟩,Z1389,Z2150,(R Z2908 u116 116)⟩,⟨⟨Z768,Z4083,Z768,Z768⟩,Z1517,Z2335,Z3278⟩,⟨⟨Z974,Z4162,Z974,Z974⟩,(R u65 Z1685 65),Z2475,Z3563⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3881,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1249 121),(R u70 Z1951 70),Z2785⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,Z1413,Z2226,Z3052⟩,⟨⟨(R u65 Z821 65),Z4102,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1537,Z2363,(R Z3314 u127 127)⟩,⟨Z1013,Z1727,Z2541,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,Z1741,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z428,Z3886,Z428,Z428⟩,(R u121 Z1258 121),(R u71 Z1993 71),Z2791⟩,⟨⟨(R Z628 u69 69),Z4034,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1418,Z2232,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z832 65),Z4108,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1547,Z2369,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3715,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1086 70),Z1823,(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨Z469,Z3934,Z469,Z469⟩,Z1312,Z2035,Z2814⟩,⟨⟨(R u70 Z679 70),Z4051,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,Z2276,(R Z3184 u58 58)⟩,⟨⟨Z880,(R Z4125 u107 107),Z880,Z880⟩,Z1613,Z2392,Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3780,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),Z1860,Z2730⟩,⟨⟨Z527,Z3972,Z527,Z527⟩,(R Z1374 u123 123),(R u121 Z2107 121),Z2883⟩,⟨⟨(R u71 Z732 71),Z4070,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,Z2324,Z3265⟩,⟨⟨(R u115 Z937 115),Z4145,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1638,Z2460,Z3472⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3861,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1194,(R u6 Z1923 6),Z2762⟩,⟨⟨Z579,Z4016,Z579,Z579⟩,Z1402,Z2161,(R u121 Z2940 121)⟩,⟨⟨Z777,(R Z4089 u127 127),Z777,Z777⟩,Z1523,Z2343,Z3301⟩,⟨⟨Z979,(R Z4167 u127 127),Z979,Z979⟩,Z1701,Z2485,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3658,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,Z1745,Z2586⟩,⟨⟨Z437,Z3907,Z437,Z437⟩,Z1269,(R u71 Z2000 71),Z2796⟩,⟨⟨(R u6 Z644 6),(R Z4038 u107 107),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1422,Z2238,(R u121 Z3138 121)⟩,⟨⟨Z845,(R Z4112 u127 127),Z845,Z845⟩,Z1562,Z2376,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3746,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),Z1827,Z2659⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,(R Z1320 u122 122),Z2045,Z2836⟩,⟨⟨(R u7 Z697 7),Z4056,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1478,(R (R Z2299 u41 41) u61 61),Z3199⟩,⟨⟨Z889,(R Z4130 u107 107),Z889,Z889⟩,Z1618,Z2412,Z3417⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3803,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),Z1880,Z2748⟩,⟨⟨Z553,(R Z3977 u127 127),Z553,Z553⟩,Z1378,(R (R Z2138 u41 41) u58 58),Z2888⟩,⟨⟨Z746,Z4075,Z746,Z746⟩,Z1509,Z2328,Z3269⟩,⟨⟨Z951,Z4150,Z951,Z951⟩,(R u65 Z1670 65),Z2466,Z3510⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3874,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,(R u70 Z1940 70),Z2771⟩,⟨⟨Z599,Z4020,Z599,Z599⟩,Z1406,(R Z2168 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z787,Z4093,Z787,Z787⟩,Z1529,Z2356,Z3305⟩,⟨Z998,Z1715,(R u121 Z2522 121),Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1051 u69 69),(R u115 Z1775 115),(R Z2592 u122 122)⟩,⟨⟨Z453,Z3916,Z453,Z453⟩,(R (R Z1293 u25 25) u58 58),Z2005,Z2802⟩,⟨⟨(R u70 Z664 70),Z4043,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2263,(R Z3155 u127 127)⟩,⟨⟨Z858,Z4116,Z858,Z858⟩,Z1571,Z2382,Z3372⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,(R u70 Z1102 70),Z1834,Z2664⟩,⟨⟨Z501,Z3954,Z501,Z501⟩,Z1353,Z2059,(R u115 Z2845 115)⟩,⟨⟨(R u71 Z717 71),Z4061,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,Z2307,(R Z3206 u122 122)⟩,⟨⟨Z897,Z4135,Z897,Z897⟩,Z1624,(R (R Z2434 u107 107) u127 127),Z3439⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3826,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z1889,Z2752⟩,⟨⟨Z564,Z3986,Z564,Z564⟩,Z1384,(R Z2143 u58 58),Z2899⟩,⟨⟨Z758,Z4079,Z758,Z758⟩,Z1513,Z2332,Z3274⟩,⟨⟨Z964,Z4159,Z964,Z964⟩,(R u65 Z1679 65),Z2471,Z3517⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3878,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1212,(R u70 Z1947 70),Z2782⟩,⟨⟨Z612,Z4024,Z612,Z612⟩,Z1410,Z2223,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z792,Z4098,Z792,Z792⟩,Z1533,Z2360,Z3309⟩,⟨(R Z1002 u116 116),Z1722,(R u121 (R u115 Z2529 115) 121),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1063 6),Z1799,(R u115 Z2636 115)⟩,⟨⟨Z460,Z3924,Z460,Z460⟩,Z1303,Z2022,Z2806⟩,⟨⟨(R u70 Z673 70),(R Z4047 u127 127),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1453 u25 25) u61 61),Z2268,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z873,Z4121,Z873,Z873⟩,Z1587,Z2387,Z3378⟩⟩,⟨⟨⟨Z190,Z3764,Z190,Z190⟩,(R u7 Z1124 7),(R Z1849 u116 116),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z522 u107 107),(R Z3960 u107 107),(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1370 u123 123),Z2063,Z2868⟩,⟨⟨(R u71 Z726 71),Z4065,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2313,(R u59 Z3217 59)⟩,⟨⟨Z929,Z4140,Z929,Z929⟩,Z1634,Z2442,Z3456⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3830,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1176,(R Z1901 u69 69),Z2757⟩,⟨⟨Z574,Z4009,Z574,Z574⟩,Z1390,Z2152,Z2909⟩,⟨⟨Z769,Z4085,Z769,Z769⟩,Z1518,Z2336,Z3279⟩,⟨⟨Z975,Z4163,Z975,Z975⟩,Z1687,Z2479,Z3564⟩⟩,⟨⟨⟨Z417,Z3882,Z417,Z417⟩,(R u121 Z1251 121),Z1952,Z2786⟩,⟨⟨Z619,Z4030,Z619,Z619⟩,Z1414,Z2227,Z3097⟩,⟨⟨(R u65 Z824 65),(R Z4103 u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1538,Z2365,Z3317⟩,⟨Z1019,Z1730,Z2560,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1035,Z1742,(R Z2567 u58 58)⟩,⟨⟨Z431,Z3904,Z431,Z431⟩,(R u121 Z1260 121),(R u71 Z1994 71),Z2792⟩,⟨⟨Z633,Z4035,Z633,Z633⟩,Z1419,Z2234,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u65 Z834 65),Z4109,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,Z2371,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),Z1824,(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨Z471,Z3936,Z471,Z471⟩,(R Z1317 u122 122),Z2038,Z2815⟩,⟨⟨Z682,Z4052,Z682,Z682⟩,Z1475,Z2280,Z3186⟩,⟨⟨Z882,(R Z4127 u107 107),Z882,Z882⟩,Z1614,Z2394,Z3390⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3782,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),Z1866,Z2733⟩,⟨⟨Z550,Z3973,Z550,Z550⟩,Z1375,(R u121 Z2109 121),Z2884⟩,⟨⟨Z735,Z4072,Z735,Z735⟩,Z1499,Z2325,Z3266⟩,⟨⟨(R u115 Z939 115),(R Z4146 u127 127),(R u115 Z939 115),(R u115 Z939 115)⟩,Z1639,Z2461,Z3477⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,(R u6 Z1925 6),Z2764⟩,⟨⟨Z580,Z4017,Z580,Z580⟩,Z1403,(R Z2164 u122 122),(R u121 Z2941 121)⟩,⟨⟨Z778,Z4090,Z778,Z778⟩,Z1525,Z2345,Z3302⟩,⟨Z982,Z1704,Z2486,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3660,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z1746,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z443,Z3908,Z443,Z443⟩,Z1286,(R u71 Z2002 71),Z2797⟩,⟨⟨(R u6 Z648 6),Z4039,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1425,Z2241,(R u121 Z3148 121)⟩,⟨⟨Z847,(R Z4113 u107 107),Z847,Z847⟩,Z1563,Z2377,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),Z1829,Z2660⟩,⟨⟨Z478,Z3946,Z478,Z478⟩,(R Z1321 u122 122),Z2048,(R u115 Z2838 115)⟩,⟨⟨(R u7 Z704 7),Z4058,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1479,(R (R Z2302 u41 41) u61 61),Z3200⟩,⟨⟨Z892,(R (R Z4131 u107 107) u127 127),Z892,Z892⟩,Z1620,(R (R Z2429 u107 107) u127 127),Z3433⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3806,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),Z1883,Z2749⟩,⟨⟨Z556,(R Z3978 u127 127),Z556,Z556⟩,Z1379,(R (R Z2140 u41 41) u58 58),Z2889⟩,⟨⟨Z749,(R Z4076 u127 127),Z749,Z749⟩,Z1510,Z2329,Z3270⟩,⟨⟨Z961,Z4151,Z961,Z961⟩,(R u65 Z1673 65),Z2467,Z3512⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1204,(R u70 Z1941 70),Z2776⟩,⟨⟨(R Z602 u5 5),Z4021,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1407,(R Z2169 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z789,Z4094,Z789,Z789⟩,Z1530,Z2357,Z3306⟩,⟨(R Z999 u116 116),Z1716,(R u121 Z2523 121),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3689,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1053 u69 69),(R u115 Z1778 115),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z454,Z3918,Z454,Z454⟩,(R (R Z1294 u25 25) u58 58),Z2011,Z2803⟩,⟨⟨(R u70 Z667 70),Z4044,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,Z2264,Z3158⟩,⟨⟨Z860,Z4118,Z860,Z860⟩,Z1572,Z2383,Z3373⟩⟩,⟨⟨⟨Z187,Z3761,Z187,Z187⟩,(R u70 Z1103 70),Z1836,Z2666⟩,⟨⟨Z503,Z3956,Z503,Z503⟩,Z1354,Z2060,(R Z2856 u127 127)⟩,⟨⟨(R u71 Z720 71),(R Z4062 u127 127),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,Z2309,(R Z3207 u122 122)⟩,⟨⟨Z898,Z4137,Z898,Z898⟩,Z1625,Z2435,Z3441⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3827,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1168,Z1892,Z2753⟩,⟨⟨Z565,(R Z3995 u107 107),Z565,Z565⟩,Z1386,Z2145,(R Z2906 u116 116)⟩,⟨⟨Z760,(R Z4080 u107 107),Z760,Z760⟩,Z1514,Z2333,Z3275⟩,⟨⟨Z972,Z4160,Z972,Z972⟩,(R u65 Z1681 65),Z2472,Z3519⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3879,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1213,(R u70 Z1949 70),Z2783⟩,⟨⟨Z613,Z4025,Z613,Z613⟩,Z1411,Z2224,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u1 Z798 1),Z4100,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2361,Z3310⟩,⟨(R Z1003 u116 116),Z1724,(R u121 Z2531 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3710,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1067 6),Z1802,(R u115 Z2639 115)⟩,⟨⟨Z463,Z3926,Z463,Z463⟩,Z1306,Z2025,Z2808⟩,⟨⟨(R u70 Z674 70),Z4048,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,Z2269,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z875,(R Z4122 u127 127),Z875,Z875⟩,Z1609,Z2388,Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3775,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1139 71),(R Z1850 u116 116),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z524 u107 107),Z3964,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1371 u123 123),(R u121 Z2096 121),Z2879⟩,⟨⟨(R u71 Z727 71),Z4066,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2315,(R u59 Z3228 59)⟩,⟨⟨(R u115 Z931 115),Z4142,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1635,Z2444,Z3462⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3831,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1178,(R u6 Z1912 6),Z2758⟩,⟨⟨Z575,(R Z4013 u127 127),Z575,Z575⟩,Z1391,Z2154,(R Z2910 u116 116)⟩,⟨⟨Z771,Z4086,Z771,Z771⟩,Z1519,Z2340,Z3280⟩,⟨⟨Z976,(R Z4164 u127 127),Z976,Z976⟩,Z1693,Z2482,Z3566⟩⟩,⟨⟨⟨Z421,Z3883,Z421,Z421⟩,(R u121 Z1252 121),(R u7 Z1965 7),Z2787⟩,⟨⟨Z622,(R Z4031 u127 127),Z622,Z622⟩,Z1415,Z2228,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z826 65),Z4104,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1541,Z2366,Z3318⟩,⟨Z1022,Z1731,(R (R Z2562 u49 49) u58 58),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1743,Z2573⟩,⟨⟨Z433,Z3905,Z433,Z433⟩,(R u121 Z1261 121),(R u71 Z1997 71),Z2793⟩,⟨⟨(R u6 Z638 6),Z4036,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1420,Z2235,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z837 65),Z4110,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1560,Z2372,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3733,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),Z1825,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z472,(R Z3937 u127 127),Z472,Z472⟩,(R Z1318 u122 122),Z2042,(R u115 Z2833 115)⟩,⟨⟨Z686,(R Z4053 u107 107),Z686,Z686⟩,Z1476,Z2285,Z3192⟩,⟨⟨Z884,(R Z4128 u107 107),Z884,Z884⟩,Z1615,Z2395,Z3408⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3783,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),Z1869,Z2736⟩,⟨⟨Z551,Z3974,Z551,Z551⟩,Z1376,(R Z2112 u107 107),Z2885⟩,⟨⟨Z739,Z4073,Z739,Z739⟩,Z1500,Z2326,Z3267⟩,⟨⟨(R u115 Z942 115),Z4148,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1640,Z2462,Z3495⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1198,(R u70 Z1935 70),Z2767⟩,⟨⟨Z590,Z4018,Z590,Z590⟩,Z1404,(R Z2166 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z784,Z4091,Z784,Z784⟩,Z1526,Z2346,Z3303⟩,⟨Z988,Z1707,(R u121 (R u115 Z2516 115) 121),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,Z1751,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z450,Z3910,Z450,Z450⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z2003 71),Z2800⟩,⟨⟨Z656,Z4040,Z656,Z656⟩,Z1426,Z2260,(R u121 Z3149 121)⟩,⟨⟨Z849,Z4114,Z849,Z849⟩,Z1565,Z2378,Z3341⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,(R u70 Z1099 70),Z1830,Z2661⟩,⟨⟨Z481,Z3948,Z481,Z481⟩,Z1322,Z2051,(R u115 Z2839 115)⟩,⟨⟨Z709,Z4059,Z709,Z709⟩,Z1480,Z2305,Z3204⟩,⟨⟨Z894,Z4132,Z894,Z894⟩,Z1621,(R (R Z2431 u107 107) u127 127),Z3434⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3816,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),Z1884,Z2750⟩,⟨⟨Z557,Z3980,Z557,Z557⟩,Z1380,(R (R Z2141 u41 41) u58 58),Z2893⟩,⟨⟨Z751,Z4077,Z751,Z751⟩,Z1511,Z2330,Z3272⟩,⟨⟨Z962,(R Z4152 u127 127),Z962,Z962⟩,(R u65 Z1675 65),Z2468,Z3514⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3876,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1207,(R u70 Z1944 70),Z2780⟩,⟨⟨Z607,(R Z4022 u107 107),Z607,Z607⟩,Z1408,(R u59 Z2189 59),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z790,Z4095,Z790,Z790⟩,Z1531,Z2358,Z3307⟩,⟨(R Z1000 u116 116),Z1720,(R u121 (R u115 Z2525 115) 121),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3690,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1057,(R u115 Z1784 115),(R u115 Z2632 115)⟩,⟨⟨Z457,(R Z3919 u107 107),Z457,Z457⟩,(R Z1295 u58 58),Z2016,Z2804⟩,⟨⟨(R u70 Z668 70),Z4045,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1450 u25 25) u61 61),Z2265,Z3178⟩,⟨⟨Z863,Z4119,Z863,Z863⟩,(R Z1584 u127 127),Z2385,Z3375⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,(R u7 Z1113 7),(R Z1846 u116 116),Z2700⟩,⟨⟨Z506,Z3958,Z506,Z506⟩,Z1356,Z2061,Z2859⟩,⟨⟨(R u71 Z721 71),Z4063,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2311,(R Z3209 u122 122)⟩,⟨⟨Z925,Z4138,Z925,Z925⟩,Z1626,Z2437,Z3443⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3828,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1172,Z1895,Z2754⟩,⟨⟨Z567,(R Z3996 u107 107),Z567,Z567⟩,Z1387,Z2147,(R Z2907 u116 116)⟩,⟨⟨Z766,Z4082,Z766,Z766⟩,Z1516,Z2334,Z3276⟩,⟨⟨Z973,(R Z4161 u127 127),Z973,Z973⟩,(R u65 Z1684 65),Z2473,Z3524⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3880,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1246 121),(R u70 Z1950 70),Z2784⟩,⟨⟨Z616,Z4028,Z616,Z616⟩,Z1412,Z2225,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4101 u127 127),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1535,Z2362,(R Z3311 u127 127)⟩,⟨Z1004,Z1725,(R u121 Z2532 121),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3712,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1073 6),Z1820,(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨Z466,Z3930,Z466,Z466⟩,Z1307,Z2028,Z2809⟩,⟨⟨(R u70 Z676 70),Z4049,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,(R Z2271 u107 107),(R Z3182 u61 61)⟩,⟨⟨Z876,(R Z4123 u107 107),Z876,Z876⟩,Z1610,Z2389,Z3382⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3776,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R Z1851 u116 116),Z2728⟩,⟨⟨(R Z525 u107 107),Z3966,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1372 u123 123),(R u121 Z2098 121),Z2880⟩,⟨⟨(R u71 Z729 71),(R Z4067 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2320,(R Z3235 u61 61)⟩,⟨⟨(R u115 Z933 115),Z4143,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1636,Z2456,Z3469⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3832,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1181,(R u6 Z1918 6),Z2759⟩,⟨⟨Z577,(R Z4014 u127 127),Z577,Z577⟩,Z1392,Z2156,(R Z2911 u116 116)⟩,⟨⟨Z772,Z4087,Z772,Z772⟩,Z1520,Z2341,Z3281⟩,⟨⟨Z977,Z4165,Z977,Z977⟩,Z1695,Z2483,Z3568⟩⟩,⟨⟨⟨Z424,Z3884,Z424,Z424⟩,(R u121 Z1255 121),(R u71 Z1988 71),Z2788⟩,⟨⟨Z625,Z4032,Z625,Z625⟩,Z1416,Z2229,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z828 65),Z4105,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,Z2367,Z3319⟩,⟨(R Z1025 u5 5),Z1733,(R (R Z2563 u49 49) u58 58),Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1864310 ok1864310)
